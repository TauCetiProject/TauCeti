/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.LinearAlgebra.BilinearForm.BaseChange

/-!
# Kernel and rank of Gram matrices of bilinear forms

Given a finite family `v : ι → N` in an `R`-module `N` equipped with a bilinear form `ω`, the
Gram matrix `ε_{i l} = ω (v i) (v l)` acts on `x : ι → R` via
`(ε *ᵥ x) i = ω (v i) (V x)`, where `V = Fintype.linearCombination R v`.

When `ω` is right-separating and `v` spans `N` over a field `K` (or spans `ℚ ⊗[ℤ] N` over `ℤ`),
the kernel of `ε.mulVecLin` equals `LinearMap.ker V` and the rank of `ε` (over `K`, or of the
rationalized matrix over `ℚ`) equals `Module.finrank K N` (respectively `Module.finrank ℤ N`). In
particular, in rank two the rationalized Gram matrix has rank `2`.

## Main results

* `LinearMap.BilinForm.skewMatrix_mulVec_apply`: `(ε *ᵥ x) i = ω (v i) (V x)`.
* `LinearMap.BilinForm.ker_skewMatrix_mulVecLin_eq_ker_linearCombination` and
  `LinearMap.BilinForm.rank_skewMatrix_eq_finrank`: kernel and rank of `ε` over a field.
* `LinearMap.BilinForm.ker_skewMatrix_mulVecLin_eq_ker_linearCombination_int`,
  `LinearMap.BilinForm.rank_skewMatrix_rat_eq_finrank`, and
  `LinearMap.BilinForm.rank_skewMatrix_rat_eq_two`: kernel and rational rank of `ε` over `ℤ`.

## References

* Y. Mizuno, *q-Painlevé equations on cluster Poisson varieties via toric geometry*, Selecta Math.
  (N.S.) 30 (2024), article 19, Proposition 3.8.
-/

public section

open Matrix Module TensorProduct

namespace LinearMap.BilinForm

/-- Multiplying the Gram matrix `ε_{i l} = ω (v i) (v l)` by `x` computes `ω (v i) (V x)`. -/
@[simp]
theorem skewMatrix_mulVec_apply {R N ι : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    [Fintype ι] (ω : LinearMap.BilinForm R N) (v : ι → N) (x : ι → R) (i : ι) :
    ((Matrix.of fun a b ↦ ω (v a) (v b)) *ᵥ x) i =
      ω (v i) (Fintype.linearCombination R v x) := by
  simp [Matrix.mulVec, dotProduct, Fintype.linearCombination_apply, mul_comm]

section Field

variable {K N ι : Type*} [Field K] [AddCommGroup N] [Module K N] [Fintype ι]

/-- Over a field, if `ω` is right-separating and `v` spans `N`, then the kernel of the Gram
matrix `ε` equals `ker V`. -/
theorem ker_skewMatrix_mulVecLin_eq_ker_linearCombination {ω : LinearMap.BilinForm K N}
    (hω : ω.SeparatingRight) {v : ι → N} (hspan : Submodule.span K (Set.range v) = ⊤) :
    LinearMap.ker (Matrix.of fun a b ↦ ω (v a) (v b)).mulVecLin =
      LinearMap.ker (Fintype.linearCombination K v) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    refine hω _ fun u ↦ ?_
    have hu : u ∈ Submodule.span K (Set.range v) := hspan ▸ Submodule.mem_top
    induction hu using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      simpa [skewMatrix_mulVec_apply] using congrFun hx i
    | zero => simp
    | add a b _ _ ha hb => simp [ha, hb]
    | smul c a _ ha => simp [ha]
  · intro hx
    ext i
    simp [hx]

omit [Fintype ι] in
/-- Over a field, if `ω` is right-separating and `v` spans `N`, then the Gram matrix `ε` has
rank equal to `finrank K N`. -/
theorem rank_skewMatrix_eq_finrank [Finite ι]
    {ω : LinearMap.BilinForm K N} (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    (Matrix.of fun a b ↦ ω (v a) (v b)).rank = Module.finrank K N := by
  have := Fintype.ofFinite ι
  have hrange : LinearMap.range (Fintype.linearCombination K v) = ⊤ := by
    rw [Fintype.range_linearCombination, hspan]
  have h1 := (Matrix.of fun a b ↦ ω (v a) (v b)).mulVecLin.finrank_range_add_finrank_ker
  have h2 := (Fintype.linearCombination K v).finrank_range_add_finrank_ker
  rw [Matrix.finrank_range_mulVecLin, ker_skewMatrix_mulVecLin_eq_ker_linearCombination hω hspan]
    at h1
  rw [hrange, finrank_top] at h2
  omega

end Field

section Int

variable {N ι : Type*} [AddCommGroup N] [Fintype ι]

/-- Over `ℤ`, if `ω` is right-separating and `v` spans `ℚ ⊗[ℤ] N`, then the kernel of the Gram
matrix `ε` equals `ker V`. -/
theorem ker_skewMatrix_mulVecLin_eq_ker_linearCombination_int {ω : LinearMap.BilinForm ℤ N}
    (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    LinearMap.ker (Matrix.of fun a b ↦ ω (v a) (v b)).mulVecLin =
      LinearMap.ker (Fintype.linearCombination ℤ v) := by
  ext x
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro hx
    refine hω _ fun u ↦ Int.cast_injective (α := ℚ) ?_
    have hu : (ω.baseChange ℚ) ((1 : ℚ) ⊗ₜ[ℤ] u)
        ((1 : ℚ) ⊗ₜ[ℤ] Fintype.linearCombination ℤ v x) = 0 := by
      have hq : ∀ y ∈ Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i),
          (ω.baseChange ℚ) y ((1 : ℚ) ⊗ₜ[ℤ] Fintype.linearCombination ℤ v x) = 0 := by
        intro y hy
        induction hy using Submodule.span_induction with
        | mem w hw =>
          obtain ⟨i, rfl⟩ := hw
          rw [LinearMap.BilinForm.baseChange_tmul]
          have hi : ω (v i) (Fintype.linearCombination ℤ v x) = 0 := by
            simpa [skewMatrix_mulVec_apply] using congrFun hx i
          simp [hi]
        | zero => simp
        | add a b _ _ ha hb => simp [ha, hb]
        | smul c a _ ha => simp [ha]
      exact hq _ (hspan ▸ Submodule.mem_top)
    simpa [LinearMap.BilinForm.baseChange_tmul] using hu
  · intro hx
    ext i
    simp [hx]

omit [Fintype ι] in
/-- Over `ℤ`, if `ω` is right-separating and `v` spans `ℚ ⊗[ℤ] N`, then the rational Gram matrix
`ε` has rank equal to `finrank ℤ N`. -/
theorem rank_skewMatrix_rat_eq_finrank [Finite ι] [Module.Free ℤ N]
    {ω : LinearMap.BilinForm ℤ N} (hω : ω.SeparatingRight) {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    (Matrix.of fun a b ↦ (ω (v a) (v b) : ℚ)).rank = Module.finrank ℤ N := by
  have := Fintype.ofFinite ι
  have hωQ : (ω.baseChange ℚ).SeparatingRight :=
    LinearMap.SeparatingRight.baseChange_of_isLocalization ℚ (nonZeroDivisors ℤ) hω
  have hmat :
      (Matrix.of fun a b ↦ (ω (v a) (v b) : ℚ)) =
        Matrix.of fun a b ↦ (ω.baseChange ℚ) ((1 : ℚ) ⊗ₜ[ℤ] v a) ((1 : ℚ) ⊗ₜ[ℤ] v b) := by
    ext a b
    simp [LinearMap.BilinForm.baseChange_tmul]
  rw [hmat, rank_skewMatrix_eq_finrank hωQ hspan, Module.finrank_baseChange]

omit [Fintype ι] in
/-- In rank two, if `ω` is right-separating and `v` spans `ℚ ⊗[ℤ] N`, then the rational Gram
matrix `ε` has rank `2`. -/
theorem rank_skewMatrix_rat_eq_two [Finite ι] [Module.Free ℤ N]
    (hN : Module.finrank ℤ N = 2) {ω : LinearMap.BilinForm ℤ N} (hω : ω.SeparatingRight)
    {v : ι → N} (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    (Matrix.of fun a b ↦ (ω (v a) (v b) : ℚ)).rank = 2 := by
  rw [rank_skewMatrix_rat_eq_finrank hω hspan, hN]

end Int

/-! ### Concrete checks -/

section Checks

-- For a sequence of collinear rays `fun _ ↦ u` and an alternating form `ω`, the skew matrix `ε`
-- vanishes identically.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N]
    {ω : LinearMap.BilinForm R N} (hω : ω.IsAlt) (m : ℕ) (u : N) :
    (Matrix.of fun (_ _ : Fin m) ↦ ω u u) = 0 := by
  ext i l; simp [hω.self_eq_zero]

end Checks

end LinearMap.BilinForm

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Data.Rat.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.LinearAlgebra.Finsupp.LinearCombination

/-!
# Kernels of finite linear combinations

Given a finite family `v : ι → N` of vectors in an `R`-module `N`, let
`V = Fintype.linearCombination R v : (ι → R) →ₗ[R] N`. Whenever `N` is torsion-free over `R`,
the quotient `(ι → R) ⧸ LinearMap.ker V` embeds into `N` and is therefore torsion-free (so
`LinearMap.ker V` is saturated in `ι → R`).

Over a division ring `K`, if `v` spans `N`, then `LinearMap.ker V` has dimension
`#ι - finrank K N`. Over `ℤ`, if `N` is finite free and the image of `v` in `ℚ ⊗[ℤ] N` spans
`ℚ ⊗[ℤ] N`, then `LinearMap.ker V` has `ℤ`-rank `#ι - finrank ℤ N` (in particular `#ι - 2` when
`N` has rank two).

## Main results

* `Fintype.isTorsionFree_quotient_ker_linearCombination`: `(ι → R) ⧸ ker V` is torsion-free when
  `N` is torsion-free.
* `Fintype.finrank_ker_linearCombination_field`: dimension of `ker V` for a spanning family over a
  division ring.
* `Fintype.finrank_ker_linearCombination_int` and
  `Fintype.finrank_ker_linearCombination_eq_sub_two`: `ℤ`-rank of `ker V` when `v` spans
  `ℚ ⊗[ℤ] N`.
-/

public section

open Module TensorProduct

namespace Fintype

/-- The quotient of `ι → R` by `ker (Fintype.linearCombination R v)` is torsion-free whenever `N`
is torsion-free, so `ker V` is saturated in `ι → R`. -/
theorem isTorsionFree_quotient_ker_linearCombination {R N ι : Type*} [Ring R] [AddCommGroup N]
    [Module R N] [Module.IsTorsionFree R N] [Fintype ι] (v : ι → N) :
    Module.IsTorsionFree R ((ι → R) ⧸ LinearMap.ker (Fintype.linearCombination R v)) :=
  (Fintype.linearCombination R v).quotKerEquivRange.injective.moduleIsTorsionFree _
    (map_smul _)

section DivisionRing

variable {K N ι : Type*} [DivisionRing K] [AddCommGroup N] [Module K N] [Fintype ι]

/-- Over a division ring, if `v` spans `N`, then `ker V` has dimension `#ι - finrank K N`. -/
theorem finrank_ker_linearCombination_field {v : ι → N}
    (hspan : Submodule.span K (Set.range v) = ⊤) :
    Module.finrank K (LinearMap.ker (Fintype.linearCombination K v)) =
      Fintype.card ι - Module.finrank K N := by
  have hrange : LinearMap.range (Fintype.linearCombination K v) = ⊤ := by
    rw [Fintype.range_linearCombination, hspan]
  have h := (Fintype.linearCombination K v).finrank_range_add_finrank_ker
  rw [hrange, finrank_top, Module.finrank_pi] at h
  omega

end DivisionRing

section Int

variable {N ι : Type*} [AddCommGroup N] [Fintype ι]

/-- Over `ℤ`, if `v` spans `ℚ ⊗[ℤ] N`, then `ker V` is a free `ℤ`-module of rank
`#ι - finrank ℤ N`. -/
theorem finrank_ker_linearCombination_int [Module.Free ℤ N] [Module.Finite ℤ N] {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ v)) =
      Fintype.card ι - Module.finrank ℤ N := by
  have hspan_range :
      Submodule.span ℚ (Set.range fun y : LinearMap.range (Fintype.linearCombination ℤ v) ↦
        (1 : ℚ) ⊗ₜ[ℤ] (y : N)) = ⊤ := by
    rw [eq_top_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    refine Submodule.subset_span ⟨⟨v i, Fintype.range_linearCombination ℤ v ▸
      Submodule.subset_span ⟨i, rfl⟩⟩, rfl⟩
  let e : (LinearMap.range (Fintype.linearCombination ℤ v)).baseChange ℚ ≃ₗ[ℚ] ℚ ⊗[ℤ] N :=
    LinearEquiv.ofTop _ (by
      rw [Submodule.baseChange_eq_span, eq_top_iff, ← hspan_range, Submodule.span_le]
      rintro _ ⟨y, rfl⟩
      exact Submodule.subset_span ⟨y, y.property, rfl⟩)
  have hfin_range :
      Module.finrank ℤ (LinearMap.range (Fintype.linearCombination ℤ v)) = Module.finrank ℤ N := by
    have h1 : Module.finrank ℤ (LinearMap.range (Fintype.linearCombination ℤ v)) ≤
        Module.finrank ℤ N := Submodule.finrank_le _
    have h3 : Module.finrank ℚ ((LinearMap.range (Fintype.linearCombination ℤ v)).baseChange ℚ) ≤
        Module.finrank ℤ (LinearMap.range (Fintype.linearCombination ℤ v)) := by
      have hle := LinearMap.finrank_range_le
        ((LinearMap.range (Fintype.linearCombination ℤ v)).subtype.baseChange ℚ)
      rwa [Module.finrank_baseChange] at hle
    have h4 : Module.finrank ℚ ((LinearMap.range (Fintype.linearCombination ℤ v)).baseChange ℚ) =
        Module.finrank ℤ N := by
      rw [e.finrank_eq, Module.finrank_baseChange]
    omega
  have hfn := (Fintype.linearCombination ℤ v).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, hfin_range] at hfn
  omega

/-- In rank two, if `v` spans `ℚ ⊗[ℤ] N`, then `ker V` has rank `#ι - 2`. -/
theorem finrank_ker_linearCombination_eq_sub_two [Module.Free ℤ N] [Module.Finite ℤ N]
    (hN : Module.finrank ℤ N = 2) {v : ι → N}
    (hspan : Submodule.span ℚ (Set.range fun i ↦ (1 : ℚ) ⊗ₜ[ℤ] v i) = ⊤) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ v)) = Fintype.card ι - 2 := by
  rw [finrank_ker_linearCombination_int hspan, hN]

end Int

/-! ### Concrete checks -/

section Checks

-- For an empty sequence of rays (`Fin 0`), the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] (v : Fin 0 → N) :
    LinearMap.ker (Fintype.linearCombination R v) = ⊥ := by
  ext x; rw [Submodule.mem_bot, Subsingleton.elim x 0, LinearMap.mem_ker, map_zero]; simp

-- For a single nonzero ray in a torsion-free module, the kernel of `V` is trivial.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) :
    LinearMap.ker (Fintype.linearCombination R ![u]) = ⊥ := by
  ext x
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_one,
    Matrix.cons_val_zero, Submodule.mem_bot, smul_eq_zero, hu, or_false]
  exact ⟨fun h ↦ funext fun i ↦ Fin.fin_one_eq_zero i ▸ h, fun h ↦ by simp [h]⟩

-- For two copies of a nonzero vector, `ker V` consists of `(x₀, x₁)` with `x₀ + x₁ = 0`.
example {R N : Type*} [CommRing R] [AddCommGroup N] [Module R N] [IsDomain R]
    [Module.IsTorsionFree R N] {u : N} (hu : u ≠ 0) (x : Fin 2 → R) :
    x ∈ LinearMap.ker (Fintype.linearCombination R ![u, u]) ↔ x 0 + x 1 = 0 := by
  simp only [LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ← add_smul,
    smul_eq_zero, hu, or_false]

-- For `m ≥ 1` copies of a nonzero vector `u`, `ker V` has rank `m - 1`.
example {N : Type*} [AddCommGroup N] [Module.Free ℤ N] [Module.Finite ℤ N] {m : ℕ}
    (hm : 1 ≤ m) {u : N} (hu : u ≠ 0) :
    Module.finrank ℤ (LinearMap.ker (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) =
      m - 1 := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  have hle : Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) ≤ 1 := by
    rw [Fintype.range_linearCombination, Set.range_const]
    exact (finrank_span_le_card (R := ℤ) ({u} : Set N)).trans (by simp)
  have hge : 1 ≤ Module.finrank ℤ
      (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) := by
    have hu_mem : u ∈ LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)) :=
      ⟨Pi.single ⟨0, hm⟩ 1, by simp [Fintype.linearCombination_apply]⟩
    have hpos : 0 < Module.finrank ℤ
        (LinearMap.range (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u))) :=
      Module.finrank_pos_iff.mpr ⟨⟨u, hu_mem⟩, 0, by simp [hu]⟩
    omega
  have hfn := (Fintype.linearCombination ℤ (fun _ : Fin m ↦ u)).finrank_range_add_finrank_ker
  rw [Module.finrank_pi, Fintype.card_fin] at hfn
  omega

end Checks

end Fintype

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec

/-!
# The Hoffman–Kruskal theorem

`Matrix.isTotallyUnimodular_iff_forall_extremePoints` characterizes total unimodularity by
integrality of vertices in the nonnegative orthant. The forward direction uses
`Matrix.IsTotallyUnimodular.integral_of_mem_extremePoints`. For the converse,
`Matrix.exists_mem_extremePoints_of_submatrix_mulVec_eq_intCast` extends a point of a minor
to a vertex using `Matrix.mem_extremePoints_iff_forall_tight`, and
`Matrix.integral_of_submatrix_mulVec_eq_intCast` transfers vertex integrality to that minor.
-/

public section

namespace Matrix

/-- A nonnegative vector `z` on the columns selected by `g` extends by zero to a vertex for
some integer right-hand side if the rows selected by `f` give integer values at `z` and the
restricted matrix acts injectively. -/
theorem exists_mem_extremePoints_of_submatrix_mulVec_eq_intCast
    {m n ι κ : Type*} [Finite m] [Fintype n] [Fintype κ] (A : Matrix m n ℤ)
    (f : ι → m) (g : κ → n) {z : κ → ℝ} (hz : 0 ≤ z) {v : ι → ℤ}
    (hv : (A.submatrix f g).map ((↑) : ℤ → ℝ) *ᵥ z = fun i => (v i : ℝ))
    (hinj : Function.Injective ((A.submatrix f g).map ((↑) : ℤ → ℝ)).mulVec) :
    ∃ b : m → ℤ, Function.extend g z 0 ∈ Set.extremePoints ℝ
      {x : n → ℝ | 0 ≤ x ∧ A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)} := by
  classical
  let A' := A.map ((↑) : ℤ → ℝ)
  let x := Function.extend g z 0
  let b : m → ℤ := fun i => ⌈(A' *ᵥ x) i⌉
  let D : Matrix (m ⊕ n) n ℝ := fromRows A' (-1)
  have hg : Function.Injective g := fun i j hij =>
    (mulVec_injective_iff.1 hinj).injective (funext fun l => by
      simp only [col_apply, map_apply, submatrix_apply, hij])
  have hext (w : κ → ℝ) (i : ι) :
      (A' *ᵥ Function.extend g w 0) (f i) =
        ((A.submatrix f g).map ((↑) : ℤ → ℝ) *ᵥ w) i :=
    congrFun (mulVec_extend_zero hg A' w) (f i)
  have htight (i : ι) : (A' *ᵥ x) (f i) = b (f i) := by
    have hi : (A' *ᵥ x) (f i) = v i := (hext z i).trans (congrFun hv i)
    simp only [b, hi, Int.ceil_intCast]
  have hQ : {y | D *ᵥ y ≤ Sum.elim (fun i => (b i : ℝ)) 0} =
      {y | 0 ≤ y ∧ A' *ᵥ y ≤ fun i => (b i : ℝ)} := by
    ext y
    simp [D, Pi.le_def, Sum.forall, neg_mulVec, and_comm]
  refine ⟨b, hQ ▸ ?_⟩
  have hfeas : x ∈ {y | D *ᵥ y ≤ Sum.elim (fun i => (b i : ℝ)) 0} := by
    suffices hx : x ∈ {y | 0 ≤ y ∧ A' *ᵥ y ≤ fun i => (b i : ℝ)} from hQ.symm ▸ hx
    refine ⟨fun i => ?_, fun i => Int.le_ceil _⟩
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j, rfl⟩ := hi
      simpa only [x, hg.extend_apply, Pi.zero_apply] using hz j
    · simp [x, Function.extend_apply' _ _ _ hi]
  refine (mem_extremePoints_iff_forall_tight hfeas).2 fun c hc => ?_
  -- A direction annihilated by the tight rows vanishes outside the selected columns.
  have hoff (i : n) (hi : ¬∃ j, g j = i) : c i = 0 := by
    simpa [D, neg_mulVec] using hc (Sum.inr i) (by
      simp [D, neg_mulVec, x, Function.extend_apply' _ _ _ hi])
  have hc' : Function.extend g (c ∘ g) 0 = c := by
    funext i
    by_cases hi : ∃ j, g j = i
    · obtain ⟨j, rfl⟩ := hi
      exact hg.extend_apply _ _ _
    · rw [Function.extend_apply' _ _ _ hi]
      exact (hoff i hi).symm
  have hz' : c ∘ g = 0 := hinj (by
    rw [mulVec_zero]
    funext i
    rw [← hext, hc']
    simpa [D] using hc (Sum.inl (f i)) (by simpa [D] using htight i))
  rw [← hc', hz']
  exact Function.extend_const _ 0

/-- If all vertices for integer right-hand sides are integral for `A`, then an integer
right-hand side on selected rows has only integral solutions on selected columns whenever
the restricted matrix acts injectively. -/
theorem integral_of_submatrix_mulVec_eq_intCast
    {m n ι κ : Type*} [Finite m] [Fintype n] [Fintype κ] (A : Matrix m n ℤ)
    (h : ∀ b : m → ℤ, ∀ x ∈ Set.extremePoints ℝ
          {x : n → ℝ | 0 ≤ x ∧ A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)},
        ∀ j, ∃ k : ℤ, x j = k)
    (f : ι → m) (g : κ → n) {y : κ → ℝ} {v : ι → ℤ}
    (hy : (A.submatrix f g).map ((↑) : ℤ → ℝ) *ᵥ y = fun i => (v i : ℝ))
    (hinj : Function.Injective ((A.submatrix f g).map ((↑) : ℤ → ℝ)).mulVec) :
    ∃ w : κ → ℤ, y = fun i => (w i : ℝ) := by
  classical
  -- Translate the real solution by an integer vector into the nonnegative orthant.
  let u : κ → ℤ := fun i => ⌈-y i⌉
  let z : κ → ℝ := y + fun i => (u i : ℝ)
  let B := A.submatrix f g
  let C := B.map ((↑) : ℤ → ℝ)
  have hz : 0 ≤ z := fun i => by
    have hu : -y i ≤ (u i : ℝ) := Int.le_ceil _
    exact neg_le_iff_add_nonneg'.1 hu
  have hv : C *ᵥ z = fun i => ((v + B *ᵥ u) i : ℝ) := by
    simp only [z, mulVec_add]
    rw [hy, map_intCast_mulVec]
    exact funext fun i => (Int.cast_add ..).symm
  have hg : Function.Injective g := fun i j hij =>
    (mulVec_injective_iff.1 hinj).injective (funext fun l => by
      simp only [col_apply, map_apply, submatrix_apply, hij])
  obtain ⟨b, hb⟩ := A.exists_mem_extremePoints_of_submatrix_mulVec_eq_intCast f g hz hv hinj
  choose w hw using fun i => h b _ hb (g i)
  refine ⟨fun i => w i - u i, funext fun i => ?_⟩
  rw [Int.cast_sub]
  exact eq_sub_of_add_eq ((hg.extend_apply z 0 i).symm.trans (hw i))

/-- The Hoffman–Kruskal theorem: an integer matrix `A` is totally unimodular exactly when,
for every integer right-hand side `b`, every vertex of `{x | 0 ≤ x ∧ A x ≤ b}` is integral.
See Schrijver, *A Course in Combinatorial Optimization*, Corollary 8.2a. -/
theorem isTotallyUnimodular_iff_forall_extremePoints {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) :
    A.IsTotallyUnimodular ↔
      ∀ b : m → ℤ, ∀ x ∈ Set.extremePoints ℝ
          {x : n → ℝ | 0 ≤ x ∧ A.map ((↑) : ℤ → ℝ) *ᵥ x ≤ fun i => (b i : ℝ)},
        ∀ j, ∃ k : ℤ, x j = k := by
  classical
  constructor
  · intro hA b x hx
    let D : Matrix (m ⊕ n) n ℤ := fromRows A (-1)
    let d : m ⊕ n → ℤ := Sum.elim b 0
    have hD : D.IsTotallyUnimodular := hA.fromRows_unitlike fun _ j =>
      ⟨j, .neg, funext fun k => by by_cases h : j = k <;> simp [h]⟩
    have hP : {y | D.map ((↑) : ℤ → ℝ) *ᵥ y ≤ fun i => (d i : ℝ)} =
        {y | 0 ≤ y ∧ A.map ((↑) : ℤ → ℝ) *ᵥ y ≤ fun i => (b i : ℝ)} := by
      ext y
      simp [D, d, fromRows_map, Matrix.map_neg, neg_mulVec, Pi.le_def, Sum.forall, and_comm]
    exact hD.integral_of_mem_extremePoints (hP.symm ▸ hx)
  · intro h k f g _ _
    let B := A.submatrix f g
    by_cases hB : B.det = 0
    · exact ⟨0, by simpa using hB.symm⟩
    -- Solve over the reals, then use vertex integrality to descend the solution to integers.
    have hunit : IsUnit B.det := by
      rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
      intro v
      let C := B.map ((↑) : ℤ → ℝ)
      have hC : IsUnit C := (isUnit_iff_isUnit_det C).2 (isUnit_det_map_intCast hB)
      obtain ⟨y, hy : C *ᵥ y = fun i => (v i : ℝ)⟩ :=
        mulVec_surjective_iff_isUnit.2 hC (fun i => (v i : ℝ))
      obtain ⟨w, hw⟩ := A.integral_of_submatrix_mulVec_eq_intCast h f g
        hy (mulVec_injective_iff_isUnit.2 hC)
      rw [hw, map_intCast_mulVec] at hy
      exact ⟨w, funext fun i => by exact_mod_cast congrFun hy i⟩
    rcases Int.isUnit_iff.1 hunit with hB | hB
    · exact ⟨1, by simpa using hB.symm⟩
    · exact ⟨-1, by simpa using hB.symm⟩

end Matrix

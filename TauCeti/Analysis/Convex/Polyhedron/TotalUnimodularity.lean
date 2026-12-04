/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.Polyhedron.IntegralVertex
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import TauCeti.LinearAlgebra.Matrix.ColumnRowPartitioned
import TauCeti.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.LinearAlgebra.Matrix.MulVec
import TauCeti.Logic.Function.Extend

/-!
# The Hoffman–Kruskal theorem

The theorem
`Matrix.isTotallyUnimodular_iff_forall_integral_of_mem_extremePoints`
characterizes total unimodularity
by integrality of vertices in the nonnegative orthant. The forward direction uses
`Matrix.IsTotallyUnimodular.integral_of_mem_extremePoints`. For the converse, a nonnegative rational
solution on a minor extends by zero to a vertex over the given ordered field using
`Matrix.mem_extremePoints_iff_forall_tight`, which transfers vertex integrality to the minor.
-/

public section

namespace Matrix

/-- A nonnegative rational vector `z` on the columns selected by `g` extends by zero to a
vertex over `𝕜` for some integer right-hand side if the rows selected by `f` give integer
values at `z` and the restricted matrix acts injectively over `𝕜`. The latter hypothesis
also forces the column map `g` to be injective. -/
private theorem exists_mem_extremePoints_of_submatrix_mulVec_eq_intCast
    {m n ι κ 𝕜 : Type*} [Finite m] [Fintype n] [Fintype κ]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (A : Matrix m n ℤ)
    (f : ι → m) (g : κ → n) {z : κ → ℚ} (hz : 0 ≤ z) {v : ι → ℤ}
    (hv : (A.submatrix f g).map ((↑) : ℤ → ℚ) *ᵥ z = fun i => (v i : ℚ))
    (hinj : Function.Injective ((A.submatrix f g).map ((↑) : ℤ → 𝕜)).mulVec) :
    Function.Injective g ∧ ∃ b : m → ℤ,
      (fun i => ((Function.extend g z 0 i : ℚ) : 𝕜)) ∈ Set.extremePoints 𝕜
        {x : n → 𝕜 | 0 ≤ x ∧ A.map ((↑) : ℤ → 𝕜) *ᵥ x ≤ fun i => (b i : 𝕜)} := by
  classical
  let A' := A.map ((↑) : ℤ → 𝕜)
  let Aq := A.map ((↑) : ℤ → ℚ)
  let xq := Function.extend g z 0
  let x : n → 𝕜 := fun i => (xq i : 𝕜)
  let b : m → ℤ := fun i => ⌈(Aq *ᵥ xq) i⌉
  let D : Matrix (m ⊕ n) n 𝕜 := fromRows A' (-1)
  have hcol : Function.Injective (A'.submatrix f g).col := by
    rw [submatrix_map]
    exact (mulVec_injective_iff.1 hinj).injective
  have hg : Function.Injective g := fun i j hij =>
    hcol (by rw [col_submatrix A' f g i, col_submatrix A' f g j, hij])
  have hcast (i : m) : ((Aq *ᵥ xq) i : 𝕜) = (A' *ᵥ x) i := by
    simpa only [Aq, A', x, map_map, Function.comp_def, Rat.coe_castHom, Rat.cast_intCast]
      using (Rat.castHom 𝕜).map_mulVec Aq xq i
  have htight (i : ι) : (A' *ᵥ x) (f i) = b (f i) := by
    have hi : (Aq *ᵥ xq) (f i) = v i := by
      have hi' : (Aq *ᵥ xq) (f i) = (Aq.submatrix f g *ᵥ z) i :=
        congrFun (mulVec_extend_zero hg Aq z) (f i)
      rw [hi']
      dsimp only [Aq]
      rw [submatrix_map, hv]
    simp only [← hcast, b, hi, Int.ceil_intCast, Rat.cast_intCast]
  have hQ : {y | D *ᵥ y ≤ Sum.elim (fun i => (b i : 𝕜)) 0} =
      {y | 0 ≤ y ∧ A' *ᵥ y ≤ fun i => (b i : 𝕜)} :=
    A'.setOf_fromRows_neg_one_mulVec_le _
  refine ⟨hg, b, hQ ▸ ?_⟩
  have hfeas : x ∈ {y | D *ᵥ y ≤ Sum.elim (fun i => (b i : 𝕜)) 0} := by
    suffices hx : x ∈ {y | 0 ≤ y ∧ A' *ᵥ y ≤ fun i => (b i : 𝕜)} from hQ.symm ▸ hx
    refine ⟨fun i => Rat.cast_nonneg.2 (Function.extend_nonneg hz le_rfl i), fun i => ?_⟩
    rw [← hcast, Rat.cast_le_intCast]
    exact Int.le_ceil _
  refine (mem_extremePoints_iff_forall_tight hfeas).2 fun c hc => ?_
  -- A direction annihilated by the tight rows vanishes outside the selected columns.
  have hoff (i : n) (hi : ¬∃ j, g j = i) : c i = 0 := by
    simpa [D, neg_mulVec] using hc (Sum.inr i) (by
      simp [D, neg_mulVec, x, xq, Function.extend_apply' _ _ _ hi])
  have hc' : Function.extend g (c ∘ g) 0 = c :=
    Function.extend_comp_eq_of_forall_notMem_range fun i hi => hoff i hi
  have hz' : c ∘ g = 0 := hinj (by
    rw [mulVec_zero, ← submatrix_map]
    funext i
    have hi : (A' *ᵥ Function.extend g (c ∘ g) 0) (f i) = (A'.submatrix f g *ᵥ (c ∘ g)) i :=
      congrFun (mulVec_extend_zero hg A' (c ∘ g)) (f i)
    rw [← hi, hc']
    simpa [D] using hc (Sum.inl (f i)) (by simpa [D] using htight i))
  rw [← hc', hz']
  exact Function.extend_const _ 0

/-- If all vertices for integer right-hand sides are integral for `A` over `𝕜`, then an
integer right-hand side on selected rows has only integral rational solutions on selected
columns whenever the restricted matrix acts injectively over `𝕜`. -/
private theorem integral_of_submatrix_mulVec_eq_intCast
    {m n ι κ 𝕜 : Type*} [Finite m] [Fintype n] [Fintype κ]
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] (A : Matrix m n ℤ)
    (h : ∀ b : m → ℤ, ∀ x ∈ Set.extremePoints 𝕜
          {x : n → 𝕜 | 0 ≤ x ∧ A.map ((↑) : ℤ → 𝕜) *ᵥ x ≤ fun i => (b i : 𝕜)},
        ∀ j, ∃ k : ℤ, x j = k)
    (f : ι → m) (g : κ → n) {y : κ → ℚ} {v : ι → ℤ}
    (hy : (A.submatrix f g).map ((↑) : ℤ → ℚ) *ᵥ y = fun i => (v i : ℚ))
    (hinj : Function.Injective ((A.submatrix f g).map ((↑) : ℤ → 𝕜)).mulVec) :
    ∃ w : κ → ℤ, y = fun i => (w i : ℚ) := by
  -- Translate over ℚ, so the ceilings do not require a floor ring structure on 𝕜.
  let u : κ → ℤ := fun i => ⌈-y i⌉
  let z : κ → ℚ := y + fun i => (u i : ℚ)
  let B := A.submatrix f g
  let C := B.map ((↑) : ℤ → ℚ)
  have hz : 0 ≤ z := fun i => by
    have hu : -y i ≤ (u i : ℚ) := Int.le_ceil _
    exact neg_le_iff_add_nonneg'.1 hu
  have hv : C *ᵥ z = fun i => ((v + B *ᵥ u) i : ℚ) := by
    simp only [z, mulVec_add]
    rw [hy, map_intCast_mulVec]
    exact funext fun i => (Int.cast_add ..).symm
  obtain ⟨hg, b, hb⟩ := A.exists_mem_extremePoints_of_submatrix_mulVec_eq_intCast f g hz hv hinj
  choose w hw using fun i => h b _ hb (g i)
  refine ⟨fun i => w i - u i, funext fun i => ?_⟩
  have hzi := hw i
  rw [hg.extend_apply z 0 i] at hzi
  have hi : z i = (w i : ℚ) := Rat.cast_injective (α := 𝕜) (by rwa [Rat.cast_intCast])
  rw [Int.cast_sub]
  exact eq_sub_of_add_eq hi

/-- The Hoffman–Kruskal theorem: an integer matrix `A` is totally unimodular exactly when,
for every integer right-hand side `b`, every vertex of `{x | 0 ≤ x ∧ A x ≤ b}` is integral.
This holds over any linearly ordered field `𝕜`.
See Schrijver, *A Course in Combinatorial Optimization*, Corollary 8.2a for the real case. -/
theorem isTotallyUnimodular_iff_forall_integral_of_mem_extremePoints
    {m n : Type*} [Finite m] [Fintype n]
    (A : Matrix m n ℤ) (𝕜 : Type*)
    [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜] :
    A.IsTotallyUnimodular ↔
      ∀ b : m → ℤ, ∀ x ∈ Set.extremePoints 𝕜
          {x : n → 𝕜 | 0 ≤ x ∧ A.map ((↑) : ℤ → 𝕜) *ᵥ x ≤ fun i => (b i : 𝕜)},
        ∀ j, ∃ k : ℤ, x j = k := by
  classical
  constructor
  · intro hA b x hx
    let D : Matrix (m ⊕ n) n ℤ := fromRows A (-1)
    let d : m ⊕ n → ℤ := Sum.elim b 0
    have hD : D.IsTotallyUnimodular := hA.fromRows_unitlike fun _ j =>
      ⟨j, .neg, funext fun k => by by_cases h : j = k <;> simp [h]⟩
    have hd : (fun i => (d i : 𝕜)) = Sum.elim (fun i => (b i : 𝕜)) 0 := by
      funext i
      cases i <;> simp [d]
    have hP : {y | D.map ((↑) : ℤ → 𝕜) *ᵥ y ≤ fun i => (d i : 𝕜)} =
        {y | 0 ≤ y ∧ A.map ((↑) : ℤ → 𝕜) *ᵥ y ≤ fun i => (b i : 𝕜)} := by
      dsimp only [D]
      rw [hd, fromRows_map, Matrix.map_neg _ Int.cast_neg,
        Matrix.map_one _ Int.cast_zero Int.cast_one]
      exact (A.map ((↑) : ℤ → 𝕜)).setOf_fromRows_neg_one_mulVec_le _
    exact hD.integral_of_mem_extremePoints (hP.symm ▸ hx)
  · intro h k f g _ _
    let B := A.submatrix f g
    by_cases hB : B.det = 0
    · exact ⟨0, by simpa using hB.symm⟩
    -- Solve over the field, then use vertex integrality to descend the solution to integers.
    have hunit : IsUnit B.det := by
      rw [← isUnit_iff_isUnit_det, ← mulVec_surjective_iff_isUnit]
      intro v
      let C := B.map ((↑) : ℤ → ℚ)
      have hC : IsUnit C := (isUnit_iff_isUnit_det C).2 (isUnit_det_map_intCast hB)
      have hC' : IsUnit (B.map ((↑) : ℤ → 𝕜)) :=
        (isUnit_iff_isUnit_det _).2 (isUnit_det_map_intCast hB)
      obtain ⟨y, hy : C *ᵥ y = fun i => (v i : ℚ)⟩ :=
        mulVec_surjective_iff_isUnit.2 hC (fun i => (v i : ℚ))
      obtain ⟨w, hw⟩ := A.integral_of_submatrix_mulVec_eq_intCast h f g
        hy (mulVec_injective_iff_isUnit.2 hC')
      rw [hw, map_intCast_mulVec] at hy
      exact ⟨w, funext fun i => by exact_mod_cast congrFun hy i⟩
    rcases Int.isUnit_iff.1 hunit with hB | hB
    · exact ⟨1, by simpa using hB.symm⟩
    · exact ⟨-1, by simpa using hB.symm⟩

end Matrix

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.OperatorMonotone.Continuity
import TauCeti.Analysis.Matrix.Order

/-!
# Operator monotone versus operator concave on the half-line

A function `f` that is operator monotone on `[0, ∞)` is operator concave there, and a
function bounded below on `[0, ∞)` that is operator concave there is operator monotone there. So
for functions bounded below on `[0, ∞)`, in particular for nonnegative ones, the two notions agree.

## Main results

* `TauCeti.IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc`: an operator monotone
  function `f` on `[0, ∞)` with `f 0 ≥ 0` satisfies `Kᴴ f(A) K ≤ f(Kᴴ A K)` for every
  contraction `K` and every positive semidefinite `A`.
* `TauCeti.IsOperatorMonotoneOn.isOperatorConcaveOn`: operator monotone implies operator concave
  on `[0, ∞)`.
* `TauCeti.IsMatrixConvexOn.isMatrixMonotoneOn_of_bddBelow`: at a fixed matrix order `d`, if `-f`
  is matrix convex and `f` is bounded below on `[0, ∞)`, then `f` is matrix monotone there.
* `TauCeti.IsOperatorConcaveOn.isOperatorMonotoneOn`: operator concave implies operator monotone
  on `[0, ∞)`, for `f` bounded below there.
* `TauCeti.isOperatorMonotoneOn_Ici_iff_isOperatorConcaveOn`: the equivalence, for `f`
  bounded below on `[0, ∞)`.

## The argument

Monotone implies concave. By Davis's isometry criterion
(`TauCeti.isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le`) it suffices to show
`Vᴴ f(A) V ≤ f(Vᴴ A V)` for an isometry `V` and positive semidefinite `A`. Let `P = V Vᴴ`,
`Q = 1 - P`, and for `s ≠ 0` let `R = s P - s⁻¹ Q` and `B = A + Rᴴ A R ≥ A`. Then
`B V = V ((1 + s²) Vᴴ A V)`, so `B` maps the range of `V` into itself, and the functional calculus
preserves this intertwining: `Vᴴ f(A) V ≤ Vᴴ f(B) V = f((1 + s²) Vᴴ A V)`. Let `s → 0`: `f` is
continuous on `(0, ∞)` (`TauCeti.IsMatrixMonotoneOn.continuousAt`), and scaling fixes the
eigenvalue `0`, so no continuity at `0` is needed.

Concave implies monotone. For `0 ≤ A ≤ B` and `0 < λ < 1`, write
`B = λ A + (1 - λ) C` with `C = A + (1 - λ)⁻¹ (B - A) ≥ 0`. If `f ≥ b`, concavity gives
`λ f(A) + (1 - λ) b I ≤ f(B)`. Letting `λ → 1` gives `f(A) ≤ f(B)` without continuity. The matrix
order is fixed throughout.

## References

* R. Bhatia, *Matrix Analysis*, Graduate Texts in Mathematics 169, Springer (1997),
  Theorem V.2.5, p. 120.
* B. Simon, *Loewner's Theorem on Monotone Matrix Functions*, Grundlehren der mathematischen
  Wissenschaften 354, Springer (2019), Theorem 10.2, p. 108, and Theorem 10.8, p. 110.
-/

public section

open Matrix Set Filter Topology
open scoped MatrixOrder ComplexOrder

namespace TauCeti

variable {f : ℝ → ℝ} {n : Type*} [Fintype n] [DecidableEq n]

/-- **Operator monotone implies operator concave on the half-line.** A function that is
operator monotone on `[0, ∞)` is operator concave on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.isOperatorConcaveOn (hf : IsOperatorMonotoneOn f (Ici 0)) :
    IsOperatorConcaveOn f (Ici 0) := by
  rw [isOperatorConcaveOn_iff, isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le]
  intro m n _ _ _ _ A hA hAI V hV
  simp only [cfc_neg, Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff]
  have hC : (Vᴴ * A * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  have hC0 : 0 ≤ Vᴴ * A * V := by
    simpa using V.conjTranspose_mul_mul_le_conjTranspose_mul_mul hA0
  have hCI : spectrum ℝ (Vᴴ * A * V) ⊆ Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hC0 ht
  have hlim : Tendsto (fun s : ℝ ↦ cfc f ((1 + s ^ 2) • (Vᴴ * A * V))) (𝓝[≠] 0)
      (𝓝 (cfc f (Vᴴ * A * V))) := by
    have hc (t : ℝ) (ht : t ∈ spectrum ℝ (Vᴴ * A * V)) (ht0 : t ≠ 0) : ContinuousAt f t :=
      (hf.isMatrixMonotoneOn 2).continuousAt le_rfl
        (Ici_mem_nhds (lt_of_le_of_ne (mem_Ici.1 (hCI ht)) ht0.symm))
    refine (tendsto_matrix_cfc_smul_nhds_one hc).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).const_add 1
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  -- Compare with `B ≥ A`, which maps the range of `V` into itself.
  obtain ⟨B, hAB, hBV⟩ := V.exists_le_mul_eq_mul_smul hA0 hV hs
  have hB0 : 0 ≤ B := hA0.trans hAB
  have hBI : spectrum ℝ B ⊆ Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hB0 ht
  have hcfc := hB0.isSelfAdjoint.isHermitian.cfc_mul_eq_mul_cfc (hC.smul (.all _)) hBV f
  calc Vᴴ * cfc f A * V ≤ Vᴴ * cfc f B * V :=
        V.conjTranspose_mul_mul_le_conjTranspose_mul_mul (hf.cfc_le_cfc hAI hBI hAB)
    _ = _ := by rw [Matrix.mul_assoc, hcfc, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- **The contraction inequality for operator monotone functions.** An operator monotone function
`f` on `[0, ∞)` with `f 0 ≥ 0` satisfies `Kᴴ f(A) K ≤ f(Kᴴ A K)` for every rectangular
contraction `K` (`Kᴴ K ≤ 1`) and every Hermitian `A` with spectrum in `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc
    (hf : IsOperatorMonotoneOn f (Ici 0)) (hf0 : 0 ≤ f 0)
    {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hAI : spectrum ℝ A ⊆ Ici 0) {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K) :=
  hf.isOperatorConcaveOn.conjTranspose_mul_cfc_mul_le_cfc_of_conjTranspose_mul_self_le_one
    self_mem_Ici hf0 hA hAI hK

/-- **Matrix concave implies matrix monotone of the same order on the half-line.** If `f` is
bounded below on `[0, ∞)` and `-f` is matrix convex of order `d` there, then `f` is matrix
monotone of order `d` on `[0, ∞)`. -/
theorem IsMatrixConvexOn.isMatrixMonotoneOn_of_bddBelow {d : ℕ}
    (hf : IsMatrixConvexOn d (fun x ↦ -f x) (Ici 0)) (hbdd : BddBelow (f '' Ici 0)) :
    IsMatrixMonotoneOn d f (Ici 0) := by
  obtain ⟨b, hb⟩ := hbdd
  refine isMatrixMonotoneOn_iff.2 ?_
  intro A B hA _ hAI _ hAB
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  -- The lower bound contributes a term that vanishes as `λ → 1`.
  have key : ∀ l ∈ Ioo (0 : ℝ) 1,
      l • cfc f A + (1 - l) • algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b ≤ cfc f B := by
    intro l hl
    set C := A + (1 - l)⁻¹ • (B - A)
    have hl1 : 1 - l ≠ 0 := (sub_pos.2 hl.2).ne'
    have hC0 : 0 ≤ C := add_nonneg hA0
      (smul_nonneg (inv_nonneg.mpr (sub_pos.2 hl.2).le) (sub_nonneg.2 hAB))
    have hCI : spectrum ℝ C ⊆ Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hC0 ht
    have hconc := hf.cfc_one_sub_smul_add_smul_le hA hC0.isSelfAdjoint.isHermitian hAI hCI
      (t := 1 - l) ⟨(sub_pos.2 hl.2).le, by linarith [hl.1]⟩
    simp only [cfc_neg, smul_neg, ← neg_add, neg_le_neg_iff] at hconc
    have hlB : (1 - (1 - l)) • A + (1 - l) • C = B := by
      rw [smul_add, smul_inv_smul₀ hl1]
      module
    rw [hlB, sub_sub_cancel] at hconc
    have hbound : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b ≤ cfc f C :=
      algebraMap_le_cfc f b C (fun t ht ↦ hb ⟨t, hCI ht, rfl⟩)
        (C.finite_real_spectrum.continuousOn _) hC0.isSelfAdjoint
    refine le_trans (add_le_add le_rfl ?_) hconc
    exact smul_le_smul_of_nonneg_left hbound (sub_pos.2 hl.2).le
  have hlimA : Tendsto (fun l : ℝ ↦
      l • cfc f A + (1 - l) • algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b)
      (𝓝[<] 1) (𝓝 (cfc f A)) := by
    simpa using (((tendsto_id (x := 𝓝 (1 : ℝ))).smul_const (cfc f A)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).smul_const
        (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b))).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto hlimA
    (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) key)

/-- **Operator concave implies operator monotone on the half-line.** A function that is
bounded below and operator concave on `[0, ∞)` is operator monotone on `[0, ∞)`. -/
theorem IsOperatorConcaveOn.isOperatorMonotoneOn (hf : IsOperatorConcaveOn f (Ici 0))
    (hbdd : BddBelow (f '' Ici 0)) :
    IsOperatorMonotoneOn f (Ici 0) :=
  isOperatorMonotoneOn_iff.2 fun d ↦
    ((isOperatorConcaveOn_iff.1 hf).isMatrixConvexOn d).isMatrixMonotoneOn_of_bddBelow hbdd

/-- **Operator monotone equals operator concave on the half-line** for functions bounded below:
such an `f` is operator monotone on `[0, ∞)` if and only if it is operator concave on
`[0, ∞)`. -/
theorem isOperatorMonotoneOn_Ici_iff_isOperatorConcaveOn (hbdd : BddBelow (f '' Ici 0)) :
    IsOperatorMonotoneOn f (Ici 0) ↔ IsOperatorConcaveOn f (Ici 0) :=
  ⟨fun hf ↦ hf.isOperatorConcaveOn, fun hf ↦ hf.isOperatorMonotoneOn hbdd⟩

end TauCeti

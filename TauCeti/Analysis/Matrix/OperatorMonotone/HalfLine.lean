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

A function `f` that is operator monotone on `[0, ∞)` is operator concave there, and a continuous
function bounded below on `[0, ∞)` that is operator concave there is operator monotone there. So
for continuous nonnegative functions on `[0, ∞)` the two notions agree.

## Main results

* `TauCeti.IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc`: an operator monotone
  function `f` on `[0, ∞)` with `f 0 ≥ 0` satisfies `Kᴴ f(A) K ≤ f(Kᴴ A K)` for every
  contraction `K` and every positive semidefinite `A`.
* `TauCeti.IsOperatorMonotoneOn.isOperatorConcaveOn`: operator monotone implies operator concave
  on `[0, ∞)`.
* `TauCeti.IsOperatorConcaveOn.isOperatorMonotoneOn`: operator concave implies operator monotone
  on `[0, ∞)`, for continuous `f` bounded below there.
* `TauCeti.isOperatorMonotoneOn_Ici_iff_isOperatorConcaveOn`: the equivalence.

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
`λ B = λ A + (1 - λ) C` with `C = λ / (1 - λ) (B - A) ≥ 0`. When `f ≥ 0`, concavity gives
`λ f(A) ≤ f(λ B)`, and `λ → 1` gives `f(A) ≤ f(B)` by continuity. More generally, if `f ≥ b`,
the same argument gives `λ f(A) + (1 - λ) b I ≤ f(λ B)` and the extra term tends to zero.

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

/-- The dilation step: for an isometry `V`, a positive semidefinite `A` and `s ≠ 0`, there is a
matrix `B ≥ A` with `B V = V ((1 + s²) Vᴴ A V)`, namely `B = A + Rᴴ A R` with
`R = s V Vᴴ - s⁻¹ (1 - V Vᴴ)`. -/
private theorem exists_le_mul_eq_mul_smul {m : Type*} [Fintype m]
    {A : Matrix m m ℂ} (hA0 : 0 ≤ A) {V : Matrix m n ℂ} (hV : Vᴴ * V = 1) {s : ℝ} (hs : s ≠ 0) :
    ∃ B, A ≤ B ∧ B * V = V * ((1 + s ^ 2) • (Vᴴ * A * V)) := by
  classical
  set P : Matrix m m ℂ := V * Vᴴ with hP
  set R : Matrix m m ℂ := s • P - s⁻¹ • (1 - P) with hR
  have hPV : P * V = V := by rw [hP, Matrix.mul_assoc, hV, Matrix.mul_one]
  have hRV : R * V = s • V := by
    simp [hR, Matrix.sub_mul, Matrix.smul_mul, hPV]
  have hRs : star R = R := by
    simp [hR, hP, star_eq_conjTranspose]
  refine ⟨A + star R * A * R, le_add_of_nonneg_right (star_left_conjugate_nonneg hA0 R), ?_⟩
  have hRAV : R * (A * V) = s • (P * (A * V)) - s⁻¹ • (A * V - P * (A * V)) := by
    simp only [hR, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  calc (A + star R * A * R) * V = A * V + s • (R * (A * V)) := by
        simp only [Matrix.add_mul, hRs, Matrix.mul_assoc, hRV, Matrix.mul_smul]
    _ = (1 + s ^ 2) • (P * (A * V)) := by
        rw [hRAV]
        match_scalars <;> field_simp <;> ring
    _ = V * ((1 + s ^ 2) • (Vᴴ * A * V)) := by
        simp only [hP, Matrix.mul_assoc, Matrix.mul_smul]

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
    have hc : ContinuousOn f (Ioi 0) := fun x hx ↦
      ((hf.isMatrixMonotoneOn 2).continuousAt le_rfl (Ici_mem_nhds hx)).continuousWithinAt
    refine (tendsto_matrix_cfc_smul_nhds_one hc hCI).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).const_add 1
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  -- Compare with `B ≥ A`, which maps the range of `V` into itself.
  obtain ⟨B, hAB, hBV⟩ := exists_le_mul_eq_mul_smul hA0 hV hs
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
    Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K) := by
  exact hf.isOperatorConcaveOn.conjTranspose_mul_cfc_mul_le_cfc_of_conjTranspose_mul_self_le_one
    self_mem_Ici hf0 hA hAI hK

/-- **Operator concave implies operator monotone on the half-line.** A function that is
continuous, bounded below and operator concave on `[0, ∞)` is operator monotone on `[0, ∞)`. -/
theorem IsOperatorConcaveOn.isOperatorMonotoneOn (hf : IsOperatorConcaveOn f (Ici 0))
    (hc : ContinuousOn f (Ici 0)) (hbdd : BddBelow (f '' Ici 0)) :
    IsOperatorMonotoneOn f (Ici 0) := by
  obtain ⟨b, hb⟩ := hbdd
  refine isOperatorMonotoneOn_iff.2 fun d ↦ isMatrixMonotoneOn_iff.2 ?_
  intro A B hA _ hAI hBI hAB
  -- The lower bound contributes a term that vanishes as `λ → 1`.
  have key : ∀ l ∈ Ioo (0 : ℝ) 1,
      l • cfc f A + (1 - l) • algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b ≤ cfc f (l • B) := by
    intro l hl
    set C := (l / (1 - l)) • (B - A)
    have hl1 : 1 - l ≠ 0 := (sub_pos.2 hl.2).ne'
    have hC0 : 0 ≤ C := smul_nonneg (div_nonneg hl.1.le (sub_pos.2 hl.2).le) (sub_nonneg.2 hAB)
    have hCI : spectrum ℝ C ⊆ Ici 0 := fun _ ht ↦ spectrum_nonneg_of_nonneg hC0 ht
    have hconc := hf.le_cfc_one_sub_smul_add_smul hA hC0.isSelfAdjoint.isHermitian hAI hCI
      (t := 1 - l) ⟨(sub_pos.2 hl.2).le, by linarith [hl.1]⟩
    have hlB : (1 - (1 - l)) • A + (1 - l) • C = l • B := by
      rw [smul_smul, mul_div_cancel₀ _ hl1, sub_sub_cancel, smul_sub]
      abel
    rw [hlB, sub_sub_cancel] at hconc
    have hbound : algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b ≤ cfc f C :=
      algebraMap_le_cfc f b C (fun t ht ↦ hb ⟨t, hCI ht, rfl⟩)
        (C.finite_real_spectrum.continuousOn _) hC0.isSelfAdjoint
    refine le_trans (add_le_add le_rfl ?_) hconc
    exact smul_le_smul_of_nonneg_left hbound (sub_pos.2 hl.2).le
  have hlim : Tendsto (fun l : ℝ ↦ cfc f (l • B)) (𝓝[<] 1) (𝓝 (cfc f B)) :=
    (tendsto_matrix_cfc_smul_nhds_one (hc.mono Ioi_subset_Ici_self) hBI).mono_left
      nhdsWithin_le_nhds
  have hlimA : Tendsto (fun l : ℝ ↦
      l • cfc f A + (1 - l) • algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b)
      (𝓝[<] 1) (𝓝 (cfc f A)) := by
    simpa using (((tendsto_id (x := 𝓝 (1 : ℝ))).smul_const (cfc f A)).add
      (((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_id).smul_const
        (algebraMap ℝ (Matrix (Fin d) (Fin d) ℂ) b))).mono_left nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlimA hlim
    (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) key)

/-- **Operator monotone equals operator concave on the half-line** for continuous nonnegative
functions: such an `f` is operator monotone on `[0, ∞)` if and only if it is operator concave on
`[0, ∞)`. -/
theorem isOperatorMonotoneOn_Ici_iff_isOperatorConcaveOn (hc : ContinuousOn f (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 ≤ f t) :
    IsOperatorMonotoneOn f (Ici 0) ↔ IsOperatorConcaveOn f (Ici 0) :=
  ⟨fun hf ↦ hf.isOperatorConcaveOn, fun hf ↦ hf.isOperatorMonotoneOn hc
    ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hpos t ht⟩⟩

end TauCeti

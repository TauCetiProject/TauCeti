/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.OperatorMonotone.Basic
import TauCeti.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import TauCeti.Analysis.Matrix.FunctionalCalculus
import TauCeti.Analysis.Matrix.OperatorJensen
import TauCeti.Analysis.Matrix.Order

/-!
# Operator monotone versus operator concave on the half-line

A continuous function `f` on `[0, ∞)` that is operator monotone there is operator concave there,
and a continuous function `f ≥ 0` on `[0, ∞)` that is operator concave there is operator monotone
there. So for continuous nonnegative functions on `[0, ∞)` the two notions agree.

## Main results

* `TauCeti.IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc`: an operator monotone function
  `f` on `[0, ∞)` with `f 0 ≥ 0` satisfies `Kᴴ f(A) K ≤ f(Kᴴ A K)` for every contraction `K` and
  every positive semidefinite `A`.
* `TauCeti.IsOperatorMonotoneOn.isOperatorConcaveOn`: operator monotone implies operator concave
  on `[0, ∞)`, for continuous `f`.
* `TauCeti.IsOperatorConcaveOn.isOperatorMonotoneOn`: operator concave implies operator monotone
  on `[0, ∞)`, for continuous `f ≥ 0`.
* `TauCeti.isOperatorMonotoneOn_Ici_iff_isOperatorConcaveOn`: the equivalence.

## The argument

Monotone implies concave. By Davis's isometry criterion
(`TauCeti.isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le`) it suffices to show
`Vᴴ f(A) V ≤ f(Vᴴ A V)` for an isometry `V` and positive semidefinite `A`. Let `P = V Vᴴ`,
`Q = 1 - P`, and for `s ≠ 0` let `R = s P - s⁻¹ Q` and `B = A + Rᴴ A R ≥ A`. Then
`B V = V ((1 + s²) Vᴴ A V)`, so `B` maps the range of `V` into itself, and the functional calculus
preserves this intertwining: `Vᴴ f(A) V ≤ Vᴴ f(B) V = f((1 + s²) Vᴴ A V)`. Let `s → 0` and use the
continuity of `f`.

Concave implies monotone. For `0 ≤ A ≤ B` and `0 < λ < 1`, write
`λ B = λ A + (1 - λ) C` with `C = λ / (1 - λ) (B - A) ≥ 0`; concavity and `f(C) ≥ 0` give
`λ f(A) ≤ f(λ B)`, and `λ → 1` gives `f(A) ≤ f(B)` by continuity.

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

/-- For a function `f` continuous on `[0, ∞)` and a square matrix `A` with real spectrum in
`[0, ∞)`, `cfc f (c • A) → cfc f A` as `c → 1`. (For a non-Hermitian `A` both sides are the junk
value `0` near `c = 1`.) -/
theorem tendsto_cfc_smul_nhds_one {𝕜 : Type*} [RCLike 𝕜] (hc : ContinuousOn f (Ici 0))
    {A : Matrix n n 𝕜} (hAI : spectrum ℝ A ⊆ Ici 0) :
    Tendsto (fun c : ℝ ↦ cfc f (c • A)) (𝓝 1) (𝓝 (cfc f A)) := by
  by_cases hA : IsSelfAdjoint A
  swap
  · -- Near `c = 1`, `c • A` is not self-adjoint either.
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ne_nhds one_ne_zero] with c hc0
    have hcA : ¬IsSelfAdjoint (c • A) := fun h ↦ hA <| by
      simpa [smul_smul, inv_mul_cancel₀ hc0] using (IsSelfAdjoint.all c⁻¹).smul h
    rw [cfc_apply_of_not_predicate A hA, cfc_apply_of_not_predicate _ hcA]
  have heq (c : ℝ) : cfc f (c • A) = cfc (fun t ↦ f (c * t)) A :=
    (cfc_comp_const_mul c f A ((A.finite_real_spectrum.image _).continuousOn _) hA).symm
  simp_rw [heq]
  refine tendsto_cfc_fun_of_finite_spectrum A.finite_real_spectrum fun t ht ↦ ?_
  have ht0 : (0 : ℝ) ≤ t := hAI ht
  have hlim : Tendsto (fun c : ℝ ↦ c * t) (𝓝 1) (𝓝[Ici 0] t) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · simpa using (tendsto_id (x := 𝓝 (1 : ℝ))).mul_const t
    · filter_upwards [lt_mem_nhds one_pos] with c hc
      exact mul_nonneg hc.le ht0
  exact (hc t ht0).tendsto.comp hlim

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
    rw [hR, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, hPV,
      sub_self, smul_zero, sub_zero]
  have hRs : star R = R := by
    rw [hR, star_sub, star_smul, star_smul, star_sub, star_one, hP, star_eq_conjTranspose,
      conjTranspose_mul, conjTranspose_conjTranspose, star_trivial, star_trivial]
  refine ⟨A + star R * A * R, le_add_of_nonneg_right (star_left_conjugate_nonneg hA0 R), ?_⟩
  have hRAV : R * (A * V) = s • (P * (A * V)) - s⁻¹ • (A * V - P * (A * V)) := by
    rw [hR, Matrix.sub_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul]
  calc (A + star R * A * R) * V = A * V + s • (R * (A * V)) := by
        rw [Matrix.add_mul, hRs, Matrix.mul_assoc (R * A) R V, hRV, Matrix.mul_smul,
          Matrix.mul_assoc R A V]
    _ = (1 + s ^ 2) • (P * (A * V)) := by
        rw [hRAV, smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hs, one_smul, add_smul,
          one_smul, sq]
        abel
    _ = V * ((1 + s ^ 2) • (Vᴴ * A * V)) := by
        rw [hP, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_smul]

/-- **Operator monotone implies operator concave on the half-line.** A function that is
continuous and operator monotone on `[0, ∞)` is operator concave on `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.isOperatorConcaveOn (hf : IsOperatorMonotoneOn f (Ici 0))
    (hc : ContinuousOn f (Ici 0)) : IsOperatorConcaveOn f (Ici 0) := by
  rw [isOperatorConcaveOn_iff, isOperatorConvexOn_iff_forall_cfc_conjTranspose_mul_mul_le]
  intro m n _ _ _ _ A hA hAI V hV
  rw [cfc_neg, cfc_neg, Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff]
  have hC : (Vᴴ * A * V).IsHermitian := isHermitian_conjTranspose_mul_mul V hA
  have hA0 : 0 ≤ A := (StarOrderedRing.nonneg_iff_spectrum_nonneg A hA.isSelfAdjoint).2 hAI
  have hCI : spectrum ℝ (Vᴴ * A * V) ⊆ Ici 0 :=
    (StarOrderedRing.nonneg_iff_spectrum_nonneg _ hC.isSelfAdjoint).1
      (by simpa using V.conjTranspose_mul_mul_le_conjTranspose_mul_mul hA0)
  have hlim : Tendsto (fun s : ℝ ↦ cfc f ((1 + s ^ 2) • (Vᴴ * A * V))) (𝓝[≠] 0)
      (𝓝 (cfc f (Vᴴ * A * V))) := by
    refine (tendsto_cfc_smul_nhds_one hc hCI).comp (tendsto_nhdsWithin_of_tendsto_nhds ?_)
    simpa using ((tendsto_id (x := 𝓝 (0 : ℝ))).pow 2).const_add 1
  refine ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun s hs ↦ ?_)
  -- Compare with `B ≥ A`, which maps the range of `V` into itself.
  obtain ⟨B, hAB, hBV⟩ := exists_le_mul_eq_mul_smul hA0 hV hs
  have hB0 : 0 ≤ B := hA0.trans hAB
  have hBI : spectrum ℝ B ⊆ Ici 0 := fun t ht ↦
    (StarOrderedRing.nonneg_iff_spectrum_nonneg B hB0.isSelfAdjoint).1 hB0 t ht
  have hcfc := hB0.isSelfAdjoint.isHermitian.cfc_mul_eq_mul_cfc (hC.smul (.all _)) hBV f
  calc Vᴴ * cfc f A * V ≤ Vᴴ * cfc f B * V :=
        V.conjTranspose_mul_mul_le_conjTranspose_mul_mul (hf.cfc_le_cfc hAI hBI hAB)
    _ = _ := by rw [Matrix.mul_assoc, hcfc, ← Matrix.mul_assoc, hV, Matrix.one_mul]

/-- **The contraction inequality for operator monotone functions.** An operator monotone function
`f` on `[0, ∞)` that is continuous there with `f 0 ≥ 0` satisfies `Kᴴ f(A) K ≤ f(Kᴴ A K)` for every
rectangular contraction `K` (`Kᴴ K ≤ 1`) and every Hermitian `A` with spectrum in `[0, ∞)`. -/
theorem IsOperatorMonotoneOn.conjTranspose_mul_cfc_mul_le_cfc
    (hf : IsOperatorMonotoneOn f (Ici 0)) (hc : ContinuousOn f (Ici 0)) (hf0 : 0 ≤ f 0)
    {m : Type*} [Fintype m] [DecidableEq m] {A : Matrix m m ℂ} (hA : A.IsHermitian)
    (hAI : spectrum ℝ A ⊆ Ici 0) {K : Matrix m n ℂ} (hK : Kᴴ * K ≤ 1) :
    Kᴴ * cfc f A * K ≤ cfc f (Kᴴ * A * K) := by
  have h := (isOperatorConcaveOn_iff.1 (hf.isOperatorConcaveOn hc)
    ).cfc_conjTranspose_mul_mul_le_of_conjTranspose_mul_self_le_one self_mem_Ici
    (neg_nonpos.2 hf0) hA hAI hK
  rwa [cfc_neg, cfc_neg, Matrix.mul_neg, Matrix.neg_mul, neg_le_neg_iff] at h

/-- **Operator concave implies operator monotone on the half-line.** A function `f ≥ 0` that is
continuous and operator concave on `[0, ∞)` is operator monotone on `[0, ∞)`. -/
theorem IsOperatorConcaveOn.isOperatorMonotoneOn (hf : IsOperatorConcaveOn f (Ici 0))
    (hc : ContinuousOn f (Ici 0)) (hpos : ∀ t, 0 ≤ t → 0 ≤ f t) :
    IsOperatorMonotoneOn f (Ici 0) := by
  refine isOperatorMonotoneOn_iff.2 fun d ↦ isMatrixMonotoneOn_iff.2 ?_
  intro A B hA _ hAI hBI hAB
  -- For `0 < λ < 1`, `λ • cfc f A ≤ cfc f (λ • B)`.
  have key : ∀ l ∈ Ioo (0 : ℝ) 1, l • cfc f A ≤ cfc f (l • B) := by
    intro l hl
    set C := (l / (1 - l)) • (B - A)
    have hl1 : 1 - l ≠ 0 := (sub_pos.2 hl.2).ne'
    have hC0 : 0 ≤ C := smul_nonneg (div_nonneg hl.1.le (sub_pos.2 hl.2).le) (sub_nonneg.2 hAB)
    have hCI : spectrum ℝ C ⊆ Ici 0 := fun t ht ↦
      (StarOrderedRing.nonneg_iff_spectrum_nonneg C hC0.isSelfAdjoint).1 hC0 t ht
    have hconc := hf.le_cfc_one_sub_smul_add_smul hA hC0.isSelfAdjoint.isHermitian hAI hCI
      (t := 1 - l) ⟨(sub_pos.2 hl.2).le, by linarith [hl.1]⟩
    have hlB : (1 - (1 - l)) • A + (1 - l) • C = l • B := by
      rw [smul_smul, mul_div_cancel₀ _ hl1, sub_sub_cancel, smul_sub]
      abel
    rw [hlB, sub_sub_cancel] at hconc
    exact (le_add_of_nonneg_right (smul_nonneg (sub_pos.2 hl.2).le
      (cfc_nonneg fun t ht ↦ hpos t (hCI ht)))).trans hconc
  have hlim : Tendsto (fun l : ℝ ↦ cfc f (l • B)) (𝓝[<] 1) (𝓝 (cfc f B)) :=
    (tendsto_cfc_smul_nhds_one hc hBI).mono_left nhdsWithin_le_nhds
  have hlimA : Tendsto (fun l : ℝ ↦ l • cfc f A) (𝓝[<] 1) (𝓝 (cfc f A)) := by
    simpa using ((tendsto_id (x := 𝓝 (1 : ℝ))).smul_const (cfc f A)).mono_left
      nhdsWithin_le_nhds
  exact le_of_tendsto_of_tendsto hlimA hlim
    (Filter.mem_of_superset (Ioo_mem_nhdsLT one_pos) key)

/-- **Operator monotone equals operator concave on the half-line** for continuous nonnegative
functions: such an `f` is operator monotone on `[0, ∞)` if and only if it is operator concave on
`[0, ∞)`. -/
theorem isOperatorMonotoneOn_Ici_iff_isOperatorConcaveOn (hc : ContinuousOn f (Ici 0))
    (hpos : ∀ t, 0 ≤ t → 0 ≤ f t) :
    IsOperatorMonotoneOn f (Ici 0) ↔ IsOperatorConcaveOn f (Ici 0) :=
  ⟨fun hf ↦ hf.isOperatorConcaveOn hc, fun hf ↦ hf.isOperatorMonotoneOn hc hpos⟩

end TauCeti

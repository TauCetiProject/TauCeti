/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.ProjectionFamily.Basic
public import TauCeti.Analysis.Normed.Module.RademacherSum.Duality
import Mathlib.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.BoundedCoefficients

/-!
# Adjoint randomized tests for projection decompositions

An upper estimate for finite adjoint Rademacher sums supplies the lower estimate for finite
primal sums, by dual pairing and Hölder's inequality. Together with a primal upper estimate
and density of the component ranges, it implies an unconditional decomposition. The
endpoint at exponent one uses the maximum over the finite dual sign cube.

The projections may have arbitrary ranks and the index set may be arbitrary. In particular,
the criterion applies to ordered Schauder decompositions, without reflexivity assumptions.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Section 4.1, pp. 277–280.
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators NNReal

namespace TauCeti.ProjectionFamily

variable {ι 𝕜 E : Type*} [DecidableEq ι] [RCLike 𝕜] [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  (D : ProjectionFamily ι 𝕜 E)

/-- An upper adjoint moment estimate gives a lower primal estimate with the same constant. -/
theorem norm_partialSum_le_of_adjoint_rademacher_bound {p q : ℝ}
    (hpq : p.HolderConjugate q) (s : Finset ι) {B : ℝ≥0}
    (hB : ∀ f : StrongDual 𝕜 E,
      rademacherMoment q (fun i : s ↦ f.comp (D.component i)) ≤ B * ‖f‖) (x : E) :
    ‖D.partialSum s x‖ ≤ B * rademacherMoment p (fun i : s ↦ D.component i x) := by
  apply NormedSpace.norm_le_dual_bound 𝕜 _
    (mul_nonneg B.coe_nonneg (rademacherMoment_nonneg _ _))
  intro f
  have h := norm_sum_apply_le_rademacherMoment_mul hpq
    (fun i : s ↦ f.comp (D.component i)) (fun i : s ↦ D.component i x)
  simp only [ContinuousLinearMap.comp_apply, D.component_component, ite_true,
    ← map_sum] at h
  rw [sum_coe_sort s (fun i ↦ D.component i x), ← partialSum_apply] at h
  exact h.trans ((mul_le_mul_of_nonneg_right (hB f) (rademacherMoment_nonneg _ _)).trans_eq
    (by ring))

/-- At exponent one, the finite dual sign maximum gives the lower primal estimate. -/
theorem norm_partialSum_le_of_adjoint_sign_bound (s : Finset ι) {B : ℝ≥0}
    (hB : ∀ (f : StrongDual 𝕜 E) (ε : s → ℤˣ),
      ‖∑ i : s, ε i • f.comp (D.component i)‖ ≤ B * ‖f‖) (x : E) :
    ‖D.partialSum s x‖ ≤ B * rademacherMoment 1 (fun i : s ↦ D.component i x) := by
  apply NormedSpace.norm_le_dual_bound 𝕜 _
    (mul_nonneg B.coe_nonneg (rademacherMoment_nonneg _ _))
  intro f
  have h := norm_sum_apply_le_mul_rademacherMoment_one
    (fun i : s ↦ f.comp (D.component i)) (fun i : s ↦ D.component i x) (hB f)
  simp only [ContinuousLinearMap.comp_apply, D.component_component, ite_true,
    ← map_sum] at h
  rw [sum_coe_sort s (fun i ↦ D.component i x), ← partialSum_apply] at h
  exact h.trans_eq (by ring)

/-- Primal and adjoint upper moment bounds imply unconditionality when finite component sums
are dense. Completeness is not needed. -/
theorem unconditional_of_dense_of_adjoint_rademacher_bounds {p q : ℝ}
    (hpq : p.HolderConjugate q) (hd : Dense D.finiteSumsOfRanges) {A B : ℝ≥0}
    (hA : ∀ (s : Finset ι) (x : E),
      rademacherMoment p (fun i : s ↦ D.component i x) ≤ A * ‖x‖)
    (hB : ∀ (s : Finset ι) (f : StrongDual 𝕜 E),
      rademacherMoment q (fun i : s ↦ f.comp (D.component i)) ≤ B * ‖f‖) :
    D.Unconditional := by
  apply D.unconditional_of_dense_of_bound hd (C := B * A)
  intro s
  apply (D.partialSum s).opNorm_le_bound (by positivity)
  intro x
  exact (D.norm_partialSum_le_of_adjoint_rademacher_bound hpq s (hB s) x).trans
    ((mul_le_mul_of_nonneg_left (hA s x) B.coe_nonneg).trans_eq (by ring))

/-- The endpoint primal first-moment and adjoint sign bounds imply unconditionality, without
completeness, when finite component sums are dense. -/
theorem unconditional_of_dense_of_adjoint_sign_bounds (hd : Dense D.finiteSumsOfRanges)
    {A B : ℝ≥0}
    (hA : ∀ (s : Finset ι) (x : E),
      rademacherMoment 1 (fun i : s ↦ D.component i x) ≤ A * ‖x‖)
    (hB : ∀ (s : Finset ι) (f : StrongDual 𝕜 E) (ε : s → ℤˣ),
      ‖∑ i : s, ε i • f.comp (D.component i)‖ ≤ B * ‖f‖) : D.Unconditional := by
  apply D.unconditional_of_dense_of_bound hd (C := B * A)
  intro s
  apply (D.partialSum s).opNorm_le_bound (by positivity)
  intro x
  exact (D.norm_partialSum_le_of_adjoint_sign_bound s (hB s) x).trans
    ((mul_le_mul_of_nonneg_left (hA s x) B.coe_nonneg).trans_eq (by ring))

variable {D} in
/-- An unconditional decomposition has an upper primal moment bound and a uniform upper
bound for dual signed sums. The dual bound needs no reflexivity of the underlying space. -/
theorem Unconditional.exists_rademacher_adjoint_sign_bounds [CompleteSpace E]
    (hD : D.Unconditional) {p : ℝ} (hp : 0 < p) :
    ∃ A B : ℝ≥0,
      (∀ (s : Finset ι) (x : E),
        rademacherMoment p (fun i : s ↦ D.component i x) ≤ A * ‖x‖) ∧
      (∀ (s : Finset ι) (f : StrongDual 𝕜 E) (ε : s → ℤˣ),
        ‖∑ i : s, ε i • f.comp (D.component i)‖ ≤ B * ‖f‖) := by
  obtain ⟨C, hC⟩ := hD.exists_norm_partialSum_le
  have hC₀ : 0 ≤ C := (norm_nonneg _).trans (hC ∅)
  let K : ℝ≥0 := ⟨4 * C, by positivity⟩
  have hK : (K : ℝ) = 4 * C := rfl
  have hT (s : Finset ι) (ε : s → ℤˣ) : ‖∑ i : s, ε i • D.component i‖ ≤ K := by
    let a : ι → 𝕜 := fun i ↦ if hi : i ∈ s then ((ε ⟨i, hi⟩ : ℤ) : 𝕜) else 0
    have ha (i : ι) (hi : i ∈ s) : ‖a i‖ ≤ 1 := by
      rcases Int.units_eq_one_or (ε ⟨i, hi⟩) with h | h <;> simp [a, hi, h]
    have heq : ∑ i : s, ε i • D.component i = ∑ i ∈ s, a i • D.component i := by
      calc
        _ = ∑ i : s, a i • D.component i := by
          apply sum_congr rfl
          intro i _
          simp [a, i.property, Units.smul_def, Int.cast_smul_eq_zsmul]
        _ = _ := sum_coe_sort s (fun i ↦ a i • D.component i)
    rw [heq, hK]
    simpa only [mul_one] using norm_sum_smul_le_four_mul (s := s) (v := D.component)
      (fun t _ ↦ by simpa only [D.partialSum_def] using hC t) zero_le_one ha
  refine ⟨K, K, ?_, ?_⟩
  · intro s x
    apply rademacherMoment_le_of_rpow_le hp (by positivity)
    apply expect_le univ_nonempty
    intro ε _
    apply Real.rpow_le_rpow (norm_nonneg _) ?_ hp.le
    simpa only [sum_apply, smul_apply, Units.smul_def] using
      (∑ i : s, ε i • D.component i).le_of_opNorm_le (hT s ε) x
  · intro s f ε
    have heq : (∑ i : s, ε i • f.comp (D.component i)) =
        f.comp (∑ i : s, ε i • D.component i) := by
      ext x
      simp [Units.smul_def]
    rw [heq]
    exact (f.opNorm_comp_le _).trans ((mul_le_mul_of_nonneg_left (hT s ε)
      (norm_nonneg f)).trans_eq (by ring))

/-- A complete real or complex space has an unconditional projection decomposition exactly
when the finite component sums are dense and both the primal and dual randomized upper bounds
hold at conjugate finite exponents. -/
theorem unconditional_iff_dense_and_adjoint_rademacher_bounds [CompleteSpace E] {p q : ℝ}
    (hpq : p.HolderConjugate q) :
    D.Unconditional ↔ Dense D.finiteSumsOfRanges ∧ ∃ A B : ℝ≥0,
      (∀ (s : Finset ι) (x : E),
        rademacherMoment p (fun i : s ↦ D.component i x) ≤ A * ‖x‖) ∧
      (∀ (s : Finset ι) (f : StrongDual 𝕜 E),
        rademacherMoment q (fun i : s ↦ f.comp (D.component i)) ≤ B * ‖f‖) := by
  constructor
  · intro hD
    obtain ⟨A, B, hA, hB⟩ := hD.exists_rademacher_adjoint_sign_bounds hpq.pos
    refine ⟨hD.dense, A, B, hA, fun s f ↦ ?_⟩
    apply rademacherMoment_le_of_rpow_le hpq.symm.pos (by positivity)
    exact expect_le univ_nonempty fun ε _ ↦
      Real.rpow_le_rpow (norm_nonneg _) (hB s f ε) hpq.symm.pos.le
  · rintro ⟨hd, A, B, hA, hB⟩
    exact D.unconditional_of_dense_of_adjoint_rademacher_bounds hpq hd hA hB

/-- The endpoint adjoint criterion: the primal first moment and the maximum of the finite dual
signed-sum norms replace the two conjugate moment estimates. -/
theorem unconditional_iff_dense_and_adjoint_sign_bounds [CompleteSpace E] :
    D.Unconditional ↔ Dense D.finiteSumsOfRanges ∧ ∃ A B : ℝ≥0,
      (∀ (s : Finset ι) (x : E),
        rademacherMoment 1 (fun i : s ↦ D.component i x) ≤ A * ‖x‖) ∧
      (∀ (s : Finset ι) (f : StrongDual 𝕜 E) (ε : s → ℤˣ),
        ‖∑ i : s, ε i • f.comp (D.component i)‖ ≤ B * ‖f‖) := by
  exact ⟨fun hD ↦ ⟨hD.dense, hD.exists_rademacher_adjoint_sign_bounds zero_lt_one⟩,
    fun ⟨hd, A, B, hA, hB⟩ ↦ D.unconditional_of_dense_of_adjoint_sign_bounds hd hA hB⟩

end TauCeti.ProjectionFamily

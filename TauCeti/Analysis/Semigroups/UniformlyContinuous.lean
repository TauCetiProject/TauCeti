/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
public import TauCeti.Analysis.Semigroups.Generator.Closed
import TauCeti.Analysis.Normed.Operator.LinearPMap.ClosedGraph

/-!
# Uniformly continuous semigroups

This file proves the bounded-generator characterization of uniformly continuous semigroups. In
the standard semigroup terminology, "uniformly continuous" means that the semigroup is continuous
in operator norm (it does not mean uniform continuity on the unbounded time interval).

For the nontrivial direction, operator-norm continuity makes the normalized local orbit average

`B_t = t⁻¹ ∫₀ᵗ S(s) ds`

arbitrarily close to the identity for small positive `t`. Hence `B_t` is invertible. Its range is
contained in the generator domain by the local-orbit integral identity, so that domain is all of
the Banach space. Conversely, a full-domain generator is bounded by the closed graph theorem, and
generator uniqueness identifies the semigroup with its operator exponential.

## Main results

* `StronglyContinuousSemigroup.domain_eq_top_of_continuousAt_zero`: operator-norm continuity at
  zero implies that the generator has full domain.
* `StronglyContinuousSemigroup.domain_eq_top_iff_exists_eq_ofBounded`: the generator has full
  domain exactly when the semigroup is `t ↦ exp (t • A)` for a bounded operator `A`.
* `StronglyContinuousSemigroup.continuousAt_zero_iff_domain_eq_top`: operator-norm continuity at
  zero is equivalent to boundedness of the generator.
* `StronglyContinuousSemigroup.continuous_iff_domain_eq_top`: operator-norm continuity is
  equivalent to boundedness of the generator.

## References

* K.-J. Engel and R. Nagel, *One-Parameter Semigroups for Linear Evolution Equations*,
  Theorem I.3.7.
-/

public section

noncomputable section

open MeasureTheory NormedSpace

namespace TauCeti.Semigroups

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

namespace StronglyContinuousSemigroup

private theorem normalizedIntegral_sub_one_eq (S : StronglyContinuousSemigroup X)
    {t : ℝ} (ht : 0 < t) (hint : IntervalIntegrable S.realOperator volume 0 t) :
    t⁻¹ • (∫ s in (0 : ℝ)..t, S.realOperator s) - 1 =
      t⁻¹ • ∫ s in (0 : ℝ)..t, (S.realOperator s - 1) := by
  rw [intervalIntegral.integral_sub hint (continuous_const.intervalIntegrable 0 t),
    intervalIntegral.integral_const, smul_sub, smul_smul, sub_zero,
    inv_mul_cancel₀ ht.ne', one_smul]

omit [CompleteSpace X] in
/-- **A step of a semigroup is short when the semigroup is near the identity at the step's
length.** For `a ≤ b`, if the operator norm at `a` is at most `C` and `S (b - a)` is within `ε / C`
of the identity, then `S b` and `S a` are within `ε`. -/
private theorem dist_lt_of_le_of_norm_sub_one_lt (S : StronglyContinuousSemigroup X) {a b : NNReal}
    (hab : a ≤ b) {C ε : ℝ} (hSa : ‖S a‖ ≤ C)
    (hgap : ‖S (b - a) - 1‖ < ε / C) : dist (S b) (S a) < ε := by
  -- `C` is positive: it dominates a norm, and it cannot vanish or `ε / C` would too
  have hpos : 0 < ε / C := (norm_nonneg _).trans_lt hgap
  have hC : 0 < C := ((norm_nonneg (S a)).trans hSa).lt_of_ne' (by rintro rfl; simp at hpos)
  rw [dist_eq_norm, S.sub_eq_comp_sub_one_of_le hab]
  calc
    ‖(S a).comp (S (b - a) - 1)‖
        ≤ ‖S a‖ * ‖S (b - a) - 1‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ < C * (ε / C) := mul_lt_mul' hSa hgap (norm_nonneg _) hC
    _ = ε := by field_simp

private theorem continuous_of_continuousAt_zero (S : StronglyContinuousSemigroup X)
    (hS : ContinuousAt (fun t : NNReal ↦ S t) 0) : Continuous fun t : NNReal ↦ S t := by
  obtain ⟨ω, M, hb⟩ := S.existsGrowthBound
  rw [continuous_iff_continuousAt]
  intro t₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let C := max ‖S t₀‖ (M * Real.exp (max ω 0 * t₀)) + 1
  have hC : 0 < C := by
    dsimp [C]
    positivity
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hS (ε / C) (div_pos hε hC)
  refine ⟨δ, hδ, fun t ht ↦ ?_⟩
  -- continuity at zero bounds the gap to the identity over the elapsed time, in either order
  have hgap : ∀ a b : NNReal, a ≤ b → dist b a < δ → ‖S (b - a) - 1‖ < ε / C := fun a b hab hd => by
    simpa only [S.map_zero, ContinuousLinearMap.one_def, dist_eq_norm] using
      hsmall (by simpa [NNReal.dist_eq, NNReal.coe_sub hab] using hd)
  rcases le_total t₀ t with ht₀t | htt₀
  · exact S.dist_lt_of_le_of_norm_sub_one_lt ht₀t
      (by dsimp [C]; linarith [le_max_left ‖S t₀‖ (M * Real.exp (max ω 0 * t₀))])
      (hgap t₀ t ht₀t ht)
  · have hSt : ‖S t‖ ≤ C := by
      have hbt : ‖S t‖ ≤ M * Real.exp (max ω 0 * t₀) := by
        rw [← S.realOperator_coe]
        exact hb.norm_le_mul_exp_max_zero_mul_of_le t.val_nonneg (by exact_mod_cast htt₀)
      dsimp [C]
      linarith [le_max_right ‖S t₀‖ (M * Real.exp (max ω 0 * t₀))]
    rw [dist_comm]
    exact S.dist_lt_of_le_of_norm_sub_one_lt htt₀ hSt
      (hgap t t₀ htt₀ (by rwa [dist_comm]))

omit [CompleteSpace X] in
/-- **A norm-continuous semigroup stays within any prescribed distance of the identity on a short
enough initial interval.** -/
private theorem exists_pos_forall_norm_realOperator_sub_one_le
    (S : StronglyContinuousSemigroup X)
    (hreal : ContinuousAt (fun t : ℝ ↦ S.realOperator t) 0) {c : ℝ} (hc : 0 < c) :
    ∃ t : ℝ, 0 < t ∧ ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖S.realOperator s - 1‖ ≤ c := by
  obtain ⟨δ, hδ, hsmall⟩ := Metric.continuousAt_iff.mp hreal c hc
  refine ⟨δ / 2, half_pos hδ, fun s hs ↦ ?_⟩
  rw [Set.uIoc_of_le (half_pos hδ).le] at hs
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1.le]
    exact hs.2.trans_lt (half_lt_self hδ)
  simpa only [S.realOperator_zero, ContinuousLinearMap.one_def, dist_eq_norm] using
    (hsmall hsδ).le

/-- **The normalized local orbit average inherits any uniform bound on the orbit's distance to
the identity.** -/
private theorem norm_normalizedIntegral_sub_one_le (S : StronglyContinuousSemigroup X)
    {t c : ℝ} (ht : 0 < t) (hint : IntervalIntegrable S.realOperator volume 0 t)
    (hnorm : ∀ s ∈ Set.uIoc (0 : ℝ) t, ‖S.realOperator s - 1‖ ≤ c) :
    ‖t⁻¹ • (∫ s in (0 : ℝ)..t, S.realOperator s) - 1‖ ≤ c := by
  rw [S.normalizedIntegral_sub_one_eq ht hint, norm_smul, Real.norm_eq_abs, abs_inv,
    abs_of_pos ht]
  calc
    t⁻¹ * ‖∫ s in (0 : ℝ)..t, (S.realOperator s - 1)‖
        ≤ t⁻¹ * (c * |t - 0|) := by
          gcongr
          exact intervalIntegral.norm_integral_le_of_norm_le_const hnorm
    _ = c := by
          simp only [sub_zero, abs_of_pos ht]
          field_simp

/-- If a strongly continuous semigroup is continuous in operator norm at zero, then every vector
lies in the domain of its generator. -/
theorem domain_eq_top_of_continuousAt_zero (S : StronglyContinuousSemigroup X)
    (hS : ContinuousAt (fun t : NNReal ↦ S t) 0) : S.domain = ⊤ := by
  have hS' := S.continuous_of_continuousAt_zero hS
  have hreal : Continuous fun t : ℝ ↦ S.realOperator t :=
    (hS'.comp continuous_real_toNNReal).congr fun t ↦ (S.realOperator_def t).symm
  obtain ⟨t, ht, hnorm⟩ :=
    S.exists_pos_forall_norm_realOperator_sub_one_le hreal.continuousAt (c := 1 / 2) (by norm_num)
  have hint : IntervalIntegrable S.realOperator volume 0 t := hreal.intervalIntegrable 0 t
  have hB : ‖t⁻¹ • (∫ s in (0 : ℝ)..t, S.realOperator s) - 1‖ < 1 :=
    (S.norm_normalizedIntegral_sub_one_le ht hint hnorm).trans_lt (by norm_num)
  have hBunit : IsUnit (t⁻¹ • ∫ s in (0 : ℝ)..t, S.realOperator s) := by
    have hone_sub : ‖1 - t⁻¹ • (∫ s in (0 : ℝ)..t, S.realOperator s)‖ < 1 := by
      rwa [norm_sub_rev]
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one hone_sub
  apply top_unique
  intro y _
  obtain ⟨x, hx⟩ := (ContinuousLinearMap.isUnit_iff_bijective.mp hBunit).2 y
  rw [← hx]
  have horbit : (∫ s in (0 : ℝ)..t, S.realOperator s) x =
      ∫ s in Set.Ioc 0 t, S.realOperator s x := by
    rw [ContinuousLinearMap.intervalIntegral_apply hint, intervalIntegral.integral_of_le ht.le]
  rw [smul_apply, horbit]
  exact S.domain.smul_mem t⁻¹ (S.integral_orbit_mem_domain x t)

/-- If a strongly continuous semigroup is continuous in operator norm, then every vector lies in
the domain of its generator. -/
theorem domain_eq_top_of_continuous (S : StronglyContinuousSemigroup X)
    (hS : Continuous fun t : NNReal ↦ S t) : S.domain = ⊤ :=
  S.domain_eq_top_of_continuousAt_zero hS.continuousAt

/-- The generator of a strongly continuous semigroup has full domain if and only if the semigroup
is the operator exponential `t ↦ exp (t • A)` of a bounded operator `A`. -/
theorem domain_eq_top_iff_exists_eq_ofBounded (S : StronglyContinuousSemigroup X) :
    S.domain = ⊤ ↔ ∃ A : X →L[ℝ] X, S = ofBounded A := by
  refine ⟨fun hS ↦ ?_, ?_⟩
  · obtain ⟨A, hgen⟩ := S.isClosed_generator.exists_continuousLinearMap_eq_toPMap_of_domain_eq_top
      (S.generator_domain.trans hS)
    exact ⟨A, S.eq_ofBounded_of_generator_eq A hgen⟩
  · rintro ⟨A, rfl⟩
    exact ofBounded_domain_eq_top A

/-- A strongly continuous semigroup is continuous in operator norm at zero if and only if its
generator has full domain. Equivalently, the generator is a bounded operator and the semigroup is
its operator exponential. -/
theorem continuousAt_zero_iff_domain_eq_top (S : StronglyContinuousSemigroup X) :
    ContinuousAt (fun t : NNReal ↦ S t) 0 ↔ S.domain = ⊤ := by
  constructor
  · exact S.domain_eq_top_of_continuousAt_zero
  · intro hS
    obtain ⟨A, rfl⟩ := S.domain_eq_top_iff_exists_eq_ofBounded.mp hS
    exact (ofBounded_continuous A).continuousAt

/-- A strongly continuous semigroup is continuous in operator norm if and only if its generator
has full domain. Equivalently, the generator is a bounded operator and the semigroup is its
operator exponential. -/
theorem continuous_iff_domain_eq_top (S : StronglyContinuousSemigroup X) :
    Continuous (fun t : NNReal ↦ S t) ↔ S.domain = ⊤ := by
  rw [← S.continuousAt_zero_iff_domain_eq_top]
  exact ⟨fun h ↦ h.continuousAt, S.continuous_of_continuousAt_zero⟩

end StronglyContinuousSemigroup

end TauCeti.Semigroups

end

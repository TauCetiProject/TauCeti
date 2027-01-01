/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.TypeCotype.Basic
public import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Scale
public import TauCeti.Probability.RandomSums.CoefficientLaw
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten.Smoothness
import TauCeti.Analysis.Normed.Module.RademacherSum.Smoothness
import TauCeti.Analysis.Normed.Module.TypeCotype.Duality
import TauCeti.Analysis.Normed.Module.TypeCotype.Transport
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.Density
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.FiniteDimensional
import TauCeti.Analysis.OperatorIdeal.Family.Schatten.TracePairing
import TauCeti.Basic.Real.ConjExponents
import TauCeti.Data.ENNReal.Holder
import TauCeti.Probability.RandomSums.Norm.Realification
import TauCeti.Probability.RandomSums.Norm.Semicontinuity

/-!
# Type and cotype of the Schatten classes

Let `S_p = S_p(H, G)` be the Schatten class of operators between two real or complex Hilbert spaces
and let `u` be the unit law of the scalar field, a uniform sign or a uniform phase. For
`1 < p < ∞` the space `S_p` has type `min(p, 2)` and cotype `max(p, 2)`
(`TauCeti.TypeCotype.tau_lt_top_and_cot_lt_top_schattenClass`), as the scalar space `L^p` does. The
bounds on the constants do not depend on `H` and `G`:

* `S_p` has type `p` with constant `1` for `1 ≤ p ≤ 2`
  (`TauCeti.TypeCotype.tau_schattenClass_le_one`);
* `S_p` has type `2` with constant `√(2 (p - 1))` for `2 ≤ p < ∞`, even for the `p`-th moment
  (`TauCeti.TypeCotype.tau_two_schattenClass_le`);
* `S_p` has cotype `p` with constant `1` for `2 ≤ p ≤ ∞`
  (`TauCeti.TypeCotype.cot_schattenClass_le_one`);
* `S_p` has cotype `2` with constant `√(2 / (p - 1))` for `1 < p ≤ 2`, even for the moment of
  order `p` (`TauCeti.TypeCotype.cot_two_schattenClass_le`).

The upper bound for the type `2` constant is `O(√p)` as `p → ∞`, uniformly in `H` and `G`.

## Proofs

The type bounds are inequalities for finitely many operators, so it suffices to prove them for
operators between Euclidean spaces
(`TauCeti.TypeCotype.tau_schattenClass_le_of_forall_euclideanSpace`), and by randomization it
suffices to consider random signs. For `p ≤ 2` the bound then follows from Clarkson's inequality
and induction on the number of operators. For `2 ≤ p < ∞`, reversing one sign gives two sums `A` and
`B`. We use the upper bound on `Λ A (A - B) - Λ B (A - B)` for the additive functionals from
`TauCeti.UnitarilyInvariantSeminorm.exists_schatten_directional_estimate`. The cotype bounds
follow by duality, since the trace pairing embeds `S_p` isometrically into the dual of `S_q` for
the conjugate exponent `q`
(`MeasureTheory.MemLp.cot_schattenClass_map_star_le_tau_schattenClass`).

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 7.1.11, pp. 62–63.
* N. Tomczak-Jaegermann, *The moduli of smoothness and convexity and the Rademacher averages of
  trace classes `S_p` (`1 ≤ p < ∞`)*, Studia Math. **50** (1974), 163–182.
-/

public section

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

namespace TauCeti.TypeCotype

variable {𝕜 : Type*} [RCLike 𝕜] {H G : Type*}
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace 𝕜 G] [CompleteSpace G]
  {u : Measure 𝕜} {p q r s : ℝ≥0∞} [Fact (1 ≤ p)]

/-! ### Reduction to operators between Euclidean spaces -/

/-- A bound for the type constants of the Schatten classes of operators between Euclidean spaces,
uniform in the dimensions, holds for the Schatten class of any two Hilbert spaces. -/
theorem tau_schattenClass_le_of_forall_euclideanSpace [Fact (1 ≤ r)] {C : ℝ≥0∞}
    (h : ∀ m n : ℕ, tau (SchattenClass 𝕜 p (EuclideanSpace 𝕜 (Fin m)) (EuclideanSpace 𝕜 (Fin n)))
      u r s ≤ C) :
    tau (SchattenClass 𝕜 p H G) u r s ≤ C := by
  rcases eq_or_ne C ∞ with rfl | hC
  · exact le_top
  refine tau_le_iff.2 fun k X ↦ ?_
  -- The tuples that satisfy the bound form a closed set.
  have hclosed : IsClosed {X : Fin k → SchattenClass 𝕜 p H G |
      lawNorm u s X ≤ C * ENNReal.ofReal ‖WithLp.toLp r X‖} := by
    have hcont : Continuous fun X : Fin k → SchattenClass 𝕜 p H G ↦
        C * ENNReal.ofReal ‖WithLp.toLp r X‖ :=
      (ENNReal.continuous_const_mul hC).comp <| ENNReal.continuous_ofReal.comp <|
        continuous_norm.comp (PiLp.continuous_toLp r _)
    exact (lowerSemicontinuous_lawNorm u s).isClosed_epigraph.preimage
      (continuous_id.prodMk hcont)
  refine hclosed.closure_subset_iff.2 ?_ (SchattenClass.dense_setOf_exists_schattenClassMap p X)
  rintro _ ⟨m, n, V, W, Y, rfl⟩
  have hnorm : ‖WithLp.toLp r fun i ↦ V.schattenClassMap W (Y i)‖ =
      ‖WithLp.toLp r Y‖ :=
    PiLp.norm_eq_of_forall_norm_eq fun i ↦ LinearIsometry.norm_map _ (Y i)
  rw [Set.mem_ofPred_eq, LinearIsometry.lawNorm_comp, hnorm]
  exact (lawNorm_le_tau_mul Y).trans (by gcongr; exact h m n)

/-! ### Type -/

section FiniteDimensional

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [FiniteDimensional 𝕜 E] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]
  [FiniteDimensional 𝕜 F]

private theorem rademacherMoment_schattenClass_le_norm_toLp (hp : p ≤ 2) {ι : Type*} [Fintype ι]
    [DecidableEq ι] (X : ι → SchattenClass 𝕜 p E F) :
    rademacherMoment p.toReal X ≤ ‖WithLp.toLp p X‖ := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne'
    (ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp)
  refine (Real.rpow_le_rpow_iff (rademacherMoment_nonneg _ _) (norm_nonneg _) hp0).1 ?_
  have h := rademacherMoment_rpow_le_mul_sum_of_forall_two_point hp0 (C := 1)
    (fun A B : SchattenClass 𝕜 p E F ↦ by
      simpa only [SchattenClass.norm_eq_schatten, one_mul,
        OperatorGauge.Carrier.toContinuousLinearMap_add,
        OperatorGauge.Carrier.toContinuousLinearMap_sub, ContinuousLinearMap.toLinearMap_add,
        ContinuousLinearMap.toLinearMap_sub] using
        UnitarilyInvariantSeminorm.schatten_add_rpow_add_schatten_sub_rpow_le hp
          (A.toContinuousLinearMap : E →ₗ[𝕜] F) (B.toContinuousLinearMap : E →ₗ[𝕜] F)) X
  rwa [one_mul, ← PiLp.norm_rpow_eq_sum hp0] at h

private theorem rademacherMoment_schattenClass_le_mul_norm_toLp_two (hp : 2 ≤ p) (hp' : p ≠ ∞)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (X : ι → SchattenClass 𝕜 p E F) :
    rademacherMoment p.toReal X ≤ √(2 * (p.toReal - 1)) * ‖WithLp.toLp 2 X‖ := by
  have hr : 2 ≤ p.toReal := by simpa using ENNReal.toReal_mono hp' hp
  obtain ⟨Λ, hΛ, hΛ'⟩ :=
    UnitarilyInvariantSeminorm.exists_schatten_directional_estimate
      (𝕜 := 𝕜) (E := E) (F := F) hp hp'
  let incl := OperatorGauge.Carrier.toContinuousLinearMapL (schattenOperatorGauge (𝕜 := 𝕜) p E F)
  let φ : SchattenClass 𝕜 p E F →+ (E →ₗ[𝕜] F) :=
    ((ContinuousLinearMap.coeLM 𝕜).comp incl.toLinearMap).toAddMonoidHom
  have hφ (A : SchattenClass 𝕜 p E F) :
      ‖A‖ = UnitarilyInvariantSeminorm.schatten 𝕜 E F p (φ A) := by
    simp [φ, incl, SchattenClass.norm_eq_schatten]
  have h := sq_rademacherMoment_le_of_directional_estimate hr (K := p.toReal - 1) (by linarith)
    (fun A ↦ (Λ (φ A)).comp φ) (fun A ↦ by rw [AddMonoidHom.comp_apply, hΛ, hφ])
    (fun A B ↦ by simpa only [AddMonoidHom.comp_apply, hφ, map_sub] using hΛ' (φ A) (φ B)) X
  refine (sq_le_sq₀ (rademacherMoment_nonneg _ _) (by positivity)).1 ?_
  rwa [mul_pow, Real.sq_sqrt (by linarith), PiLp.norm_sq_eq_of_L2]

end FiniteDimensional

variable [IsProbabilityMeasure u]

/-- **Type of the Schatten classes for `1 ≤ p ≤ 2`**: `S_p` has type `p` with constant `1`. -/
theorem tau_schattenClass_le_one (hu : IsUnitLaw u) (hp : p ≤ 2) :
    tau (SchattenClass 𝕜 p H G) u p p ≤ 1 := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp'
  refine tau_schattenClass_le_of_forall_euclideanSpace fun m n ↦ tau_le_iff.2 fun k X ↦ ?_
  have h := hu.lawNorm_le_ofReal_of_forall_rademacherMoment_le hp0 X fun z hz ↦
    (rademacherMoment_schattenClass_le_norm_toLp hp fun i ↦ z i • X i).trans_eq
      (PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp p X) fun i ↦ by simp [norm_smul, hz])
  rwa [ENNReal.ofReal_toReal hp', ← one_mul (ENNReal.ofReal _)] at h

/-- **Type of the Schatten classes for `2 ≤ p < ∞`**: `S_p` has type `2` with constant
`√(2 (p - 1))`, for the moment of order `p` and hence for every smaller moment. -/
theorem tau_two_schattenClass_le (hu : IsUnitLaw u) (hp : 2 ≤ p) (hp' : p ≠ ∞) :
    tau (SchattenClass 𝕜 p H G) u 2 p ≤ ENNReal.ofReal √(2 * (p.toReal - 1)) := by
  have hp0 : 0 < p.toReal := ENNReal.toReal_pos (one_pos.trans_le Fact.out).ne' hp'
  refine tau_schattenClass_le_of_forall_euclideanSpace fun m n ↦ tau_le_iff.2 fun k X ↦ ?_
  have h := hu.lawNorm_le_ofReal_of_forall_rademacherMoment_le hp0 X fun z hz ↦
    (rademacherMoment_schattenClass_le_mul_norm_toLp_two hp hp' fun i ↦ z i • X i).trans_eq
      (congrArg _ (PiLp.norm_eq_of_forall_norm_eq (y := WithLp.toLp 2 X) fun i ↦ by
        simp [norm_smul, hz]))
  rwa [ENNReal.ofReal_toReal hp', ENNReal.ofReal_mul (Real.sqrt_nonneg _)] at h

/-! ### Cotype by duality -/

/-- **Cotype of a Schatten class from type of the conjugate class.** For conjugate exponents
`p, q`, the cotype constants of `S_p(H, G)` are at most the type constants of `S_q(G, H)` for the
conjugate sequence and moment exponents. The coefficient law on the type side is any centered
probability law of second absolute moment one with finite moments of the two orders, for instance a
normalized Gaussian law when both orders are finite. The cotype side has the conjugate law, which is
the same law if it is invariant under conjugation. -/
theorem _root_.MeasureTheory.MemLp.cot_schattenClass_map_star_le_tau_schattenClass
    [Fact (1 ≤ q)] [p.HolderConjugate q] {r' s' : ℝ≥0∞} [r.HolderConjugate r']
    [s.HolderConjugate s'] (hs : MemLp id s u) (hs' : MemLp id s' u) (hmean : ∫ z, z ∂u = 0)
    (hsecond : ∫ z, ‖z‖ ^ 2 ∂u = 1) :
    cot (SchattenClass 𝕜 p H G) (u.map star) r' s' ≤ tau (SchattenClass 𝕜 q G H) u r s :=
  (SchattenClass.tracePairing p q).cot_le.trans (hs.cot_dual_map_star_le_tau hs' hmean hsecond)

/-- The case of a unit probability law in
`MeasureTheory.MemLp.cot_schattenClass_map_star_le_tau_schattenClass`, with the same law on both
sides. All conjugate moment exponents are allowed, including one and infinity. -/
theorem cot_schattenClass_le_tau_schattenClass_of_isUnitLaw (hu : IsUnitLaw u) [Fact (1 ≤ q)]
    [p.HolderConjugate q] {r' s' : ℝ≥0∞} [r.HolderConjugate r'] [s.HolderConjugate s'] :
    cot (SchattenClass 𝕜 p H G) u r' s' ≤ tau (SchattenClass 𝕜 q G H) u r s := by
  simpa only [hu.map_star_eq] using
    (hu.memLp_id s).cot_schattenClass_map_star_le_tau_schattenClass (H := H) (G := G) (p := p)
      (q := q) (r := r) (r' := r') (hu.memLp_id s') hu.integral_id hu.integral_norm_sq

/-- **Cotype of the Schatten classes for `2 ≤ p ≤ ∞`**: `S_p` has cotype `p` with constant `1`. -/
theorem cot_schattenClass_le_one (hu : IsUnitLaw u) (hp : 2 ≤ p) :
    cot (SchattenClass 𝕜 p H G) u p p ≤ 1 := by
  exact (cot_schattenClass_le_tau_schattenClass_of_isUnitLaw hu (q := p.conjExponent)
    (r := p.conjExponent) (s := p.conjExponent)).trans
      (tau_schattenClass_le_one hu (ENNReal.HolderConjugate.le_two hp))

/-- **Cotype of the Schatten classes for `1 < p ≤ 2`**: `S_p` has cotype `2` with constant
`√(2 / (p - 1))`, for the moment of order `p` and hence for every larger moment. -/
theorem cot_two_schattenClass_le (hu : IsUnitLaw u) (hp₁ : 1 < p) (hp : p ≤ 2) :
    cot (SchattenClass 𝕜 p H G) u 2 p ≤ ENNReal.ofReal √(2 / (p.toReal - 1)) := by
  have hp' : p ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofNat_ne_top hp
  have hq' : p.conjExponent ≠ ∞ := ENNReal.conjExponent_ne_top hp₁
  have hconj := ENNReal.HolderConjugate.toReal_of_ne_top hp' hq' (p := p) (q := p.conjExponent)
  have h := (cot_schattenClass_le_tau_schattenClass_of_isUnitLaw (H := H) (G := G) hu (p := p)
    (q := p.conjExponent) (r := 2) (r' := 2) (s := p.conjExponent) (s' := p)).trans
      (tau_two_schattenClass_le hu (ENNReal.two_le_conjExponent hp) hq')
  -- For conjugate exponents, `q - 1 = 1 / (p - 1)`.
  have hq : p.conjExponent.toReal - 1 = (p.toReal - 1)⁻¹ := by
    rw [← hconj.conjExponent_eq, Real.conjExponent_sub_one hconj.lt]
  rwa [hq, ← div_eq_mul_inv] at h

/-- **Type and cotype of the Schatten classes.** For `1 < p < ∞`, the Schatten class `S_p(H, G)` of
two Hilbert spaces has type `min(p, 2)` and cotype `max(p, 2)`. -/
theorem tau_lt_top_and_cot_lt_top_schattenClass (hu : IsUnitLaw u) (hp₁ : 1 < p) (hp : p < ∞) :
    tau (SchattenClass 𝕜 p H G) u (min p 2) (min p 2) < ∞ ∧
      cot (SchattenClass 𝕜 p H G) u (max p 2) (max p 2) < ∞ := by
  rcases le_total p 2 with h | h
  · rw [min_eq_left h, max_eq_right h]
    exact ⟨(tau_schattenClass_le_one hu h).trans_lt ENNReal.one_lt_top,
      ((cot_anti_moment h).trans (cot_two_schattenClass_le hu hp₁ h)).trans_lt
        ENNReal.ofReal_lt_top⟩
  · rw [min_eq_right h, max_eq_left h]
    exact ⟨((tau_mono_moment h).trans (tau_two_schattenClass_le hu h hp.ne)).trans_lt
      ENNReal.ofReal_lt_top, (cot_schattenClass_le_one hu h).trans_lt ENNReal.one_lt_top⟩

end TauCeti.TypeCotype

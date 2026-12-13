/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Yamabe.Sobolev
public import TauCeti.Geometry.Manifold.Riemannian.Sobolev.Covering
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Isometry
import TauCeti.Geometry.Manifold.Riemannian.Isometry.Curvature

/-!
# The Yamabe quotient under finite Riemannian coverings

Let a finite group `G` act on a Riemannian manifold `M` of dimension `n`, and let `q : M → N` be a
quotient covering map for this action (`IsQuotientCoveringMap q G`) which is a local Riemannian
isometry, such as the projection `Sⁿ → ℝPⁿ` with `|G| = 2`. Pulling back along `q` preserves the
pointwise gradient norm and the scalar curvature, and multiplies integrals by the covering degree
`|G|` (`IsQuotientCoveringMap.integral_comp_riemannianVolume`). The numerator of the Yamabe
quotient therefore scales by `|G|` and its denominator by `|G| ^ (2 / pₙ)`, where
`pₙ = 2 n / (n - 2)`. Since `1 - 2 / pₙ = 2 / n`,

`Q_M(u ∘ q) = |G| ^ (2 / n) Q_N(u)`.

We prove this for `C¹` functions (`TauCeti.Yamabe.yamabeQuotient_comp_of_isQuotientCoveringMap`)
and, on compact manifolds of dimension `n > 2`, for the normalized pullback
`SobolevH1.normalizedPullback` on `H¹`
(`TauCeti.Yamabe.weakYamabeQuotient_normalizedPullback`), which also preserves the weak energy
form (`TauCeti.Yamabe.energyForm_normalizedPullback`). Consequently the Yamabe invariants satisfy

`Y(M) ≤ |G| ^ (2 / n) Y(N)`

(`TauCeti.Yamabe.sInf_weakYamabeQuotient_le_of_isQuotientCoveringMap`). Only an inequality is
claimed: the pullbacks are exactly the deck-invariant elements of `H¹(M)`
(`SobolevH1.mem_range_normalizedPullback_iff`), and the infimum on `M` runs over all of `H¹(M)`.

## References

* J. M. Lee and T. H. Parker, *The Yamabe problem*, Bull. Amer. Math. Soc. 17 (1987), §1–§2 (the
  Yamabe functional and the Yamabe invariant).
-/

public section

open Bundle MeasureTheory Module Set TauCeti.Manifold
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti.Yamabe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  [IsManifold I ∞ M] [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [T2Space N]
  [IsManifold I' ∞ N] [MeasurableSpace N] [BorelSpace N]
  [RiemannianBundle (fun y : N ↦ TangentSpace I' y)]
  [IsContMDiffRiemannianBundle I' ∞ E (fun y : N ↦ TangentSpace I' y)]
  [IsContinuousRiemannianBundle E (fun y : N ↦ TangentSpace I' y)]
  {G : Type*} [Group G] [MulAction G M] [Finite G] {q : M → N}

section Smooth

variable [SigmaCompactSpace M] [SigmaCompactSpace N]

/-- **The Yamabe quotient under a finite covering.** Let `q : M → N` be a finite quotient
covering map for an action of `G` which is a local Riemannian isometry, in dimension `n ≠ 0`.
Then the pullback of a `C¹` function `u` on `N` has Yamabe quotient
`Q_M(u ∘ q) = |G| ^ (2 / n) Q_N(u)`. -/
theorem yamabeQuotient_comp_of_isQuotientCoveringMap (hn : finrank ℝ E ≠ 0)
    (hq : IsQuotientCoveringMap q G) (hf : IsLocalRiemannianIsometry I I' q) {u : N → ℝ}
    (hu : ContMDiff I' 𝓘(ℝ) 1 u) :
    yamabeQuotient I (u ∘ q) =
      (Nat.card G : ℝ) ^ (2 / (finrank ℝ E : ℝ)) * yamabeQuotient I' u := by
  have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  have hS := (CovariantDerivative.leviCivitaConnection I' N).continuous_scalarCurvature
  -- the energy density of `u ∘ q` is the pullback of that of `u`
  have hnum : ∫ x, (conformalCoefficient (finrank ℝ E) * ‖mgradient I (u ∘ q) x‖ ^ 2 +
        (CovariantDerivative.leviCivitaConnection I M).scalarCurvature x * (u ∘ q) x ^ 2)
        ∂riemannianVolume I M =
      Nat.card G * ∫ y, (conformalCoefficient (finrank ℝ E) * ‖mgradient I' u y‖ ^ 2 +
        (CovariantDerivative.leviCivitaConnection I' N).scalarCurvature y * u y ^ 2)
        ∂riemannianVolume I' N := by
    rw [← nsmul_eq_mul, ← hq.integral_comp_riemannianVolume hf.inner_mfderiv
      (f := fun y ↦ conformalCoefficient (finrank ℝ E) * ‖mgradient I' u y‖ ^ 2 +
        (CovariantDerivative.leviCivitaConnection I' N).scalarCurvature y * u y ^ 2)
      ((continuous_const.mul ((continuous_norm_mgradient hu).pow 2)).add
        (hS.mul (hu.continuous.pow 2))).aestronglyMeasurable]
    refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
    simp only [Function.comp_apply, hf.norm_mgradient_comp (hu.mdifferentiable one_ne_zero _),
      hf.scalarCurvature_map]
  have hden : ∫ x, |(u ∘ q) x| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I M =
      Nat.card G * ∫ y, |u y| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I' N := by
    rw [← nsmul_eq_mul]
    exact hq.integral_comp_riemannianVolume hf.inner_mfderiv
      (f := fun y ↦ |u y| ^ criticalExponent (finrank ℝ E))
      ((continuous_abs.comp hu.continuous).measurable.pow_const _).aestronglyMeasurable
  -- and `|G| / |G| ^ (2 / pₙ) = |G| ^ (2 / n)`
  have hexp : (Nat.card G : ℝ) ^ (2 / (finrank ℝ E : ℝ)) =
      Nat.card G / (Nat.card G : ℝ) ^ (2 / criticalExponent (finrank ℝ E)) := by
    rw [← one_sub_two_div_criticalExponent hn, Real.rpow_sub hG, Real.rpow_one]
  rw [yamabeQuotient_def, yamabeQuotient_def, hnum, hden,
    Real.mul_rpow hG.le (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), hexp]
  ring

end Smooth

section Weak

variable [CompactSpace M] [CompactSpace N]

/-- **The weak Yamabe energy form under a finite covering.** The normalized pullback
`J = |G| ^ (-1/2) q^*` along a finite quotient covering map which is a local Riemannian isometry
preserves the weak Yamabe energy form: `E_M(J w, J v) = E_N(w, v)`. -/
@[simp]
theorem energyForm_normalizedPullback (hq : IsQuotientCoveringMap q G)
    (hf : IsLocalRiemannianIsometry I I' q) (w v : SobolevH1 I' N) :
    energyForm I (SobolevH1.normalizedPullback hq hf w) (SobolevH1.normalizedPullback hq hf v) =
      energyForm I' w v := by
  have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  rw [energyForm_apply, energyForm_apply, SobolevH1.dirichletForm_normalizedPullback]
  congr 1
  -- the scalar-curvature density on `M` is `|G|⁻¹` times the pullback of that on `N`
  have hc : (Nat.card G : ℝ) ^ (-(1 / 2 : ℝ)) * (Nat.card G : ℝ) ^ (-(1 / 2 : ℝ)) =
      (Nat.card G : ℝ)⁻¹ := by
    rw [← Real.rpow_add hG, ← Real.rpow_neg_one]
    norm_num
  rw [integral_congr_ae (g := fun x ↦ (Nat.card G : ℝ)⁻¹ *
      ((CovariantDerivative.leviCivitaConnection I' N).scalarCurvature (q x) *
        SobolevH1.toLp w (q x) * SobolevH1.toLp v (q x))), integral_const_mul,
    hq.integral_comp_riemannianVolume hf.inner_mfderiv
      (f := fun y ↦ (CovariantDerivative.leviCivitaConnection I' N).scalarCurvature y *
        SobolevH1.toLp w y * SobolevH1.toLp v y), nsmul_eq_mul, inv_mul_cancel_left₀ hG.ne']
  · exact (((CovariantDerivative.leviCivitaConnection I' N).continuous_scalarCurvature
      ).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)).mul (Lp.aestronglyMeasurable _)
  filter_upwards [SobolevH1.toLp_normalizedPullback_ae_eq hq hf w,
    SobolevH1.toLp_normalizedPullback_ae_eq hq hf v] with x hw hv
  rw [hw, hv, ← hf.scalarCurvature_map x, ← hc]
  ring

/-- **The weak Yamabe quotient under a finite covering.** On compact manifolds of dimension
`n > 2`, the normalized pullback `J = |G| ^ (-1/2) q^*` along a finite quotient covering map which
is a local Riemannian isometry satisfies `Q_M(J w) = |G| ^ (2 / n) Q_N(w)` for `w ∈ H¹(N)`. -/
theorem weakYamabeQuotient_normalizedPullback (hn : 2 < finrank ℝ E)
    (hq : IsQuotientCoveringMap q G) (hf : IsLocalRiemannianIsometry I I' q)
    (w : SobolevH1 I' N) :
    weakYamabeQuotient I (SobolevH1.normalizedPullback hq hf w) =
      (Nat.card G : ℝ) ^ (2 / (finrank ℝ E : ℝ)) * weakYamabeQuotient I' w := by
  have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  have hp := criticalExponent_pos hn
  -- the critical moment of `J w` is `|G| ^ (1 - pₙ / 2)` times that of `w`
  have hden : ∫ x, |SobolevH1.toLp (SobolevH1.normalizedPullback hq hf w) x| ^
        criticalExponent (finrank ℝ E) ∂riemannianVolume I M =
      (Nat.card G : ℝ) ^ (1 - criticalExponent (finrank ℝ E) / 2) *
        ∫ y, |SobolevH1.toLp w y| ^ criticalExponent (finrank ℝ E) ∂riemannianVolume I' N := by
    have hpow (a : ℝ) : |(Nat.card G : ℝ) ^ (-(1 / 2 : ℝ)) * a| ^ criticalExponent (finrank ℝ E) =
        (Nat.card G : ℝ) ^ (-(criticalExponent (finrank ℝ E) / 2)) *
          |a| ^ criticalExponent (finrank ℝ E) := by
      rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hG _),
        Real.mul_rpow (Real.rpow_nonneg hG.le _) (abs_nonneg _), ← Real.rpow_mul hG.le]
      ring_nf
    rw [integral_congr_ae ((SobolevH1.toLp_normalizedPullback_ae_eq hq hf w).mono
        fun x hx ↦ by rw [hx]), funext fun x ↦ hpow _, integral_const_mul,
      hq.integral_comp_riemannianVolume hf.inner_mfderiv
        (f := fun y ↦ |SobolevH1.toLp w y| ^ criticalExponent (finrank ℝ E))
        (((Real.continuous_rpow_const hp.le).comp continuous_abs).comp_aestronglyMeasurable
          (Lp.aestronglyMeasurable _)), nsmul_eq_mul, Real.rpow_sub hG, Real.rpow_one,
      Real.rpow_neg hG.le]
    ring
  -- and `(|G| ^ (1 - pₙ / 2)) ^ (2 / pₙ) = (|G| ^ (2 / n))⁻¹`, since
  -- `(1 - pₙ / 2) (2 / pₙ) = -(2 / n)`
  have hexp : ((Nat.card G : ℝ) ^ (1 - criticalExponent (finrank ℝ E) / 2)) ^
      (2 / criticalExponent (finrank ℝ E)) = ((Nat.card G : ℝ) ^ (2 / (finrank ℝ E : ℝ)))⁻¹ := by
    rw [← Real.rpow_mul hG.le, ← Real.rpow_neg hG.le,
      ← one_sub_two_div_criticalExponent (by omega)]
    congr 1
    field_simp
    ring
  rw [weakYamabeQuotient_def, weakYamabeQuotient_def, energyForm_normalizedPullback, hden,
    Real.mul_rpow (Real.rpow_nonneg hG.le _)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _), hexp]
  field_simp

/-- **The Yamabe invariant under a finite covering.** On compact manifolds of dimension `n > 2`,
with `M` boundaryless,
if `q : M → N` is a finite quotient covering map for an action of `G` which is a local Riemannian
isometry, then the Yamabe invariants satisfy `Y(M) ≤ |G| ^ (2 / n) Y(N)`. -/
theorem sInf_weakYamabeQuotient_le_of_isQuotientCoveringMap [I.Boundaryless] (hn : 2 < finrank ℝ E)
    (hq : IsQuotientCoveringMap q G) (hf : IsLocalRiemannianIsometry I I' q) :
    sInf (weakYamabeQuotient I '' {w : SobolevH1 I M | w ≠ 0}) ≤
      (Nat.card G : ℝ) ^ (2 / (finrank ℝ E : ℝ)) *
        sInf (weakYamabeQuotient I' '' {w : SobolevH1 I' N | w ≠ 0}) := by
  have hG : (0 : ℝ) < Nat.card G := Nat.cast_pos.2 Nat.card_pos
  rcases isEmpty_or_nonempty M with hM | hM
  · -- `q` is onto, so `N` is empty too, and both infima are over empty sets
    have : IsEmpty N := ⟨fun y ↦ hM.elim (hq.surjective y).choose⟩
    rw [eq_empty_of_forall_notMem (s := {w : SobolevH1 I M | w ≠ 0})
        fun w hw ↦ hw (Subsingleton.elim w 0),
      eq_empty_of_forall_notMem (s := {w : SobolevH1 I' N | w ≠ 0})
        fun w hw ↦ hw (Subsingleton.elim w 0), image_empty, image_empty, Real.sInf_empty,
      mul_zero]
  have : Nonempty N := ⟨q (Classical.arbitrary M)⟩
  have hne : (weakYamabeQuotient I' '' {w : SobolevH1 I' N | w ≠ 0}).Nonempty :=
    ⟨_, SobolevH1.ofSmooth 1, SobolevH1.ofSmooth_one_ne_zero, rfl⟩
  rw [← div_le_iff₀' (Real.rpow_pos_of_pos hG _)]
  refine le_csInf hne ?_
  rintro _ ⟨w, hw, rfl⟩
  rw [div_le_iff₀' (Real.rpow_pos_of_pos hG _), ← weakYamabeQuotient_normalizedPullback hn hq hf]
  exact csInf_le (bddBelow_image_weakYamabeQuotient hn)
    ⟨_, (map_ne_zero_iff _ (SobolevH1.normalizedPullback hq hf).injective).2 hw, rfl⟩

end Weak

end TauCeti.Yamabe

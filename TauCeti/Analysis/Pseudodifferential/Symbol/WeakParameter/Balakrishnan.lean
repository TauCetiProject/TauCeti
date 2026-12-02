/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.StrictPositivity
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Instances
public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import Mathlib.Analysis.InnerProductSpace.StarOrder
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Resolvent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.Calculus.IteratedFDeriv.Measurable
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation

/-!
# Balakrishnan integrals of weakly parameter-dependent symbols

For a strictly positive operator `A` and `0 < σ < 1`, Balakrishnan's formula writes the negative
power `A^{-σ}` as an integral of the resolvent along the negative real axis,

`A^{-σ} = (sin (π σ) / π) ∫₀^∞ t ^ (-σ) (A + t)⁻¹ dt`

(`CFC.rpow_neg_eq_integral_ringInverse_add`). In the reciprocal parameter `r = 1 / λ` of the weakly
parameter-dependent calculus (`TauCeti.WeakParameterSymbol`) the point `λ = -t` of the axis is
`r = -t⁻¹`, and the normalized resolvent `(1 - r A)⁻¹` there is `t (A + t)⁻¹`. Replacing it by a
weakly parameter-dependent symbol `a(x, ξ, r)` of frequency order `m` and anisotropy `d` gives the
symbol

`(x, ξ) ↦ (sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt`

(`TauCeti.WeakParameterSymbol.balakrishnanIntegral`). It is a symbol of order `m - d σ` as soon as
the open negative real axis lies in the set `R` of reciprocal parameters and `a` decays in the
parameter (`TauCeti.WeakParameterSymbol.HasParameterDecay`): `r a(x, ξ, r)` is again a weakly
parameter-dependent symbol, of order `m - d`. This holds for the normalized resolvent of a
parameter-elliptic symbol `p` of order `d`, since `r (1 - r p)⁻¹` is the resolvent symbol of order
`-d` (`TauCeti.WeakParameterSymbol.hasParameterDecay_normalizedResolvent`). The integral of the
normalized resolvent is then pointwise the power `p(x, ξ) ^ (-σ)`, of order `-d σ`, wherever
`p(x, ξ)` is strictly positive
(`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`); for the
Bessel weight `⟨ξ / 2π⟩ ^ d` it is the Bessel weight `⟨ξ / 2π⟩ ^ (-d σ)`
(`WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent_besselPotential`).

This is Balakrishnan's formula at the level of symbols, for the negative powers `A^{-σ}`,
`0 < σ < 1`, of a strictly positive elliptic operator `A` of any real order `d`. The strongly
parameter-dependent counterpart `TauCeti.ParameterSymbol.balakrishnanIntegral`, in which `λ` counts
as two frequency orders, is suited to second-order differential operators. The comparison of the
quantized integral with the operator power `A^{-σ}` is not made here.

## Main declarations

* `TauCeti.WeakParameterSymbol.HasParameterDecay`: `r a` is weakly parameter-dependent of order
  `m - d`; it is preserved by the linear operations, finite sums, derivatives in the position and
  the frequency, and pointwise composition with any symbol on either side.
* `TauCeti.WeakParameterSymbol.balakrishnanIntegral`: the symbol
  `(x, ξ) ↦ (sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt` of order `m - d σ`, with its
  coefficient (`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral`) and mixed derivatives
  (`TauCeti.WeakParameterSymbol.mixedDeriv_balakrishnanIntegral`). It is linear in `a`, depends
  only on the coefficients of `a`, and takes finite sums of symbols of different orders to the sums
  of their integrals (`TauCeti.WeakParameterSymbol.balakrishnanIntegral_sum`).
* `TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow`: where `a(x, ξ, -t⁻¹)`
  inverts `(A + t) / t` along the axis, for a strictly positive operator `A` on a Hilbert space, the
  integral is `A ^ (-σ)`.
* `TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`: the integral
  of the normalized resolvent of `p` is `p(x, ξ) ^ (-σ)` where `p(x, ξ)` is strictly positive.
* `WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent_besselPotential`:
  the integral of the normalized resolvent of the Bessel weight of order `d` is the Bessel weight
  of order `-d σ`.

## Implementation notes

The weak class has no joint regularity in `(x, ξ)` and `r`, so differentiation under the integral
sign uses that the derivatives in `(x, ξ)` of `a(·, -t⁻¹)` are measurable in `t` because the values
are (`TauCeti.aestronglyMeasurable_iteratedFDeriv_of_ae_contDiff`). The estimates come from two
bounds on the integrand, uniform in the parameter: `‖∂ₓ^α ∂_ξ^β a‖ ≤ C ⟨ξ⟩ ^ (m - |β|)` and, from
the decay, `t⁻¹ ‖∂ₓ^α ∂_ξ^β a‖ ≤ C' ⟨ξ⟩ ^ (m - d - |β|)` at `r = -t⁻¹`. Splitting the integral at
`t = ⟨ξ⟩ ^ d`, the first bound controls `t ≥ ⟨ξ⟩ ^ d` and the second `t ≤ ⟨ξ⟩ ^ d`, each part
contributing a multiple of `⟨ξ⟩ ^ (m - d σ - |β|)`.

## References

* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §4.
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

/-! ### The dominating weight -/

section Weight

/-- The weight dominating the Balakrishnan integrand, split at `t = w`: `(C' / w) t ^ (-σ)` for
`t ≤ w` and `C t ^ (-σ - 1)` for `t > w`. -/
private def splitWeight (σ w C C' t : ℝ) : ℝ :=
  if t ≤ w then C' / w * t ^ (-σ) else C * t ^ (-σ - 1)

variable {σ w C C' : ℝ}

private theorem integrableOn_Ioc_splitWeight (hσ1 : σ < 1) (hw : 0 < w) :
    IntegrableOn (splitWeight σ w C C') (Ioc 0 w) := by
  have h := ((intervalIntegral.intervalIntegrable_rpow' (r := -σ) (by linarith)).const_mul
    (C' / w) |> (intervalIntegrable_iff_integrableOn_Ioc_of_le hw.le).1)
  exact IntegrableOn.congr_fun h (fun t ht ↦ by simp [splitWeight, ht.2]) measurableSet_Ioc

private theorem integrableOn_Ioi_splitWeight (hσ0 : 0 < σ) (hw : 0 < w) :
    IntegrableOn (splitWeight σ w C C') (Ioi w) := by
  have h := (integrableOn_Ioi_rpow_of_lt (a := -σ - 1) (by linarith) hw).const_mul C
  exact IntegrableOn.congr_fun h (fun t (ht : w < t) ↦ by simp [splitWeight, not_le.2 ht])
    measurableSet_Ioi

private theorem integrableOn_splitWeight (hσ0 : 0 < σ) (hσ1 : σ < 1) (hw : 0 < w) :
    IntegrableOn (splitWeight σ w C C') (Ioi 0) := by
  rw [← Ioc_union_Ioi_eq_Ioi hw.le]
  exact (integrableOn_Ioc_splitWeight hσ1 hw).union (integrableOn_Ioi_splitWeight hσ0 hw)

/-- The integral of the split weight: `∫₀^∞ splitWeight = (C' / (1 - σ) + C / σ) w ^ (-σ)`. -/
private theorem integral_splitWeight (hσ0 : 0 < σ) (hσ1 : σ < 1) (hw : 0 < w) :
    ∫ t in Ioi (0 : ℝ), splitWeight σ w C C' t = (C' / (1 - σ) + C / σ) * w ^ (-σ) := by
  have hIoc : ∫ t in Ioc 0 w, splitWeight σ w C C' t = C' / w * (w ^ (-σ + 1) / (-σ + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun t ↦ C' / w * t ^ (-σ))
        (fun t ht ↦ by simp [splitWeight, ht.2]), integral_const_mul,
      ← intervalIntegral.integral_of_le hw.le, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by linarith), sub_zero]
  have hIoi : ∫ t in Ioi w, splitWeight σ w C C' t = C * (-w ^ (-σ - 1 + 1) / (-σ - 1 + 1)) := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t ↦ C * t ^ (-σ - 1))
        (fun t (ht : w < t) ↦ by simp [splitWeight, not_le.2 ht]), integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith) hw]
  rw [← Ioc_union_Ioi_eq_Ioi hw.le, setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi
    (integrableOn_Ioc_splitWeight hσ1 hw) (integrableOn_Ioi_splitWeight hσ0 hw), hIoc, hIoi,
    Real.rpow_add_one hw.ne', sub_add_cancel]
  have : -σ + 1 ≠ 0 := ne_of_gt (by linarith)
  field_simp
  ring

/-- A quantity `y` bounded by `C`, and by `t C' / w`, is dominated after multiplication by the
weight `t ^ (-σ - 1)` by the split weight. -/
private theorem rpow_mul_le_splitWeight {t y : ℝ} (ht : 0 < t) (hyC : y ≤ C)
    (hyC' : y ≤ t * (C' / w)) : t ^ (-σ - 1) * y ≤ splitWeight σ w C C' t := by
  have h0 : 0 ≤ t ^ (-σ - 1) := Real.rpow_nonneg ht.le _
  unfold splitWeight
  split_ifs
  · calc t ^ (-σ - 1) * y ≤ t ^ (-σ - 1) * (t * (C' / w)) := mul_le_mul_of_nonneg_left hyC' h0
      _ = C' / w * t ^ (-σ) := by
        rw [Real.rpow_sub ht, Real.rpow_one]
        field_simp
  · rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left hyC h0

end Weight

variable {n : ℕ} {R : TopologicalSpace.Opens ℂ} {V W : Type*} [NormedAddCommGroup V]
  [NormedSpace ℂ V] [NormedAddCommGroup W] [NormedSpace ℂ W] {d m σ : ℝ}

/-! ### Decay in the parameter -/

section Decay

/-- At the reciprocal parameter `-t⁻¹`, a decay witness `b` of `a` is `-t⁻¹ a`. -/
private theorem coefficient_neg_inv_eq_smul {a : WeakParameterSymbol n R V W d m}
    {b : WeakParameterSymbol n R V W d (m - d)}
    (hb : ∀ p r, b.coefficient p r = r • a.coefficient p r) (t : ℝ) :
    (fun q ↦ b.coefficient q (-(t : ℂ)⁻¹)) = (-(t : ℂ)⁻¹) • fun q ↦ a.coefficient q (-(t : ℂ)⁻¹) :=
  funext fun q ↦ hb q _

private theorem norm_neg_inv_ofReal {t : ℝ} (ht : 0 < t) : ‖-(t : ℂ)⁻¹‖ = t⁻¹ := by
  rw [norm_neg, norm_inv, Complex.norm_real, Real.norm_of_nonneg ht.le]

/-- A weakly parameter-dependent symbol `a` of frequency order `m` and anisotropy `d` **decays in
the parameter** if `r a(x, ξ, r)` is a weakly parameter-dependent symbol of order `m - d`. At the
spectral parameter `λ = r⁻¹` this says that `a` is `λ` times a symbol of order `m - d`, so that
`‖a(x, ξ, r)‖ ≤ C ‖r‖⁻¹ ⟨ξ⟩ ^ (m - d)`: `a` decays as `‖λ‖ → 0`, gaining `d` frequency orders. The
normalized resolvent `(1 - r p)⁻¹` of a parameter-elliptic symbol of order `d` has this property
(`TauCeti.WeakParameterSymbol.hasParameterDecay_normalizedResolvent`). -/
def HasParameterDecay (a : WeakParameterSymbol n R V W d m) : Prop :=
  ∃ b : WeakParameterSymbol n R V W d (m - d), ∀ p r, b.coefficient p r = r • a.coefficient p r

theorem hasParameterDecay_iff {a : WeakParameterSymbol n R V W d m} :
    a.HasParameterDecay ↔
      ∃ b : WeakParameterSymbol n R V W d (m - d),
        ∀ p r, b.coefficient p r = r • a.coefficient p r :=
  Iff.rfl

theorem hasParameterDecay_zero : (0 : WeakParameterSymbol n R V W d m).HasParameterDecay :=
  ⟨0, fun _ _ ↦ by simp⟩

theorem HasParameterDecay.add {a a' : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay)
    (ha' : a'.HasParameterDecay) : (a + a').HasParameterDecay := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨b', hb'⟩ := ha'
  exact ⟨b + b', fun p r ↦ by simp [hb, hb', smul_add]⟩

theorem HasParameterDecay.smul {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay)
    (c : ℂ) : (c • a).HasParameterDecay := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨c • b, fun p r ↦ by simp [hb, smul_comm c r]⟩

theorem HasParameterDecay.neg {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) :
    (-a).HasParameterDecay := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨-b, fun p r ↦ by simp [hb]⟩

theorem HasParameterDecay.sub {a a' : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay)
    (ha' : a'.HasParameterDecay) : (a - a').HasParameterDecay := by
  rw [sub_eq_add_neg]
  exact ha.add ha'.neg

/-- The normalized resolvent `(1 - r p)⁻¹` of a parameter-elliptic symbol `p` of order `d` decays
in the parameter: `r (1 - r p)⁻¹` is the resolvent symbol, of order `-d`. -/
theorem hasParameterDecay_normalizedResolvent [CompleteSpace V] {p : Symbol n V V d}
    (hp : p.IsParameterElliptic R) :
    (normalizedResolvent p hp).HasParameterDecay :=
  ⟨inclusion (by simp) le_rfl (resolvent p hp), fun q r ↦ by
    rw [coefficient_inclusion, coefficient_resolvent_eq_smul]⟩

/-- Finite sums of symbols decaying in the parameter decay in the parameter. -/
theorem HasParameterDecay.sum {ι : Type*} (s : Finset ι) {a : ι → WeakParameterSymbol n R V W d m}
    (ha : ∀ i ∈ s, (a i).HasParameterDecay) : (∑ i ∈ s, a i).HasParameterDecay :=
  Finset.sum_induction a HasParameterDecay (fun _ _ ↦ HasParameterDecay.add)
    hasParameterDecay_zero ha

section Comp

variable {U : Type*} [NormedAddCommGroup U] [NormedSpace ℂ U] {m' : ℝ}

/-- The pointwise composition `b ∘ a` decays in the parameter if the left factor `b` does. -/
theorem HasParameterDecay.comp_left {b : WeakParameterSymbol n R W U d m'}
    (hb : b.HasParameterDecay) (a : WeakParameterSymbol n R V W d m) :
    (b.comp a).HasParameterDecay := by
  obtain ⟨c, hc⟩ := hb
  exact ⟨WeakParameterSymbol.inclusion (le_of_eq (by ring)) le_rfl (c.comp a), fun q r ↦ by
    rw [coefficient_inclusion, coefficient_comp, coefficient_comp, hc,
      ContinuousLinearMap.smul_comp]⟩

/-- The pointwise composition `b ∘ a` decays in the parameter if the right factor `a` does. -/
theorem HasParameterDecay.comp_right (b : WeakParameterSymbol n R W U d m')
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) :
    (b.comp a).HasParameterDecay := by
  obtain ⟨c, hc⟩ := ha
  exact ⟨WeakParameterSymbol.inclusion (le_of_eq (by ring)) le_rfl (b.comp c), fun q r ↦ by
    rw [coefficient_inclusion, coefficient_comp, coefficient_comp, hc,
      ContinuousLinearMap.comp_smul]⟩

end Comp

section Deriv

variable [CompleteSpace W]

/-- The frequency derivative `∂_{ξ_l} a` of a symbol decaying in the parameter decays in the
parameter: `r ∂_{ξ_l} a = ∂_{ξ_l} (r a)`. -/
theorem HasParameterDecay.frequencyDeriv (l : Fin n) {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) : (frequencyDeriv l a).HasParameterDecay := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨WeakParameterSymbol.inclusion (le_of_eq (by ring)) le_rfl
    (WeakParameterSymbol.frequencyDeriv l c), fun q r ↦ ?_⟩
  rw [coefficient_inclusion, coefficient_frequencyDeriv, coefficient_frequencyDeriv]
  simp_rw [hc]
  exact congrFun (coordinateDeriv_const_smul [l] (fun η ↦ a.coefficient (q.1, η) r) r) q.2

/-- The position derivative `∂_{x_l} a` of a symbol decaying in the parameter decays in the
parameter: `r ∂_{x_l} a = ∂_{x_l} (r a)`. -/
theorem HasParameterDecay.spatialDeriv (l : Fin n) {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) : (spatialDeriv l a).HasParameterDecay := by
  obtain ⟨c, hc⟩ := ha
  refine ⟨WeakParameterSymbol.spatialDeriv l c, fun q r ↦ ?_⟩
  rw [coefficient_spatialDeriv, coefficient_spatialDeriv]
  simp_rw [hc]
  exact congrFun (coordinateDeriv_const_smul [l] (fun y ↦ a.coefficient (y, q.2) r) r) q.1

end Deriv

end Decay

/-! ### The integral along the negative real axis -/

section Integral

variable (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R)
include hR

/-- The reciprocal parameter `-t⁻¹` of the point `λ = -t`, `t > 0`, of the negative real axis. -/
private theorem neg_inv_mem {t : ℝ} (ht : 0 < t) : -(t : ℂ)⁻¹ ∈ R := by
  simpa using hR (-t⁻¹) (by simpa using ht)

variable (a : WeakParameterSymbol n R V W d m)

/-- At `t > 0` the integrand `t ^ (-σ - 1) a(·, -t⁻¹)` is smooth in the position and frequency. -/
private theorem contDiff_integrand {t : ℝ} (ht : 0 < t) :
    ContDiff ℝ ∞ fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹) :=
  (a.contDiff_coefficient_apply (neg_inv_mem hR ht)).const_smul _

/-- The derivatives of the integrand are those of `a(·, -t⁻¹)` times the weight. -/
private theorem iteratedFDeriv_integrand {t : ℝ} (ht : 0 < t) (k : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    iteratedFDeriv ℝ k (fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹)) q =
      t ^ (-σ - 1) • iteratedFDeriv ℝ k (fun q ↦ a.coefficient q (-(t : ℂ)⁻¹)) q :=
  iteratedFDeriv_const_smul_apply'
    (((a.contDiff_coefficient_apply (neg_inv_mem hR ht)).of_le
      (by exact_mod_cast le_top)).contDiffAt)

/-- At each position and frequency, the integrand is continuous in `t > 0`. -/
private theorem continuousOn_integrand (q : CoordinateSpace n × CoordinateSpace n) :
    ContinuousOn (fun t : ℝ ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹)) (Ioi 0) := by
  refine (continuousOn_id.rpow_const fun t ht ↦ Or.inl (ne_of_gt ht)).smul ?_
  refine (a.differentiableOn_coefficient q).continuousOn.comp
    (Complex.continuous_ofReal.continuousOn.inv₀ fun t ht ↦ ?_).neg fun t ht ↦ neg_inv_mem hR ht
  exact Complex.ofReal_ne_zero.2 (ne_of_gt ht)

/-- The derivatives of the integrand are measurable in the time. -/
private theorem aestronglyMeasurable_iteratedFDeriv_integrand (k : ℕ)
    (q : CoordinateSpace n × CoordinateSpace n) :
    AEStronglyMeasurable
      (fun t : ℝ ↦ iteratedFDeriv ℝ k (fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹)) q)
      (volume.restrict (Ioi 0)) :=
  aestronglyMeasurable_iteratedFDeriv_of_ae_contDiff
    (fun q ↦ (a.continuousOn_integrand hR q).aestronglyMeasurable measurableSet_Ioi)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun _ ht ↦ a.contDiff_integrand hR ht))
    (by exact_mod_cast le_top) q

variable {a} (hσ0 : 0 < σ) (hσ1 : σ < 1) (ha : a.HasParameterDecay)
include hσ0 hσ1 ha

/-- On the unit ball around each point, the derivatives of order `k` of the integrand are
dominated by one integrable function of the time. -/
private theorem exists_bound_iteratedFDeriv_integrand
    (p₀ : CoordinateSpace n × CoordinateSpace n) (k : ℕ) :
    ∃ G : ℝ → ℝ, IntegrableOn G (Ioi 0) ∧ ∀ t : ℝ, 0 < t → ∀ p ∈ ball p₀ 1,
      ‖iteratedFDeriv ℝ k (fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹)) p‖ ≤ G t := by
  obtain ⟨b, hb⟩ := ha
  obtain ⟨M, hM⟩ := a.exists_norm_iteratedFDeriv_iteratedDeriv_coefficient_le 0 k
    (isCompact_closedBall p₀ 1)
  obtain ⟨M', hM'⟩ := b.exists_norm_iteratedFDeriv_iteratedDeriv_coefficient_le 0 k
    (isCompact_closedBall p₀ 1)
  simp only [iteratedDeriv_zero] at hM hM'
  refine ⟨splitWeight σ 1 M M', integrableOn_splitWeight hσ0 hσ1 one_pos, fun t ht p hp ↦ ?_⟩
  have hr := neg_inv_mem hR ht
  have hp' := ball_subset_closedBall hp
  rw [a.iteratedFDeriv_integrand hR ht, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
  refine rpow_mul_le_splitWeight ht (hM _ hr p hp') ?_
  -- The derivatives of `b(·, -t⁻¹) = -t⁻¹ a(·, -t⁻¹)` bound `t⁻¹` times those of `a`.
  have h := hM' _ hr p hp'
  rw [coefficient_neg_inv_eq_smul hb, iteratedFDeriv_const_smul_apply
    (((a.contDiff_coefficient_apply hr).of_le (by exact_mod_cast le_top)).contDiffAt), norm_smul,
    norm_neg_inv_ofReal ht] at h
  rw [div_one]
  exact (inv_mul_le_iff₀ ht).1 h

/-- On the unit ball around each point, the integrals of the derivatives of the integrand form a
Taylor series of `(x, ξ) ↦ ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt`: differentiation under the integral
sign. -/
private theorem hasFTaylorSeriesUpToOn_integral (p₀ : CoordinateSpace n × CoordinateSpace n) :
    HasFTaylorSeriesUpToOn ∞
      (fun p ↦ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹))
      (fun p k ↦ ∫ t in Ioi (0 : ℝ),
        iteratedFDeriv ℝ k (fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹)) p)
      (ball p₀ 1) := by
  choose G hG hGb using a.exists_bound_iteratedFDeriv_integrand hR hσ0 hσ1 ha p₀
  exact hasFTaylorSeriesUpToOn_integral_of_le_bound isOpen_ball
    (fun p _ k _ ↦ a.aestronglyMeasurable_iteratedFDeriv_integrand hR k p)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht p hp k _ ↦ hGb k t ht p hp))
    (fun k _ ↦ hG k)
    ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall fun t ht ↦
      (a.contDiff_integrand hR ht).ftaylorSeries.hasFTaylorSeriesUpToOn _))

/-- The integral `(x, ξ) ↦ ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt` is smooth. -/
private theorem contDiff_integral :
    ContDiff ℝ ∞ fun p ↦ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹) :=
  contDiff_iff_contDiffAt.2 fun p₀ ↦
    ((hasFTaylorSeriesUpToOn_integral hR hσ0 hσ1 ha p₀).contDiffOn).contDiffAt
      (ball_mem_nhds p₀ one_pos)

/-- The derivatives of the integral are the integrals of the derivatives. -/
private theorem iteratedFDeriv_integral (k : ℕ) (p₀ : CoordinateSpace n × CoordinateSpace n) :
    iteratedFDeriv ℝ k
        (fun p ↦ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹)) p₀ =
      ∫ t in Ioi (0 : ℝ), iteratedFDeriv ℝ k
        (fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹)) p₀ := by
  have hp₀ := mem_ball_self (x := p₀) one_pos
  have h := (hasFTaylorSeriesUpToOn_integral hR hσ0 hσ1 ha
    p₀).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := k) (by exact_mod_cast le_top)
    isOpen_ball.uniqueDiffOn hp₀
  rw [iteratedFDerivWithin_of_isOpen k isOpen_ball hp₀] at h
  exact h.symm

/-- The derivatives of the integrand are integrable in the time. -/
private theorem integrableOn_iteratedFDeriv_integrand (k : ℕ)
    (p : CoordinateSpace n × CoordinateSpace n) :
    IntegrableOn
      (fun t : ℝ ↦ iteratedFDeriv ℝ k (fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹)) p)
      (Ioi 0) := by
  obtain ⟨G, hG, hGb⟩ := a.exists_bound_iteratedFDeriv_integrand hR hσ0 hσ1 ha p k
  exact hG.mono' (a.aestronglyMeasurable_iteratedFDeriv_integrand hR k p)
    ((ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun t ht ↦ hGb t ht p (mem_ball_self one_pos)))

/-- The integrand is integrable at every position and frequency. -/
private theorem integrableOn_integrand (p : CoordinateSpace n × CoordinateSpace n) :
    IntegrableOn (fun t : ℝ ↦ t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹)) (Ioi 0) :=
  Integrable.mono' (integrableOn_iteratedFDeriv_integrand hR hσ0 hσ1 ha 0 p).norm
    ((a.continuousOn_integrand hR p).aestronglyMeasurable measurableSet_Ioi)
    (.of_forall fun t ↦ (norm_iteratedFDeriv_zero
      (f := fun q ↦ t ^ (-σ - 1) • a.coefficient q (-(t : ℂ)⁻¹))).ge)

/-- The mixed derivatives of the integral are the integrals of the mixed derivatives. -/
private theorem mixedDeriv_integral (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (fun p ↦ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹)) x ξ =
      ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) •
        mixedDeriv α β (fun q ↦ a.coefficient q (-(t : ℂ)⁻¹)) x ξ := by
  rw [mixedDeriv_eq_iteratedFDeriv α β ((contDiff_integral hR hσ0 hσ1 ha).of_le
      (by exact_mod_cast le_top)), iteratedFDeriv_integral hR hσ0 hσ1 ha,
    ContinuousMultilinearMap.integral_apply
      (integrableOn_iteratedFDeriv_integrand hR hσ0 hσ1 ha _ _)]
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  simp only [a.iteratedFDeriv_integrand hR ht, smul_apply]
  rw [mixedDeriv_eq_iteratedFDeriv α β ((a.contDiff_coefficient_apply (neg_inv_mem hR ht)).of_le
    (by exact_mod_cast le_top))]

/-- The symbol estimates of order `m - d σ` for `(x, ξ) ↦ ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt`. -/
private theorem exists_norm_mixedDeriv_integral_le {K : Set (CoordinateSpace n)} (hK : IsCompact K)
    (α β : List (Fin n)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x ∈ K, ∀ ξ,
      ‖mixedDeriv α β
          (fun p ↦ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹)) x ξ‖ ≤
        B * (1 + ‖ξ‖ ^ 2) ^ ((m - d * σ - β.length) / 2) := by
  obtain ⟨b, hb⟩ := id ha
  obtain ⟨D, hD0, hD⟩ := a.exists_bound K hK 0 α β
  obtain ⟨D', hD'0, hD'⟩ := b.exists_bound K hK 0 α β
  simp only [iteratedDeriv_zero, CharP.cast_eq_zero, mul_zero, add_zero] at hD hD'
  refine ⟨D' / (1 - σ) + D / σ, by have := sub_pos.2 hσ1; positivity, fun x hx ξ ↦ ?_⟩
  set B := 1 + ‖ξ‖ ^ 2
  have hB : 0 < B := by positivity
  set w := B ^ (d / 2)
  have hw : 0 < w := Real.rpow_pos_of_pos hB _
  set A := B ^ ((m - β.length) / 2)
  rw [mixedDeriv_integral hR hσ0 hσ1 ha]
  have hbound : ∀ t : ℝ, 0 < t →
      ‖t ^ (-σ - 1) • mixedDeriv α β (fun q ↦ a.coefficient q (-(t : ℂ)⁻¹)) x ξ‖ ≤
        splitWeight σ w (D * A) (D' * A) t := fun t ht ↦ by
    have hr := neg_inv_mem hR ht
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg ht.le _)]
    refine rpow_mul_le_splitWeight ht (hD x hx ξ _ hr) ?_
    -- The mixed derivatives of `b(·, -t⁻¹) = -t⁻¹ a(·, -t⁻¹)`, of order `m - d`.
    have h := hD' x hx ξ _ hr
    rw [coefficient_neg_inv_eq_smul hb, mixedDeriv_const_smul, norm_smul, norm_neg_inv_ofReal ht,
      show (m - d - β.length) / 2 = (m - β.length) / 2 - d / 2 by ring, Real.rpow_sub hB] at h
    exact (inv_mul_le_iff₀ ht).1 (h.trans_eq (by ring))
  calc ‖∫ t in Ioi (0 : ℝ),
        t ^ (-σ - 1) • mixedDeriv α β (fun q ↦ a.coefficient q (-(t : ℂ)⁻¹)) x ξ‖
      ≤ ∫ t in Ioi (0 : ℝ), splitWeight σ w (D * A) (D' * A) t :=
        norm_integral_le_of_norm_le (integrableOn_splitWeight hσ0 hσ1 hw)
          ((ae_restrict_iff' measurableSet_Ioi).2 (.of_forall hbound))
    _ = (D' * A / (1 - σ) + D * A / σ) * w ^ (-σ) := integral_splitWeight hσ0 hσ1 hw
    _ = (D' / (1 - σ) + D / σ) * B ^ ((m - d * σ - β.length) / 2) := by
        rw [← Real.rpow_mul hB.le, show (m - d * σ - β.length) / 2 =
          (m - β.length) / 2 + d / 2 * -σ by ring, Real.rpow_add hB]
        ring

/-- The symbol `(x, ξ) ↦ ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt` of order `m - d σ`, without the
normalizing factor. -/
private def integralSymbol : Symbol n V W (m - d * σ) where
  coefficient p := ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹)
  contDiff_coefficient := contDiff_integral hR hσ0 hσ1 ha
  exists_bound _ hK α β := exists_norm_mixedDeriv_integral_le hR hσ0 hσ1 ha hK α β

private theorem coefficient_integralSymbol (p : CoordinateSpace n × CoordinateSpace n) :
    (integralSymbol hR hσ0 hσ1 ha).coefficient p =
      ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹) :=
  (rfl)

/-- **The Balakrishnan integral of a weakly parameter-dependent symbol.** Let `a` be a weakly
parameter-dependent symbol of frequency order `m` and anisotropy `d` that decays in the parameter,
whose set of reciprocal parameters contains the open negative real axis, and let `0 < σ < 1`. Then

`(x, ξ) ↦ (sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt`

is a symbol of order `m - d σ` (`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral`).
For the normalized resolvent of a parameter-elliptic symbol `p` of order `d` with values in the
operators on a Hilbert space, it is `p(q) ^ (-σ)` at every `q` where `p(q)` is strictly positive
(`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`). -/
def balakrishnanIntegral : Symbol n V W (m - d * σ) :=
  ((Real.sin (Real.pi * σ) / Real.pi : ℝ) : ℂ) • integralSymbol hR hσ0 hσ1 ha

/-- The coefficient of the Balakrishnan integral:
`(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt`. -/
@[simp]
theorem coefficient_balakrishnanIntegral (p : CoordinateSpace n × CoordinateSpace n) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient p = (Real.sin (Real.pi * σ) / Real.pi) •
      ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹) := by
  rw [balakrishnanIntegral, Symbol.coefficient_smul, Pi.smul_apply, coefficient_integralSymbol,
    Complex.coe_smul]

/-- The mixed derivatives of the Balakrishnan integral are the Balakrishnan integrals of the mixed
derivatives of the symbols `a(·, ·, -t⁻¹)`. -/
theorem mixedDeriv_balakrishnanIntegral (α β : List (Fin n)) (x ξ : CoordinateSpace n) :
    mixedDeriv α β (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient x ξ =
      (Real.sin (Real.pi * σ) / Real.pi) • ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) •
        mixedDeriv α β (fun q ↦ a.coefficient q (-(t : ℂ)⁻¹)) x ξ := by
  have h : (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient =
      (Real.sin (Real.pi * σ) / Real.pi) •
        fun p ↦ ∫ t in Ioi (0 : ℝ), t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹) :=
    funext (coefficient_balakrishnanIntegral hR hσ0 hσ1 ha)
  rw [h, mixedDeriv_const_smul, mixedDeriv_integral hR hσ0 hσ1 ha]

end Integral

/-! ### Linearity -/

section Linear

variable (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

@[simp]
theorem balakrishnanIntegral_zero :
    balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_zero (n := n) (V := V) (W := W) (d := d)
      (m := m)) = 0 :=
  Symbol.ext <| funext fun p ↦ by simp

@[simp]
theorem balakrishnanIntegral_add {a a' : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) (ha' : a'.HasParameterDecay) :
    balakrishnanIntegral hR hσ0 hσ1 (ha.add ha') =
      balakrishnanIntegral hR hσ0 hσ1 ha + balakrishnanIntegral hR hσ0 hσ1 ha' :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, Symbol.coefficient_add, Pi.add_apply,
      coefficient_add, smul_add]
    rw [integral_add (integrableOn_integrand hR hσ0 hσ1 ha p)
      (integrableOn_integrand hR hσ0 hσ1 ha' p), smul_add]

@[simp]
theorem balakrishnanIntegral_smul {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) (c : ℂ) :
    balakrishnanIntegral hR hσ0 hσ1 (ha.smul c) = c • balakrishnanIntegral hR hσ0 hσ1 ha :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, Symbol.coefficient_smul, Pi.smul_apply,
      coefficient_smul, smul_comm _ c, integral_smul]

-- Not `@[simp]`: `simp` proves it from `balakrishnanIntegral_smul`.
theorem balakrishnanIntegral_neg {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) :
    balakrishnanIntegral hR hσ0 hσ1 ha.neg = -balakrishnanIntegral hR hσ0 hσ1 ha :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, Symbol.coefficient_neg, Pi.neg_apply,
      coefficient_neg, smul_neg, integral_neg]

@[simp]
theorem balakrishnanIntegral_sub {a a' : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) (ha' : a'.HasParameterDecay) :
    balakrishnanIntegral hR hσ0 hσ1 (ha.sub ha') =
      balakrishnanIntegral hR hσ0 hσ1 ha - balakrishnanIntegral hR hσ0 hσ1 ha' :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, Symbol.coefficient_sub, Pi.sub_apply,
      coefficient_sub, smul_sub]
    rw [integral_sub (integrableOn_integrand hR hσ0 hσ1 ha p)
      (integrableOn_integrand hR hσ0 hσ1 ha' p), smul_sub]

/-- Decay in the parameter is preserved by raising the frequency order. -/
theorem HasParameterDecay.inclusion {m' : ℝ} (h : m ≤ m') {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) : (WeakParameterSymbol.inclusion h le_rfl a).HasParameterDecay := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨WeakParameterSymbol.inclusion (by linarith) le_rfl b, fun p r ↦ by
    rw [coefficient_inclusion, coefficient_inclusion, hb]⟩

/-- The Balakrishnan integral commutes with the inclusions of frequency orders. -/
@[simp]
theorem balakrishnanIntegral_inclusion {m' : ℝ} (h : m ≤ m') {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) :
    balakrishnanIntegral hR hσ0 hσ1 (ha.inclusion h) =
      Symbol.inclusion (by linarith) (balakrishnanIntegral hR hσ0 hσ1 ha) :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, coefficient_inclusion,
      Symbol.coefficient_inclusion]

/-- The Balakrishnan integral depends only on the coefficients: symbols with the same
coefficients, possibly of different frequency orders, have integrals with the same coefficients. -/
theorem coefficient_balakrishnanIntegral_congr {m' : ℝ} {a : WeakParameterSymbol n R V W d m}
    {a' : WeakParameterSymbol n R V W d m'} (ha : a.HasParameterDecay)
    (ha' : a'.HasParameterDecay) (h : a.coefficient = a'.coefficient) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient =
      (balakrishnanIntegral hR hσ0 hσ1 ha').coefficient :=
  funext fun q ↦ by simp only [coefficient_balakrishnanIntegral, h]

/-- **The Balakrishnan integral of a finite sum.** For symbols `aᵢ` of frequency orders `mᵢ ≤ m`
decaying in the parameter, the Balakrishnan integral of `∑ᵢ aᵢ`, a symbol of order `m - d σ`, is the
sum of the integrals of the `aᵢ`, of orders `mᵢ - d σ`. -/
theorem balakrishnanIntegral_sum {ι : Type*} (s : Finset ι) {mᵢ : ι → ℝ} (h : ∀ i, mᵢ i ≤ m)
    {a : ∀ i, WeakParameterSymbol n R V W d (mᵢ i)} (ha : ∀ i, (a i).HasParameterDecay) :
    balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.sum s fun i _ ↦ (ha i).inclusion (h i)) =
      ∑ i ∈ s, Symbol.inclusion (by linarith [h i]) (balakrishnanIntegral hR hσ0 hσ1 (ha i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Symbol.ext (funext fun q ↦ by simp)
  | insert i s hi ih =>
    refine Symbol.ext ?_
    have hs := HasParameterDecay.sum s fun i _ ↦ (ha i).inclusion (h i)
    rw [coefficient_balakrishnanIntegral_congr hR hσ0 hσ1 _ (((ha i).inclusion (h i)).add hs)
      (by rw [Finset.sum_insert hi]), balakrishnanIntegral_add hR hσ0 hσ1 ((ha i).inclusion (h i))
      hs, balakrishnanIntegral_inclusion, ih, Finset.sum_insert hi]

end Linear

/-! ### Negative powers -/

section Power

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

/-- **The Balakrishnan integral of a normalized resolvent is a negative power.** Let `A` be a
strictly positive operator on a complex Hilbert space `V`, and let `a` be a weakly
parameter-dependent symbol, decaying in the parameter, whose value at `q = (x, ξ)` at the
reciprocal parameter `-t⁻¹`, `t > 0`, is a left inverse of `1 + t⁻¹ A = (A + t) / t`. Then for
`0 < σ < 1` the Balakrishnan integral of `a` at `q` is the power `A ^ (-σ)` of the continuous
functional calculus:

`(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) t (A + t)⁻¹ dt = A ^ (-σ)`. -/
theorem coefficient_balakrishnanIntegral_eq_rpow {a : WeakParameterSymbol n R V V d m}
    (ha : a.HasParameterDecay) {q : CoordinateSpace n × CoordinateSpace n} {A : V →L[ℂ] V}
    (hA : IsStrictlyPositive A)
    (haA : ∀ t : ℝ, 0 < t → a.coefficient q (-(t : ℂ)⁻¹) * (A + t • 1) = t • 1) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient q = A ^ (-σ) := by
  rw [coefficient_balakrishnanIntegral, CFC.rpow_neg_eq_integral_ringInverse_add hA hσ0 hσ1]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  have hunit : IsUnit (A + t • (1 : V →L[ℂ] V)) :=
    (hA.add_nonneg (smul_nonneg ht.le zero_le_one)).isUnit
  -- Along the axis, `a` is the left inverse `t (A + t)⁻¹` of the unit `(A + t) / t`.
  have h : a.coefficient q (-(t : ℂ)⁻¹) = t • Ring.inverse (A + t • 1) := by
    refine hunit.mul_left_inj.1 ?_
    rw [haA t ht, smul_mul_assoc, Ring.inverse_mul_cancel _ hunit]
  rw [h, smul_smul, Real.rpow_sub_one ht.ne', div_mul_cancel₀ _ ht.ne']

/-- **The Balakrishnan integral of the normalized resolvent.** Let `p` be a symbol of order `d`
with values in the operators on a complex Hilbert space, parameter-elliptic on a set `R` of
reciprocal parameters containing the open negative real axis. At every `q = (x, ξ)` where `p(q)`
is strictly positive, the Balakrishnan integral of the normalized resolvent `(1 - r p)⁻¹` is the
power `p(q) ^ (-σ)`, for `0 < σ < 1`. -/
theorem coefficient_balakrishnanIntegral_normalizedResolvent {p : Symbol n V V d}
    (hp : p.IsParameterElliptic R) {q : CoordinateSpace n × CoordinateSpace n}
    (hq : IsStrictlyPositive (p.coefficient q)) :
    (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient q =
      p.coefficient q ^ (-σ) := by
  refine coefficient_balakrishnanIntegral_eq_rpow hR hσ0 hσ1 _ hq fun t ht ↦ ?_
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  -- `A + t = t (1 - (-t⁻¹) A)`, and the normalized resolvent inverts `1 - (-t⁻¹) A`.
  have hsplit : p.coefficient q + t • (1 : V →L[ℂ] V) =
      (t : ℂ) • (1 - (-(t : ℂ)⁻¹) • p.coefficient q) := by
    simp [smul_smul, ht', Complex.coe_smul, add_comm]
  rw [hsplit, mul_smul_comm, ContinuousLinearMap.mul_def,
    coefficient_normalizedResolvent_comp q (neg_inv_mem hR ht),
    ← ContinuousLinearMap.one_def, Complex.coe_smul]

/-- **The Balakrishnan integral of the Bessel weight.** For every real `d` and `0 < σ < 1`, the
Balakrishnan integral of the normalized resolvent of the Bessel weight `⟨ξ / 2π⟩ ^ d`
(`TauCeti.Symbol.besselPotential`), on a set of reciprocal parameters containing the open
negative real axis, is the Bessel weight `⟨ξ / 2π⟩ ^ (-d σ)`: the symbol of
`((1 - Δ / 4π²) ^ (d / 2)) ^ (-σ) = (1 - Δ / 4π²) ^ (-d σ / 2)`. -/
theorem coefficient_balakrishnanIntegral_normalizedResolvent_besselPotential
    (h : (Symbol.besselPotential d : Symbol n V V d).IsParameterElliptic R) :
    (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent h)).coefficient =
      (Symbol.besselPotential (-(d * σ)) : Symbol n V V (-(d * σ))).coefficient := by
  funext q
  set w : ℝ := (1 + ‖(2 * Real.pi)⁻¹ • q.2‖ ^ 2)
  have hw : 0 < w := by positivity
  obtain ⟨r, hr⟩ : ∃ r : NNReal, (r : ℝ) = w ^ (d / 2) := ⟨⟨_, by positivity⟩, rfl⟩
  have hr0 : 0 < r := by rw [← NNReal.coe_pos, hr]; positivity
  have hmap (r : NNReal) : algebraMap NNReal (V →L[ℂ] V) r = (r : ℝ) • (1 : V →L[ℂ] V) := by
    rw [Algebra.algebraMap_eq_smul_one, NNReal.smul_def]
  have hcoef : (Symbol.besselPotential d : Symbol n V V d).coefficient q =
      algebraMap NNReal (V →L[ℂ] V) r := by
    rw [Symbol.coefficient_besselPotential, hmap, hr, Complex.coe_smul,
      ContinuousLinearMap.one_def]
  rw [coefficient_balakrishnanIntegral_normalizedResolvent hR hσ0 hσ1 h
      (hcoef ▸ isStrictlyPositive_algebraMap hr0), hcoef, CFC.rpow_algebraMap, hmap,
    Symbol.coefficient_besselPotential]
  simp only [NNReal.coe_rpow, hr, ← Real.rpow_mul hw.le, Complex.coe_smul,
    ContinuousLinearMap.one_def]
  congr 2
  ring

end Power

end WeakParameterSymbol

end TauCeti

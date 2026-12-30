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
public import TauCeti.Analysis.Pseudodifferential.Symbol.Classical.HomogeneousAbove
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.AsymptoticSum
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Deriv
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Homogeneous
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Map
public import TauCeti.Analysis.Pseudodifferential.Symbol.WeakParameter.Resolvent
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import TauCeti.Analysis.Calculus.IteratedFDeriv.Measurable
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import TauCeti.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.IntegralRepresentation
import TauCeti.Analysis.SpecialFunctions.Integrals.SplitWeight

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
(`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`). More
generally, wherever `p(x, ξ) = T A T⁻¹` is a strictly positive operator `A` read through an
isomorphism `T` of Hilbert spaces that need not preserve the inner products, as for a positive
endomorphism of a fibre of a Hermitian bundle read in a frame that is not orthonormal, it is
`T A ^ (-σ) T⁻¹`
(`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow`). For the
Bessel weight `⟨ξ / 2π⟩ ^ d` it is the Bessel weight `⟨ξ / 2π⟩ ^ (-d σ)`
(`WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent_besselPotential`).

This is Balakrishnan's formula at the level of symbols, for the negative powers `A^{-σ}`,
`0 < σ < 1`, of a strictly positive elliptic operator `A` of any real order `d`. The strongly
parameter-dependent counterpart `TauCeti.ParameterSymbol.balakrishnanIntegral`, in which `λ` counts
as two frequency orders, is suited to second-order differential operators. The comparison of the
quantized integral with the operator power `A^{-σ}` is not made here.

**Classical expansions.** Since the reciprocal parameter counts as `d` frequency orders, the
substitution `t ↦ s ^ d t` turns quasi-homogeneity of `a` under `(ξ, r) ↦ (s ξ, s ^ (-d) r)`
(`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove`) into homogeneity of its integral in `ξ`:
if `a` is quasi-homogeneous of degree `μ` at frequencies of norm at least `ρ`, its integral is
homogeneous of degree `μ - d σ` there
(`TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral`).
The integral of an asymptotic sum `b ∼ ∑ₖ aₖ` is the asymptotic sum of the integrals as soon as the
remainders `b - ∑_{k < N} aₖ` decay in the parameter
(`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum`,
`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum_balakrishnanIntegral`).
Hence if `b ∼ ∑ⱼ bⱼ` is such an expansion into terms `bⱼ` of orders `m - j`, each quasi-homogeneous
of degree `m - j` at large frequencies, the integral of `b` is a classical symbol of order `m - d σ`
whose homogeneous terms are the integrals of the `bⱼ` at large frequencies
(`TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`). Where `b₀` inverts `(A + t) / t`
along the axis, its principal symbol is `A ^ (-σ)`
(`TauCeti.WeakParameterSymbol.coefficient_principal_classicalBalakrishnanIntegral_eq_rpow`), and
`T A ^ (-σ) T⁻¹` where `b₀` inverts `(T A T⁻¹ + t) / t`. For instance, for a parameter-elliptic
symbol `p` of order `d` homogeneous of degree `d` at large frequencies, the integral of its
normalized resolvent is classical of order `-d σ` and is its own principal symbol at large
frequencies
(`TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_normalizedResolvent`):
`p ^ (-σ)` where `p` is strictly positive.
This is the counterpart of `TauCeti.ParameterSymbol.classicalBalakrishnanIntegral` in the strongly
parametric calculus.

## Main declarations

* `TauCeti.WeakParameterSymbol.HasParameterDecay`: `r a` is weakly parameter-dependent of order
  `m - d`; it is preserved by the linear operations, finite sums, derivatives in the position and
  the frequency, pointwise composition with any symbol on either side, and images under
  complex-linear maps of the coefficients (`TauCeti.WeakParameterSymbol.HasParameterDecay.map`).
  At `r = -t⁻¹` a
  witness `b` gives `a = -t b` (`TauCeti.WeakParameterSymbol.coefficient_neg_inv_eq_neg_smul`).
* `TauCeti.WeakParameterSymbol.balakrishnanIntegral`: the symbol
  `(x, ξ) ↦ (sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) a(x, ξ, -t⁻¹) dt` of order `m - d σ`, with its
  coefficient (`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral`) and mixed derivatives
  (`TauCeti.WeakParameterSymbol.mixedDeriv_balakrishnanIntegral`). It is linear in `a`, commutes
  with composition on the left by symbols that do not depend on the parameter
  (`TauCeti.WeakParameterSymbol.balakrishnanIntegral_ofSymbol_comp`) and with images under
  complex-linear maps of the coefficients, such as taking scalar entries
  (`TauCeti.WeakParameterSymbol.balakrishnanIntegral_map`), and is spatially compactly
  supported when `a` is
  (`TauCeti.WeakParameterSymbol.hasCompactSpatialSupport_balakrishnanIntegral`).
* `TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow`:
  where `a(x, ξ, -t⁻¹)` inverts `(T A T⁻¹ + t) / t` along the axis, for a strictly positive
  operator `A` on a Hilbert space read through an isomorphism `T` of Hilbert spaces, the integral
  is `T A ^ (-σ) T⁻¹`; for `T = 1` this is
  `TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_eq_rpow`.
* `coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow` and
  `TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`: the integral
  of the normalized resolvent of `p` is `T A ^ (-σ) T⁻¹` where `p(x, ξ) = T A T⁻¹`, and
  `p(x, ξ) ^ (-σ)` where `p(x, ξ)` is strictly positive.
* `WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent_besselPotential`:
  the integral of the normalized resolvent of the Bessel weight of order `d` is the Bessel weight
  of order `-d σ`.
* `TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum`: an asymptotic sum whose remainders decay
  in the parameter; such sums exist for every sequence of decaying symbols of orders decreasing to
  `-∞` (`TauCeti.WeakParameterSymbol.exists_isDecayingAsymptoticSum`), and the integral of such a
  sum is the asymptotic sum of the integrals
  (`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum_balakrishnanIntegral`);
  the integral of a truncation of the sum is that of the sum up to the integral of a remainder
  (`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.exists_balakrishnanIntegral_sum_eq_sub`).
* `TauCeti.WeakParameterSymbol.IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral`:
  the integral of a symbol quasi-homogeneous at large frequencies is homogeneous there.
* `TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`: the integral of a quasi-homogeneous
  expansion as a classical symbol, with its full symbol
  (`TauCeti.WeakParameterSymbol.toSymbol_classicalBalakrishnanIntegral`), homogeneous terms
  (`TauCeti.WeakParameterSymbol.coefficient_term_classicalBalakrishnanIntegral`) and principal
  symbol (`TauCeti.WeakParameterSymbol.coefficient_principal_classicalBalakrishnanIntegral`,
  `coefficient_principal_classicalBalakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow`,
  `TauCeti.WeakParameterSymbol.coefficient_principal_classicalBalakrishnanIntegral_eq_rpow`).
* `TauCeti.WeakParameterSymbol.exists_classicalSymbol_balakrishnanIntegral_normalizedResolvent`:
  for `0 < σ < 1`, the Balakrishnan integral of the normalized resolvent of a parameter-elliptic
  symbol homogeneous at large frequencies is classical of order `-d σ`, and is its own principal
  symbol at large frequencies.

## Implementation notes

The weak class has no joint regularity in `(x, ξ)` and `r`, so differentiation under the integral
sign uses that the derivatives in `(x, ξ)` of `a(·, -t⁻¹)` are measurable in `t` because the values
are (`TauCeti.aestronglyMeasurable_iteratedFDeriv_of_ae_contDiffAt`). The estimates come from two
bounds on the integrand, uniform in the parameter: `‖∂ₓ^α ∂_ξ^β a‖ ≤ C ⟨ξ⟩ ^ (m - |β|)` and, from
the decay, `t⁻¹ ‖∂ₓ^α ∂_ξ^β a‖ ≤ C' ⟨ξ⟩ ^ (m - d - |β|)` at `r = -t⁻¹`. Splitting the integral at
`t = ⟨ξ⟩ ^ d`, the first bound controls `t ≥ ⟨ξ⟩ ^ d` and the second `t ≤ ⟨ξ⟩ ^ d`, each part
contributing a multiple of `⟨ξ⟩ ^ (m - d σ - |β|)`; the dominating function is
`TauCeti.splitWeight`.

## References

* A. V. Balakrishnan, *Fractional powers of closed operators and the semigroups generated by
  them*, Pacific J. Math. 10 (1960), 419–437.
* R. T. Seeley, *Complex powers of an elliptic operator*, Proc. Sympos. Pure Math. 10 (1967),
  288–307.
* G. Grubb and L. Hansen, *Complex powers of resolvents of pseudodifferential operators*,
  Comm. Partial Differential Equations 27 (2002), §4.
* G. Grubb and R. T. Seeley, *Weakly parametric pseudodifferential operators and Atiyah–Patodi–
  Singer boundary problems*, Invent. Math. 121 (1995), 481–529, §1 (weakly homogeneous terms and
  their expansions).
-/

public section

noncomputable section

open MeasureTheory Set Metric
open scoped ContDiff

namespace TauCeti

namespace WeakParameterSymbol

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

/-- At the reciprocal parameter `-t⁻¹`, `t ≠ 0`, a symbol `a` is `-t` times a decay witness `b`
of `a`. -/
theorem coefficient_neg_inv_eq_neg_smul {a : WeakParameterSymbol n R V W d m}
    {b : WeakParameterSymbol n R V W d (m - d)}
    (hb : ∀ p r, b.coefficient p r = r • a.coefficient p r) {t : ℝ} (ht : t ≠ 0)
    (p : CoordinateSpace n × CoordinateSpace n) :
    a.coefficient p (-(t : ℂ)⁻¹) = (-(t : ℂ)) • b.coefficient p (-(t : ℂ)⁻¹) := by
  rw [hb, smul_smul, neg_mul_neg, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ht), one_smul]

/-- At the reciprocal parameter `-t⁻¹`, `t > 0`, the norm of a symbol `a` is `t` times that of a
decay witness `b` of `a`. -/
theorem norm_coefficient_neg_inv {a : WeakParameterSymbol n R V W d m}
    {b : WeakParameterSymbol n R V W d (m - d)}
    (hb : ∀ p r, b.coefficient p r = r • a.coefficient p r) {t : ℝ} (ht : 0 < t)
    (p : CoordinateSpace n × CoordinateSpace n) :
    ‖a.coefficient p (-(t : ℂ)⁻¹)‖ = t * ‖b.coefficient p (-(t : ℂ)⁻¹)‖ := by
  rw [coefficient_neg_inv_eq_neg_smul hb ht.ne', norm_smul, norm_neg, Complex.norm_real,
    Real.norm_of_nonneg ht.le]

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

/-- The image of a symbol decaying in the parameter under a complex-linear map `Φ` of the
coefficient spaces (`TauCeti.WeakParameterSymbol.map`) decays in the parameter:
`r Φ (a(x, ξ, r)) = Φ (r a(x, ξ, r))`. -/
theorem HasParameterDecay.map {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W'))
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) :
    (a.map Φ).HasParameterDecay := by
  obtain ⟨b, hb⟩ := ha
  exact ⟨b.map Φ, fun p r ↦ by rw [coefficient_map, coefficient_map, hb, map_smul]⟩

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
theorem neg_inv_mem {t : ℝ} (ht : 0 < t) : -(t : ℂ)⁻¹ ∈ R := by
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
  aestronglyMeasurable_iteratedFDeriv_of_ae_contDiffAt
    (.of_forall fun q ↦ (a.continuousOn_integrand hR q).aestronglyMeasurable measurableSet_Ioi)
    (.of_forall fun _ ↦ (ae_restrict_iff' measurableSet_Ioi).2
      (.of_forall fun _ ht ↦ (a.contDiff_integrand hR ht).contDiffAt))
    (by exact_mod_cast le_top)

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
  refine rpow_mul_le_splitWeight_one ht (hM _ hr p hp') ?_
  -- The derivatives of `b(·, -t⁻¹) = -t⁻¹ a(·, -t⁻¹)` bound `t⁻¹` times those of `a`.
  have h := hM' _ hr p hp'
  rw [coefficient_neg_inv_eq_smul hb, iteratedFDeriv_const_smul_apply
    (((a.contDiff_coefficient_apply hr).of_le (by exact_mod_cast le_top)).contDiffAt), norm_smul,
    norm_neg_inv_ofReal ht] at h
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

/-- If `a` vanishes at the positions outside a compact set `K`, for every frequency and parameter,
then so does its Balakrishnan integral. -/
theorem hasCompactSpatialSupport_balakrishnanIntegral {K : Set (CoordinateSpace n)}
    (hK : IsCompact K) (haK : ∀ x ∉ K, ∀ ξ r, a.coefficient (x, ξ) r = 0) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).HasCompactSpatialSupport :=
  Symbol.hasCompactSpatialSupport_iff.2
    ⟨K, hK, fun x hx ξ ↦ by simp [coefficient_balakrishnanIntegral, haK x hx ξ]⟩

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

/-- The Balakrishnan integral commutes with composition on the left by a symbol `f` that does not
depend on the parameter: `B_σ(f ∘ a) = f ∘ B_σ(a)`. For `f` the multiplication by a smooth
function `ψ(x)` of the position, this cuts the integral off in the position. -/
@[simp]
theorem balakrishnanIntegral_ofSymbol_comp {U : Type*} [NormedAddCommGroup U]
    [NormedSpace ℂ U] [CompleteSpace U] [CompleteSpace W] {m' : ℝ} (f : Symbol n W U m')
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) :
    balakrishnanIntegral hR hσ0 hσ1 (HasParameterDecay.comp_right (ofSymbol f) ha) =
      Symbol.inclusion (le_of_eq (by ring)) (f.comp (balakrishnanIntegral hR hσ0 hσ1 ha)) :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, Symbol.coefficient_inclusion,
      Symbol.coefficient_comp, coefficient_comp]
    -- Along the axis `f` is its own value; it is a fixed continuous linear map of the integrand.
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ ↦
        ContinuousLinearMap.compL ℂ V W U (f.coefficient p)
          (t ^ (-σ - 1) • a.coefficient p (-(t : ℂ)⁻¹))) fun t (ht : 0 < t) ↦ by
        simp [coefficient_ofSymbol f p (neg_inv_mem hR ht)],
      ContinuousLinearMap.integral_comp_comm _ (integrableOn_integrand hR hσ0 hσ1 ha p)]
    ext v
    simp

/-- The Balakrishnan integral commutes with the image under a complex-linear map `Φ` of the
coefficient spaces (`TauCeti.WeakParameterSymbol.map`): `B_σ(Φ ∘ a) = Φ ∘ B_σ(a)`. For instance
the scalar entries `ℓ ∘ B_σ(a) ∘ e` are the Balakrishnan integrals of the entries of `a`. -/
@[simp]
theorem balakrishnanIntegral_map {V' W' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
    [NormedAddCommGroup W'] [NormedSpace ℂ W'] [CompleteSpace W] [CompleteSpace W']
    (Φ : (V →L[ℂ] W) →L[ℂ] (V' →L[ℂ] W')) {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) :
    balakrishnanIntegral hR hσ0 hσ1 (ha.map Φ) =
      (balakrishnanIntegral hR hσ0 hσ1 ha).map (Φ.restrictScalars ℝ) :=
  Symbol.ext <| funext fun p ↦ by
    simp only [coefficient_balakrishnanIntegral, coefficient_map, Symbol.coefficient_map,
      ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.map_smul_of_tower]
    rw [← ContinuousLinearMap.integral_comp_comm _ (integrableOn_integrand hR hσ0 hσ1 ha p)]
    simp only [ContinuousLinearMap.map_smul_of_tower]

end Linear

/-! ### Negative powers read through an isomorphism -/

section ConjPower

variable (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

/-- **The Balakrishnan integral of a resolvent read through an isomorphism.** Let
`T : H ≃L[ℂ] V` be an isomorphism from a complex Hilbert space `H` onto a complex normed space `V`,
for instance onto a Hilbert space with an inner product that `T` does not preserve, and `A` a
strictly positive operator on `H`, so that its reading `T A T⁻¹` on `V`
(`ContinuousLinearEquiv.conjContinuousAlgEquiv`) is in general not self-adjoint. Let `a` be a
weakly parameter-dependent symbol, decaying in the parameter, whose value at `q = (x, ξ)` at the
reciprocal parameter `-t⁻¹`, `t > 0`, is a left inverse of `(T A T⁻¹ + t) / t`. Then for
`0 < σ < 1` the Balakrishnan integral of `a` at `q` is the reading `T A ^ (-σ) T⁻¹` of the power of
`A`:

`(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) t (T A T⁻¹ + t)⁻¹ dt = T A ^ (-σ) T⁻¹`.

This is the situation of a positive endomorphism of a fibre of a Hermitian vector bundle read in a
frame that is not orthonormal. -/
theorem coefficient_balakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (T : H ≃L[ℂ] V)
    {a : WeakParameterSymbol n R V V d m} (ha : a.HasParameterDecay)
    {q : CoordinateSpace n × CoordinateSpace n} {A : H →L[ℂ] H} (hA : IsStrictlyPositive A)
    (haA : ∀ t : ℝ, 0 < t →
      a.coefficient q (-(t : ℂ)⁻¹) * (T.conjContinuousAlgEquiv A + t • 1) = t • 1) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient q = T.conjContinuousAlgEquiv (A ^ (-σ)) := by
  set C := T.conjContinuousAlgEquiv
  have hC (r : ℝ) (X : H →L[ℂ] H) : C (r • X) = r • C X := by
    rw [← Complex.coe_smul, map_smul, Complex.coe_smul]
  -- Along the axis, `a` is the reading through `T` of the left inverse `t (A + t)⁻¹` of
  -- `(A + t) / t`.
  have h (t : ℝ) (ht : 0 < t) :
      a.coefficient q (-(t : ℂ)⁻¹) = C (t • Ring.inverse (A + t • 1)) := by
    have hunit : IsUnit (A + t • (1 : H →L[ℂ] H)) :=
      (hA.add_nonneg (smul_nonneg ht.le zero_le_one)).isUnit
    have hCA : C A + t • 1 = C (A + t • 1) := by
      rw [map_add, hC, map_one]
    calc a.coefficient q (-(t : ℂ)⁻¹)
        = a.coefficient q (-(t : ℂ)⁻¹) * (C (A + t • 1) * C (Ring.inverse (A + t • 1))) := by
          rw [← map_mul, Ring.mul_inverse_cancel _ hunit, map_one, mul_one]
      _ = C (t • Ring.inverse (A + t • 1)) := by
          rw [← mul_assoc, ← hCA, haA t ht, smul_mul_assoc, one_mul, hC]
  -- The reading through `T` is a continuous linear equivalence, so it commutes with the integral.
  rw [coefficient_balakrishnanIntegral, CFC.rpow_neg_eq_integral_ringInverse_add hA hσ0 hσ1, hC,
    ← C.toContinuousLinearEquiv_apply, ← ContinuousLinearEquiv.integral_comp_comm]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
  rw [h t ht, C.toContinuousLinearEquiv_apply, ← hC, smul_smul, Real.rpow_sub_one ht.ne',
    div_mul_cancel₀ _ ht.ne']

/-- **The Balakrishnan integral of the normalized resolvent of a symbol read through an
isomorphism.** Let `p` be a symbol of order `d` with values in the operators on a complex Banach
space `V`, parameter-elliptic on a set `R` of reciprocal parameters containing the open negative
real axis. At every `q = (x, ξ)` where `p(q) = T A T⁻¹` is the reading through an isomorphism
`T : H ≃L[ℂ] V` from a complex Hilbert space `H` of a strictly positive operator `A` on `H`, the
Balakrishnan integral of the normalized resolvent `(1 - r p)⁻¹` is `T A ^ (-σ) T⁻¹`, for
`0 < σ < 1`. When `V` is a Hilbert space, `T` need not preserve the inner products, so `p(q)` need
not be self-adjoint. -/
theorem coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow
    [CompleteSpace V] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H ≃L[ℂ] V) {p : Symbol n V V d} (hp : p.IsParameterElliptic R)
    {q : CoordinateSpace n × CoordinateSpace n} {A : H →L[ℂ] H} (hA : IsStrictlyPositive A)
    (hpA : p.coefficient q = T.conjContinuousAlgEquiv A) :
    (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient q =
      T.conjContinuousAlgEquiv (A ^ (-σ)) := by
  refine coefficient_balakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow hR hσ0 hσ1 T _ hA
    fun t ht ↦ ?_
  have ht' : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht.ne'
  -- `p(q) + t = t (1 - (-t⁻¹) p(q))`, and the normalized resolvent inverts `1 - (-t⁻¹) p(q)`.
  have hsplit : p.coefficient q + t • (1 : V →L[ℂ] V) =
      (t : ℂ) • (1 - (-(t : ℂ)⁻¹) • p.coefficient q) := by
    simp [smul_smul, ht', Complex.coe_smul, add_comm]
  rw [← hpA, hsplit, mul_smul_comm, ContinuousLinearMap.mul_def,
    coefficient_normalizedResolvent_comp q (neg_inv_mem hR ht),
    ← ContinuousLinearMap.one_def, Complex.coe_smul]

end ConjPower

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

`(sin (π σ) / π) ∫₀^∞ t ^ (-σ - 1) t (A + t)⁻¹ dt = A ^ (-σ)`.

This is the case `T = 1` of
`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow`. -/
theorem coefficient_balakrishnanIntegral_eq_rpow {a : WeakParameterSymbol n R V V d m}
    (ha : a.HasParameterDecay) {q : CoordinateSpace n × CoordinateSpace n} {A : V →L[ℂ] V}
    (hA : IsStrictlyPositive A)
    (haA : ∀ t : ℝ, 0 < t → a.coefficient q (-(t : ℂ)⁻¹) * (A + t • 1) = t • 1) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient q = A ^ (-σ) := by
  simpa using coefficient_balakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow hR hσ0 hσ1
    (.refl ℂ V) ha hA (by simpa using haA)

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
  simpa using coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow
    hR hσ0 hσ1 (.refl ℂ V) hp hq (by simp)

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
  have hcoef : (Symbol.besselPotential d : Symbol n V V d).coefficient q =
      algebraMap NNReal (V →L[ℂ] V) r := by
    rw [Symbol.coefficient_besselPotential, algebraMap_nnreal_eq_smul_one, hr, Complex.coe_smul,
      ContinuousLinearMap.one_def]
  rw [coefficient_balakrishnanIntegral_normalizedResolvent hR hσ0 hσ1 h
      (hcoef ▸ isStrictlyPositive_algebraMap hr0), hcoef, CFC.rpow_algebraMap_eq_smul_one,
    Symbol.coefficient_besselPotential]
  simp only [hr, ← Real.rpow_mul hw.le, Complex.coe_smul,
    ContinuousLinearMap.one_def]
  congr 2
  ring

end Power

/-! ### Asymptotic sums decaying in the parameter -/

section DecayingAsymptoticSum

variable {ms : ℕ → ℝ}

/-- Decay in the parameter depends only on the coefficients: a symbol with the coefficients of a
symbol of lower frequency order that decays in the parameter decays in the parameter. -/
theorem HasParameterDecay.of_coefficient_eq {m' : ℝ} {a : WeakParameterSymbol n R V W d m}
    {c : WeakParameterSymbol n R V W d m'} (hc : c.HasParameterDecay) (h : m' ≤ m)
    (hac : a.coefficient = c.coefficient) : a.HasParameterDecay := by
  obtain ⟨e, he⟩ := hc.inclusion h
  exact ⟨e, fun p r ↦ by rw [he, coefficient_inclusion, hac]⟩

/-- A weakly parameter-dependent symbol `b` of order `m₀` is an asymptotic sum `b ∼ ∑ₖ aₖ` of
symbols `aₖ` of orders `mₖ` **with remainders decaying in the parameter** if for every `N` the
remainder `b - ∑_{k < N} aₖ` is a weakly parameter-dependent symbol of order `m_N` which decays in
the parameter (`TauCeti.WeakParameterSymbol.HasParameterDecay`). It is in particular an asymptotic
sum (`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum`). The decay of the
remainders is what makes the Balakrishnan integral of `b` the asymptotic sum of the Balakrishnan
integrals of the `aₖ`
(`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum.isAsymptoticSum_balakrishnanIntegral`). -/
def IsDecayingAsymptoticSum (b : WeakParameterSymbol n R V W d (ms 0))
    (a : ∀ k, WeakParameterSymbol n R V W d (ms k)) : Prop :=
  ∀ N, ∃ c : WeakParameterSymbol n R V W d (ms N), c.HasParameterDecay ∧
    b.coefficient - ∑ k ∈ Finset.range N, (a k).coefficient = c.coefficient

variable {b : WeakParameterSymbol n R V W d (ms 0)} {a : ∀ k, WeakParameterSymbol n R V W d (ms k)}

theorem isDecayingAsymptoticSum_iff :
    b.IsDecayingAsymptoticSum a ↔ ∀ N, ∃ c : WeakParameterSymbol n R V W d (ms N),
      c.HasParameterDecay ∧ b.coefficient - ∑ k ∈ Finset.range N, (a k).coefficient =
        c.coefficient :=
  Iff.rfl

theorem IsDecayingAsymptoticSum.isAsymptoticSum (hb : b.IsDecayingAsymptoticSum a) :
    b.IsAsymptoticSum a :=
  isAsymptoticSum_iff.2 fun N ↦ (isDecayingAsymptoticSum_iff.1 hb N).imp fun _ hc ↦ hc.2

/-- The sum of an expansion with decaying remainders decays in the parameter: it is the remainder
after no terms. -/
theorem IsDecayingAsymptoticSum.hasParameterDecay (hb : b.IsDecayingAsymptoticSum a) :
    b.HasParameterDecay := by
  obtain ⟨c, hc, hbc⟩ := isDecayingAsymptoticSum_iff.1 hb 0
  exact hc.of_coefficient_eq le_rfl (by simpa using hbc)

/-- A term of an expansion with decaying remainders decays in the parameter, as the difference of
two consecutive remainders, provided the next order is not larger. -/
theorem IsDecayingAsymptoticSum.hasParameterDecay_term (hb : b.IsDecayingAsymptoticSum a)
    {k : ℕ} (hk : ms (k + 1) ≤ ms k) : (a k).HasParameterDecay := by
  obtain ⟨c, hc, hbc⟩ := isDecayingAsymptoticSum_iff.1 hb k
  obtain ⟨c', hc', hbc'⟩ := isDecayingAsymptoticSum_iff.1 hb (k + 1)
  refine (hc.sub (hc'.inclusion hk)).of_coefficient_eq le_rfl ?_
  rw [coefficient_sub, coefficient_inclusion, ← hbc, ← hbc', Finset.sum_range_succ]
  abel

/-- A symbol decaying in the parameter is the asymptotic sum, with decaying remainders, of the
expansion whose only nonzero term is the symbol itself. -/
theorem HasParameterDecay.isDecayingAsymptoticSum_single (hb : b.HasParameterDecay) :
    b.IsDecayingAsymptoticSum (Pi.single 0 b) := by
  refine isDecayingAsymptoticSum_iff.2 ?_
  rintro (_ | N)
  · exact ⟨b, hb, by simp⟩
  · refine ⟨0, hasParameterDecay_zero, ?_⟩
    simp [Finset.sum_range_succ']

/-- **Asymptotic summation with decaying remainders.** Let `m₀ ≥ m₁ ≥ ⋯` be orders tending to
`-∞` and let `aₖ` be weakly parameter-dependent symbols of orders `mₖ` which decay in the parameter.
Then they have an asymptotic sum whose remainders decay in the parameter. -/
theorem exists_isDecayingAsymptoticSum (hms : Antitone ms)
    (hms' : Filter.Tendsto ms Filter.atTop Filter.atBot)
    {a : ∀ k, WeakParameterSymbol n R V W d (ms k)} (ha : ∀ k, (a k).HasParameterDecay) :
    ∃ b : WeakParameterSymbol n R V W d (ms 0), b.IsDecayingAsymptoticSum a := by
  -- Sum the `aₖ` and the `r aₖ` simultaneously: `r` times a remainder of the first sum is the
  -- corresponding remainder of the second.
  choose c hc using fun k ↦ hasParameterDecay_iff.1 (ha k)
  obtain ⟨b, b', hb, hb', hbb'⟩ := exists_isAsymptoticSum_and_coefficient_eq_smul hms hms'
    (m' := fun k ↦ ms k - d) (fun _ _ h ↦ sub_le_sub_right (hms h) d)
    (by simpa only [sub_eq_add_neg] using Filter.tendsto_atBot_add_const_right _ (-d) hms') a c
    (fun r ↦ r) hc
  refine ⟨b, isDecayingAsymptoticSum_iff.2 fun N ↦ ?_⟩
  obtain ⟨e, he⟩ := isAsymptoticSum_iff.1 hb N
  obtain ⟨e', he'⟩ := isAsymptoticSum_iff.1 hb' N
  refine ⟨e, hasParameterDecay_iff.2 ⟨e', fun p r ↦ ?_⟩, he⟩
  rw [← he', ← he]
  simp [hbb', hc, smul_sub, Finset.smul_sum]

end DecayingAsymptoticSum

/-! ### Homogeneous expansions -/

section Classical

variable (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

/-- **Quasi-homogeneity becomes homogeneity.** If `a` is quasi-homogeneous of degree `μ` above the
radius `ρ` under `(ξ, r) ↦ (t ξ, t ^ (-d) r)`, its Balakrishnan integral is homogeneous of degree
`μ - d σ` in the frequency above `ρ`. -/
theorem IsQuasiHomogeneousAbove.isHomogeneousAbove_balakrishnanIntegral
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) {μ ρ : ℝ}
    (haμ : a.IsQuasiHomogeneousAbove μ ρ) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).IsHomogeneousAbove (μ - d * σ) ρ := by
  refine Symbol.isHomogeneousAbove_iff.2 fun x ξ hξ t ht ↦ ?_
  have ht0 : 0 < t := zero_lt_one.trans_le ht
  have htd : 0 < t ^ d := Real.rpow_pos_of_pos ht0 d
  rw [coefficient_balakrishnanIntegral, coefficient_balakrishnanIntegral,
    smul_comm (t ^ (μ - d * σ))]
  congr 1
  -- Substitute `s = t ^ d u` in `∫₀^∞ s ^ (-σ - 1) a(x, t ξ, -s⁻¹) ds`, then use
  -- `a(x, t ξ, t ^ (-d) (-u⁻¹)) = t ^ μ a(x, ξ, -u⁻¹)`.
  have hsub := integral_comp_mul_left_Ioi'
    (fun s : ℝ ↦ s ^ (-σ - 1) • a.coefficient (x, t • ξ) (-(s : ℂ)⁻¹)) 0 htd
  rw [mul_zero] at hsub
  rw [← hsub, setIntegral_congr_fun measurableSet_Ioi (g := fun u : ℝ ↦
      (t ^ (d * (-σ - 1)) * t ^ μ) • u ^ (-σ - 1) • a.coefficient (x, ξ) (-(u : ℂ)⁻¹))
      fun u (hu : 0 < u) ↦ ?_, integral_smul, smul_smul]
  · congr 1
    rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
    congr 1
    ring
  -- The dilated reciprocal parameter `-(t ^ d u)⁻¹` stays on the negative real axis.
  have hz : -(((t ^ d * u : ℝ)) : ℂ)⁻¹ = ((t ^ d)⁻¹ : ℝ) • -(u : ℂ)⁻¹ := by
    rw [Complex.real_smul]
    push_cast
    rw [mul_inv]
    ring
  have htu : ((t ^ d)⁻¹ : ℝ) • -(u : ℂ)⁻¹ ∈ R := hz ▸ neg_inv_mem hR (mul_pos htd hu)
  dsimp only
  rw [hz, isQuasiHomogeneousAbove_iff.1 haμ x ξ hξ _ (neg_inv_mem hR hu) t ht htu,
    Real.mul_rpow htd.le hu.le, ← Real.rpow_mul ht0.le]
  simp only [smul_smul]
  congr 1
  ring

variable {ms : ℕ → ℝ}

/-- The Balakrishnan integral respects linear relations between symbols of different orders: if the
coefficients satisfy `a - ∑ᵢ aᵢ = c`, so do those of the integrals. -/
theorem coefficient_balakrishnanIntegral_sub_sum {ι : Type*} (s : Finset ι) {m' : ℝ}
    {a : WeakParameterSymbol n R V W d m} (ha : a.HasParameterDecay) {mᵢ : ι → ℝ}
    {as : ∀ i, WeakParameterSymbol n R V W d (mᵢ i)} (has : ∀ i, (as i).HasParameterDecay)
    {c : WeakParameterSymbol n R V W d m'} (hc : c.HasParameterDecay)
    (h : a.coefficient - ∑ i ∈ s, (as i).coefficient = c.coefficient) :
    (balakrishnanIntegral hR hσ0 hσ1 ha).coefficient -
        ∑ i ∈ s, (balakrishnanIntegral hR hσ0 hσ1 (has i)).coefficient =
      (balakrishnanIntegral hR hσ0 hσ1 hc).coefficient := by
  funext p
  simp only [Pi.sub_apply, Finset.sum_apply, coefficient_balakrishnanIntegral, ← Finset.smul_sum,
    ← smul_sub]
  congr 1
  rw [← integral_finsetSum _ fun i _ ↦ integrableOn_integrand hR hσ0 hσ1 (has i) p,
    ← integral_sub (integrableOn_integrand hR hσ0 hσ1 ha p)
      (integrable_finsetSum _ fun i _ ↦ integrableOn_integrand hR hσ0 hσ1 (has i) p)]
  congr 1
  funext t
  rw [← Finset.smul_sum, ← smul_sub]
  congr 1
  simpa only [Pi.sub_apply, Finset.sum_apply] using congrFun (congrFun h p) (-(t : ℂ)⁻¹)

/-- **The Balakrishnan integral preserves asymptotic expansions.** If `b ∼ ∑ₖ aₖ` with remainders
decaying in the parameter, for orders `m₀ ≥ m₁ ≥ ⋯`, then the Balakrishnan integral of `b`, of
order `m₀ - d σ`, is the asymptotic sum of the Balakrishnan integrals of the `aₖ`, of orders
`mₖ - d σ`. -/
theorem IsDecayingAsymptoticSum.isAsymptoticSum_balakrishnanIntegral (hms : Antitone ms)
    {b : WeakParameterSymbol n R V W d (ms 0)} {a : ∀ k, WeakParameterSymbol n R V W d (ms k)}
    (hb : b.IsDecayingAsymptoticSum a) :
    (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay).IsAsymptoticSum
      (m := fun k ↦ ms k - d * σ) fun k ↦
        balakrishnanIntegral hR hσ0 hσ1 (hb.hasParameterDecay_term (hms k.le_succ)) := by
  refine Symbol.isAsymptoticSum_iff.2 fun N ↦ ?_
  obtain ⟨c, hc, hbc⟩ := isDecayingAsymptoticSum_iff.1 hb N
  exact ⟨balakrishnanIntegral hR hσ0 hσ1 hc,
    coefficient_balakrishnanIntegral_sub_sum hR hσ0 hσ1 _ _ _ hc hbc⟩

/-- **Truncating an expansion with decaying remainders.** Let `b ∼ ∑ⱼ tⱼ` with remainders decaying
in the parameter, for symbols `tⱼ` of orders `mⱼ` that decay in the parameter, and let `a` be a
symbol of an order `m` at least `m₀` and `m_N`, decaying in the parameter, whose coefficients are
those of the truncation `∑_{j < N} tⱼ`. Then the Balakrishnan integral of `a` is that of `b`
minus a symbol of order `m_N - d σ`, the integral of the remainder `b - ∑_{j < N} tⱼ`. -/
theorem IsDecayingAsymptoticSum.exists_balakrishnanIntegral_sum_eq_sub
    {b : WeakParameterSymbol n R V W d (ms 0)} {t : ∀ j, WeakParameterSymbol n R V W d (ms j)}
    (hb : b.IsDecayingAsymptoticSum t) {N : ℕ} (h0 : ms 0 ≤ m) (hN : ms N ≤ m)
    (ht : ∀ j, (t j).HasParameterDecay) {a : WeakParameterSymbol n R V W d m}
    (ha : a.HasParameterDecay) (h : a.coefficient = ∑ j ∈ Finset.range N, (t j).coefficient) :
    ∃ e : Symbol n V W (ms N - d * σ),
      balakrishnanIntegral hR hσ0 hσ1 ha =
        Symbol.inclusion (by linarith)
            (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay) -
          Symbol.inclusion (by linarith) e := by
  obtain ⟨c, hc, hbc⟩ := isDecayingAsymptoticSum_iff.1 hb N
  refine ⟨balakrishnanIntegral hR hσ0 hσ1 hc, Symbol.ext ?_⟩
  -- Both `b - ∑_{j < N} tⱼ = c` and `a - ∑_{j < N} tⱼ = 0` pass to the integrals.
  have hb' := coefficient_balakrishnanIntegral_sub_sum hR hσ0 hσ1 (Finset.range N)
    hb.hasParameterDecay ht hc hbc
  have ha' := coefficient_balakrishnanIntegral_sub_sum hR hσ0 hσ1 (Finset.range N) ha ht
    (hasParameterDecay_zero (m := 0)) (by rw [h, sub_self, coefficient_zero])
  rw [balakrishnanIntegral_zero, Symbol.coefficient_zero, sub_eq_zero] at ha'
  rw [Symbol.coefficient_sub, Symbol.coefficient_inclusion, Symbol.coefficient_inclusion, ← hb',
    ha', sub_sub_cancel]

variable {b : WeakParameterSymbol n R V W d m} {bs : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j)}

/-- **The Balakrishnan integral of a quasi-homogeneous expansion is classical.** Let `b` be a
weakly parameter-dependent symbol of frequency order `m` and anisotropy `d` with an asymptotic
expansion `b ∼ ∑ⱼ bⱼ` into symbols `bⱼ` of orders `m - j` whose remainders decay in the parameter
(`TauCeti.WeakParameterSymbol.IsDecayingAsymptoticSum`), each `bⱼ` quasi-homogeneous of degree
`m - j` above some radius, as are the terms of the resolvent parametrix of a classical elliptic
operator of order `d` at large frequencies. Then the Balakrishnan integral of `b`, of order
`m - d σ`, is a classical symbol: it is the asymptotic sum
(`TauCeti.ClassicalSymbol.ofIsAsymptoticSum`) of the integrals of the `bⱼ`, each classical with a
single homogeneous term (`TauCeti.ClassicalSymbol.ofIsHomogeneousAbove`). Its full symbol is the
Balakrishnan integral of `b` (`TauCeti.WeakParameterSymbol.toSymbol_classicalBalakrishnanIntegral`),
and its homogeneous term of
degree `m - d σ - j` is the Balakrishnan integral of `bⱼ` at large frequencies
(`TauCeti.WeakParameterSymbol.coefficient_term_classicalBalakrishnanIntegral`). -/
def classicalBalakrishnanIntegral (b : WeakParameterSymbol n R V W d m)
    (bs : ∀ j : ℕ, WeakParameterSymbol n R V W d (m - j))
    (hbs : ∀ j, ∃ ρ, (bs j).IsQuasiHomogeneousAbove (m - j) ρ)
    (hb : IsDecayingAsymptoticSum (ms := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl b) bs) :
    ClassicalSymbol n V W (m - d * σ) :=
  ClassicalSymbol.ofIsAsymptoticSum (b := Symbol.inclusion (by simp)
      (balakrishnanIntegral hR hσ0 hσ1 hb.hasParameterDecay))
    (fun j ↦ ClassicalSymbol.ofIsHomogeneousAbove (Symbol.inclusion (le_of_eq (by ring))
      (balakrishnanIntegral hR hσ0 hσ1
        (hb.hasParameterDecay_term ((antitone_const_tsub.comp_monotone Nat.mono_cast) j.le_succ))))
      ((hbs j).imp fun _ hρ ↦
        ((hρ.isHomogeneousAbove_balakrishnanIntegral hR hσ0 hσ1 _).congr_degree (by ring)).inclusion
          _))
    (Symbol.isAsymptoticSum_iff.2 fun N ↦ by
      obtain ⟨c, hc⟩ := Symbol.isAsymptoticSum_iff.1
        (hb.isAsymptoticSum_balakrishnanIntegral hR hσ0 hσ1
          (show Antitone fun j : ℕ ↦ m - j from antitone_const_tsub.comp_monotone Nat.mono_cast)) N
      exact ⟨Symbol.inclusion (le_of_eq (by ring)) c, by
        simpa only [ClassicalSymbol.toSymbol_ofIsHomogeneousAbove, Symbol.coefficient_inclusion]
          using hc⟩)

variable (hbs : ∀ j, ∃ ρ, (bs j).IsQuasiHomogeneousAbove (m - j) ρ)
  (hb : IsDecayingAsymptoticSum (ms := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl b) bs)

/-- The full symbol of the classical Balakrishnan integral of an expansion `b ∼ ∑ⱼ bⱼ` is the
Balakrishnan integral of `b`. -/
@[simp]
theorem toSymbol_classicalBalakrishnanIntegral :
    (classicalBalakrishnanIntegral hR hσ0 hσ1 b bs hbs hb).toSymbol =
      balakrishnanIntegral hR hσ0 hσ1
        (hb.hasParameterDecay.of_coefficient_eq (a := b) (by simp) (by simp)) :=
  Symbol.ext <| funext fun p ↦ by
    simp [classicalBalakrishnanIntegral, ClassicalSymbol.toSymbol_ofIsAsymptoticSum]

/-- The homogeneous term of degree `m - d σ - j` of the Balakrishnan integral of an expansion
`b ∼ ∑ⱼ bⱼ` is the Balakrishnan integral of `bⱼ` at every nonzero frequency of norm at least a
radius above which `bⱼ` is quasi-homogeneous. -/
theorem coefficient_term_classicalBalakrishnanIntegral (j : ℕ) {ρ : ℝ}
    (hρ : (bs j).IsQuasiHomogeneousAbove (m - j) ρ) {x ξ : CoordinateSpace n} (hξ : ρ ≤ ‖ξ‖)
    (hξ0 : ξ ≠ 0) :
    ((classicalBalakrishnanIntegral hR hσ0 hσ1 b bs hbs hb).term j).coefficient (x, ξ) =
      (balakrishnanIntegral hR hσ0 hσ1
        (hb.hasParameterDecay_term
          ((antitone_const_tsub.comp_monotone Nat.mono_cast) j.le_succ))).coefficient (x, ξ) := by
  rw [classicalBalakrishnanIntegral,
    ClassicalSymbol.coefficient_term_ofIsAsymptoticSum_ofIsHomogeneousAbove _ _ j
      (((hρ.isHomogeneousAbove_balakrishnanIntegral hR hσ0 hσ1 _).congr_degree
        (by ring)).inclusion _) hξ hξ0, Symbol.coefficient_inclusion]

/-- The principal symbol of the Balakrishnan integral of an expansion `b ∼ ∑ⱼ bⱼ` is the
Balakrishnan integral of the leading term `b₀` at every nonzero frequency of norm at least a radius
above which `b₀` is quasi-homogeneous. -/
theorem coefficient_principal_classicalBalakrishnanIntegral {ρ : ℝ}
    (hρ : (bs 0).IsQuasiHomogeneousAbove (m - (0 : ℕ)) ρ) {x ξ : CoordinateSpace n}
    (hξ : ρ ≤ ‖ξ‖) (hξ0 : ξ ≠ 0) :
    (classicalBalakrishnanIntegral hR hσ0 hσ1 b bs hbs hb).principal.coefficient (x, ξ) =
      (balakrishnanIntegral hR hσ0 hσ1
        (hb.hasParameterDecay_term
          ((antitone_const_tsub.comp_monotone Nat.mono_cast) (Nat.le_succ 0)))).coefficient
        (x, ξ) := by
  rw [ClassicalSymbol.coefficient_principal]
  exact coefficient_term_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb 0 hρ hξ hξ0

end Classical

/-! ### Principal symbols of negative powers -/

section ClassicalConjPower

variable (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

/-- **The principal symbol of a negative power, read through an isomorphism.** Let `b ∼ ∑ⱼ bⱼ` be
an expansion as in `TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`, with `b₀`
quasi-homogeneous above the radius `ρ`, and let `0 < σ < 1`. At a nonzero frequency `ξ` with
`‖ξ‖ ≥ ρ` where the leading term `b₀` is, at the reciprocal parameters `-t⁻¹` of the negative real
axis, a left inverse of `(T A T⁻¹ + t) / t`, for an isomorphism `T : H ≃L[ℂ] V` from a complex
Hilbert space `H` and a strictly positive operator `A` on `H`, the principal symbol of the
Balakrishnan integral of `b` is `T A ^ (-σ) T⁻¹`. -/
theorem coefficient_principal_classicalBalakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (T : H ≃L[ℂ] V) (b : WeakParameterSymbol n R V V d m)
    (bs : ∀ j : ℕ, WeakParameterSymbol n R V V d (m - j))
    (hbs : ∀ j, ∃ ρ, (bs j).IsQuasiHomogeneousAbove (m - j) ρ)
    (hb : IsDecayingAsymptoticSum (ms := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl b) bs)
    {ρ : ℝ} (hρ : (bs 0).IsQuasiHomogeneousAbove (m - (0 : ℕ)) ρ) {x ξ : CoordinateSpace n}
    (hξ : ρ ≤ ‖ξ‖) (hξ0 : ξ ≠ 0) {A : H →L[ℂ] H} (hA : IsStrictlyPositive A)
    (hbA : ∀ t : ℝ, 0 < t →
      (bs 0).coefficient (x, ξ) (-(t : ℂ)⁻¹) * (T.conjContinuousAlgEquiv A + t • 1) = t • 1) :
    (classicalBalakrishnanIntegral hR hσ0 hσ1 b bs hbs hb).principal.coefficient (x, ξ) =
      T.conjContinuousAlgEquiv (A ^ (-σ)) := by
  rw [coefficient_principal_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb hρ hξ hξ0]
  exact coefficient_balakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow hR hσ0 hσ1 T _ hA hbA

end ClassicalConjPower

section ClassicalPower

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (hR : ∀ t : ℝ, t < 0 → (t : ℂ) ∈ R) (hσ0 : 0 < σ) (hσ1 : σ < 1)

/-- **The principal symbol of a negative power.** Let `b ∼ ∑ⱼ bⱼ` be an expansion as in
`TauCeti.WeakParameterSymbol.classicalBalakrishnanIntegral`, with `b₀` quasi-homogeneous above the
radius `ρ`, and let `0 < σ < 1`. At a nonzero frequency `ξ` with `‖ξ‖ ≥ ρ` where the leading term
`b₀` is, at the reciprocal parameters `-t⁻¹` of the negative real axis, a left inverse of
`(A + t) / t` for a strictly positive operator `A`, the principal symbol of the Balakrishnan
integral of `b` is `A ^ (-σ)`. For the resolvent parametrix of an elliptic operator of order `d`
with principal symbol `A` at `(x, ξ)`, this is the principal symbol `σ(A) ^ (-σ)` of the power. -/
theorem coefficient_principal_classicalBalakrishnanIntegral_eq_rpow
    (b : WeakParameterSymbol n R V V d m) (bs : ∀ j : ℕ, WeakParameterSymbol n R V V d (m - j))
    (hbs : ∀ j, ∃ ρ, (bs j).IsQuasiHomogeneousAbove (m - j) ρ)
    (hb : IsDecayingAsymptoticSum (ms := fun j : ℕ ↦ m - j) (inclusion (by simp) le_rfl b) bs)
    {ρ : ℝ} (hρ : (bs 0).IsQuasiHomogeneousAbove (m - (0 : ℕ)) ρ) {x ξ : CoordinateSpace n}
    (hξ : ρ ≤ ‖ξ‖) (hξ0 : ξ ≠ 0) {A : V →L[ℂ] V} (hA : IsStrictlyPositive A)
    (hbA : ∀ t : ℝ, 0 < t → (bs 0).coefficient (x, ξ) (-(t : ℂ)⁻¹) * (A + t • 1) = t • 1) :
    (classicalBalakrishnanIntegral hR hσ0 hσ1 b bs hbs hb).principal.coefficient (x, ξ) =
      A ^ (-σ) := by
  simpa using coefficient_principal_classicalBalakrishnanIntegral_eq_conjContinuousAlgEquiv_rpow
    hR hσ0 hσ1 (.refl ℂ V) b bs hbs hb hρ hξ hξ0 hA (by simpa using hbA)

/-- **The Balakrishnan integral of the normalized resolvent of a symbol homogeneous at large
frequencies is classical.** Let `p` be a symbol of order `d` with values in the operators on a
complex Hilbert space, parameter-elliptic on a set of reciprocal parameters containing the open
negative real axis, and homogeneous of degree `d` above the radius `ρ`. For `0 < σ < 1`, the
Balakrishnan integral of its normalized resolvent `(1 - r p)⁻¹` is a classical symbol of order
`-d σ`, which is its own principal symbol at every nonzero frequency of norm at least `ρ`. There it
is `T A ^ (-σ) T⁻¹` wherever `p(x, ξ) = T A T⁻¹` for an isomorphism `T` of Hilbert spaces and a
strictly positive `A`
(`coefficient_balakrishnanIntegral_normalizedResolvent_eq_conjContinuousAlgEquiv_rpow`), in
particular `p(x, ξ) ^ (-σ)` wherever `p(x, ξ)` is strictly positive
(`TauCeti.WeakParameterSymbol.coefficient_balakrishnanIntegral_normalizedResolvent`). -/
theorem exists_classicalSymbol_balakrishnanIntegral_normalizedResolvent {p : Symbol n V V d}
    (hp : p.IsParameterElliptic R) {ρ : ℝ} (hpd : p.IsHomogeneousAbove d ρ) :
    ∃ a : ClassicalSymbol n V V (0 - d * σ),
      a.toSymbol = balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp) ∧
      ∀ x ξ, ρ ≤ ‖ξ‖ → ξ ≠ 0 →
        a.principal.coefficient (x, ξ) =
          (balakrishnanIntegral hR hσ0 hσ1 (hasParameterDecay_normalizedResolvent hp)).coefficient
            (x, ξ) := by
  set q := normalizedResolvent p hp
  have hq := hasParameterDecay_normalizedResolvent hp
  -- The expansion of `q` with the single term `q`.
  set b₀ : WeakParameterSymbol n R V V d (0 - ((0 : ℕ) : ℝ)) := inclusion (by simp) le_rfl q
  set bs : ∀ j : ℕ, WeakParameterSymbol n R V V d (0 - j) := Pi.single 0 b₀
  have hb : IsDecayingAsymptoticSum (ms := fun j : ℕ ↦ 0 - j) b₀ bs :=
    (hq.inclusion (by simp)).isDecayingAsymptoticSum_single
  have hρ : (bs 0).IsQuasiHomogeneousAbove (0 - ((0 : ℕ) : ℝ)) ρ := by
    simpa [bs, b₀] using (isQuasiHomogeneousAbove_normalizedResolvent (hp := hp) hpd).inclusion
      (m' := 0 - ((0 : ℕ) : ℝ)) (by simp)
  have hbs : ∀ j, ∃ ρ, (bs j).IsQuasiHomogeneousAbove (0 - j) ρ := by
    rintro (_ | j)
    · exact ⟨ρ, hρ⟩
    · exact ⟨0, by simp [bs]⟩
  refine ⟨classicalBalakrishnanIntegral hR hσ0 hσ1 q bs hbs hb,
    toSymbol_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb, fun x ξ hξ hξ0 ↦ ?_⟩
  rw [coefficient_principal_classicalBalakrishnanIntegral hR hσ0 hσ1 hbs hb hρ hξ hξ0]
  simp [coefficient_balakrishnanIntegral, bs, b₀, q]

end ClassicalPower

end WeakParameterSymbol

end TauCeti

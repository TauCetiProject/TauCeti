/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Ellipticity.InverseCoercive
public import TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WeakSolution
import TauCeti.Analysis.PDE.EnergyForm.InverseCoercive

/-!
# The weak maximum principle for inverse-coercive parabolic operators

Let `Ω ⊆ ℝⁿ` be open and let

`L(t) u = -∂ᵢ(aⁱʲ(t, ·) ∂ⱼu) + bⁱ(t, ·) ∂ᵢu + c(t, ·) u`

have coefficients jointly measurable in `(t, x)`. For almost every `t`, let `a(t, ·)`, not
necessarily symmetric, be uniformly elliptic on `Ω` in the almost-everywhere inverse-coercive sense
(`TauCeti.PDE.IsUniformlyEllipticAE`) with constants `λ, Λ`, and let `‖b(t, ·)‖ ≤ β` and
`|c(t, ·)| ≤ γ` almost everywhere on `Ω`. This file proves the weak comparison principle for
`∂ₜu + L(t) u = f`, and, when `c ≥ 0`, the weak maximum and minimum principles for weak sub- and
supersolutions with arbitrary lateral boundary values, and the `L^∞` bound for weak solutions.

The energy forms of `L(t)` do not change when the coefficients are replaced, jointly measurably in
`(t, x)`, by coefficients satisfying their bounds at every point of `Ω`
(`TauCeti.PDE.IsUniformlyEllipticAE.exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq`), so the
principles follow from those of `TauCeti.Analysis.PDE.MaximumPrinciple.Parabolic.WeakSolution`. The
replacement agrees with `c` almost everywhere, so it keeps the sign of `c`.

## Main declarations

All are in the namespace `TauCeti.PDE.IsUniformlyEllipticAE`.

* `le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`: the comparison principle, with no sign
  condition on `c`.
* `ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem` and
  `ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem`: the maximum
  principle for subsolutions and the minimum principle for supersolutions, with lateral values.
* `ae_abs_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`: the `L^∞` bound.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., §7.1, for weak solutions of the
  parabolic Dirichlet problem.
* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Chapter VI, for weak solutions of parabolic equations and their maximum principle.
-/

public section

noncomputable section

open MeasureTheory Set TopologicalSpace Filter
open scoped InnerProductSpace

namespace TauCeti.PDE.IsUniformlyEllipticAE

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {mu : Measure (EuclideanSpace ℝ ι)}
  [mu.IsAddHaarMeasure] {Omega : Opens (EuclideanSpace ℝ ι)}

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

variable {a : ℝ → EuclideanSpace ℝ ι → Matrix ι ι ℝ}
  {b : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {c : ℝ → EuclideanSpace ℝ ι → ℝ}
  {t₀ t₁ lam Lam beta gamma : ℝ}
  (ha : AEStronglyMeasurable (Function.uncurry a)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hb : AEStronglyMeasurable (Function.uncurry b)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hc : AEStronglyMeasurable (Function.uncurry c)
    ((volume.restrict (Ioo t₀ t₁)).prod (mu.restrict Omega)))
  (hell : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
    IsUniformlyEllipticAE mu (Omega : Set (EuclideanSpace ℝ ι)) (a t) lam Lam)
  (hb_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖b t x‖ ≤ beta)
  (hc_bound : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, ‖c t x‖ ≤ gamma)

include ha hb hc hell hb_bound hc_bound

/-- **The weak comparison principle for the parabolic Dirichlet problem for inverse-coercive
coefficients.** Let the coefficients of `L(t)` be jointly measurable on `(t₀, t₁) × Ω`, and for
almost every `t` let `a(t, ·)` be inverse-coercive on `Ω` with constants `λ, Λ`, and `‖b(t, ·)‖ ≤ β`
and `|c(t, ·)| ≤ γ` almost everywhere on `Ω`. Let `u₁, u₂ ∈ L²(t₀, t₁; H¹₀(Ω))` have weak time
derivatives `u₁', u₂' ∈ L²(t₀, t₁; H⁻¹(Ω))`, with `u₁` a weak subsolution and `u₂` a weak
supersolution of `∂ₜu + L(t) u = f`: for almost every `t` and every `v ∈ H¹₀(Ω)` with `v ≥ 0`,

`u₁'(t)(v) + a_t(u₁(t), v) ≤ f(t)(v) ≤ u₂'(t)(v) + a_t(u₂(t), v)`.

If their continuous `L²(Ω)`-valued representatives satisfy `w₁(t₀) ≤ w₂(t₀)`, then
`w₁(t) ≤ w₂(t)` for every `t ∈ [t₀, t₁]`. No sign condition on `c` is needed. -/
theorem le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    {f : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {u₁ u₂ : ℝ → W1p0 mu Omega 2}
    {u₁' u₂' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w₁ w₂ : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h₁ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₁ t))) u₁' 1)
    (h₂ : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u₂ t))) u₂' 1)
    (hu₁ : MemLp u₁ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₁' : MemLp u₁' 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂ : MemLp u₂ 2 (volume.restrict (Ioo t₀ t₁)))
    (hu₂' : MemLp u₂' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u₁' t v + energyFormH1 (a t) (b t) (c t) (u₁ t : W1p mu Omega 2) (v : W1p mu Omega 2) ≤
        f t v)
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      f t v ≤
        u₂' t v + energyFormH1 (a t) (b t) (c t) (u₂ t : W1p mu Omega 2) (v : W1p mu Omega 2))
    (hw₁ : ContinuousOn w₁ (Icc t₀ t₁))
    (hae₁ : (fun t => W1p0.valueL (u₁ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₁)
    (hw₂ : ContinuousOn w₂ (Icc t₀ t₁))
    (hae₂ : (fun t => W1p0.valueL (u₂ t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w₂)
    (h₀ : w₁ t₀ ≤ w₂ t₀) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    w₁ t ≤ w₂ t := by
  obtain ⟨a', b', c', ha', hb', hc', hell', hb'_bound, hc'_bound, hcongr⟩ :=
    exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq ha hb hc hell hb_bound hc_bound
  refine PDE.le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 (f := f) ha' hb' hc' hell' hb'_bound
    hc'_bound h₁ h₂ hu₁ hu₁' hu₂ hu₂' ?_ ?_ hw₁ hae₁ hw₂ hae₂ h₀ ht
  · filter_upwards [hsub, hcongr] with r h ⟨g₁, g₂, g₃⟩ v hv
    exact energyFormH1_congr_ae g₁ g₂ g₃ (u₁ r : W1p mu Omega 2) v ▸ h v hv
  · filter_upwards [hsup, hcongr] with r h ⟨g₁, g₂, g₃⟩ v hv
    exact energyFormH1_congr_ae g₁ g₂ g₃ (u₂ r : W1p mu Omega 2) v ▸ h v hv

/-- **The weak maximum principle at a level `k ≥ 0` with nonzero lateral boundary values, for
inverse-coercive coefficients.** Under the hypotheses on the coefficients of
`TauCeti.PDE.IsUniformlyEllipticAE.le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose
moreover that `c ≥ 0`. Let `u ∈ L²(t₀, t₁; H¹(Ω))` be such that its image in `H⁻¹(Ω)` has a weak
time derivative `u' ∈ L²(t₀, t₁; H⁻¹(Ω))`, and let `u` be a weak subsolution of `∂ₜu + L(t) u = 0`:
`u'(t)(v) + a_t(u(t), v) ≤ 0` for every `v ∈ H¹₀(Ω)` with `v ≥ 0`, for almost every `t`. Suppose
that `u ≤ k` on the lateral boundary `(t₀, t₁) × ∂Ω`, in the sense that `(u(t) - k)⁺ ∈ H¹₀(Ω)` for
almost every `t`. If the continuous `L²(Ω)`-valued representative `w` of `u` satisfies `w(t₀) ≤ k`
almost everywhere in `Ω`, then `w(t) ≤ k` almost everywhere in `Ω` for every `t ∈ [t₀, t₁]`. -/
theorem ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p.value (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hbdry : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      W1p.posPartAbove (by norm_num) hk (u t) ∈ w1p0Submodule mu Omega 2)
    (hsub : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      u' t v + energyFormH1 (a t) (b t) (c t) (u t) (v : W1p mu Omega 2) ≤ 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p.value (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, w t₀ x ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, w t x ≤ k := by
  obtain ⟨a', b', c', ha', hb', hc', hell', hb'_bound, hc'_bound, hcongr⟩ :=
    exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq ha hb hc hell hb_bound hc_bound
  refine PDE.ae_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem ha' hb' hc'
    hell' hb'_bound hc'_bound ?_ hk h hu hu' hbdry ?_ hw hae h₀ ht
  · filter_upwards [hc_nonneg, hcongr] with r h ⟨_, _, g₃⟩
    filter_upwards [h, g₃] with x hx hcx using hcx ▸ hx
  · filter_upwards [hsub, hcongr] with r h ⟨g₁, g₂, g₃⟩ v hv
    exact energyFormH1_congr_ae g₁ g₂ g₃ (u r) v ▸ h v hv

/-- **The weak minimum principle at a level `-k ≤ 0` with nonzero lateral boundary values, for
inverse-coercive coefficients.** Under the hypotheses on the coefficients of
`TauCeti.PDE.IsUniformlyEllipticAE.le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose
moreover that `c ≥ 0`. Let `u ∈ L²(t₀, t₁; H¹(Ω))` be such that its image in `H⁻¹(Ω)` has a weak
time derivative `u' ∈ L²(t₀, t₁; H⁻¹(Ω))`, and let `u` be a weak supersolution of
`∂ₜu + L(t) u = 0`: `0 ≤ u'(t)(v) + a_t(u(t), v)` for every `v ∈ H¹₀(Ω)` with `v ≥ 0`, for almost
every `t`. Suppose that `-k ≤ u` on the lateral boundary `(t₀, t₁) × ∂Ω`, in the sense that
`(-u(t) - k)⁺ ∈ H¹₀(Ω)` for almost every `t`. If the continuous `L²(Ω)`-valued
representative `w` of `u` satisfies `-k ≤ w(t₀)` almost everywhere in `Ω`, then `-k ≤ w(t)` almost
everywhere in `Ω` for every `t ∈ [t₀, t₁]`. -/
theorem ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} (hk : 0 ≤ k) {u : ℝ → W1p mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p.value (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hbdry : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁),
      W1p.posPartAbove (by norm_num) hk (-u t) ∈ w1p0Submodule mu Omega 2)
    (hsup : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2, 0 ≤ W1p0.valueL v →
      0 ≤ u' t v + energyFormH1 (a t) (b t) (c t) (u t) (v : W1p mu Omega 2))
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p.value (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t₀ x) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, -k ≤ w t x := by
  obtain ⟨a', b', c', ha', hb', hc', hell', hb'_bound, hc'_bound, hcongr⟩ :=
    exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq ha hb hc hell hb_bound hc_bound
  refine PDE.ae_neg_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1_of_posPartAbove_mem ha' hb'
    hc' hell' hb'_bound hc'_bound ?_ hk h hu hu' hbdry ?_ hw hae h₀ ht
  · filter_upwards [hc_nonneg, hcongr] with r h ⟨_, _, g₃⟩
    filter_upwards [h, g₃] with x hx hcx using hcx ▸ hx
  · filter_upwards [hsup, hcongr] with r h ⟨g₁, g₂, g₃⟩ v hv
    exact energyFormH1_congr_ae g₁ g₂ g₃ (u r) v ▸ h v hv

/-- **The `L^∞` bound for the parabolic Dirichlet problem for inverse-coercive coefficients.** Under
the hypotheses on the coefficients of
`TauCeti.PDE.IsUniformlyEllipticAE.le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1`, suppose
moreover that `c ≥ 0`. Let `u ∈ L²(t₀, t₁; H¹₀(Ω))` have weak time derivative
`u' ∈ L²(t₀, t₁; H⁻¹(Ω))` and be a weak solution of `∂ₜu + L(t) u = 0`. If the continuous
`L²(Ω)`-valued representative `w` of `u` satisfies `|w(t₀)| ≤ k` almost everywhere in `Ω`, then
`|w(t)| ≤ k` almost everywhere in `Ω` for every `t ∈ [t₀, t₁]`. -/
theorem ae_abs_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1
    (hc_nonneg : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ᵐ x ∂mu.restrict Omega, 0 ≤ c t x)
    {k : ℝ} {u : ℝ → W1p0 mu Omega 2}
    {u' : ℝ → StrongDual ℝ (W1p0 mu Omega 2)} {w : ℝ → Lp ℝ 2 (mu.restrict Omega)}
    (h : HasWeakLineDerivOn volume ⟨Ioo t₀ t₁, isOpen_Ioo⟩
      (fun t => (W1p0.valueL (mu := mu) (Omega := Omega) (p := 2)).gelfandDual
        (W1p0.valueL (u t))) u' 1)
    (hu : MemLp u 2 (volume.restrict (Ioo t₀ t₁)))
    (hu' : MemLp u' 2 (volume.restrict (Ioo t₀ t₁)))
    (hsol : ∀ᵐ t ∂volume.restrict (Ioo t₀ t₁), ∀ v : W1p0 mu Omega 2,
      u' t v + energyFormH1 (a t) (b t) (c t) (u t : W1p mu Omega 2) (v : W1p mu Omega 2) = 0)
    (hw : ContinuousOn w (Icc t₀ t₁))
    (hae : (fun t => W1p0.valueL (u t)) =ᵐ[volume.restrict (Ioo t₀ t₁)] w)
    (h₀ : ∀ᵐ x ∂mu.restrict Omega, |w t₀ x| ≤ k) {t : ℝ} (ht : t ∈ Icc t₀ t₁) :
    ∀ᵐ x ∂mu.restrict Omega, |w t x| ≤ k := by
  obtain ⟨a', b', c', ha', hb', hc', hell', hb'_bound, hc'_bound, hcongr⟩ :=
    exists_uniformlyEllipticOn_and_bounds_and_ae_ae_eq ha hb hc hell hb_bound hc_bound
  refine PDE.ae_abs_le_of_hasWeakLineDerivOn_gelfandDual_energyFormH1 ha' hb' hc' hell' hb'_bound
    hc'_bound ?_ h hu hu' ?_ hw hae h₀ ht
  · filter_upwards [hc_nonneg, hcongr] with r h ⟨_, _, g₃⟩
    filter_upwards [h, g₃] with x hx hcx using hcx ▸ hx
  · filter_upwards [hsol, hcongr] with r h ⟨g₁, g₂, g₃⟩ v
    rw [← energyFormH1_congr_ae g₁ g₂ g₃, h v]

end TauCeti.PDE.IsUniformlyEllipticAE

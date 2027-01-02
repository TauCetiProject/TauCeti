/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.Conformal.Height
import TauCeti.Analysis.Sobolev.Conformal.APriori

/-!
# Small solutions of nonlinear first-order equations vanish

Let `U` be an open subset of the plane with a conformal metric `ρ (ds² + dt²)` and a height function
(`TauCeti.ConformalSobolev.IsHeight`), such as a punctured sphere with cylindrical ends. Consider a
quasilinear first-order equation

`ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`

for maps `ξ : U → V`, where `ξ₁` and `ξ₂` are the derivatives along the orthonormal frame of the
metric, `A` and `G` are `C¹` in `ξ` uniformly in `z`, and `G(z, 0) = 0`. If the linearization at the
solution `0` is injective with closed range on `W^{1,p}_0(U)` for some `1 < p < ∞`, then `0` is
isolated in the topology of uniform convergence on `U`: a `C¹` solution that is uniformly small
vanishes. By the implicit function theorem `0` is isolated in `W^{1,p}_0(U)` for `p > 2`. The point
here is that a solution near `0` in `C⁰` need not be known to decay at the ends of `U`, or to be in
`W^{1,p}`.

## The proof

A solution `ξ` with `‖ξ‖ ≤ ε` satisfies the linearized equation up to an error that is at most `η
‖j‖`, where `j` is the jet of `ξ` and `η → 0` as `ε → 0`
(`TauCeti.ConformalSobolev.exists_pos_forall_norm_firstOrderJetCoeff_sub_le`). The operator is
bounded below on `W^{1,p}_0(U)`, so for small `η` the a priori estimate for bounded approximate
solutions (`TauCeti.ConformalSobolev.IsHeight.eLpNorm_orthonormalJet_le_of_estimate`) bounds the
norm of `j` by `0`, and `ξ = 0`.

## Main results

In the namespace `TauCeti.ConformalSobolev`:

* `IsHeight.exists_pos_forall_eqOn_zero`: bounded maps that solve an injective linear equation with
  closed range up to a small multiple of their jet vanish.
* `IsHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On`: small solutions of a quasilinear
  equation vanish if the linearization at `0` is injective with closed range.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications **52**, 2012, Appendix A, on the implicit function theorem, and
  Section 3.1, on its application to the Cauchy-Riemann operator.
* R. Lockhart and R. McOwen, *Elliptic differential operators on noncompact manifolds*, Ann. Scuola
  Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409-447, on Fredholm operators on manifolds with
  cylindrical ends.
-/

public section

open Function MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace TauCeti.ConformalSobolev

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {U : Set (ℝ × ℝ)} {ρ τ : ℝ × ℝ → ℝ} {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable [CompleteSpace V] [CompleteSpace W]

/-- **Bounded approximate solutions of an injective first-order equation vanish.** Let `U` have a
height function for the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `M` be a bounded field of
coefficients whose first-order operator `D` is injective with closed range on `W^{1,p}_0(U)`. Then
there is `η > 0` such that a bounded `C¹` map `ξ` on `U` with `‖M z (j z)‖ ≤ η ‖j z‖` for its
orthonormal jet `j` vanishes. No decay of `ξ` at the ends of `U` is assumed, nor that its jet is in
`Lᵖ`; the bound of `ξ` may be arbitrary. -/
theorem IsHeight.exists_pos_forall_eqOn_zero (hρ : IsWeight U ρ) (hτ : IsHeight U ρ τ)
    (hp : 1 < p) (hpt : p ≠ ∞) {M : ℝ × ℝ → V × V × V →L[ℝ] W}
    (hM : MemLp M ∞ (areaMeasure U ρ))
    (hinj : Injective ((jetOperator p (areaMeasure U ρ) M).comp (W1p V U ρ p).subtypeL))
    (hclosed : IsClosed (range ((jetOperator p (areaMeasure U ρ) M).comp
      (W1p V U ρ p).subtypeL))) :
    ∃ η > 0, ∀ {ξ : ℝ × ℝ → V} {R : ℝ}, ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ ≤ R) →
      (∀ z ∈ U, ‖M z (orthonormalJet ρ ξ z)‖ ≤ η * ‖orthonormalJet ρ ξ z‖) → EqOn ξ 0 U := by
  obtain ⟨K, hK⟩ := ContinuousLinearMap.antilipschitz_of_injective_of_isClosed_range _ hinj hclosed
  obtain ⟨η, hη, hKη⟩ := ENNReal.exists_nnreal_pos_mul_lt (a := K) (b := 2⁻¹)
    ENNReal.coe_ne_top (by simp)
  refine ⟨η, hη, fun {ξ R} hξ hR hMξ ↦ ?_⟩
  -- As the operator is bounded below, the norm of the jet of `ξ` is bounded by `0`.
  have h := hτ.eLpNorm_orthonormalJet_le_of_estimate hρ hp hpt hM (K := K) (L := ∅) (fun x ↦ by
    have hx := hK x 0
    rw [map_zero, edist_zero_right, edist_zero_right] at hx
    exact hx.trans (by gcongr; exact le_self_add)) η.coe_nonneg
      (by rw [ENNReal.ofReal_coe_nnreal, mul_comm]; exact hKη.le) hξ hR (g := 0)
      fun z hz ↦ (hMξ z hz).trans_eq (add_zero _).symm
  refine eqOn_zero_of_ae_orthonormalJet_eq_zero hρ hξ.continuousOn
    ((eLpNorm_eq_zero_iff (one_pos.trans hp).ne').1
      (nonpos_iff_eq_zero.1 (h.trans_eq ?_)))
  simp

/-- **Small solutions of a quasilinear first-order equation vanish.** Let `U` have a height function
for the metric `ρ (ds² + dt²)`, let `1 < p < ∞`, and let `A z y` and `G z y` be `C¹` in `y` near
`0`, uniformly in `z ∈ U`, with `A z 0` bounded and `G z 0 = 0`. If the linearization at `0` of the
equation `ξ₁ + A(z, ξ) ξ₂ + G(z, ξ) = 0`, in which `ξ₁` and `ξ₂` are the derivatives of `ξ` along
the orthonormal frame of the metric, is injective with closed range on `W^{1,p}_0(U)`, then every
`C¹` solution that is small enough uniformly on `U` vanishes. -/
theorem IsHeight.exists_pos_forall_eqOn_zero_of_isUniformlyC1On (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hp : 1 < p) (hpt : p ≠ ∞) {r C : ℝ} (hr : 0 < r)
    {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} (hA : IsUniformlyC1On U (ball 0 r) A)
    (hA0 : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hinj : Injective ((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL))
    (hclosed : IsClosed (range ((jetOperator p (areaMeasure U ρ)
      fun z ↦ firstOrderJetCoeff (A z 0) (fderiv ℝ (G z) 0)).comp (W1p V U ρ p).subtypeL))) :
    ∃ ε > 0, ∀ {ξ : ℝ × ℝ → V}, ContDiffOn ℝ 1 ξ U → (∀ z ∈ U, ‖ξ z‖ < ε) →
      (∀ z ∈ U, (orthonormalJet ρ ξ z).2.1 + A z (ξ z) (orthonormalJet ρ ξ z).2.2 +
        G z (ξ z) = 0) → EqOn ξ 0 U := by
  obtain ⟨η, hη, h⟩ := hτ.exists_pos_forall_eqOn_zero hρ hp hpt
    (memLp_top_firstOrderJetCoeff_of_isUniformlyC1On hρ hr hA hA0 hG) hinj hclosed
  obtain ⟨ε, hε, h'⟩ := exists_pos_forall_norm_firstOrderJetCoeff_sub_le hr hA hG hG0 hη
  exact ⟨ε, hε, fun {ξ} hξ hξε hsol ↦ h hξ (fun z hz ↦ (hξε z hz).le) fun z hz ↦ by
    have hj : (orthonormalJet ρ ξ z).1 = ξ z := by rw [orthonormalJet_apply]
    simpa only [hj, hsol z hz, sub_zero] using h' z hz (orthonormalJet ρ ξ z) (hj ▸ hξε z hz)⟩

end TauCeti.ConformalSobolev

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.Conformal.Height
import TauCeti.Analysis.Sobolev.JetOperator.Vanishing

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

A solution `ξ` with `‖ξ‖ ≤ ε` satisfies the linearized equation up to an error that is at most
`η ‖j‖`, where `j` is the jet of `ξ` and `η → 0` as `ε → 0`. By composing the height function with
functions on the line there are cutoffs `χ n` which exhaust `U` with gradients tending to `0` in
`Lᵖ` (`TauCeti.ConformalSobolev.IsHeight.exists_cutoff_tendsto_eLpNorm`); this is where `p > 1` is
used. The operator is bounded below on `W^{1,p}_0(U)`, so for small `η` the norm of the jet of
`χ n ξ` is at most a constant times `ε` times the norm of the gradient of `χ n`. This tends to `0`,
so `ξ = 0`.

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

variable [CompleteSpace V]

/-- The orthonormal jet of a `C¹` map, cut off by a `C¹` function with compact support in `U`, is an
element of `W^{1,p}_0(U)`. -/
private theorem exists_toLp_cutoffCoeff_orthonormalJet_mem_W1p (hρ : IsWeight U ρ)
    (hτ : IsHeight U ρ τ) (hpt : p ≠ ∞) {ξ : ℝ × ℝ → V} (hξ : ContDiffOn ℝ 1 ξ U) {χ : ℝ × ℝ → ℝ}
    (hχ : ContDiff ℝ 1 χ) (hχc : HasCompactSupport χ) (hχU : tsupport χ ⊆ U) :
    ∃ h : MemLp (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ),
      h.toLp _ ∈ W1p V U ρ p := by
  have h : MemLp (fun z ↦ cutoffCoeff V ρ χ z (orthonormalJet ρ ξ z)) p (areaMeasure U ρ) := by
    refine memLp_areaMeasure_of_continuousOn hρ ((continuousOn_cutoffCoeff hρ.continuousOn hρ.pos
      hχ.continuous.continuousOn (hχ.continuous_fderiv one_ne_zero).continuousOn).clm_apply
        (continuousOn_orthonormalJet hρ hξ)) hχc hχU (fun z hz ↦ ?_) p
    rw [cutoffCoeff_of_eventuallyEq (b := 0) (notMem_tsupport_iff_eventuallyEq.1 hz)]
    simp
  exact ⟨h, ((isWeakJet_orthonormalJet hρ hξ).cutoffCoeff hρ hχ.contDiffOn one_ne_zero).toLp_mem_W1p
    hρ hτ hpt h⟩

variable [CompleteSpace W]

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
  obtain ⟨χ, hχ, hχc, hχU, -, hχ1, hχt⟩ := hτ.exists_cutoff_tendsto_eLpNorm hρ hp hpt
  have hU := ae_areaMeasure_mem (ρ := ρ) hρ.isOpen.measurableSet
  have : CompleteSpace (W1p V U ρ p) := inferInstance
  obtain ⟨η, hη, h⟩ := exists_pos_forall_ae_eq_zero_of_cutoff hM hinj hclosed
  refine ⟨η, hη, fun {ξ R} hξ hR hMξ ↦ eqOn_zero_of_ae_orthonormalJet_eq_zero hρ hξ.continuousOn <|
    h (h := fun n z ↦ cutoffCoeff V ρ (χ n) z (orthonormalJet ρ ξ z)) (χ := χ)
      (g := fun n z ↦ R * ((√(ρ z))⁻¹ * ‖fderiv ℝ (χ n) z‖)) (hU.mono hMξ)
      (fun n ↦ exists_toLp_cutoffCoeff_orthonormalJet_mem_W1p hρ hτ hpt hξ (hχ n) (hχc n) (hχU n))
      (fun n ↦ ((hρ.aemeasurable.sqrt.inv.mul ((hχ n).continuous_fderiv
        one_ne_zero).norm.aemeasurable).const_mul R).aestronglyMeasurable)
      (fun n ↦ hU.mono fun z hz ↦ ?_) (hU.mono fun z hz ↦ ?_) ?_⟩
  · refine (norm_cutoffCoeff_sub_smul_le (χ n) z _).trans ?_
    rw [mul_comm R]
    gcongr
    simpa only [orthonormalJet_apply] using hR z hz
  · filter_upwards [hχ1 z hz] with n hn
    rw [cutoffCoeff_of_eventuallyEq hn]
    simp
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le)
      fun n ↦ eLpNorm_const_smul_le (c := R)
    simpa using ENNReal.Tendsto.const_mul hχt (.inr eNorm_ne_top)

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
  have hM := hA.memLp_top_firstOrderJetCoeff hρ.isOpen.measurableSet
    (areaMeasure_absolutelyContinuous (ρ := ρ)) hr hA0 hG
  obtain ⟨η, hη, h⟩ := hτ.exists_pos_forall_eqOn_zero hρ hp hpt hM hinj hclosed
  obtain ⟨ε, hε, hsmall⟩ := hA.exists_pos_forall_norm_firstOrderJetCoeff_le hr hG hG0 hη
  refine ⟨ε, hε, fun {ξ} hξ hξε hsol ↦ h hξ (fun z hz ↦ (hξε z hz).le) fun z hz ↦
    hsmall z hz _ ?_ ?_⟩
  · simpa only [orthonormalJet_apply] using hξε z hz
  · simpa only [orthonormalJet_apply] using hsol z hz

end TauCeti.ConformalSobolev

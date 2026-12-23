/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.OrbitalIntegral
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.AutomorphicFunction.PlaceKernel
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Group.Arithmetic
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Compact
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Discrete
import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar

/-!
# Orbital integrals as products of real and finite factors

Let `V` be a framed hermitian space of signs `s` over a CM field `E`, and `γ` a rational point that
is conjugate in the adelic unitary group `G(s) = G_∞(s) × G_f` to `(t, y)`. If the action of the
rational centraliser of `γ` on `G(s)` has an orbit cutoff that depends only on the finite component,
then, for measurable `k` and `φ`, the orbital integral of `k ⊗ φ` at `γ` is the integral of `k` over
the conjugacy class of `t` times a weighted integral of `φ` over the conjugacy class of `y`
(`TauCeti.FramedHermitianSpace.orbitalIntegral_eq_mul`). For a product `k = ∏_w e_w` of kernels at
the infinite places, the first factor is a product over the places
(`TauCeti.FramedHermitianSpace.orbitalIntegral_placeKernel_eq_prod_mul`).

## Attribution

Adapted from `New.Space.orbitalIntegral_eq_prod_mul` in
`src/Lib/Adelic/TraceFormula/TraceComparison.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0;
descended from https://github.com/lsernau/grh-lean), where the kernels at the infinite places are
those of discrete series.
-/

public section

noncomputable section

open MeasureTheory Matrix NumberField Subgroup
open scoped ENNReal

namespace TauCeti

variable {E ι : Type*} [Field E] [NumberField E] [IsCMField E] [Fintype ι] [DecidableEq ι]
  {s : ι → ℤˣ}

namespace FramedHermitianSpace

variable (V : FramedHermitianSpace E s)

/-- **Orbital integrals split into real and finite factors.** Let `μ` be a Haar measure on `G(s)`
that `prodEquiv E s : G(s) ≃ G_∞(s) × G_f` carries to a product measure `ν × νf`, let `k` and `φ` be
measurable, and let the rational point `γ` be conjugate by `g ∈ G(s)` to `(t, y)`. Let `β` be a
weight on `G_f` such that `x ↦ β (g⁻¹ x)_f` is an orbit cutoff on `G(s)` for the rational
centraliser of `γ`. Then the orbital integral of `k ⊗ φ` at `γ` is the product of the integral of
`k (h⁻¹ t h)` over `G_∞(s)` and the integral of `β(v) φ(v⁻¹ y v)` over `G_f`. -/
theorem orbitalIntegral_eq_mul [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)] {μ : Measure (adelicUnitaryGroup E s)}
    [μ.IsHaarMeasure] {ν : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite ν]
    {νf : Measure (finiteAdelicUnitaryGroup E ι)} [SFinite νf]
    (hμ : MeasurePreserving (adelicUnitaryGroup.prodEquiv E s) μ (ν.prod νf))
    {k : infiniteAdelicUnitaryGroup E s → ℂ} (hk : Measurable k)
    {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Measurable φ) {γ : unitaryGroupOf V.gram}
    {g : adelicUnitaryGroup E s} {t : infiniteAdelicUnitaryGroup E s}
    {y : finiteAdelicUnitaryGroup E ι}
    (hγ : V.rationalEmbedding γ = g * (adelicUnitaryGroup.prodEquiv E s).symm (t, y) * g⁻¹)
    {β : finiteAdelicUnitaryGroup E ι → ℝ≥0∞}
    (hβ : IsOrbitCutoff (Measure.count : Measure ((centralizer {γ}).map V.rationalEmbedding))
      fun x : adelicUnitaryGroup E s ↦ β (adelicUnitaryGroup.finitePart E s (g⁻¹ * x))) :
    V.orbitalIntegral μ k φ γ =
      (∫ h, k (h⁻¹ * t * h) ∂ν) * ∫ v, (β v).toReal • φ (v⁻¹ * y * v) ∂νf := by
  have h_meas : Measurable fun x ↦ V.kernelTerm k φ 1 x γ x := by
    simp only [kernelTerm_def]
    fun_prop
  have h_inv (z : (centralizer {γ}).map V.rationalEmbedding) (x : adelicUnitaryGroup E s) :
      V.kernelTerm k φ 1 (z • x) γ (z • x) = V.kernelTerm k φ 1 x γ x := by
    obtain ⟨_, a, ha, rfl⟩ := z
    have h_comm : a * γ * a⁻¹ = γ := by
      rw [(mem_centralizer_singleton_iff.1 ha : a * γ = γ * a), mul_inv_cancel_right]
    simpa only [h_comm, Subgroup.smul_def, smul_eq_mul, Pi.one_def] using
      V.kernelTerm_rationalEmbedding_mul_mul k φ 1 a γ x x
  have h_le : (centralizer {γ}).map V.rationalEmbedding ≤ V.rationalPoints := by
    rw [rationalPoints_def]
    exact Subgroup.map_le_range _ _
  have : Countable ((centralizer {γ}).map V.rationalEmbedding) :=
    (Subgroup.inclusion_injective h_le).countable
  -- insert the cutoff, translate by `g`, and split `G(s)` into its real and finite parts
  rw [V.orbitalIntegral_eq_integral_kernelTerm μ hk hφ, hβ.integral_cutoffMeasure h_meas h_inv,
    ← integral_prod_mul,
    ← integral_mul_left_eq_self _ g,
    ← hμ.integral_comp (adelicUnitaryGroup.prodEquiv E s).toHomeomorph.measurableEmbedding]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  simp only [kernelTerm_def, hγ, Pi.one_apply, one_mul, _root_.mul_inv_rev, mul_assoc,
    inv_mul_cancel_left, map_mul, map_inv, adelicUnitaryGroup.infinitePart_prodEquiv_symm,
    adelicUnitaryGroup.finitePart_prodEquiv_symm, adelicUnitaryGroup.prodEquiv_apply,
    mul_smul_comm]

/-- **Orbital integrals of place kernels.** In the situation of
`TauCeti.FramedHermitianSpace.orbitalIntegral_eq_mul`, let `placeEquiv E s` carry `ν` to the product
measure `∏_w μ_w`, and let the kernels `e_w` be measurable. The orbital integral of `(∏_w e_w) ⊗ φ`
at `γ` is the product over the infinite places `w` of the integrals of `e_w (h⁻¹ t_w h)`, times the
integral of `β(v) φ(v⁻¹ y v)` over `G_f`. -/
theorem orbitalIntegral_placeKernel_eq_prod_mul [MeasurableSpace (adelicUnitaryGroup E s)]
    [BorelSpace (adelicUnitaryGroup E s)] [MeasurableSpace (infiniteAdelicUnitaryGroup E s)]
    [BorelSpace (infiniteAdelicUnitaryGroup E s)] [MeasurableSpace (finiteAdelicUnitaryGroup E ι)]
    [BorelSpace (finiteAdelicUnitaryGroup E ι)]
    [MeasurableSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
    [BorelSpace (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))]
    {μ : Measure (adelicUnitaryGroup E s)} [μ.IsHaarMeasure]
    {ν : Measure (infiniteAdelicUnitaryGroup E s)} [SFinite ν]
    {νf : Measure (finiteAdelicUnitaryGroup E ι)} [SFinite νf]
    (hμ : MeasurePreserving (adelicUnitaryGroup.prodEquiv E s) μ (ν.prod νf))
    {μs : InfinitePlace E → Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))}
    [∀ w, SigmaFinite (μs w)]
    (hν : MeasurePreserving (infiniteAdelicUnitaryGroup.placeEquiv E s) ν (Measure.pi μs))
    {e : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) → ℂ}
    (he : ∀ w, Measurable (e w)) {φ : finiteAdelicUnitaryGroup E ι → ℂ} (hφ : Measurable φ)
    {γ : unitaryGroupOf V.gram} {g : adelicUnitaryGroup E s} {t : infiniteAdelicUnitaryGroup E s}
    {y : finiteAdelicUnitaryGroup E ι}
    (hγ : V.rationalEmbedding γ = g * (adelicUnitaryGroup.prodEquiv E s).symm (t, y) * g⁻¹)
    {β : finiteAdelicUnitaryGroup E ι → ℝ≥0∞}
    (hβ : IsOrbitCutoff (Measure.count : Measure ((centralizer {γ}).map V.rationalEmbedding))
      fun x : adelicUnitaryGroup E s ↦ β (adelicUnitaryGroup.finitePart E s (g⁻¹ * x))) :
    V.orbitalIntegral μ (infiniteAdelicUnitaryGroup.placeKernel s e) φ γ =
      (∏ w, ∫ h, e w (h⁻¹ * infiniteAdelicUnitaryGroup.proj s w t * h) ∂μs w) *
        ∫ v, (β v).toReal • φ (v⁻¹ * y * v) ∂νf := by
  have h_meas : Measurable (infiniteAdelicUnitaryGroup.placeKernel s e) := by
    simp only [funext (infiniteAdelicUnitaryGroup.placeKernel_apply (e := e))]
    exact Finset.measurable_fun_prod _ fun w _ ↦
      (he w).comp (infiniteAdelicUnitaryGroup.continuous_proj w).measurable
  rw [V.orbitalIntegral_eq_mul hμ h_meas hφ hγ hβ,
    infiniteAdelicUnitaryGroup.integral_placeKernel_inv_mul_mul hν]

end FramedHermitianSpace

end TauCeti

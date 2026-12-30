/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Carrier
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp.ExtendZero
import TauCeti.MeasureTheory.Function.Lp.Dual.SupSpan

/-!
# Variations of the time component make the linearized Floer operator onto

The Floer equation `∂s u - X_{K_s}(u) + J(u) (∂t u - X_{K_t}(u)) = 0` of a homotopy of
time-dependent Hamiltonians has `K_s = 0`, and the homotopy is its component `K_t`. Varying `K_t` by
`h` changes the Floer operator at `u` by `-J(u) X_h(u)`. This file provides the two facts about
these variations that the Sard–Smale construction of regular homotopies needs. The functions `h` run
through the separable Banach carrier `TauCeti.SupportedInCarrier` of smooth functions supported in a
compact set `C` of pairs `(z, y)` of a domain point and a target point.

* **Smooth dependence.** The class of `-J(w + ξ) X_h(w + ξ)` in `Lᵖ` is a smooth function of `ξ`
  and `h` together, when `ξ` is read through a continuous linear map to the bounded continuous
  functions (`TauCeti.SymplecticForm.exists_contDiff_ae_eq_hamiltonianTimeVariation`).
* **Spanning.** If the linearized operator `D_u` on `W^{1,p}(ℝ × S¹, V)` has closed range of finite
  codimension, and the graph of `u` passes through the interior of `C` over some point of the open
  strip `ℝ × (0, 1)`, then the range of `D_u` and the variations `-J(u) X_h(u)` span `Lᵖ`
  (`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_hamiltonianTimeVariation_eq_top`).

The second fact follows from a unique continuation principle: any set of elements of `Lᵖ` spans
together with the range of `D_u`, as soon as the covector fields that annihilate the set vanish on
some nonempty open subset of the strip
(`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_eq_top_of_forall_ae_eq_zero`). Indeed,
such a covector field annihilates every variation of `K_s` over that subset, and those variations
span `Lᵖ` together with the range of `D_u`
(`range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top`, in the namespace
`TauCeti.SymplecticForm`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Proposition 3.2.1 and Section 8.3.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open MeasureTheory Set Function Filter Topology TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Distributions

namespace TauCeti.SymplecticForm

open CylinderSobolev StripSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {J : ℝ × ℝ → V → V →L[ℝ] V} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- **Variations of the time component depend smoothly on the map and the Hamiltonian together.**
Let `J` be a smooth family of endomorphisms, let `w` be continuous, and let `e` assign bounded
continuous maps linearly and continuously to the elements of a normed space `X`, as the Sobolev
embedding does. The classes in `Lᵖ` of the fields `-J(w + e x) X_h(w + e x)` form a smooth function
of `x ∈ X` and of `h` in the separable Banach carrier of smooth functions supported in the compact
set `C`. -/
theorem exists_contDiff_ae_eq_hamiltonianTimeVariation (ω : SymplecticForm V)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (uncurry J)) (C : Compacts ((ℝ × ℝ) × V)) {w : ℝ × ℝ → V}
    (hw : Continuous w) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts μ] :
    ∃ N : X × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C → Lp V p μ, ContDiff ℝ (⊤ : ℕ∞) N ∧
      ∀ x h, N (x, h) =ᵐ[μ] fun z ↦ -J z (w z + e x z) (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, y)) (w z + e x z)) := by
  let K : Set (ℝ × ℝ) := Prod.fst '' (C : Set ((ℝ × ℝ) × V))
  have hKc : IsCompact K := C.isCompact.image continuous_fst
  have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
  -- The superposition operator of `((h, z), y) ↦ -J(z, y) X_{h(z, ·)}(y)` along the graphs of
  -- `w + e x` over the projection `K` of `C`, followed by the extension by zero.
  let f (q : (SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C × (ℝ × ℝ)) × V) : V :=
    -J q.1.2 q.2 (ω.hamiltonianVectorField
      (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q.1.1 (q.1.2, y)) q.2)
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    ((hJ.comp (contDiff_fst.snd.prodMk contDiff_snd)).clm_apply
      ((ω.contDiff_hamiltonianVectorField_supportedInCarrierMap (m := ⊤) (by simp)).comp
        (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)))).neg
  let N (r : X × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) : C(K, V) :=
    ContinuousMap.mkD (fun t : K ↦ f ((r.2, (t : ℝ × ℝ)), w t + e r.1 t)) 0
  have hN : ContDiff ℝ (⊤ : ℕ∞) N :=
    contDiff_iff_contDiffAt.2 fun r ↦ ContinuousMap.contDiffAt_mkD_comp_graph ⊤ isOpen_univ
      hf.contDiffOn hw.continuousOn e (fun _ ↦ mem_univ _) 0
  refine ⟨fun r ↦ ContinuousMap.extendZeroToLpL ℝ p hKc.measurableSet hKc.measure_ne_top (N r),
    (ContinuousLinearMap.contDiff _).comp hN, fun x h ↦ ?_⟩
  filter_upwards [ContinuousMap.coeFn_extendZeroToLpL ℝ p hKc.measurableSet hKc.measure_ne_top
    (N (x, h))] with z hz
  rw [hz]
  by_cases hzK : z ∈ K
  · rw [ContinuousMap.extendZero_of_mem _ hzK, ContinuousMap.mkD_apply_of_continuous]
    exact hf.continuous.comp ((continuous_const.prodMk continuous_subtypeVal).prodMk
      ((hw.add (e x).continuous).comp continuous_subtypeVal))
  · rw [ContinuousMap.extendZero_of_notMem _ hzK, ω.hamiltonianVectorField_eq_zero_of_notMem _
      fun hC ↦ hzK ⟨_, hC, rfl⟩, map_zero, neg_zero]

section Surjective

variable [UniformConvexSpace V] {ω : SymplecticForm V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
  (hp : 1 < p) (hp_top : p ≠ ∞) (hJ : ContDiff ℝ 2 (uncurry J))
  (hJJ : ∀ z, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
  (hKs : ContDiff ℝ 3 (uncurry Ks)) (hKt : ContDiff ℝ 3 (uncurry Kt)) (hu : ContDiff ℝ 2 u)
  (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
  (hDc : IsClosed ((ω.floerSobolevOperator p J Ks Kt u).range : Set (Lp V p stripMeasure)))
  (hDf : (ω.floerSobolevOperator p J Ks Kt u).range.CoFG)
include hp hp_top hJ hJJ hKs hKt hu hM hDc hDf

/-- **Unique continuation for the cokernel of the linearized Floer operator.** Let `V` be a
finite-dimensional uniformly convex real normed space with a symplectic form `ω`, let `J` be `C²`,
`K_s` and `K_t` be `C³` and `u` be `C²`, with `J(z, u z)² = -1`, and let `1 < p < ∞`. Suppose that
the linearized operator `D_u : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` has essentially bounded
coefficients and closed range of finite codimension. Let `T` be a set of elements of `Lᵖ` such that
every covector field `η ∈ L^{p'}` with `∫ η g = 0` for all `g ∈ T` vanishes almost everywhere on the
nonempty open subset `U` of the open strip. Then the range of `D_u` and `T` span `Lᵖ`. -/
theorem range_floerSobolevOperator_sup_span_eq_top_of_forall_ae_eq_zero {U : Set (ℝ × ℝ)}
    (hU : IsOpen U) (hUne : U.Nonempty) (hUΩ : U ⊆ univ ×ˢ Ioo (0 : ℝ) 1)
    {T : Set (Lp V p stripMeasure)}
    (hT : ∀ η : Lp (StrongDual ℝ V) p.conjExponent stripMeasure,
      (∀ g ∈ T, ∫ z, η z (g z) ∂stripMeasure = 0) → ∀ᵐ z ∂stripMeasure, z ∈ U → η z = 0) :
    (ω.floerSobolevOperator p J Ks Kt u).range ⊔ Submodule.span ℝ T = ⊤ := by
  refine Lp.sup_span_eq_top_of_forall_ae_eq_zero hp hp_top hDc hDf fun η hηD hηT ↦ ?_
  have : Fact (1 ≤ p.conjExponent) := ⟨ENNReal.HolderConjugate.one_le _ p⟩
  have : p.conjExponent.HolderConjugate p := (ENNReal.HolderConjugate.conjExponent hp.le).symm
  -- The functional of `η` annihilates the range of `D_u` and all variations of `K_s` over `U`,
  -- which span `Lᵖ`.
  let Λ := Lp.strongDualEquiv ℝ stripMeasure p.conjExponent p hp hp_top η
  have hspan := range_floerSobolevOperator_sup_span_hamiltonianVariations_eq_top
    (W := U ×ˢ univ) hp hp_top (fun _ _ ↦ hJ.contDiffAt) (fun z _ ↦ hJJ z)
    (fun _ _ ↦ hKs.contDiffAt) (fun _ _ ↦ hKt.contDiffAt) (fun _ _ ↦ hu.contDiffAt) hM hDc hDf hU
    hUne hUΩ fun z hz ↦ (hU.prod isOpen_univ).mem_nhds ⟨hz, mem_univ _⟩
  have hΛ : ⊤ ≤ LinearMap.ker (Λ : Lp V p stripMeasure →ₗ[ℝ] ℝ) := by
    rw [← hspan, sup_le_iff, Submodule.span_le]
    refine ⟨fun g hg ↦ (Lp.strongDualEquiv_apply hp hp_top η g).trans (hηD g hg), fun g hg ↦
      (Lp.strongDualEquiv_apply hp hp_top η g).trans (integral_eq_zero_of_ae ?_)⟩
    obtain ⟨δK, -, -, hδK, hg⟩ := mem_hamiltonianVariations.1 hg
    filter_upwards [hT η hηT, hg] with z h₁ h₂
    by_cases hz : z ∈ U
    · rw [h₁ hz, zero_apply, Pi.zero_apply]
    · rw [h₂, ω.floerOperator_add_sub_eq_zero J Ks Kt δK u fun y ↦
        image_eq_zero_of_notMem_tsupport (f := uncurry δK) (x := (z, y)) fun hy ↦ hz (hδK hy).1,
        map_zero, Pi.zero_apply]
  have hη : η = 0 := (Lp.strongDualEquiv (H := V) ℝ stripMeasure p.conjExponent p hp
    hp_top).map_eq_zero_iff.1 (ContinuousLinearMap.ext fun g ↦ hΛ (Submodule.mem_top (x := g)))
  rw [hη]
  exact Lp.coeFn_zero _ _ _

/-- **Variations of the time component make the linearized Floer operator onto.** Let the Floer data
and the map `u` be as in
`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_eq_top_of_forall_ae_eq_zero`. Let `C` be
a compact set such that `(z₀, u z₀)` lies in its interior for some point `z₀` of the open strip. If
a set `T` contains the classes of the variation terms `-J(u) X_h(u)` for all `h` in the separable
Banach carrier of smooth functions supported in `C`, then the range of
`D_u : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` and `T` span `Lᵖ`. -/
theorem range_floerSobolevOperator_sup_span_hamiltonianTimeVariation_eq_top
    {C : Compacts ((ℝ × ℝ) × V)} {z₀ : ℝ × ℝ} (hz₀ : z₀ ∈ univ ×ˢ Ioo (0 : ℝ) 1)
    (hz₀C : (z₀, u z₀) ∈ interior (C : Set ((ℝ × ℝ) × V))) {T : Set (Lp V p stripMeasure)}
    (hT : ∀ h : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C, ∃ g ∈ T, g =ᵐ[stripMeasure] fun z ↦
      -J z (u z) (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, y)) (u z))) :
    (ω.floerSobolevOperator p J Ks Kt u).range ⊔ Submodule.span ℝ T = ⊤ := by
  have hUo : IsOpen ((fun z ↦ (z, u z)) ⁻¹' interior (C : Set ((ℝ × ℝ) × V)) ∩
      univ ×ˢ Ioo (0 : ℝ) 1) :=
    (isOpen_interior.preimage (continuous_id.prodMk hu.continuous)).inter
      (isOpen_univ.prod isOpen_Ioo)
  refine range_floerSobolevOperator_sup_span_eq_top_of_forall_ae_eq_zero hp hp_top hJ hJJ hKs hKt
    hu hM hDc hDf hUo ⟨z₀, hz₀C, hz₀⟩ inter_subset_right fun η hη ↦ ?_
  have hKc : IsCompact (Prod.fst '' (C : Set ((ℝ × ℝ) × V))) := C.isCompact.image continuous_fst
  have hJu : Continuous fun z ↦ J z (u z) := hJ.continuous.comp (continuous_id.prodMk hu.continuous)
  -- The covector field `η ∘ J(u)` annihilates the Hamiltonian vector fields `X_h(u)`.
  have hηi : IntegrableOn η (Prod.fst '' (C : Set ((ℝ × ℝ) × V))) stripMeasure := by
    have : Fact (stripMeasure (Prod.fst '' (C : Set ((ℝ × ℝ) × V))) < ∞) := ⟨hKc.measure_lt_top⟩
    exact ((Lp.memLp η).restrict _).integrable (ENNReal.HolderConjugate.one_le _ p)
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hJu.continuousOn
  have hηJ : IntegrableOn (fun z ↦ η z ∘L J z (u z)) (Prod.fst '' (C : Set ((ℝ × ℝ) × V)))
      stripMeasure := by
    refine Integrable.mono' (hηi.norm.mul_const M) ?_ ?_
    · exact (ContinuousLinearMap.compL ℝ V V ℝ).aestronglyMeasurable_comp₂
        hηi.aestronglyMeasurable hJu.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem hKc.measurableSet] with z hz
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (hM z hz) (norm_nonneg _))
  have h0 :=
    ω.ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_supportedInCarrierMap_eq_zero
    (n := ⊤) le_top hu.continuous.continuousOn hUo (fun z hz ↦ hz.1) hηJ fun h ↦ by
      obtain ⟨g, hgT, hg⟩ := hT h
      rw [← neg_eq_zero, ← integral_neg, ← hη g hgT]
      refine integral_congr_ae (hg.mono fun z hz ↦ ?_)
      simp only [hz, ContinuousLinearMap.comp_apply, map_neg]
  -- Since `J(u)` is invertible, `η` vanishes with `η ∘ J(u)`.
  filter_upwards [h0] with z hz hzU
  have h := congrArg (fun L : V →L[ℝ] ℝ ↦ L ∘L J z (u z)) (hz hzU)
  simpa only [ContinuousLinearMap.comp_assoc, hJJ, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.zero_comp, neg_eq_zero] using h

end Surjective

end TauCeti.SymplecticForm

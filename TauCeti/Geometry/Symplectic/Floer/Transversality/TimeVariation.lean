/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Surjective
import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Carrier
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp.ExtendZero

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
  functions (`TauCeti.SymplecticForm.exists_contDiff_ae_eq_neg_apply_hamiltonianVectorField`).
* **Spanning.** If the linearized operator `D_u` on `W^{1,p}(ℝ × S¹, V)` has closed range of finite
  codimension, and the graph of `u` passes through the interior of `C` over some point of the open
  strip `ℝ × (0, 1)`, then the range of `D_u` and the variations `-J(u) X_h(u)` span `Lᵖ`
  (`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_eq_top_of_mem_interior`).

The second fact follows from the spanning criterion
`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_eq_top_of_forall_ae_eq_zero`: a covector
field that annihilates the variations `-J(u) X_h(u)` vanishes on the open set of the points of the
strip over which the graph of `u` lies in the interior of `C`.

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
theorem exists_contDiff_ae_eq_neg_apply_hamiltonianVectorField (ω : SymplecticForm V)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (uncurry J)) (C : Compacts ((ℝ × ℝ) × V)) {w : ℝ × ℝ → V}
    (hw : Continuous w) {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (μ : Measure (ℝ × ℝ)) [IsFiniteMeasureOnCompacts μ] :
    ∃ N : X × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C → Lp V p μ, ContDiff ℝ (⊤ : ℕ∞) N ∧
      ∀ x h, N (x, h) =ᵐ[μ] fun z ↦ -J z (w z + e x z) (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C h (z, y)) (w z + e x z)) := by
  have hK : IsCompact (Prod.fst '' (C : Set ((ℝ × ℝ) × V))) := C.isCompact.image continuous_fst
  have : CompactSpace (Prod.fst '' (C : Set ((ℝ × ℝ) × V))) := isCompact_iff_compactSpace.1 hK
  have hKμ := hK.measurableSet.nullMeasurableSet (μ := μ)
  -- The smooth superposition operator with values in the continuous functions on the projection of
  -- `C`, followed by the extension by zero.
  obtain ⟨N, hN, hNz⟩ :=
    ω.exists_contDiff_extendZero_eq_hamiltonianVectorField_supportedInCarrierMap (C := C) (n := ⊤)
      (m := ⊤) (by simp) (A := fun z y ↦ -J z y) hJ.neg hw.continuousOn e
  refine ⟨fun r ↦ ContinuousMap.extendZeroToLpL ℝ p hKμ hK.measure_ne_top (N r),
    (ContinuousLinearMap.contDiff _).comp hN, fun x h ↦ ?_⟩
  filter_upwards [ContinuousMap.coeFn_extendZeroToLpL ℝ p hKμ hK.measure_ne_top (N (x, h))]
    with z hz
  rw [hz, hNz, neg_apply]

section Surjective

variable [UniformConvexSpace V] {ω : SymplecticForm V} {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
  (hp : 1 < p) (hp_top : p ≠ ∞) (hJ : ContDiff ℝ 2 (uncurry J))
  (hJJ : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, J z (u z) ∘L J z (u z) = -ContinuousLinearMap.id ℝ V)
  (hKs : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Ks) (z, u z))
  (hKt : ∀ z ∈ univ ×ˢ Ioo (0 : ℝ) 1, ContDiffAt ℝ 3 (uncurry Kt) (z, u z)) (hu : ContDiff ℝ 2 u)
  (hM : MemLp (ω.floerJetCoeff J Ks Kt u) ∞ stripMeasure)
  (hDc : IsClosed ((ω.floerSobolevOperator p J Ks Kt u).range : Set (Lp V p stripMeasure)))
  (hDf : (ω.floerSobolevOperator p J Ks Kt u).range.CoFG)
include hp hp_top hJ hJJ hKs hKt hu hM hDc hDf

/-- **Variations of the time component make the linearized Floer operator onto.** Let `J` and
`u` be `C²`, and over the open strip `ℝ × (0, 1)` let `K_s` and `K_t` be `C³` near the graph of `u`
and `J(z, u z)² = -1`. Let the exponent and the linearized operator `D_u` be as in
`TauCeti.SymplecticForm.range_floerSobolevOperator_sup_span_eq_top_of_forall_ae_eq_zero`. Let `C` be
a compact set such that `(z₀, u z₀)` lies in its interior for some point `z₀` of the open strip. If
a set `T` contains the classes of the variation terms `-J(u) X_h(u)` for all `h` in the separable
Banach carrier of smooth functions supported in `C`, then the range of
`D_u : W^{1,p}(ℝ × S¹, V) → Lᵖ(ℝ × S¹, V)` and `T` span `Lᵖ`. -/
theorem range_floerSobolevOperator_sup_span_eq_top_of_mem_interior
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
  refine range_floerSobolevOperator_sup_span_eq_top_of_forall_ae_eq_zero hp hp_top
    (fun _ _ ↦ hJ.contDiffAt) hJJ hKs hKt (fun _ _ ↦ hu.contDiffAt) hM hDc hDf hUo ⟨z₀, hz₀C, hz₀⟩
    inter_subset_right fun η hη ↦ ?_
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
  simpa only [ContinuousLinearMap.comp_assoc, hJJ z hzU.2, ContinuousLinearMap.comp_neg,
    ContinuousLinearMap.comp_id, ContinuousLinearMap.zero_comp, neg_eq_zero] using h

end Surjective

end TauCeti.SymplecticForm

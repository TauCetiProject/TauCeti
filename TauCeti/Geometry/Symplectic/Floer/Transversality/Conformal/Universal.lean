/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.Section
public import TauCeti.Geometry.Symplectic.Floer.Transversality.Conformal.W1p
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.Carrier
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Geometry.Symplectic.Floer.Perturbation.Basic
import TauCeti.Geometry.Symplectic.Floer.Transversality.Parametric.Conformal
import TauCeti.MeasureTheory.Function.Lp.ClosureToLp
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn

/-!
# The universal conformal Floer section over a Banach space of Hamiltonian perturbations

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` open with a conformal
weight `ρ`, `(J, K_s, K_t)` Floer data and `w` a reference map continuous on `U`. The conformal
Floer section `S` around `w` (`TauCeti.SymplecticForm.floerConformalSection`), on a space `X` of
increments such as `W^{1,p}_0(U, V)`, describes the solutions of the Floer equation near `w`.
Transversality for a generic perturbation `δK` of `K_s` studies all perturbations at once, through a
section on the product of `X` with a separable Banach space of perturbations, to which the
Sard–Smale theorem applies. This file constructs that section over the separable Banach carrier
`TauCeti.SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C` of smooth Hamiltonians supported in a compact set
`C ⊆ U × V`: `(x, δK) ↦ c + S(x) - ρ^(-1/2) X_{δK}(w + ξ)`, with `ξ` the value of `x` and `c` the
class of the Floer operator `ρ^(-1/2) F(w)` of the reference map
(`TauCeti.SymplecticForm.universalFloerConformalSection`).

* **Variations as a linear map.** The class of `-ρ^(-1/2) X_h(u)` in `Lᵖ(U, ρ ds dt; V)` is a
  continuous linear function of the smooth Hamiltonian `h` supported in `C`
  (`TauCeti.SymplecticForm.conformalHamiltonianVariationL`), since it is bounded by the `C¹`
  seminorm of `h` and vanishes off the compact projection of `C` to `U`.
* **Smoothness.** This class is a smooth function of `u = w + ξ` and `h` together
  (`TauCeti.SymplecticForm.contDiff_conformalHamiltonianVariationL_add`): it factors through the
  superposition operator of the jointly smooth map `(δK, z, y) ↦ X_{δK(z, ·)}(y)` on continuous
  functions on the projection of `C`. So no derivative is lost, and the universal section is as
  smooth as `S` (`TauCeti.SymplecticForm.contDiff_universalFloerConformalSection`).
* **Zeros.** At a fixed `δK` the universal section is, up to a constant, the conformal Floer section
  of the perturbed data `(J, K_s + δK, K_t)`, and its zeros are the solutions of their Floer
  equation (`TauCeti.SymplecticForm.universalFloerConformalSection_eq_add_floerConformalSection`,
  `TauCeti.SymplecticForm.universalFloerConformalSection_eq_zero_iff`).

The counterpart with finitely many parameters is
`TauCeti.SymplecticForm.perturbedFloerConformalSection`.

## Main definitions

* `TauCeti.SymplecticForm.conformalHamiltonianVariationL`: the Hamiltonian variations of the Floer
  operator along a map, as a continuous linear map on smooth Hamiltonians supported in `C`.
* `TauCeti.SymplecticForm.universalFloerConformalSection`: the universal conformal Floer section.

## Main results

* `TauCeti.SymplecticForm.contDiff_conformalHamiltonianVariationL_add`,
  `TauCeti.SymplecticForm.contDiff_universalFloerConformalSection`: smoothness.
* `TauCeti.SymplecticForm.fderiv_universalFloerConformalSection_apply_inr`: the derivative in the
  perturbation is the Hamiltonian variation along `w + ξ`.
* `TauCeti.SymplecticForm.universalFloerConformalSection_eq_zero_iff`: the zeros are the solutions
  of the perturbed Floer equations.

## References

* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Sections 3.2 and 8.1.
-/

public section

noncomputable section

open MeasureTheory Set Function Filter Topology TopologicalSpace TauCeti.ConformalSobolev
open scoped ENNReal NNReal BoundedContinuousFunction Distributions

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {p : ℝ≥0∞}

/-! ### Hamiltonian variations along a map as a linear map -/

omit [NormedSpace ℝ V] [FiniteDimensional ℝ V] [NormedAddCommGroup V] in
/-- The function `ρ^(-1/2)`, cut off to a compact subset of `U`, lies in every `Lᵖ` of the area
measure. -/
private theorem memLp_indicator_inv_sqrt (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    (hKU : K ⊆ U) (q : ℝ≥0∞) :
    MemLp (K.indicator fun z ↦ (√(ρ z))⁻¹) q (areaMeasure U ρ) := by
  have hc : ContinuousOn (fun z ↦ (√(ρ z))⁻¹) K :=
    ((Real.continuous_sqrt.comp_continuousOn hρ.continuousOn).inv₀ fun z hz ↦
      (Real.sqrt_pos.2 (hρ.pos z hz)).ne').mono hKU
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn hc
  exact memLp_indicator_of_continuousOn_of_norm_le hK.measurableSet.nullMeasurableSet
    (hρ.areaMeasure_lt_top hK hKU).ne hc hM

variable {C : Compacts ((ℝ × ℝ) × V)} {u : ℝ × ℝ → V}

/-- The field `-ρ^(-1/2) X_h(u)` of a smooth Hamiltonian `h` supported in the compact set `C` over
`U` lies in `Lᵖ` of the area measure. -/
private theorem memLp_variation (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hu : ContinuousOn u U)
    (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) (q : ℝ≥0∞) :
    MemLp (fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z))) q
      (areaMeasure U ρ) :=
  ω.memLp_inv_sqrt_smul_hamiltonianVectorField_comp (δK := fun z y ↦ h (z, y)) hρ
    (h.contDiff.of_le (by exact_mod_cast le_top)) h.hasCompactSupport
    (h.tsupport_subset.trans hCU) hu q

omit [FiniteDimensional ℝ V] in
/-- A smooth Hamiltonian supported in `C` is a smooth family of Hamiltonians on `V`. -/
private theorem contDiff_uncurry_slice (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) {n : ℕ} :
    ContDiff ℝ n (uncurry fun z y ↦ h (z, y)) :=
  h.contDiff.of_le (by exact_mod_cast le_top)

variable [Fact (1 ≤ p)]

variable (p) in
/-- **Hamiltonian variations of the Floer operator along `u`, as a linear map.** For a conformal
weight `ρ` on `U`, a compact set `C ⊆ U × V` and a map `u` continuous on `U`, this continuous linear
map sends a smooth Hamiltonian `h` supported in `C` to the class in `Lᵖ(U, ρ ds dt; V)` of the field
`z ↦ -ρ^(-1/2) X_{h(z, ·)}(u z)`, the change of the Floer operator at `u`, in the orthonormal frame,
when `h` is added to the `ds` component of the perturbation. -/
def conformalHamiltonianVariationL (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hu : ContinuousOn u U) :
    𝓓_{C}((ℝ × ℝ) × V, ℝ) →L[ℝ] Lp V p (areaMeasure U ρ) :=
  have hK : IsCompact (Prod.fst '' (C : Set ((ℝ × ℝ) × V))) := C.isCompact.image continuous_fst
  have hKU : Prod.fst '' (C : Set ((ℝ × ℝ) × V)) ⊆ U := image_subset_iff.2 fun _ h ↦ (hCU h).1
  ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
    (fun h : 𝓓_{C}((ℝ × ℝ) × V, ℝ) ↦ (memLp_variation ω hρ hCU hu h p).toLp _)
    (fun h g ↦ by
      rw [← MemLp.toLp_add]
      refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
      simp only [Pi.add_apply, ω.hamiltonianVectorField_slice_add (n := ⊤) le_top, smul_add,
        neg_add])
    (fun c h ↦ by
      rw [← MemLp.toLp_const_smul]
      refine MemLp.toLp_congr _ _ (.of_forall fun z ↦ ?_)
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, hamiltonianVectorField_const_mul,
        smul_neg, smul_comm c])
    ⟨{1}, ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
      ‖(memLp_indicator_inv_sqrt hρ hK hKU p).toLp _‖, by positivity, fun h ↦ by
      rw [Finset.sup_singleton, mul_right_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_variation ω hρ hCU hu h p).coeFn_toLp,
        (memLp_indicator_inv_sqrt hρ hK hKU p).coeFn_toLp] with z h₁ h₂
      rw [h₁, h₂, norm_neg, norm_smul, mul_comm]
      by_cases hz : z ∈ Prod.fst '' (C : Set ((ℝ × ℝ) × V))
      · rw [indicator_of_mem hz]
        exact mul_le_mul_of_nonneg_right
          (ω.norm_hamiltonianVectorField_le_seminorm (by exact_mod_cast le_top) h z (u z))
          (norm_nonneg _)
      · rw [indicator_of_notMem hz, ω.hamiltonianVectorField_eq_zero_of_notMem h
          fun hC ↦ hz ⟨_, hC, rfl⟩]
        simp⟩

/-- The Hamiltonian variation of `h` along `u` is represented by `z ↦ -ρ^(-1/2) X_{h(z, ·)}(u z)`.
-/
theorem coeFn_conformalHamiltonianVariationL (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hu : ContinuousOn u U)
    (h : 𝓓_{C}((ℝ × ℝ) × V, ℝ)) :
    ω.conformalHamiltonianVariationL p hρ hCU hu h =ᵐ[areaMeasure U ρ]
      fun z ↦ -((√(ρ z))⁻¹ • ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z)) :=
  (memLp_variation ω hρ hCU hu h p).coeFn_toLp

/-- **The linear map realizes the localized variations.** The Hamiltonian variations along `u` of
the smooth families with compact support in the interior of `C` are values of
`TauCeti.SymplecticForm.conformalHamiltonianVariationL`. -/
theorem conformalHamiltonianVariationsOn_interior_subset_range (ω : SymplecticForm V)
    (hρ : IsWeight U ρ) (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hu : ContinuousOn u U) :
    ω.conformalHamiltonianVariationsOn U ρ p u (interior C) ⊆
      range (ω.conformalHamiltonianVariationL p hρ hCU hu) := by
  intro g hg
  obtain ⟨δK, hδK, -, hs, hg⟩ := mem_conformalHamiltonianVariationsOn_iff.1 hg
  exact ⟨ContDiffMapSupportedIn.of_support_subset hδK
    ((subset_tsupport _).trans (hs.trans interior_subset)),
    Lp.ext ((ω.coeFn_conformalHamiltonianVariationL hρ hCU hu _).trans hg.symm)⟩

/-! ### Smooth dependence on the map -/

omit [FiniteDimensional ℝ V] [Fact (1 ≤ p)] in
/-- The product of `ρ^(-1/2)` with the extension by zero of a continuous function on a compact
subset `K` of `U` is bounded by the sup norm times the cut-off weight `ρ^(-1/2)`. -/
private theorem norm_inv_sqrt_smul_extendZero_le {K : Set (ℝ × ℝ)} [CompactSpace K] (f : C(K, V))
    (z : ℝ × ℝ) :
    ‖(√(ρ z))⁻¹ • f.extendZero z‖ ≤ ‖f‖ * ‖K.indicator (fun z ↦ (√(ρ z))⁻¹) z‖ := by
  by_cases hz : z ∈ K
  · rw [indicator_of_mem hz, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_right (f.norm_extendZero_le z) (norm_nonneg _)
  · rw [f.extendZero_of_notMem hz, smul_zero, norm_zero]
    positivity

omit [FiniteDimensional ℝ V] [Fact (1 ≤ p)] in
/-- The product of `ρ^(-1/2)` with the extension by zero of a continuous function on a compact
subset of `U` lies in `Lᵖ` of the area measure. -/
private theorem memLp_inv_sqrt_smul_extendZero (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)}
    [CompactSpace K] (hKU : K ⊆ U) (f : C(K, V)) :
    MemLp (fun z ↦ (√(ρ z))⁻¹ • f.extendZero z) p (areaMeasure U ρ) :=
  have hK : IsCompact K := isCompact_iff_compactSpace.2 ‹_›
  (memLp_indicator_inv_sqrt hρ hK hKU p).of_le_mul
    ((Real.continuous_sqrt.measurable.comp_aemeasurable
      hρ.aemeasurable).inv.aestronglyMeasurable.smul
      (f.memLp_top_extendZero hK.measurableSet.nullMeasurableSet).aestronglyMeasurable)
    (.of_forall (norm_inv_sqrt_smul_extendZero_le f))

/-- Extension by zero followed by multiplication by `ρ^(-1/2)`, from the continuous functions on a
compact subset `K` of `U` to `Lᵖ(U, ρ ds dt; V)`. -/
private def smulExtendZeroL (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)} [CompactSpace K] (hKU : K ⊆ U) :
    C(K, V) →L[ℝ] Lp V p (areaMeasure U ρ) :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ (memLp_inv_sqrt_smul_extendZero hρ hKU f).toLp _
      map_add' := fun f g ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by
          simp only [Pi.add_apply, ContinuousMap.extendZero_add, smul_add])
      map_smul' := fun c f ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_forall fun z ↦ by
          simp only [Pi.smul_apply, ContinuousMap.extendZero_smul, smul_comm c]) }
    ‖(memLp_indicator_inv_sqrt hρ (isCompact_iff_compactSpace.2 ‹_›) hKU p).toLp _‖ fun f ↦ by
      rw [mul_comm]
      refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
      filter_upwards [(memLp_inv_sqrt_smul_extendZero hρ hKU f).coeFn_toLp,
        (memLp_indicator_inv_sqrt hρ (isCompact_iff_compactSpace.2 ‹_›) hKU p).coeFn_toLp]
        with z h₁ h₂
      rw [LinearMap.coe_mk, AddHom.coe_mk, h₁, h₂]
      exact norm_inv_sqrt_smul_extendZero_le f z

omit [FiniteDimensional ℝ V] in
private theorem coeFn_smulExtendZeroL (hρ : IsWeight U ρ) {K : Set (ℝ × ℝ)} [CompactSpace K]
    (hKU : K ⊆ U) (f : C(K, V)) :
    smulExtendZeroL (p := p) hρ hKU f =ᵐ[areaMeasure U ρ]
      fun z ↦ (√(ρ z))⁻¹ • f.extendZero z :=
  (memLp_inv_sqrt_smul_extendZero hρ hKU f).coeFn_toLp

/-- Restriction of bounded continuous functions to a compact set, as a continuous linear map. -/
private def restrictCompactL (K : Set (ℝ × ℝ)) [CompactSpace K] : (ℝ × ℝ →ᵇ V) →L[ℝ] C(K, V) :=
  ((ContinuousMap.compCLM ℝ V (⟨Subtype.val, continuous_subtypeVal⟩ : C(K, ℝ × ℝ))).toLinearMap ∘ₗ
    BoundedContinuousFunction.toContinuousMapLinearMap (ℝ × ℝ) V ℝ).mkContinuous 1 fun f ↦ by
      rw [one_mul]
      exact (ContinuousMap.norm_le _ (norm_nonneg f)).2 fun t ↦ f.norm_coe_le_norm t

/-- **Hamiltonian variations depend smoothly on the map and the Hamiltonian together.** Let `w` be
continuous on `U` and let `e` assign bounded continuous maps linearly and continuously to the
elements of a normed space `X`, as the Sobolev embedding does on `W^{1,p}_0(U, V)`. Then the class
in `Lᵖ(U, ρ ds dt; V)` of `-ρ^(-1/2) X_{δK}(w + e x)` is a smooth function of `x ∈ X` and of `δK` in
the separable Banach carrier of smooth functions supported in the compact set `C ⊆ U × V`. -/
theorem contDiff_conformalHamiltonianVariationL_add {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) {w : ℝ × ℝ → V} (hw : ContinuousOn w U)
    (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) :
    ContDiff ℝ (⊤ : ℕ∞) fun r : X × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ↦
      ω.conformalHamiltonianVariationL p hρ hCU (hw.add (e r.1).continuous.continuousOn)
        (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2) := by
  let K : Set (ℝ × ℝ) := Prod.fst '' (C : Set ((ℝ × ℝ) × V))
  have : CompactSpace K := isCompact_iff_compactSpace.1 (C.isCompact.image continuous_fst)
  have hKU : K ⊆ U := image_subset_iff.2 fun _ h ↦ (hCU h).1
  -- The superposition operator of `(δK, z, y) ↦ X_{δK(z, ·)}(y)` on the continuous maps from `K`
  -- to `(ℝ × ℝ) × V`.
  let f (q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C × ((ℝ × ℝ) × V)) : V :=
    ω.hamiltonianVectorField (fun y ↦ supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q.1 (q.2.1, y))
      q.2.2
  have hf : ContDiff ℝ (⊤ : ℕ∞) f :=
    ω.contDiff_hamiltonianVectorField_supportedInCarrierMap (m := ⊤) (by simp)
  have hN : ContDiff ℝ (⊤ : ℕ∞) fun q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C ×
      C(K, (ℝ × ℝ) × V) ↦ ContinuousMap.mkD (fun t ↦ f (q.1, q.2 t)) 0 :=
    contDiff_iff_contDiffAt.2 fun q ↦ ContinuousMap.contDiffAt_mkD_comp_prodMk ⊤ isOpen_univ
      hf.contDiffOn (fun _ ↦ mem_univ _) 0
  -- The graph of `w + e x` over `K` is an affine continuous function of `x`.
  let g₀ : C(K, (ℝ × ℝ) × V) :=
    ⟨fun t ↦ (t, w t), continuous_subtypeVal.prodMk (hw.mono hKU).domRestrict⟩
  let G : X →L[ℝ] C(K, (ℝ × ℝ) × V) :=
    ((ContinuousLinearMap.inr ℝ (ℝ × ℝ) V).compLeftContinuous ℝ K).comp
      ((restrictCompactL K).comp e)
  have hG (x : X) (t : K) : (g₀ + G x) t = ((t : ℝ × ℝ), w t + e x t) := by
    simp [g₀, G, restrictCompactL]
  have hE := (smulExtendZeroL (V := V) (p := p) hρ hKU).contDiff.comp
    (hN.comp (contDiff_snd.prodMk ((contDiff_const (c := g₀)).add (G.contDiff.comp contDiff_fst))))
  -- The class of the variation is minus the weighted extension by zero of the superposition.
  convert hE.neg using 1
  refine funext fun r ↦ Lp.ext ?_
  filter_upwards [ω.coeFn_conformalHamiltonianVariationL (p := p) hρ hCU
    (hw.add (e r.1).continuous.continuousOn) (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2),
    Lp.coeFn_neg (smulExtendZeroL (V := V) (p := p) hρ hKU
      (ContinuousMap.mkD (fun t ↦ f (r.2, (g₀ + G r.1) t)) 0)),
    coeFn_smulExtendZeroL (p := p) hρ hKU
      (ContinuousMap.mkD (fun t ↦ f (r.2, (g₀ + G r.1) t)) 0)] with z h₁ h₂ h₃
  refine h₁.trans (Eq.trans ?_ h₂.symm)
  rw [Pi.neg_apply, h₃]
  have hc : Continuous fun t : K ↦ f (r.2, (g₀ + G r.1) t) :=
    hf.continuous.comp (continuous_const.prodMk (g₀ + G r.1).continuous)
  by_cases hz : z ∈ K
  · rw [ContinuousMap.extendZero_of_mem _ hz, ContinuousMap.mkD_apply_of_continuous hc, hG]
    rfl
  · rw [ContinuousMap.extendZero_of_notMem _ hz, ω.hamiltonianVectorField_eq_zero_of_notMem _
      fun hC ↦ hz ⟨_, hC, rfl⟩]

/-! ### The universal conformal Floer section -/

section Universal

variable {X : Submodule ℝ (Lp (V × V × V) p (areaMeasure U ρ))} {ω : SymplecticForm V}
  {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}
  {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)} {c : Lp V p (areaMeasure U ρ)}

/-- **The universal conformal Floer section** over the separable Banach carrier of smooth
Hamiltonians supported in the compact set `C ⊆ U × V`, around a reference map `w` continuous on `U`.
At an increment `x = (ξ, ξ_s, ξ_t)` and a perturbation `δK` it is
`c + S(x) - ρ^(-1/2) X_{δK}(w + ξ)`, with `S` the conformal Floer section of `(J, K_s, K_t)` around
`w` and `ξ` read through `e x`. When `c` is the class of the Floer operator `ρ^(-1/2) F(w)` of the
reference map, its zeros are the pairs of a perturbation `δK` and a solution `w + ξ` of the Floer
equation of `(J, K_s + δK, K_t)`
(`TauCeti.SymplecticForm.universalFloerConformalSection_eq_zero_iff`). -/
def universalFloerConformalSection (ω : SymplecticForm V) (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (e : X →L[ℝ] (ℝ × ℝ →ᵇ V))
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (hw : ContinuousOn w U)
    (c : Lp V p (areaMeasure U ρ)) (r : X × SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    Lp V p (areaMeasure U ρ) :=
  c + ω.floerConformalSection ρ e J Ks Kt w r.1 +
    ω.conformalHamiltonianVariationL p hρ hCU (hw.add (e r.1).continuous.continuousOn)
      (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C r.2)

/-- The definition of the universal conformal Floer section. -/
theorem universalFloerConformalSection_apply (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hw : ContinuousOn w U) (x : X)
    (q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    ω.universalFloerConformalSection hρ hCU e J Ks Kt hw c (x, q) =
      c + ω.floerConformalSection ρ e J Ks Kt w x +
        ω.conformalHamiltonianVariationL p hρ hCU (hw.add (e x).continuous.continuousOn)
          (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q) :=
  (rfl)

/-- **The universal conformal Floer section is as smooth as the section of the unperturbed
data.** -/
theorem contDiff_universalFloerConformalSection (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hw : ContinuousOn w U) {n : ℕ∞}
    (hS : ContDiff ℝ n (ω.floerConformalSection ρ e J Ks Kt w)) :
    ContDiff ℝ n (ω.universalFloerConformalSection hρ hCU e J Ks Kt hw c) :=
  (contDiff_const.add (hS.comp contDiff_fst)).add
    ((ω.contDiff_conformalHamiltonianVariationL_add hρ hCU hw e).of_le (by exact_mod_cast le_top))

/-- **The derivative of the universal section in the perturbation.** Where the universal conformal
Floer section is differentiable, its derivative in the direction of a perturbation `δK` is the
Hamiltonian variation `-ρ^(-1/2) X_{δK}(w + ξ)`. -/
theorem fderiv_universalFloerConformalSection_apply_inr (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hw : ContinuousOn w U)
    {x : X} {q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C}
    (hd : DifferentiableAt ℝ (ω.universalFloerConformalSection hρ hCU e J Ks Kt hw c) (x, q))
    (k : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    fderiv ℝ (ω.universalFloerConformalSection hρ hCU e J Ks Kt hw c) (x, q) (0, k) =
      ω.conformalHamiltonianVariationL p hρ hCU (hw.add (e x).continuous.continuousOn)
        (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C k) := by
  let L := (ω.conformalHamiltonianVariationL p hρ hCU (hw.add (e x).continuous.continuousOn)).comp
    (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C)
  have h₁ := hd.hasFDerivAt.comp q (hasFDerivAt_prodMk_right x q)
  have h₂ : HasFDerivAt (ω.universalFloerConformalSection hρ hCU e J Ks Kt hw c ∘ (x, ·)) L q :=
    L.hasFDerivAt.const_add (c + ω.floerConformalSection ρ e J Ks Kt w x)
  exact DFunLike.congr_fun (h₁.unique h₂) k

/-- **The universal section at a fixed perturbation.** For the Floer data and reference map of
`TauCeti.SymplecticForm.floerConformalSection_apply_ae`, with `K_s(z)` differentiable, the universal
conformal Floer section at the perturbation `δK` is the conformal Floer section of the perturbed
data `(J, K_s + δK, K_t)` around `w`, up to the constant `c - ρ^(-1/2) X_{δK}(w)`. -/
theorem universalFloerConformalSection_eq_add_floerConformalSection (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hw : ContinuousOn w U)
    (he : ∀ x : X, ∀ᵐ z ∂areaMeasure U ρ,
      ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = e x z)
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    {B M : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ M) (hJL : ∀ z, LipschitzWith K (J z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hKs : ∀ z, Differentiable ℝ (Ks z)) (x : X)
    (q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    ω.universalFloerConformalSection hρ hCU e J Ks Kt hw c (x, q) =
      c + ω.conformalHamiltonianVariationL p hρ hCU hw
          (supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q) +
        ω.floerConformalSection ρ e J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt w x := by
  set h := supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q
  have h₂ : ContDiff ℝ 2 (uncurry fun z y ↦ h (z, y)) := contDiff_uncurry_slice h
  obtain ⟨Lδ, hLδ⟩ := exists_lipschitzWith_floerConformalZerothOrder_add hρ hG hG'K hKs h₂
    h.hasCompactSupport (h.tsupport_subset.trans hCU)
  have hd := floerConformalSection_sub_floerConformalSection_add_ae_eq he
    (ae_areaMeasure_mem hρ.isOpen.measurableSet) hJc hGc
    (continuousOn_floerConformalZerothOrder_add hρ hGc hKs (h₂.of_le one_le_two)) hρ.aemeasurable
    (hw.aestronglyMeasurable hρ.isOpen.measurableSet |>.mono_ac areaMeasure_absolutelyContinuous)
    hwB hJC hJL (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG z) (hG'K z)) hLδ hKs
    (fun z ↦ (h₂.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero)
    (ω.coeFn_conformalHamiltonianVariationL hρ hCU hw h) x
  rw [universalFloerConformalSection_apply, ← Lp.ext (hd.trans
    (ω.coeFn_conformalHamiltonianVariationL hρ hCU (hw.add (e x).continuous.continuousOn) h).symm)]
  abel

/-- **The zeros of the universal section are the solutions of the perturbed Floer equations.** Let
`c ∈ Lᵖ(U, ρ ds dt; V)` represent the Floer operator `ρ^(-1/2) F(w)` of `(J, K_s, K_t)` at the
reference map. Then the universal conformal Floer section vanishes at `(x, δK)`, with
`x = (ξ, ξ_s, ξ_t)`, exactly when `w + ξ` solves the Floer equation of the perturbed data
`(J, K_s + δK, K_t)` almost everywhere in the jet form of
`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`. -/
theorem universalFloerConformalSection_eq_zero_iff (hρ : IsWeight U ρ)
    (hCU : (C : Set ((ℝ × ℝ) × V)) ⊆ U ×ˢ univ) (hw : ContinuousOn w U)
    (he : ∀ x : X, ∀ᵐ z ∂areaMeasure U ρ,
      ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).1 = e x z)
    {G' : ℝ × ℝ → V → V →L[ℝ] V} (hJc : ContinuousOn (uncurry J) (U ×ˢ univ))
    (hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ univ))
    {B M : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ M) (hJL : ∀ z, LipschitzWith K (J z))
    (hG : ∀ z y, HasFDerivAt (ω.floerConformalZerothOrder ρ J Ks Kt z) (G' z y) y)
    (hG'K : ∀ z y, ‖G' z y‖ ≤ L) (hKs : ∀ z, Differentiable ℝ (Ks z))
    (hc : c =ᵐ[areaMeasure U ρ] fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z) (x : X)
    (q : SupportedInCarrier ((ℝ × ℝ) × V) ℝ ⊤ C) :
    ω.universalFloerConformalSection hρ hCU e J Ks Kt hw c (x, q) = 0 ↔
      ∀ᵐ z ∂areaMeasure U ρ,
        (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) +
            ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + e x z) ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) +
            ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J
          (fun z y ↦ Ks z y + supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q (z, y)) Kt z
          (w z + e x z) = 0 := by
  rw [universalFloerConformalSection_eq_add_floerConformalSection hρ hCU hw he hJc hGc hwB hJC hJL
    hG hG'K hKs]
  set h := supportedInCarrierMap ((ℝ × ℝ) × V) ℝ ⊤ C q
  have h₂ : ContDiff ℝ 2 (uncurry fun z y ↦ h (z, y)) := contDiff_uncurry_slice h
  have hd (z : ℝ × ℝ) : Differentiable ℝ fun y ↦ h (z, y) :=
    (h₂.comp (contDiff_const.prodMk contDiff_id)).differentiable two_ne_zero
  obtain ⟨Lδ, hLδ⟩ := exists_lipschitzWith_floerConformalZerothOrder_add hρ hG hG'K hKs h₂
    h.hasCompactSupport (h.tsupport_subset.trans hCU)
  refine add_floerConformalSection_eq_zero_iff he (ae_areaMeasure_mem hρ.isOpen.measurableSet) hJc
    (continuousOn_floerConformalZerothOrder_add hρ hGc hKs (h₂.of_le one_le_two)) hρ.aemeasurable
    (hw.aestronglyMeasurable hρ.isOpen.measurableSet |>.mono_ac areaMeasure_absolutelyContinuous)
    hwB hJC hJL hLδ ?_ x
  -- The constant represents the Floer operator of the perturbed data at `w`.
  filter_upwards [Lp.coeFn_add c (ω.conformalHamiltonianVariationL p hρ hCU hw h), hc,
    ω.coeFn_conformalHamiltonianVariationL (p := p) hρ hCU hw h] with z h₁ h₂ h₃
  rw [h₁, Pi.add_apply, h₂, h₃, ← smul_neg, ← smul_add,
    ← ω.floerOperator_add_sub_floerOperator J Ks Kt (fun z y ↦ h (z, y)) w z (hKs z _) (hd z _),
    add_sub_cancel]

end Universal

end TauCeti.SymplecticForm

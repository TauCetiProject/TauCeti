/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier
public import TauCeti.Geometry.Symplectic.Hamiltonian.Localized.AlongMap
public import TauCeti.Topology.ContinuousMap.ExtendZero
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.ContinuousMap.Parameter
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation

/-!
# Hamiltonian variations from a separable Banach carrier

Transversality for the inhomogeneous Cauchy–Riemann operator varies the Hamiltonian perturbation
along a separable Banach space of smooth Hamiltonians, so that the Sard–Smale theorem applies to
the universal moduli space. A variation `δK : P × V → ℝ` of the Hamiltonian, with `P` the domain
of the curves and `V` the symplectic target, enters the linearized operator at a map `u : P → V`
through the field `z ↦ X_{δK(z, ·)}(u z)` of Hamiltonian vectors along `u`.

This file takes the variations from the separable Banach carrier
`TauCeti.SupportedInCarrier (P × V) ℝ n C` of `C^n` functions supported in a compact set `C` of
`P × V` (`TauCeti.Analysis.Distribution.TestFunction.SynthesisCarrier`), for `1 ≤ n`, and shows
that they still detect covector fields: if an integrable field `η` of covectors along `u`
annihilates the Hamiltonian vector fields of every element of the carrier, then `η` vanishes almost
everywhere on each open set `Ω` over which the graph of `u` lies in the interior of `C`
(`ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_supportedInCarrierMap_eq_zero`, in
the namespace `TauCeti.SymplecticForm`, like the other declarations of this file). This is the
cokernel-detection step of transversality, with a parameter space to which Sard–Smale applies.
It holds whether `u` is constant or not.

The pairing `δK ↦ ∫ η z (X_{δK(z, ·)}(u z)) dμ` is a continuous linear functional on
`𝓓^{n}_{C}(P × V, ℝ)` (`TauCeti.SymplecticForm.hamiltonianPairing`), bounded by the `C¹`
seminorm, since the Hamiltonian vector field of `δK(z, ·)` vanishes off `C` and is bounded by the
derivative of `δK` (`TauCeti.SymplecticForm.norm_hamiltonianVectorField_le_seminorm`). So a
functional vanishing on any family with dense range in `𝓓^{n}_{C}(P × V, ℝ)` vanishes on every
`C^n` function supported in `C`, in particular on the smooth Hamiltonians supported in the interior
of `C`, which detect `η` by
`TauCeti.SymplecticForm.ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero`
(`ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero_of_denseRange`). The carrier
is such a family.

## Main definitions

* `TauCeti.SymplecticForm.hamiltonianPairing`: the pairing of an integrable covector field along
  `u` with Hamiltonian variations, as a continuous linear functional on `𝓓^{n}_{C}(P × V, ℝ)`.

## Main results

* `TauCeti.SymplecticForm.hamiltonianVectorField_eq_zero_of_notMem`,
  `TauCeti.SymplecticForm.norm_hamiltonianVectorField_le_seminorm`: the Hamiltonian vector field
  of a function supported in `C` vanishes off `C` and is bounded by its `C¹` seminorm.
* `TauCeti.SymplecticForm.integrable_apply_hamiltonianVectorField`: the integrand of the pairing
  is integrable.
* `TauCeti.SymplecticForm.norm_hamiltonianPairing_apply_le`: the pairing is bounded by the `C¹`
  seminorm times the integral of `‖η‖` over the projection of `C`.
* `TauCeti.SymplecticForm.contDiff_hamiltonianVectorField_supportedInCarrierMap`: the Hamiltonian
  vector fields of the elements of the carrier of `C^n` functions are `C^m`, for `m + 1 ≤ n`, in the
  element, the domain point and the target point together.
* In `TauCeti.SymplecticForm`,
  `exists_contDiff_extendZero_eq_hamiltonianVectorField_supportedInCarrierMap`: along the graphs of
  the maps `w + e x`, these fields form a `C^m` function of `x` and the element of the carrier, with
  values in the continuous functions on the projection of `C`.
* In `TauCeti.SymplecticForm`,
  `ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero_of_denseRange`: Hamiltonian
  variations from a family with dense range in `𝓓^{n}_{C}(P × V, ℝ)` detect covector fields along
  a map.
* In `TauCeti.SymplecticForm`,
  `ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_supportedInCarrierMap_eq_zero`:
  Hamiltonian variations from the carrier detect covector fields along a map.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.2
  (transversality with a separable Banach space of perturbations) and Section 8.1 (Hamiltonian
  variations in the universal inhomogeneous Cauchy–Riemann operator).
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292.
-/

public section

open Set Topology Filter MeasureTheory TopologicalSpace
open scoped BoundedContinuousFunction Distributions

namespace TauCeti.SymplecticForm

variable {P V : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ∞}
  {C : Compacts (P × V)}

/-- The Hamiltonian vector field of a slice of a function supported in `C` vanishes at the points
off `C`, since such a point is off the topological support of the slice. -/
theorem hamiltonianVectorField_eq_zero_of_notMem (ω : SymplecticForm V)
    (h : 𝓓^{n}_{C}(P × V, ℝ)) {z : P} {y : V} (hzy : (z, y) ∉ C) :
    ω.hamiltonianVectorField (fun y' ↦ h (z, y')) y = 0 :=
  ω.hamiltonianVectorField_eq_zero_of_notMem_tsupport fun hy ↦
    hzy (h.tsupport_subset (tsupport_comp_subset_preimage h (Continuous.prodMk_right z) hy))

/-- The Hamiltonian vector fields of the slices of `C^n` functions supported in `C`, `1 ≤ n`, are
additive in the function. -/
theorem hamiltonianVectorField_slice_add (ω : SymplecticForm V) (hn : 1 ≤ n)
    (h g : 𝓓^{n}_{C}(P × V, ℝ)) (z : P) (y : V) :
    ω.hamiltonianVectorField (fun y' ↦ (h + g) (z, y')) y =
      ω.hamiltonianVectorField (fun y' ↦ h (z, y')) y +
        ω.hamiltonianVectorField (fun y' ↦ g (z, y')) y :=
  have hd (k : 𝓓^{n}_{C}(P × V, ℝ)) : DifferentiableAt ℝ (fun y' ↦ k (z, y')) y :=
    (k.differentiable hn (z, y)).comp y ((differentiableAt_const z).prodMk differentiableAt_id)
  ω.hamiltonianVectorField_add (hd h) (hd g)

/-- The Hamiltonian vector field of a slice of a `C^n` function supported in `C`, `1 ≤ n`, is
bounded by the `C¹` seminorm of the function, up to the norm of the inverse of the contraction by
`ω`. -/
theorem norm_hamiltonianVectorField_le_seminorm (ω : SymplecticForm V) (hn : 1 ≤ n)
    (h : 𝓓^{n}_{C}(P × V, ℝ)) (z : P) (y : V) :
    ‖ω.hamiltonianVectorField (fun y' ↦ h (z, y')) y‖ ≤
      ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
        ContDiffMapSupportedIn.seminorm ℝ (P × V) ℝ n C 1 h := by
  have hd := h.differentiable hn (z, y)
  have hf : fderiv ℝ (fun y' ↦ h (z, y')) y =
      (fderiv ℝ h (z, y)).comp (ContinuousLinearMap.inr ℝ P V) :=
    (hd.hasFDerivAt.comp y (hasFDerivAt_prodMk_right z y)).fderiv
  rw [hamiltonianVectorField_def, hf]
  refine (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ‖(fderiv ℝ h (z, y)).comp (ContinuousLinearMap.inr ℝ P V)‖
      ≤ ‖fderiv ℝ h (z, y)‖ * ‖ContinuousLinearMap.inr ℝ P V‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ h (z, y)‖ :=
        mul_le_of_le_one_right (norm_nonneg _) (ContinuousLinearMap.norm_inr_le_one _ _ _)
    _ = ‖iteratedFDeriv ℝ 1 h (z, y)‖ := (norm_iteratedFDeriv_one ..).symm
    _ ≤ ContDiffMapSupportedIn.seminorm ℝ (P × V) ℝ n C 1 h :=
        ContDiffMapSupportedIn.norm_iteratedFDeriv_apply_le_seminorm ℝ (by exact_mod_cast hn)

/-- **The Hamiltonian vector fields of the carrier are jointly `C^m` for `m + 1 ≤ n`.** For `δK` in
the separable Banach carrier of `C^n` functions supported in `C`, the map
`(δK, z, y) ↦ X_{δK(z, ·)}(y)` is `C^m` on the product of the carrier with `P × V` when
`m + 1 ≤ n`. -/
theorem contDiff_hamiltonianVectorField_supportedInCarrierMap (ω : SymplecticForm V) {m : ℕ∞}
    (hmn : m + 1 ≤ n) :
    ContDiff ℝ m fun q : SupportedInCarrier (P × V) ℝ n C × (P × V) ↦
      ω.hamiltonianVectorField (fun y ↦ supportedInCarrierMap (P × V) ℝ n C q.1 (q.2.1, y))
        q.2.2 := by
  -- Regard the carrier and the domain together as the parameter space of a Hamiltonian family.
  have h : ContDiff ℝ (m + 1) (Function.uncurry
      fun (r : SupportedInCarrier (P × V) ℝ n C × P) (y : V) ↦
        supportedInCarrierMap (P × V) ℝ n C r.1 (r.2, y)) :=
    ((contDiff_supportedInCarrierMap_apply (P × V) ℝ n C).of_le (by exact_mod_cast hmn)).comp
      (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd))
  exact (ω.contDiff_hamiltonianVectorField_uncurry h).comp
    ((contDiff_fst.prodMk contDiff_snd.fst).prodMk contDiff_snd.snd)

/-- **Hamiltonian variations along graphs depend smoothly on the graph and the Hamiltonian.** Let
`K` be the projection to `P` of the compact set `C`, let `w` be continuous on `K`, let `e` assign
bounded continuous maps linearly and continuously to the elements of a normed space `X`, as a
Sobolev embedding does, and let `A z y` be a family of linear maps that is `C^m` in `(z, y)`. For
`x ∈ X` and `δK` in the separable Banach carrier of `C^n` functions supported in `C`, `m + 1 ≤ n`,
the field `z ↦ A z (w z + e x z) (X_{δK(z, ·)}(w z + e x z))` is the extension by zero of a
continuous function on `K`, which is a `C^m` function of `(x, δK)` with values in `C(K, W)`. -/
theorem exists_contDiff_extendZero_eq_hamiltonianVectorField_supportedInCarrierMap
    (ω : SymplecticForm V) {m : ℕ∞} (hmn : m + 1 ≤ n) {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {A : P → V → V →L[ℝ] W} (hA : ContDiff ℝ m (Function.uncurry A)) {w : P → V}
    (hw : ContinuousOn w (Prod.fst '' (C : Set (P × V)))) {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] (e : X →L[ℝ] (P →ᵇ V)) [CompactSpace (Prod.fst '' (C : Set (P × V)))] :
    ∃ N : X × SupportedInCarrier (P × V) ℝ n C → C(Prod.fst '' (C : Set (P × V)), W),
      ContDiff ℝ m N ∧ ∀ x h z, (N (x, h)).extendZero z =
        A z (w z + e x z) (ω.hamiltonianVectorField
          (fun y ↦ supportedInCarrierMap (P × V) ℝ n C h (z, y)) (w z + e x z)) := by
  -- The superposition operator of `((δK, z), y) ↦ A z y (X_{δK(z, ·)}(y))` along the graphs of
  -- `w + e x` over the projection of `C`.
  let f (q : (SupportedInCarrier (P × V) ℝ n C × P) × V) : W :=
    A q.1.2 q.2 (ω.hamiltonianVectorField
      (fun y ↦ supportedInCarrierMap (P × V) ℝ n C q.1.1 (q.1.2, y)) q.2)
  have hf : ContDiff ℝ m f :=
    (hA.comp (contDiff_fst.snd.prodMk contDiff_snd)).clm_apply
      ((ω.contDiff_hamiltonianVectorField_supportedInCarrierMap hmn).comp
        (contDiff_fst.fst.prodMk (contDiff_fst.snd.prodMk contDiff_snd)))
  refine ⟨fun r ↦ ContinuousMap.mkD (fun t ↦ f ((r.2, (t : P)), w t + e r.1 t)) 0,
    contDiff_iff_contDiffAt.2 fun r ↦ ContinuousMap.contDiffAt_mkD_comp_graph m isOpen_univ
      hf.contDiffOn hw e (fun _ ↦ mem_univ _) 0, fun x h z ↦ ?_⟩
  by_cases hz : z ∈ Prod.fst '' (C : Set (P × V))
  · rw [ContinuousMap.extendZero_of_mem _ hz, ContinuousMap.mkD_apply_of_continuous]
    exact hf.continuous.comp ((continuous_const.prodMk continuous_subtypeVal).prodMk
      (hw.domRestrict.add ((e x).continuous.comp continuous_subtypeVal)))
  · rw [ContinuousMap.extendZero_of_notMem _ hz, ω.hamiltonianVectorField_eq_zero_of_notMem _
      fun hC ↦ hz ⟨_, hC, rfl⟩, map_zero]

/-- The pairing of a covector field along `u` with the Hamiltonian vector field of a `C^n`
function `h` supported in `C`, `1 ≤ n`, is bounded on the projection of `C` by `‖η‖` times the
`C¹` bound of `h`, and vanishes off it. -/
private theorem norm_apply_hamiltonianVectorField_le_indicator (ω : SymplecticForm V)
    (hn : 1 ≤ n) (u : P → V) (η : P → V →L[ℝ] ℝ) (h : 𝓓^{n}_{C}(P × V, ℝ)) (z : P) :
    ‖η z (ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z))‖ ≤
      (Prod.fst '' (C : Set (P × V))).indicator (fun z ↦ ‖η z‖ *
        (‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
          ContDiffMapSupportedIn.seminorm ℝ (P × V) ℝ n C 1 h)) z := by
  by_cases hzS : z ∈ Prod.fst '' (C : Set (P × V))
  · rw [indicator_of_mem hzS]
    exact ((η z).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (ω.norm_hamiltonianVectorField_le_seminorm hn h z (u z)) (norm_nonneg _))
  · rw [indicator_of_notMem hzS, ω.hamiltonianVectorField_eq_zero_of_notMem h
      fun hC ↦ hzS ⟨_, hC, rfl⟩, map_zero, norm_zero]

section OpensMeasurable

variable [MeasurableSpace P] [OpensMeasurableSpace P] {μ : Measure P}

/-- Along a map continuous on the projection of `C`, the pairing of an integrable covector field
with the Hamiltonian vector field of a `C^n` function supported in `C`, `1 ≤ n`, is integrable. -/
theorem integrable_apply_hamiltonianVectorField (ω : SymplecticForm V) (hn : 1 ≤ n)
    {u : P → V} (hu : ContinuousOn u (Prod.fst '' (C : Set (P × V)))) {η : P → V →L[ℝ] ℝ}
    (hη : IntegrableOn η (Prod.fst '' (C : Set (P × V))) μ) (h : 𝓓^{n}_{C}(P × V, ℝ)) :
    Integrable (fun z ↦ η z (ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z))) μ := by
  have hS : MeasurableSet (Prod.fst '' (C : Set (P × V))) :=
    (C.isCompact.image continuous_fst).measurableSet
  -- Off the projection of `C` the integrand vanishes, so it is measurable once it is
  -- measurable on the projection, where the vector field is continuous.
  have hX : ContinuousOn (fun z ↦ ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z))
      (Prod.fst '' (C : Set (P × V))) :=
    ω.continuousOn_hamiltonianVectorField_comp_of_contDiffOn (K := fun z y ↦ h (z, y)) hu
      ((h.contDiff.of_le (by exact_mod_cast hn)).contDiffOn)
  have hm : AEStronglyMeasurable
      (fun z ↦ η z (ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z)))
      (μ.restrict (Prod.fst '' (C : Set (P × V)))) :=
    (ContinuousLinearMap.apply ℝ ℝ).aestronglyMeasurable_comp₂
      (hX.aestronglyMeasurable hS) hη.aestronglyMeasurable
  refine (integrableOn_iff_integrable_of_support_subset (s := Prod.fst '' (C : Set (P × V)))
    fun z hz ↦ ?_).1 ?_
  · by_contra hzS
    refine hz (norm_le_zero_iff.1 ?_)
    simpa only [indicator_of_notMem hzS] using
      ω.norm_apply_hamiltonianVectorField_le_indicator hn u η h z
  exact Integrable.mono' (hη.norm.mul_const _) hm
    ((ae_restrict_mem hS).mono fun z hz ↦ by
      simpa only [indicator_of_mem hz] using
        ω.norm_apply_hamiltonianVectorField_le_indicator hn u η h z)

/-- The pairing of an integrable covector field along `u` with the Hamiltonian vector field of a
`C^n` function supported in `C`, `1 ≤ n`, is bounded by its `C¹` seminorm times the integral of
`‖η‖` over the projection of `C`, up to the norm of the inverse of the contraction by `ω`. -/
private theorem norm_integral_apply_hamiltonianVectorField_le (ω : SymplecticForm V) (hn : 1 ≤ n)
    {u : P → V} {η : P → V →L[ℝ] ℝ} (hη : IntegrableOn η (Prod.fst '' (C : Set (P × V))) μ)
    (h : 𝓓^{n}_{C}(P × V, ℝ)) :
    ‖∫ z, η z (ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z)) ∂μ‖ ≤
      ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
        (∫ z in Prod.fst '' (C : Set (P × V)), ‖η z‖ ∂μ) *
          ContDiffMapSupportedIn.seminorm ℝ (P × V) ℝ n C 1 h := by
  set S : Set P := Prod.fst '' (C : Set (P × V))
  have hS : MeasurableSet S := (C.isCompact.image continuous_fst).measurableSet
  set B := ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
    ContDiffMapSupportedIn.seminorm ℝ (P × V) ℝ n C 1 h
  calc ‖∫ z, η z (ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z)) ∂μ‖
      ≤ ∫ z, S.indicator (fun z ↦ ‖η z‖ * B) z ∂μ :=
        norm_integral_le_of_norm_le ((integrable_indicator_iff hS).2
          (hη.norm.mul_const B)) (Eventually.of_forall
            (ω.norm_apply_hamiltonianVectorField_le_indicator hn u η h))
    _ = ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
          (∫ z in S, ‖η z‖ ∂μ) * ContDiffMapSupportedIn.seminorm ℝ (P × V) ℝ n C 1 h := by
        rw [integral_indicator hS, integral_mul_const]
        ring

/-- The pairing `δK ↦ ∫ η z (X_{δK(z, ·)}(u z)) dμ` of an integrable covector field along `u` with
Hamiltonian variations, as a continuous linear functional on `𝓓^{n}_{C}(P × V, ℝ)`, `1 ≤ n`. -/
noncomputable def hamiltonianPairing (ω : SymplecticForm V) (hn : 1 ≤ n) {u : P → V}
    (hu : ContinuousOn u (Prod.fst '' (C : Set (P × V)))) {η : P → V →L[ℝ] ℝ}
    (hη : IntegrableOn η (Prod.fst '' (C : Set (P × V))) μ) :
    𝓓^{n}_{C}(P × V, ℝ) →L[ℝ] ℝ :=
  ContDiffMapSupportedIn.mkCLMtoNormedSpace ℝ
    (fun h : 𝓓^{n}_{C}(P × V, ℝ) ↦ ∫ z, η z (ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z)) ∂μ)
    (fun h g ↦ by
      simp only [ω.hamiltonianVectorField_slice_add hn, map_add]
      exact integral_add (ω.integrable_apply_hamiltonianVectorField hn hu hη h)
        (ω.integrable_apply_hamiltonianVectorField hn hu hη g))
    (fun c h ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        hamiltonianVectorField_const_mul, map_smul]
      exact integral_smul c _)
    ⟨{1}, ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
      ∫ z in Prod.fst '' (C : Set (P × V)), ‖η z‖ ∂μ, by positivity, fun h ↦ by
      rw [Finset.sup_singleton]
      exact ω.norm_integral_apply_hamiltonianVectorField_le hn hη h⟩

@[simp]
theorem hamiltonianPairing_apply (ω : SymplecticForm V) (hn : 1 ≤ n) {u : P → V}
    (hu : ContinuousOn u (Prod.fst '' (C : Set (P × V)))) {η : P → V →L[ℝ] ℝ}
    (hη : IntegrableOn η (Prod.fst '' (C : Set (P × V))) μ) (h : 𝓓^{n}_{C}(P × V, ℝ)) :
    ω.hamiltonianPairing hn hu hη h =
      ∫ z, η z (ω.hamiltonianVectorField (fun y ↦ h (z, y)) (u z)) ∂μ :=
  (rfl)

/-- The pairing of an integrable covector field along `u` with Hamiltonian variations is bounded
by the `C¹` seminorm of the variation times the integral of `‖η‖` over the projection of `C`, up to
the norm of the inverse of the contraction by `ω`. -/
theorem norm_hamiltonianPairing_apply_le (ω : SymplecticForm V) (hn : 1 ≤ n) {u : P → V}
    (hu : ContinuousOn u (Prod.fst '' (C : Set (P × V)))) {η : P → V →L[ℝ] ℝ}
    (hη : IntegrableOn η (Prod.fst '' (C : Set (P × V))) μ) (h : 𝓓^{n}_{C}(P × V, ℝ)) :
    ‖ω.hamiltonianPairing hn hu hη h‖ ≤
      ‖ω.toBilinForm.toContinuousBilinearMap.inverse‖ *
        (∫ z in Prod.fst '' (C : Set (P × V)), ‖η z‖ ∂μ) *
          ContDiffMapSupportedIn.seminorm ℝ (P × V) ℝ n C 1 h := by
  rw [hamiltonianPairing_apply]
  exact ω.norm_integral_apply_hamiltonianVectorField_le hn hη h

end OpensMeasurable

variable [MeasurableSpace P] [BorelSpace P] {μ : Measure P} [FiniteDimensional ℝ P]

/-- **Dense families of Hamiltonian variations detect covector fields.** Let `C` be a compact set
of `P × V`, let `u` be continuous on its projection to `P`, and let `η` be a field of covectors
along `u`, integrable on that projection. If `η` annihilates the Hamiltonian vector fields
`z ↦ X_{δK(z, ·)}(u z)` of every element `δK = ι x` of a family `ι` with dense range in
`𝓓^{n}_{C}(P × V, ℝ)`, `1 ≤ n`, in the sense that `∫ η z (X_{δK(z, ·)}(u z)) dμ = 0`, then `η`
vanishes almost everywhere on every open set `Ω` over which the graph of `u` lies in the interior
of `C`. -/
theorem ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero_of_denseRange
    (ω : SymplecticForm V) (hn : 1 ≤ n) {u : P → V}
    (hu : ContinuousOn u (Prod.fst '' (C : Set (P × V)))) {Ω : Set P} (hΩ : IsOpen Ω)
    (hΩC : ∀ z ∈ Ω, (z, u z) ∈ interior (C : Set (P × V))) {η : P → V →L[ℝ] ℝ}
    (hη : IntegrableOn η (Prod.fst '' (C : Set (P × V))) μ) {α : Type*}
    {ι : α → 𝓓^{n}_{C}(P × V, ℝ)} (hι : DenseRange ι)
    (h : ∀ x, ∫ z, η z (ω.hamiltonianVectorField (fun y ↦ ι x (z, y)) (u z)) ∂μ = 0) :
    ∀ᵐ z ∂μ, z ∈ Ω → η z = 0 := by
  have hΩS : Ω ⊆ Prod.fst '' (C : Set (P × V)) := fun z hz ↦
    ⟨(z, u z), interior_subset (hΩC z hz), rfl⟩
  -- The pairing vanishes on the dense range of `ι`, hence on all of `𝓓^{n}_{C}(P × V, ℝ)`.
  have hL : ⇑(ω.hamiltonianPairing hn hu hη) = 0 :=
    hι.equalizer (ω.hamiltonianPairing hn hu hη).continuous continuous_const
      (funext fun x ↦ by simp [h x])
  refine ω.ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero hΩ (hu.mono hΩS)
    (fun z hz ↦ isOpen_interior.mem_nhds (hΩC z hz)) (hη.mono_set hΩS).locallyIntegrableOn
    fun K hK _ hKC ↦ ?_
  -- A smooth Hamiltonian supported in the interior of `C` is a `C^n` function supported in `C`.
  simpa only [hamiltonianPairing_apply, ContDiffMapSupportedIn.coe_of_support_subset,
    Function.uncurry_apply_pair, Pi.zero_apply] using
    congrFun hL (ContDiffMapSupportedIn.of_support_subset (hK.of_le (by exact_mod_cast le_top))
      (subset_tsupport _ |>.trans (hKC.trans interior_subset)))

/-- **Hamiltonian variations from the separable Banach carrier detect covector fields.** Let `C`
be a compact set of `P × V`, let `u` be continuous on its projection to `P`, and let `η` be a field
of covectors along `u`, integrable on that projection. If `η` annihilates the Hamiltonian vector
fields `z ↦ X_{δK(z, ·)}(u z)` of every element `δK` of the carrier
`TauCeti.SupportedInCarrier (P × V) ℝ n C`, `1 ≤ n`, in the sense that
`∫ η z (X_{δK(z, ·)}(u z)) dμ = 0`, then `η` vanishes almost everywhere on every open set `Ω` over
which the graph of `u` lies in the interior of `C`. -/
theorem ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_supportedInCarrierMap_eq_zero
    (ω : SymplecticForm V) (hn : 1 ≤ n) {u : P → V}
    (hu : ContinuousOn u (Prod.fst '' (C : Set (P × V)))) {Ω : Set P} (hΩ : IsOpen Ω)
    (hΩC : ∀ z ∈ Ω, (z, u z) ∈ interior (C : Set (P × V))) {η : P → V →L[ℝ] ℝ}
    (hη : IntegrableOn η (Prod.fst '' (C : Set (P × V))) μ)
    (h : ∀ x : SupportedInCarrier (P × V) ℝ n C,
      ∫ z, η z (ω.hamiltonianVectorField
        (fun y ↦ supportedInCarrierMap (P × V) ℝ n C x (z, y)) (u z)) ∂μ = 0) :
    ∀ᵐ z ∂μ, z ∈ Ω → η z = 0 :=
  ω.ae_eq_zero_of_forall_integral_apply_hamiltonianVectorField_eq_zero_of_denseRange hn hu hΩ hΩC
    hη (denseRange_supportedInCarrierMap (P × V) ℝ n C) h

end TauCeti.SymplecticForm

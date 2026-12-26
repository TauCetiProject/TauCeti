/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.CauchyRiemann.RoughCoefficients.Annihilator.Basic
import TauCeti.Analysis.Complex.CauchyRiemann.Similarity.Weak
import TauCeti.Analysis.Distribution.TestFunction.LinearEquiv
import TauCeti.Analysis.Sobolev.Local.Morrey.Higher
import TauCeti.Data.ENNReal.Holder
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex
import TauCeti.MeasureTheory.Measure.Lebesgue.Complex.EquivRealProd

/-!
# Unique continuation for the annihilator of a real Cauchy–Riemann operator

Let `Ω ⊆ ℂ` be open and connected, and let `D φ = ∂_s φ + J ∂_t φ + S φ` be a real Cauchy–Riemann
operator on maps from `Ω` to a finite-dimensional real inner product space `V`, where `J` is a field
of complex structures and `S` is only locally `Lᵖ`, `p > 2`. A field `v` with `∫ ⟪D φ, v⟫ = 0` for
every test function `φ` is a weak solution of the adjoint equation. This file proves that if such a
field vanishes almost everywhere on a nonempty open subset of `Ω`, it vanishes almost everywhere on
`Ω`:

* `TauCeti.IsSobolevCRCoefficients.ae_eq_zero_of_forall_integral_inner_eq_zero`, for a continuous
  field `J ∈ W^{1,p}_loc` on an open subset of `ℂ`;
* `TauCeti.ae_eq_zero_of_forall_integral_inner_cauchyRiemann_eq_zero_of_ae_restrict_eq_zero`,
  for a `C¹` field `J` on an open subset of `ℝ × ℝ`, in the real coordinates `z = (s, t)`.

In Fredholm theory the fields `v` are the elements of the cokernel of a Sobolev realization of `D`.
Unique continuation reduces the vanishing of a cokernel element to its vanishing on an open set of
one's choice, where the operator can be perturbed. The zeroth-order coefficient of an operator that
is linearized at a map of class `C¹` and read in a `C¹` frame is only continuous, which is why no
derivative of `S` is assumed.

After the reflection `ρ(z) = -conj z`, the field `v` is a weak solution of a homogeneous real
Cauchy–Riemann equation (`TauCeti.IsSobolevCRCoefficients.forall_integral_inner_eq_zero_iff`). It
has a continuous representative in `W^{1,r}_loc` for some `r > 2`
(`TauCeti.IsSobolevCRCoefficients.memWkpLoc_one_of_forall_integral_inner_eq_zero`), to which the
similarity principle applies
(`TauCeti.eqOn_zero_of_isWeakLinearCauchyRiemannOn_of_eqOn_zero`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem 2.3.5 (the Carleman similarity principle) and Proposition 3.2.1 (its use for cokernel
  elements).
-/

public section

open MeasureTheory TopologicalSpace Complex Set
open scoped InnerProductSpace Distributions ENNReal ComplexConjugate

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

/-- Unique continuation for a continuous annihilator in `W^{1,r}_loc`, for a finite exponent
`r > 2`: after the reflection `ρ z = -conj z` it is a weak solution of a homogeneous
Cauchy–Riemann equation, to which the similarity principle applies. -/
private theorem IsSobolevCRCoefficients.eqOn_zero_of_forall_integral_inner_eq_zero {Ω : Opens ℂ}
    {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {r : ℝ≥0∞}
    (hc : IsSobolevCRCoefficients r Ω J DJ S) (hr2 : 2 < r) (hr : r ≠ ⊤)
    (hΩ : IsPreconnected (Ω : Set ℂ)) (hJc : ContinuousOn J Ω) (hJ2 : ∀ z ∈ Ω, J z * J z = -1)
    {g : ℂ → V} (hgc : ContinuousOn g Ω) (hgW : MemWkpLoc r Ω 1 g)
    (h : ∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z I) +
      S z ((φ : ℂ → V) z), g z⟫_ℝ = 0)
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ Ω) (hgO : EqOn g 0 O) :
    EqOn g 0 Ω := by
  have hrr : r⁻¹ + r⁻¹ ≤ 1 := (ENNReal.inv_add_inv_lt_one_of_two_lt hr2).le
  have hρc : Continuous fun z : ℂ ↦ -conj z := by fun_prop
  have hinv : (fun z : ℂ ↦ -conj z).Involutive := fun z ↦ by simp
  set Ω' : Opens ℂ := ⟨(fun z ↦ -conj z) ⁻¹' Ω, Ω.isOpen.preimage hρc⟩
  have hρ : MapsTo (fun z : ℂ ↦ -conj z) Ω' Ω := fun _ hz ↦ hz
  have hΩ' : IsPreconnected (Ω' : Set ℂ) := by
    have := hΩ.image (fun z : ℂ ↦ -conj z) hρc.continuousOn
    rwa [hinv.image_eq_preimage_symm] at this
  -- The reflected coefficients and the reflected field.
  have hc' := hc.crReflectedAdjoint hρ
  have hJ' : MemWkpLoc r Ω' 1 (crReflectedAdjointCoeff J) :=
    memWkpLoc_succ_iff_of_isOpen.2 ⟨hc'.memLpLoc_coeff, _, hc'.hasWeakFDerivOn,
      memWkpLoc_zero_iff.2 hc'.memLpLoc_deriv⟩
  have hJc' : ContinuousOn (crReflectedAdjointCoeff J) Ω' :=
    (((ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := V) (F := V)).continuous.comp_continuousOn
      (hJc.comp hρc.continuousOn hρ)).neg).congr fun z _ ↦ crReflectedAdjointCoeff_apply z
  have hweak := (hc.forall_integral_inner_eq_zero_iff hrr (Ω' := Ω') (fun _ ↦ Iff.rfl)
    hgW.memLpLoc).1 h
  obtain ⟨D, hD, hDr⟩ := (hgW.comp_neg_conj hρ).exists_weakFDeriv_of_isOpen
  have hsol := (hc'.isWeakLinearCauchyRiemannOn_iff hrr hr hr).2
    ⟨hgc.comp hρc.continuousOn hρ, hweak, D, hD, hDr.memLpLoc⟩
  have hzero := eqOn_zero_of_isWeakLinearCauchyRiemannOn_of_eqOn_zero hr2 hΩ' hJ' hJc'
    (fun z hz ↦ (crReflectedAdjointCoeff_mul_self_eq_neg_one_iff z).2 (hJ2 _ (hρ hz)))
    hc'.memLpLoc_zeroth hsol (hO.preimage hρc) (hOne.preimage hinv.surjective) (preimage_mono hOΩ)
    fun z hz ↦ hgO hz
  intro z hz
  simpa using hzero (show -conj z ∈ Ω' by simpa [Ω'] using hz)

/-- **Unique continuation for the annihilator of a real Cauchy–Riemann operator.** Let `Ω ⊆ ℂ` be
open and connected, and let `(J, DJ, S)` be Sobolev coefficients on `Ω` (`J ∈ W^{1,p}_loc` with weak
derivative `DJ`, `S ∈ Lᵖ_loc`) with `p > 2`, `J` continuous and `J² = -1` on `Ω`. If a locally `L^q`
field `v` with `1/p + 1/q < 1` satisfies `∫ ⟪∂_s φ + J ∂_t φ + S φ, v⟫ = 0` for every test function
`φ` on `Ω` and vanishes almost everywhere on a nonempty open subset of `Ω`, then it vanishes almost
everywhere on `Ω`. -/
theorem IsSobolevCRCoefficients.ae_eq_zero_of_forall_integral_inner_eq_zero {Ω : Opens ℂ}
    {J S : ℂ → V →L[ℝ] V} {DJ : ℂ → ℂ →L[ℝ] V →L[ℝ] V} {p q : ℝ≥0∞}
    (hc : IsSobolevCRCoefficients p Ω J DJ S) (hp : 2 < p) (hΩ : IsPreconnected (Ω : Set ℂ))
    (hJc : ContinuousOn J Ω) (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hpq : p⁻¹ + q⁻¹ < 1) {v : ℂ → V}
    (hv : MemLpLoc q Ω v)
    (h : ∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℂ → V) z 1 + J z (fderiv ℝ (φ : ℂ → V) z I) +
      S z ((φ : ℂ → V) z), v z⟫_ℝ = 0)
    {O : Set ℂ} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ Ω)
    (hvO : v =ᵐ[volume.restrict O] 0) : v =ᵐ[volume.restrict (Ω : Set ℂ)] 0 := by
  -- A finite exponent `2 < r ≤ p`.
  obtain ⟨r, hr2, hrp, hr⟩ : ∃ r : ℝ≥0∞, 2 < r ∧ r ≤ p ∧ r ≠ ⊤ :=
    ⟨min p 3, lt_min hp (by norm_num), min_le_left _ _, by simp⟩
  -- The annihilator has a continuous representative `g` in `W^{1,r}_loc`.
  have hvW : MemWkpLoc r Ω 1 v := hc.memWkpLoc_one_of_forall_integral_inner_eq_zero hp
    (ae_restrict_of_forall_mem Ω.isOpen.measurableSet hJ2) hpq hv h
    (ENNReal.one_lt_two.trans hr2) hr hrp
  obtain ⟨g, hg, hvg⟩ := hvW.exists_contDiffOn_ae_eq (k := 0) hr2
  have hvgO : v =ᵐ[volume.restrict O] g := ae_restrict_of_ae_restrict_of_subset hOΩ hvg
  have hcr : IsSobolevCRCoefficients r Ω J DJ S := ⟨hc.hasWeakFDerivOn,
    hc.memLpLoc_coeff.mono_exponent hrp, hc.memLpLoc_deriv.mono_exponent hrp,
    hc.memLpLoc_zeroth.mono_exponent hrp⟩
  have hzero := hcr.eqOn_zero_of_forall_integral_inner_eq_zero hr2 hr hΩ hJc hJ2 hg.continuousOn
    (hvW.congr_ae hvg) (fun φ ↦ ?_) hO hOne hOΩ (Measure.eqOn_open_of_ae_eq (hvgO.symm.trans hvO) hO
      (hg.continuousOn.mono hOΩ) continuousOn_const)
  · filter_upwards [hvg, ae_restrict_mem Ω.isOpen.measurableSet] with z hz hzΩ
    rw [hz, hzero hzΩ]
  · -- The equation passes from `v` to `g`: the test function vanishes off `Ω`.
    rw [← h φ]
    refine integral_congr_ae ?_
    filter_upwards [ae_imp_of_ae_restrict hvg] with z hz
    by_cases hzΩ : z ∈ (Ω : Set ℂ)
    · rw [hz hzΩ]
    · have hzφ : z ∉ tsupport (φ : ℂ → V) := fun h' ↦ hzΩ (φ.tsupport_subset h')
      simp [image_eq_zero_of_notMem_tsupport hzφ, fderiv_of_notMem_tsupport ℝ hzφ]

/-- **Unique continuation for the annihilator of a real Cauchy–Riemann operator in the real
coordinates `(s, t)`.** Let `Ω ⊆ ℝ × ℝ` be open and connected, `J` a `C¹` field of complex
structures on `V` over `Ω` and `S` a locally `Lᵖ` field of endomorphisms, `p > 2`. If a locally
`L^q` field `v` with `1/p + 1/q < 1` satisfies `∫ ⟪∂_s φ + J ∂_t φ + S φ, v⟫ = 0` for every test
function `φ` on `Ω` and vanishes almost everywhere on a nonempty open subset of `Ω`, then it
vanishes almost everywhere on `Ω`. -/
theorem ae_eq_zero_of_forall_integral_inner_cauchyRiemann_eq_zero_of_ae_restrict_eq_zero
    {Ω : Opens (ℝ × ℝ)} {J S : ℝ × ℝ → V →L[ℝ] V} {p q : ℝ≥0∞} (hp : 2 < p)
    (hΩ : IsPreconnected (Ω : Set (ℝ × ℝ))) (hJ : ContDiffOn ℝ 1 J Ω)
    (hJ2 : ∀ z ∈ Ω, J z * J z = -1) (hS : MemLpLoc p Ω S) (hpq : p⁻¹ + q⁻¹ < 1)
    {v : ℝ × ℝ → V} (hv : MemLpLoc q Ω v)
    (h : ∀ φ : 𝓓(Ω, V), ∫ z, ⟪fderiv ℝ (φ : ℝ × ℝ → V) z (1, 0) +
      J z (fderiv ℝ (φ : ℝ × ℝ → V) z (0, 1)) + S z ((φ : ℝ × ℝ → V) z), v z⟫_ℝ = 0)
    {O : Set (ℝ × ℝ)} (hO : IsOpen O) (hOne : O.Nonempty) (hOΩ : O ⊆ Ω)
    (hvO : v =ᵐ[volume.restrict O] 0) : v =ᵐ[volume.restrict (Ω : Set (ℝ × ℝ))] 0 := by
  -- Instance search does not see `volume` on `ℝ × ℝ` as a product measure.
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  -- Read everything in the complex coordinate `z = s + i t`, through `e : ℂ ≃ ℝ × ℝ`.
  set e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  set Ω' : Opens ℂ := ⟨e ⁻¹' Ω, Ω.isOpen.preimage e.continuous⟩
  have hmaps : MapsTo e Ω' Ω := fun _ hz ↦ hz
  have hJ' : ContDiffOn ℝ 1 (fun z ↦ J (e z)) Ω' := hJ.comp e.contDiff.contDiffOn hmaps
  have hc₀ := IsSobolevCRCoefficients.of_contDiffOn (S := 0) hJ' continuousOn_const p
  have hc : IsSobolevCRCoefficients p Ω' (fun z ↦ J (e z)) (fderiv ℝ fun z ↦ J (e z))
      (fun z ↦ S (e z)) := ⟨hc₀.hasWeakFDerivOn, hc₀.memLpLoc_coeff, hc₀.memLpLoc_deriv,
    (e.memLpLoc_comp_right_iff volume volume).2 hS⟩
  have hΩ' : IsPreconnected (Ω' : Set ℂ) := e.toHomeomorph.isPreconnected_preimage.2 hΩ
  have hae := hc.ae_eq_zero_of_forall_integral_inner_eq_zero hp hΩ' hJ'.continuousOn
    (fun z hz ↦ hJ2 (e z) hz) hpq ((e.memLpLoc_comp_right_iff volume volume).2 hv) (fun φ ↦ ?_)
    (hO.preimage e.continuous) (hOne.preimage e.surjective) (preimage_mono hOΩ)
    (Complex.ae_restrict_preimage_equivRealProdCLM hO.measurableSet hvO)
  · -- `v ∘ e = 0` almost everywhere on `e⁻¹ Ω`, read on `ℝ × ℝ` through `e⁻¹`.
    refine (ae_restrict_iff' Ω.isOpen.measurableSet).2 ?_
    filter_upwards [Complex.measurePreserving_equivRealProdCLM_symm.quasiMeasurePreserving.ae
      ((ae_restrict_iff' Ω'.isOpen.measurableSet).1 hae)] with z hz hzΩ
    simpa [e] using hz (by simpa [Ω', e] using hzΩ)
  · -- A test function `φ` on `e⁻¹ Ω` gives the test function `φ ∘ e⁻¹` on `Ω`.
    set ψ : 𝓓(Ω, V) := e.transportTestFunction ℝ hmaps φ
    have hψ : (ψ : ℝ × ℝ → V) = (φ : ℂ → V) ∘ e.symm := funext fun y ↦ by simp [ψ]
    rw [← h ψ, ← volume_preserving_equiv_real_prod.integral_comp
      measurableEquivRealProd.measurableEmbedding, coe_measurableEquivRealProd_eq_equivRealProdCLM]
    refine integral_congr_ae (.of_forall fun z ↦ ?_)
    simp [hψ, e, e.symm.comp_right_fderiv, Complex.equivRealProdCLM_symm_apply]

end TauCeti

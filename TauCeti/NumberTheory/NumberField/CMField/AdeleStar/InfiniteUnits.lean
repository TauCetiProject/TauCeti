/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.AdeleStar.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.CM
public import TauCeti.NumberTheory.NumberField.Global.Ideles.CM
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.BaseChange
public import TauCeti.NumberTheory.NumberField.Global.HeckeCharacter.NormOne.Weight
public import TauCeti.NumberTheory.NumberField.CMType.IdeleWeight
public import TauCeti.MeasureTheory.Measure.Haar.ArchimedeanMultHaar
public import TauCeti.MeasureTheory.Constructions.Polish.Units
public import TauCeti.NumberTheory.NumberField.Global.Adeles.BorelSpace
public import TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteHaar

/-!
# The infinite ideles in the coordinates of a CM type

A CM type `Φ` of a CM field `E` identifies the completion `E_w` with `ℂ` at every infinite place
`w`, through `Φ_w`. This file reads the units of the infinite adeles `E_∞` through these
coordinates, and computes the idele norm and the base change of a character of weight `μ` at an
idele with trivial finite part in them: the norm of `x` is `∏_w |x_w|²` and the base change is
`∏_w (x_w / |x_w|)^{2 μ_w}`. Read in these coordinates, the Haar measure `d^×x_∞` on `E_∞ˣ`
(`TauCeti.GlobalNumberFields.infiniteIdeleHaar`) is the product of the multiplicative Haar
measures `d^×z` of the copies of `ℂˣ`.

## Main definitions

* `TauCeti.CMType.infiniteAdeleUnitsEquiv`: the topological group isomorphism `E_∞ˣ ≃ ∏_w ℂˣ`.

## Main results

* `TauCeti.CMType.coe_ideleNorm_ofInfiniteIdele`: the idele norm of an infinite idele.
* `TauCeti.CMType.coe_ofNormOneHom_mk_ofInfiniteIdele`: the base change of a character of weight
  `μ` at an infinite idele.
* `TauCeti.CMType.map_infiniteIdeleHaar_infiniteAdeleUnitsEquiv`: `d^×x_∞` in the coordinates of
  `Φ` is the product of the measures `d^×z`.
* `TauCeti.CMType.integral_prod_infiniteIdeleHaar`: an integral against `d^×x_∞` in the
  coordinates `Φ⁻¹(s a)`.

## References

The source, `src/Lib/SiegelWeil/Tower/LargeSideConstantTerm.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean),
integrates the cone kernel `New.Exchange.coneKernel` over `(InfinitePlace E → ℂ)ˣ`; here that
group is identified with the units of the infinite adeles.
-/

@[expose] public section
noncomputable section

open NumberField
open scoped NumberField.AdeleRing

namespace TauCeti

namespace CMType

variable {E : Type} [Field E] (Φ : CMType E)

/-- The units of `E_∞` as families of units of `ℂ`, through the embeddings `Φ_w`. -/
def infiniteAdeleUnitsEquiv : (InfiniteAdeleRing E)ˣ ≃ₜ* (InfinitePlace E → ℂˣ) :=
  (Units.mapContinuousMulEquiv
    { Φ.infiniteAdeleHomeomorphPi with
      map_mul' := fun a b ↦ funext fun w ↦ by
        change Φ.infiniteAdeleHomeomorphPi (a * b) w =
          Φ.infiniteAdeleHomeomorphPi a w * Φ.infiniteAdeleHomeomorphPi b w
        simp only [infiniteAdeleHomeomorphPi_apply, map_mul] }).trans
    ContinuousMulEquiv.piUnits

@[simp]
theorem coe_infiniteAdeleUnitsEquiv_apply (x : (InfiniteAdeleRing E)ˣ) (w : InfinitePlace E) :
    (Φ.infiniteAdeleUnitsEquiv x w : ℂ) = Φ.infiniteAdeleToComplex w x := by
  change Φ.infiniteAdeleHomeomorphPi x w = _
  rw [infiniteAdeleHomeomorphPi_apply]

section Values

open GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

/-- The idele norm of an infinite idele `x` of a CM field is `∏_w |Φ_w(x_w)|²`. -/
theorem coe_ideleNorm_ofInfiniteIdele (x : (InfiniteAdeleRing E)ˣ) :
    ((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E x) : NNReal) : ℝ) =
      ∏ w, ‖Φ.infiniteAdeleToComplex w x‖ ^ 2 := by
  have hfin (v : IsDedekindDomain.HeightOneSpectrum (𝓞 E)) :
      ‖(v.ideleFiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E x) : v.adicCompletion E)‖ = 1 := by
    rw [IsDedekindDomain.HeightOneSpectrum.coe_ideleFiniteCoord, IdeleGroup.coe_ofInfiniteIdele]
    simp
  rw [coe_ideleNorm]
  simp only [hfin, finprod_one, mul_one, InfinitePlace.completionNormalizedAbsValue_apply,
    IsTotallyComplex.mult_eq, InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele,
    infiniteAdeleToComplex_apply, norm_completionEmbedding]

/-- **The base change of a character of weight `μ` at an infinite idele**: for `ν` of weight `μ`
and any tame part, trivial on the principal norm-one ideles, the base change `ν(x / conj x)` at an
idele `x` with trivial finite part is `∏_w (Φ_w(x_w) / |Φ_w(x_w)|)^{2 μ_w}`. -/
theorem coe_ofNormOneHom_mk_ofInfiniteIdele {μ : InfinitePlace E → ℤ}
    {Q : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.HasWeightTamePart μ ψ ν)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    (x : (InfiniteAdeleRing E)ˣ) :
    ((GlobalNumberFields.HeckeCharacter.ofNormOneHom
        (GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter ν hprin)
        (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)) : ℂˣ) : ℂ) =
      ∏ w, (Φ.infiniteAdeleToComplex w x / ‖Φ.infiniteAdeleToComplex w x‖) ^ (2 * μ w) := by
  have hdiv : (GlobalNumberFields.ideleDivConj (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)).val =
      IdeleGroup.ofInfiniteIdele (𝓞 E) E (x / star x) := by
    rw [GlobalNumberFields.coe_ideleDivConj_apply, ← ofInfiniteIdele_star, ← map_div]
  rw [GlobalNumberFields.HeckeCharacter.ofNormOneHom_apply_mk,
    GlobalNumberFields.HeckeCharacter.coe_circleNormOneAutomorphicCharacter_apply,
    h.apply_of_toFiniteIdele_eq_one _ (by rw [hdiv, IdeleGroup.toFiniteIdele_ofInfiniteIdele]),
    coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hc := InfinitePlace.extensionEmbedding_ideleInfiniteCoord_ideleDivConj w
    (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)
  rw [zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, infiniteAdeleToComplex_apply]
  congr 1
  simp only [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele] at hc ⊢
  rw [Φ.completionEmbedding_def]
  split_ifs
  · exact hc
  · rw [RingHom.comp_apply, RingHom.comp_apply, hc, map_pow, map_div₀, Complex.conj_ofReal,
      RCLike.norm_conj]

end Values

section Measure

open MeasureTheory GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

omit [IsCMField E] in
/-- The units of `ℂ` in the annulus `1 ≤ |z| ≤ e` have `d^×z` mass `4π`. -/
theorem complexUnitsMultHaar_setOf_norm_mem_Icc_one_exp_one :
    complexUnitsMultHaar {z : ℂˣ | ‖(z : ℂ)‖ ∈ Set.Icc 1 (Real.exp 1)} =
      ENNReal.ofReal (4 * Real.pi) := by
  rw [← complexMultHaar_setOf_norm_mem_Icc_one_exp_one, ← map_val_complexUnitsMultHaar]
  exact (Measure.map_apply Units.continuous_val.measurable
    (measurableSet_Icc.preimage continuous_norm.measurable)).symm

/-- The units of `E_∞` with `1 ≤ |Φ_w(x_w)| ≤ e` at every infinite place are the units of the unit
box of the mixed space. -/
theorem infiniteAdeleUnitsEquiv_preimage_box :
    Φ.infiniteAdeleUnitsEquiv ⁻¹'
        Set.univ.pi (fun _ ↦ {z : ℂˣ | ‖(z : ℂ)‖ ∈ Set.Icc 1 (Real.exp 1)}) =
      (fun x : (InfiniteAdeleRing E)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace E x) ⁻¹'
        (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
          Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)}) := by
  have hn (x : (InfiniteAdeleRing E)ˣ) (w : InfinitePlace E) :
      ‖Φ.infiniteAdeleToComplex w x‖ =
        ‖InfinitePlace.Completion.extensionEmbedding w ((x : InfiniteAdeleRing E) w)‖ := by
    rw [infiniteAdeleToComplex_apply, Φ.norm_completionEmbedding,
      (InfinitePlace.Completion.isometry_extensionEmbedding w).norm_map_of_map_zero (map_zero _)]
  ext x
  simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, Set.mem_prod,
    InfiniteAdeleRing.ringEquiv_mixedSpace_apply, coe_infiniteAdeleUnitsEquiv_apply, hn]
  exact ⟨fun h ↦ ⟨fun v ↦ (InfinitePlace.not_isReal_iff_isComplex.2
    (IsTotallyComplex.isComplex v.val) v.prop).elim, fun v ↦ h v⟩,
    fun h w ↦ h.2 ⟨w, IsTotallyComplex.isComplex w⟩⟩

/-- **`d^×x_∞` in the coordinates of a CM type.** Carried to `∏_w ℂˣ` through the embeddings
`Φ_w`, the Haar measure `d^×x_∞` on `E_∞ˣ` is the product of the multiplicative Haar measures
`d^×z` of the copies of `ℂˣ`: both are Haar measures, and both give the box
`1 ≤ |z_w| ≤ e` the mass `(4π)^{#w}`. -/
theorem map_infiniteIdeleHaar_infiniteAdeleUnitsEquiv :
    (infiniteIdeleHaar E).map Φ.infiniteAdeleUnitsEquiv =
      Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar := by
  have : ((infiniteIdeleHaar E).map Φ.infiniteAdeleUnitsEquiv).IsHaarMeasure :=
    ContinuousMulEquiv.isHaarMeasure_map _ _
  set B := Set.univ.pi fun _ : InfinitePlace E ↦ {z : ℂˣ | ‖(z : ℂ)‖ ∈ Set.Icc 1 (Real.exp 1)}
  have hB : MeasurableSet B := MeasurableSet.univ_pi fun _ ↦
    measurableSet_Icc.preimage (continuous_norm.comp Units.continuous_val).measurable
  set a := ENNReal.ofReal (4 * Real.pi) ^ InfinitePlace.nrComplexPlaces E
  have hπ : (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar) B = a := by
    rw [Measure.pi_pi, complexUnitsMultHaar_setOf_norm_mem_Icc_one_exp_one, Finset.prod_const,
      Finset.card_univ, InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
      IsTotallyComplex.nrRealPlaces_eq_zero, zero_add]
  have hρ : (infiniteIdeleHaar E).map Φ.infiniteAdeleUnitsEquiv B = a := by
    rw [Measure.map_apply (map_continuous Φ.infiniteAdeleUnitsEquiv).measurable hB,
      infiniteAdeleUnitsEquiv_preimage_box, infiniteIdeleHaar_box_one_exp_one]
  have ha : a ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have ha' : a ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have h := Measure.isMulLeftInvariant_eq_smul ((infiniteIdeleHaar E).map Φ.infiniteAdeleUnitsEquiv)
    (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar)
  have hc : (Measure.haarScalarFactor ((infiniteIdeleHaar E).map Φ.infiniteAdeleUnitsEquiv)
      (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar) : ENNReal) = 1 := by
    have h1 := congrArg (fun m : Measure _ ↦ m B) h
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul, hπ, hρ] at h1
    calc _ = _ * (a / a) := by rw [ENNReal.div_self ha ha', mul_one]
      _ = a / a := by rw [← mul_div_assoc, ← h1]
      _ = 1 := ENNReal.div_self ha ha'
  rw [h, ENNReal.coe_eq_one.1 hc, one_smul]

/-- Pushing the product of the measures `d^×z` back to `E_∞ˣ` gives `d^×x_∞`. -/
theorem map_pi_infiniteAdeleUnitsEquiv_symm :
    (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar).map
        Φ.infiniteAdeleUnitsEquiv.symm = infiniteIdeleHaar E := by
  rw [← Φ.map_infiniteIdeleHaar_infiniteAdeleUnitsEquiv,
    Measure.map_map (map_continuous Φ.infiniteAdeleUnitsEquiv.symm).measurable
      (map_continuous Φ.infiniteAdeleUnitsEquiv).measurable]
  simp

/-- For every `s`, the map `a ↦ Φ⁻¹(s a)` carries the product of the measures `d^×z` to
`d^×x_∞`. -/
theorem measurePreserving_infiniteAdeleUnitsEquiv_symm_mul (s : InfinitePlace E → ℂˣ) :
    MeasurePreserving (fun a ↦ Φ.infiniteAdeleUnitsEquiv.symm (s * a))
      (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar) (infiniteIdeleHaar E) :=
  (MeasurePreserving.mk (map_continuous Φ.infiniteAdeleUnitsEquiv.symm).measurable
    Φ.map_pi_infiniteAdeleUnitsEquiv_symm).comp (measurePreserving_mul_left _ s)

omit [IsCMField E] in
theorem measurableEmbedding_infiniteAdeleUnitsEquiv_symm_mul (s : InfinitePlace E → ℂˣ) :
    MeasurableEmbedding fun a ↦ Φ.infiniteAdeleUnitsEquiv.symm (s * a) :=
  (Φ.infiniteAdeleUnitsEquiv.symm.toHomeomorph.toMeasurableEquiv.measurableEmbedding).comp
    (MeasurableEquiv.mulLeft s).measurableEmbedding

variable {X Y G : Type*} [MeasurableSpace X] [MeasurableSpace Y] [NormedAddCommGroup G]
  [NormedSpace ℝ G] (m : Measure X) (κ : Measure Y) [SFinite m] [SFinite κ]

theorem measurePreserving_prodMap_infiniteAdeleUnitsEquiv_symm_mul (s : InfinitePlace E → ℂˣ) :
    MeasurePreserving
      (Prod.map id (Prod.map id fun a ↦ Φ.infiniteAdeleUnitsEquiv.symm (s * a)))
      (m.prod (κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar)))
      (m.prod (κ.prod (infiniteIdeleHaar E))) :=
  (MeasurePreserving.id m).prod
    ((MeasurePreserving.id κ).prod (Φ.measurePreserving_infiniteAdeleUnitsEquiv_symm_mul s))

omit [IsCMField E] [SFinite m] [SFinite κ] in
theorem measurableEmbedding_prodMap_infiniteAdeleUnitsEquiv_symm_mul (s : InfinitePlace E → ℂˣ) :
    MeasurableEmbedding
      (Prod.map (id : X → X) (Prod.map (id : Y → Y) fun a ↦
        Φ.infiniteAdeleUnitsEquiv.symm (s * a))) :=
  MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.id.prodMap (Φ.measurableEmbedding_infiniteAdeleUnitsEquiv_symm_mul s))

/-- An integral against `d^×x_∞` in the last factor, in the coordinates `Φ⁻¹(s a)`. -/
theorem integral_prod_infiniteIdeleHaar (s : InfinitePlace E → ℂˣ)
    (f : X × Y × (InfiniteAdeleRing E)ˣ → G) :
    ∫ q, f q ∂m.prod (κ.prod (infiniteIdeleHaar E)) =
      ∫ q, f (q.1, q.2.1, Φ.infiniteAdeleUnitsEquiv.symm (s * q.2.2))
        ∂m.prod (κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar)) :=
  ((Φ.measurePreserving_prodMap_infiniteAdeleUnitsEquiv_symm_mul m κ s).integral_comp
    (Φ.measurableEmbedding_prodMap_infiniteAdeleUnitsEquiv_symm_mul s) f).symm

omit [NormedSpace ℝ G] in
/-- Integrability against `d^×x_∞` in the last factor, in the coordinates `Φ⁻¹(s a)`. -/
theorem integrable_prod_infiniteIdeleHaar_iff (s : InfinitePlace E → ℂˣ)
    {f : X × Y × (InfiniteAdeleRing E)ˣ → G} :
    Integrable f (m.prod (κ.prod (infiniteIdeleHaar E))) ↔
      Integrable (fun q ↦ f (q.1, q.2.1, Φ.infiniteAdeleUnitsEquiv.symm (s * q.2.2)))
        (m.prod (κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar))) :=
  ((Φ.measurePreserving_prodMap_infiniteAdeleUnitsEquiv_symm_mul m κ s).integrable_comp_emb
    (Φ.measurableEmbedding_prodMap_infiniteAdeleUnitsEquiv_symm_mul s)).symm

end Measure

end CMType

end TauCeti

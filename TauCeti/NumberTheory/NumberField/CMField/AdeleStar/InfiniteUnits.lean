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

/-!
# The infinite ideles in the coordinates of a CM type

A CM type `Φ` of a CM field `E` identifies the completion `E_w` with `ℂ` at every infinite place
`w`, through `Φ_w`. This file reads the infinite adeles `E_∞` and their units through these
coordinates, and computes the idele norm and the base change of a character of weight `μ` at an
idele with trivial finite part in them: the norm of `x` is `∏_w |x_w|²` and the base change is
`∏_w (x_w / |x_w|)^{2 μ_w}`. The Haar measure `infiniteUnitsHaar` on `E_∞ˣ` is the product of the
multiplicative Haar measures `d^×z` of the copies of `ℂˣ`, carried over through `Φ`.

## Main definitions

* `TauCeti.CMType.infiniteAdeleRingEquivPi`: the ring isomorphism `E_∞ ≃ ∏_w ℂ`.
* `TauCeti.CMType.infiniteAdeleUnitsEquiv`: the topological group isomorphism `E_∞ˣ ≃ ∏_w ℂˣ`.
* `TauCeti.CMType.infiniteUnitsHaar`: the Haar measure on `E_∞ˣ` carried over from `∏_w ℂˣ`.

## Main results

* `TauCeti.CMType.coe_ideleNorm_ofInfiniteIdele`: the idele norm of an infinite idele.
* `TauCeti.CMType.fun_mul_ofNormOneHom_mk_ofInfiniteIdele_mul_cpow`: the integrand of a Tate
  integral at the infinite ideles, for a character of weight `μ`, in the coordinates of `Φ`.
* `TauCeti.CMType.integral_prod_infiniteUnitsHaar`: an integral against `infiniteUnitsHaar` in
  the coordinates `Φ⁻¹(s a)`.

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

/-- The ring isomorphism `E_∞ ≃ ∏_w ℂ` reading the component at `w` through `Φ_w`. -/
def infiniteAdeleRingEquivPi : InfiniteAdeleRing E ≃+* (InfinitePlace E → ℂ) :=
  RingEquiv.piCongrRight fun w ↦ Φ.completionRingEquiv w

@[simp]
theorem infiniteAdeleRingEquivPi_apply (a : InfiniteAdeleRing E) (w : InfinitePlace E) :
    Φ.infiniteAdeleRingEquivPi a w = Φ.infiniteAdeleToComplex w a := by
  rw [infiniteAdeleRingEquivPi, RingEquiv.piCongrRight_apply, infiniteAdeleToComplex_apply]
  exact Φ.completionRingEquiv_apply w (a w)

theorem infiniteAdeleRingEquivPi_symm_eq :
    ⇑Φ.infiniteAdeleRingEquivPi.symm = Φ.infiniteAdeleHomeomorphPi.symm := by
  funext z
  apply Φ.infiniteAdeleHomeomorphPi.injective
  rw [Homeomorph.apply_symm_apply]
  funext w
  rw [infiniteAdeleHomeomorphPi_apply, ← infiniteAdeleRingEquivPi_apply, RingEquiv.apply_symm_apply]

theorem continuous_infiniteAdeleRingEquivPi_symm : Continuous Φ.infiniteAdeleRingEquivPi.symm := by
  rw [infiniteAdeleRingEquivPi_symm_eq]
  exact Φ.infiniteAdeleHomeomorphPi.symm.continuous

/-- The units of `E_∞` as families of units of `ℂ`, through the embeddings `Φ_w`. -/
def infiniteAdeleUnitsEquiv : (InfiniteAdeleRing E)ˣ ≃ₜ* (InfinitePlace E → ℂˣ) where
  toMulEquiv := (Units.mapEquiv Φ.infiniteAdeleRingEquivPi.toMulEquiv).trans MulEquiv.piUnits
  continuous_toFun := by
    refine continuous_pi fun w ↦ Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact ((Φ.continuous_infiniteAdeleToComplex w).comp Units.continuous_val).congr fun x ↦ by
        simp [MulEquiv.piUnits]
    · exact ((Φ.continuous_infiniteAdeleToComplex w).comp Units.continuous_coe_inv).congr
        fun x ↦ by simp [MulEquiv.piUnits]
  continuous_invFun := by
    refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · exact (Φ.continuous_infiniteAdeleRingEquivPi_symm.comp
        (continuous_pi fun w ↦ Units.continuous_val.comp (continuous_apply w))).congr fun y ↦ by
          simp [MulEquiv.piUnits]
    · exact (Φ.continuous_infiniteAdeleRingEquivPi_symm.comp
        (continuous_pi fun w ↦ Units.continuous_coe_inv.comp (continuous_apply w))).congr
          fun _ ↦ rfl

@[simp]
theorem coe_infiniteAdeleUnitsEquiv_apply (x : (InfiniteAdeleRing E)ˣ) (w : InfinitePlace E) :
    (Φ.infiniteAdeleUnitsEquiv x w : ℂ) = Φ.infiniteAdeleToComplex w x := by
  simp [infiniteAdeleUnitsEquiv, MulEquiv.piUnits]

section Values

open GlobalNumberFields

variable {E : Type} [Field E] [NumberField E] [IsCMField E] (Φ : CMType E)

omit [IsCMField E] in
/-- The component at `w` of the idele with infinite part `x` and finite part `1` is `x_w`. -/
theorem coe_ideleInfiniteCoord_ofInfiniteIdele (x : (InfiniteAdeleRing E)ˣ) (w : InfinitePlace E) :
    (w.ideleInfiniteCoord (IdeleGroup.ofInfiniteIdele (𝓞 E) E x) : w.Completion) =
      (x : InfiniteAdeleRing E) w := by
  rw [InfinitePlace.coe_ideleInfiniteCoord, IdeleGroup.coe_ofInfiniteIdele]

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
    IsTotallyComplex.mult_eq, coe_ideleInfiniteCoord_ofInfiniteIdele, infiniteAdeleToComplex_apply,
    norm_completionEmbedding]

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
  have hint : IdeleGroup.toFiniteIdele (𝓞 E) E
      (GlobalNumberFields.ideleDivConj (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)).val ∈
        IsDedekindDomain.FiniteAdeleRing.integralUnits (𝓞 E) E := by
    rw [hdiv, IdeleGroup.toFiniteIdele_ofInfiniteIdele]
    exact one_mem _
  have hone : (⟨_, hint⟩ : IsDedekindDomain.FiniteAdeleRing.integralUnits (𝓞 E) E) = 1 :=
    Subtype.ext (by simp only [hdiv, IdeleGroup.toFiniteIdele_ofInfiniteIdele, OneMemClass.coe_one])
  rw [GlobalNumberFields.HeckeCharacter.ofNormOneHom_apply_mk,
    GlobalNumberFields.HeckeCharacter.coe_circleNormOneAutomorphicCharacter_apply, h.apply _ hint,
    hone]
  simp only [map_one, Finset.prod_const_one, mul_one, coe_normOneWeightCharacter_apply]
  refine Finset.prod_congr rfl fun w _ ↦ ?_
  have hc := InfinitePlace.extensionEmbedding_ideleInfiniteCoord_ideleDivConj w
    (IdeleGroup.ofInfiniteIdele (𝓞 E) E x)
  rw [coe_ideleInfiniteCoord_ofInfiniteIdele] at hc
  rw [zpow_mul, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, infiniteAdeleToComplex_apply]
  congr 1
  rw [Φ.completionEmbedding_def]
  split_ifs
  · exact hc
  · rw [RingHom.comp_apply, RingHom.comp_apply, hc, map_pow, map_div₀, Complex.conj_ofReal,
      RCLike.norm_conj]


/-- The integrand of a Tate integral at infinite ideles: for `ν` of weight `μ`, the base change of
`ν` times the `σ`-th power of the idele norm at `x` is `∏_w (x_w / |x_w|)^{2 μ_w} (∏_w |x_w|²)^σ`,
in the coordinates `x_w = Φ_w(x)`. -/
theorem fun_mul_ofNormOneHom_mk_ofInfiniteIdele_mul_cpow {μ : InfinitePlace E → ℤ}
    {Q : Finset (IsDedekindDomain.HeightOneSpectrum (𝓞 E))}
    {ψ : (v : Q) → (IsLocalRing.ResidueField (v.val.adicCompletionIntegers E))ˣ →* Circle}
    {ν : normOneIdeles (maximalRealSubfield E) E →ₜ* Circle} (h : Φ.HasWeightTamePart μ ψ ν)
    (hprin : ∀ x : normOneIdeles (maximalRealSubfield E) E,
      x.val ∈ IdeleGroup.principalSubgroup (𝓞 E) E → ν x = 1)
    {α β : Type*} (Z : α × β × (InfiniteAdeleRing E)ˣ → ℂ) (σ : ℂ) :
    (fun q ↦ Z q * ((GlobalNumberFields.HeckeCharacter.ofNormOneHom
        (GlobalNumberFields.HeckeCharacter.circleNormOneAutomorphicCharacter ν hprin)
        (QuotientGroup.mk (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2)) : ℂˣ) : ℂ) *
      (((ideleNorm (IdeleGroup.ofInfiniteIdele (𝓞 E) E q.2.2) : NNReal) : ℝ) : ℂ) ^ σ) =
    fun q ↦ Z q *
      (∏ w, (Φ.infiniteAdeleToComplex w q.2.2 / ‖Φ.infiniteAdeleToComplex w q.2.2‖) ^
        (2 * μ w)) *
      (((∏ w, ‖Φ.infiniteAdeleToComplex w q.2.2‖ ^ 2 : ℝ) : ℂ) ^ σ) := by
  funext q
  rw [Φ.coe_ofNormOneHom_mk_ofInfiniteIdele h hprin, Φ.coe_ideleNorm_ofInfiniteIdele]

end Values

section Measure

open MeasureTheory

variable {E : Type} [Field E] [NumberField E] (Φ : CMType E)

/-- The Haar measure on the units of `E_∞` carried over from the product of the multiplicative Haar
measures `d^×z` on the copies of `ℂˣ`, through the embeddings `Φ_w`. -/
def infiniteUnitsHaar : Measure (InfiniteAdeleRing E)ˣ :=
  (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar).map Φ.infiniteAdeleUnitsEquiv.symm

instance : Φ.infiniteUnitsHaar.IsHaarMeasure :=
  ContinuousMulEquiv.isHaarMeasure_map _ _

instance : SigmaFinite Φ.infiniteUnitsHaar := by
  rw [infiniteUnitsHaar]
  exact MeasurableEquiv.sigmaFinite_map
    Φ.infiniteAdeleUnitsEquiv.symm.toHomeomorph.toMeasurableEquiv

/-- For every `s`, the map `a ↦ Φ⁻¹(s a)` carries the product Haar measure to
`infiniteUnitsHaar`. -/
theorem measurePreserving_infiniteAdeleUnitsEquiv_symm_mul (s : InfinitePlace E → ℂˣ) :
    MeasurePreserving (fun a ↦ Φ.infiniteAdeleUnitsEquiv.symm (s * a))
      (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar) Φ.infiniteUnitsHaar :=
  (Φ.infiniteAdeleUnitsEquiv.symm.toHomeomorph.toMeasurableEquiv.measurable.measurePreserving
    _).comp (measurePreserving_mul_left _ s)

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
      (m.prod (κ.prod Φ.infiniteUnitsHaar)) :=
  (MeasurePreserving.id m).prod
    ((MeasurePreserving.id κ).prod (Φ.measurePreserving_infiniteAdeleUnitsEquiv_symm_mul s))

theorem measurableEmbedding_prodMap_infiniteAdeleUnitsEquiv_symm_mul (s : InfinitePlace E → ℂˣ) :
    MeasurableEmbedding
      (Prod.map (id : X → X) (Prod.map (id : Y → Y) fun a ↦
        Φ.infiniteAdeleUnitsEquiv.symm (s * a))) :=
  MeasurableEmbedding.id.prodMap
    (MeasurableEmbedding.id.prodMap (Φ.measurableEmbedding_infiniteAdeleUnitsEquiv_symm_mul s))

/-- An integral against `infiniteUnitsHaar` in the last factor, in the coordinates `Φ⁻¹(s a)`. -/
theorem integral_prod_infiniteUnitsHaar (s : InfinitePlace E → ℂˣ)
    (f : X × Y × (InfiniteAdeleRing E)ˣ → G) :
    ∫ q, f q ∂m.prod (κ.prod Φ.infiniteUnitsHaar) =
      ∫ q, f (q.1, q.2.1, Φ.infiniteAdeleUnitsEquiv.symm (s * q.2.2))
        ∂m.prod (κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar)) :=
  ((Φ.measurePreserving_prodMap_infiniteAdeleUnitsEquiv_symm_mul m κ s).integral_comp
    (Φ.measurableEmbedding_prodMap_infiniteAdeleUnitsEquiv_symm_mul s) f).symm

omit [NormedSpace ℝ G] in
/-- Integrability against `infiniteUnitsHaar` in the last factor, in the coordinates
`Φ⁻¹(s a)`. -/
theorem integrable_prod_infiniteUnitsHaar_iff (s : InfinitePlace E → ℂˣ)
    {f : X × Y × (InfiniteAdeleRing E)ˣ → G} :
    Integrable f (m.prod (κ.prod Φ.infiniteUnitsHaar)) ↔
      Integrable (fun q ↦ f (q.1, q.2.1, Φ.infiniteAdeleUnitsEquiv.symm (s * q.2.2)))
        (m.prod (κ.prod (Measure.pi fun _ : InfinitePlace E ↦ complexUnitsMultHaar))) :=
  ((Φ.measurePreserving_prodMap_infiniteAdeleUnitsEquiv_symm_mul m κ s).integrable_comp_emb
    (Φ.measurableEmbedding_prodMap_infiniteAdeleUnitsEquiv_symm_mul s)).symm

end Measure

end CMType

end TauCeti

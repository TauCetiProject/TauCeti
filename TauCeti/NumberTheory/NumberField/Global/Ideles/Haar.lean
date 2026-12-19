/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.Discrete
public import TauCeti.NumberTheory.NumberField.Global.Adeles.NormalizedHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Congruence
public import TauCeti.NumberTheory.NumberField.Global.Ideles.InfiniteHaar
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.Haar.FormMeasure

/-!
# The normalized Haar measure on the ideles

For a number field `K`, the normalized Haar measure `d^×x` on the idele group `𝔸_K^×` is the
product of the archimedean factor `d^×x_∞` on the infinite ideles `K_∞ˣ`
(`TauCeti.GlobalNumberFields.infiniteIdeleHaar`: `dx / |x|` at the real places and
`2 dx dy / (x² + y²)` at the complex places) and the Haar measure `d^×x_f` on the finite ideles
`𝔸_{K,f}ˣ` giving the everywhere-integral finite ideles `Ôˣ = ∏_v 𝒪_vˣ` mass one, carried to
`𝔸_K^×` by the isomorphism of topological groups `𝔸_K^× ≃ K_∞ˣ × 𝔸_{K,f}ˣ`
(`ContinuousMulEquiv.prodUnits`). By
`IsDedekindDomain.FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar`, `d^×x_f` is
the restricted product of the local Haar measures `d^×x_v` on `K_vˣ` with `d^×x_v(𝒪_vˣ) = 1`, so
`d^×x` is the product of `d^×x_∞` and the restricted product of these normalized local measures.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleHaar K`: the Haar measure `d^×x` on `𝔸_K^×`.

## Main results

* `TauCeti.GlobalNumberFields.isHaarMeasure_ideleHaar`: `d^×x` is a Haar measure.
* `TauCeti.GlobalNumberFields.map_ideleHaar`: carried to `K_∞ˣ × 𝔸_{K,f}ˣ`, `d^×x` is the product
  measure of `d^×x_∞` and `d^×x_f`.
* `TauCeti.GlobalNumberFields.ideleHaar_eq_map_prod_restrictedHaar`: its finite factor is the
  restricted product of local Haar measures `d^×x_v` with `d^×x_v(𝒪_vˣ) = 1`.
* `TauCeti.GlobalNumberFields.ideleHaar_preimage_prod`: the ideles with infinite part in `s` and
  finite part in `t` have mass `d^×x_∞(s) · d^×x_f(t)`.
* `TauCeti.GlobalNumberFields.ideleHaar_eq_map_prod_restrictedHaar_unitsFormMeasure` and
  `TauCeti.GlobalNumberFields.ideleHaar_preimage_prod_box`: the finite factors are the form
  measures `|dx/x|` corrected by `(1 - (N v)⁻¹)⁻¹`, where `N v` is the residue cardinality.
  On boxes prescribing `𝒪_vˣ` outside a finite set, all but finitely many corrected masses are one.
* `TauCeti.GlobalNumberFields.ideleHaar_preimage_prod_integralUnits`: `d^×x` of `Ôˣ` times a set
  `s` of infinite ideles is `d^×x_∞(s)`; in the mixed space, it is the `TauCeti.mixedMultHaar`
  mass of the box (`ideleHaar_preimage_mixedSpace_prod_integralUnits`).
* `TauCeti.GlobalNumberFields.ideleHaar_box_one_exp_one`: `Ôˣ` times the box with `[1, e]` at the
  real places and `1 ≤ |z| ≤ e` at the complex places has mass `(4π) ^ r₂`.
* `TauCeti.GlobalNumberFields.coe_ideleNorm_prodUnits_symm`: on `(x_∞, x_f)`, the idele norm splits
  as `mixedEmbedding.norm x_∞ * distribHaarChar 𝔸ᶠ[K] x_f`.
* `TauCeti.GlobalNumberFields.measureReal_integralUnits_inter_finiteIdeleCongruenceNbhd_ne_zero`:
  the intersection of `Ôˣ` with any finite-idele congruence neighbourhood
  `finiteIdeleCongruenceNbhd d` has nonzero finite-idele Haar measure.
* `TauCeti.GlobalNumberFields.integrable_and_integral_mul_right_cutoffMeasure`: right translation
  invariance of integrability and integrals of principal-idele-invariant functions against the
  cutoff measure of `ideleHaar K`.
-/
public section

noncomputable section

open MeasureTheory Measure NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
  IsDedekindDomain

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K]

/-- **The normalized Haar measure `d^×x` on the ideles**: the product of the archimedean factor
`d^×x_∞` and the Haar measure on the finite ideles giving `Ôˣ = ∏_v 𝒪_vˣ` mass one, through
`𝔸_K^× ≃ K_∞ˣ × 𝔸_{K,f}ˣ`. -/
def ideleHaar : Measure (IdeleGroup (𝓞 K) K) :=
  ((infiniteIdeleHaar K).prod
    (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K))).map
    (ContinuousMulEquiv.prodUnits _ _).symm

theorem ideleHaar_def : ideleHaar K =
    ((infiniteIdeleHaar K).prod
      (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K))).map
      (ContinuousMulEquiv.prodUnits _ _).symm :=
  (rfl)

instance isHaarMeasure_ideleHaar : (ideleHaar K).IsHaarMeasure := by
  rw [ideleHaar_def]
  exact ContinuousMulEquiv.isHaarMeasure_map _ _

/-- **`d^×x` is a product measure.** Carried to `K_∞ˣ × 𝔸_{K,f}ˣ`, `d^×x` is the product of
`d^×x_∞` and the Haar measure `d^×x_f` giving `Ôˣ` mass one. -/
theorem map_ideleHaar :
    (ideleHaar K).map (ContinuousMulEquiv.prodUnits _ _) =
      (infiniteIdeleHaar K).prod
        (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K)) := by
  rw [ideleHaar_def, map_map (map_continuous _).measurable (map_continuous _).measurable,
    ContinuousMulEquiv.self_comp_symm, map_id]

open RestrictedProduct in
/-- **The finite factor of `d^×x` is a restricted product.** For local Haar measures `μ v` on
`K_vˣ` with `μ v (𝒪_vˣ) = 1` at every finite place, `d^×x` is the product of `d^×x_∞` and the
restricted product of the `μ v`, carried to `𝔸_K^×` by `𝔸_K^× ≃ K_∞ˣ × Πʳ_v [K_vˣ, 𝒪_vˣ]`. -/
theorem ideleHaar_eq_map_prod_restrictedHaar
    [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
    [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)]
    (μ : ∀ v : HeightOneSpectrum (𝓞 K), Measure (v.adicCompletion K)ˣ) [∀ v, (μ v).IsHaarMeasure]
    (hμ : ∀ v, μ v (Submonoid.ofClass (v.adicCompletionIntegers K)).units = 1) :
    ideleHaar K = ((infiniteIdeleHaar K).prod
      ((restrictedHaar (fun v : HeightOneSpectrum (𝓞 K) ↦
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units) μ (.of_forall hμ)).map
          (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm)).map
      (ContinuousMulEquiv.prodUnits _ _).symm := by
  rw [ideleHaar_def, FiniteAdeleRing.haarMeasure_integralUnits_eq_map_restrictedHaar _ K μ hμ]

variable {K}

/-- **`d^×x` of a product set.** The ideles whose infinite part lies in `s` and whose finite part
lies in `t` have mass `d^×x_∞(s) · d^×x_f(t)`. -/
theorem ideleHaar_preimage_prod (s : Set (InfiniteAdeleRing K)ˣ)
    (t : Set (FiniteAdeleRing (𝓞 K) K)ˣ) :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹' s ×ˢ t) =
      infiniteIdeleHaar K s *
        haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K) t := by
  rw [← prod_prod, ← map_ideleHaar]
  exact ((ContinuousMulEquiv.prodUnits _ _).toHomeomorph.measurableEmbedding.map_apply _ _).symm

section FormMeasure

open scoped ENNReal

variable [∀ v : HeightOneSpectrum (𝓞 K), MeasurableSpace (v.adicCompletion K)]
  [∀ v : HeightOneSpectrum (𝓞 K), BorelSpace (v.adicCompletion K)]

variable (K) in
/-- The normalized idele measure is the product of its archimedean part and the restricted
product of the local form measures `|dx/x|` with convergence factors `(1 - (N v)⁻¹)⁻¹`.
Here `dx` gives `𝒪_v` mass one and `N v` is the residue cardinality. -/
theorem ideleHaar_eq_map_prod_restrictedHaar_unitsFormMeasure :
    ideleHaar K = ((infiniteIdeleHaar K).prod
      ((restrictedHaar (fun v : HeightOneSpectrum (𝓞 K) ↦
        (Submonoid.ofClass (v.adicCompletionIntegers K)).units)
        (fun v ↦ (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ •
          unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)))
        (hμ := fun v ↦ by
          rw [← v.unitsHaar_adicCompletion_eq_smul_unitsFormMeasure]
          infer_instance)
        ((FiniteAdeleRing.eventually_smul_unitsFormMeasure_eq_one_iff _ K _).mpr
          (.of_forall fun _ ↦ rfl))).map
          (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K).symm)).map
      (ContinuousMulEquiv.prodUnits _ _).symm := by
  simpa only [← HeightOneSpectrum.unitsHaar_adicCompletion_eq_smul_unitsFormMeasure] using
    ideleHaar_eq_map_prod_restrictedHaar K (fun v ↦ unitsHaar (v.adicCompletion K))
      (fun v ↦ v.unitsHaar_units_adicCompletionIntegers)

/-- For a box with `C v = 𝒪_vˣ` outside a finite set, the normalized idele measure is the
archimedean mass times the product of the corrected local form masses. The cofinite condition
makes all but finitely many corrected factors equal to one. -/
theorem ideleHaar_preimage_prod_box (s : Set (InfiniteAdeleRing K)ˣ)
    {C : ∀ v : HeightOneSpectrum (𝓞 K), Set (v.adicCompletion K)ˣ}
    (hC : ∀ᶠ v in Filter.cofinite, C v = (Submonoid.ofClass (v.adicCompletionIntegers K)).units) :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹' s ×ˢ
        (FiniteAdeleRing.unitsContinuousMulEquiv (𝓞 K) K ⁻¹' RestrictedProduct.box C)) =
      infiniteIdeleHaar K s * ∏ᶠ v, (1 - (Ideal.absNorm v.asIdeal : ℝ≥0∞)⁻¹)⁻¹ *
        unitsFormMeasure (v.adicCompletion K) (localAddHaar (v.adicCompletion K)) (C v) := by
  rw [ideleHaar_preimage_prod,
    FiniteAdeleRing.haarMeasure_preimage_box_eq_finprod_unitsFormMeasure _ K hC]

end FormMeasure

/-- **`d^×x` of `Ôˣ` times a set of infinite ideles.** The ideles with infinite part in `s` and
every finite component in `𝒪_vˣ` have mass `d^×x_∞(s)`. -/
theorem ideleHaar_preimage_prod_integralUnits (s : Set (InfiniteAdeleRing K)ˣ) :
    ideleHaar K
        (ContinuousMulEquiv.prodUnits _ _ ⁻¹' s ×ˢ (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      infiniteIdeleHaar K s := by
  rw [ideleHaar_preimage_prod, ← FiniteAdeleRing.coe_integralUnitsPositiveCompacts,
    haarMeasure_self, mul_one]

open scoped Classical in
/-- **`d^×x` of `Ôˣ` times a box at infinity.** For a measurable set `s` of the mixed space
`ℝ^{r₁} × ℂ^{r₂}`, the ideles whose infinite part lies in `s` and whose finite components are
all units `𝒪_vˣ` have mass `TauCeti.mixedMultHaar K s`, the archimedean volume of `s`. -/
theorem ideleHaar_preimage_mixedSpace_prod_integralUnits {s : Set (mixedSpace K)}
    (hs : MeasurableSet s) :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹' s) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      mixedMultHaar K s := by
  rw [ideleHaar_preimage_prod_integralUnits, infiniteIdeleHaar_preimage K hs]

open scoped Classical in
/-- **The unit box of the ideles.** The ideles with every finite component in `𝒪_vˣ`, `x_w ∈ [1, e]`
at every real place and `1 ≤ |x_w| ≤ e` at every complex place have `d^×x` mass `(4π) ^ r₂`. -/
theorem ideleHaar_box_one_exp_one :
    ideleHaar K (ContinuousMulEquiv.prodUnits _ _ ⁻¹'
        ((fun x : (InfiniteAdeleRing K)ˣ ↦ InfiniteAdeleRing.ringEquiv_mixedSpace K x) ⁻¹'
          (Set.univ.pi (fun _ ↦ Set.Icc 1 (Real.exp 1)) ×ˢ
            Set.univ.pi fun _ ↦ {z : ℂ | ‖z‖ ∈ Set.Icc 1 (Real.exp 1)})) ×ˢ
          (FiniteAdeleRing.integralUnits (𝓞 K) K)) =
      ENNReal.ofReal (4 * Real.pi) ^ nrComplexPlaces K := by
  rw [ideleHaar_preimage_prod_integralUnits, infiniteIdeleHaar_box_one_exp_one]

section NormAndCutoff

open scoped NNReal NumberField.AdeleRing

open scoped Classical in
/-- Through `ContinuousMulEquiv.prodUnits`, the idele norm splits as the product of the mixed-space
norm on the infinite component and the Haar module `distribHaarChar` on the finite component. -/
theorem coe_ideleNorm_prodUnits_symm (x : (InfiniteAdeleRing K)ˣ × 𝔸ᶠ[K]ˣ) :
    ((ideleNorm (((ContinuousMulEquiv.prodUnits (InfiniteAdeleRing K) 𝔸ᶠ[K]).symm x :
        IdeleGroup (𝓞 K) K)) : ℝ≥0) : ℝ) =
      mixedEmbedding.norm (InfiniteAdeleRing.ringEquiv_mixedSpace K x.1) *
        (distribHaarChar 𝔸ᶠ[K] x.2 : ℝ) := by
  rw [coe_ideleNorm_eq_mixedEmbedding_norm_mul, distribHaarChar_finiteAdeleRing]
  have hfin : ((∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(x.2 : 𝔸ᶠ[K]) v‖₊ : ℝ≥0) : ℝ) =
      ∏ᶠ v : HeightOneSpectrum (𝓞 K), ‖(x.2 : 𝔸ᶠ[K]) v‖ :=
    ((NNReal.toRealHom : ℝ≥0 →* ℝ).map_finprod_of_injective NNReal.coe_injective
      (fun v : HeightOneSpectrum (𝓞 K) ↦ ‖(x.2 : 𝔸ᶠ[K]) v‖₊))
  rw [hfin]
  congr 1
  refine finprod_congr fun v ↦ ?_
  simp [HeightOneSpectrum.coe_ideleFiniteCoord]

/-- For every finite idele `d`, the open neighbourhood `Ô^× ∩ finiteIdeleCongruenceNbhd d` of `1`
has nonzero finite-idele Haar measure. -/
theorem measureReal_integralUnits_inter_finiteIdeleCongruenceNbhd_ne_zero (d : 𝔸ᶠ[K]ˣ) :
    (haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K)).real
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩
        finiteIdeleCongruenceNbhd d) ≠ 0 := by
  set μ := haarMeasure (FiniteAdeleRing.integralUnitsPositiveCompacts (𝓞 K) K)
  have hopen : IsOpen
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d) :=
    (isOpen_integralUnits (𝓞 K) K).inter (isOpen_finiteIdeleCongruenceNbhd d)
  have h1 : (1 : 𝔸ᶠ[K]ˣ) ∈
      (FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d :=
    ⟨one_mem _, by simp [zero_mem]⟩
  have hpos : 0 < μ
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d) :=
    hopen.measure_pos μ ⟨1, h1⟩
  have hfin : μ
      ((FiniteAdeleRing.integralUnits (𝓞 K) K : Set 𝔸ᶠ[K]ˣ) ∩ finiteIdeleCongruenceNbhd d) < ⊤ :=
    (measure_mono Set.inter_subset_left).trans_lt
      (isCompact_integralUnits (𝓞 K) K).measure_lt_top
  exact (ENNReal.toReal_pos hpos.ne' hfin.ne).ne'

/-- Right translation by an idele `c` preserves integrability and the integral against the
principal-idele cutoff measure of `ideleHaar K` for any measurable principal-idele-invariant
function `F`. -/
theorem integrable_and_integral_mul_right_cutoffMeasure
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
    (c : IdeleGroup (𝓞 K) K) {F : IdeleGroup (𝓞 K) K → E} (hF : Measurable F)
    (hF_inv : ∀ γ : IdeleGroup.principalSubgroup (𝓞 K) K,
      ∀ b : IdeleGroup (𝓞 K) K, F ((γ : IdeleGroup (𝓞 K) K) * b) = F b) :
    let Γ := IdeleGroup.principalSubgroup (𝓞 K) K
    let ν := Γ.cutoffMeasure (ideleHaar K)
    (Integrable (fun b ↦ F (b * c)) ν ↔ Integrable F ν) ∧
      ∫ b, F (b * c) ∂ν = ∫ b, F b ∂ν := by
  set Γ := IdeleGroup.principalSubgroup (𝓞 K) K
  have : Countable Γ := Γ.countable_of_discreteTopology
  let : MeasurableSMul₂ Γ (IdeleGroup (𝓞 K) K) := ⟨by
    simp only [Subgroup.smul_def, smul_eq_mul, Function.uncurry_def]
    exact (measurable_subtypeVal.comp measurable_fst).mul measurable_snd⟩
  have : HasOrbitCutoff (count : Measure Γ) (IdeleGroup (𝓞 K) K) := hasOrbitCutoff_of_properSMul
  have hid := identDistrib_cutoffMeasure_mul_right (ν := (count : Measure Γ)) (μ := ideleHaar K)
    c hF hF_inv
  exact ⟨hid.integrable_iff, hid.integral_eq⟩

end NormAndCutoff

end TauCeti.GlobalNumberFields

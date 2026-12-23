/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.Haar
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
public import TauCeti.Topology.Algebra.Group.LocallyConstant
import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.Analysis.Matrix.IndefiniteUnitaryGroup.NormBall
import TauCeti.LinearAlgebra.Complex.Finrank
import TauCeti.LinearAlgebra.Matrix.Diagonal.Sign

/-!
# The product Haar measure on the adelic unitary group

For a measure `ν` on `G_∞(s)`, `TauCeti.adelicUnitaryGroup.prodHaar E s ν` is the measure
`ν × vol` on `G(s) = G_∞(s) × G_f`, where `vol` is the Haar measure of `G_f` with `vol(K₀) = 1`.
It is a Haar measure when `ν` is one, and its integrals are integrals over `G_∞(s) × G_f`.
When `G_∞(s)` is compact and `ν` is finite, the integral over `G_∞ × u K` of a continuous `F` is
`[K₀ : K]⁻¹ f(u)` when the level `K` fixes `f g = ∫_{G_∞} F (z, g) dν(z)`
(`TauCeti.adelicUnitaryGroup.integral_prodHaar_indicator`).

A Haar measure on `G_∞(s)` is `TauCeti.infiniteAdelicUnitaryGroup.placeHaar E s`, the product
over the infinite places of Haar measures of `U(diag s)(ℂ)`, transported along `placeEquiv`. For it
the inverse powers `‖z‖ ^ (-A)` of the size are integrable when `A > 4 n²`
(`TauCeti.infiniteAdelicUnitaryGroup.integrable_inv_size_pow`), and `x ↦ x⁻`, `G_∞(s) ≃ G_∞(-s)`,
carries it to the product Haar measure of `G_∞(-s)`
(`TauCeti.infiniteAdelicUnitaryGroup.map_negEquiv_placeHaar`).

## Attribution

This follows the product `MeasureSpace` structure on `New.G` in `src/Lib/Adelic/Unitary/Defs.lean`
and `New.Space.integral_indicator_univ_prod_coset` in
`src/Lib/Adelic/Reduction/DefiniteClassSums.lean` of grh-lean (commit `72fead1`, Apache 2.0,
Copyright 2026 Anthropic, PBC),
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Unitary/Defs.lean
https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/Lib/Adelic/Reduction/DefiniteClassSums.lean

The integrability of `‖z‖ ^ (-A)` follows part of `New.integrable_majorant` in
`src/Lib/Adelic/TraceFormula/KernelBound.lean` of leanprover-community/riemann-hypothesis at
`bc0e48a9c6` (Apache 2.0, descended from grh-lean), where `G_∞(s)` is a product of complex unitary
groups with its product Haar measure.
-/

public section
noncomputable section

open MeasureTheory Measure NumberField

namespace TauCeti.adelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι]

variable (E) in
/-- The measure `ν × vol` on `G(s) = G_∞(s) × G_f`, for a measure `ν` on `G_∞(s)` and the Haar
measure `vol` of `G_f` with `vol(K₀) = 1`, transported along `prodEquiv`. -/
def prodHaar (s : ι → ℤˣ) (ν : Measure (infiniteAdelicUnitaryGroup E s)) :
    Measure (adelicUnitaryGroup E s) :=
  (ν.prod (finiteAdelicUnitaryGroup.haar E ι)).map (prodEquiv E s).symm

variable {s : ι → ℤˣ} (ν : Measure (infiniteAdelicUnitaryGroup E s))

theorem prodHaar_def :
    prodHaar E s ν = (ν.prod (finiteAdelicUnitaryGroup.haar E ι)).map (prodEquiv E s).symm :=
  (rfl)

/-- For a Haar measure `ν` on `G_∞(s)`, the measure `ν × vol` is a Haar measure on `G(s)`. -/
instance [ν.IsHaarMeasure] : (prodHaar E s ν).IsHaarMeasure :=
  have := Measure.prod.instIsHaarMeasure ν (finiteAdelicUnitaryGroup.haar E ι)
  (prodEquiv E s).symm.isHaarMeasure_map _

/-- Integrals against `ν × vol` are integrals over `G_∞(s) × G_f`. -/
theorem integral_prodHaar {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (F : adelicUnitaryGroup E s → W) :
    ∫ g, F g ∂prodHaar E s ν =
      ∫ p, F ((prodEquiv E s).symm p) ∂ν.prod (finiteAdelicUnitaryGroup.haar E ι) :=
  integral_map_equiv (prodEquiv E s).symm.toHomeomorph.toMeasurableEquiv F

/-- A function is integrable for `ν × vol` if and only if it is integrable on
`G_∞(s) × G_f`. -/
theorem integrable_prodHaar_iff {W : Type*} [NormedAddCommGroup W]
    {F : adelicUnitaryGroup E s → W} :
    Integrable F (prodHaar E s ν) ↔
      Integrable (F ∘ (prodEquiv E s).symm) (ν.prod (finiteAdelicUnitaryGroup.haar E ι)) :=
  integrable_map_equiv (prodEquiv E s).symm.toHomeomorph.toMeasurableEquiv F

/-- Pushing `ν × vol` forward along `prodEquiv` gives back the product measure. -/
@[simp]
theorem map_prodEquiv_prodHaar :
    (prodHaar E s ν).map (prodEquiv E s) = ν.prod (finiteAdelicUnitaryGroup.haar E ι) := by
  rw [prodHaar_def, Measure.map_map (g := ⇑(prodEquiv E s)) (f := ⇑(prodEquiv E s).symm)
    (map_continuous (prodEquiv E s)).measurable (map_continuous (prodEquiv E s).symm).measurable]
  simp only [ContinuousMulEquiv.self_comp_symm, Measure.map_id]

variable {W : Type*} [NormedAddCommGroup W] [CompactSpace (infiniteAdelicUnitaryGroup E s)]

/-- **The restriction to `G_∞ × u K` is integrable.** For compact `G_∞(s)`, `F` continuous on
`G`, a finite measure `ν` on `G_∞` and a level `K`, the restriction of `F` to the `g` with
`g_f ∈ u K` is integrable for `ν × vol`. -/
theorem integrable_prodHaar_indicator
    [IsFiniteMeasure ν] {F : adelicUnitaryGroup E s → W} (hF : Continuous F)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (u : finiteAdelicUnitaryGroup E ι) :
    Integrable ({x | u⁻¹ * finitePart E s x ∈ K}.indicator F) (prodHaar E s ν) := by
  classical
  set T : Set (finiteAdelicUnitaryGroup E ι) := (u⁻¹ * ·) ⁻¹' K
  have hT : IsCompact T := (Homeomorph.mulLeft u⁻¹).isCompact_preimage.2 hK.isCompact
  have hC : IsCompact (Prod.snd ⁻¹' T : Set (infiniteAdelicUnitaryGroup E s ×
      finiteAdelicUnitaryGroup E ι)) := by
    simpa only [Set.univ_prod] using isCompact_univ.prod hT
  have h_eq : {x | u⁻¹ * finitePart E s x ∈ K}.indicator F ∘ (prodEquiv E s).symm =
      (Prod.snd ⁻¹' T).indicator (F ∘ (prodEquiv E s).symm) := by
    ext p
    simp only [Function.comp_apply, Set.indicator_apply, Set.mem_ofPred_eq,
      finitePart_prodEquiv_symm, Set.mem_preimage, SetLike.mem_coe, T]
  rw [integrable_prodHaar_iff, h_eq]
  exact ((hF.comp (prodEquiv E s).symm.continuous).continuousOn.integrableOn_compact
    hC).integrable_indicator hC.measurableSet

/-- **The integral over `G_∞ × u K`.** Let `G_∞(s)` be compact, `F` continuous on `G`, `ν` a
finite measure on `G_∞`, `f g = ∫_{G_∞} F (z, g) dν(z)`, and let the level `K` fix `f` under
right translation. Then the integral of the restriction of `F` to the `g` with `g_f ∈ u K` is
`[K₀ : K]⁻¹ f(u)`. -/
theorem integral_prodHaar_indicator [NormedSpace ℝ W]
    [IsFiniteMeasure ν] {F : adelicUnitaryGroup E s → W} (hF : Continuous F)
    {f : finiteAdelicUnitaryGroup E ι → W}
    (hf : ∀ g, ∫ z, F ((prodEquiv E s).symm (z, g)) ∂ν = f g)
    {K : Subgroup (finiteAdelicUnitaryGroup E ι)} (hK : IsUnitaryLevel K)
    (hfK : K ≤ rightTranslationStabilizer f) (u : finiteAdelicUnitaryGroup E ι) :
    ∫ g, {x | u⁻¹ * finitePart E s x ∈ K}.indicator F g ∂prodHaar E s ν =
      (K.relIndex (integralAdelicUnitaryGroup E ι) : ℝ)⁻¹ • f u := by
  classical
  by_cases hW : CompleteSpace W
  swap
  · -- Bochner integrals into an incomplete space vanish, and then so does `f`.
    simp only [integral_of_not_completeSpace hW] at hf ⊢
    rw [← hf u, smul_zero]
  set Φ := {x | u⁻¹ * finitePart E s x ∈ K}.indicator F
  have h_int := (integrable_prodHaar_iff ν).1 (integrable_prodHaar_indicator ν hF hK u)
  -- On `G_∞ × u K` the average of `F` is `f u`, as `K` fixes `f`.
  have h_slice (m : finiteAdelicUnitaryGroup E ι) :
      ∫ z, Φ ((prodEquiv E s).symm (z, u * m)) ∂ν =
        (K : Set (finiteAdelicUnitaryGroup E ι)).indicator (fun _ ↦ f u) m := by
    by_cases hm : m ∈ K
    · simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, finitePart_prodEquiv_symm,
        inv_mul_cancel_left, SetLike.mem_coe, hm, ite_true, hf,
        mem_rightTranslationStabilizer.1 (hfK hm) u]
    · simp only [Φ, Set.indicator_apply, Set.mem_ofPred_eq, finitePart_prodEquiv_symm,
        inv_mul_cancel_left, SetLike.mem_coe, hm, ite_false, integral_zero]
  rw [integral_prodHaar, integral_prod_symm (fun p ↦ Φ ((prodEquiv E s).symm p)) h_int,
    ← integral_mul_left_eq_self (fun k ↦ ∫ z, Φ ((prodEquiv E s).symm (z, k)) ∂ν) u]
  simp only [h_slice]
  rw [integral_indicator_const _ hK.isOpen.measurableSet, hK.haar_real_eq_inv_relIndex]

end TauCeti.adelicUnitaryGroup

open Matrix
open scoped Matrix.Norms.L2Operator

namespace TauCeti.infiniteAdelicUnitaryGroup

variable {E : Type*} [Field E] [NumberField E] [IsCMField E] {ι : Type*} [Fintype ι]
  [DecidableEq ι] (s : ι → ℤˣ)

variable (E) in
/-- The Haar measure on `G_∞(s)` that is the product of Haar measures of `U(diag s)(ℂ)` over the
infinite places, transported along `placeEquiv`. -/
def placeHaar : Measure (infiniteAdelicUnitaryGroup E s) :=
  (Measure.pi fun _ : InfinitePlace E ↦
    (haar : Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))).map
    (placeEquiv E s).symm

variable (E) in
/-- Unfolding lemma for `TauCeti.infiniteAdelicUnitaryGroup.placeHaar`. -/
theorem placeHaar_def :
    placeHaar E s = (Measure.pi fun _ : InfinitePlace E ↦
      (haar : Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))).map
      (placeEquiv E s).symm :=
  (rfl)

/-- The product of Haar measures over the infinite places is a Haar measure on `G_∞(s)`. -/
instance : (placeHaar E s).IsHaarMeasure :=
  have := Measure.pi.isHaarMeasure fun _ : InfinitePlace E ↦
    (haar : Measure (unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))))
  (placeEquiv E s).symm.isHaarMeasure_map _

variable {s} in
/-- The inverse powers `‖z‖ ^ (-A)` of the size are integrable on `G_∞(s)` for `A > 4 n²`. -/
theorem integrable_inv_size_pow {A : ℕ} (hA : 4 * Fintype.card ι ^ 2 < A) :
    Integrable (fun z ↦ (size z ^ A)⁻¹) (placeHaar E s) := by
  -- `placeHaar` is the image of the product measure under the measurable equivalence underlying
  -- `(placeEquiv E s).symm`, whose coercion is that of `(placeEquiv E s).symm`
  refine (integrable_map_equiv (placeEquiv E s).symm.toHomeomorph.toMeasurableEquiv _).2 ?_
  have h_place : Integrable (fun u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) ↦
      (‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ A)⁻¹) haar := by
    have h := unitaryGroupOf.integrable_norm_rpow_neg haar
      (diagonal_intCast_units_mem_unitary s) (A := A)
      (by rw [finrank_real_matrix_complex]; exact_mod_cast (by omega : 2 * (2 * _) < A))
    simpa only [Real.rpow_neg (norm_nonneg _), Real.rpow_natCast] using h
  refine (Integrable.fintype_prod
    (f := fun _ (u : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ))) ↦
      (‖((u : GL ι ℂ) : Matrix ι ι ℂ)‖ ^ A)⁻¹)
    fun _ ↦ h_place).congr (.of_forall fun p ↦ ?_)
  simp [size_def, Finset.prod_pow, Finset.prod_inv_distrib]

/-- The Haar measure of a subgroup is carried to the Haar measure of an equal subgroup by
`MulEquiv.subgroupCongr`. -/
private theorem map_subgroupCongr_haar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {H K : Subgroup G}
    [LocallyCompactSpace H] [LocallyCompactSpace K] (h : H = K) :
    (haar : Measure H).map (MulEquiv.subgroupCongr h) = haar := by
  subst h
  exact map_id

/-- The components of `x⁻` are those of `x`, read in `U(diag(-s)) = U(diag s)`. -/
theorem placeEquiv_negEquiv (g : infiniteAdelicUnitaryGroup E s) :
    placeEquiv E (-s) (negEquiv E s g) = fun w ↦ MulEquiv.subgroupCongr (by
      simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg, ← diagonal_neg, unitaryGroupOf_neg])
      (placeEquiv E s g w) := by
  funext w
  ext : 2
  simp [coe_proj]

/-- **`placeHaar` under the negation**: the image of the product Haar measure of `G_∞(s)` under
`x ↦ x⁻` is the product Haar measure of `G_∞(-s)`. -/
theorem map_negEquiv_placeHaar :
    (placeHaar E s).map (negEquiv E s) = placeHaar E (-s) := by
  have hU : unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)) =
      unitaryGroupOf (diagonal fun i ↦ (((-s) i : ℤ) : ℂ)) := by
    simp only [Pi.neg_apply, Units.val_neg, Int.cast_neg, ← diagonal_neg, unitaryGroupOf_neg]
  have hc := map_subgroupCongr_haar hU
  have hcont : Continuous (MulEquiv.subgroupCongr hU) := continuous_subtypeVal.subtype_mk _
  have hC : Measurable fun (p : InfinitePlace E → unitaryGroupOf (diagonal fun i ↦ ((s i : ℤ) : ℂ)))
      w ↦ MulEquiv.subgroupCongr hU (p w) :=
    Measurable.of_eval fun w ↦ hcont.measurable.comp (measurable_pi_apply w)
  have hcomp : ⇑(negEquiv E s) ∘ ⇑(placeEquiv E s).symm =
      ⇑(placeEquiv E (-s)).symm ∘ fun p w ↦ MulEquiv.subgroupCongr hU (p w) := by
    funext p
    apply (placeEquiv E (-s)).injective
    simp only [Function.comp_apply, ContinuousMulEquiv.apply_symm_apply, placeEquiv_negEquiv]
  rw [placeHaar_def, placeHaar_def, Measure.map_map (map_continuous (negEquiv E s)).measurable
    (map_continuous (placeEquiv E s).symm).measurable, hcomp,
    ← Measure.map_map (map_continuous (placeEquiv E (-s)).symm).measurable hC]
  congr 1
  rw [Measure.pi_map_pi (hμ := fun _ ↦ hc ▸ inferInstance)
    fun _ ↦ hcont.measurable.aemeasurable, hc]

variable {s} in
/-- **`placeHaar` under the negation**, onto signs `s'` equal to `-s`. -/
theorem map_negEquivOfEq_placeHaar {s' : ι → ℤˣ} (hs : s' = -s) :
    (placeHaar E s).map (negEquivOfEq hs) = placeHaar E s' := by
  subst hs
  exact map_negEquiv_placeHaar s

end TauCeti.infiniteAdelicUnitaryGroup

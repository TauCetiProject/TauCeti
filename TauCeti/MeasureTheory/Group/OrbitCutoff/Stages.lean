/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.OrbitCutoff.CosetMeasure
public import TauCeti.MeasureTheory.Measure.Count.Basic

/-!
# Quotient integrals in stages, and two vanishing criteria

Let `G`, `H` be second countable locally compact groups with left Haar measures `μ`, `ν`, and
`Γ ⊂ G`, `Λ ⊂ H` discrete subgroups. Integrals over `Γ \ G` are integrals against
`Γ.cutoffMeasure μ` (`TauCeti/MeasureTheory/Group/OrbitCutoff/Basic.lean`). This file compares them
with integrals over `Λ \ H`, writes them as iterated integrals with inner integral over `Λ \ H`, and
deduces two criteria for the integral of a continuous left `Γ`-invariant function to vanish.

## Main results

* `Subgroup.exists_integral_comp_cutoffMeasure_eq_smul`: for a continuous surjective homomorphism
  `π : H → G` of unimodular groups with `π(Λ) ⊂ Γ`, the integral over `Λ \ H` of `F ∘ π` is a fixed
  multiple of the integral of `F` over `Γ \ G`.
* `Subgroup.integral_cutoffMeasure_stages`: if `(z, a) ↦ i(a) T(z)` carries `m × ν` to `μ`, with
  `i(Λ) = Γ`, the integral over `Γ \ G` is an iterated integral with inner integral over `Λ \ H`.
  `Subgroup.lintegral_cutoffMeasure_stages` is the nonnegative version, allowing infinite integrals.
* `MeasureTheory.Measure.cosetMeasure μ ν i` is the cutoff-weighted measure on `G`.
  See `OrbitCutoff/CosetMeasure.lean` for the hypotheses for quotient integration and unfolding.
* `Subgroup.integral_cutoffMeasure_eq_integral_cosetMeasure`: the case of a closed embedding
  `i : H → G`, with outer integral over `i(H) \ G`.
  `Subgroup.lintegral_cutoffMeasure_eq_lintegral_cosetMeasure` is the corresponding nonnegative
  formula.
* `Subgroup.integral_cutoffMeasure_map_eq_integral_withDensity`: for a weight `w` on `G` whose
  integrals along the orbits `i(H) g` are the indicator of `U`, the integral over `i(Λ) \ G` of a
  function whose periods over `Λ \ H` vanish off `U` is the integral of the periods against `μ`
  weighted by `w`.
* `Subgroup.integral_cutoffMeasure_eq_integral_cosetMeasure_prod`: for a closed embedding
  `i : L × H → G`, the integral over `i(Λ) \ G` is an integral over `i(L × H) \ G` of iterated
  integrals over `L` and `Λ \ H`, when the Haar measures of `L` and `H` are also right invariant;
  `Subgroup.integral_integral_cutoffMeasure_mul_left` shows that these inner integrals are left
  `i(L × H)`-invariant.
* `Subgroup.exists_ne_zero_integral_cutoffMeasure_eq_mul`: if every inner integral through `g`,
  after a translation in `L × H`, is `ρ(g) c` for a weight `ρ` with nonnegative real part that is
  nonzero near a point, then the integral over `i(Λ) \ G` is `R c` for a fixed `R ≠ 0`.
* `Subgroup.integral_cutoffMeasure_eq_zero_of_mean`: the integral vanishes if an average of right
  translates by elements of a closed subgroup `H ⊇ Γ` multiplies `F` by `a`, while these elements
  scale the Haar measure of `H` by `d ≠ a`.
* `Subgroup.integral_cutoffMeasure_eq_zero_of_twist`: the integral vanishes if
  `F (u y) = c F (y)` with `|c| = 1`, `c ≠ 1`.

## References

* N. Bourbaki, *Intégration*, chapitre VII, Hermann, 1963.

The statements and proofs are adapted from grh-lean (https://github.com/lsernau/grh-lean, Apache
2.0, Copyright 2026 Anthropic PBC), `src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean`
(`New.exists_integral_comp_quotMeasure_eq_smul`, `New.integral_quotMeasure_stages`,
`New.integral_quotMeasure_eq_integral_cosetMeasure`,
`New.integral_quotMeasure_eq_zero_of_mean`, `New.integral_quotMeasure_eq_zero_of_twist`).
`Subgroup.integral_integral_cutoffMeasure_mul_left`,
`Subgroup.integral_cutoffMeasure_eq_integral_cosetMeasure_prod` and
`Subgroup.exists_ne_zero_integral_cutoffMeasure_eq_mul` are adapted from
`New.integral_integral_quotMeasure_translate`,
`New.integral_quotMeasure_eq_integral_cosetMeasure_prod` and
`New.Exchange.exists_integral_stages_eq_mul` in
`src/Lib/Adelic/QuotientMeasure/UnfoldingInStages.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC).
`Subgroup.integral_cutoffMeasure_map_eq_integral_withDensity` is adapted from
`New.Seesaw.integral_quotMeasure_eq_integral_withDensity` in
`src/New/UpperBound/Seesaw/IntegralAsCosetSum.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), generalised from a Bessel subgroup to any closed embedding.
-/

public section

open MeasureTheory Measure Topology Function ProbabilityTheory Set

open scoped ENNReal NNReal Pointwise

namespace Subgroup

section Unfolding

variable {G H : Type*} [Group G] [MeasurableSpace G] [Group H] [MeasurableSpace H]
  (Λ : Subgroup H) {Γ : Subgroup G} [Countable Λ] [MeasurableSingletonClass Λ]
  [MeasurableSMul₂ Λ H] [MeasurableSMul₂ Γ G]
  [HasOrbitCutoff (count : Measure Λ) H] [HasOrbitCutoff (count : Measure Γ) G]
  (μ : Measure G) (ν : Measure H) [SFinite ν] [SMulInvariantMeasure Λ H ν]

-- The unfolding argument extracted from `Subgroup.integral_cutoffMeasure_stages`.
private theorem identDistrib_cutoffMeasure_stages {Z E : Type*}
    [MeasurableSpace Z] [MeasurableSpace E] {m : Measure Z}
    (T : Z → G) {i : H →* G} (hi : Injective i)
    (hT : MeasurePreserving (fun p : Z × H ↦ i p.2 * T p.1) (m.prod ν) μ) (hΓ : Λ.map i = Γ)
    {F : G → E} (hF : Measurable F) (hF_inv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) :
    IdentDistrib F (fun p : Z × H ↦ F (i p.2 * T p.1)) (Γ.cutoffMeasure μ)
      (m.prod (Λ.cutoffMeasure ν)) := by
  let e : Λ ≃* Γ := (Λ.equivMapOfInjective i hi).trans (.subgroupCongr hΓ)
  have he (l : Λ) : (e l : G) = i l := by
    simp only [e, MulEquiv.trans_apply, MulEquiv.subgroupCongr_apply,
      Subgroup.coe_equivMapOfInjective_apply]
  let : MeasurableInv Λ := ⟨measurable_of_countable Inv.inv⟩
  have hs := measurePreserving_cutoffMeasure (ν := (count : Measure Λ)) (μ := ν)
  -- Map only the fibre; the outer measure `m` need not be s-finite.
  have hprod : MeasurePreserving (Prod.map id (fun p : H × Λ ↦ p.2 • p.1))
      (m.prod ((Λ.cutoffMeasure ν).prod count)) (m.prod ν) := by
    refine ⟨measurable_id.prodMap hs.measurable, ?_⟩
    rw [← map_prod_map _ _ measurable_id hs.measurable, Measure.map_id, hs.map_eq]
  have h_unfold : MeasurePreserving (fun p : (Z × H) × Λ ↦ e p.2 • (i p.1.2 * T p.1.1))
      ((m.prod (Λ.cutoffMeasure ν)).prod count) μ := by
    convert hT.comp (hprod.comp (measurePreserving_prodAssoc m (Λ.cutoffMeasure ν) count)) using 1
    funext p
    -- Reassociation sends `((z, h), l)` to `(z, (h, l))`, then unfolding replaces `h` by `l • h`.
    change (e p.2 : G) * (i p.1.2 * T p.1.1) = i ((p.2 : H) * p.1.2) * T p.1.1
    rw [he, map_mul, mul_assoc]
  exact identDistrib_cutoffMeasure_of_measurePreserving e.toEquiv.measurePreserving_count h_unfold
    hF hT.measurable fun γ ↦ hF_inv γ γ.property

/-- **Nonnegative unfolding in stages.** Let `i : H → G` be injective with `i(Λ) = Γ`, and let
`(z, h) ↦ i(h) T(z)` carry `m × ν` to `μ`, where `ν` is s-finite and invariant under left
multiplication by `Λ`. Assume `Λ` is countable and both subgroup actions have cutoffs for counting
measure. For a measurable left `Γ`-invariant function `F`, the integral over `Γ \ G` is the
iterated integral over `Z` and `Λ \ H`, even when it is infinite. -/
theorem lintegral_cutoffMeasure_stages {Z : Type*} [MeasurableSpace Z] {m : Measure Z}
    (T : Z → G) {i : H →* G} (hi : Injective i)
    (hT : MeasurePreserving (fun p : Z × H ↦ i p.2 * T p.1) (m.prod ν) μ) (hΓ : Λ.map i = Γ)
    {F : G → ℝ≥0∞} (hF : Measurable F) (hF_inv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) :
    (∫⁻ g, F g ∂Γ.cutoffMeasure μ) = ∫⁻ z, ∫⁻ h, F (i h * T z) ∂Λ.cutoffMeasure ν ∂m := by
  have h_dist := Λ.identDistrib_cutoffMeasure_stages μ ν T hi hT hΓ hF hF_inv
  exact h_dist.lintegral_eq.trans (lintegral_prod _ h_dist.aemeasurable_snd)

end Unfolding

variable {G H V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  {Γ : Subgroup G} [DiscreteTopology Γ] (Λ : Subgroup H) [DiscreteTopology Λ]
  (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]

/-- **Pushing quotient integrals forward.** Let `π : H → G` be a continuous surjective homomorphism
with `π(Λ) ⊂ Γ`, and let the left Haar measures `μ` and `ν` be also right invariant. There is
`c ∈ ℝ` such that `∫_{Λ\H} F (π r) dr = c ∫_{Γ\G} F` for every measurable left `Γ`-invariant `F`. -/
theorem exists_integral_comp_cutoffMeasure_eq_smul [μ.IsMulRightInvariant] [ν.IsMulRightInvariant]
    {π : H →* G} (hπ : Continuous π) (hπ_surj : Surjective π) (hΛ : Λ ≤ Γ.comap π) :
    ∃ c : ℝ, ∀ F : G → V, Measurable F → (∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) →
      ∫ r, F (π r) ∂Λ.cutoffMeasure ν = c • ∫ g, F g ∂Γ.cutoffMeasure μ := by
  -- The image `κ` of `Λ.cutoffMeasure ν × count` under `(r, γ) ↦ γ π(r)` is right invariant, hence
  -- equal to `d • μ`; then `F ∘ π` on `Λ \ H` is distributed as `F` on `Γ \ G` for `d • μ`.
  let κ : Measure G := ((Λ.cutoffMeasure ν).prod count).map fun p : H × Γ ↦ (p.2 : G) * π p.1
  have hκ : κ.IsMulRightInvariant := by
    refine ⟨hπ_surj.forall.2 fun a ↦ ext_of_lintegral _ fun f hf ↦ ?_⟩
    -- the sum of `f` over the orbit `Γ π(r)` is a `Λ`-invariant function of `r`
    let S (r : H) : ℝ≥0∞ := ∫⁻ γ : Γ, f (γ * π r) ∂count
    have hS (δ : Λ) (r : H) : S (δ • r) = S r := by
      simpa [S, Subgroup.smul_def, mul_assoc] using
        lintegral_mul_right_eq_self (μ := count) (fun γ : Γ ↦ f (γ * π r)) ⟨π δ, hΛ δ.property⟩
    have h_transl : ∫⁻ r, S (r * a) ∂Λ.cutoffMeasure ν = ∫⁻ r, S r ∂Λ.cutoffMeasure ν :=
      (identDistrib_cutoffMeasure_mul_right a (by fun_prop) hS).lintegral_eq
    simpa (disch := fun_prop) [κ, lintegral_map, lintegral_prod, S, mul_assoc] using h_transl
  obtain ⟨d, hd⟩ := exists_eq_smul_of_isMulRightInvariant μ (ν := κ)
  refine ⟨d.toReal, fun F hF hF_inv ↦ ?_⟩
  have h_dist : IdentDistrib F (F ∘ π) ((d • μ).withDensity (count : Measure Γ).orbitCutoff)
      (Λ.cutoffMeasure ν) :=
    (isOrbitCutoff_orbitCutoff _).identDistrib_withDensity_of_measurePreserving (.id _)
      ⟨by fun_prop, hd⟩ hF (by fun_prop) fun γ ↦ hF_inv γ γ.property
  simpa [cutoffMeasure_def, withDensity_smul_measure] using h_dist.integral_eq.symm

omit [μ.IsHaarMeasure] in
/-- **Unfolding in stages.** Let `i : H → G` be an injective homomorphism with `i(Λ) = Γ`, and let
`(z, a) ↦ i(a) T(z)` carry `m × ν` to `μ`, with `m` s-finite. If `F` is measurable, left
`Γ`-invariant and integrable over `Γ \ G`, then `z ↦ ∫_{Λ\H} F (i(a) T(z)) da` is `m`-integrable
and `∫_{Γ\G} F = ∫_Z ∫_{Λ\H} F (i(a) T(z)) da dm(z)`. -/
theorem integral_cutoffMeasure_stages {Z : Type*} [MeasurableSpace Z] {m : Measure Z} [SFinite m]
    (T : Z → G) {i : H →* G} (hi : Injective i)
    (hT : MeasurePreserving (fun p : Z × H ↦ i p.2 * T p.1) (m.prod ν) μ) (hΓ : Λ.map i = Γ)
    {F : G → V} (hF : Measurable F) (hF_inv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g)
    (hF_int : Integrable F (Γ.cutoffMeasure μ)) :
    Integrable (fun z ↦ ∫ a, F (i a * T z) ∂Λ.cutoffMeasure ν) m ∧
      ∫ g, F g ∂Γ.cutoffMeasure μ = ∫ z, ∫ a, F (i a * T z) ∂Λ.cutoffMeasure ν ∂m := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have h_dist := Λ.identDistrib_cutoffMeasure_stages μ ν T hi hT hΓ hF hF_inv
  have h_int := h_dist.integrable_snd hF_int
  exact ⟨h_int.integral_prod_left, h_dist.integral_eq.trans (integral_prod _ h_int)⟩

/-- **Integration in stages along a closed subgroup.** Let `i : H → G` be a closed embedding with
`ν` also right invariant, and `F` measurable, left `i(Λ)`-invariant and integrable over
`i(Λ) \ G`. Then `g ↦ ∫_{Λ\H} F (i(a) g) da` is integrable over `i(H) \ G`, and
`∫_{i(Λ)\G} F = ∫_{i(H)\G} ∫_{Λ\H} F (i(a) g) da dg`. -/
theorem integral_cutoffMeasure_eq_integral_cosetMeasure [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {F : G → V} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ Λ.map i, ∀ g, F (γ * g) = F g)
    (hF_int : Integrable F ((Λ.map i).cutoffMeasure μ)) :
    Integrable (fun g ↦ ∫ a, F (i a * g) ∂Λ.cutoffMeasure ν) (μ.cosetMeasure ν i) ∧
      ∫ g, F g ∂(Λ.map i).cutoffMeasure μ =
        ∫ g, ∫ a, F (i a * g) ∂Λ.cutoffMeasure ν ∂μ.cosetMeasure ν i := by
  have : DiscreteTopology (Λ.map i) := (hi.isEmbedding.homeomorphImage Λ).discreteTopology
  exact integral_cutoffMeasure_stages Λ μ ν (fun g ↦ g) hi.injective
    (measurePreserving_cosetMeasure μ ν hi) rfl hF hF_inv hF_int

omit [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] in
/-- **Nonnegative integration in stages along a closed subgroup.** Let `i : H → G` be a closed
embedding and `Λ` a discrete subgroup of `H`. For left Haar measures `μ` and `ν`, with `ν` also
right invariant, the integral of a measurable left `i(Λ)`-invariant function over `i(Λ) \ G`
is the iterated integral over `i(H) \ G` and `Λ \ H`, even when it is infinite. -/
theorem lintegral_cutoffMeasure_eq_lintegral_cosetMeasure [ν.IsMulRightInvariant] {i : H →* G}
    (hi : IsClosedEmbedding i) {F : G → ℝ≥0∞} (hF : Measurable F)
    (hinv : ∀ (l : Λ) g, F (i l * g) = F g) :
    (∫⁻ g, F g ∂(Λ.map i).cutoffMeasure μ) =
      ∫⁻ g, ∫⁻ h, F (i h * g) ∂Λ.cutoffMeasure ν ∂μ.cosetMeasure ν i := by
  have : LocallyCompactSpace H := hi.locallyCompactSpace
  have : SecondCountableTopology H := hi.isEmbedding.secondCountableTopology
  have : T2Space H := hi.isEmbedding.t2Space
  have : DiscreteTopology (Λ.map i) := (hi.isEmbedding.homeomorphImage Λ).discreteTopology
  have : Countable Λ := countable_of_Lindelof_of_discrete
  refine Λ.lintegral_cutoffMeasure_stages μ ν id hi.injective
    (μ.measurePreserving_cosetMeasure ν hi) rfl hF ?_
  rintro γ ⟨l, hl, rfl⟩ g
  exact hinv ⟨l, hl⟩ g

omit [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] in
/-- **Unfolding against a weight.** Let `i : H → G` be a closed embedding, `Λ` a discrete subgroup
of `H`, and `w` a weight on `G` whose integrals along the orbits `i(H) g` are the indicator of
`U`. If `F` is measurable, left `i(Λ)`-invariant and integrable over `i(Λ) \ G`, and its periods
`P(g) = ∫_{Λ\H} F (i(a) g) da` vanish off `U`, then `∫_{i(Λ)\G} F = ∫_G P w dμ`. -/
theorem integral_cutoffMeasure_map_eq_integral_withDensity [SecondCountableTopology V]
    [ν.IsMulRightInvariant] {i : H →* G}
    (hi : Topology.IsClosedEmbedding i)
    {w : G → ℝ≥0∞} {U : Set G} (hw : Measurable w) (hU : MeasurableSet U)
    (hwU : ∀ g, ∫⁻ a, w (i a * g) ∂ν = U.indicator 1 g) {F : G → V} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ Λ, ∀ g, F (i γ * g) = F g) (hF_int : Integrable F ((Λ.map i).cutoffMeasure μ))
    (hF_supp : ∀ g ∉ U, ∫ a, F (i a * g) ∂Λ.cutoffMeasure ν = 0) :
    ∫ g, F g ∂(Λ.map i).cutoffMeasure μ =
      ∫ g, ∫ a, F (i a * g) ∂Λ.cutoffMeasure ν ∂μ.withDensity w := by
  have : LocallyCompactSpace H := hi.locallyCompactSpace
  have : SecondCountableTopology H := hi.isEmbedding.secondCountableTopology
  have : T2Space H := hi.isEmbedding.t2Space
  -- the periods are measurable and left `i(H)`-invariant
  have hP : Measurable fun g ↦ ∫ a, F (i a * g) ∂Λ.cutoffMeasure ν :=
    ((hF.comp ((hi.continuous.measurable.comp measurable_snd).mul
      measurable_fst)).stronglyMeasurable.integral_prod_right' (f := fun p : G × H ↦
        F (i p.2 * p.1))).measurable
  have hP_inv (r : H) (g : G) :
      ∫ a, F (i a * (i r * g)) ∂Λ.cutoffMeasure ν = ∫ a, F (i a * g) ∂Λ.cutoffMeasure ν := by
    simp only [← mul_assoc, ← map_mul]
    exact MeasureTheory.Subgroup.integral_cutoffMeasure_mul_right Λ (μ := ν) r
      (F := fun x ↦ F (i x * g)) (hF.comp (hi.continuous.measurable.mul_const g)) fun l x ↦ by
        rw [map_mul, mul_assoc]
        exact hF_inv _ l.property _
  rw [(integral_cutoffMeasure_eq_integral_cosetMeasure Λ μ ν hi hF
      (by rintro γ ⟨l, hl, rfl⟩ g; exact hF_inv l hl g) hF_int).2,
    ← setIntegral_eq_integral_of_forall_compl_eq_zero hF_supp,
    integral_withDensity_eq_setIntegral_cosetMeasure μ ν hi hw hU hwU hP hP_inv]

/-! ### Unfolding along a product `L × H` -/

/-- If `L × H` embeds as a closed subset of a locally compact, second countable Hausdorff space,
then `L` and `H` are locally compact and second countable, and `H` is Hausdorff. -/
private theorem factors_of_isClosedEmbedding {G L H : Type*} [TopologicalSpace G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [TopologicalSpace L]
    [TopologicalSpace H] (l₀ : L) (h₀ : H) {i : L × H → G} (hi : IsClosedEmbedding i) :
    (LocallyCompactSpace L ∧ SecondCountableTopology L) ∧
      LocallyCompactSpace H ∧ SecondCountableTopology H ∧ T2Space H := by
  have : T2Space L := (hi.isEmbedding.comp (isEmbedding_prodMkLeft h₀)).t2Space
  have : T2Space H := (hi.isEmbedding.comp (isEmbedding_prodMkRight l₀)).t2Space
  have hL : IsClosedEmbedding fun l : L ↦ (l, h₀) := ⟨isEmbedding_prodMkLeft h₀, by
    convert isClosed_univ.prod (isClosed_singleton (x := h₀)); ext ⟨l, h⟩; simp [eq_comm]⟩
  have hH : IsClosedEmbedding fun h : H ↦ (l₀, h) := ⟨isEmbedding_prodMkRight l₀, by
    convert (isClosed_singleton (x := l₀)).prod isClosed_univ; ext ⟨l, h⟩; simp [eq_comm]⟩
  exact ⟨⟨(hi.comp hL).locallyCompactSpace,
      (hi.isEmbedding.comp hL.isEmbedding).secondCountableTopology⟩,
    (hi.comp hH).locallyCompactSpace, (hi.isEmbedding.comp hH.isEmbedding).secondCountableTopology,
    this⟩

section Product

variable {G H L V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [SecondCountableTopology H] [T2Space H] [MeasurableSpace H] [BorelSpace H]
  [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [LocallyCompactSpace L]
  [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
  (Λ : Subgroup H) [DiscreteTopology Λ] (μ : Measure G) [μ.IsHaarMeasure]
  (ν : Measure H) [ν.IsHaarMeasure] [ν.IsMulRightInvariant]
  (κ : Measure L) [κ.IsHaarMeasure] [κ.IsMulRightInvariant]

omit [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [LocallyCompactSpace L]
  [SecondCountableTopology L] [κ.IsHaarMeasure] in
/-- **Translating the iterated period.** Let `i : L × H → G` be a measurable homomorphism, let the
measures `κ` on `L` and `ν` on `H` be right invariant (for Haar measures: `L` and `H` unimodular),
and let `F` be measurable and left invariant under the image of `Λ ≤ H`. The integral of
`F (i (l, a) g)` over `a ∈ Λ \ H` and then over `l ∈ L` does not change when `g` is replaced by
`i k g`. -/
theorem integral_integral_cutoffMeasure_mul_left {i : L × H →* G} (hi : Measurable i) {F : G → V}
    (hF : Measurable F) (hF_inv : ∀ γ ∈ Λ.map (i.comp (MonoidHom.inr L H)), ∀ g, F (γ * g) = F g)
    (k : L × H) (g : G) :
    ∫ l, ∫ a, F (i (l, a) * (i k * g)) ∂Λ.cutoffMeasure ν ∂κ =
      ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν ∂κ := by
  -- Translate first in `Λ \ H`, then in `L`.
  have h_fibre (l : L) :
      ∫ a, F (i (l, a * k.2) * g) ∂Λ.cutoffMeasure ν = ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν :=
    MeasureTheory.Subgroup.integral_cutoffMeasure_mul_right Λ (μ := ν) k.2
      (F := fun a ↦ F (i (l, a) * g)) (hF.comp ((hi.comp measurable_prodMk_left).mul_const g))
      fun γ a ↦ by
        simpa [← mul_assoc, ← map_mul] using
          hF_inv (i (1, γ)) ⟨γ, γ.property, rfl⟩ (i (l, a) * g)
  calc
    _ = ∫ l, ∫ a, F (i (l * k.1, a * k.2) * g) ∂Λ.cutoffMeasure ν ∂κ := by
      simp [Prod.mul_def, ← mul_assoc, ← map_mul]
    _ = ∫ l, ∫ a, F (i (l * k.1, a) * g) ∂Λ.cutoffMeasure ν ∂κ := by simp only [h_fibre]
    _ = ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν ∂κ :=
      integral_mul_right_eq_self (fun l ↦ ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν) k.1

omit [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [LocallyCompactSpace L]
  [SecondCountableTopology L] in
/-- **Integration in stages along a product.** Let `i` embed `L × H` as a closed subgroup of `G`,
with `L` and `H` unimodular, and let `Γ` be the image of `Λ ≤ H` under `a ↦ i (1, a)`. For `F`
measurable, left `Γ`-invariant and integrable over `Γ \ G`, the integral of `F (i (l, a) g)` over
`a ∈ Λ \ H` and then over `l ∈ L` is integrable over `i(L × H) \ G`, and its integral there is the
integral of `F` over `Γ \ G`. -/
theorem integral_cutoffMeasure_eq_integral_cosetMeasure_prod {i : L × H →* G}
    (hi : IsClosedEmbedding i) {F : G → V} (hF : Measurable F)
    (hF_inv : ∀ γ ∈ Λ.map (i.comp (MonoidHom.inr L H)), ∀ g, F (γ * g) = F g)
    (hF_int : Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).cutoffMeasure μ)) :
    Integrable (fun g ↦ ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν ∂κ)
        (μ.cosetMeasure (κ.prod ν) i) ∧
      ∫ g, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).cutoffMeasure μ =
        ∫ g, ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν ∂κ ∂μ.cosetMeasure (κ.prod ν) i := by
  -- Unfold `Γ \ G` over `(i(L × H) \ G) × L` with fibre `Λ \ H`, then integrate over `L` first.
  have hi_inr : IsEmbedding (i ∘ Prod.mk 1) := hi.isEmbedding.comp (isEmbedding_prodMkRight 1)
  obtain ⟨⟨_, _⟩, _, _, _⟩ := factors_of_isClosedEmbedding 1 1 hi
  have : DiscreteTopology (Λ.map (i.comp (.inr L H))) := (hi_inr.homeomorphImage Λ).discreteTopology
  let m : Measure G := μ.cosetMeasure (κ.prod ν) i
  have h_orbit := μ.measurePreserving_cosetMeasure (κ.prod ν) hi
  have h_unfold : MeasurePreserving
      (fun p : (G × L) × H ↦ i (1, p.2) * (i (p.1.2, 1) * p.1.1)) ((m.prod κ).prod ν) μ := by
    simpa [Function.comp_def, MeasurableEquiv.prodAssoc, ← mul_assoc, ← map_mul] using
      h_orbit.comp (measurePreserving_prodAssoc m κ ν)
  obtain ⟨h_int, h_eq⟩ := integral_cutoffMeasure_stages Λ μ ν
    (fun p : G × L ↦ i (p.2, 1) * p.1) (i := i.comp (.inr L H)) hi_inr.injective h_unfold rfl
    hF hF_inv hF_int
  rw [h_eq, integral_prod _ h_int]
  constructor
  · simpa [← mul_assoc, ← map_mul] using h_int.integral_prod_left
  · simp [m, ← mul_assoc, ← map_mul]

omit [LocallyCompactSpace H] [SecondCountableTopology H] [T2Space H] [LocallyCompactSpace L]
  [SecondCountableTopology L] in
/-- **Unfolding in stages against a weight.** Let `i` embed `L × H` as a closed subgroup of `G`,
with `L` and `H` unimodular, and let `Γ` be the image of `Λ ≤ H` under `a ↦ i (1, a)`. Let
`ρ : G → ℂ` have nonnegative real part that is nonzero near some point `g₀`. There is `R ≠ 0` such
that: if `F` is measurable, left `Γ`-invariant and integrable over `Γ \ G`, and
each `g` has `k ∈ L × H` for which the integral of `F (i (l, a) i(k) g)` over `a ∈ Λ \ H` and then
over `l ∈ L` is `ρ(g) c`, then the integral of `F` over `Γ \ G` is `R c`. -/
theorem exists_ne_zero_integral_cutoffMeasure_eq_mul (i : L × H →* G) (hi : IsClosedEmbedding i)
    {g₀ : G} {ρ : G → ℂ} (hρ_nonneg : ∀ g, 0 ≤ (ρ g).re)
    (hρ_ne : ∀ᶠ g in 𝓝 g₀, (ρ g).re ≠ 0) :
    ∃ R : ℂ, R ≠ 0 ∧ ∀ F : G → ℂ, Measurable F →
      (∀ γ ∈ Λ.map (i.comp (MonoidHom.inr L H)), ∀ g, F (γ * g) = F g) →
      Integrable F ((Λ.map (i.comp (MonoidHom.inr L H))).cutoffMeasure μ) → ∀ c : ℂ,
        (∀ g, ∃ k : L × H, ∫ l, ∫ a, F (i (l, a) * (i k * g)) ∂Λ.cutoffMeasure ν ∂κ = ρ g * c) →
        ∫ g, F g ∂(Λ.map (i.comp (MonoidHom.inr L H))).cutoffMeasure μ = R * c := by
  -- Unfolding gives `(∫ ρ) c`; if `c ≠ 0`, then `ρ` is invariant and integrable, so `∫ ρ ≠ 0`.
  let I : ℂ := ∫ g, ρ g ∂μ.cosetMeasure (κ.prod ν) i
  obtain ⟨R, hR_ne, hR_eq⟩ : ∃ R : ℂ, R ≠ 0 ∧ (I ≠ 0 → R = I) :=
    ⟨if I = 0 then 1 else I, by grind⟩
  refine ⟨R, hR_ne, fun F hF hF_inv hF_int c h_inner ↦ ?_⟩
  obtain ⟨⟨_, _⟩, _, _, _⟩ := factors_of_isClosedEmbedding 1 1 hi
  have h_translate :=
    integral_integral_cutoffMeasure_mul_left Λ ν κ hi.continuous.measurable hF hF_inv
  have h_period (g : G) : ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν ∂κ = ρ g * c :=
    (h_inner g).elim fun k hk ↦ (h_translate k g).symm.trans hk
  obtain ⟨h_int, h_stages⟩ := integral_cutoffMeasure_eq_integral_cosetMeasure_prod Λ μ ν κ hi hF
    hF_inv hF_int
  have hP : Measurable fun g ↦ ∫ l, ∫ a, F (i (l, a) * g) ∂Λ.cutoffMeasure ν ∂κ :=
    have := hi.continuous.measurable
    (hF.comp (by fun_prop : Measurable fun q : (G × L) × H ↦ i (q.1.2, q.2) * q.1.1)
      ).stronglyMeasurable.integral_prod_right'.integral_prod_right'.measurable
  simp only [h_period] at h_int h_stages hP
  rw [integral_mul_const] at h_stages
  obtain rfl | hc := eq_or_ne c 0
  · simpa using h_stages
  suffices h_ne : I ≠ 0 by rwa [hR_eq h_ne]
  intro h_zero
  have hρ : Measurable ρ := by simpa [hc] using hP.div_const c
  have hρ_int : Integrable ρ (μ.cosetMeasure (κ.prod ν) i) := by
    simpa [hc] using h_int.div_const c
  have hρ_inv (k : L × H) (g : G) : ρ (i k * g) = ρ g :=
    mul_right_cancel₀ hc (by rw [← h_period, ← h_period, h_translate])
  -- `re ρ ≥ 0` has integral `0`, so it vanishes almost everywhere, hence on a dense set.
  have h_re : ∀ᵐ g ∂μ.cosetMeasure (κ.prod ν) i, (ρ g).re = 0 :=
    (integral_eq_zero_iff_of_nonneg hρ_nonneg hρ_int.re).1
      ((integral_re hρ_int).trans (congrArg Complex.re h_zero))
  have h_ae : ∀ᵐ g ∂μ, (ρ g).re = 0 :=
    (ae_cosetMeasure_iff hi (measurableSet_eq_fun (Complex.measurable_re.comp hρ)
      measurable_const) fun k g ↦ by simp only [Function.comp_apply, hρ_inv]).1 h_re
  exact mem_closure_iff_frequently.1 (Measure.dense_of_ae h_ae g₀) hρ_ne

end Product

/-! ### Vanishing of quotient integrals by averaging or by a twist -/

section Vanishing

variable {G V : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
  (μ : Measure G) [μ.IsHaarMeasure] {Γ : Subgroup G} [DiscreteTopology Γ] {F : G → V}

/-- **Vanishing by a mean.** Let `Γ ⊂ H ⊂ G` with `H` closed, and `F` continuous and left
`Γ`-invariant. Let `κ` be a probability measure on `C` and `t x b ∈ H` elements, measurable in `b`,
such that right translation by `t x b` multiplies a left Haar measure `ν` of `H` by `d`, and
`∫ F (s t(x, b) x) dκ(b) = a F (s x)` for all `s ∈ H` and `x ∈ G`. If `a ≠ d`, then
`∫_{Γ\G} F = 0`. -/
theorem integral_cutoffMeasure_eq_zero_of_mean (hF : Continuous F)
    (hF_inv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) {H : Subgroup G} (hH : IsClosed (H : Set G))
    (hΓH : Γ ≤ H) (ν : Measure H) [ν.IsHaarMeasure] {C : Type*} [MeasurableSpace C] (κ : Measure C)
    [IsProbabilityMeasure κ] (t : G → C → H) (ht : ∀ x, Measurable (t x)) (d : ℝ≥0)
    (h_scale : ∀ x b, ν.map (· * t x b) = d • ν) {a : ℂ} (ha : a ≠ d)
    (h_mean : ∀ (s : H) (x : G), ∫ b, F (↑(s * t x b) * x) ∂κ = a • F (s * x)) :
    ∫ g, F g ∂Γ.cutoffMeasure μ = 0 := by
  -- If the integral is not zero, unfolding along `H` gives `x` for which the integral `I` of
  -- `s ↦ F (s x)` over `Γ \ H` is not zero; integrating `F (s t(x, b) x)` over `s` and `b` in both
  -- orders gives `a I = d I`.
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : MeasurableSMul₂ H G := ⟨(continuous_subtypeVal.comp continuous_fst).mul
    continuous_snd |>.measurable⟩
  obtain ⟨β, hβ⟩ := (inferInstance : HasOrbitCutoff ν.inv G).exists_isOrbitCutoff
  contrapose! ha with h_ne
  borelize V
  let Λ : Subgroup H := Γ.subgroupOf H
  let σ : Measure H := Λ.cutoffMeasure ν
  have h_unfold :
      MeasurePreserving (fun p : G × H ↦ (p.2 : G) * p.1) ((μ.withDensity β).prod ν) μ := by
    have h_one (x : G) : ∫⁻ h : H, β (h * x) ∂ν.inv = 1 := hβ.lintegral_smul x
    simpa [h_one, Subgroup.smul_def] using
      measurePreserving_smul_prod_withDensity (ν := ν) (μ := μ) hβ.measurable
  have h_integral_eq : ∫ g, F g ∂Γ.cutoffMeasure μ = ∫ x, ∫ s, F (s * x) ∂σ ∂μ.withDensity β :=
    (integral_cutoffMeasure_stages Λ μ ν (fun x ↦ x) H.subtype_injective h_unfold
      (map_subgroupOf_eq_of_le hΓH) hF.measurable hF_inv (.of_integral_ne_zero h_ne)).2
  obtain ⟨x, hx⟩ : ∃ x : G, ∫ s, F (s * x) ∂σ ≠ 0 :=
    exists_ne_zero_of_integral_ne_zero (by rwa [← h_integral_eq])
  -- right translation by `t x b` multiplies the measure of `Γ \ H` by `d`
  -- supplied explicitly: instance search for it exhausts its budget in this context
  have : HasOrbitCutoff (count : Measure Λ) H := hasOrbitCutoff_of_properSMul
  have h_dist (b : C) :
      IdentDistrib (fun s : H ↦ F (s * t x b * x)) (fun s : H ↦ F (s * x)) σ (d • σ) := by
    simpa [σ, cutoffMeasure_def, ← coe_nnreal_smul, withDensity_smul_measure, Function.comp_def]
      using identDistrib_cutoffMeasure_comp (.id (count : Measure Λ)) (F := fun s : H ↦ F (s * x))
        ⟨measurable_mul_const (t x b), h_scale x b⟩ (fun γ s ↦ smul_mul_assoc γ s (t x b))
        (by fun_prop) fun γ s ↦ by
          simpa [Subgroup.smul_def, mul_assoc] using hF_inv γ γ.property (s * x)
  have h_prod : Integrable (uncurry fun (s : H) b ↦ F (s * t x b * x)) (σ.prod κ) := by
    have h_slice (b : C) : Integrable (fun s : H ↦ F (s * t x b * x)) σ :=
      (h_dist b).integrable_iff.2 (Integrable.of_integral_ne_zero hx).smul_measure_nnreal
    rw [integrable_prod_iff' (by fun_prop)]
    simp [h_slice, fun b ↦ (h_dist b).norm.integral_eq]
  apply smul_left_injective ℂ hx
  calc a • ∫ s, F (s * x) ∂σ
      = ∫ s, ∫ b, F (s * t x b * x) ∂κ ∂σ := by simp [← h_mean, ← integral_smul a]
    _ = ∫ b, ∫ s, F (s * t x b * x) ∂σ ∂κ := integral_integral_swap h_prod
    _ = (d : ℂ) • ∫ s, F (s * x) ∂σ := by simp [(h_dist _).integral_eq, NNReal.smul_def]

/-- **Vanishing by a twist.** Let `F` be continuous and left `Γ`-invariant. If left translation by
some `u` multiplies `F` by a constant `c ≠ 1` with `|c| = 1`, then `∫_{Γ\G} F = 0`. -/
theorem integral_cutoffMeasure_eq_zero_of_twist (hF : Continuous F)
    (hF_inv : ∀ γ ∈ Γ, ∀ g, F (γ * g) = F g) {u : G} {c : ℂ} (hc : ‖c‖ = 1) (hc_ne : c ≠ 1)
    (hu : ∀ y, F (u * y) = c • F y) : ∫ g, F g ∂Γ.cutoffMeasure μ = 0 := by
  -- Apply the mean criterion to the Dirac mass at `u` and the closed subgroup `S` of the left
  -- translations preserving the defect `F (s u y) - c F (s y)`; it contains `Γ` and `u`.
  let defect (s y : G) : ℝ := dist (F (s * u * y)) (c • F (s * y))
  let S : Subgroup G :=
    { carrier := {s | ∀ r y, defect (s * r) y = defect r y}
      one_mem' := by simp
      mul_mem' := fun {r s} hr hs t y ↦ by rw [mul_assoc, hr, hs]
      inv_mem' := fun {s} hs t y ↦ by simpa using (hs (s⁻¹ * t) y).symm }
  have hS : IsClosed (S : Set G) := by
    -- the carrier of `S` is the set defining it, an intersection of closed sets
    change IsClosed {s : G | ∀ r y, defect (s * r) y = defect r y}
    simp only [ofPred_forall]
    exact isClosed_iInter fun r ↦ isClosed_iInter fun y ↦ isClosed_eq (by fun_prop) continuous_const
  have hΓS : Γ ≤ S := fun γ hγ r y ↦ by simp [defect, mul_assoc, hF_inv γ hγ]
  have huS : u ∈ S := fun r y ↦ by simp [defect, mul_assoc, hu, dist_smul₀, hc]
  have h_twist (s : S) (x : G) : F (s * u * x) = c • F (s * x) := by
    simpa [defect, hu] using s.property 1 x
  have : LocallyCompactSpace S := hS.locallyCompactSpace
  have : SecondCountableTopology S := TopologicalSpace.Subtype.secondCountableTopology (S : Set G)
  -- right translation by `u` scales the Haar measure of `S` by some `d ≥ 0`, and `c ≠ d`
  obtain ⟨d, hd⟩ : ∃ d : ℝ≥0, (haar : Measure S).map (· * ⟨u, huS⟩) = d • haar :=
    ⟨_, isMulLeftInvariant_eq_smul _ haar⟩
  have hcd : c ≠ d := fun h ↦ hc_ne (by simpa [h] using hc)
  exact integral_cutoffMeasure_eq_zero_of_mean μ hF hF_inv hS hΓS haar (dirac u)
    (fun _ _ ↦ ⟨u, huS⟩) (fun _ ↦ measurable_const) d (fun _ _ ↦ hd) hcd
    fun s x ↦ by simpa using h_twist s x

end Vanishing

end Subgroup

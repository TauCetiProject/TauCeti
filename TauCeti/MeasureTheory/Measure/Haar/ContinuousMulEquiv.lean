/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
-- Proof-only: a product measure is right invariant iff both factors are.
import TauCeti.MeasureTheory.Group.Measure

/-!
# Haar measures and isomorphisms of topological groups

Let `e : G ≃ₜ* H` be an isomorphism of topological groups, with `H` second countable and locally
compact. The pushforward along `e` of a Haar measure on `G` is a Haar measure on `H`, so by
uniqueness of Haar measure `e` carries any Haar measure `ν` on `G` to a positive multiple of any
Haar measure `μ` on `H`. Consequently a property of a subgroup and a Haar measure that does not
depend on the Haar measure, such as being a lattice, holds for a subgroup `Γ` of `G` exactly when
it holds for `e(Γ)`, as soon as `e` and its inverse transport it for the image measures.

If `G = G₁ × G₂` with both factors second countable and locally compact, and every Haar measure
on `H` is right invariant (`H` is unimodular), then so is every Haar measure on `G₁` and on `G₂`:
the product `ν₁ × ν₂` is right invariant, as its pushforward is, and the factors of a right
invariant product are right invariant.

## Main results

* `ContinuousMulEquiv.exists_measurePreserving_smul`: `e` carries `ν` to `c • μ` for some
  `c > 0`. The additive version is `ContinuousAddEquiv.exists_measurePreserving_smul`.
* `ContinuousMulEquiv.map_iff_of_isHaarMeasure`: the transport principle for properties of a
  subgroup that do not depend on the Haar measure. The additive version is
  `ContinuousAddEquiv.map_iff_of_isAddHaarMeasure`.
* `ContinuousMulEquiv.exists_integral_eq_smul_integral_comp`: hence `∫ f dμ = c • ∫ f ∘ e dν`
  for one `c > 0` and every `f`. The additive version is
  `ContinuousAddEquiv.exists_integral_eq_smul_integral_comp`.
* `ContinuousMulEquiv.exists_integral_eq_smul_integral_fst`: integrals on `G₁ × G₂ ≃ₜ* H` of
  integrable functions supported on a translate `G₁ × t₀ · K` (with `K` nonempty and open)
  and constant in the second coordinate along the translate reduce to integrals on `G₁` up to a
  positive constant. The additive version is
  `ContinuousAddEquiv.exists_integral_eq_smul_integral_fst`.
* `ContinuousMulEquiv.isMulRightInvariant_of_prod`: the factors of a group isomorphic to a
  unimodular group are unimodular. The additive version is
  `ContinuousAddEquiv.isAddRightInvariant_of_prod`.
* `MulEquiv.map_subgroupCongr_haar`: the identification `H ≃* K` of equal subgroups carries the
  Haar measure of `H` to that of `K`. The additive version is
  `AddEquiv.map_addSubgroupCongr_addHaar`.

## Attribution

Extracted from `New.Grading.exists_measurePreserving_besselProdEquiv` and
`New.Grading.isMulRightInvariant_haar_besselReal` in
`src/Lib/Weil/Periods/RealAndFinitePoints.lean` of leanprover-community/riemann-hypothesis at
commit `bc0e48a9c6` (Apache 2.0, Copyright 2026 Anthropic, PBC), which descends from
https://github.com/lsernau/grh-lean, where they are stated for the adelic Bessel group only.
`ContinuousMulEquiv.exists_integral_eq_smul_integral_comp` is extracted from
`New.Filling.Fits.exists_integral_pi_eq` in `src/New/Spanning/Unfolding/BesselFormula.lean` of the
same repository, stated there for the real points of a Bessel group and a product of local groups.
`ContinuousMulEquiv.exists_integral_eq_smul_integral_fst` is adapted from
`New.Grading.exists_integral_eq_mul_integral_besselReal` in
`src/Lib/Weil/Periods/RealAndFinitePoints.lean` of the same repository.
-/

public section

open MeasureTheory MeasureTheory.Measure

namespace ContinuousMulEquiv

variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MeasurableSpace H]
  [BorelSpace H]

/-- An isomorphism of topological groups `e : G ≃ₜ* H` carries a Haar measure `ν` on `G` to
`c • μ` for a Haar measure `μ` on `H` and some `c > 0`. -/
@[to_additive exists_measurePreserving_smul /-- An isomorphism of topological additive groups
`e : G ≃ₜ+ H` carries an additive Haar measure `ν` on `G` to `c • μ` for an additive Haar measure
`μ` on `H` and some `c > 0`. -/]
theorem exists_measurePreserving_smul [LocallyCompactSpace H] [SecondCountableTopology H]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
    [BorelSpace G] (e : G ≃ₜ* H) (ν : Measure G) (μ : Measure H) [ν.IsHaarMeasure]
    [μ.IsHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ MeasurePreserving e ν (c • μ) :=
  have : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν
  ⟨haarScalarFactor (ν.map e) μ, haarScalarFactor_pos_of_isHaarMeasure _ _,
    e.continuous.measurable, isMulLeftInvariant_eq_smul _ μ⟩

/-- **Transport of properties independent of the Haar measure.** Let `P` and `P'` be properties of
a subgroup and a measure, on `G` and on `H`, such as being a lattice. If an isomorphism `e` and
its inverse transport them for the image measures (`map`, `map_symm`), and neither depends on the
choice of Haar measure (`congr`, `congr'`), then `P'` holds for `e(Γ)` exactly when `P` holds for
`Γ`, for arbitrary Haar measures on the two groups. The countability and compactness assumptions
are made on `G` only, and are available on `H` in `congr'`. -/
@[to_additive /-- **Transport of properties independent of the additive Haar measure.** Let `P` and
`P'` be properties of an additive subgroup and a measure, on `G` and on `H`. If an isomorphism `e`
and its inverse transport them for the image measures (`map`, `map_symm`), and neither depends on
the choice of additive Haar measure (`congr`, `congr'`), then `P'` holds for `e(Γ)` exactly when `P`
holds for `Γ`, for arbitrary additive Haar measures on the two groups. The countability and
compactness assumptions are made on `G` only, and are available on `H` in `congr'`. -/]
theorem map_iff_of_isHaarMeasure {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [LocallyCompactSpace G] [SecondCountableTopology G]
    (e : G ≃ₜ* H) {Γ : Subgroup G} {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure H}
    [ν.IsHaarMeasure] {P : Subgroup G → Measure G → Prop} {P' : Subgroup H → Measure H → Prop}
    (map : P Γ μ → P' (Γ.map (e : G →* H)) (μ.map e))
    (map_symm : P' (Γ.map (e : G →* H)) ν →
      P ((Γ.map (e : G →* H)).map (e.symm : H →* G)) (ν.map e.symm))
    (congr : ∀ {ρ : Measure G} [ρ.IsHaarMeasure], P Γ ρ → P Γ μ)
    (congr' : ∀ [LocallyCompactSpace H] [SecondCountableTopology H] {ρ : Measure H}
      [ρ.IsHaarMeasure], P' (Γ.map (e : G →* H)) ρ → P' (Γ.map (e : G →* H)) ν) :
    P' (Γ.map (e : G →* H)) ν ↔ P Γ μ := by
  have : LocallyCompactSpace H := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology H := e.symm.toHomeomorph.secondCountableTopology
  have := e.isHaarMeasure_map μ
  have := e.symm.isHaarMeasure_map ν
  have he : (Γ.map (e : G →* H)).map (e.symm : H →* G) = Γ :=
    (Subgroup.map_symm_eq_iff_map_eq (e := e.toMulEquiv) Γ).mpr rfl
  exact ⟨fun h ↦ congr (he ▸ map_symm h), fun h ↦ congr' (map h)⟩

/-- An isomorphism of topological groups `e : G ≃ₜ* H` changes integrals against Haar measures
`ν` on `G` and `μ` on `H` by one positive constant: `∫ f dμ = c • ∫ f ∘ e dν` for every `f`. -/
@[to_additive exists_integral_eq_smul_integral_comp /-- An isomorphism of topological additive
groups `e : G ≃ₜ+ H` changes integrals against additive Haar measures `ν` on `G` and `μ` on `H` by
one positive constant: `∫ f dμ = c • ∫ f ∘ e dν` for every `f`. -/]
theorem exists_integral_eq_smul_integral_comp [LocallyCompactSpace H]
    [SecondCountableTopology H] {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (e : G ≃ₜ* H) (ν : Measure G) (μ : Measure H)
    [ν.IsHaarMeasure] [μ.IsHaarMeasure] :
    ∃ c : NNReal, 0 < c ∧ ∀ {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (f : H → F),
      ∫ x, f x ∂μ = c • ∫ g, f (e g) ∂ν := by
  obtain ⟨c, hc, hmp⟩ := e.exists_measurePreserving_smul ν μ
  refine ⟨c⁻¹, inv_pos.2 hc, fun f ↦ ?_⟩
  rw [hmp.integral_comp e.toHomeomorph.measurableEmbedding, integral_smul_nnreal_measure,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

omit [IsTopologicalGroup H] in
/-- **Integrals on `G₁ × G₂ ≃ₜ* H` of functions supported on a translate `G₁ × t₀ · K` and
constant in the second coordinate along it.**
Let `μ` and `ν₁` be Haar measures on `H` and `G₁`, and let `K` be a nonempty open set in `G₂`.
There is a constant `c > 0` such that for every `t₀ : G₂`, every normed space `W` over `ℝ`, and
every integrable `f : H → W` with `f (e (g, t₀ * t)) = 1_K(t) • a g`, the function `a` is
`ν₁`-integrable and `∫ r, f r ∂μ = c • ∫ g, a g ∂ν₁`. -/
@[to_additive exists_integral_eq_smul_integral_fst
  /-- **Integrals on `G₁ × G₂ ≃ₜ+ H` of functions supported on a translate `G₁ × (t₀ + K)` and
constant in the second coordinate along it.**
Let `μ` and `ν₁` be additive Haar measures on `H` and `G₁`, and let `K` be a nonempty open set in
`G₂`. There is a constant `c > 0` such that for every `t₀ : G₂`, every normed space `W` over
`ℝ`, and every integrable `f : H → W` with `f (e (g, t₀ + t)) = 1_K(t) • a g`, the function `a` is
`ν₁`-integrable and `∫ r, f r ∂μ = c • ∫ g, a g ∂ν₁`. -/]
theorem exists_integral_eq_smul_integral_fst {G₁ G₂ : Type*}
    [Group G₁] [TopologicalSpace G₁] [IsTopologicalGroup G₁]
    [LocallyCompactSpace G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁]
    [Group G₂] [TopologicalSpace G₂] [IsTopologicalGroup G₂]
    [LocallyCompactSpace G₂] [SecondCountableTopology G₂]
    (e : G₁ × G₂ ≃ₜ* H) (μ : Measure H) [μ.IsHaarMeasure]
    (ν₁ : Measure G₁) [ν₁.IsHaarMeasure] {K : Set G₂} (hKne : K.Nonempty)
    (hKo : IsOpen K) :
    ∃ c : ℝ, 0 < c ∧ ∀ {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] (t₀ : G₂)
      {f : H → W} {a : G₁ → W},
      (∀ g t, f (e (g, t₀ * t)) = K.indicator (fun _ ↦ (1 : ℝ)) t • a g) →
      Integrable f μ → Integrable a ν₁ ∧ ∫ r, f r ∂μ = c • ∫ g, a g ∂ν₁ := by
  borelize G₂
  have : IsTopologicalGroup H :=
    e.symm.toHomeomorph.isInducing.isTopologicalGroup e.symm.toMonoidHom
  have : LocallyCompactSpace H := e.symm.toHomeomorph.isClosedEmbedding.locallyCompactSpace
  have : SecondCountableTopology H := e.symm.toHomeomorph.secondCountableTopology
  obtain ⟨κ, hκ, hmp⟩ := e.exists_measurePreserving_smul (ν₁.prod haar) μ
  have hK₀ : (haar : Measure G₂) K ≠ 0 := hKo.measure_ne_zero haar hKne
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  -- If `K` has infinite measure, integrability forces `a = 0` almost everywhere, and `c = 1` works.
  refine ⟨if (haar : Measure G₂) K = ⊤ then 1 else (κ⁻¹ : NNReal) * (haar : Measure G₂).real K, ?_,
    fun {W} _ _ t₀ f a hfa hf ↦ ?_⟩
  · split_ifs with hK
    exacts [one_pos, mul_pos (by exact_mod_cast inv_pos.2 hκ) (ENNReal.toReal_pos hK₀ hK)]
  set τ := e (1, t₀)
  have hprod (p : G₁ × G₂) :
      f (τ * e p) = K.indicator (fun _ ↦ (1 : ℝ)) p.2 • a p.1 := by
    rw [← map_mul, Prod.mk_mul_mk, one_mul, hfa]
  have hint : Integrable (fun p : G₁ × G₂ ↦
      K.indicator (fun _ ↦ (1 : ℝ)) p.2 • a p.1) (ν₁.prod haar) := by
    simpa only [Function.comp_def, hprod] using
      (hmp.integrable_comp_emb hemb).2 (hf.comp_mul_left τ).smul_measure_nnreal
  obtain ⟨t, ht, hslice⟩ :=
    exists_mem_of_measure_ne_zero_of_ae hK₀ (ae_restrict_of_ae hint.prod_left_ae)
  refine ⟨by simpa [ht] using hslice, ?_⟩
  have hcalc : ∫ r, f r ∂μ = ((κ⁻¹ : NNReal) * (haar : Measure G₂).real K : ℝ) • ∫ g, a g ∂ν₁ := by
    calc ∫ r, f r ∂μ = ∫ r, f (τ * r) ∂μ := (integral_mul_left_eq_self f τ).symm
      _ = (κ⁻¹ : NNReal) • ∫ p, K.indicator (fun _ ↦ (1 : ℝ)) p.2 • a p.1 ∂ν₁.prod haar := by
          rw [← inv_smul_smul₀ hκ.ne' μ, integral_smul_nnreal_measure, ← hmp.integral_comp hemb]
          simp [hprod]
      _ = _ := by
          rw [← integral_prod_swap]
          simp only [Prod.snd_swap, Prod.fst_swap, integral_prod_smul, NNReal.smul_def,
            integral_indicator_const _ hKo.measurableSet, smul_eq_mul, mul_one, mul_smul]
  split_ifs with hK
  · have ha : a =ᵐ[ν₁] 0 := by
      filter_upwards [hint.prod_right_ae] with g hg
      by_contra hag
      have hK1 := (integrable_indicator_iff hKo.measurableSet).1 ((integrable_smul_const hag).1 hg)
      exact (((integrableOn_const_iff (by simp)).1 hK1).resolve_left (by simp)).ne hK
    rw [hcalc, integral_eq_zero_of_ae ha, smul_zero, smul_zero]
  · exact hcalc

/-- If `G₁ × G₂ ≃ₜ* H` and every Haar measure on `H` is right invariant, then so is every Haar
measure on `G₁` and on `G₂`. -/
@[to_additive isAddRightInvariant_of_prod /-- If `G₁ × G₂ ≃ₜ+ H` and every additive Haar
measure on `H` is right invariant, then so is every additive Haar measure on `G₁` and on `G₂`. -/]
theorem isMulRightInvariant_of_prod {G₁ G₂ : Type*} [Group G₁] [TopologicalSpace G₁]
    [IsTopologicalGroup G₁] [LocallyCompactSpace G₁] [SecondCountableTopology G₁]
    [MeasurableSpace G₁] [BorelSpace G₁] [Group G₂] [TopologicalSpace G₂]
    [IsTopologicalGroup G₂] [LocallyCompactSpace G₂] [SecondCountableTopology G₂]
    [MeasurableSpace G₂] [BorelSpace G₂] (e : G₁ × G₂ ≃ₜ* H)
    (hH : ∀ (μ : Measure H) [μ.IsHaarMeasure], μ.IsMulRightInvariant)
    (ν₁ : Measure G₁) (ν₂ : Measure G₂) [ν₁.IsHaarMeasure] [ν₂.IsHaarMeasure] :
    ν₁.IsMulRightInvariant ∧ ν₂.IsMulRightInvariant := by
  have : ((ν₁.prod ν₂).map e).IsHaarMeasure := e.isHaarMeasure_map _
  have := hH ((ν₁.prod ν₂).map e)
  have hemb : MeasurableEmbedding e := e.toHomeomorph.measurableEmbedding
  have : (ν₁.prod ν₂).IsMulRightInvariant := by
    rw [← hemb.comap_map (ν₁.prod ν₂)]
    exact IsMulRightInvariant.comap _ (f := e.toMulEquiv.toMonoidHom) hemb
  obtain ⟨U, -, -, hU₀, hU⟩ := ν₁.exists_subset_measure_lt_top MeasurableSet.univ
    (measure_univ_pos.2 (NeZero.ne _))
  obtain ⟨W, -, -, hW₀, hW⟩ := ν₂.exists_subset_measure_lt_top MeasurableSet.univ
    (measure_univ_pos.2 (NeZero.ne _))
  exact (isMulRightInvariant_prod_iff (fun a ↦ (measurable_mul_const a).aemeasurable)
    (fun b ↦ (measurable_mul_const b).aemeasurable) ⟨U, hU₀.ne', hU.ne⟩ ⟨W, hW₀.ne', hW.ne⟩).1 this

end ContinuousMulEquiv

namespace MulEquiv

/-- The Haar measure of a subgroup is carried to the Haar measure of an equal subgroup by
`MulEquiv.subgroupCongr`. -/
@[to_additive (attr := simp) /-- The additive Haar measure of an additive subgroup is carried to
the additive Haar measure of an equal additive subgroup by `AddEquiv.addSubgroupCongr`. -/]
theorem map_subgroupCongr_haar {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {H K : Subgroup G}
    [LocallyCompactSpace H] [LocallyCompactSpace K] (h : H = K) :
    (haar : Measure H).map (MulEquiv.subgroupCongr h) = haar := by
  subst h
  exact map_id

end MulEquiv

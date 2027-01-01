/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Count
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.EMetricSpace.Defs
public import TauCeti.Analysis.Normed.Operator.LinearIsometryEquiv.Prod
public import TauCeti.MeasureTheory.Measure.Typeclasses.Finite
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import TauCeti.MeasureTheory.Measure.Atom
import TauCeti.MeasureTheory.Measure.Prod.Extension
import TauCeti.MeasureTheory.Measure.Typeclasses.NoAtoms

/-!
# Marginal masses and sections of product measures

For a measure `π` on `α × β` with measurable singletons, the mass that the first marginal
`π.map Prod.fst` gives to a point `x` is the sum of the masses of the points `(x, y)` of the row
over `x`, when `β` is finite, and symmetrically for the second marginal. Mathlib records this for
the extended masses (`MeasureTheory.measure_preimage_fst_singleton_eq_sum`); this file states it
for the real masses `Measure.real`. Restricting the first factor to a measurable set `s` restricts
the product to `s ×ˢ univ` when only the second factor is s-finite
(`MeasureTheory.Measure.restrict_prod_eq_prod_univ_of_measurableSet`), and symmetrically for the
second factor (`MeasureTheory.Measure.prod_restrict_eq_univ_prod_of_measurableSet`,
`MeasureTheory.Measure.ae_prod_restrict_iff`). A set of zero
first-marginal mass carries no mass in any rectangle over it
(`MeasureTheory.Measure.measure_prod_eq_zero_of_fst_eq_zero`). The graph
`{z | z.2 = f z.1}` of a measurable function is null for `μ.prod ν` whenever `ν` gives no mass to
points (`MeasureTheory.Measure.prod_graph_eq_zero`). More generally, for an s-finite second factor
the graph has measure `∑' y, μ (f ⁻¹' {y}) * ν {y}` (`MeasureTheory.Measure.prod_graph`), and the
diagonal carries mass `∑' x, μ {x} * ν {x}` (`MeasureTheory.Measure.prod_diagonal`, with real-valued
counterparts `MeasureTheory.Measure.hasSum_prod_real_diagonal` and
`MeasureTheory.Measure.prod_real_diagonal` for finite measures). In particular a finite measure
has no atoms exactly when `∑' x, μ.real {x} ^ 2 = 0`
(`MeasureTheory.Measure.tsum_measureReal_singleton_sq_eq_zero_iff`).
For a probability measure `μ`, the pairs with a coordinate in a set `s` have `μ.prod μ`-measure
at most `2 * μ s` (`MeasureTheory.Measure.prod_self_union_le_two_mul`). Weighting by a function
of the first coordinate commutes with taking the first marginal (`fst_withDensity`).
A binary product of absolutely continuous measures has the product of their Radon–Nikodym
derivatives as its density (`MeasureTheory.Measure.prod_eq_withDensity_mul_rnDeriv`).
Projecting a measurable restriction of a product weights the first factor by the masses of
its vertical sections (`map_fst_restrict_prod_eq_withDensity`). Rectangle bounds also give
finite masses of rectangles with sides of finite measure
(`MeasureTheory.Measure.prod_prod_ne_top`), finite interval-selection masses and a
local-finiteness criterion for projected restrictions away from an initial endpoint.

For any measure `μ` and a countable `ι`, the product `μ ⊗ count` with counting measure is the
sum of the images of `μ` under the slices `x ↦ (x, i)`
(`MeasureTheory.Measure.prod_count_eq_sum_map`), and, when singletons of `ι` are measurable,
its restriction to `univ ×ˢ {i}` is the image under the `i`-th slice
(`MeasureTheory.Measure.restrict_prod_count_univ_prod_singleton`).
Hence each slice is quasi-measure-preserving
(`MeasureTheory.quasiMeasurePreserving_prodMk_right_count`), a property holds
`μ ⊗ count`-almost everywhere exactly when it holds on almost every point of every slice
(`MeasureTheory.ae_prod_count_iff`), and the integral of an almost everywhere measurable
nonnegative function is the sum of the integrals of its slices
(`MeasureTheory.lintegral_prod_count`). A product of counting measures gives mass one to every
point (`MeasureTheory.Measure.count_prod_count_singleton`,
`MeasureTheory.Measure.count_prod_count_real_singleton`).
Partitioning an arbitrary measure on `X × ι` into countable singleton slices `univ ×ˢ {i}` and
projecting onto `X` sums back to `μ.map Prod.fst`
(`sum_map_fst_restrict_univ_prod_singleton`).

If the pushforward of a product `(μ.map Z).prod ρ` along `(z, t) ↦ (z, f z t)` is the joint law of
`(Z, X)` for a nonzero finite `μ`, then `ρ` is a probability measure
(`MeasureTheory.Measure.isProbabilityMeasure_of_map_prod_eq`). If such a coding `g` has a joint law
with its base point invariant under a measurable involution `sw` of the base and the swap of the
pair, then coding at the swapped base point and swapping the output has the same joint law
(`MeasureTheory.Measure.map_prod_swap_apply_eq`).

It also records that almost every section of an almost-everywhere measurable function on a
product `μ.prod ν` is almost-everywhere measurable (`AEMeasurable.prodMk_left`), the counterpart of
Mathlib's `MeasureTheory.AEStronglyMeasurable.prodMk_left`. An almost-everywhere property on a
product holds in almost every section in either coordinate order
(`MeasureTheory.Measure.ae_ae_snd_of_ae_prod`). For a null measurable predicate, holding almost
everywhere on the product is equivalent to holding in almost every section
(`MeasureTheory.Measure.ae_prod_iff_ae_ae₀`), so the two iterated quantifiers commute
(`MeasureTheory.Measure.ae_ae_comm₀`).
For a countable first factor with measurable singletons, the converse is characterized by
`MeasureTheory.Measure.aemeasurable_uncurry_prod_iff`. Mapping an indexed family over a product
then gives a measure bind (`MeasureTheory.Measure.map_uncurry_prod_eq_bind_map`), with evaluation
specializations for function-valued and product laws.
Almost-everywhere properties of the two factors hold jointly at the two coordinates of almost
every point of the product (`MeasureTheory.Measure.ae_prod_fst_and_snd`).

`MeasureTheory.MeasurePreserving.prodMap_of_sfinite_imp` combines measure-preserving maps
on both factors when s-finiteness of the right measure is reflected, using Mathlib’s
`MeasureTheory.Measure.map_prod_map`. `MeasureTheory.MeasurePreserving.prod_param` extends a
measure-preserving map `φ : X × Γ → Z` by an s-finite parameter space `(Y, m)` (adapted from
`New.Exchange.measurePreserving_prod_parameters` in
`src/Lib/SiegelWeil/Tower/FiniteTateIntegral.lean` of grh-lean,
https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC).

A product with an s-finite left measure is s-finite (`Measure.sFinite_prod_of_sFinite_left`),
including when the right measure is not s-finite and the product is zero.

The map `((x, i), (y, j)) ↦ (x, y)` pushes `(μ ⊗ ρ) ⊗ (ν ⊗ σ)` forward to
`ρ(γ) σ(δ) • (μ ⊗ ν)` for s-finite `ν`, `ρ` and `σ`
(`MeasureTheory.Measure.map_prodMap_fst_fst`), so it is quasi-measure-preserving onto `μ ⊗ ν`
(`MeasureTheory.Measure.quasiMeasurePreserving_prodMap_fst_fst`), even when `ρ` or `σ` is
infinite.

Exchanging the first two factors of a triple product `(a, (b, c)) ↦ (b, (a, c))` carries
`μ.prod (ν.prod ξ)` to `ν.prod (μ.prod ξ)` when the two exchanged factors are s-finite
(`MeasureTheory.measurePreserving_prodLeftComm`). Exchanging the last two factors
`((a, b), c) ↦ ((a, c), b)` carries `(μ.prod ν).prod ξ` to `(μ.prod ξ).prod ν` for all measures
(`MeasureTheory.measurePreserving_prodRightComm`): extending a probability space first by
`ν` and then by `ξ` is the same as extending it in the opposite order. The four-way commutativity
`((a, b), (c, d)) ↦ ((a, c), (b, d))` carries `(μa.prod μb).prod (μc.prod μd)` to
`(μa.prod μc).prod (μb.prod μd)` when the two exchanged factors are s-finite
(`MeasureTheory.measurePreserving_prodProdProdComm`).

Finally, for a measurable map `f` into an additive group, the law of `f z.1 - f z.2` under
`μ.prod μ` is symmetric (`MeasureTheory.Measure.map_neg_map_sub_prod_self`): swapping the two
identical factors negates the difference.

The symmetric difference of the cylinders over `s` in the first coordinate and over `t` in the
second has `μ.prod ν`-mass `μ s * ν tᶜ + μ sᶜ * ν t`
(`MeasureTheory.Measure.prod_symmDiff_preimage_fst_snd`).

If the second factor has a negation-invariant law, negating the second coordinate exactly when
the first satisfies a measurable predicate preserves the product measure
(`MeasureTheory.Measure.measurePreserving_prod_skew_neg`). The reflection `(x, y) ↦ (-x, y)` of a
product of normed groups preserves `μ.prod ν` when the first factor is negation-invariant
(`LinearIsometryEquiv.measurePreserving_negFst`). For real-valued coordinates, the quotient
`z.1 / z.2` has the same law as `z.1 / |z.2|` when the numerator's law is reflection invariant
(`MeasureTheory.Measure.map_div_prod_eq_map_div_abs`).

A coupling that moves almost every point by less than `r` and is carried in its second marginal
by a set `s` gives no first-marginal mass to a point at distance at least `r` from every point of
`s` (`MeasureTheory.measure_fst_singleton_eq_zero_of_ae_edist_lt`). Taking the first marginal
commutes with scalar multiplication (`MeasureTheory.Measure.fst_smul`). If the first marginal is
finite on compact sets, then so is every cylinder `K ×ˢ univ` over a compact set `K`
(`MeasureTheory.Measure.measure_prod_univ_lt_top_of_isFiniteMeasureOnCompacts_fst`). On an
`R1Space` with measurable open sets the converse holds
(`MeasureTheory.Measure.isFiniteMeasureOnCompacts_fst_iff`).

Projecting the graph pushforward along `(T, id)` onto the second coordinate recovers the original
measure (`MeasureTheory.Measure.snd_map_prodMk_id₀` and `MeasureTheory.Measure.snd_map_prodMk_id`).

Product-measure equality cancels a factor admitting a set of finite positive measure
(`MeasureTheory.Measure.eq_of_prod_eq_right`, `MeasureTheory.Measure.eq_of_prod_eq_left`), yielding
single-factor invariance from product pushforward invariance
(`MeasureTheory.Measure.map_eq_self_of_prod_map_left`,
`MeasureTheory.Measure.map_eq_self_of_prod_map_right`).

The image of `ν` under `x ↦ (x, c)` gives a rectangle `A × L` the mass `ν A` when `c ∈ L` and `0`
otherwise (`MeasureTheory.Measure.map_prodMk_const_apply_prod`).

For a measurable relation, suppose that each forward fiber over `A` lies in `B` and
has measure at least `a`. If each reverse fiber has measure at most `b`, then
`a * μ A ≤ b * ν B` (`MeasureTheory.mul_measure_le_of_fiber_bounds`). The sets
`A` and `B` need not be measurable.
If neither factor charges points, almost every point of a subset of a closed rectangle
`Set.Icc a b ×ˢ Set.Icc c d` lies in the open rectangle `Set.Ioo a b ×ˢ Set.Ioo c d`
(`MeasureTheory.ae_restrict_mem_Ioo_prod_Ioo`).

A product `μ.prod ν` of σ-finite measures has no atoms when `ν` has none
(`MeasureTheory.Measure.prod.instNoAtoms_snd`): the second marginal of the product on a set of
finite mass is absolutely continuous with respect to `ν`. Adjoining an atomless probability factor,
such as the unit interval, therefore makes any σ-finite measure space atomless.
-/

public section

open scoped ENNReal

namespace MeasureTheory.MeasurePreserving

/-- Measure-preserving maps on both factors preserve the product if s-finiteness of the target
right measure implies s-finiteness of the source right measure. In particular, this condition
holds for a self-map preserving the right measure. -/
theorem prodMap_of_sfinite_imp {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] {μ : Measure α} {μ' : Measure β}
    {ν : Measure γ} {ν' : Measure δ} {f : α → β} {g : γ → δ}
    (hf : MeasurePreserving f μ μ') (hg : MeasurePreserving g ν ν')
    (hν : SFinite ν' → SFinite ν) :
    MeasurePreserving (Prod.map f g) (μ.prod ν) (μ'.prod ν') := by
  refine ⟨hf.measurable.prodMap hg.measurable, ?_⟩
  by_cases hs : SFinite ν
  · rw [← Measure.map_prod_map _ _ hf.measurable hg.measurable, hf.map_eq, hg.map_eq]
  · have hs' : ¬ SFinite ν' := fun h ↦ hs (hν h)
    simp only [Measure.prod_eq_zero_of_not_sfinite hs, Measure.prod_eq_zero_of_not_sfinite hs',
      Measure.map_zero]

/-- Extending a measure-preserving map `φ : X × Γ → Z` by an s-finite parameter space `(Y, m)`
gives a measure-preserving map `((x, y), γ) ↦ (y, φ (x, γ))` from `(μ.prod m).prod ν` to
`m.prod ζ`. -/
theorem prod_param
    {X Y Γ Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Γ]
    [MeasurableSpace Z] {μ : Measure X} {ν : Measure Γ} {ζ : Measure Z}
    [SFinite μ] [SFinite ν]
    {φ : X × Γ → Z} (hφ : MeasurePreserving φ (μ.prod ν) ζ)
    (m : Measure Y) [SFinite m] :
    MeasurePreserving (fun p : (X × Y) × Γ ↦ (p.1.2, φ (p.1.1, p.2)))
      ((μ.prod m).prod ν) (m.prod ζ) :=
  ((MeasurePreserving.id m).prod hφ).comp <|
    (measurePreserving_prodAssoc m μ ν).comp <|
      (Measure.measurePreserving_swap (μ := μ) (ν := m)).prod (.id ν)

end MeasureTheory.MeasurePreserving

namespace MeasureTheory.Measure

/-- A binary product of measures absolutely continuous with respect to reference measures has
the product of the Radon–Nikodym derivatives as its density. The derivatives require Lebesgue
decompositions, and the second reference measure is assumed s-finite. -/
theorem prod_eq_withDensity_mul_rnDeriv {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {μ' ν' : Measure β} [HaveLebesgueDecomposition μ ν]
    [HaveLebesgueDecomposition μ' ν'] [SFinite ν'] (h : μ ≪ ν) (h' : μ' ≪ ν') :
    μ.prod μ' = (ν.prod ν').withDensity fun z ↦ μ.rnDeriv ν z.1 * μ'.rnDeriv ν' z.2 := by
  rw [← prod_withDensity (measurable_rnDeriv _ _) (measurable_rnDeriv _ _),
    withDensity_rnDeriv_eq _ _ h, withDensity_rnDeriv_eq _ _ h']

/-- The Radon–Nikodym derivative of a product of absolutely continuous measures is almost
everywhere the product of the derivatives of its factors. -/
theorem rnDeriv_prod_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ ν : Measure α} {μ' ν' : Measure β} [HaveLebesgueDecomposition μ ν]
    [HaveLebesgueDecomposition μ' ν'] [SigmaFinite ν] [SigmaFinite ν']
    (h : μ ≪ ν) (h' : μ' ≪ ν') :
    (μ.prod μ').rnDeriv (ν.prod ν') =ᵐ[ν.prod ν']
      fun z ↦ μ.rnDeriv ν z.1 * μ'.rnDeriv ν' z.2 := by
  rw [prod_eq_withDensity_mul_rnDeriv h h']
  exact rnDeriv_withDensity _ (((μ.measurable_rnDeriv ν).comp measurable_fst).mul
    ((μ'.measurable_rnDeriv ν').comp measurable_snd))

/-- An almost-everywhere property on a product holds in almost every section, with the second
coordinate chosen first. -/
theorem ae_ae_snd_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] [SFinite ν]
    {P : α × β → Prop} (h : ∀ᵐ p ∂μ.prod ν, P p) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, P (x, y) :=
  ae_ae_of_ae_prod (measurePreserving_swap.quasiMeasurePreserving.ae h)

/-- Version of `MeasureTheory.Measure.ae_prod_iff_ae_ae` for a null measurable predicate. -/
theorem ae_prod_iff_ae_ae₀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite ν] {p : α × β → Prop}
    (hp : NullMeasurableSet {z | p z} (μ.prod ν)) :
    (∀ᵐ z ∂μ.prod ν, p z) ↔ ∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p (x, y) := by
  have h : ∀ᵐ z ∂μ.prod ν, z ∈ toMeasurable (μ.prod ν) {z | p z} ↔ p z :=
    Filter.eventuallyEqSet_iff.1 hp.toMeasurable_ae_eq
  rw [← Filter.eventually_congr h, ae_prod_mem_iff_ae_ae_mem (measurableSet_toMeasurable _ _)]
  exact Filter.eventually_congr <| (ae_ae_of_ae_prod h).mono fun _ hx ↦ Filter.eventually_congr hx

/-- Version of `MeasureTheory.Measure.ae_ae_comm` for a null measurable predicate: the two
iterated almost-everywhere quantifiers may be exchanged. -/
theorem ae_ae_comm₀ {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν] {p : α → β → Prop}
    (hp : NullMeasurableSet {z : α × β | p z.1 z.2} (μ.prod ν)) :
    (∀ᵐ x ∂μ, ∀ᵐ y ∂ν, p x y) ↔ ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p x y := by
  rw [← ae_prod_iff_ae_ae₀ hp, ← ae_prod_iff_ae_ae₀ (p := fun z : β × α ↦ p z.2 z.1)
    (hp.preimage measurePreserving_swap.quasiMeasurePreserving)]
  exact ⟨measurePreserving_swap.quasiMeasurePreserving.ae,
    measurePreserving_swap.quasiMeasurePreserving.ae⟩

/-- If `P` holds `μ`-a.e. and `Q` holds `ν`-a.e., then `P z.1 ∧ Q z.2` holds for
`μ.prod ν`-a.e. `z`. -/
theorem ae_prod_fst_and_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {P : α → Prop} {Q : β → Prop}
    (hP : ∀ᵐ x ∂μ, P x) (hQ : ∀ᵐ y ∂ν, Q y) :
    ∀ᵐ z ∂μ.prod ν, P z.1 ∧ Q z.2 :=
  (quasiMeasurePreserving_fst.ae hP).and (quasiMeasurePreserving_snd.ae hQ)

/-- Partitioning a measure on `X × ι` (for a countable discrete space `ι`) into vertical singleton
slices `univ ×ˢ {i}` and projecting onto `X` recovers `μ.map Prod.fst` for every measure `μ`. -/
theorem sum_map_fst_restrict_univ_prod_singleton {X ι : Type*} [MeasurableSpace X] [Countable ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] (μ : Measure (X × ι)) :
    (Measure.sum fun i : ι ↦ (μ.restrict (Set.univ ×ˢ {i})).map Prod.fst) = μ.map Prod.fst := by
  have hunion : (⋃ i : ι, (Set.univ ×ˢ ({i} : Set ι) : Set (X × ι))) = Set.univ := by
    ext ⟨_, i⟩
    simp
  have hd : Pairwise (Function.onFun Disjoint
      fun i : ι ↦ (Set.univ ×ˢ ({i} : Set ι) : Set (X × ι))) :=
    fun _ _ hij ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦
      hij ((Set.mem_singleton_iff.mp h₁.2).symm.trans (Set.mem_singleton_iff.mp h₂.2))
  rw [← Measure.map_sum measurable_fst.aemeasurable,
    ← Measure.restrict_iUnion hd (fun i ↦ MeasurableSet.univ.prod (measurableSet_singleton i)),
    hunion, Measure.restrict_univ]

/-- Projecting a joint measure restricted to `u ×ˢ A` assigns mass `μ ((s ∩ u) ×ˢ A)`
to each measurable set `s` in the first coordinate. -/
@[simp]
theorem map_fst_restrict_prod_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure (α × β)) (u : Set α) (A : Set β)
    {s : Set α} (hs : MeasurableSet s) :
    ((μ.restrict (u ×ˢ A)).map Prod.fst) s = μ ((s ∩ u) ×ˢ A) := by
  rw [map_apply measurable_fst hs, ← Set.prod_univ,
    restrict_apply (hs.prod MeasurableSet.univ)]
  simp only [Set.prod_inter_prod, Set.univ_inter]

/-- Projecting a joint measure restricted to `u ×ˢ A` assigns mass `μ (u ×ˢ (t ∩ A))`
to each measurable set `t` in the second coordinate. -/
@[simp]
theorem map_snd_restrict_prod_apply {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure (α × β)) (u : Set α) (A : Set β)
    {t : Set β} (ht : MeasurableSet t) :
    ((μ.restrict (u ×ˢ A)).map Prod.snd) t = μ (u ×ˢ (t ∩ A)) := by
  rw [map_apply measurable_snd ht, ← Set.univ_prod,
    restrict_apply (MeasurableSet.univ.prod ht)]
  simp only [Set.prod_inter_prod, Set.univ_inter]

/-- The first marginal of a measure finite on compact sets remains finite on compact sets
when the second coordinate is restricted to a subset of a compact set. -/
theorem isFiniteMeasureOnCompacts_map_fst_restrict_prod {G F : Type*}
    [TopologicalSpace G] [MeasurableSpace G] [OpensMeasurableSpace G] [R1Space G]
    [TopologicalSpace F] [MeasurableSpace F]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ] {T K : Set F}
    (hK : IsCompact K) (hTK : T ⊆ K) :
    IsFiniteMeasureOnCompacts ((μ.restrict (Set.univ ×ˢ T)).map Prod.fst) := by
  refine ⟨fun A hA ↦ (measure_mono subset_closure).trans_lt ?_⟩
  rw [map_fst_restrict_prod_apply μ Set.univ T isClosed_closure.measurableSet, Set.inter_univ]
  exact (measure_mono (Set.prod_mono Set.Subset.rfl hTK)).trans_lt
    (hA.closure.prod hK).measure_lt_top

/-- The second marginal of a measure finite on compact sets remains finite on compact sets
when the first coordinate is restricted to a subset of a compact set. -/
theorem isFiniteMeasureOnCompacts_map_snd_restrict_prod {G F : Type*}
    [TopologicalSpace G] [MeasurableSpace G] [TopologicalSpace F]
    [MeasurableSpace F] [OpensMeasurableSpace F] [R1Space F]
    (μ : Measure (G × F)) [IsFiniteMeasureOnCompacts μ] {C L : Set G}
    (hL : IsCompact L) (hCL : C ⊆ L) :
    IsFiniteMeasureOnCompacts ((μ.restrict (C ×ˢ Set.univ)).map Prod.snd) := by
  refine ⟨fun K hK ↦ (measure_mono subset_closure).trans_lt ?_⟩
  rw [map_snd_restrict_prod_apply μ C Set.univ isClosed_closure.measurableSet, Set.inter_univ]
  exact (measure_mono (Set.prod_mono hCL Set.Subset.rfl)).trans_lt
    (hL.prod hK.closure).measure_lt_top

/-- The mass of a rectangle under a product measure is bounded by the product of its masses,
without measurability or s-finiteness assumptions. -/
theorem prod_prod_le {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) (s : Set α) (t : Set β) :
    μ.prod ν (s ×ˢ t) ≤ μ s * ν t := by
  by_cases hν : SFinite ν
  · let := hν
    exact le_of_eq (prod_prod s t)
  · simp [prod_eq_zero_of_not_sfinite hν]

/-- Restricting the first factor of a product measure to a measurable set `s` restricts the
product to `s ×ˢ univ`. Only the second measure needs to be s-finite; Mathlib's
`MeasureTheory.Measure.restrict_prod_eq_prod_univ` assumes both are. -/
theorem restrict_prod_eq_prod_univ_of_measurableSet {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν] {s : Set α}
    (hs : MeasurableSet s) : (μ.restrict s).prod ν = (μ.prod ν).restrict (s ×ˢ Set.univ) := by
  rw [← withDensity_indicator_one hs, prod_withDensity_left (measurable_one.indicator hs),
    ← withDensity_indicator_one (hs.prod .univ)]
  congr 1
  ext z
  by_cases hz : z.1 ∈ s <;> simp [hz]

/-- Restricting the second factor of a product measure to a measurable set `t` restricts the
product to `univ ×ˢ t`. Only the second measure needs to be s-finite. -/
theorem prod_restrict_eq_univ_prod_of_measurableSet {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν] {t : Set β}
    (ht : MeasurableSet t) : μ.prod (ν.restrict t) = (μ.prod ν).restrict (Set.univ ×ˢ t) := by
  rw [← withDensity_indicator_one ht, prod_withDensity_right (measurable_one.indicator ht),
    ← withDensity_indicator_one (MeasurableSet.univ.prod ht)]
  congr 1
  ext z
  by_cases hz : z.2 ∈ t <;> simp [hz]

/-- A property holds almost everywhere for `μ ⊗ ν|ₜ` exactly when it holds for `μ ⊗ ν`-almost every
point whose second coordinate lies in the measurable set `t`. -/
theorem ae_prod_restrict_iff {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] {μ : Measure α}
    {ν : Measure β} [SFinite ν] {t : Set β} (ht : MeasurableSet t) {p : α × β → Prop} :
    (∀ᵐ z ∂μ.prod (ν.restrict t), p z) ↔ ∀ᵐ z ∂μ.prod ν, z.2 ∈ t → p z := by
  rw [prod_restrict_eq_univ_prod_of_measurableSet μ ν ht,
    ae_restrict_iff' (MeasurableSet.univ.prod ht)]
  simp

/-- A rectangle whose sides have finite measure has finite product mass, without measurability or
s-finiteness assumptions. -/
theorem prod_prod_ne_top {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} {s : Set α} {t : Set β} (hμs : μ s ≠ ∞) (hνt : ν t ≠ ∞) :
    μ.prod ν (s ×ˢ t) ≠ ∞ :=
  ((prod_prod_le μ ν s t).trans_lt (ENNReal.mul_lt_top hμs.lt_top hνt.lt_top)).ne

/-- A product of counting measures gives mass one to every point. -/
@[simp]
theorem count_prod_count_singleton {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β] (z : α × β) :
    (count : Measure α).prod (count : Measure β) {z} = 1 := by
  rw [← Prod.mk.eta (p := z), ← Set.singleton_prod_singleton, prod_prod, count_singleton,
    count_singleton, one_mul]

/-- A product of counting measures gives real mass one to every point. -/
@[simp]
theorem count_prod_count_real_singleton {α β : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] [MeasurableSpace β] [MeasurableSingletonClass β] [Countable β]
    (z : α × β) : ((count : Measure α).prod (count : Measure β)).real {z} = 1 := by
  rw [measureReal_def, count_prod_count_singleton, ENNReal.toReal_one]

/-- **Slices of a product with counting measure.** For any measure `μ` and a countable `ι`,
`μ ⊗ count` is the sum over `i` of the images of `μ` under the slices `x ↦ (x, i)`. -/
theorem prod_count_eq_sum_map {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Countable ι]
    (μ : Measure α) :
    μ.prod (count : Measure ι) = sum fun i ↦ μ.map fun x ↦ (x, i) := by
  rw [count, prod_sum_right]
  simp_rw [prod_dirac_eq_map]

/-- The image of `μ` under the slice `x ↦ (x, i)` is dominated by `μ ⊗ count`. -/
theorem map_prodMk_right_le_prod_count {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι]
    [Countable ι] (μ : Measure α) (i : ι) :
    μ.map (fun x ↦ (x, i)) ≤ μ.prod (count : Measure ι) := by
  rw [prod_count_eq_sum_map]
  exact le_sum (fun i ↦ μ.map fun x ↦ (x, i)) i

/-- Restricting `μ ⊗ count` to the slice `univ ×ˢ {i}` gives the image of `μ` under
`x ↦ (x, i)`. -/
theorem restrict_prod_count_univ_prod_singleton {α ι : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [Countable ι] [MeasurableSingletonClass ι] (μ : Measure α) (i : ι) :
    (μ.prod (count : Measure ι)).restrict (Set.univ ×ˢ {i}) = μ.map fun x ↦ (x, i) := by
  have hs : MeasurableSet (Set.univ ×ˢ {i} : Set (α × ι)) :=
    MeasurableSet.univ.prod (measurableSet_singleton i)
  ext t ht
  rw [restrict_apply ht, prod_count_eq_sum_map, Measure.sum_apply _ (ht.inter hs),
    tsum_eq_single i fun j hj ↦ ?_, map_apply measurable_prodMk_right (ht.inter hs),
    map_apply measurable_prodMk_right ht]
  · congr 1
    ext x
    simp
  · rw [map_apply measurable_prodMk_right (ht.inter hs)]
    convert measure_empty (μ := μ)
    ext x
    simp [hj]

/-- A bounded right-closed interval paired with a finite-mass selection has finite product
mass when the first measure is locally finite. The second measure need not be s-finite. -/
theorem prod_Ioc_prod_lt_top {α β : Type*} [Preorder α] [TopologicalSpace α]
    [CompactIccSpace α] [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) [IsLocallyFiniteMeasure μ] (ν : Measure β)
    {A : Set β} (hνA : ν A ≠ ∞) (a b : α) : (μ.prod ν) (Set.Ioc a b ×ˢ A) < ∞ :=
  (prod_prod_le μ ν _ _).trans_lt (ENNReal.mul_lt_top measure_Ioc_lt_top hνA.lt_top)

/-- A rectangle consisting of a bounded right-closed interval and a singleton has finite mass
under any measure finite on compact sets. -/
theorem measure_Ioc_prod_singleton_lt_top {α β : Type*} [Preorder α]
    [TopologicalSpace α] [CompactIccSpace α] [MeasurableSpace α]
    [TopologicalSpace β] [MeasurableSpace β] (μ : Measure (α × β))
    [IsFiniteMeasureOnCompacts μ] (y : β) (a b : α) : μ (Set.Ioc a b ×ˢ {y}) < ∞ :=
  (measure_mono (Set.prod_mono Set.Ioc_subset_Icc_self Set.Subset.rfl)).trans_lt
    (isCompact_Icc.prod isCompact_singleton).measure_lt_top

/-- A projected restriction above an endpoint is locally finite if all its bounded
right-closed windows have finite mass. No finiteness at the excluded endpoint is needed. -/
theorem isLocallyFiniteMeasure_map_fst_restrict_Ioi_prod {α β : Type*} [LinearOrder α]
    [TopologicalSpace α] [ClosedIciTopology α] [ClosedIicTopology α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace β]
    (μ : Measure (α × β)) (a : α) (A : Set β)
    (hfin : ∀ t : α, μ (Set.Ioc a t ×ˢ A) < ∞) :
    IsLocallyFiniteMeasure ((μ.restrict (Set.Ioi a ×ˢ A)).map Prod.fst) := by
  apply Measure.isLocallyFiniteMeasure_of_measure_Iic_lt_top
  intro t
  rw [map_fst_restrict_prod_apply _ _ _ measurableSet_Iic,
    Set.inter_comm (Set.Iic t), Set.Ioi_inter_Iic]
  exact hfin t

/-- A first marginal is locally finite when the joint measure is locally finite and the
second space is compact. -/
theorem isLocallyFiniteMeasure_map_fst {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [TopologicalSpace α] [TopologicalSpace β] [OpensMeasurableSpace α]
    [CompactSpace β] (μ : Measure (α × β))
    [IsLocallyFiniteMeasure μ] : IsLocallyFiniteMeasure (μ.map Prod.fst) := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨W, hW, hWo, hWfin⟩ :=
    (isCompact_singleton (x := x)).prod isCompact_univ |>.exists_open_superset_measure_lt_top μ
  obtain ⟨u, v, huo, _, hxu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hWo hW
  refine ⟨u, huo.mem_nhds (hxu (Set.mem_singleton x)), ?_⟩
  rw [map_apply measurable_fst huo.measurableSet, ← Set.prod_univ]
  exact (measure_mono ((Set.prod_mono Set.Subset.rfl hv).trans huv)).trans_lt hWfin

/-- Projecting the part of a product measure in a measurable set gives the first measure
weighted by the masses of the vertical sections. Only the second factor must be s-finite. -/
theorem map_fst_restrict_prod_eq_withDensity {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) (ν : Measure β) [SFinite ν]
    {A : Set (α × β)} (hA : MeasurableSet A) :
    ((μ.prod ν).restrict A).map Prod.fst =
      μ.withDensity (fun x ↦ ν (Prod.mk x ⁻¹' A)) := by
  ext s hs
  rw [map_apply measurable_fst hs, restrict_apply (measurable_fst hs),
    prod_apply ((measurable_fst hs).inter hA), withDensity_apply _ hs,
    ← lintegral_indicator hs]
  apply lintegral_congr
  intro x
  by_cases hx : x ∈ s <;> simp [Set.preimage, hx]

/-- Weighting a joint measure by a function of its first coordinate weights its first marginal
by the same function. The weight only needs to be almost everywhere measurable for the first
marginal, and no finiteness assumption is needed. -/
@[simp]
theorem fst_withDensity {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) {f : α → ℝ≥0∞} (hf : AEMeasurable f ρ.fst) :
    (ρ.withDensity (fun p ↦ f p.1)).fst = ρ.fst.withDensity f := by
  ext s hs
  have hfs : AEMeasurable f ((ρ.restrict (Prod.fst ⁻¹' s)).map Prod.fst) := by
    rw [← restrict_map measurable_fst hs]
    exact hf.restrict
  rw [fst_apply hs, withDensity_apply _ (measurable_fst hs), withDensity_apply _ hs, fst,
    restrict_map measurable_fst hs, lintegral_map' hfs measurable_fst.aemeasurable]

/-- A weight on the first marginal with finite integral makes the weighted joint measure
finite. -/
theorem isFiniteMeasure_withDensity_fst {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ρ : Measure (α × β)) {f : α → ℝ≥0∞} (hf : AEMeasurable f ρ.fst)
    (hint : ∫⁻ x, f x ∂ρ.fst ≠ ∞) :
    IsFiniteMeasure (ρ.withDensity (fun p ↦ f p.1)) :=
  isFiniteMeasure_withDensity <| by
    rwa [fst, lintegral_map' hf measurable_fst.aemeasurable] at hint

/-- A set of zero first-marginal mass carries no mass in any rectangle over it: if
`σ.fst t = 0`, then `σ (t ×ˢ s) = 0` for every `s`. Neither set needs to be measurable. -/
theorem measure_prod_eq_zero_of_fst_eq_zero {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (σ : Measure (α × β)) {t : Set α} (ht : σ.fst t = 0) (s : Set β) :
    σ (t ×ˢ s) = 0 :=
  measure_mono_null (Set.prod_subset_preimage_fst t s)
    (preimage_null_of_map_null measurable_fst.aemeasurable ht)

/-- **A product with a σ-finite factor without atoms has no atoms.** If `μ` is σ-finite and `ν`
is a σ-finite measure without atoms, then `μ.prod ν` has no atoms. The σ-finiteness of `μ` cannot
be dropped: for `μ = ∞ • dirac a` every measurable set has `μ.prod ν`-mass `0` or `∞`. -/
instance prod.instNoAtoms_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν] [NoAtoms ν] :
    NoAtoms (μ.prod ν) := by
  refine ⟨fun s hs ↦ ?_⟩
  -- The second marginal `ρ` of `μ.prod ν` on the atom `s` is finite and absolutely continuous
  -- with respect to `ν`, so it has no atoms, and a set splitting `ρ` splits `s`.
  set ρ := ((μ.prod ν).restrict s).snd
  have hρ (B : Set β) (hB : MeasurableSet B) : ρ B = μ.prod ν (s ∩ Prod.snd ⁻¹' B) := by
    rw [snd_apply hB, restrict_apply (measurable_snd hB), Set.inter_comm]
  have hρuniv : ρ Set.univ = μ.prod ν s := by
    rw [hρ _ .univ, Set.preimage_univ, Set.inter_univ]
  have : IsFiniteMeasure ρ := ⟨hρuniv ▸ hs.measure_ne_top.lt_top⟩
  have hρν : ρ ≪ ν := AbsolutelyContinuous.mk fun B hB hνB ↦ by
    rw [hρ B hB]
    refine measure_mono_null Set.inter_subset_right ?_
    rw [← Set.univ_prod, prod_prod, hνB, mul_zero]
  have := hρν.noAtoms
  obtain ⟨B, -, hB, hB₀, hBs⟩ := NoAtoms.exists_measurable_subset_lt MeasurableSet.univ
    (hρuniv ▸ hs.pos)
  rw [hρ B hB] at hB₀ hBs
  exact (hs.measure_eq_zero_or_eq Set.inter_subset_left).elim hB₀.ne' (hBs.trans_eq hρuniv).ne

/-- The graph of a measurable function is null for a product measure whose second factor gives
no mass to points, since each vertical section of the graph is a single point. No
sigma-finiteness assumption is needed. -/
theorem prod_graph_eq_zero {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableEq β] {μ : Measure α} {ν : Measure β} [NullSingletonClass ν] {f : α → β}
    (hf : Measurable f) : μ.prod ν {z : α × β | z.2 = f z.1} = 0 :=
  measure_prod_null_of_ae_null (measurableSet_eq_fun measurable_snd (hf.comp measurable_fst))
    (Filter.Eventually.of_forall fun x ↦ by simp)

/-- The product measure of the graph `{z | z.2 = f z.1}` of a measurable function is the sum over
all target points `y` of `μ (f ⁻¹' {y}) * ν {y}`. Only the second factor must be s-finite. -/
theorem prod_graph {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableEq β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {f : α → β} (hf : Measurable f) :
    (μ.prod ν) {z : α × β | z.2 = f z.1} = ∑' y : β, μ (f ⁻¹' {y}) * ν {y} := by
  have hmeas : MeasurableSet {z : α × β | z.2 = f z.1} :=
    measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
  have hν_meas : Measurable fun y : β ↦ ν {y} := by
    have hdiag : (fun y : β ↦ ν (Prod.mk y ⁻¹' Set.diagonal β)) = fun y : β ↦ ν {y} := by
      ext1 y
      congr 1
      ext z
      simp [eq_comm]
    simpa only [hdiag] using measurable_measure_prodMk_left (ν := ν) measurableSet_diagonal
  have hS : (Function.support fun y : β ↦ ν {y}).Countable := by
    simpa [Function.support, pos_iff_ne_zero] using
      Measure.countable_meas_level_set_pos (μ := ν) (g := id) measurable_id
  have hsec : ∀ x : α, Prod.mk x ⁻¹' {z : α × β | z.2 = f z.1} = {f x} := fun x ↦ by
    ext y
    simp
  calc (μ.prod ν) {z : α × β | z.2 = f z.1}
      = ∫⁻ x : α, ν {f x} ∂μ := by
        rw [prod_apply hmeas]
        simp_rw [hsec]
    _ = ∫⁻ y : β, ν {y} ∂(μ.map f) := by
        rw [← Function.comp_def (fun y : β ↦ ν {y}) f, lintegral_comp hν_meas hf]
    _ = ∑' y : β, ν {y} * (μ.map f) {y} := by
        rw [← setLIntegral_eq_of_support_subset Set.Subset.rfl, lintegral_countable _ hS,
          tsum_subtype_eq_of_support_subset
            (Function.support_mul_subset_left (fun y : β ↦ ν {y}) (fun y : β ↦ (μ.map f) {y}))]
    _ = ∑' y : β, μ (f ⁻¹' {y}) * ν {y} := by
        simp_rw [map_apply hf (measurableSet_singleton _), mul_comm]

/-- The product measure of the diagonal `Set.diagonal α` is `∑' x, μ {x} * ν {x}`. Only the second
factor must be s-finite. -/
theorem prod_diagonal {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ ν : Measure α) [SFinite ν] :
    (μ.prod ν) (Set.diagonal α) = ∑' x : α, μ {x} * ν {x} := by
  have hdiag : Set.diagonal α = {z : α × α | z.2 = id z.1} := by
    ext ⟨x, y⟩
    simp [eq_comm]
  rw [hdiag, prod_graph μ ν measurable_id]
  simp

/-- For finite measures `μ` and `ν` on a space with measurable diagonal, the products
`μ.real {x} * ν.real {x}` of their singleton masses are summable with sum
`(μ.prod ν).real (Set.diagonal α)`. -/
theorem hasSum_prod_real_diagonal {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    HasSum (fun x : α ↦ μ.real {x} * ν.real {x}) ((μ.prod ν).real (Set.diagonal α)) := by
  have hne : ∑' x : α, μ {x} * ν {x} ≠ ∞ := by
    rw [← prod_diagonal]
    exact measure_ne_top _ _
  have h := ENNReal.hasSum_toReal hne
  rw [← ENNReal.tsum_toReal_eq (fun _ ↦ by finiteness), ← prod_diagonal, ← measureReal_def] at h
  simpa only [ENNReal.toReal_mul, measureReal_def] using h

/-- For finite measures `μ` and `ν` on a space with measurable diagonal, the real mass of the
diagonal under `μ.prod ν` is `∑' x, μ.real {x} * ν.real {x}`. -/
theorem prod_real_diagonal {α : Type*} [MeasurableSpace α] [MeasurableEq α]
    (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    (μ.prod ν).real (Set.diagonal α) = ∑' x : α, μ.real {x} * ν.real {x} :=
  (hasSum_prod_real_diagonal μ ν).tsum_eq.symm

/-- A finite measure on a space with measurable diagonal has no atoms exactly when the sum
`∑' x, μ.real {x} ^ 2` of the squared masses of its singletons vanishes. -/
theorem tsum_measureReal_singleton_sq_eq_zero_iff {α : Type*} [MeasurableSpace α]
    [MeasurableEq α] (μ : Measure α) [IsFiniteMeasure μ] :
    ∑' x : α, μ.real {x} ^ 2 = 0 ↔ ∀ x, μ {x} = 0 := by
  have hsum : Summable fun x : α ↦ μ.real {x} ^ 2 := by
    simpa only [sq] using (hasSum_prod_real_diagonal μ μ).summable
  rw [← hsum.hasSum_iff, hasSum_zero_iff_of_nonneg fun _ ↦ sq_nonneg _, funext_iff]
  refine forall_congr' fun x ↦ ?_
  rw [Pi.zero_apply, sq_eq_zero_iff, measureReal_eq_zero_iff (measure_ne_top _ _)]

/-- For a probability measure `μ` and any set `s`, the pairs having a first or a second coordinate
in `s` have `μ.prod μ`-measure at most twice `μ s`. No measurability is needed. -/
theorem prod_self_union_le_two_mul {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (s : Set α) :
    (μ.prod μ) ((s ×ˢ (Set.univ : Set α)) ∪ ((Set.univ : Set α) ×ˢ s)) ≤ 2 * μ s := by
  calc _ ≤ (μ.prod μ) (s ×ˢ (Set.univ : Set α)) + (μ.prod μ) ((Set.univ : Set α) ×ˢ s) :=
        measure_union_le _ _
    _ = μ s + μ s := by
        rw [Measure.prod_prod, Measure.prod_prod, measure_univ, mul_one, one_mul]
    _ = 2 * μ s := (two_mul _).symm

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]
  [MeasurableSingletonClass β] {π : Measure (α × β)}

/-- The real mass of a point under the first marginal of a measure on `α × β`, with `β` finite, is
the sum of the real masses of the points of its row. -/
theorem map_fst_real_singleton [Fintype β] (x : α)
    (h : ∀ y, π {(x, y)} ≠ ∞ := by finiteness) :
    (π.map Prod.fst).real {x} = ∑ y, π.real {(x, y)} := by
  rw [map_measureReal_apply measurable_fst (measurableSet_singleton x), measureReal_def,
    measure_preimage_fst_singleton_eq_sum, ENNReal.toReal_sum fun y _ ↦ h y]
  simp_rw [measureReal_def]

/-- The real mass of a point under the second marginal of a measure on `α × β`, with `α` finite,
is the sum of the real masses of the points of its column. -/
theorem map_snd_real_singleton [Fintype α] (y : β)
    (h : ∀ x, π {(x, y)} ≠ ∞ := by finiteness) :
    (π.map Prod.snd).real {y} = ∑ x, π.real {(x, y)} := by
  rw [map_measureReal_apply measurable_snd (measurableSet_singleton y), measureReal_def,
    measure_preimage_snd_singleton_eq_sum, ENNReal.toReal_sum fun x _ ↦ h x]
  simp_rw [measureReal_def]

/-- The law of the difference `f z.1 - f z.2` of two coordinates of a product measure `μ.prod μ`
is symmetric: swapping the two identical factors negates the difference. No finiteness
assumption on `μ` is needed. -/
theorem map_neg_map_sub_prod_self {γ G : Type*} [MeasurableSpace γ] [MeasurableSpace G]
    [AddGroup G] [MeasurableNeg G] [MeasurableSub₂ G] (μ : Measure γ) {f : γ → G}
    (hf : Measurable f) :
    ((μ.prod μ).map fun z => f z.1 - f z.2).map Neg.neg =
      (μ.prod μ).map fun z => f z.1 - f z.2 := by
  -- The product with a measure that is not s-finite is zero.
  by_cases hμ : SFinite μ
  swap
  · simp [prod_eq_zero_of_not_sfinite hμ]
  rw [map_map measurable_neg (by fun_prop)]
  conv_lhs => rw [← prod_swap]
  rw [map_map (measurable_neg.comp (by fun_prop)) measurable_swap]
  congr 1
  funext z
  simp

/-- Negating the second coordinate exactly when the first satisfies a measurable predicate `p`
preserves the product of a measure with a negation-invariant measure, because every fibre
transformation preserves the second measure. No finiteness assumption is needed. -/
theorem measurePreserving_prod_skew_neg {α G : Type*} [MeasurableSpace α] [MeasurableSpace G]
    [Neg G] [MeasurableNeg G] {μ : Measure α} {ν : Measure G} {p : α → Prop} [DecidablePred p]
    (hp : MeasurableSet {x | p x}) (hν : ν.map (fun y : G ↦ -y) = ν) :
    MeasurePreserving (fun z : α × G ↦ (z.1, if p z.1 then -z.2 else z.2))
      (μ.prod ν) (μ.prod ν) := by
  have hmeas : Measurable fun z : α × G ↦ (z.1, if p z.1 then -z.2 else z.2) :=
    measurable_fst.prodMk (Measurable.ite (measurable_fst hp) measurable_snd.neg measurable_snd)
  refine ⟨hmeas, ?_⟩
  -- The product with a measure that is not s-finite is zero.
  by_cases hsf : SFinite ν
  swap
  · simp [prod_eq_zero_of_not_sfinite hsf]
  ext s hs
  rw [map_apply hmeas hs, prod_apply (hmeas hs), prod_apply hs]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : p x
  · have hset : Prod.mk x ⁻¹' (fun z : α × G ↦ (z.1, if p z.1 then -z.2 else z.2)) ⁻¹' s =
        (fun y : G ↦ -y) ⁻¹' (Prod.mk x ⁻¹' s) := by
      ext y
      simp [hx]
    rw [hset, ← Measure.map_apply measurable_neg (measurable_prodMk_left hs), hν]
  · congr 1 with y
    simp [hx]

/-- The reflection `(x, y) ↦ (-x, y)` of `E × F` preserves a product measure `μ.prod ν` whose first
factor is invariant under negation, such as Lebesgue measure on the plane. No finiteness
assumption is needed. -/
theorem _root_.LinearIsometryEquiv.measurePreserving_negFst {R E F : Type*} [Semiring R]
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [Module R E] [Module R F]
    [MeasurableSpace E] [MeasurableSpace F] [MeasurableNeg E] (μ : Measure E) (ν : Measure F)
    [μ.IsNegInvariant] :
    MeasurePreserving (LinearIsometryEquiv.negFst R E F) (μ.prod ν) (μ.prod ν) := by
  rw [LinearIsometryEquiv.coe_negFst]
  exact (measurePreserving_neg μ).prodMap_of_sfinite_imp (.id ν) id

/-- The quotient of independent coordinates, the numerator having a reflection-invariant law, has
the same law as the quotient by the absolute value of the denominator. Only the numerator's law
must be s-finite. -/
theorem map_div_prod_eq_map_div_abs {μ ν : Measure ℝ} [SFinite μ]
    (hμ : μ.map (fun x : ℝ ↦ -x) = μ) :
    ((μ.prod ν).map fun z : ℝ × ℝ ↦ z.1 / z.2) =
      (μ.prod ν).map fun z : ℝ × ℝ ↦ z.1 / |z.2| := by
  -- The product with a measure that is not s-finite is zero.
  by_cases hν : SFinite ν
  swap
  · simp [prod_eq_zero_of_not_sfinite hν]
  let twist : ℝ × ℝ → ℝ × ℝ := fun z ↦ (if z.2 < 0 then -z.1 else z.1, z.2)
  -- Conjugating the skew map by coordinate swaps reflects the numerator exactly when the
  -- denominator is negative.
  have htwist : MeasurePreserving twist (μ.prod ν) (μ.prod ν) :=
    measurePreserving_swap.comp
      ((measurePreserving_prod_skew_neg (measurableSet_lt measurable_id measurable_const)
        hμ).comp measurePreserving_swap)
  calc
    (μ.prod ν).map (fun z : ℝ × ℝ ↦ z.1 / z.2)
        = ((μ.prod ν).map twist).map (fun z : ℝ × ℝ ↦ z.1 / z.2) := by rw [htwist.map_eq]
    _ = (μ.prod ν).map fun z : ℝ × ℝ ↦ z.1 / |z.2| := by
      rw [map_map (by fun_prop) htwist.measurable]
      congr 1 with z
      obtain hz | hz := lt_or_ge z.2 0
      · simp [twist, hz, abs_of_neg hz, neg_div, div_neg]
      · simp [twist, hz.not_gt, abs_of_nonneg hz]

open scoped symmDiff in
/-- Swapping the coordinates of an approximant of a swap-invariant set does not change the
measure of the symmetric difference. -/
theorem measure_symmDiff_preimage_swap_of_preimage_swap_eq {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u s : Set (X × X)} (hsymm : Prod.swap ⁻¹' s = s) :
    (μ.prod μ) ((Prod.swap ⁻¹' u) ∆ s) = (μ.prod μ) (u ∆ s) := by
  -- The product with a measure that is not s-finite is zero.
  by_cases hμ : SFinite μ
  swap
  · simp [prod_eq_zero_of_not_sfinite hμ]
  calc
    (μ.prod μ) ((Prod.swap ⁻¹' u) ∆ s) = (μ.prod μ) (Prod.swap ⁻¹' (u ∆ s)) := by
      rw [Set.preimage_symmDiff, hsymm]
    _ = (μ.prod μ) (u ∆ s) :=
      (measurePreserving_swap (μ := μ) (ν := μ)).measure_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding _

open scoped symmDiff in
/-- For an s-finite measure `ν`, the `μ.prod ν`-mass of the symmetric difference of the cylinders
over `s` in the first coordinate and over `t` in the second is `μ s * ν tᶜ + μ sᶜ * ν t`. Only `s`
needs to be null measurable. -/
theorem prod_symmDiff_preimage_fst_snd {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite ν] {s : Set α} (hs : NullMeasurableSet s μ)
    (t : Set β) :
    (μ.prod ν) ((Prod.fst ⁻¹' s) ∆ (Prod.snd ⁻¹' t)) = μ s * ν tᶜ + μ sᶜ * ν t := by
  have hinter : (Prod.fst ⁻¹' s) ∆ (Prod.snd ⁻¹' t) ∩ Prod.fst ⁻¹' s = s ×ˢ tᶜ := by
    ext p
    simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod,
      Set.mem_compl_iff]
    tauto
  have hdiff : (Prod.fst ⁻¹' s) ∆ (Prod.snd ⁻¹' t) \ Prod.fst ⁻¹' s = sᶜ ×ˢ t := by
    ext p
    simp only [Set.mem_symmDiff, Set.mem_sdiff, Set.mem_preimage, Set.mem_prod, Set.mem_compl_iff]
    tauto
  rw [← measure_inter_add_sdiff₀ _ (hs.preimage quasiMeasurePreserving_fst), hinter, hdiff,
    prod_prod, prod_prod]

/-- If a randomization `f` realizes a nonzero finite law, its noise is a probability measure. -/
theorem isProbabilityMeasure_of_map_prod_eq {Ω β δ ξ : Type*} [MeasurableSpace Ω]
    [MeasurableSpace β] [MeasurableSpace δ] [MeasurableSpace ξ] {μ : Measure Ω} [IsFiniteMeasure μ]
    (hμ : μ ≠ 0) {X : Ω → β} {Z : Ω → δ} (hZ : Measurable Z) (hX : Measurable X)
    {ρ : Measure ξ} {f : δ → ξ → β} (hf : Measurable (Function.uncurry f))
    (hfX : ((μ.map Z).prod ρ).map (fun p => (p.1, f p.1 p.2)) = μ.map fun ω => (Z ω, X ω)) :
    IsProbabilityMeasure ρ := by
  have h := congrArg (fun m => m Set.univ) hfX
  have hF : Measurable (fun p : δ × ξ => (p.1, f p.1 p.2)) := measurable_fst.prodMk hf
  simp only [Measure.map_apply hF MeasurableSet.univ, Set.preimage_univ,
    Measure.map_apply (hZ.prodMk hX) MeasurableSet.univ] at h
  have hμu : μ Set.univ ≠ 0 := by simpa using hμ
  by_cases hs : SFinite ρ
  · have hprod := Measure.prod_prod (μ := μ.map Z) (ν := ρ) Set.univ Set.univ
    rw [Set.univ_prod_univ, Measure.map_apply hZ MeasurableSet.univ, Set.preimage_univ] at hprod
    rw [hprod] at h
    refine ⟨(ENNReal.mul_right_inj hμu (measure_ne_top _ _)).1 ?_⟩
    rw [mul_one]
    exact h
  · rw [Measure.prod_eq_zero_of_not_sfinite hs, FunLike.coe_zero, Pi.zero_apply] at h
    exact absurd h.symm hμu

/-- **Swapping the output and the context of a swap-invariant coding.** Let `sw` be a measurable
involution preserving a measure `L`, and let `g` code a pair from a point of the base and a point
of a second space carrying a measure `ν`. If the joint law of the base point and the coded pair
under `L.prod ν` is invariant under `sw` on the base point and the swap of the pair, then coding at
the swapped base point and swapping the output gives the same joint law as the coding itself. -/
theorem map_prod_swap_apply_eq {Z Y β : Type*} [MeasurableSpace Z] [MeasurableSpace Y]
    [MeasurableSpace β] {sw : Z → Z} (hsw : Measurable sw) (hsw₂ : ∀ z, sw (sw z) = z)
    {L : Measure Z} (hL : L.map sw = L) {ν : Measure Y} {g : Z → Y → β × β}
    (hg : Measurable (Function.uncurry g))
    (hJ : ((L.prod ν).map (fun p => (p.1, g p.1 p.2))).map (Prod.map sw Prod.swap) =
      (L.prod ν).map (fun p => (p.1, g p.1 p.2))) :
    (L.prod ν).map (fun p => (p.1, (g (sw p.1) p.2).swap)) =
      (L.prod ν).map (fun p => (p.1, g p.1 p.2)) := by
  -- A product with a measure that is not s-finite is zero.
  by_cases hν : SFinite ν
  swap
  · simp [prod_eq_zero_of_not_sfinite hν]
  have hg' : Measurable (Function.uncurry fun z s => (g (sw z) s).swap) :=
    measurable_swap.comp (hg.comp (hsw.prodMap measurable_id))
  have hfun : (fun p : Z × Y => (p.1, (g (sw p.1) p.2).swap)) ∘ Prod.map sw id =
      Prod.map sw Prod.swap ∘ fun p => (p.1, g p.1 p.2) := by
    funext p
    simp [hsw₂]
  have hF : Measurable fun p : Z × Y => (p.1, g p.1 p.2) := measurable_fst.prodMk hg
  have hF' : Measurable fun p : Z × Y => (p.1, (g (sw p.1) p.2).swap) :=
    measurable_fst.prodMk hg'
  conv_lhs => rw [← hL, ← Measure.map_id (μ := ν),
    Measure.map_prod_map _ _ hsw measurable_id,
    Measure.map_map hF' (hsw.prodMap measurable_id), hfun,
    ← Measure.map_map (hsw.prodMap measurable_swap) hF, hJ]

end MeasureTheory.Measure

namespace MeasureTheory

/-- A product with an s-finite left measure is s-finite. If the right measure is not s-finite,
Mathlib's product is the zero measure. -/
theorem Measure.sFinite_prod_of_sFinite_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [SFinite μ] : SFinite (μ.prod ν) := by
  by_cases hν : SFinite ν
  · infer_instance
  · rw [Measure.prod_eq_zero_of_not_sfinite hν]
    infer_instance

/-- The map `((x, i), (y, j)) ↦ (x, y)` pushes `(μ ⊗ ρ) ⊗ (ν ⊗ σ)` forward to
`ρ(γ) σ(δ) • (μ ⊗ ν)`. -/
theorem Measure.map_prodMap_fst_fst {α β γ δ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β) (ρ : Measure γ)
    (σ : Measure δ) [SFinite ν] [SFinite ρ] [SFinite σ] :
    ((μ.prod ρ).prod (ν.prod σ)).map (Prod.map Prod.fst Prod.fst) =
      (ρ Set.univ * σ Set.univ) • μ.prod ν := by
  rw [← Measure.map_prod_map _ _ measurable_fst measurable_fst, Measure.map_fst_prod,
    Measure.map_fst_prod, Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]

/-- The map `((x, i), (y, j)) ↦ (x, y)` is quasi-measure-preserving from `(μ ⊗ ρ) ⊗ (ν ⊗ σ)` to
`μ ⊗ ν`, also when `ρ` or `σ` is infinite. -/
theorem Measure.quasiMeasurePreserving_prodMap_fst_fst {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (μ : Measure α) (ν : Measure β)
    (ρ : Measure γ) (σ : Measure δ) [SFinite ν] [SFinite ρ] [SFinite σ] :
    QuasiMeasurePreserving (Prod.map Prod.fst Prod.fst) ((μ.prod ρ).prod (ν.prod σ))
      (μ.prod ν) :=
  ⟨(measurable_fst.prodMap measurable_fst).aemeasurable, by
    rw [Measure.map_prodMap_fst_fst]
    exact Measure.smul_absolutelyContinuous⟩

/-- The slice `x ↦ (x, i)` is quasi-measure-preserving from `μ` to `μ ⊗ count`. -/
theorem quasiMeasurePreserving_prodMk_right_count {α ι : Type*} [MeasurableSpace α]
    [MeasurableSpace ι] [Countable ι] (μ : Measure α) (i : ι) :
    QuasiMeasurePreserving (fun x ↦ (x, i)) μ (μ.prod (Measure.count : Measure ι)) :=
  ⟨measurable_prodMk_right.aemeasurable,
    Measure.absolutelyContinuous_of_le (Measure.map_prodMk_right_le_prod_count μ i)⟩

/-- A property holds `μ ⊗ count`-almost everywhere exactly when it holds `μ`-almost everywhere on
every slice. -/
theorem ae_prod_count_iff {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Countable ι]
    {μ : Measure α} {P : α × ι → Prop} :
    (∀ᵐ z ∂μ.prod (Measure.count : Measure ι), P z) ↔ ∀ i, ∀ᵐ x ∂μ, P (x, i) :=
  ⟨fun h i ↦ (quasiMeasurePreserving_prodMk_right_count μ i).ae h, fun h ↦
    (Measure.quasiMeasurePreserving_fst.ae (ae_all_iff.2 h)).mono fun z hz ↦ hz z.2⟩

/-- **Tonelli for a countable counting measure.** The integral over `μ ⊗ count` of an almost
everywhere measurable function `f : α × ι → ℝ≥0∞` is the sum over `i` of the integrals of its
slices. -/
theorem lintegral_prod_count {α ι : Type*} [MeasurableSpace α] [MeasurableSpace ι] [Countable ι]
    {μ : Measure α} {f : α × ι → ℝ≥0∞}
    (hf : AEMeasurable f (μ.prod (Measure.count : Measure ι))) :
    ∫⁻ z, f z ∂μ.prod (Measure.count : Measure ι) = ∑' i, ∫⁻ x, f (x, i) ∂μ := by
  rw [Measure.prod_count_eq_sum_map, lintegral_sum_measure]
  exact tsum_congr fun i ↦ lintegral_map'
    (hf.mono_measure (Measure.map_prodMk_right_le_prod_count μ i))
    measurable_prodMk_right.aemeasurable

/-- Exchanging the first two factors of a triple product `(a, (b, c)) ↦ (b, (a, c))` carries
`μ.prod (ν.prod ξ)` to `ν.prod (μ.prod ξ)`. Only the two exchanged measures need to be s-finite. -/
theorem measurePreserving_prodLeftComm {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ)
    [SFinite μ] [SFinite ν] :
    MeasurePreserving (fun p : α × β × γ ↦ (p.2.1, p.1, p.2.2))
      (μ.prod (ν.prod ξ)) (ν.prod (μ.prod ξ)) := by
  by_cases hξ : SFinite ξ
  · exact ((MeasurePreserving.id (μ.prod ξ)).prod_param ν).comp
      (measurePreserving_prodAssoc μ ν ξ).symm
  · exact ⟨measurable_snd.fst.prodMk (measurable_fst.prodMk measurable_snd.snd), by
      simp [Measure.prod_eq_zero_of_not_sfinite hξ]⟩

/-- Exchanging the last two factors of a triple product `((a, b), c) ↦ ((a, c), b)` carries
`(μ.prod ν).prod ξ` to `(μ.prod ξ).prod ν`. No s-finiteness is needed: if `ν` or `ξ` is not
s-finite, then both products are `0`.

In probabilistic terms, extending a sample space first by a coordinate of law `ν` and then by one
of law `ξ` gives the same space as the extensions in the opposite order, up to exchanging the two
new coordinates. -/
theorem measurePreserving_prodRightComm {α β γ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] (μ : Measure α) (ν : Measure β) (ξ : Measure γ) :
    MeasurePreserving (fun p : (α × β) × γ ↦ ((p.1.1, p.2), p.1.2))
      ((μ.prod ν).prod ξ) ((μ.prod ξ).prod ν) := by
  have hm : Measurable fun p : (α × β) × γ ↦ ((p.1.1, p.2), p.1.2) :=
    (measurable_fst.fst.prodMk measurable_snd).prodMk measurable_fst.snd
  by_cases hν : SFinite ν
  swap
  · exact ⟨hm, by simp [Measure.prod_eq_zero_of_not_sfinite hν]⟩
  by_cases hξ : SFinite ξ
  swap
  · exact ⟨hm, by simp [Measure.prod_eq_zero_of_not_sfinite hξ]⟩
  exact (measurePreserving_prodAssoc μ ξ ν).symm.comp <|
    ((MeasurePreserving.id μ).prodMap_of_sfinite_imp
      (Measure.measurePreserving_swap (μ := ν) (ν := ξ)) (fun _ ↦ inferInstance)).comp
      (measurePreserving_prodAssoc μ ν ξ)

/-- **Four-way commutativity of products of measures.** The map
`((a, b), (c, d)) ↦ ((a, c), (b, d))` carries `(μa.prod μb).prod (μc.prod μd)` to
`(μa.prod μc).prod (μb.prod μd)`. This is the measure-theoretic counterpart of
`Equiv.prodProdProdComm`. Only the two exchanged measures need to be s-finite. -/
theorem measurePreserving_prodProdProdComm {α β γ δ : Type*} [MeasurableSpace α]
    [MeasurableSpace β] [MeasurableSpace γ] [MeasurableSpace δ] (μa : Measure α) (μb : Measure β)
    (μc : Measure γ) (μd : Measure δ) [SFinite μb] [SFinite μc] :
    MeasurePreserving (Equiv.prodProdProdComm α β γ δ) ((μa.prod μb).prod (μc.prod μd))
      ((μa.prod μc).prod (μb.prod μd)) := by
  by_cases hd : SFinite μd
  swap
  · have hm : Measurable (Equiv.prodProdProdComm α β γ δ) := by
      rw [show (⇑(Equiv.prodProdProdComm α β γ δ)) =
        (fun z ↦ ((z.1.1, z.2.1), (z.1.2, z.2.2))) from
          funext (Equiv.prodProdProdComm_apply α β γ δ)]
      exact (measurable_fst.fst.prodMk measurable_snd.fst).prodMk
        (measurable_fst.snd.prodMk measurable_snd.snd)
    exact ⟨hm, by simp [Measure.prod_eq_zero_of_not_sfinite hd]⟩
  -- Reassociate to `α × (β × (γ × δ))`, exchange `β` and `γ` inside, and reassociate back.
  -- On `((a, b), (c, d))` the composite reduces to `((a, c), (b, d))`,
  -- the defining action of `Equiv.prodProdProdComm`.
  exact (measurePreserving_prodAssoc μa μc (μb.prod μd)).symm.comp <|
    ((MeasurePreserving.id μa).prodMap_of_sfinite_imp
      (measurePreserving_prodLeftComm μb μc μd) (fun _ ↦ inferInstance)).comp
      (measurePreserving_prodAssoc μa μb (μc.prod μd))

/-- A coupling `π` that moves almost every point by less than `r` and is carried in its second
marginal by a set `s` has no first-marginal mass at a point `a` lying at distance at least `r`
from every point of `s`. -/
theorem measure_fst_singleton_eq_zero_of_ae_edist_lt {α : Type*} [PseudoEMetricSpace α]
    [MeasurableSpace α] [MeasurableSingletonClass α] {π : Measure (α × α)} {r : ℝ≥0∞}
    {s : Set α} {a : α} (hdist : ∀ᵐ z ∂π, edist z.1 z.2 < r) (hsnd : ∀ᵐ z ∂π, z.2 ∈ s)
    (ha : ∀ x ∈ s, r ≤ edist a x) : π.fst {a} = 0 := by
  rw [Measure.fst_apply (MeasurableSet.singleton _), measure_eq_zero_iff_ae_notMem]
  filter_upwards [hdist, hsnd] with z hzdist hzs hz
  exact (not_lt_of_ge (ha _ hzs)) ((Set.mem_singleton_iff.mp hz) ▸ hzdist)

/-- The first marginal of a scalar multiple is the scalar multiple of the first marginal. -/
@[simp]
theorem Measure.fst_smul {α β R : Type*} [MeasurableSpace α] [MeasurableSpace β] [SMul R ℝ≥0∞]
    [IsScalarTower R ℝ≥0∞ ℝ≥0∞] (c : R) (π : Measure (α × β)) : (c • π).fst = c • π.fst :=
  Measure.map_smul c measurable_fst.aemeasurable

/-- If the first marginal of a measure `π` on `α × β` is finite on compact sets, then `π` gives
finite mass to the cylinder `K ×ˢ univ` over every compact set `K`. -/
theorem Measure.measure_prod_univ_lt_top_of_isFiniteMeasureOnCompacts_fst {α β : Type*}
    [TopologicalSpace α] [MeasurableSpace α] [MeasurableSpace β] {π : Measure (α × β)}
    [IsFiniteMeasureOnCompacts π.fst] {K : Set α} (hK : IsCompact K) :
    π (K ×ˢ Set.univ) < ∞ := by
  have hfst : π.fst K < ∞ := hK.measure_lt_top
  rw [Measure.fst] at hfst
  rw [Set.prod_univ]
  exact (Measure.le_map_apply measurable_fst.aemeasurable K).trans_lt hfst

/-- On an `R1Space` with measurable open sets, the first marginal of a measure `π` on `α × β` is
finite on compact sets exactly when `π` gives finite mass to the cylinder `K ×ˢ univ` over every
compact set `K`. -/
theorem Measure.isFiniteMeasureOnCompacts_fst_iff {α β : Type*} [TopologicalSpace α] [R1Space α]
    [MeasurableSpace α] [OpensMeasurableSpace α] [MeasurableSpace β] {π : Measure (α × β)} :
    IsFiniteMeasureOnCompacts π.fst ↔ ∀ K : Set α, IsCompact K → π (K ×ˢ Set.univ) < ∞ := by
  refine ⟨fun _ _ hK ↦ measure_prod_univ_lt_top_of_isFiniteMeasureOnCompacts_fst hK,
    fun h ↦ ⟨fun K hK ↦ ?_⟩⟩
  have hcl : π.fst (closure K) = π (closure K ×ˢ Set.univ) := by
    rw [Measure.fst_apply isClosed_closure.measurableSet, Set.prod_univ]
  exact (measure_mono subset_closure).trans_lt (hcl ▸ h _ hK.closure)

end MeasureTheory

/-- Almost every section of an almost-everywhere measurable function on `μ.prod ν` is
almost-everywhere measurable. This is the counterpart for `AEMeasurable` of
`MeasureTheory.AEStronglyMeasurable.prodMk_left`. -/
theorem AEMeasurable.prodMk_left {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [MeasurableSpace γ] {μ : MeasureTheory.Measure α} {ν : MeasureTheory.Measure β}
    [MeasureTheory.SFinite ν] {f : α × β → γ} (hf : AEMeasurable f (μ.prod ν)) :
    ∀ᵐ x ∂μ, AEMeasurable (fun y ↦ f (x, y)) ν := by
  filter_upwards [MeasureTheory.Measure.ae_ae_of_ae_prod hf.ae_eq_mk] with x hx
  exact ⟨_, hf.measurable_mk.comp measurable_prodMk_left, hx⟩

namespace MeasureTheory.Measure

variable {I A B : Type*} [MeasurableSpace I] [MeasurableSpace A] [MeasurableSpace B]

/-- An indexed family over a countable measurable space is a.e. measurable for a product measure
exactly when every component carried by the first measure is a.e. measurable. -/
theorem aemeasurable_uncurry_prod_iff [Countable I] [MeasurableSingletonClass I]
    (μ : Measure I) (ρ : Measure A) [SFinite ρ] {f : I → A → B} :
    AEMeasurable (Function.uncurry f) (μ.prod ρ) ↔
      ∀ i, μ {i} ≠ 0 → AEMeasurable (f i) ρ := by
  constructor
  · intro hf
    exact ae_iff_of_countable.1 hf.prodMk_left
  · intro hf
    rw [← Measure.sum_smul_dirac μ, Measure.prod_sum_left]
    apply AEMeasurable.sum_measure
    intro i
    rw [Measure.prod_smul_left]
    by_cases hi : μ {i} = 0
    · simp [hi]
    · apply AEMeasurable.smul_measure
      rw [Measure.dirac_prod, (measurableEmbedding_prodMk_left i).aemeasurable_map_iff]
      simpa only [Function.comp_def, Function.uncurry_apply_pair] using hf i hi

/-- Mapping a product measure by an almost-everywhere measurable indexed family gives the bind of
the component pushforwards. -/
theorem map_uncurry_prod_eq_bind_map (μ : Measure I) (ρ : Measure A) [SFinite ρ]
    {f : I → A → B} (hf : AEMeasurable (Function.uncurry f) (μ.prod ρ)) :
    (μ.prod ρ).map (Function.uncurry f) = μ.bind (fun i ↦ ρ.map (f i)) := by
  rw [Measure.prod_eq_of_sfinite] at hf ⊢
  rw [Measure.map_bind Measurable.map_prodMk_left.aemeasurable hf]
  apply Measure.bind_congr_right
  filter_upwards [Measurable.map_prodMk_left.aemeasurable.ae_of_bind hf] with i hi
  rw [hi.map_map_of_aemeasurable measurable_prodMk_left.aemeasurable]
  simp only [Function.comp_def, Function.uncurry_apply_pair]

/-- Mapping a product by evaluation gives the bind of the coordinate pushforwards. -/
theorem map_eval_prod_eq_bind_map [Countable I] [MeasurableSingletonClass I]
    (μ : Measure I) (ρ : Measure (I → B)) [SFinite ρ] :
    (μ.prod ρ).map (fun z ↦ z.2 z.1) = μ.bind (fun i ↦ ρ.map (Function.eval i)) := by
  simpa only [Function.uncurry_def, Function.eval] using
    map_uncurry_prod_eq_bind_map μ ρ
      ((aemeasurable_uncurry_prod_iff μ ρ).2 fun i _ ↦
        (measurable_pi_apply i).aemeasurable)

/-- Mapping a mixing law times a finite product probability law by evaluation gives the bind of
the component laws. -/
theorem map_eval_prod_pi_eq_bind [Fintype I] [MeasurableSingletonClass I]
    (μ : Measure I) (K : I → Measure B) [∀ i, IsProbabilityMeasure (K i)] :
    (μ.prod (Measure.pi K)).map (fun z ↦ z.2 z.1) = μ.bind K := by
  rw [map_eval_prod_eq_bind_map]
  apply Measure.bind_congr_right
  exact ae_of_all _ fun i ↦ (measurePreserving_eval K i).map_eq

/-- Projecting the graph pushforward `(μ.map fun x ↦ (T x, x))` onto the second coordinate
recovers `μ` for any `μ`-almost everywhere measurable map `T`. -/
@[simp]
theorem snd_map_prodMk_id₀ {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {T : X → S} (hT : AEMeasurable T μ) :
    (μ.map fun x ↦ (T x, x)).snd = μ := by
  rw [Measure.snd_map_prodMk₀ hT aemeasurable_id', Measure.map_id']

/-- Projecting the graph pushforward `(μ.map fun x ↦ (T x, x))` onto the second coordinate
recovers `μ` for any measurable map `T`. -/
@[simp]
theorem snd_map_prodMk_id {X S : Type*} [MeasurableSpace X] [MeasurableSpace S]
    {μ : Measure X} {T : X → S} (hT : Measurable T) :
    (μ.map fun x ↦ (T x, x)).snd = μ :=
  snd_map_prodMk_id₀ hT.aemeasurable

/-- Left-factor cancellation for product measures: if `μ'.prod η = μ.prod η` and `η` is `s`-finite
with a set of finite positive measure, then `μ' = μ`. -/
theorem eq_of_prod_eq_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ μ' : Measure α} {η : Measure β} [SFinite η]
    (hη : ∃ V, η V ≠ 0 ∧ η V ≠ ⊤) (hprod : μ'.prod η = μ.prod η) :
    μ' = μ := by
  obtain ⟨V, hV_ne, hV_fin⟩ := hη
  refine Measure.ext fun S _ ↦ (ENNReal.mul_left_inj hV_ne hV_fin).1 ?_
  simpa only [prod_prod] using congrArg (fun m ↦ m (S ×ˢ V)) hprod

/-- Right-factor cancellation for product measures: if `μ.prod η' = μ.prod η`, both `η` and `η'`
are `s`-finite, and `μ` has a set of finite positive measure, then `η' = η`. -/
theorem eq_of_prod_eq_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {η η' : Measure β} [SFinite η] [SFinite η']
    (hμ : ∃ U, μ U ≠ 0 ∧ μ U ≠ ⊤) (hprod : μ.prod η' = μ.prod η) :
    η' = η := by
  obtain ⟨U, hU_ne, hU_fin⟩ := hμ
  refine Measure.ext fun T _ ↦ (ENNReal.mul_right_inj hU_ne hU_fin).1 ?_
  simpa only [prod_prod] using congrArg (fun m ↦ m (U ×ˢ T)) hprod

/-- If `f` is a.e. measurable, `(μ.prod η).map (Prod.map f id) = μ.prod η`, and `η` is `s`-finite
with a set of finite positive measure, then `μ.map f = μ`. -/
theorem map_eq_self_of_prod_map_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {η : Measure β} [SFinite η] {f : α → α} (hf : AEMeasurable f μ)
    (hη : ∃ V, η V ≠ 0 ∧ η V ≠ ⊤) (hprod : (μ.prod η).map (Prod.map f id) = μ.prod η) :
    μ.map f = μ :=
  eq_of_prod_eq_right hη <| by
    conv_lhs => rw [← map_id (μ := η)]
    rw [map_prod_map_of_aemeasurable μ η hf aemeasurable_id, hprod]

/-- If `g` is a.e. measurable, `(μ.prod η).map (Prod.map id g) = μ.prod η`, `η` is `s`-finite, and
`μ` has a set of finite positive measure, then `η.map g = η`. -/
theorem map_eq_self_of_prod_map_right {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {η : Measure β} [SFinite η] {g : β → β} (hg : AEMeasurable g η)
    (hμ : ∃ U, μ U ≠ 0 ∧ μ U ≠ ⊤) (hprod : (μ.prod η).map (Prod.map id g) = μ.prod η) :
    η.map g = η :=
  eq_of_prod_eq_left hμ <| by
    conv_lhs => rw [← map_id (μ := μ)]
    rw [map_prod_map_of_aemeasurable μ η aemeasurable_id hg, hprod]

/-- The image of a measure `ν` under `x ↦ (x, c)` gives a rectangle `A × L` the mass `ν A` if
`c ∈ L` and `0` otherwise. -/
theorem map_prodMk_const_apply_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (ν : Measure α) (c : β) {A : Set α} (hA : MeasurableSet A) {L : Set β}
    (hL : MeasurableSet L) :
    (ν.map fun x ↦ (x, c)) (A ×ˢ L) = L.indicator (fun _ ↦ ν A) c := by
  classical
  rw [map_apply measurable_prodMk_right (hA.prod hL), Set.mk_preimage_prod_left_eq_if]
  by_cases h : c ∈ L <;> simp [h]

end MeasureTheory.Measure

namespace MeasureTheory

/-- Suppose each forward fiber over `A` lies in `B` and has measure at least `a`,
and each reverse fiber has measure at most `b`. Then `a * μ A ≤ b * ν B`.
Only the relation needs to be measurable. -/
theorem mul_measure_le_of_fiber_bounds {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {E : Set (α × β)} (he : MeasurableSet E) {A : Set α} {B : Set β} {a b : ℝ≥0∞}
    (hl : ∀ u ∈ A, a ≤ ν (Prod.mk u ⁻¹' E))
    (hu : ∀ v, μ ((fun u ↦ (u, v)) ⁻¹' E) ≤ b)
    (hs : ∀ u ∈ A, ∀ v, (u, v) ∈ E → v ∈ B) : a * μ A ≤ b * ν B := by
  let T := E ∩ Prod.snd ⁻¹' toMeasurable ν B
  have hb := measurableSet_toMeasurable ν B
  have ht : MeasurableSet T := he.inter (hb.preimage measurable_snd)
  calc
    a * μ A ≤ (μ.prod ν) T := by
      rw [Measure.prod_apply ht]
      refine le_trans ?_ (mul_meas_ge_le_lintegral (measurable_measure_prodMk_left ht) a)
      apply mul_le_mul_right
      apply measure_mono
      intro u h
      exact (hl u h).trans (measure_mono fun v hv ↦ ⟨hv, subset_toMeasurable ν B (hs u h v hv)⟩)
    _ ≤ b * ν B := by
      rw [Measure.prod_apply_symm ht, ← measure_toMeasurable B, ← lintegral_indicator_const hb b]
      apply lintegral_mono
      apply Set.le_indicator
      · intro v _
        apply le_trans _ (hu v)
        exact measure_mono fun _ h ↦ h.1
      · intro v hv
        have hz : (fun u ↦ (u, v)) ⁻¹' T = ∅ :=
          Set.eq_empty_of_forall_notMem fun _ h ↦ hv h.2
        simp [hz]

/-- If neither measure charges points, almost every point of a subset of a closed rectangle lies in
the open rectangle. -/
theorem ae_restrict_mem_Ioo_prod_Ioo {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [TopologicalSpace α] [PartialOrder α] [OrderClosedTopology α] [OpensMeasurableSpace α]
    [TopologicalSpace β] [PartialOrder β] [OrderClosedTopology β] [OpensMeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [NullSingletonClass μ] [NullSingletonClass ν]
    {s : Set (α × β)} {a b : α} {c d : β} (hs : s ⊆ Set.Icc a b ×ˢ Set.Icc c d) :
    ∀ᵐ p ∂(μ.prod ν).restrict s, p ∈ Set.Ioo a b ×ˢ Set.Ioo c d := by
  have h : Set.Ioo a b ×ˢ Set.Ioo c d =ᵐ[μ.prod ν] Set.Icc a b ×ˢ Set.Icc c d :=
    Measure.set_prod_ae_eq Ioo_ae_eq_Icc Ioo_ae_eq_Icc
  refine ae_restrict_of_ae_restrict_of_subset hs ?_
  filter_upwards [ae_restrict_of_ae h.mem_iff,
    ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)] with p hp hpI
  exact hp.mpr hpI

end MeasureTheory

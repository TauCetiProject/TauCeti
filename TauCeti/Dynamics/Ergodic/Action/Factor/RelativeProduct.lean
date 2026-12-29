/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Action.Factor.Disintegration
public import TauCeti.Dynamics.Ergodic.Action.Joining
public import TauCeti.MeasureTheory.MeasurableSpace.Graph
import TauCeti.Probability.Kernel.Composition.KernelLemmas
import TauCeti.Probability.Kernel.Composition.MeasureCompProd

/-!
# The relatively independent product over a common factor

Let `π : X → Z` and `q : Y → Z` be measurable maps from standard Borel spaces carrying finite
measures `μ` and `ν`, and write `μ_z = factorDisintegration π μ z` and
`ν_z = factorDisintegration q ν z` for the disintegrations over the factors. The *relatively
independent product* `TauCeti.relativeIndependentJoining π q μ ν` is the measure
`∫ (μ_z.prod ν_z) dρ(z)` on `X × Y`, where `ρ = μ.map π`: points of `X` and `Y` are drawn
independently from the fibres over a common point of the base. The *relative self-product*
`TauCeti.relativeSelfJoining π μ` takes `q = π`.

If `π` and `q` carry `μ` and `ν` to the same measure `ρ`, the relative product has marginals `μ`
and `ν` (`TauCeti.isCoupling_relativeIndependentJoining`) and is concentrated on the fibre product
`{(x, y) | π x = q y}` (`TauCeti.ae_relativeIndependentJoining`), so it is the image under the
inclusion of a measure on the fibre product `Function.Pullback π q`
(`TauCeti.map_subtypeVal_relativeIndependentJoiningFiber`). For measure-preserving actions of
a group and factor maps `π`, `q` of actions, the equivariance of the disintegrations
(`TauCeti.IsFactorMapSMul.ae_map_smul_factorDisintegration`) makes it invariant under the diagonal
action (`TauCeti.IsFactorMapSMul.map_smul_relativeIndependentJoining`), so it is a joining
(`TauCeti.IsFactorMapSMul.isJoiningSMul_relativeIndependentJoining`); for the self-product this is
`TauCeti.IsFactorMapSMul.relativeSelfJoining_measurePreserving`.

Over a one-point factor the relative product of probability measures is the ordinary product
(`TauCeti.relativeIndependentJoining_const`), and over the identity factor the relative
self-product is the diagonal coupling `μ.diagonalCoupling` (`TauCeti.relativeSelfJoining_id`).
If `π` and `q` carry `μ` and `ν` to `ρ`, the map `π × q` carries the relative product to the
diagonal coupling `ρ.diagonalCoupling` (`TauCeti.map_prodMap_relativeIndependentJoining`).

## Main definitions

* `TauCeti.relativeIndependentJoining π q μ ν`: the relatively independent product of `μ` and `ν`
  over the factors `π` and `q`.
* `TauCeti.relativeSelfJoining π μ`: the relative self-product of `μ` over `π`.
* `TauCeti.relativeIndependentJoiningFiber π q μ ν`: the relatively independent product as a
  measure on the fibre product `Function.Pullback π q`.

## References

* H. Furstenberg, *Ergodic behavior of diagonal measures and a theorem of Szemerédi on arithmetic
  progressions*, J. Analyse Math. 31 (1977), where relatively independent products over a common
  factor are used for the structure theory behind multiple recurrence.
* E. Glasner, *Ergodic Theory via Joinings*, Mathematical Surveys and Monographs 101, AMS, 2003,
  the relatively independent joining over a common factor.
-/

public section

namespace TauCeti

open MeasureTheory ProbabilityTheory

variable {X Y Z : Type*} [MeasurableSpace X] [StandardBorelSpace X] [Nonempty X]
  [MeasurableSpace Y] [StandardBorelSpace Y] [Nonempty Y] [MeasurableSpace Z]
  {μ : Measure X} [IsFiniteMeasure μ] {ν : Measure Y} [IsFiniteMeasure ν] {ρ : Measure Z}
  {π : X → Z} {q : Y → Z}

/-- The **relatively independent product** of `μ` and `ν` over the factors `π : X → Z` and
`q : Y → Z`: the measure `∫ (μ_z.prod ν_z) dρ(z)` on `X × Y`, where `μ_z` and `ν_z` are the
disintegrations of `μ` over `π` and of `ν` over `q`, and `ρ = μ.map π`. -/
noncomputable def relativeIndependentJoining (π : X → Z) (q : Y → Z) (μ : Measure X)
    (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] : Measure (X × Y) :=
  (factorDisintegration π μ ×ₖ factorDisintegration q ν) ∘ₘ μ.map π

theorem relativeIndependentJoining_def (π : X → Z) (q : Y → Z) (μ : Measure X) (ν : Measure Y)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    relativeIndependentJoining π q μ ν =
      (factorDisintegration π μ ×ₖ factorDisintegration q ν) ∘ₘ μ.map π :=
  (rfl)

/-- The **relative self-product** of `μ` over the factor `π`: the relatively independent product
of `μ` with itself over `π`. -/
noncomputable def relativeSelfJoining (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    Measure (X × X) :=
  relativeIndependentJoining π π μ μ

theorem relativeSelfJoining_def (π : X → Z) (μ : Measure X) [IsFiniteMeasure μ] :
    relativeSelfJoining π μ = relativeIndependentJoining π π μ μ :=
  (rfl)

/-- The relatively independent product of finite measures is a finite measure. -/
instance isFiniteMeasure_relativeIndependentJoining :
    IsFiniteMeasure (relativeIndependentJoining π q μ ν) := by
  rw [relativeIndependentJoining_def]
  infer_instance

/-- The relative self-product of a finite measure is a finite measure. -/
instance isFiniteMeasure_relativeSelfJoining : IsFiniteMeasure (relativeSelfJoining π μ) := by
  rw [relativeSelfJoining_def]
  infer_instance

/-- The relatively independent product of probability measures is a probability measure. -/
instance isProbabilityMeasure_relativeIndependentJoining [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (relativeIndependentJoining π q μ ν) := by
  rw [relativeIndependentJoining_def]
  infer_instance

/-- The relative self-product of a probability measure is a probability measure. -/
instance isProbabilityMeasure_relativeSelfJoining [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (relativeSelfJoining π μ) := by
  rw [relativeSelfJoining_def]
  infer_instance

/-- If `π` carries `μ` to `ρ`, the relatively independent product is `∫ (μ_z.prod ν_z) dρ(z)`. -/
theorem relativeIndependentJoining_eq_comp (hπ : MeasurePreserving π μ ρ) :
    relativeIndependentJoining π q μ ν =
      (factorDisintegration π μ ×ₖ factorDisintegration q ν) ∘ₘ ρ := by
  rw [relativeIndependentJoining_def, hπ.map_eq]

/-- The relatively independent product first samples `x` from `μ`. It then samples the second
coordinate from `factorDisintegration q ν (π x)`. Only `π` needs to be measurable. -/
theorem relativeIndependentJoining_eq_compProd (hπ : Measurable π) :
    relativeIndependentJoining π q μ ν = μ ⊗ₘ (factorDisintegration q ν).comap π hπ := by
  have hp : MeasurePreserving π μ (μ.map π) := ⟨hπ, rfl⟩
  have hg : Measurable (fun x ↦ (π x, x)) := hπ.prodMk measurable_id
  rw [relativeIndependentJoining_def, ← Measure.snd_compProd,
    ← Kernel.compProd_prodMkRight_eq_prod, Measure.snd, ← Measure.compProd_assoc',
    Measure.map_map measurable_snd (by fun_prop), compProd_factorDisintegration hp,
    ← Measure.map_prodMap_compProd_comap μ _ hg,
    Measure.map_map (by fun_prop) (by fun_prop)]
  change (μ ⊗ₘ (factorDisintegration q ν).comap π hπ).map id = _
  exact Measure.map_id

/-- The relative self-joining first samples a point and then samples its conditional law. -/
theorem relativeSelfJoining_eq_compProd (hπ : Measurable π) :
    relativeSelfJoining π μ = μ ⊗ₘ (factorDisintegration π μ).comap π hπ := by
  rw [relativeSelfJoining_def, relativeIndependentJoining_eq_compProd hπ]

/-- **First marginal.** If `π` carries `μ` to `ρ`, the first marginal of the relatively independent
product of `μ` and `ν` is `μ`. -/
theorem fst_relativeIndependentJoining (hπ : MeasurePreserving π μ ρ) :
    (relativeIndependentJoining π q μ ν).fst = μ := by
  rw [relativeIndependentJoining_eq_comp hπ, Measure.fst, Measure.map_comp _ _ measurable_fst,
    ← Kernel.fst_eq, Kernel.fst_prod, factorDisintegration_comp hπ]

/-- **Marginals.** If `π` and `q` carry `μ` and `ν` to the same measure `ρ`, the relatively
independent product of `μ` and `ν` is a coupling of `μ` and `ν`. -/
theorem isCoupling_relativeIndependentJoining (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) : IsCoupling (relativeIndependentJoining π q μ ν) μ ν where
  fst_eq := fst_relativeIndependentJoining hπ
  snd_eq := by
    rw [relativeIndependentJoining_eq_comp hπ, Measure.snd, Measure.map_comp _ _ measurable_snd,
      ← Kernel.snd_eq, Kernel.snd_prod, factorDisintegration_comp hq]

/-- If `π` carries `μ` to `ρ`, then `π` applied to the first coordinate carries the relatively
independent product of `μ` and `ν` to `ρ`. -/
theorem measurePreserving_comp_fst_relativeIndependentJoining (hπ : MeasurePreserving π μ ρ) :
    MeasurePreserving (fun p : X × Y ↦ π p.1) (relativeIndependentJoining π q μ ν) ρ :=
  hπ.comp ⟨measurable_fst, fst_relativeIndependentJoining hπ⟩

/-- **Concentration on the fibre product.** If `π` and `q` carry `μ` and `ν` to the same measure
`ρ`, then almost every point `(x, y)` for the relatively independent product has `π x = q y`. -/
theorem ae_relativeIndependentJoining [MeasurableEq Z] (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) : ∀ᵐ p ∂relativeIndependentJoining π q μ ν, π p.1 = q p.2 := by
  have hs := hπ.measurable.measurableSet_fiberProduct hq.measurable
  rw [relativeIndependentJoining_eq_comp hπ]
  refine Measure.ae_comp_of_ae_ae hs ?_
  filter_upwards [ae_ae_factorDisintegration hπ, ae_ae_factorDisintegration hq] with z hx hy
  rw [Kernel.prod_apply]
  refine (Measure.ae_prod_iff_ae_ae (p := fun p : X × Y ↦ π p.1 = q p.2) hs).2 ?_
  filter_upwards [hx] with x hx
  filter_upwards [hy] with y hy
  rw [hx, hy]

/-- **Disintegration over the first factor.** If `π` carries `μ` to `ρ`, the disintegration of
the relatively independent product over `p ↦ π p.1` is, `ρ`-almost everywhere, the fibrewise
product of the disintegrations of `μ` over `π` and of `ν` over `q`. -/
theorem factorDisintegration_comp_fst_relativeIndependentJoining_ae_eq [MeasurableEq Z]
    (hπ : MeasurePreserving π μ ρ) :
    factorDisintegration (fun p : X × Y ↦ π p.1) (relativeIndependentJoining π q μ ν) =ᵐ[ρ]
      factorDisintegration π μ ×ₖ factorDisintegration q ν := by
  refine (ae_eq_factorDisintegration (measurePreserving_comp_fst_relativeIndependentJoining hπ)
    ?_ (relativeIndependentJoining_eq_comp hπ).symm).symm
  filter_upwards [ae_ae_factorDisintegration hπ] with z hz
  rw [Kernel.prod_apply]
  exact Measure.quasiMeasurePreserving_fst.ae hz

section Fiber

/-- The **relatively independent product on the fibre product**: the restriction of the
relatively independent product of `μ` and `ν` over `π` and `q` to the fibre product
`Function.Pullback π q`, as a measure on this subtype of `X × Y`. -/
noncomputable def relativeIndependentJoiningFiber (π : X → Z) (q : Y → Z) (μ : Measure X)
    (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Measure (π.Pullback q) :=
  (relativeIndependentJoining π q μ ν).comap Subtype.val

theorem relativeIndependentJoiningFiber_def (π : X → Z) (q : Y → Z) (μ : Measure X)
    (ν : Measure Y) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    relativeIndependentJoiningFiber π q μ ν =
      (relativeIndependentJoining π q μ ν).comap Subtype.val :=
  (rfl)

variable [MeasurableEq Z]

/-- **The fibre product carries the relatively independent product.** If `π` and `q` carry `μ` and
`ν` to `ρ`, the image of the measure on the fibre product under the inclusion is the relatively
independent product. -/
theorem map_subtypeVal_relativeIndependentJoiningFiber (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) :
    (relativeIndependentJoiningFiber π q μ ν).map Subtype.val =
      relativeIndependentJoining π q μ ν := by
  rw [relativeIndependentJoiningFiber_def]
  exact (map_comap_subtypeVal (hπ.measurable.measurableSet_fiberProduct hq.measurable) _).trans
    (Measure.restrict_eq_self_of_ae_mem (ae_relativeIndependentJoining hπ hq))

/-- The inclusion of the fibre product is measure preserving onto the relatively independent
product. -/
theorem measurePreserving_subtypeVal_relativeIndependentJoiningFiber
    (hπ : MeasurePreserving π μ ρ) (hq : MeasurePreserving q ν ρ) :
    MeasurePreserving Subtype.val (relativeIndependentJoiningFiber π q μ ν)
      (relativeIndependentJoining π q μ ν) :=
  ⟨measurable_subtypeVal, map_subtypeVal_relativeIndependentJoiningFiber hπ hq⟩

/-- The measure of any set of the fibre product is the relatively independent product of its
image under the inclusion. -/
theorem relativeIndependentJoiningFiber_apply (hπ : Measurable π) (hq : Measurable q)
    (s : Set (π.Pullback q)) :
    relativeIndependentJoiningFiber π q μ ν s =
      relativeIndependentJoining π q μ ν (Subtype.val '' s) := by
  rw [relativeIndependentJoiningFiber_def]
  exact comap_subtypeVal_apply (hπ.measurableSet_fiberProduct hq) _ s

/-- The measure on the fibre product of probability measures is a probability measure. -/
theorem isProbabilityMeasure_relativeIndependentJoiningFiber [IsProbabilityMeasure μ]
    (hπ : MeasurePreserving π μ ρ) (hq : MeasurePreserving q ν ρ) :
    IsProbabilityMeasure (relativeIndependentJoiningFiber π q μ ν) := by
  rw [relativeIndependentJoiningFiber_def]
  refine (MeasurableEmbedding.subtypeVal
    (hπ.measurable.measurableSet_fiberProduct hq.measurable)).isProbabilityMeasure_comap ?_
  rw [Subtype.range_coe]
  exact ae_relativeIndependentJoining hπ hq

end Fiber

/-- **Over a one-point factor the relative product of probability measures is their product**
`μ.prod ν`. -/
@[simp]
theorem relativeIndependentJoining_const [MeasurableSingletonClass Z] [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (c : Z) :
    relativeIndependentJoining (fun _ : X ↦ c) (fun _ : Y ↦ c) μ ν = μ.prod ν := by
  rw [relativeIndependentJoining_def, Measure.map_const, measure_univ, one_smul,
    Measure.dirac_bind (Kernel.measurable _), Kernel.prod_apply, factorDisintegration_const_apply,
    factorDisintegration_const_apply]

/-- **Over the identity factor the relative self-product is the diagonal coupling**, the
pushforward of `μ` along `x ↦ (x, x)`. -/
@[simp]
theorem relativeSelfJoining_id : relativeSelfJoining (id : X → X) μ = μ.diagonalCoupling := by
  rw [relativeSelfJoining_def, relativeIndependentJoining_def, Measure.map_id,
    Measure.comp_congr (κ := factorDisintegration id μ ×ₖ factorDisintegration id μ)
      (η := Kernel.deterministic (fun x : X ↦ (x, x)) (measurable_id.prodMk measurable_id)) ?_,
    Measure.deterministic_comp_eq_map, (Measure.measurePreserving_diagonal μ).map_eq]
  filter_upwards [factorDisintegration_id_ae_eq (μ := μ)] with x hx
  rw [Kernel.prod_apply, hx, Kernel.id_apply, Measure.dirac_prod_dirac, Kernel.deterministic_apply]

/-- **The factors carry the relative product to the diagonal.** If `π` and `q` carry `μ` and `ν`
to the same measure `ρ`, then `π × q` carries the relatively independent product of `μ` and `ν` to
the diagonal coupling `ρ.diagonalCoupling`. -/
theorem map_prodMap_relativeIndependentJoining [MeasurableEq Z] (hπ : MeasurePreserving π μ ρ)
    (hq : MeasurePreserving q ν ρ) :
    (relativeIndependentJoining π q μ ν).map (Prod.map π q) = ρ.diagonalCoupling := by
  -- Almost everywhere, `π × q` factors through the first coordinate and the diagonal.
  have hdiag : Prod.map π q =ᵐ[relativeIndependentJoining π q μ ν]
      (fun z ↦ (z, z)) ∘ π ∘ Prod.fst := by
    filter_upwards [ae_relativeIndependentJoining hπ hq] with p hp
    exact Prod.ext rfl hp.symm
  rw [Measure.map_congr hdiag, ← Measure.map_map (Measure.measurePreserving_diagonal ρ).measurable
    (hπ.measurable.comp measurable_fst), ← Measure.map_map hπ.measurable measurable_fst,
    ← Measure.fst, (isCoupling_relativeIndependentJoining hπ hq).fst_eq, hπ.map_eq,
    (Measure.measurePreserving_diagonal ρ).map_eq]

section Action

variable {G : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]
  [MeasurableConstSMul G X] [MeasurableConstSMul G Y] [MeasurableConstSMul G Z]
  [SMulInvariantMeasure G X μ] [SMulInvariantMeasure G Y ν] [MeasurableEq Z]

/-- **Invariance of the relative product.** Let a group `G` act measurably on `X`, `Y` and `Z`,
with `μ` and `ν` invariant, and let `π` and `q` be factor maps of the actions onto the same
`(Z, ρ)`. Then the relatively independent product is invariant under the diagonal action. -/
@[to_additive /-- **Invariance of the relative product.** Let an additive group `G` act
measurably on `X`, `Y` and `Z`, with `μ` and `ν` invariant, and let `π` and `q` be factor maps of
the actions onto the same `(Z, ρ)`. Then the relatively independent product is invariant under
the diagonal action. -/]
theorem IsFactorMapSMul.map_smul_relativeIndependentJoining (hπ : IsFactorMapSMul G π μ ρ)
    (hq : IsFactorMapSMul G q ν ρ) (g : G) :
    (relativeIndependentJoining π q μ ν).map (g • ·) = relativeIndependentJoining π q μ ν := by
  have : SMulInvariantMeasure G Z ρ := hπ.smulInvariantMeasure
  set κ := factorDisintegration π μ ×ₖ factorDisintegration q ν
  have hg : Measurable (g • · : Z → Z) := measurable_const_smul g
  -- Translating the fibre measures over `z` gives the fibre measures over `g • z`.
  have hκ : ∀ᵐ z ∂ρ, (κ.map (g • ·)) z = κ (g • z) := by
    filter_upwards [hπ.ae_map_smul_factorDisintegration g, hq.ae_map_smul_factorDisintegration g]
      with z hx hy
    have hprod : (g • · : X × Y → X × Y) = Prod.map (g • ·) (g • ·) :=
      funext fun ⟨_, _⟩ ↦ Prod.smul_mk ..
    rw [Kernel.map_apply _ (measurable_const_smul g), Kernel.prod_apply,
      Kernel.prod_apply, ← hx, ← hy, hprod]
    exact (Measure.map_prod_map _ _ (measurable_const_smul g) (measurable_const_smul g)).symm
  rw [relativeIndependentJoining_eq_comp hπ.measurePreserving,
    Measure.map_comp _ _ (measurable_const_smul g), Measure.bind_congr_right hκ,
    ← Measure.bind_map hg.aemeasurable κ.aemeasurable, (measurePreserving_smul g ρ).map_eq]

/-- The relatively independent product of invariant measures over factor maps of actions onto a
common factor is invariant under the diagonal action. -/
@[to_additive /-- The relatively independent product of invariant measures over factor maps of
additive actions onto a common factor is invariant under the diagonal action. -/]
theorem IsFactorMapSMul.smulInvariantMeasure_relativeIndependentJoining
    (hπ : IsFactorMapSMul G π μ ρ) (hq : IsFactorMapSMul G q ν ρ) :
    SMulInvariantMeasure G (X × Y) (relativeIndependentJoining π q μ ν) :=
  ⟨fun g s hs ↦ by
    rw [← Measure.map_apply (measurable_const_smul g) hs,
      hπ.map_smul_relativeIndependentJoining hq g]⟩

/-- **The relative product is a joining.** The relatively independent product of invariant
measures over factor maps of actions onto a common factor is a joining of `μ` and `ν`. -/
@[to_additive /-- **The relative product is a joining.** The relatively independent product of
invariant measures over factor maps of additive actions onto a common factor is a joining of `μ`
and `ν`. -/]
theorem IsFactorMapSMul.isJoiningSMul_relativeIndependentJoining (hπ : IsFactorMapSMul G π μ ρ)
    (hq : IsFactorMapSMul G q ν ρ) :
    IsJoiningSMul G μ ν (relativeIndependentJoining π q μ ν) where
  isCoupling := isCoupling_relativeIndependentJoining hπ.measurePreserving hq.measurePreserving
  smulInvariantMeasure := hπ.smulInvariantMeasure_relativeIndependentJoining hq

/-- **Invariance of the relative self-product.** For a factor map `π` of a measure-preserving
action of a group, each `g` preserves the relative self-product of `μ` over `π` under the diagonal
action. -/
@[to_additive /-- **Invariance of the relative self-product.** For a factor map `π` of a
measure-preserving additive action of a group, each `g` preserves the relative self-product of `μ`
over `π` under the diagonal action. -/]
theorem IsFactorMapSMul.relativeSelfJoining_measurePreserving (hπ : IsFactorMapSMul G π μ ρ)
    (g : G) :
    MeasurePreserving (g • · : X × X → X × X) (relativeSelfJoining π μ)
      (relativeSelfJoining π μ) := by
  rw [relativeSelfJoining_def]
  exact ⟨measurable_const_smul g, hπ.map_smul_relativeIndependentJoining hπ g⟩

end Action

end TauCeti

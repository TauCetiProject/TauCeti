/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.Quotient
public import TauCeti.Topology.Constructions.Pi
public import Mathlib.Topology.Homeomorph.Quotient

/-!
# Ordered and unordered configuration spaces

For an index type `ι` and a topological space `X`, the *ordered configuration space*
`TauCeti.OrderedConfiguration ι X` is the space of injective maps `ι → X`, that is, of `ι`-labelled
families of pairwise distinct points of `X`, with the topology induced from the product `ι → X`.
The group `Equiv.Perm ι` acts on it by relabelling, `(σ • z) i = z (σ⁻¹ i)`, and the *unordered
configuration space* `TauCeti.UnorderedConfiguration ι X` is the orbit space of this action with
the quotient topology. For `ι = Fin n` and `X = ℂ` these are the spaces `PConf_n(ℂ)` and
`Conf_n(ℂ)` whose fundamental groups are the pure braid group and the braid group on `n` strands.

The relabelling action is free, because a configuration is injective, and two ordered
configurations have the same image in the unordered configuration space exactly when they have the
same set of points. When `ι` is finite and `X` is Hausdorff, the ordered configuration space is
open in `ι → X`, and the order-forgetting projection is a covering map: around a configuration
`z`, pairwise disjoint open neighbourhoods `U i` of the points `z i` give the box
`{w | ∀ i, w i ∈ U i}`, which is disjoint from its translates by the nontrivial permutations. Thus
the projection is a quotient covering map for `Equiv.Perm ι`, and in particular a finite cover.
No local compactness of `X` is needed.

For `ι = Fin n` the ordered configurations are the points of the open set
`TauCeti.injectiveTupleOpens X n` of the product, which `TauCeti.ofFnNodup` maps onto the open set
`TauCeti.nodupSymOpens X n` of tuples without repeated points in the symmetric power `Sym X n`,
with the orbits of the relabelling action as fibres. The orbit space is used here because the
covering by the ordered configuration space, and with it the permutation attached to a loop of
unordered configurations, is part of its construction.

A homeomorphism `e : X ≃ₜ Y` moves every point of a configuration, which keeps the points pairwise
distinct. This gives a homeomorphism `Homeomorph.orderedConfigurationCongr e` of ordered
configuration spaces commuting with relabelling, and hence a homeomorphism
`Homeomorph.unorderedConfigurationCongr e` of unordered configuration spaces commuting with the
order-forgetting projections. Their inverses are induced by `e.symm`.

## Main definitions

* `TauCeti.OrderedConfiguration ι X`: injective maps `ι → X`, with the subspace topology.
* `TauCeti.OrderedConfiguration.instMulAction`: the relabelling action of `Equiv.Perm ι`.
* `TauCeti.UnorderedConfiguration ι X`: the orbit space of the relabelling action.
* `TauCeti.UnorderedConfiguration.mk`: the order-forgetting projection.
* `Homeomorph.orderedConfigurationCongr e`, `Homeomorph.unorderedConfigurationCongr e`: the
  homeomorphisms of configuration spaces induced by a homeomorphism `e : X ≃ₜ Y`.

## Main results

* `TauCeti.OrderedConfiguration.instIsCancelSMul`: the relabelling action is free.
* `TauCeti.OrderedConfiguration.isOpenEmbedding_val`: for finite `ι` and Hausdorff `X`, the
  ordered configuration space is an open subspace of `ι → X`.
* `TauCeti.UnorderedConfiguration.mk_eq_mk_iff_range_eq`: two ordered configurations define the
  same unordered configuration exactly when they have the same set of points.
* `TauCeti.UnorderedConfiguration.isQuotientCoveringMap_mk`: for finite `ι` and Hausdorff `X`, the
  order-forgetting projection is a quotient covering map for `Equiv.Perm ι`.
* `TauCeti.UnorderedConfiguration.isFiniteCover_mk`: it is a finite cover.
* `Homeomorph.orderedConfigurationCongr_smul`: the induced homeomorphism of ordered configuration
  spaces is equivariant for relabelling.
* `Homeomorph.unorderedConfigurationCongr_mk`: the induced homeomorphisms commute with the
  order-forgetting projections.

## References

* E. Fadell and L. Neuwirth, *Configuration spaces*, Math. Scand. 10 (1962), 111–118.
* J. S. Birman and T. E. Brendle, *Braids: a survey*, arXiv:math/0409205, §1.1, for the
  configuration spaces of the plane and the covering `PConf_n(ℂ) → Conf_n(ℂ)`.
-/

public section

open Function Topology

namespace TauCeti

variable {ι X : Type*}

/-- The ordered configuration space of `ι`-labelled pairwise distinct points of `X`: the injective
maps `ι → X`, with the topology induced from the product `ι → X`. -/
abbrev OrderedConfiguration (ι X : Type*) : Type _ :=
  {z : ι → X // Injective z}

namespace OrderedConfiguration

/-- Permutations of the labels act on ordered configurations by relabelling:
`(σ • z) i = z (σ⁻¹ i)`, so that the point labelled `i` receives the label `σ i`. -/
instance instMulAction : MulAction (Equiv.Perm ι) (OrderedConfiguration ι X) where
  smul σ z := ⟨fun i ↦ z.val (σ⁻¹ i), z.property.comp σ⁻¹.injective⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

@[simp]
theorem smul_apply (σ : Equiv.Perm ι) (z : OrderedConfiguration ι X) (i : ι) :
    (σ • z).val i = z.val (σ⁻¹ i) :=
  (rfl)

theorem coe_smul (σ : Equiv.Perm ι) (z : OrderedConfiguration ι X) :
    (σ • z).val = z.val ∘ ⇑σ⁻¹ :=
  (rfl)

/-- The relabelling action on ordered configurations is free: a permutation fixing a configuration
fixes every label, because the points of a configuration are pairwise distinct. -/
instance instIsCancelSMul : IsCancelSMul (Equiv.Perm ι) (OrderedConfiguration ι X) :=
  isCancelSMul_iff_eq_one_of_smul_eq.mpr fun _ z h ↦
    inv_eq_one.mp (Equiv.ext fun i ↦ z.property (congrFun (congrArg Subtype.val h) i))

variable [TopologicalSpace X]

instance instContinuousConstSMul :
    ContinuousConstSMul (Equiv.Perm ι) (OrderedConfiguration ι X) where
  continuous_const_smul σ :=
    Continuous.subtype_mk (f := fun z : OrderedConfiguration ι X ↦ fun i ↦ z.val (σ⁻¹ i))
      (continuous_pi fun i ↦ (continuous_apply (σ⁻¹ i)).comp continuous_subtypeVal) _

/-- For finitely many labels and a Hausdorff space `X`, the ordered configuration space is an open
subspace of the product `ι → X`. -/
theorem isOpenEmbedding_val [Finite ι] [T2Space X] :
    IsOpenEmbedding (Subtype.val : OrderedConfiguration ι X → ι → X) :=
  isOpen_setOf_injective.isOpenEmbedding_subtypeVal

/-- **Evenly covered boxes.** For finitely many labels and a Hausdorff space `X`, every ordered
configuration `z` has a neighbourhood that is moved off itself by every nontrivial relabelling:
a box of pairwise disjoint open neighbourhoods of the points of `z`. -/
theorem exists_nhds_image_smul_inter_nonempty_imp_eq_one [Finite ι] [T2Space X]
    (z : OrderedConfiguration ι X) :
    ∃ U ∈ 𝓝 z, ∀ σ : Equiv.Perm ι, ((σ • ·) '' U ∩ U).Nonempty → σ = 1 := by
  obtain ⟨V, hV, hdisj⟩ := (Set.finite_range z.val).t2_separation
  refine ⟨Subtype.val ⁻¹' Set.pi Set.univ fun i ↦ V (z.val i), ?_, ?_⟩
  · exact continuous_subtypeVal.continuousAt.preimage_mem_nhds
      (set_pi_mem_nhds Set.finite_univ fun i _ ↦ (hV _).2.mem_nhds (hV _).1)
  · rintro σ ⟨_, ⟨w, hw, rfl⟩, hσw⟩
    refine inv_eq_one.mp (Equiv.ext fun i ↦ z.property ?_)
    -- The point `w (σ⁻¹ i)` lies in the neighbourhoods of both `z (σ⁻¹ i)` and `z i`.
    by_contra hne
    exact Set.disjoint_left.mp
      (hdisj (Set.mem_range_self (σ⁻¹ i)) (Set.mem_range_self i) hne)
      (hw (σ⁻¹ i) (Set.mem_univ _)) (hσw i (Set.mem_univ _))

end OrderedConfiguration

/-- The unordered configuration space of `X`: the orbit space of the ordered configuration space
under relabelling, with the quotient topology. Two ordered configurations give the same point of
it exactly when they consist of the same points of `X`
(`UnorderedConfiguration.mk_eq_mk_iff_range_eq`). -/
abbrev UnorderedConfiguration (ι X : Type*) : Type _ :=
  MulAction.orbitRel.Quotient (Equiv.Perm ι) (OrderedConfiguration ι X)

namespace UnorderedConfiguration

/-- The order-forgetting projection from ordered to unordered configurations. -/
abbrev mk (z : OrderedConfiguration ι X) : UnorderedConfiguration ι X :=
  Quotient.mk'' z

/-- Two ordered configurations define the same unordered configuration exactly when they consist
of the same points. -/
theorem mk_eq_mk_iff_range_eq {z w : OrderedConfiguration ι X} :
    mk z = mk w ↔ Set.range z.val = Set.range w.val := by
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  constructor
  · rintro ⟨σ, rfl⟩
    rw [OrderedConfiguration.coe_smul, σ⁻¹.surjective.range_comp]
  · intro h
    -- The permutation `τ` sends `i` to the label in `w` of the point `z i`.
    let τ : Equiv.Perm ι := (Equiv.ofInjective z.val z.property).trans
      ((Equiv.subtypeEquivRight (Set.ext_iff.mp h)).trans
        (Equiv.ofInjective w.val w.property).symm)
    refine ⟨τ⁻¹, Subtype.ext (funext fun i ↦ ?_)⟩
    simp [τ, Equiv.apply_ofInjective_symm]

variable [TopologicalSpace X]

/-- For finitely many labels and a Hausdorff space `X`, forgetting the order of a configuration is
a quotient covering map for the relabelling action of `Equiv.Perm ι`. -/
theorem isQuotientCoveringMap_mk [Finite ι] [T2Space X] :
    IsQuotientCoveringMap (mk : OrderedConfiguration ι X → UnorderedConfiguration ι X)
      (Equiv.Perm ι) where
  __ := isQuotientMap_quotient_mk'
  continuous_const_smul := continuous_const_smul
  apply_eq_iff_mem_orbit := Quotient.eq''
  disjoint := OrderedConfiguration.exists_nhds_image_smul_inter_nonempty_imp_eq_one

/-- For finitely many labels and a Hausdorff space `X`, forgetting the order of a configuration is
a finite cover. -/
theorem isFiniteCover_mk [Finite ι] [T2Space X] :
    IsFiniteCover (mk : OrderedConfiguration ι X → UnorderedConfiguration ι X) :=
  isQuotientCoveringMap_mk.isFiniteCover

end UnorderedConfiguration

end TauCeti

namespace Homeomorph

open TauCeti

variable {ι X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- A homeomorphism `e : X ≃ₜ Y` induces a homeomorphism of ordered configuration spaces, moving
every point of a configuration by `e`. Since `e` is injective, the moved points stay pairwise
distinct. -/
def orderedConfigurationCongr (e : X ≃ₜ Y) :
    OrderedConfiguration ι X ≃ₜ OrderedConfiguration ι Y :=
  (Homeomorph.piCongrRight fun _ ↦ e).subtype fun z ↦ (e.injective.of_comp_iff z).symm

@[simp]
theorem orderedConfigurationCongr_apply_val (e : X ≃ₜ Y) (z : OrderedConfiguration ι X) (i : ι) :
    (e.orderedConfigurationCongr z).val i = e (z.val i) :=
  (rfl)

theorem coe_orderedConfigurationCongr_apply (e : X ≃ₜ Y) (z : OrderedConfiguration ι X) :
    (e.orderedConfigurationCongr z).val = e ∘ z.val :=
  (rfl)

@[simp]
theorem orderedConfigurationCongr_symm (e : X ≃ₜ Y) :
    (e.orderedConfigurationCongr (ι := ι)).symm = e.symm.orderedConfigurationCongr :=
  (rfl)

@[simp]
theorem orderedConfigurationCongr_refl :
    (Homeomorph.refl X).orderedConfigurationCongr (ι := ι) = Homeomorph.refl _ :=
  (rfl)

theorem orderedConfigurationCongr_trans (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    (e.trans f).orderedConfigurationCongr (ι := ι) =
      e.orderedConfigurationCongr.trans f.orderedConfigurationCongr :=
  (rfl)

/-- The homeomorphism of ordered configuration spaces induced by a homeomorphism of the underlying
spaces commutes with relabelling. -/
@[simp]
theorem orderedConfigurationCongr_smul (e : X ≃ₜ Y) (σ : Equiv.Perm ι)
    (z : OrderedConfiguration ι X) :
    e.orderedConfigurationCongr (σ • z) = σ • e.orderedConfigurationCongr z :=
  (rfl)

/-- A homeomorphism `e : X ≃ₜ Y` induces a homeomorphism of unordered configuration spaces, moving
every point of a configuration by `e`. It is the homeomorphism of orbit spaces induced by the
equivariant homeomorphism `Homeomorph.orderedConfigurationCongr e`. -/
def unorderedConfigurationCongr (e : X ≃ₜ Y) :
    UnorderedConfiguration ι X ≃ₜ UnorderedConfiguration ι Y :=
  Homeomorph.Quotient.congr e.orderedConfigurationCongr fun z w ↦ by
    simp only [MulAction.orbitRel_apply, MulAction.mem_orbit_iff, ← orderedConfigurationCongr_smul,
      e.orderedConfigurationCongr.injective.eq_iff]

/-- **Cover equation.** The homeomorphisms of configuration spaces induced by a homeomorphism of
the underlying spaces commute with the order-forgetting projections. -/
@[simp]
theorem unorderedConfigurationCongr_mk (e : X ≃ₜ Y) (z : OrderedConfiguration ι X) :
    e.unorderedConfigurationCongr (UnorderedConfiguration.mk z) =
      UnorderedConfiguration.mk (e.orderedConfigurationCongr z) :=
  (rfl)

@[simp]
theorem unorderedConfigurationCongr_symm (e : X ≃ₜ Y) :
    (e.unorderedConfigurationCongr (ι := ι)).symm = e.symm.unorderedConfigurationCongr :=
  (rfl)

@[simp]
theorem unorderedConfigurationCongr_refl :
    (Homeomorph.refl X).unorderedConfigurationCongr (ι := ι) = Homeomorph.refl _ :=
  Homeomorph.ext fun z ↦ Quotient.inductionOn z fun _ ↦ (rfl)

theorem unorderedConfigurationCongr_trans (e : X ≃ₜ Y) (f : Y ≃ₜ Z) :
    (e.trans f).unorderedConfigurationCongr (ι := ι) =
      e.unorderedConfigurationCongr.trans f.unorderedConfigurationCongr :=
  Homeomorph.ext fun z ↦ Quotient.inductionOn z fun _ ↦ (rfl)

end Homeomorph

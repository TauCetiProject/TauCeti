/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Covering.Quotient
public import TauCeti.Topology.Constructions.Pi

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

## Main definitions

* `TauCeti.OrderedConfiguration ι X`: injective maps `ι → X`, with the subspace topology.
* `TauCeti.OrderedConfiguration.instMulAction`: the relabelling action of `Equiv.Perm ι`.
* `TauCeti.UnorderedConfiguration ι X`: the orbit space of the relabelling action.
* `TauCeti.UnorderedConfiguration.mk`: the order-forgetting projection.

## Main results

* `TauCeti.OrderedConfiguration.instIsCancelSMul`: the relabelling action is free.
* `TauCeti.OrderedConfiguration.isOpenEmbedding_val`: for finite `ι` and Hausdorff `X`, the
  ordered configuration space is an open subspace of `ι → X`.
* `TauCeti.UnorderedConfiguration.mk_eq_mk_iff_range_eq`: two ordered configurations define the
  same unordered configuration exactly when they have the same set of points.
* `TauCeti.UnorderedConfiguration.isQuotientCoveringMap_mk`: for finite `ι` and Hausdorff `X`, the
  order-forgetting projection is a quotient covering map for `Equiv.Perm ι`.
* `TauCeti.UnorderedConfiguration.isFiniteCover_mk`: it is a finite cover.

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

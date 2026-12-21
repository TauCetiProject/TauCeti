/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.OrderClass

/-!
# Binary relations, linear orders and orbit closures

The space `TauCeti.BinRel M` of binary relations on `M`, coded as `M → M → Bool` with the product
topology, is a compact Hausdorff space on which `Equiv.Perm M` acts by the logic action
`(g • r) x y = r (g⁻¹ x) (g⁻¹ y)`. It is homeomorphic, equivariantly, to the space of relational
configurations of `Language.order` on `M`, through the codes `TauCeti.RelationalConfiguration.ofRel`
of relations. So the action is jointly continuous when `M` is discrete.

The strict linear orders on `M` form a closed invariant subset, so a flow of every subgroup of
`Equiv.Perm M`. The orbit closure of a relation `r` under a subgroup `H` is a closed `H`-invariant
subset, and its points are described by finite restrictions: `s` lies in the orbit closure exactly
when, on every finite set, `s` agrees with some translate `g • r`, `g ∈ H` (Kechris, Pestov and
Todorcevic, Proposition 7.1). So when every linear order agrees on every finite set with a
translate of a linear order `r`, the orbit closure of `r` is the space of all linear orders.

The results hold for every relation and every subgroup `H` of `Equiv.Perm M`. Kechris, Pestov and
Todorcevic take for `H` the automorphism group of a structure on `M`; that specialization is not
made here.

## Main definitions

* `TauCeti.BinRel M`: binary relations on `M`, with the product topology and the logic action.
* `TauCeti.BinRel.homeomorphConfiguration`: the equivariant homeomorphism with the relational
  configurations of `Language.order`.
* `TauCeti.BinRel.linearOrders M`: the strict linear orders on `M`.
* `TauCeti.BinRel.ofLT M`: the strict order of a linearly ordered `M`.
* `TauCeti.BinRel.orbitClosure H r`: the closure of the `H`-orbit of `r`, as an `H`-invariant
  subset.

## Main results

* `TauCeti.BinRel.homeomorphConfiguration_smul`: the homeomorphism intertwines the logic action
  with the relabelling action on configurations.
* `TauCeti.BinRel.instContinuousSMulPerm`: on a discrete `M`, the action of `Equiv.Perm M` is
  jointly continuous.
* `TauCeti.BinRel.isClosed_linearOrders`, `TauCeti.BinRel.smul_mem_linearOrders`: the linear
  orders form a closed invariant subset.
* `TauCeti.BinRel.isClosed_orbitClosure`: orbit closures are closed.
* `TauCeti.BinRel.mem_orbitClosure_iff`: the orbit closure is described by finite restrictions.
* `TauCeti.BinRel.orbitClosure_eq_linearOrders`: the orbit closure of a linear order is the space
  of linear orders when every linear order agrees on every finite set with one of its translates.

## References

* A. S. Kechris, V. G. Pestov and S. Todorcevic, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Proposition 7.1.
-/

public section

open FirstOrder Language Topology

universe w

namespace TauCeti

/-- Binary relations on `M`, coded as `M → M → Bool` with the product topology. -/
@[expose] def BinRel (M : Type w) : Type w := M → M → Bool

namespace BinRel

variable {M : Type w}

instance : TopologicalSpace (BinRel M) := inferInstanceAs (TopologicalSpace (M → M → Bool))

instance : CompactSpace (BinRel M) := inferInstanceAs (CompactSpace (M → M → Bool))

instance : T2Space (BinRel M) := inferInstanceAs (T2Space (M → M → Bool))

/-- The logic action: `(g • r) x y = r (g⁻¹ x) (g⁻¹ y)`. -/
instance : MulAction (Equiv.Perm M) (BinRel M) where
  smul g r := fun x y => r (g⁻¹ x) (g⁻¹ y)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The logic action on binary relations: `(g • r) x y = r (g⁻¹ x) (g⁻¹ y)`. -/
theorem smul_apply (g : Equiv.Perm M) (r : BinRel M) (x y : M) :
    (g • r) x y = r (g⁻¹ x) (g⁻¹ y) := rfl

/-- Evaluating a binary relation at a pair is continuous. -/
theorem continuous_apply_apply (x y : M) : Continuous fun r : BinRel M => r x y :=
  (continuous_apply y).comp (continuous_apply x)

/-- Each permutation acts continuously, whatever the topology on `M`. -/
instance : ContinuousConstSMul (Equiv.Perm M) (BinRel M) :=
  ⟨fun g => continuous_pi fun x => continuous_pi fun y => continuous_apply_apply (g⁻¹ x) (g⁻¹ y)⟩

open RelationalConfiguration

open scoped Classical in
/-- Binary relations are the relational configurations of the order language: a relation `r` is
coded by the configuration `TauCeti.RelationalConfiguration.ofRel` of `r x y = true`, and a
configuration decodes to the relation of its symbol `leSymb`. -/
noncomputable def equivConfiguration (M : Type w) :
    BinRel M ≃ RelationalConfiguration Language.order M where
  toFun r := ofRel fun x y => r x y = true
  invFun c x y := decide (codeRel leSymb c x y)
  left_inv r := by
    funext x y
    simp
  right_inv c := by
    simp only [decide_eq_true_eq]
    exact ofRel_codeRel c

/-- The code of a binary relation is `TauCeti.RelationalConfiguration.ofRel` of the relation. -/
theorem equivConfiguration_apply (r : BinRel M) :
    equivConfiguration M r = ofRel fun x y => r x y = true :=
  (rfl)

/-- The comparison intertwines the logic action with the relabelling action on configurations. -/
theorem equivConfiguration_smul (g : Equiv.Perm M) (r : BinRel M) :
    equivConfiguration M (g • r) = g • equivConfiguration M r := by
  rw [← ofRel_codeRel (g • equivConfiguration M r), equivConfiguration_apply]
  refine congrArg ofRel (funext fun x => funext fun y => ?_)
  simp [equivConfiguration_apply, smul_apply, Equiv.Perm.inv_def]

/-- **Binary relations and configurations of the order language are homeomorphic.** -/
noncomputable def homeomorphConfiguration (M : Type w) :
    BinRel M ≃ₜ RelationalConfiguration Language.order M where
  toEquiv := equivConfiguration M
  continuous_toFun := by
    classical
    refine RelationalConfiguration.continuous_iff.2 fun a => ?_
    induction a using Atom.induction_atom with | @h k R v => ?_
    obtain rfl : k = 2 := by cases R; rfl
    rw [order.relation_eq_leSymb R]
    simp only [Equiv.toFun_as_coe, equivConfiguration_apply, eval_ofRel, Bool.decide_eq_true]
    exact continuous_apply_apply (v 0) (v 1)
  continuous_invFun := continuous_pi fun x => continuous_pi fun y => by
    simp only [Equiv.invFun_as_coe, equivConfiguration, codeRel_iff, Bool.decide_eq_true]
    exact continuous_eval _

/-- The homeomorphism with configurations is equivariant. -/
theorem homeomorphConfiguration_smul (g : Equiv.Perm M) (r : BinRel M) :
    homeomorphConfiguration M (g • r) = g • homeomorphConfiguration M r :=
  equivConfiguration_smul g r

/-- **The logic action on binary relations is jointly continuous** on a discrete `M`, transported
from `TauCeti.RelationalConfiguration.instContinuousSMulPerm`. -/
instance instContinuousSMulPerm [TopologicalSpace M] [DiscreteTopology M] :
    ContinuousSMul (Equiv.Perm M) (BinRel M) := by
  refine ⟨?_⟩
  have h : (fun p : Equiv.Perm M × BinRel M => p.1 • p.2) =
      fun p => (homeomorphConfiguration M).symm (p.1 • homeomorphConfiguration M p.2) := by
    funext p
    rw [← homeomorphConfiguration_smul, Homeomorph.symm_apply_apply]
  rw [h]
  exact (homeomorphConfiguration M).symm.continuous.comp
    (continuous_fst.smul ((homeomorphConfiguration M).continuous.comp continuous_snd))

/-! ### Linear orders -/

/-- The strict linear orders on `M`: irreflexive, transitive and total relations. -/
def linearOrders (M : Type w) : Set (BinRel M) :=
  {r | (∀ x, r x x = false) ∧ (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
    ∀ x y, x ≠ y → r x y = true ∨ r y x = true}

/-- Unfolding lemma for `TauCeti.BinRel.linearOrders`. -/
theorem mem_linearOrders {r : BinRel M} :
    r ∈ linearOrders M ↔ (∀ x, r x x = false) ∧
      (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
        ∀ x y, x ≠ y → r x y = true ∨ r y x = true :=
  Iff.rfl

/-- The linear orders are invariant under the logic action. -/
theorem smul_mem_linearOrders (g : Equiv.Perm M) {r : BinRel M} (hr : r ∈ linearOrders M) :
    g • r ∈ linearOrders M := by
  obtain ⟨h₁, h₂, h₃⟩ := hr
  exact ⟨fun x => h₁ _, fun x y z => h₂ _ _ _, fun x y hxy => h₃ _ _ (g⁻¹.injective.ne hxy)⟩

/-- **The linear orders form a closed subset**: each defining condition constrains finitely many
coordinates. -/
theorem isClosed_linearOrders : IsClosed (linearOrders M) := by
  have h₁ : IsClosed {r : BinRel M | ∀ x, r x x = false} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_apply_apply x x) continuous_const
  have h₂ : IsClosed {r : BinRel M | ∀ x y z, r x y = true → r y z = true → r x z = true} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    exact (isClosed_discrete {b : Bool × Bool × Bool | b.1 = true → b.2.1 = true → b.2.2 = true}
      ).preimage ((continuous_apply_apply x y).prodMk
        ((continuous_apply_apply y z).prodMk (continuous_apply_apply x z)))
  have h₃ : IsClosed {r : BinRel M | ∀ x y, x ≠ y → r x y = true ∨ r y x = true} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {b : Bool × Bool | b.1 = true ∨ b.2 = true}).preimage
      ((continuous_apply_apply x y).prodMk (continuous_apply_apply y x))
  exact h₁.inter (h₂.inter h₃)

/-- The strict order of a linearly ordered `M`. -/
def ofLT (M : Type w) [LinearOrder M] : BinRel M := fun x y => decide (x < y)

/-- Unfolding lemma for `TauCeti.BinRel.ofLT`. -/
theorem ofLT_apply [LinearOrder M] (x y : M) : ofLT M x y = decide (x < y) :=
  (rfl)

/-- The strict order of a linearly ordered `M` is a linear order. -/
theorem ofLT_mem_linearOrders [LinearOrder M] : ofLT M ∈ linearOrders M := by
  refine ⟨fun x => by simp [ofLT], fun x y z => ?_, fun x y hxy => ?_⟩
  · simpa [ofLT] using lt_trans
  · simpa [ofLT] using hxy.lt_or_gt

/-! ### Orbit closures -/

/-- The orbit closure of `r` under a group `H` of permutations, as an `H`-invariant subset. -/
def orbitClosure (H : Subgroup (Equiv.Perm M)) (r : BinRel M) : SubMulAction H (BinRel M) where
  carrier := closure (MulAction.orbit H r)
  smul_mem' c s hs := by
    refine map_mem_closure (continuous_const_smul (c : Equiv.Perm M)) hs ?_
    rintro _ ⟨d, rfl⟩
    exact ⟨c * d, mul_smul c d r⟩

/-- Unfolding lemma for `TauCeti.BinRel.orbitClosure`. -/
theorem coe_orbitClosure (H : Subgroup (Equiv.Perm M)) (r : BinRel M) :
    (orbitClosure H r : Set (BinRel M)) = closure (MulAction.orbit H r) :=
  (rfl)

/-- Orbit closures are closed. -/
theorem isClosed_orbitClosure (H : Subgroup (Equiv.Perm M)) (r : BinRel M) :
    IsClosed (orbitClosure H r : Set (BinRel M)) :=
  isClosed_closure

/-- **The orbit closure by finite restrictions** (Kechris, Pestov and Todorcevic, Proposition 7.1):
`s` lies in the orbit closure of `r` under `H` exactly when, on every finite set `F`, it agrees
with some translate `g • r`, `g ∈ H`. -/
theorem mem_orbitClosure_iff {H : Subgroup (Equiv.Perm M)} {r s : BinRel M} :
    s ∈ orbitClosure H r ↔
      ∀ F : Finset M, ∃ g : H, ∀ x ∈ F, ∀ y ∈ F, ((g : Equiv.Perm M) • r) x y = s x y := by
  change s ∈ closure _ ↔ _
  constructor
  · -- the relations agreeing with `s` on `F` form an open neighbourhood of `s`
    intro hs F
    have hU : IsOpen {t : BinRel M | ∀ x ∈ F, ∀ y ∈ F, t x y = s x y} := by
      simp only [Set.ofPred_forall]
      exact isOpen_biInter_finset fun x _ => isOpen_biInter_finset fun y _ =>
        (isOpen_discrete {s x y}).preimage (continuous_apply_apply x y)
    obtain ⟨_, ht, g, rfl⟩ := mem_closure_iff.1 hs _ hU fun _ _ _ _ => rfl
    exact ⟨g, ht⟩
  · -- a neighbourhood of `s` constrains finitely many coordinates, all inside one finite set
    classical
    intro hall
    rw [mem_closure_iff_nhds]
    intro t ht
    have ht' : (t : Set (M → M → Bool)) ∈
        (Filter.pi fun x => 𝓝 ((s : M → M → Bool) x) : Filter (M → M → Bool)) :=
      (nhds_pi (a := (s : M → M → Bool))).ge ht
    obtain ⟨I, u, hu, hut⟩ := Filter.mem_pi'.1 ht'
    have hu' (x : M) : ∃ J : Finset M, ∃ u' : M → Set Bool, (∀ y, u' y ∈ 𝓝 (s x y)) ∧
        (J : Set M).pi u' ⊆ u x := by
      have := hu x
      rw [nhds_pi, Filter.mem_pi'] at this
      exact this
    choose J u' hu'n hu'J using hu'
    obtain ⟨g, hg⟩ := hall (I ∪ I.biUnion J)
    refine ⟨(g : Equiv.Perm M) • r, hut fun x hx => hu'J x fun y hy => ?_, g, rfl⟩
    change ((g : Equiv.Perm M) • r) x y ∈ u' x y
    rw [hg x (Finset.mem_union_left _ hx) y
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨x, hx, hy⟩))]
    exact mem_of_mem_nhds (hu'n x y)

/-- **The orbit closure of a linear order is the space of linear orders** when every linear order
agrees on every finite set with a translate of it. -/
theorem orbitClosure_eq_linearOrders {H : Subgroup (Equiv.Perm M)} {r : BinRel M}
    (hr : r ∈ linearOrders M)
    (hall : ∀ (F : Finset M) (s : BinRel M), s ∈ linearOrders M →
      ∃ g : H, ∀ x ∈ F, ∀ y ∈ F, ((g : Equiv.Perm M) • r) x y = s x y) :
    (orbitClosure H r : Set (BinRel M)) = linearOrders M := by
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_linearOrders) fun s hs =>
    mem_orbitClosure_iff.2 fun F => hall F s hs
  rintro _ ⟨g, rfl⟩
  exact smul_mem_linearOrders (g : Equiv.Perm M) hr

end BinRel

end TauCeti

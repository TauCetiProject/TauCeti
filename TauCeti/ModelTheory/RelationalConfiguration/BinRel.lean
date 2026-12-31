/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.ModelTheory.RelationalConfiguration.OrderClass
public import TauCeti.Topology.Algebra.MulAction.Orbit.Closure
import TauCeti.Dynamics.SymbolicDynamics.Basic

/-!
# Binary relations, linear orders and orbit closures

The space `TauCeti.BinRel M` of binary relations on `M`, coded as `M → M → Bool` with the product
topology, is a compact Hausdorff space on which `Equiv.Perm M` acts by the logic action
`(g • r) x y = r (g⁻¹ x) (g⁻¹ y)`. It is homeomorphic, equivariantly, to the space of relational
configurations of `Language.order` on `M`, through the codes `TauCeti.RelationalConfiguration.ofRel`
of relations. So the action is jointly continuous when `M` is discrete.

The strict linear orders on `M` form a closed invariant subset, a compact space on which every
subgroup of `Equiv.Perm M` acts, jointly continuously when `M` is discrete. The orbit closure
`TauCeti.orbitClosure H r` of a relation `r` under a subgroup `H` of `Equiv.Perm M` is a closed
`H`-invariant subset, and its points are described by finite restrictions: `s` lies in the orbit
closure exactly when, on every finite set, `s` agrees with some translate `g • r`, `g ∈ H` (Kechris,
Pestov and Todorcevic, Proposition 7.1). So when every linear order agrees on every finite set with
a translate of a linear order `r`, the orbit closure of `r` is the space of all linear orders. This
is the case for the group of all permutations, since any two linear orders of a finite set differ by
a permutation of that set.

The results hold for every relation and every subgroup `H` of `Equiv.Perm M`. Kechris, Pestov and
Todorcevic take for `H` the automorphism group of a structure on `M`; that specialization is not
made here.

## Main definitions

* `TauCeti.BinRel M`: binary relations on `M`, with the product topology and the logic action.
* `TauCeti.BinRel.homeomorphConfiguration`: the equivariant homeomorphism with the relational
  configurations of `Language.order`.
* `TauCeti.BinRel.linearOrders M`: the strict linear orders on `M`, as an invariant subset.
* `TauCeti.BinRel.ofLT M`: the strict order of a linearly ordered `M`.

## Main results

* `TauCeti.BinRel.continuous_eval`, `TauCeti.BinRel.continuous_iff`: evaluation at a pair is
  continuous, and a map into `TauCeti.BinRel M` is continuous exactly when its values at all pairs
  are.
* `TauCeti.BinRel.isOpen_setOf_forall_apply_eq`: prescribing finitely many values is an open
  condition.
* `TauCeti.BinRel.homeomorphConfiguration_smul`: the homeomorphism intertwines the logic action
  with the relabelling action on configurations.
* `TauCeti.BinRel.instContinuousSMulPerm`: on a discrete `M`, the action of `Equiv.Perm M` is
  jointly continuous.
* `TauCeti.BinRel.isClosed_linearOrders`: the linear orders form a closed subset.
* `TauCeti.BinRel.mem_orbitClosure_iff`: the orbit closure is described by finite restrictions.
* `TauCeti.BinRel.orbitClosure_subset_linearOrders`: the orbit closure of a linear order consists of
  linear orders.
* `TauCeti.BinRel.orbitClosure_eq_linearOrders`: the orbit closure of a linear order is the space
  of linear orders when every linear order agrees on every finite set with one of its translates.
* `TauCeti.BinRel.exists_perm_mapsTo_apply_eq`: any two linear orders agree on a finite set up to
  a permutation of that set.
* `TauCeti.BinRel.orbitClosure_top_eq_linearOrders`: under the group of all permutations, the orbit
  closure of a linear order is the space of all linear orders.

## References

* A. S. Kechris, V. G. Pestov and S. Todorcevic, *Fraïssé limits, Ramsey theory, and topological
  dynamics of automorphism groups*, Geom. Funct. Anal. 15 (2005), Proposition 7.1.
-/

public section

open FirstOrder Language Topology
open SymbolicDynamics.FullShift (mem_cylinder)

universe w

namespace TauCeti

/-- Binary relations on `M`, coded as `M → M → Bool` with the product topology. -/
@[expose] def BinRel (M : Type w) : Type w := M → M → Bool

namespace BinRel

variable {M : Type w}

instance : TopologicalSpace (BinRel M) := inferInstanceAs (TopologicalSpace (M → M → Bool))

instance : CompactSpace (BinRel M) := inferInstanceAs (CompactSpace (M → M → Bool))

instance : T2Space (BinRel M) := inferInstanceAs (T2Space (M → M → Bool))

/-- Evaluation of a binary relation at a pair is continuous. -/
theorem continuous_eval (x y : M) : Continuous fun r : BinRel M => r x y :=
  continuous_apply_apply (ρ := fun _ _ : M => Bool) x y

/-- **A map into binary relations is continuous exactly when its value at each pair is.** -/
theorem continuous_iff {X : Type*} [TopologicalSpace X] {f : X → BinRel M} :
    Continuous f ↔ ∀ x y, Continuous fun a => f a x y :=
  ⟨fun hf x y => (continuous_eval x y).comp hf,
    fun h => continuous_pi fun x => continuous_pi fun y => h x y⟩

/-- Prescribing the values of a binary relation at finitely many pairs is an open condition. -/
theorem isOpen_setOf_forall_apply_eq {α : Type*} (F : Finset α) (f : α → M) (c : α → α → Bool) :
    IsOpen {r : BinRel M | ∀ a ∈ F, ∀ b ∈ F, r (f a) (f b) = c a b} := by
  simp only [Set.ofPred_forall]
  exact isOpen_biInter_finset fun a _ => isOpen_biInter_finset fun b _ =>
    (isOpen_discrete {c a b}).preimage (continuous_eval (f a) (f b))

/-- Two binary relations are equal when they agree on every pair. -/
@[ext]
theorem ext {r s : BinRel M} (h : ∀ x y, r x y = s x y) : r = s :=
  funext fun x => funext (h x)

/-- The logic action: `(g • r) x y = r (g⁻¹ x) (g⁻¹ y)`. -/
instance : MulAction (Equiv.Perm M) (BinRel M) where
  smul g r := fun x y => r (g⁻¹ x) (g⁻¹ y)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The logic action on binary relations: `(g • r) x y = r (g⁻¹ x) (g⁻¹ y)`. -/
@[simp]
theorem smul_apply (g : Equiv.Perm M) (r : BinRel M) (x y : M) :
    (g • r) x y = r (g⁻¹ x) (g⁻¹ y) := rfl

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
@[simp]
theorem equivConfiguration_apply (r : BinRel M) :
    equivConfiguration M r = ofRel fun x y => r x y = true :=
  (rfl)

open scoped Classical in
/-- A configuration decodes to the relation of its symbol `leSymb`. -/
@[simp]
theorem equivConfiguration_symm_apply (c : RelationalConfiguration Language.order M) (x y : M) :
    (equivConfiguration M).symm c x y = decide (codeRel leSymb c x y) :=
  (rfl)

/-- The comparison intertwines the logic action with the relabelling action on configurations. -/
theorem equivConfiguration_smul (g : Equiv.Perm M) (r : BinRel M) :
    equivConfiguration M (g • r) = g • equivConfiguration M r := by
  rw [← ofRel_codeRel (g • equivConfiguration M r), equivConfiguration_apply]
  refine congrArg ofRel (funext fun x => funext fun y => ?_)
  simp [equivConfiguration_apply, smul_apply, Equiv.Perm.inv_def]

/-- **Binary relations and configurations of the order language are homeomorphic.** -/
noncomputable def homeomorphConfiguration (M : Type w) :
    BinRel M ≃ₜ RelationalConfiguration Language.order M :=
  have h : Continuous (equivConfiguration M).symm :=
    continuous_iff.2 fun x y => by
      simp only [equivConfiguration, codeRel_iff, Bool.decide_eq_true]
      exact RelationalConfiguration.continuous_eval _
  h.homeoOfEquivCompactToT2.symm

/-- The homeomorphism with configurations is the coding `TauCeti.BinRel.equivConfiguration`. -/
@[simp]
theorem homeomorphConfiguration_apply (r : BinRel M) :
    homeomorphConfiguration M r = equivConfiguration M r :=
  (rfl)

/-- The inverse homeomorphism is the decoding, the inverse of
`TauCeti.BinRel.equivConfiguration`. -/
@[simp]
theorem homeomorphConfiguration_symm_apply (c : RelationalConfiguration Language.order M) :
    (homeomorphConfiguration M).symm c = (equivConfiguration M).symm c :=
  (rfl)

/-- The homeomorphism with configurations is equivariant. -/
theorem homeomorphConfiguration_smul (g : Equiv.Perm M) (r : BinRel M) :
    homeomorphConfiguration M (g • r) = g • homeomorphConfiguration M r := by
  simp only [homeomorphConfiguration_apply, equivConfiguration_smul]

/-- Each permutation acts continuously, whatever the topology on `M`. -/
instance : ContinuousConstSMul (Equiv.Perm M) (BinRel M) :=
  (homeomorphConfiguration M).isInducing.continuousConstSMul id (homeomorphConfiguration_smul _ _)

/-- **The logic action on binary relations is jointly continuous** on a discrete `M`, transported
from `TauCeti.RelationalConfiguration.instContinuousSMulPerm`. -/
instance instContinuousSMulPerm [TopologicalSpace M] [DiscreteTopology M] :
    ContinuousSMul (Equiv.Perm M) (BinRel M) :=
  (homeomorphConfiguration M).isInducing.continuousSMul continuous_id
    (homeomorphConfiguration_smul _ _)

/-! ### Linear orders -/

/-- The strict linear orders on `M`: the relations that are strict total orders, an invariant subset
for the logic action. -/
def linearOrders (M : Type w) : SubMulAction (Equiv.Perm M) (BinRel M) where
  carrier := {r | IsStrictTotalOrder M fun x y => r x y = true}
  smul_mem' g r (_ : IsStrictTotalOrder M fun x y => r x y = true) :=
    g⁻¹.injective.isStrictTotalOrder_onFun fun x y => r x y = true

/-- Unfolding lemma for `TauCeti.BinRel.linearOrders`. -/
@[simp]
theorem mem_linearOrders {r : BinRel M} :
    r ∈ linearOrders M ↔ IsStrictTotalOrder M fun x y => r x y = true :=
  Iff.rfl

/-- The linear orders are the irreflexive, transitive and total relations. -/
theorem mem_linearOrders_iff_forall {r : BinRel M} :
    r ∈ linearOrders M ↔ (∀ x, r x x = false) ∧
      (∀ x y z, r x y = true → r y z = true → r x z = true) ∧
        ∀ x y, x ≠ y → r x y = true ∨ r y x = true := by
  refine mem_linearOrders.trans ⟨fun _ => ⟨fun x => ?_, fun x y z => ?_, fun x y hxy => ?_⟩,
    fun ⟨h₁, h₂, h₃⟩ => { irrefl := fun x => ?_, trans := h₂, trichotomous := fun x y hx hy => ?_ }⟩
  · simpa using irrefl_of (fun x y => r x y = true) x
  · exact trans_of (fun x y => r x y = true)
  · exact (trichotomous_of (fun x y => r x y = true) x y).imp_right fun h => h.resolve_left hxy
  · by_contra hne
    exact (h₃ x y hne).elim hx hy
  · simp [h₁]

/-- **The linear orders form a closed subset**: each defining condition constrains finitely many
coordinates. -/
theorem isClosed_linearOrders : IsClosed (linearOrders M : Set (BinRel M)) := by
  have h₁ : IsClosed {r : BinRel M | ∀ x, r x x = false} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun x => isClosed_eq (continuous_eval x x) continuous_const
  have h₂ : IsClosed {r : BinRel M | ∀ x y z, r x y = true → r y z = true → r x z = true} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun z => ?_
    exact (isClosed_discrete {b : Bool × Bool × Bool | b.1 = true → b.2.1 = true → b.2.2 = true}
      ).preimage ((continuous_eval x y).prodMk
        ((continuous_eval y z).prodMk (continuous_eval x z)))
  have h₃ : IsClosed {r : BinRel M | ∀ x y, x ≠ y → r x y = true ∨ r y x = true} := by
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun x => isClosed_iInter fun y => isClosed_iInter fun _ => ?_
    exact (isClosed_discrete {b : Bool × Bool | b.1 = true ∨ b.2 = true}).preimage
      ((continuous_eval x y).prodMk (continuous_eval y x))
  convert h₁.inter (h₂.inter h₃) using 1
  exact Set.ext fun _ => mem_linearOrders_iff_forall

/-- The space of linear orders is compact. -/
instance : CompactSpace (linearOrders M) :=
  isCompact_iff_compactSpace.1 isClosed_linearOrders.isCompact

/-- The strict order of a linearly ordered `M`. -/
def ofLT (M : Type w) [LinearOrder M] : BinRel M := fun x y => decide (x < y)

/-- Unfolding lemma for `TauCeti.BinRel.ofLT`. -/
@[simp]
theorem ofLT_apply [LinearOrder M] (x y : M) : ofLT M x y = decide (x < y) :=
  (rfl)

/-- The strict order of a linearly ordered `M` is a linear order. -/
theorem ofLT_mem_linearOrders [LinearOrder M] : ofLT M ∈ linearOrders M := by
  simpa [mem_linearOrders, ofLT_apply] using (inferInstance : IsStrictTotalOrder M (· < ·))

/-! ### Orbit closures -/

/-- **The orbit closure by finite restrictions** (Kechris, Pestov and Todorcevic, Proposition 7.1):
`s` lies in the orbit closure of `r` under `H` exactly when, on every finite set `F`, it agrees
with some translate `g • r`, `g ∈ H`. -/
theorem mem_orbitClosure_iff {H : Subgroup (Equiv.Perm M)} {r s : BinRel M} :
    s ∈ orbitClosure H r ↔
      ∀ F : Finset M, ∃ g : H, ∀ x ∈ F, ∀ y ∈ F, ((g : Equiv.Perm M) • r) x y = s x y := by
  -- a basic neighbourhood of `s` prescribes its values on a finite set of pairs
  let e : BinRel M ≃ₜ (M × M → Bool) := (Homeomorph.piCurry (X := M) (Y := M) (Z := Bool)).symm
  have hcyl : s ∈ orbitClosure H r ↔ ∀ U : Finset (M × M), ∃ g : H, ∀ p ∈ U,
      ((g : Equiv.Perm M) • r) p.1 p.2 = s p.1 p.2 := by
    rw [mem_orbitClosure, ← e.injective.mem_set_image, e.image_closure,
      SymbolicDynamics.FullShift.isTopologicalBasis_cylinders.mem_closure_iff]
    -- `e` uncurries: `Homeomorph.piCurry_symm_apply`, for `BinRel M` in place of `M → M → Bool`
    have he (t : BinRel M) (p : M × M) : e t p = t p.1 p.2 := rfl
    refine ⟨fun h U => ?_, ?_⟩
    · obtain ⟨_, hU, _, ⟨g, rfl⟩, rfl⟩ := h _ ⟨(U, e s), rfl⟩ (by simp [mem_cylinder])
      exact ⟨g, by simpa only [mem_cylinder, he, Subgroup.smul_def] using hU⟩
    · rintro h _ ⟨⟨U, t⟩, rfl⟩ ht
      obtain ⟨g, hg⟩ := h U
      simp only [mem_cylinder, he] at ht
      refine ⟨e (g • r), ?_, _, ⟨g, rfl⟩, rfl⟩
      simp only [mem_cylinder, he, Subgroup.smul_def]
      exact fun p hp => (hg p hp).trans (ht p hp)
  classical
  refine hcyl.trans ⟨fun h F => ?_, fun h U => ?_⟩
  · obtain ⟨g, hg⟩ := h (F ×ˢ F)
    exact ⟨g, fun x hx y hy => hg (x, y) (Finset.mk_mem_product hx hy)⟩
  · obtain ⟨g, hg⟩ := h (U.image Prod.fst ∪ U.image Prod.snd)
    exact ⟨g, fun p hp => hg _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hp)) _
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hp))⟩

/-- The orbit closure of a linear order, under any group of permutations, consists of linear
orders. -/
theorem orbitClosure_subset_linearOrders {H : Subgroup (Equiv.Perm M)} {r : BinRel M}
    (hr : r ∈ linearOrders M) : (orbitClosure H r : Set (BinRel M)) ⊆ linearOrders M := by
  -- the linear orders, as an `H`-invariant subset
  let S : SubMulAction H (BinRel M) :=
    { carrier := linearOrders M
      smul_mem' := fun g _ hs => (linearOrders M).smul_mem (g : Equiv.Perm M) hs }
  have hS : IsClosed (S : Set (BinRel M)) := isClosed_linearOrders
  exact (orbitClosure_le_iff hS).2 hr

/-- **The orbit closure of a linear order is the space of linear orders** when every linear order
agrees on every finite set with a translate of it. -/
theorem orbitClosure_eq_linearOrders {H : Subgroup (Equiv.Perm M)} {r : BinRel M}
    (hr : r ∈ linearOrders M)
    (hall : ∀ (F : Finset M) (s : BinRel M), s ∈ linearOrders M →
      ∃ g : H, ∀ x ∈ F, ∀ y ∈ F, ((g : Equiv.Perm M) • r) x y = s x y) :
    (orbitClosure H r : Set (BinRel M)) = linearOrders M :=
  Set.Subset.antisymm (orbitClosure_subset_linearOrders hr) fun s hs =>
    mem_orbitClosure_iff.2 fun F => hall F s hs

/-- A finite set `F`, ordered by a linear order `r`, is enumerated increasingly by `Fin F.card`. -/
private theorem exists_equiv_fin {r : BinRel M} (hr : r ∈ linearOrders M) (F : Finset M) :
    ∃ e : Fin F.card ≃ F, ∀ i j, r (e i) (e j) = true ↔ i < j := by
  classical
  have := mem_linearOrders.1 hr
  let _ : LinearOrder M := linearOrderOfSTO fun x y => r x y = true
  -- the strict order of `linearOrderOfSTO` is by definition the given relation
  have hlt (x y : M) : x < y ↔ r x y = true := Iff.rfl
  exact ⟨(F.orderIsoOfFin rfl).toEquiv, fun i j => by
    rw [← hlt, Subtype.coe_lt_coe, OrderIso.coe_toEquiv, OrderIso.lt_iff_lt]⟩

/-- **Two linear orders agree on a finite set up to a permutation of it.** For linear orders `r`
and `s` of `M` and a finite `F ⊆ M`, some permutation `g` of `M` maps `F` to itself and carries the
restriction of `s` to `F` to the restriction of `r`: `r (g x) (g y) = s x y` for `x, y ∈ F`. -/
theorem exists_perm_mapsTo_apply_eq {r s : BinRel M} (hr : r ∈ linearOrders M)
    (hs : s ∈ linearOrders M) (F : Finset M) :
    ∃ g : Equiv.Perm M, Set.MapsTo g F F ∧ ∀ x ∈ F, ∀ y ∈ F, r (g x) (g y) = s x y := by
  obtain ⟨eR, hR⟩ := exists_equiv_fin hr F
  obtain ⟨eS, hS⟩ := exists_equiv_fin hs F
  -- the bijection of `F` sending the `i`-th element for `s` to the `i`-th element for `r`
  let e : F ≃ F := eS.symm.trans eR
  have he (x y : F) : r (e x) (e y) = s x y := by
    rw [Bool.eq_iff_iff, Equiv.trans_apply, Equiv.trans_apply, hR, ← hS, Equiv.apply_symm_apply,
      Equiv.apply_symm_apply]
  obtain ⟨g, hg⟩ := Equiv.Perm.exists_extending_pair (Subtype.val : F → M) (fun x => (e x : M))
    Subtype.val_injective (Subtype.val_injective.comp e.injective)
  refine ⟨g, fun x hx => ?_, fun x hx y hy => ?_⟩
  · rw [Finset.mem_coe, hg ⟨x, hx⟩]
    exact (e _).property
  · rw [hg ⟨x, hx⟩, hg ⟨y, hy⟩]
    exact he ⟨x, hx⟩ ⟨y, hy⟩

/-- **The orbit closure of a linear order under all permutations is the space of linear orders.**
For the empty language on `M` this says that the candidate universal minimal flow of `Equiv.Perm M`
is `TauCeti.BinRel.linearOrders M`. -/
theorem orbitClosure_top_eq_linearOrders {r : BinRel M} (hr : r ∈ linearOrders M) :
    (orbitClosure (⊤ : Subgroup (Equiv.Perm M)) r : Set (BinRel M)) = linearOrders M :=
  orbitClosure_eq_linearOrders hr fun F s hs => by
    obtain ⟨g, -, hg⟩ := exists_perm_mapsTo_apply_eq hr hs F
    exact ⟨⟨g⁻¹, Subgroup.mem_top _⟩, fun x hx y hy => by simpa using hg x hx y hy⟩

end BinRel

end TauCeti

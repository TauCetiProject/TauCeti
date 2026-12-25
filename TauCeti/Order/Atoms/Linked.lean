/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Relation
public import Mathlib.Order.Atoms
public import TauCeti.Logic.Equiv.Sigma

/-!
# Linked atoms and the factors of a product

Two atoms `p` and `q` of a partial order with `⊥` are *linked* when every common upper bound of `p`
and `q` lies above a third atom; when `p ⊔ q` exists, this says that `p ⊔ q` lies above a third
atom. In a product `∀ i, P i` every atom has exactly one coordinate that is not `⊥`, and atoms with
different such coordinates are not linked, because their join lies above no other atom. So if in
each factor any two atoms are joined by a chain of linked atoms, the classes of atoms joined by
chains in the product are the sets of atoms of the factors.

Links are defined by the order alone, so an order isomorphism between two such products matches the
factors that have atoms, and matched factors have equally many atoms.

## Main definitions

* `TauCeti.LinkedAtoms p q`: `p` and `q` are atoms whose common upper bounds all lie above a third
  atom.

## Main results

* `TauCeti.reflTransGen_linkedAtoms_update_iff`: in a product, two atoms are joined by a chain of
  linked atoms exactly when they come from the same factor.
* `OrderIso.exists_equiv_nonempty_isAtom_equiv`: an order isomorphism of products matches the
  factors that have atoms, together with their atoms.
-/

public section

open Function Relation

namespace TauCeti

section Basic

variable {α β : Type*} [PartialOrder α] [OrderBot α] [PartialOrder β] [OrderBot β] {p q : α}

/-- Two atoms `p` and `q` are linked when every common upper bound of `p` and `q` lies above an atom
other than `p` and `q`. -/
def LinkedAtoms (p q : α) : Prop :=
  IsAtom p ∧ IsAtom q ∧ ∀ x, p ≤ x → q ≤ x → ∃ r, IsAtom r ∧ r ≤ x ∧ r ≠ p ∧ r ≠ q

theorem linkedAtoms_iff : LinkedAtoms p q ↔
    IsAtom p ∧ IsAtom q ∧ ∀ x, p ≤ x → q ≤ x → ∃ r, IsAtom r ∧ r ≤ x ∧ r ≠ p ∧ r ≠ q :=
  .rfl

theorem LinkedAtoms.symm (h : LinkedAtoms p q) : LinkedAtoms q p :=
  ⟨h.2.1, h.1, fun x hq hp => (h.2.2 x hp hq).imp fun _ hr => ⟨hr.1, hr.2.1, hr.2.2.2, hr.2.2.1⟩⟩

theorem linkedAtoms_comm : LinkedAtoms p q ↔ LinkedAtoms q p :=
  ⟨.symm, .symm⟩

/-- Linked atoms are different. -/
theorem LinkedAtoms.ne (h : LinkedAtoms p q) : p ≠ q := by
  rintro rfl
  obtain ⟨r, hr, hrp, hne, -⟩ := h.2.2 p le_rfl le_rfl
  exact hne ((h.1.le_iff_eq hr.1).1 hrp)

/-- In an order with binary joins, two atoms are linked if and only if their join lies above a third
atom. -/
theorem linkedAtoms_iff_sup {α : Type*} [SemilatticeSup α] [OrderBot α] {p q : α} :
    LinkedAtoms p q ↔
      IsAtom p ∧ IsAtom q ∧ ∃ r, IsAtom r ∧ r ≤ p ⊔ q ∧ r ≠ p ∧ r ≠ q := by
  refine and_congr_right fun _ => and_congr_right fun _ =>
    ⟨fun h => h _ le_sup_left le_sup_right, fun ⟨r, hr, hle, hne⟩ x hp hq =>
      ⟨r, hr, hle.trans (sup_le hp hq), hne⟩⟩

/-- An order isomorphism preserves links between atoms. -/
theorem LinkedAtoms.map (e : α ≃o β) (h : LinkedAtoms p q) : LinkedAtoms (e p) (e q) := by
  refine ⟨(e.isAtom_iff p).2 h.1, (e.isAtom_iff q).2 h.2.1, fun x hp hq => ?_⟩
  obtain ⟨r, hr, hrx, hrp, hrq⟩ :=
    h.2.2 (e.symm x) (e.le_symm_apply.2 hp) (e.le_symm_apply.2 hq)
  exact ⟨e r, (e.isAtom_iff r).2 hr, e.le_symm_apply.1 hrx, e.injective.ne hrp, e.injective.ne hrq⟩

/-- An order isomorphism preserves and reflects links between atoms. -/
@[simp]
theorem linkedAtoms_map_iff (e : α ≃o β) : LinkedAtoms (e p) (e q) ↔ LinkedAtoms p q :=
  ⟨fun h => by simpa using h.map e.symm, .map e⟩

/-- An order isomorphism preserves and reflects chains of linked atoms. -/
@[simp]
theorem reflTransGen_linkedAtoms_map_iff (e : α ≃o β) :
    ReflTransGen LinkedAtoms (e p) (e q) ↔ ReflTransGen LinkedAtoms p q := by
  refine ⟨fun h => ?_, ReflTransGen.lift e (fun _ _ => LinkedAtoms.map e) p q⟩
  have h' : ReflTransGen LinkedAtoms (e.symm (e p)) (e.symm (e q)) :=
    ReflTransGen.lift e.symm (fun _ _ => LinkedAtoms.map e.symm) _ _ h
  simpa using h'

end Basic

section Pi

variable {ι : Type*} {P : ι → Type*} [∀ i, PartialOrder (P i)] [∀ i, OrderBot (P i)]
  [DecidableEq ι] {i j : ι}

/-- Atoms of the same factor that are linked there are linked in the product. -/
theorem LinkedAtoms.update {p q : P i} (h : LinkedAtoms p q) :
    LinkedAtoms (update (⊥ : ∀ i, P i) i p) (update ⊥ i q) := by
  refine ⟨Pi.isAtom_single h.1, Pi.isAtom_single h.2.1, fun x hp hq => ?_⟩
  obtain ⟨r, hr, hrx, hrp, hrq⟩ := h.2.2 (x i) (update_le_iff.1 hp).1 (update_le_iff.1 hq).1
  exact ⟨_, Pi.isAtom_single hr, update_le_iff.2 ⟨hrx, fun _ _ => bot_le⟩,
    (update_injective _ i).ne hrp, (update_injective _ i).ne hrq⟩

/-- A function that is `⊥` except at `i` is an atom of the product exactly when its value at `i` is
an atom of the factor. -/
@[simp]
theorem isAtom_update_bot_iff {p : P i} :
    IsAtom (Function.update (⊥ : ∀ i, P i) i p) ↔ IsAtom p := by
  refine ⟨fun h => ?_, Pi.isAtom_single⟩
  obtain ⟨k, hk, -⟩ := Pi.isAtom_iff.1 h
  obtain rfl | hki := eq_or_ne k i
  · rwa [update_self] at hk
  · exact absurd (update_of_ne hki p ⊥) hk.1

/-- Linked atoms of a product come from the same factor. -/
theorem LinkedAtoms.eq_of_update {p : P i} {q : P j}
    (h : LinkedAtoms (Function.update (⊥ : ∀ i, P i) i p) (Function.update ⊥ j q)) : i = j := by
  by_contra hij
  have hp : IsAtom p := isAtom_update_bot_iff.1 h.1
  have hq : IsAtom q := isAtom_update_bot_iff.1 h.2.1
  -- The join of the two atoms has the coordinates `p` and `q`, and is `⊥` elsewhere.
  obtain ⟨r, hr, hrx, hrp, hrq⟩ := h.2.2 (Function.update (Function.update ⊥ i p) j q)
    (le_update_iff.2 ⟨by simp [Ne.symm hij], fun _ _ => le_rfl⟩)
    (update_le_update_iff.2 ⟨le_rfl, fun _ _ => bot_le⟩)
  obtain ⟨k, t, ht, rfl⟩ := Pi.isAtom_iff_eq_single.1 hr
  have htk := (update_le_iff.1 hrx).1
  obtain rfl | hkj := eq_or_ne k j
  · rw [update_self] at htk
    exact hrq (by rw [(hq.le_iff_eq ht.1).1 htk])
  rw [update_of_ne hkj] at htk
  obtain rfl | hki := eq_or_ne k i
  · rw [update_self] at htk
    exact hrp (by rw [(hp.le_iff_eq ht.1).1 htk])
  · rw [update_of_ne hki] at htk
    exact ht.1 (le_bot_iff.1 htk)

/-- Suppose that any two atoms of the same factor are joined by a chain of linked atoms. Then two
atoms of the product are joined by a chain of linked atoms exactly when they come from the same
factor. -/
theorem reflTransGen_linkedAtoms_update_iff
    (hP : ∀ (i : ι) (p q : P i), IsAtom p → IsAtom q → ReflTransGen LinkedAtoms p q)
    {p : P i} {q : P j} (hp : IsAtom p) (hq : IsAtom q) :
    ReflTransGen LinkedAtoms (Function.update (⊥ : ∀ i, P i) i p) (Function.update ⊥ j q) ↔
      i = j := by
  refine ⟨fun h => ?_, ?_⟩
  · -- Every atom that a chain from the factor `i` reaches comes from the factor `i`.
    have key : ∀ f, ReflTransGen LinkedAtoms (Function.update (⊥ : ∀ i, P i) i p) f →
        ∃ p', f = Function.update ⊥ i p' := by
      intro f hf
      induction hf with
      | refl => exact ⟨p, rfl⟩
      | tail _ hlink ih =>
        obtain ⟨p', rfl⟩ := ih
        obtain ⟨k, t, -, rfl⟩ := Pi.isAtom_iff_eq_single.1 hlink.2.1
        obtain rfl := hlink.eq_of_update
        exact ⟨t, rfl⟩
    obtain ⟨p', heq⟩ := key _ h
    by_contra hij
    have hqj := congrFun heq j
    rw [update_self, update_of_ne (Ne.symm hij)] at hqj
    exact hq.1 hqj
  · rintro rfl
    exact ReflTransGen.lift (Function.update ⊥ i) (fun _ _ => .update) _ _ (hP i p q hp hq)

variable (P) in
/-- The atoms of a product are the atoms of its factors, with `⊥` in all other coordinates. -/
noncomputable def sigmaAtomEquiv : (Σ i, {p : P i // IsAtom p}) ≃ {f : ∀ i, P i // IsAtom f} :=
  .ofBijective (fun x => ⟨Function.update ⊥ x.1 x.2, Pi.isAtom_single x.2.property⟩) <| by
    refine ⟨fun ⟨i, p, hp⟩ ⟨j, q, hq⟩ h => ?_, fun ⟨f, hf⟩ => ?_⟩
    · have h' : Function.update (⊥ : ∀ i, P i) i p = Function.update ⊥ j q := congrArg Subtype.val h
      obtain rfl | hij := eq_or_ne i j
      · obtain rfl := update_injective _ i h'
        rfl
      · have hpi := congrFun h' i
        rw [update_self, update_of_ne hij] at hpi
        exact absurd hpi hp.1
    · obtain ⟨i, p, hp, rfl⟩ := Pi.isAtom_iff_eq_single.1 hf
      exact ⟨⟨i, p, hp⟩, rfl⟩

@[simp]
theorem coe_sigmaAtomEquiv_apply (x : Σ i, {p : P i // IsAtom p}) :
    (sigmaAtomEquiv P x : ∀ i, P i) = Function.update ⊥ x.1 x.2 :=
  (rfl)

end Pi

end TauCeti

/-- **Matching the factors of a product.** Suppose that in each `P i` and in each `Q k` any two
atoms are joined by a chain of linked atoms. Then an order isomorphism from `∀ i, P i` to
`∀ k, Q k` gives a bijection between the factors that have atoms, such that corresponding factors
have equinumerous sets of atoms. -/
theorem OrderIso.exists_equiv_nonempty_isAtom_equiv {ι κ : Type*} {P : ι → Type*} {Q : κ → Type*}
    [∀ i, PartialOrder (P i)] [∀ i, OrderBot (P i)] [∀ k, PartialOrder (Q k)]
    [∀ k, OrderBot (Q k)] (e : (∀ i, P i) ≃o ∀ k, Q k)
    (hP : ∀ (i : ι) (p q : P i), IsAtom p → IsAtom q → ReflTransGen TauCeti.LinkedAtoms p q)
    (hQ : ∀ (k : κ) (p q : Q k), IsAtom p → IsAtom q → ReflTransGen TauCeti.LinkedAtoms p q) :
    ∃ σ : {i // Nonempty {p : P i // IsAtom p}} ≃ {k // Nonempty {q : Q k // IsAtom q}},
      ∀ i : {i // Nonempty {p : P i // IsAtom p}},
        Nonempty ({p : P i // IsAtom p} ≃ {q : Q (σ i) // IsAtom q}) := by
  classical
  let E := (TauCeti.sigmaAtomEquiv P).trans
    ((e.toEquiv.subtypeEquiv fun f => (e.isAtom_iff f).symm).trans (TauCeti.sigmaAtomEquiv Q).symm)
  have hE (x) : Function.update ⊥ (E x).1 (E x).2.val = e (Function.update ⊥ x.1 x.2.val) := by
    rw [← TauCeti.coe_sigmaAtomEquiv_apply, ← TauCeti.coe_sigmaAtomEquiv_apply]
    simp [E]
  refine E.exists_equiv_nonempty_equiv_of_fst_eq_iff fun x y => ?_
  rw [← TauCeti.reflTransGen_linkedAtoms_update_iff hQ (E x).2.property (E y).2.property, hE, hE,
    TauCeti.reflTransGen_linkedAtoms_map_iff,
    TauCeti.reflTransGen_linkedAtoms_update_iff hP x.2.property y.2.property]

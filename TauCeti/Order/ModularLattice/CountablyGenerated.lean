/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.CompactlyGenerated.Intervals
public import Mathlib.Order.CompleteLatticeIntervals
public import Mathlib.Order.ModularLattice
public import Mathlib.Data.Set.Countable

import Mathlib.Order.Zorn
import TauCeti.Order.CompactlyGenerated
import TauCeti.Order.SupIndep

/-!
# Countably generated elements and Kaplansky's theorem

An element of a complete lattice is *countably generated* (`TauCeti.IsCountablyGeneratedElement`)
if it is the supremum of a countable set of compact elements. In the lattice of submodules of a
module, the compact elements are the finitely generated submodules, so the countably generated
elements are the countably generated submodules.

The main result is a lattice form of **Kaplansky's theorem**: a direct summand of a direct sum of
countably generated modules is again a direct sum of countably generated modules. Let `α` be a
complete, modular and compactly generated lattice. Suppose that `⊤` is the supremum of an
independent family of countably generated elements, and that `N` has a complement. Then `N` is the
supremum of an independent set of countably generated elements
(`iSupIndep.exists_sSupIndep_sSup_eq_of_isCompl`), equivalently, the interval `Set.Iic N`
has the same kind of decomposition of its top element
(`iSupIndep.exists_sSupIndep_Iic_of_isCompl`).

## Main declarations

* `TauCeti.IsCountablyGeneratedElement`: the supremum of a countable set of compact elements.
* `TauCeti.IsCountablyGeneratedElement.exists_countable_le_iSup`: a countably generated element
  below the supremum of a family lies below the supremum of a countable subfamily.
* `IsCompactElement.sup_inf_of_disjoint`, `TauCeti.IsCountablyGeneratedElement.sup_inf_of_disjoint`:
  in a modular compactly generated lattice, the projection `(c ⊔ b) ⊓ a` of a compact, resp.
  countably generated, element `c ≤ a ⊔ b` along `b` onto a disjoint `a` is again compact, resp.
  countably generated.
* `iSupIndep.exists_sSupIndep_sSup_eq_of_isCompl`: Kaplansky's theorem.

## Implementation notes

The proof follows Wisbauer's, by Zorn's lemma. Let `M k` be the family and `N'` a complement of
`N`. Call a set `J` of indices *admissible* if the partial supremum `M_J = ⨆ k ∈ J, M k` splits as
`(M_J ⊓ N) ⊔ (M_J ⊓ N')`. Admissible sets are closed under unions. Every countable set of indices
lies in a countable admissible set: the two projections `(x ⊔ N') ⊓ N` and `(x ⊔ N) ⊓ N'` of a
countably generated element `x` are countably generated
(`TauCeti.IsCountablyGeneratedElement.sup_inf_of_disjoint`), so they lie below a countable partial
supremum, and countably many such steps reach an admissible set. A maximal admissible set equipped
with a decomposition of `M_J ⊓ N` is then all of the index set, since a countable admissible set
outside it would add one more countably generated summand.

## References

* R. Wisbauer, *Foundations of Module and Ring Theory*, Gordon and Breach, 1991, 8.10, pp. 61–62.
* I. Kaplansky, *Projective modules*, Ann. of Math. 68 (1958), 372–377, Theorem 1.
-/

public section

namespace TauCeti

variable {α : Type*} [CompleteLattice α]

/-- An element of a complete lattice is *countably generated* if it is the supremum of a countable
set of compact elements. In a lattice of submodules, these are the countably generated
submodules. -/
def IsCountablyGeneratedElement (a : α) : Prop :=
  ∃ s : Set α, s.Countable ∧ (∀ c ∈ s, IsCompactElement c) ∧ sSup s = a

theorem isCountablyGeneratedElement_iff (a : α) :
    IsCountablyGeneratedElement a ↔
      ∃ s : Set α, s.Countable ∧ (∀ c ∈ s, IsCompactElement c) ∧ sSup s = a :=
  Iff.rfl

/-- A compact element is countably generated. -/
theorem _root_.IsCompactElement.isCountablyGeneratedElement {a : α} (ha : IsCompactElement a) :
    IsCountablyGeneratedElement a :=
  ⟨{a}, Set.countable_singleton a, by simpa using ha, sSup_singleton⟩

/-- The supremum of a countable family of countably generated elements is countably generated. -/
theorem isCountablyGeneratedElement_iSup {ι : Sort*} [Countable ι] {f : ι → α}
    (hf : ∀ i, IsCountablyGeneratedElement (f i)) : IsCountablyGeneratedElement (⨆ i, f i) := by
  choose s hs hc hsup using hf
  refine ⟨⋃ i, s i, Set.countable_iUnion hs, ?_, by simp only [sSup_iUnion, hsup]⟩
  simp only [Set.mem_iUnion]
  rintro c ⟨i, hci⟩
  exact hc i c hci

/-- The supremum of countably many countably generated elements is countably generated. -/
theorem isCountablyGeneratedElement_biSup {ι : Type*} {J : Set ι} (hJ : J.Countable) {f : ι → α}
    (hf : ∀ i ∈ J, IsCountablyGeneratedElement (f i)) :
    IsCountablyGeneratedElement (⨆ i ∈ J, f i) := by
  have := hJ.to_subtype
  simpa only [iSup_subtype''] using
    isCountablyGeneratedElement_iSup (f := fun i : J ↦ f i) fun i ↦ hf i i.property

/-- A countably generated element below the supremum of a family lies below the supremum of a
countable subfamily. -/
theorem IsCountablyGeneratedElement.exists_countable_le_iSup {a : α}
    (ha : IsCountablyGeneratedElement a) {ι : Type*} {f : ι → α} (hle : a ≤ ⨆ i, f i) :
    ∃ J : Set ι, J.Countable ∧ a ≤ ⨆ i ∈ J, f i := by
  obtain ⟨s, hs, hc, rfl⟩ := ha
  have := hs.to_subtype
  choose F hF using fun c : s ↦
    (hc c c.property).exists_finset_of_le_iSup f ((le_sSup c.property).trans hle)
  refine ⟨⋃ c, (F c : Set ι), Set.countable_iUnion fun c ↦ (F c).countable_toSet,
    sSup_le fun c hcs ↦ (hF ⟨c, hcs⟩).trans (iSup₂_le fun i hi ↦ le_biSup f ?_)⟩
  exact Set.mem_iUnion.2 ⟨⟨c, hcs⟩, hi⟩

/-- An order isomorphism of complete lattices sends countably generated elements to countably
generated elements. -/
theorem _root_.OrderIso.isCountablyGeneratedElement {β : Type*} [CompleteLattice β] (e : α ≃o β)
    {a : α} (ha : IsCountablyGeneratedElement a) : IsCountablyGeneratedElement (e a) := by
  obtain ⟨s, hs, hc, rfl⟩ := ha
  refine ⟨e '' s, hs.image e, ?_, by rw [e.map_sSup, sSup_image]⟩
  rintro _ ⟨c, hcs, rfl⟩
  exact e.isCompactElement (hc c hcs)

/-- An order isomorphism of complete lattices preserves and reflects countable generation. -/
@[simp]
theorem _root_.OrderIso.isCountablyGeneratedElement_iff {β : Type*} [CompleteLattice β]
    (e : α ≃o β) {a : α} : IsCountablyGeneratedElement (e a) ↔ IsCountablyGeneratedElement a :=
  ⟨fun h ↦ by simpa using e.symm.isCountablyGeneratedElement h, e.isCountablyGeneratedElement⟩

/-- An element of `Set.Iic a` that is countably generated in the ambient lattice is countably
generated in `Set.Iic a`. -/
theorem _root_.Set.Iic.isCountablyGeneratedElement {a : α} {b : Set.Iic a}
    (hb : IsCountablyGeneratedElement (b : α)) : IsCountablyGeneratedElement b := by
  obtain ⟨s, hs, hc, hsup⟩ := hb
  have hle (c : α) (hcs : c ∈ s) : c ≤ a := (le_sSup hcs).trans (hsup.le.trans b.property)
  refine ⟨Subtype.val ⁻¹' s, hs.preimage Subtype.val_injective,
    fun c hcs ↦ Set.Iic.isCompactElement (hc c hcs), Subtype.ext ?_⟩
  rw [Set.Iic.coe_sSup, Set.image_preimage_eq_of_subset fun c hcs ↦ ⟨⟨c, hle c hcs⟩, rfl⟩, hsup]

section Modular

variable [IsModularLattice α]

/-- The projection of `c` onto `a` along `b`, followed by adding `b` back, contains `c`. -/
private theorem le_sup_inf_sup_of_le_sup {a b c : α} (hc : c ≤ a ⊔ b) : c ≤ (c ⊔ b) ⊓ a ⊔ b := by
  rw [inf_sup_assoc_of_le _ le_sup_right]
  exact le_inf le_sup_left hc

variable [IsCompactlyGenerated α]

/-- In a modular compactly generated lattice, let `a` and `b` be disjoint and let `c ≤ a ⊔ b` be
compact. Then the projection `(c ⊔ b) ⊓ a` of `c` onto `a` along `b` is compact. -/
theorem _root_.IsCompactElement.sup_inf_of_disjoint {a b c : α} (hc : IsCompactElement c)
    (hab : Disjoint a b) (hle : c ≤ a ⊔ b) : IsCompactElement ((c ⊔ b) ⊓ a) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le] at hc ⊢
  intro S hne hdir hS
  -- Replace each `x ∈ S` by `a ⊓ x ⊔ b`, a directed family whose supremum lies above `c`.
  let g : α → α := fun x ↦ a ⊓ x ⊔ b
  have hT : DirectedOn (· ≤ ·) (g '' S) :=
    directedOn_image.2 (hdir.mono' fun _ _ _ _ h ↦ sup_le_sup_right (inf_le_inf_left a h) b)
  have hca : (c ⊔ b) ⊓ a ≤ ⨆ x ∈ S, a ⊓ x := by
    rw [← hdir.inf_sSup_eq]
    exact le_inf inf_le_right hS
  obtain ⟨x₀, hx₀⟩ := hne
  have hcT : c ≤ sSup (g '' S) := by
    refine (le_sup_inf_sup_of_le_sup hle).trans (sup_le (hca.trans (iSup₂_le fun x hx ↦ ?_)) ?_)
    · exact le_sSup_of_le (Set.mem_image_of_mem g hx) le_sup_left
    · exact le_sSup_of_le (Set.mem_image_of_mem g hx₀) le_sup_right
  obtain ⟨_, ⟨x, hxS, rfl⟩, hcx⟩ := hc _ ⟨g x₀, Set.mem_image_of_mem g hx₀⟩ hT hcT
  refine ⟨x, hxS, ?_⟩
  calc (c ⊔ b) ⊓ a ≤ (a ⊓ x ⊔ b) ⊓ a := inf_le_inf_right a (sup_le hcx le_sup_right)
    _ = a ⊓ x := by rw [sup_inf_assoc_of_le _ inf_le_left, hab.symm.eq_bot, sup_bot_eq]
    _ ≤ x := inf_le_right

/-- In a modular compactly generated lattice, let `a` and `b` be disjoint and let `x ≤ a ⊔ b` be
countably generated. Then the projection `(x ⊔ b) ⊓ a` of `x` onto `a` along `b` is countably
generated. -/
theorem IsCountablyGeneratedElement.sup_inf_of_disjoint {a b x : α}
    (hx : IsCountablyGeneratedElement x) (hab : Disjoint a b) (hle : x ≤ a ⊔ b) :
    IsCountablyGeneratedElement ((x ⊔ b) ⊓ a) := by
  obtain ⟨s, hs, hc, rfl⟩ := hx
  let g : α → α := fun c ↦ (c ⊔ b) ⊓ a
  refine ⟨g '' s, hs.image g, ?_, le_antisymm (sSup_le ?_) ?_⟩
  · rintro _ ⟨c, hcs, rfl⟩
    exact (hc c hcs).sup_inf_of_disjoint hab ((le_sSup hcs).trans hle)
  · rintro _ ⟨c, hcs, rfl⟩
    exact inf_le_inf_right a (sup_le_sup_right (le_sSup hcs) b)
  · have hta : sSup (g '' s) ≤ a := sSup_le (by rintro _ ⟨c, -, rfl⟩; exact inf_le_right)
    have hst : sSup s ≤ sSup (g '' s) ⊔ b := sSup_le fun c hcs ↦
      (le_sup_inf_sup_of_le_sup ((le_sSup hcs).trans hle)).trans
        (sup_le_sup_right (le_sSup (Set.mem_image_of_mem g hcs)) b)
    calc (sSup s ⊔ b) ⊓ a ≤ (sSup (g '' s) ⊔ b) ⊓ a := inf_le_inf_right a (sup_le hst le_sup_right)
      _ = sSup (g '' s) := by rw [sup_inf_assoc_of_le _ hta, hab.symm.eq_bot, sup_bot_eq]

/-! ### Kaplansky's theorem -/

section Kaplansky

variable {κ : Type*} {M : κ → α} {N N' : α}

/-- One step of the closure argument: the two projections of a countable partial supremum lie in
a larger countable partial supremum. -/
private theorem exists_countable_le_inf_sup_inf (htop : ⨆ k, M k = ⊤)
    (hcg : ∀ k, IsCountablyGeneratedElement (M k)) (hN : IsCompl N N') {J : Set κ}
    (hJ : J.Countable) :
    ∃ J', J'.Countable ∧ J ⊆ J' ∧
      ⨆ k ∈ J, M k ≤ (⨆ k ∈ J', M k) ⊓ N ⊔ (⨆ k ∈ J', M k) ⊓ N' := by
  set x := ⨆ k ∈ J, M k
  have hx : IsCountablyGeneratedElement x := isCountablyGeneratedElement_biSup hJ fun k _ ↦ hcg k
  have hxt : x ≤ N ⊔ N' := hN.sup_eq_top ▸ le_top
  obtain ⟨J₁, hJ₁, h₁⟩ := (hx.sup_inf_of_disjoint hN.disjoint hxt).exists_countable_le_iSup
    (htop.symm ▸ le_top : (x ⊔ N') ⊓ N ≤ ⨆ k, M k)
  obtain ⟨J₂, hJ₂, h₂⟩ := (hx.sup_inf_of_disjoint hN.disjoint.symm (sup_comm N N' ▸ hxt)
    ).exists_countable_le_iSup (htop.symm ▸ le_top : (x ⊔ N) ⊓ N' ≤ ⨆ k, M k)
  -- `x` lies below the sum of its projections onto `N` along `N'` and onto `N'` along `N`.
  have hproj : x ≤ (x ⊔ N') ⊓ N ⊔ (x ⊔ N) ⊓ N' := by
    rw [inf_comm (x ⊔ N), ← sup_inf_assoc_of_le _ (inf_le_right.trans le_sup_right)]
    exact le_inf (le_sup_inf_sup_of_le_sup hxt) le_sup_left
  refine ⟨J ∪ J₁ ∪ J₂, (hJ.union hJ₁).union hJ₂, Set.subset_union_left.trans
    Set.subset_union_left, hproj.trans (sup_le_sup ?_ ?_)⟩
  · exact le_inf (h₁.trans (biSup_mono fun k hk ↦ Or.inl (Or.inr hk))) inf_le_right
  · exact le_inf (h₂.trans (biSup_mono fun k hk ↦ Or.inr hk)) inf_le_right

/-- Every countable set of indices lies in a countable set `J'` whose partial supremum `M_J'`
splits as `(M_J' ⊓ N) ⊔ (M_J' ⊓ N')`. -/
private theorem exists_countable_superset_le_inf_sup_inf (htop : ⨆ k, M k = ⊤)
    (hcg : ∀ k, IsCountablyGeneratedElement (M k)) (hN : IsCompl N N') {J : Set κ}
    (hJ : J.Countable) :
    ∃ J', J'.Countable ∧ J ⊆ J' ∧
      ⨆ k ∈ J', M k ≤ (⨆ k ∈ J', M k) ⊓ N ⊔ (⨆ k ∈ J', M k) ⊓ N' := by
  choose g hg using fun J : {J : Set κ // J.Countable} ↦
    exists_countable_le_inf_sup_inf htop hcg hN J.property
  let seq : ℕ → {J : Set κ // J.Countable} := fun n ↦
    Nat.rec ⟨J, hJ⟩ (fun _ S ↦ ⟨g S, (hg S).1⟩) n
  refine ⟨⋃ n, (seq n).val, Set.countable_iUnion fun n ↦ (seq n).property,
    Set.subset_iUnion (fun n ↦ (seq n).val) 0, ?_⟩
  have hmono (n : ℕ) : ⨆ k ∈ (seq (n + 1)).val, M k ≤ ⨆ k ∈ ⋃ n, (seq n).val, M k :=
    biSup_mono fun k hk ↦ Set.mem_iUnion.2 ⟨n + 1, hk⟩
  rw [iSup_iUnion]
  refine iSup_le fun n ↦ (hg (seq n)).2.2.trans (sup_le_sup ?_ ?_)
  · exact inf_le_inf_right N ((hmono n).trans (iSup_iUnion _ _).le)
  · exact inf_le_inf_right N' ((hmono n).trans (iSup_iUnion _ _).le)

/-- The extension step: if `A` and `A ⊔ D` both split along `N` and `N'`, with `A` and `D`
disjoint and `D` countably generated, then `A ⊓ N` has a countably generated complement in
`(A ⊔ D) ⊓ N`. -/
private theorem exists_isCountablyGeneratedElement_sup_eq {A D : α} (hN : IsCompl N N')
    (hA : A ≤ A ⊓ N ⊔ A ⊓ N') (hB : A ⊔ D ≤ (A ⊔ D) ⊓ N ⊔ (A ⊔ D) ⊓ N') (hAD : Disjoint A D)
    (hD : IsCountablyGeneratedElement D) :
    ∃ X, IsCountablyGeneratedElement X ∧ Disjoint X (A ⊓ N) ∧ A ⊓ N ⊔ X = (A ⊔ D) ⊓ N := by
  set B := A ⊔ D
  set X := (B ⊓ N) ⊓ (A ⊓ N' ⊔ D)
  set Y := A ⊓ N ⊔ B ⊓ N'
  have hANB : A ⊓ N ≤ B ⊓ N := inf_le_inf_right N le_sup_left
  have hdisj : Disjoint (A ⊓ N) (A ⊓ N' ⊔ D) :=
    (hN.disjoint.mono inf_le_right inf_le_right).disjoint_sup_right_of_disjoint_sup_left
      (hAD.mono_left (sup_le inf_le_left inf_le_left))
  have hXA : Disjoint X (A ⊓ N) := (hdisj.mono_right inf_le_right).symm
  have hsup : A ⊓ N ⊔ X = B ⊓ N := by
    refine le_antisymm (sup_le hANB inf_le_left) ?_
    have hBle : B ≤ A ⊓ N ⊔ (A ⊓ N' ⊔ D) :=
      sup_le (hA.trans (sup_le_sup_left le_sup_left _)) (le_sup_right.trans le_sup_right)
    calc B ⊓ N ≤ (A ⊓ N ⊔ (A ⊓ N' ⊔ D)) ⊓ (B ⊓ N) := le_inf (inf_le_left.trans hBle) le_rfl
      _ = A ⊓ N ⊔ X := by rw [sup_inf_assoc_of_le _ hANB, inf_comm (A ⊓ N' ⊔ D)]
  -- `X` is the projection of `D` onto `X` along its complement `Y` in `B`.
  have hXY : Disjoint X Y := hXA.disjoint_sup_right_of_disjoint_sup_left
    (hN.disjoint.mono (sup_le (inf_le_left.trans inf_le_right) inf_le_right) inf_le_right)
  have hXYB : B ≤ X ⊔ Y := by
    rw [← sup_assoc, sup_comm X, hsup]
    exact hB
  have hXDY : X ≤ D ⊔ Y := inf_le_left.trans (inf_le_left.trans (sup_le
    (hA.trans (sup_le (le_sup_left.trans le_sup_right)
      ((inf_le_inf_right N' le_sup_left).trans (le_sup_right.trans le_sup_right))))
    le_sup_left))
  refine ⟨X, ?_, hXA, hsup⟩
  have h := hD.sup_inf_of_disjoint hXY (le_sup_right.trans hXYB)
  rwa [inf_eq_right.2 hXDY] at h

variable (M N N') in
/-- The pairs `(J, t)` in the Zorn's lemma argument: the partial supremum `M_J` splits along `N` and
`N'`, and `t` is an independent set of countably generated elements with supremum `M_J ⊓ N`. -/
private def IsSplitPair (p : Set κ × Set α) : Prop :=
  ⨆ k ∈ p.1, M k ≤ (⨆ k ∈ p.1, M k) ⊓ N ⊔ (⨆ k ∈ p.1, M k) ⊓ N' ∧ sSupIndep p.2 ∧
    sSup p.2 = (⨆ k ∈ p.1, M k) ⊓ N ∧ ∀ x ∈ p.2, IsCountablyGeneratedElement x

omit [IsModularLattice α] in
/-- A chain of split pairs has an upper bound, its componentwise union. -/
private theorem exists_isSplitPair_upperBound {c : Set (Set κ × Set α)}
    (hcS : c ⊆ {p | IsSplitPair M N N' p}) (hc : IsChain (· ≤ ·) c) :
    ∃ ub, IsSplitPair M N N' ub ∧ ∀ z ∈ c, z ≤ ub := by
  let MJ : Set κ → α := fun J ↦ ⨆ k ∈ J, M k
  have hdir₁ : Directed (· ≤ ·) fun p : c ↦ MJ p.val.1 := fun p q ↦ by
    rcases hc.total p.property q.property with h | h
    exacts [⟨q, biSup_mono fun k hk ↦ h.1 hk, le_rfl⟩, ⟨p, le_rfl, biSup_mono fun k hk ↦ h.1 hk⟩]
  have hdir₂ : Directed (· ⊆ ·) fun p : c ↦ p.val.2 := fun p q ↦ by
    rcases hc.total p.property q.property with h | h
    exacts [⟨q, h.2, subset_rfl⟩, ⟨p, subset_rfl, h.2⟩]
  have hMJ : MJ (⋃ p : c, p.val.1) = ⨆ p : c, MJ p.val.1 := iSup_iUnion _ _
  refine ⟨(⋃ p : c, p.val.1, ⋃ p : c, p.val.2), ⟨?_, ?_, ?_, ?_⟩, fun z hz ↦ ?_⟩
  · change MJ _ ≤ MJ _ ⊓ N ⊔ MJ _ ⊓ N'
    rw [hMJ]
    refine iSup_le fun p ↦ (hcS p.property).1.trans (sup_le_sup ?_ ?_) <;>
      exact inf_le_inf_right _ (le_iSup (fun p : c ↦ MJ p.val.1) p)
  · exact sSupIndep_iUnion_of_directed hdir₂ fun p ↦ (hcS p.property).2.1
  · change _ = MJ _ ⊓ N
    rw [sSup_iUnion, hMJ, hdir₁.iSup_inf_eq]
    exact iSup_congr fun p ↦ (hcS p.property).2.2.1
  · simp only [Set.mem_iUnion]
    rintro x ⟨p, hx⟩
    exact (hcS p.property).2.2.2 x hx
  · exact ⟨Set.subset_iUnion (fun p : c ↦ p.val.1) ⟨z, hz⟩,
      Set.subset_iUnion (fun p : c ↦ p.val.2) ⟨z, hz⟩⟩

/-- A split pair can be enlarged to a split pair containing any given index. -/
private theorem IsSplitPair.exists_le_mem (hM : iSupIndep M) (htop : ⨆ k, M k = ⊤)
    (hcg : ∀ k, IsCountablyGeneratedElement (M k)) (hN : IsCompl N N')
    {p : Set κ × Set α} (hp : IsSplitPair M N N' p) (k : κ) :
    ∃ q, IsSplitPair M N N' q ∧ p ≤ q ∧ k ∈ q.1 := by
  obtain ⟨hpA, hpind, hpsup, hpcg⟩ := hp
  obtain ⟨K, hK, hkK, hKA⟩ :=
    exists_countable_superset_le_inf_sup_inf htop hcg hN (Set.countable_singleton k)
  let MJ : Set κ → α := fun J ↦ ⨆ k ∈ J, M k
  have hunion : MJ (p.1 ∪ K) = MJ p.1 ⊔ MJ K := iSup_union
  have hJK : MJ (p.1 ∪ K) = MJ p.1 ⊔ MJ (K \ p.1) := by
    rw [← iSup_union, Set.union_sdiff_self]
  -- The union of two split index sets is split.
  have hsplit : MJ (p.1 ∪ K) ≤ MJ (p.1 ∪ K) ⊓ N ⊔ MJ (p.1 ∪ K) ⊓ N' := by
    rw [hunion]
    refine sup_le (hpA.trans (sup_le_sup ?_ ?_)) (hKA.trans (sup_le_sup ?_ ?_)) <;>
      exact inf_le_inf_right _ (by simp [MJ])
  obtain ⟨X, hXcg, hXdisj, hXsup⟩ := exists_isCountablyGeneratedElement_sup_eq hN hpA
    (hJK ▸ hsplit) (hM.disjoint_biSup_biSup Set.disjoint_sdiff_right)
    (isCountablyGeneratedElement_biSup (hK.mono Set.sdiff_subset) fun k _ ↦ hcg k)
  refine ⟨(p.1 ∪ K, insert X p.2), ⟨hsplit, hpind.insert (hpsup ▸ hXdisj), ?_, ?_⟩,
    ⟨Set.subset_union_left, Set.subset_insert X p.2⟩,
    Set.subset_union_right (hkK (Set.mem_singleton k))⟩
  · change _ = MJ _ ⊓ N
    rw [sSup_insert, hpsup, sup_comm, hXsup, hJK]
  · rintro x (rfl | hx)
    exacts [hXcg, hpcg x hx]

/-- **Kaplansky's theorem** for lattices. In a complete, modular and compactly generated lattice,
suppose that `⊤` is the supremum of an independent family of countably generated elements. Then
every element `N` with a complement is the supremum of an independent set of countably generated
elements. For the lattice of submodules of a direct sum of countably generated modules, this says
that every direct summand is a direct sum of countably generated modules (Wisbauer, 8.10). -/
theorem _root_.iSupIndep.exists_sSupIndep_sSup_eq_of_isCompl (hM : iSupIndep M)
    (htop : ⨆ k, M k = ⊤) (hcg : ∀ k, IsCountablyGeneratedElement (M k)) (hN : IsCompl N N') :
    ∃ t : Set α, sSupIndep t ∧ sSup t = N ∧ ∀ x ∈ t, IsCountablyGeneratedElement x := by
  obtain ⟨m, -, hm⟩ := zorn_le_nonempty₀ {p | IsSplitPair M N N' p}
    (fun c hcS hc _ _ ↦ exists_isSplitPair_upperBound hcS hc) (∅, ∅)
    (by simp [IsSplitPair, sSupIndep_empty])
  -- A maximal split pair uses every index.
  have huniv : m.1 = Set.univ := Set.eq_univ_of_forall fun k ↦ by
    obtain ⟨q, hq, hmq, hkq⟩ := IsSplitPair.exists_le_mem hM htop hcg hN hm.prop k
    exact (hm.2 hq hmq).1 hkq
  obtain ⟨-, hmind, hmsup, hmcg⟩ := hm.prop
  refine ⟨m.2, hmind, ?_, hmcg⟩
  rw [hmsup, huniv]
  simp [htop]

/-- **Kaplansky's theorem** for lattices, interval form. In a complete, modular and compactly
generated lattice, suppose that `⊤` is the supremum of an independent family of countably generated
elements. Then for every element `N` with a complement, the top element of the interval `Set.Iic N`
is the supremum of an independent set of countably generated elements of `Set.Iic N`. -/
theorem _root_.iSupIndep.exists_sSupIndep_Iic_of_isCompl (hM : iSupIndep M) (htop : ⨆ k, M k = ⊤)
    (hcg : ∀ k, IsCountablyGeneratedElement (M k)) (hN : IsCompl N N') :
    ∃ t : Set (Set.Iic N), sSupIndep t ∧ sSup t = ⊤ ∧
      ∀ x ∈ t, IsCountablyGeneratedElement x := by
  obtain ⟨t, hind, hsup, hcg'⟩ := hM.exists_sSupIndep_sSup_eq_of_isCompl htop hcg hN
  have hle (x : α) (hx : x ∈ t) : x ≤ N := hsup ▸ le_sSup hx
  have himage : Subtype.val '' (Subtype.val ⁻¹' t : Set (Set.Iic N)) = t :=
    Set.image_preimage_eq_of_subset fun x hx ↦ ⟨⟨x, hle x hx⟩, rfl⟩
  refine ⟨Subtype.val ⁻¹' t, ?_, Subtype.ext ?_, fun x hx ↦
    Set.Iic.isCountablyGeneratedElement (hcg' x hx)⟩
  · refine (sSupIndep_iff _).2 (iSupIndep.of_coe_Iic_comp ?_)
    exact ((sSupIndep_iff t).1 hind).comp
      (f := fun x : (Subtype.val ⁻¹' t : Set (Set.Iic N)) ↦ (⟨x.val.val, x.property⟩ : t))
      fun x y h ↦ by
        have h' := congrArg Subtype.val h
        exact Subtype.ext (Subtype.ext h')
  · rw [Set.Iic.coe_sSup, himage, hsup, Set.Iic.coe_top]
end Kaplansky

end Modular

end TauCeti

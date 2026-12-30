/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.BooleanAlgebra.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Hom.Basic
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.Bounds.OrderIso

/-!
# Orthocomplemented, orthomodular, and σ-orthomodular posets

An *orthocomplemented poset* is a bounded poset equipped with an order-reversing involution
`a ↦ aᶜ` such that `⊤` is the least upper bound of `{a, aᶜ}`. Two elements `a` and `b` are
*orthogonal* (`TauCeti.IsOrtho a b`) when `a ≤ bᶜ`.

An *orthomodular poset* additionally admits binary joins of orthogonal pairs and satisfies the
orthomodular law: if `a ≤ b` and `⊥` is the greatest lower bound of `{b, aᶜ}`, then `a = b`.
A *σ-orthomodular poset* admits least upper bounds of all countable pairwise orthogonal sequences.

This module develops the basic order theory, the canonical orthogonal join operations
(`TauCeti.orthoJoin`, `TauCeti.orthoSup`), and the subjoin regrouping lemmas (`TauCeti.subjoin`)
used to build discrete `L`-valued Borel measures. Every Boolean algebra is an orthomodular poset,
and every complete Boolean algebra is a σ-orthomodular poset.

## References

* G. Kalmbach, *Orthomodular Lattices*, Academic Press, 1983.
* V. S. Varadarajan, *Geometry of Quantum Theory*, 2nd ed., Springer, 1985.
* P. Pták, S. Pulmannová, *Orthomodular Structures as Quantum Logics*, Kluwer, 1991.
-/

public section

namespace TauCeti

/-- A bounded poset equipped with an order-reversing involution `a ↦ aᶜ` such that `⊤` is the
least upper bound of `{a, aᶜ}`. -/
class OrthocomplementedPoset (L : Type*) extends PartialOrder L, BoundedOrder L, Compl L where
  /-- Orthocomplementation is involutive. -/
  compl_compl : ∀ a : L, aᶜᶜ = a
  /-- Orthocomplementation is antitone. -/
  compl_anti : ∀ {a b : L}, a ≤ b → bᶜ ≤ aᶜ
  /-- `⊤` is the least upper bound of `{a, aᶜ}`. -/
  isLUB_pair_compl : ∀ a : L, IsLUB {a, aᶜ} ⊤

section OrthocomplementedPoset

variable {L : Type*} [OrthocomplementedPoset L] {a b : L}

@[simp]
theorem compl_compl_eq (a : L) : aᶜᶜ = a :=
  OrthocomplementedPoset.compl_compl a

theorem compl_involutive : Function.Involutive (Compl.compl : L → L) :=
  OrthocomplementedPoset.compl_compl

theorem compl_injective : Function.Injective (Compl.compl : L → L) :=
  compl_involutive.injective

theorem compl_le_compl_iff : aᶜ ≤ bᶜ ↔ b ≤ a :=
  ⟨fun h ↦ by simpa only [compl_compl_eq] using OrthocomplementedPoset.compl_anti h,
    OrthocomplementedPoset.compl_anti⟩

theorem le_compl_iff_le_compl : a ≤ bᶜ ↔ b ≤ aᶜ := by
  rw [← compl_le_compl_iff, compl_compl_eq]

theorem compl_le_iff_compl_le : aᶜ ≤ b ↔ bᶜ ≤ a := by
  rw [← compl_le_compl_iff, compl_compl_eq]

/-- Orthocomplementation as an order isomorphism `L ≃o Lᵒᵈ`. -/
def complOrderIso (L : Type*) [OrthocomplementedPoset L] : L ≃o Lᵒᵈ where
  toFun a := OrderDual.toDual aᶜ
  invFun a := (OrderDual.ofDual a)ᶜ
  left_inv a := compl_compl_eq a
  right_inv a := congrArg OrderDual.toDual (compl_compl_eq (OrderDual.ofDual a))
  map_rel_iff' := by
    intro a b
    exact compl_le_compl_iff

@[simp]
theorem complOrderIso_apply (a : L) : complOrderIso L a = OrderDual.toDual aᶜ :=
  (rfl)

@[simp]
theorem complOrderIso_symm_apply (a : Lᵒᵈ) : (complOrderIso L).symm a = (OrderDual.ofDual a)ᶜ :=
  (rfl)

@[simp]
theorem compl_top_eq : (⊤ : L)ᶜ = ⊥ :=
  le_bot_iff.1 (by
    rw [compl_le_iff_compl_le]
    exact le_top)

@[simp]
theorem compl_bot_eq : (⊥ : L)ᶜ = ⊤ := by
  rw [← compl_top_eq, compl_compl_eq]

theorem isLUB_compl_image_iff_isGLB {S : Set L} {s : L} :
    IsLUB (Compl.compl '' S) sᶜ ↔ IsGLB S s :=
  Iff.trans
    (by
      have heq : OrderDual.ofDual ⁻¹' (Compl.compl '' S) = complOrderIso L '' S := by
        ext x; simp only [Set.mem_preimage, Set.mem_image, complOrderIso_apply]
        exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [h]; rfl⟩,
          fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [← h]; rfl⟩⟩
      rw [complOrderIso_apply, ← heq]
      exact ⟨IsLUB.dual, fun h ↦ ⟨fun _ hx ↦ h.1 hx, fun _ hu ↦ h.2 hu⟩⟩)
    ((complOrderIso L).isGLB_image' (s := S) (x := s))

theorem isGLB_compl_image_iff_isLUB {S : Set L} {s : L} :
    IsGLB (Compl.compl '' S) sᶜ ↔ IsLUB S s :=
  Iff.trans
    (by
      have heq : OrderDual.ofDual ⁻¹' (Compl.compl '' S) = complOrderIso L '' S := by
        ext x; simp only [Set.mem_preimage, Set.mem_image, complOrderIso_apply]
        exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [h]; rfl⟩,
          fun ⟨a, ha, h⟩ ↦ ⟨a, ha, by rw [← h]; rfl⟩⟩
      rw [complOrderIso_apply, ← heq]
      exact ⟨IsGLB.dual, fun h ↦ ⟨fun _ hx ↦ h.1 hx, fun _ hu ↦ h.2 hu⟩⟩)
    ((complOrderIso L).isLUB_image' (s := S) (x := s))

theorem isGLB_pair_compl (a : L) : IsGLB {a, aᶜ} ⊥ := by
  have h := OrthocomplementedPoset.isLUB_pair_compl a
  have himg : Compl.compl '' ({a, aᶜ} : Set L) = {a, aᶜ} := by
    rw [Set.image_pair, compl_compl_eq, Set.pair_comm]
  exact isLUB_compl_image_iff_isGLB.1 (by simpa only [himg, compl_bot_eq] using h)

/-- Two elements `a` and `b` of an orthocomplemented poset are **orthogonal** when `a ≤ bᶜ`. -/
@[expose] def IsOrtho (a b : L) : Prop :=
  a ≤ bᶜ

theorem isOrtho_def : IsOrtho a b ↔ a ≤ bᶜ :=
  Iff.rfl

theorem IsOrtho.le_compl (h : IsOrtho a b) : a ≤ bᶜ :=
  h

theorem IsOrtho.symm (h : IsOrtho a b) : IsOrtho b a :=
  le_compl_iff_le_compl.1 h

theorem isOrtho_comm : IsOrtho a b ↔ IsOrtho b a :=
  ⟨IsOrtho.symm, IsOrtho.symm⟩

@[simp]
theorem bot_isOrtho (a : L) : IsOrtho ⊥ a :=
  bot_le

@[simp]
theorem isOrtho_bot (a : L) : IsOrtho a ⊥ :=
  (bot_isOrtho a).symm

@[simp]
theorem isOrtho_top_iff : IsOrtho a ⊤ ↔ a = ⊥ := by
  rw [isOrtho_def, compl_top_eq, le_bot_iff]

@[simp]
theorem top_isOrtho_iff : IsOrtho ⊤ a ↔ a = ⊥ := by
  rw [isOrtho_comm, isOrtho_top_iff]

@[simp]
theorem isOrtho_self_iff : IsOrtho a a ↔ a = ⊥ := by
  constructor
  · intro h
    refine le_antisymm ?_ bot_le
    exact (isGLB_pair_compl a).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact le_rfl
      · exact h
  · rintro rfl
    exact bot_isOrtho ⊥

@[simp]
theorem isOrtho_compl_right (a : L) : IsOrtho a aᶜ := by
  rw [isOrtho_def, compl_compl_eq]

@[simp]
theorem isOrtho_compl_left (a : L) : IsOrtho aᶜ a :=
  (isOrtho_compl_right a).symm

theorem IsOrtho.mono {a' b' : L} (h : IsOrtho a b) (ha : a' ≤ a) (hb : b' ≤ b) :
    IsOrtho a' b' :=
  ha.trans (h.trans (OrthocomplementedPoset.compl_anti hb))

theorem isOrtho_of_isLUB_left {S : Set L} {s b : L} (hs : IsLUB S s)
    (h : ∀ a ∈ S, IsOrtho a b) : IsOrtho s b :=
  hs.2 h

theorem isOrtho_of_isLUB_right {T : Set L} {a t : L} (ht : IsLUB T t)
    (h : ∀ b ∈ T, IsOrtho a b) : IsOrtho a t :=
  (isOrtho_of_isLUB_left ht fun b hb ↦ (h b hb).symm).symm

theorem isOrtho_of_isLUB_isLUB {S T : Set L} {s t : L} (hs : IsLUB S s) (ht : IsLUB T t)
    (h : ∀ a ∈ S, ∀ b ∈ T, IsOrtho a b) : IsOrtho s t :=
  isOrtho_of_isLUB_left hs fun a ha ↦ isOrtho_of_isLUB_right ht fun b hb ↦ h a ha b hb

end OrthocomplementedPoset

section PairSeq

/-- A two-element sequence `a, b` padded by `c` from index `2` onwards. -/
@[expose] def pairSeq {α : Type*} (a b c : α) : ℕ → α
  | 0 => a
  | 1 => b
  | _ + 2 => c

@[simp]
theorem pairSeq_zero {α : Type*} (a b c : α) : pairSeq a b c 0 = a :=
  (rfl)

@[simp]
theorem pairSeq_one {α : Type*} (a b c : α) : pairSeq a b c 1 = b :=
  (rfl)

@[simp]
theorem pairSeq_succ_succ {α : Type*} (a b c : α) (n : ℕ) : pairSeq a b c (n + 2) = c :=
  (rfl)

theorem range_pairSeq {α : Type*} (a b c : α) : Set.range (pairSeq a b c) = {a, b, c} := by
  ext x
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨n, rfl⟩
    match n with
    | 0 => exact .inl rfl
    | 1 => exact .inr (.inl rfl)
    | _ + 2 => exact .inr (.inr rfl)
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩

theorem forall_pairSeq_iff {α : Type*} {P : α → Prop} {a b c : α} :
    (∀ n, P (pairSeq a b c n)) ↔ P a ∧ P b ∧ P c := by
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨ha, hb, hc⟩ (_ | _ | _)
    · exact ha
    · exact hb
    · exact hc

theorem pairwise_pairSeq {α : Type*} {r : α → α → Prop} {a b c : α}
    (hr : ∀ {x y}, r x y → r y x)
    (hab : r a b) (hac : r a c) (hbc : r b c) (hcc : r c c) :
    Pairwise (Function.onFun r (pairSeq a b c)) := by
  intro i j hij
  match i, j with
  | 0, 0 | 1, 1 => exact absurd rfl hij
  | 0, 1 => exact hab
  | 1, 0 => exact hr hab
  | 0, _ + 2 => exact hac
  | _ + 2, 0 => exact hr hac
  | 1, _ + 2 => exact hbc
  | _ + 2, 1 => exact hr hbc
  | _ + 2, _ + 2 => exact hcc

theorem isLUB_range_pairSeq_bot_iff {α : Type*} [Preorder α] [OrderBot α] {a b u : α} :
    IsLUB (Set.range (pairSeq a b ⊥)) u ↔ IsLUB {a, b} u := by
  rw [range_pairSeq]
  have hub : upperBounds ({a, b, ⊥} : Set α) = upperBounds ({a, b} : Set α) := by
    ext x
    simp only [upperBounds, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    exact ⟨fun h y hy ↦ h (hy.elim .inl fun h' ↦ .inr (.inl h')),
      fun h y hy ↦ hy.elim (fun h' ↦ h (.inl h')) fun h' ↦
        h'.elim (fun h'' ↦ h (.inr h'')) fun h'' ↦ h'' ▸ bot_le⟩
  simp only [IsLUB, IsLeast, hub]

theorem pairwise_isOrtho_pairSeq_bot {L : Type*} [OrthocomplementedPoset L] {a b : L}
    (hab : IsOrtho a b) : Pairwise (Function.onFun IsOrtho (pairSeq a b ⊥)) :=
  pairwise_pairSeq (fun h ↦ h.symm) hab (isOrtho_bot a) (isOrtho_bot b) (bot_isOrtho ⊥)

end PairSeq

/-- An **orthomodular poset**: an orthocomplemented poset in which orthogonal pairs have least
upper bounds and the orthomodular law holds in its difference-free form
(`a ≤ b → IsGLB {b, aᶜ} ⊥ → a = b`). -/
class OrthomodularPoset (L : Type*) extends OrthocomplementedPoset L where
  /-- Every pair of orthogonal elements has a least upper bound. -/
  exists_isLUB_pair_of_isOrtho : ∀ {a b : L}, IsOrtho a b → ∃ c, IsLUB {a, b} c
  /-- The orthomodular law: if `a ≤ b` and `{b, aᶜ}` has greatest lower bound `⊥`, then `a = b`. -/
  eq_of_le_of_isGLB_compl_bot : ∀ {a b : L}, a ≤ b → IsGLB {b, aᶜ} ⊥ → a = b

section OrthomodularPoset

variable {L : Type*} [OrthomodularPoset L] {a b c d : L}

/-- In an orthomodular poset, whenever `a ≤ b`, the pair `{b, aᶜ}` has a greatest lower bound `d`
such that `b` is the least upper bound of `{a, d}` (the relative orthocomplement of `a` in `b`). -/
theorem exists_isGLB_pair_compl_of_le (hab : a ≤ b) :
    ∃ d : L, IsGLB {b, aᶜ} d ∧ IsLUB {a, d} b := by
  have hortho : IsOrtho a bᶜ := by
    rw [isOrtho_def, compl_compl_eq]
    exact hab
  obtain ⟨u, hu⟩ := OrthomodularPoset.exists_isLUB_pair_of_isOrtho hortho
  have himg : Compl.compl '' ({b, aᶜ} : Set L) = {a, bᶜ} := by
    rw [Set.image_pair, compl_compl_eq, Set.pair_comm]
  have hd : IsGLB {b, aᶜ} uᶜ :=
    isLUB_compl_image_iff_isGLB.1 (by simpa only [himg, compl_compl_eq] using hu)
  have hortho' : IsOrtho a uᶜ := (isOrtho_def.2 (hd.1 (by simp))).symm
  obtain ⟨v, hv⟩ := OrthomodularPoset.exists_isLUB_pair_of_isOrtho hortho'
  have hvb : v ≤ b := hv.2 (by
    rintro x (rfl | rfl)
    · exact hab
    · exact hd.1 (by simp))
  have hglb_bot : IsGLB {b, vᶜ} ⊥ := by
    refine ⟨fun _ _ ↦ bot_le, fun w hw ↦ ?_⟩
    have hwb : w ≤ b := hw (by simp)
    have hwa : w ≤ aᶜ := (hw (by simp)).trans (OrthocomplementedPoset.compl_anti (hv.1 (by simp)))
    have hwu : w ≤ uᶜ := hd.2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hwb
      · exact hwa
    have hwv : w ≤ vᶜ := hw (by simp)
    have hwvc : w ≤ vᶜᶜ := by
      rw [compl_compl_eq]
      exact hwu.trans (hv.1 (by simp))
    exact (isGLB_pair_compl vᶜ).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hwv
      · exact hwvc
  have hveq : v = b := OrthomodularPoset.eq_of_le_of_isGLB_compl_bot hvb hglb_bot
  exact ⟨uᶜ, hd, hveq ▸ hv⟩

/-- If `a ≤ b` and `d` is the greatest lower bound of `{b, aᶜ}`, then `b` is the least upper bound
of `{a, d}`. -/
theorem isLUB_of_le_of_isGLB_compl (hab : a ≤ b) (hd : IsGLB {b, aᶜ} d) : IsLUB {a, d} b := by
  obtain ⟨d', hd', hub⟩ := exists_isGLB_pair_compl_of_le hab
  have heq : d = d' := hd.unique hd'
  rwa [heq]

/-- Uniqueness of the relative orthocomplement: if `a` and `c` are orthogonal with least upper
bound `b`, then `c` is the greatest lower bound of `{b, aᶜ}`. -/
theorem isGLB_compl_of_isOrtho_of_isLUB (hortho : IsOrtho a c) (h : IsLUB {a, c} b) :
    IsGLB {b, aᶜ} c := by
  have hab : a ≤ b := h.1 (by simp)
  obtain ⟨d, hd, hub⟩ := exists_isGLB_pair_compl_of_le hab
  have hcd : c ≤ d := hd.2 fun x hx ↦ by
    rcases hx with rfl | rfl
    · exact h.1 (by simp)
    · exact hortho.symm
  have hglb_bot : IsGLB {d, cᶜ} ⊥ := by
    refine ⟨fun _ _ ↦ bot_le, fun w hw ↦ ?_⟩
    have hwd : w ≤ d := hw (by simp)
    have hwc : w ≤ cᶜ := hw (by simp)
    have hwa : w ≤ aᶜ := hwd.trans (hd.1 (by simp))
    have hwb : w ≤ bᶜ := by
      refine le_compl_iff_le_compl.1 (h.2 fun x hx ↦ ?_)
      rcases hx with rfl | rfl
      · exact le_compl_iff_le_compl.1 hwa
      · exact le_compl_iff_le_compl.1 hwc
    exact (isGLB_pair_compl b).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hwd.trans (hd.1 (by simp))
      · exact hwb
  have heq : c = d := OrthomodularPoset.eq_of_le_of_isGLB_compl_bot hcd hglb_bot
  rwa [heq]

end OrthomodularPoset

/-- A **σ-orthomodular poset**: an orthomodular poset in which every countable pairwise orthogonal
sequence has a least upper bound. -/
class SigmaOrthomodularPoset (L : Type*) extends OrthomodularPoset L where
  /-- Every countable pairwise orthogonal sequence has a least upper bound. -/
  exists_isLUB_range_of_pairwise_isOrtho :
    ∀ (q : ℕ → L), Pairwise (Function.onFun IsOrtho q) → ∃ s, IsLUB (Set.range q) s

section SigmaOrthomodularPoset

variable {L : Type*} [SigmaOrthomodularPoset L]

/-- The least upper bound of a countable pairwise orthogonal sequence in a σ-orthomodular poset. -/
noncomputable def orthoSup (q : ℕ → L) (hq : Pairwise (Function.onFun IsOrtho q)) : L :=
  Classical.choose (SigmaOrthomodularPoset.exists_isLUB_range_of_pairwise_isOrtho q hq)

theorem isLUB_orthoSup (q : ℕ → L) (hq : Pairwise (Function.onFun IsOrtho q)) :
    IsLUB (Set.range q) (orthoSup q hq) :=
  Classical.choose_spec (SigmaOrthomodularPoset.exists_isLUB_range_of_pairwise_isOrtho q hq)

theorem orthoSup_eq_of_isLUB {q : ℕ → L} (hq : Pairwise (Function.onFun IsOrtho q)) {s : L}
    (hs : IsLUB (Set.range q) s) : orthoSup q hq = s :=
  (isLUB_orthoSup q hq).unique hs

theorem le_orthoSup (q : ℕ → L) (hq : Pairwise (Function.onFun IsOrtho q)) (n : ℕ) :
    q n ≤ orthoSup q hq :=
  (isLUB_orthoSup q hq).1 ⟨n, rfl⟩

theorem orthoSup_le_iff {q : ℕ → L} (hq : Pairwise (Function.onFun IsOrtho q)) {u : L} :
    orthoSup q hq ≤ u ↔ ∀ n, q n ≤ u := by
  constructor
  · exact fun h n ↦ (le_orthoSup q hq n).trans h
  · exact fun h ↦ (isLUB_orthoSup q hq).2 (by rintro _ ⟨n, rfl⟩; exact h n)

/-- The least upper bound of two orthogonal elements in an orthomodular poset. -/
noncomputable def orthoJoin {L : Type*} [OrthomodularPoset L] {a b : L} (h : IsOrtho a b) : L :=
  Classical.choose (OrthomodularPoset.exists_isLUB_pair_of_isOrtho h)

theorem isLUB_orthoJoin {L : Type*} [OrthomodularPoset L] {a b : L} (h : IsOrtho a b) :
    IsLUB {a, b} (orthoJoin h) :=
  Classical.choose_spec (OrthomodularPoset.exists_isLUB_pair_of_isOrtho h)

theorem orthoJoin_eq_of_isLUB {L : Type*} [OrthomodularPoset L] {a b c : L} (h : IsOrtho a b)
    (hc : IsLUB {a, b} c) : orthoJoin h = c :=
  (isLUB_orthoJoin h).unique hc

theorem orthoJoin_comm {L : Type*} [OrthomodularPoset L] {a b : L} (h : IsOrtho a b) :
    orthoJoin h = orthoJoin h.symm :=
  orthoJoin_eq_of_isLUB h (by simpa only [Set.pair_comm] using isLUB_orthoJoin h.symm)

@[simp]
theorem orthoJoin_bot_right {L : Type*} [OrthomodularPoset L] (a : L) :
    orthoJoin (isOrtho_bot a) = a :=
  orthoJoin_eq_of_isLUB _ ⟨by rintro x (rfl | rfl) <;> simp, fun _ hu ↦ hu (by simp)⟩

@[simp]
theorem orthoJoin_bot_left {L : Type*} [OrthomodularPoset L] (a : L) :
    orthoJoin (bot_isOrtho a) = a := by
  rw [orthoJoin_comm, orthoJoin_bot_right]

@[simp]
theorem orthoJoin_compl_right {L : Type*} [OrthomodularPoset L] (a : L) :
    orthoJoin (isOrtho_compl_right a) = ⊤ :=
  orthoJoin_eq_of_isLUB _ (OrthocomplementedPoset.isLUB_pair_compl a)

/-- Restrict a sequence in a σ-orthomodular poset to an index set `I`, filling other entries
with `⊥`. -/
noncomputable def restrictOrthoSeq (r : ℕ → L) (I : Set ℕ) : ℕ → L :=
  letI := Classical.propDecidable
  fun k ↦ if k ∈ I then r k else ⊥

theorem pairwise_isOrtho_restrictOrthoSeq {r : ℕ → L} (hr : Pairwise (Function.onFun IsOrtho r))
    (I : Set ℕ) : Pairwise (Function.onFun IsOrtho (restrictOrthoSeq r I)) := by
  classical
  intro i j hij
  dsimp [restrictOrthoSeq, Function.onFun]
  split_ifs
  · exact hr hij
  · exact isOrtho_bot _
  · exact bot_isOrtho _
  · exact bot_isOrtho _

/-- The subjoin of a pairwise orthogonal sequence `r` over a subset `I : Set ℕ`. -/
noncomputable def subjoin (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r))
    (I : Set ℕ) : L :=
  orthoSup (restrictOrthoSeq r I) (pairwise_isOrtho_restrictOrthoSeq hr I)

theorem subjoin_le_iff (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r))
    (I : Set ℕ) {u : L} :
    subjoin r hr I ≤ u ↔ ∀ k ∈ I, r k ≤ u := by
  classical
  rw [subjoin, orthoSup_le_iff]
  constructor
  · intro h k hk
    simpa [restrictOrthoSeq, hk] using h k
  · intro h k
    dsimp [restrictOrthoSeq]
    split_ifs with hk
    · exact h k hk
    · exact bot_le

theorem le_subjoin_of_mem (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r))
    {I : Set ℕ} {k : ℕ} (hk : k ∈ I) : r k ≤ subjoin r hr I :=
  (subjoin_le_iff r hr I).1 le_rfl k hk

theorem isLUB_subjoin (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r)) (I : Set ℕ) :
    IsLUB (r '' I ∪ {⊥}) (subjoin r hr I) := by
  refine ⟨?_, fun u hu ↦ (subjoin_le_iff r hr I).2 fun k hk ↦ hu (.inl ⟨k, hk, rfl⟩)⟩
  rintro x (⟨k, hk, rfl⟩ | rfl)
  · exact le_subjoin_of_mem r hr hk
  · exact bot_le

@[simp]
theorem subjoin_empty (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r)) :
    subjoin r hr ∅ = ⊥ :=
  le_bot_iff.1 ((subjoin_le_iff r hr ∅).2 fun _ hk ↦ False.elim hk)

@[simp]
theorem subjoin_singleton (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r)) (k : ℕ) :
    subjoin r hr {k} = r k :=
  le_antisymm
    ((subjoin_le_iff r hr {k}).2 fun j hj ↦ by rw [Set.mem_singleton_iff.1 hj])
    (le_subjoin_of_mem r hr (Set.mem_singleton k))

theorem isLUB_subjoin_univ (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r)) :
    IsLUB (Set.range r) (subjoin r hr Set.univ) := by
  refine ⟨by rintro _ ⟨k, rfl⟩; exact le_subjoin_of_mem r hr (Set.mem_univ k),
    fun u hu ↦ (subjoin_le_iff r hr Set.univ).2 fun k _ ↦ hu ⟨k, rfl⟩⟩

theorem isOrtho_subjoin_of_disjoint (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r))
    {I J : Set ℕ} (hIJ : Disjoint I J) :
    IsOrtho (subjoin r hr I) (subjoin r hr J) :=
  isOrtho_of_isLUB_isLUB (isLUB_subjoin r hr I) (isLUB_subjoin r hr J) fun a ha b hb ↦ by
    rcases ha with ⟨i, hi, rfl⟩ | rfl
    · rcases hb with ⟨j, hj, rfl⟩ | rfl
      · exact hr fun h ↦ Set.disjoint_left.1 hIJ hi (h ▸ hj)
      · exact isOrtho_bot _
    · exact bot_isOrtho _

theorem isLUB_subjoin_iUnion (r : ℕ → L) (hr : Pairwise (Function.onFun IsOrtho r))
    (E : ℕ → Set ℕ) :
    IsLUB (Set.range fun n ↦ subjoin r hr (E n)) (subjoin r hr (⋃ n, E n)) := by
  refine ⟨?_, fun u hu ↦ (subjoin_le_iff r hr _).2 fun k hk ↦ ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (subjoin_le_iff r hr (E n)).2 fun k hk ↦
      le_subjoin_of_mem r hr (Set.mem_iUnion.2 ⟨n, hk⟩)
  · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hk
    exact (le_subjoin_of_mem r hr hn).trans (hu ⟨n, rfl⟩)

end SigmaOrthomodularPoset

section BooleanAlgebraInstances

instance (priority := 100) instOrthomodularPosetOfBooleanAlgebra (L : Type*) [BooleanAlgebra L] :
    OrthomodularPoset L where
  compl_compl := _root_.compl_compl
  compl_anti := compl_le_compl
  isLUB_pair_compl a := by simpa only [sup_compl_eq_top] using (isLUB_pair (a := a) (b := aᶜ))
  exists_isLUB_pair_of_isOrtho {a b} _ := ⟨a ⊔ b, isLUB_pair⟩
  eq_of_le_of_isGLB_compl_bot {a b} hab hbot := by
    have hinf : b ⊓ aᶜ = ⊥ := isGLB_pair.unique hbot
    calc a = a ⊔ (b ⊓ aᶜ) := by simp [hinf]
      _ = (a ⊔ b) ⊓ (a ⊔ aᶜ) := sup_inf_left a b aᶜ
      _ = b := by simp [sup_eq_right.2 hab]

instance (priority := 100) instSigmaOrthomodularPosetOfCompleteBooleanAlgebra
    (L : Type*) [CompleteBooleanAlgebra L] : SigmaOrthomodularPoset L where
  exists_isLUB_range_of_pairwise_isOrtho q _ := ⟨⨆ n, q n, isLUB_iSup⟩

end BooleanAlgebraInstances

end TauCeti

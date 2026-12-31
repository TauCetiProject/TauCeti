/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Countable.Defs
public import Mathlib.Order.CompleteBooleanAlgebra
public import TauCeti.Data.Nat.PairSeq
import Mathlib.Data.Set.Piecewise
import Mathlib.Order.Bounds.Lattice
import Mathlib.Order.Bounds.OrderIso
import TauCeti.Order.Bounds.Basic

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

attribute [simp] OrthocomplementedPoset.compl_compl

section OrthocomplementedPoset

variable {L : Type*} [OrthocomplementedPoset L] {a b : L}

theorem compl_involutive : Function.Involutive (Compl.compl : L → L) :=
  OrthocomplementedPoset.compl_compl

theorem compl_injective : Function.Injective (Compl.compl : L → L) := compl_involutive.injective

@[simp]
theorem compl_le_compl_iff : aᶜ ≤ bᶜ ↔ b ≤ a :=
  ⟨fun h ↦ by
      simpa only [OrthocomplementedPoset.compl_compl] using OrthocomplementedPoset.compl_anti h,
    OrthocomplementedPoset.compl_anti⟩

theorem le_compl_iff_le_compl : a ≤ bᶜ ↔ b ≤ aᶜ := by
  rw [← compl_le_compl_iff, OrthocomplementedPoset.compl_compl]

theorem compl_le_iff_compl_le : aᶜ ≤ b ↔ bᶜ ≤ a := by
  rw [← compl_le_compl_iff, OrthocomplementedPoset.compl_compl]

/-- Orthocomplementation as an order isomorphism `L ≃o Lᵒᵈ`. -/
def complOrderIso (L : Type*) [OrthocomplementedPoset L] : L ≃o Lᵒᵈ where
  toFun a := OrderDual.toDual aᶜ
  invFun a := (OrderDual.ofDual a)ᶜ
  left_inv a := OrthocomplementedPoset.compl_compl a
  right_inv a := congrArg OrderDual.toDual (OrthocomplementedPoset.compl_compl (OrderDual.ofDual a))
  map_rel_iff' := compl_le_compl_iff

@[simp]
theorem complOrderIso_apply (a : L) : complOrderIso L a = OrderDual.toDual aᶜ := (rfl)

@[simp]
theorem complOrderIso_symm_apply (a : Lᵒᵈ) :
    (complOrderIso L).symm a = (OrderDual.ofDual a)ᶜ := (rfl)

@[simp]
theorem compl_top_eq : (⊤ : L)ᶜ = ⊥ :=
  le_bot_iff.1 (by rw [compl_le_iff_compl_le]; exact le_top)

@[simp]
theorem compl_bot_eq : (⊥ : L)ᶜ = ⊤ := by
  rw [← compl_top_eq, OrthocomplementedPoset.compl_compl]

private theorem preimage_ofDual_compl_image (S : Set L) :
    OrderDual.ofDual ⁻¹' (Compl.compl '' S) = complOrderIso L '' S :=
  (Equiv.image_eq_preimage_symm OrderDual.toDual (Compl.compl '' S)).symm.trans
    (by rw [← Set.image_comp]; rfl)

theorem isLUB_compl_image_iff_isGLB {S : Set L} {s : L} :
    IsLUB (Compl.compl '' S) sᶜ ↔ IsGLB S s :=
  Iff.trans
    (by rw [← preimage_ofDual_compl_image S]
        exact ⟨IsLUB.dual, fun h ↦ ⟨fun _ hx ↦ h.1 hx, fun _ hu ↦ h.2 hu⟩⟩)
    ((complOrderIso L).isGLB_image' (s := S) (x := s))

theorem isGLB_compl_image_iff_isLUB {S : Set L} {s : L} :
    IsGLB (Compl.compl '' S) sᶜ ↔ IsLUB S s :=
  Iff.trans
    (by rw [← preimage_ofDual_compl_image S]
        exact ⟨IsGLB.dual, fun h ↦ ⟨fun _ hx ↦ h.1 hx, fun _ hu ↦ h.2 hu⟩⟩)
    ((complOrderIso L).isLUB_image' (s := S) (x := s))

theorem isGLB_pair_compl (a : L) : IsGLB {a, aᶜ} ⊥ := by
  have h := OrthocomplementedPoset.isLUB_pair_compl a
  have himg : Compl.compl '' ({a, aᶜ} : Set L) = {a, aᶜ} := by
    rw [Set.image_pair, OrthocomplementedPoset.compl_compl, Set.pair_comm]
  exact isLUB_compl_image_iff_isGLB.1 (by simpa only [himg, compl_bot_eq] using h)

/-- Two elements `a` and `b` of an orthocomplemented poset are **orthogonal** when `a ≤ bᶜ`. -/
def IsOrtho (a b : L) : Prop :=
  a ≤ bᶜ

theorem isOrtho_def : IsOrtho a b ↔ a ≤ bᶜ := Iff.rfl

theorem IsOrtho.le_compl (h : IsOrtho a b) : a ≤ bᶜ := h

theorem IsOrtho.symm (h : IsOrtho a b) : IsOrtho b a := le_compl_iff_le_compl.1 h

theorem isOrtho_comm : IsOrtho a b ↔ IsOrtho b a := ⟨IsOrtho.symm, IsOrtho.symm⟩

@[simp]
theorem bot_isOrtho (a : L) : IsOrtho ⊥ a := bot_le

@[simp]
theorem isOrtho_bot (a : L) : IsOrtho a ⊥ := (bot_isOrtho a).symm

@[simp]
theorem isOrtho_top_iff : IsOrtho a ⊤ ↔ a = ⊥ := by rw [isOrtho_def, compl_top_eq, le_bot_iff]

@[simp]
theorem top_isOrtho_iff : IsOrtho ⊤ a ↔ a = ⊥ := by rw [isOrtho_comm, isOrtho_top_iff]

@[simp]
theorem isOrtho_self_iff : IsOrtho a a ↔ a = ⊥ :=
  ⟨fun h ↦ le_antisymm ((isGLB_pair_compl a).2 fun _ hx ↦ by
      rcases hx with rfl | rfl <;> first | exact le_rfl | exact h) bot_le,
    fun h ↦ h ▸ bot_isOrtho ⊥⟩

@[simp]
theorem isOrtho_compl_right (a : L) : IsOrtho a aᶜ := by
  rw [isOrtho_def, OrthocomplementedPoset.compl_compl]

@[simp]
theorem isOrtho_compl_left (a : L) : IsOrtho aᶜ a := (isOrtho_compl_right a).symm

theorem IsOrtho.mono {a' b' : L} (h : IsOrtho a b) (ha : a' ≤ a) (hb : b' ≤ b) :
    IsOrtho a' b' :=
  ha.trans (h.trans (OrthocomplementedPoset.compl_anti hb))

theorem _root_.IsLUB.isOrtho_left {S : Set L} {s b : L} (hs : IsLUB S s)
    (h : ∀ a ∈ S, IsOrtho a b) : IsOrtho s b :=
  hs.2 h

theorem _root_.IsLUB.isOrtho_right {T : Set L} {a t : L} (ht : IsLUB T t)
    (h : ∀ b ∈ T, IsOrtho a b) : IsOrtho a t :=
  (ht.isOrtho_left fun b hb ↦ (h b hb).symm).symm

theorem _root_.IsLUB.isOrtho_of_isLUB {S T : Set L} {s t : L} (hs : IsLUB S s) (ht : IsLUB T t)
    (h : ∀ a ∈ S, ∀ b ∈ T, IsOrtho a b) : IsOrtho s t :=
  hs.isOrtho_left fun a ha ↦ ht.isOrtho_right fun b hb ↦ h a ha b hb

theorem pairwise_isOrtho_pairSeq_bot (hab : IsOrtho a b) :
    Pairwise (Function.onFun IsOrtho (pairSeq a b ⊥)) :=
  pairwise_pairSeq (fun h ↦ h.symm) hab (isOrtho_bot a) (isOrtho_bot b) (bot_isOrtho ⊥)

/-- Prepending the complement of an upper bound `s` to a pairwise orthogonal sequence `q`
produces a pairwise orthogonal sequence. -/
theorem pairwise_isOrtho_cons_compl (q : ℕ → L) (hq : Pairwise (Function.onFun IsOrtho q))
    {s : L} (hs : ∀ n, q n ≤ s) :
    Pairwise (Function.onFun IsOrtho fun k ↦ match k with | 0 => sᶜ | n + 1 => q n) := by
  intro i j hij
  match i, j with
  | 0, 0 => exact absurd rfl hij
  | 0, n + 1 =>
    exact (isOrtho_def.2 ((hs n).trans (by rw [OrthocomplementedPoset.compl_compl]))).symm
  | n + 1, 0 => exact isOrtho_def.2 ((hs n).trans (by rw [OrthocomplementedPoset.compl_compl]))
  | n + 1, m + 1 => exact hq (by omega)

/-- Extending a pairwise orthogonal family along an injective map by `⊥` preserves pairwise
orthogonality. -/
theorem pairwise_isOrtho_extend_bot {ι κ : Type*} {e : ι → κ} (he : Function.Injective e)
    {q : ι → L} (hq : Pairwise (Function.onFun IsOrtho q)) :
    Pairwise (Function.onFun IsOrtho (Function.extend e q fun _ ↦ ⊥)) := by
  intro m n hmn
  by_cases hm : ∃ i, e i = m
  · by_cases hn : ∃ j, e j = n
    · obtain ⟨i, rfl⟩ := hm; obtain ⟨j, rfl⟩ := hn
      simpa only [Function.onFun, he.extend_apply] using hq fun h ↦ hmn (congrArg e h)
    · simp only [Function.onFun, Function.extend_apply' _ _ _ hn, isOrtho_bot]
  · simp only [Function.onFun, Function.extend_apply' _ _ _ hm, bot_isOrtho]

end OrthocomplementedPoset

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
theorem _root_.LE.le.exists_isGLB_pair_compl_of_le (hab : a ≤ b) :
    ∃ d : L, IsGLB {b, aᶜ} d ∧ IsLUB {a, d} b := by
  have hortho : IsOrtho a bᶜ := by
    rw [isOrtho_def, OrthocomplementedPoset.compl_compl]
    exact hab
  obtain ⟨u, hu⟩ := OrthomodularPoset.exists_isLUB_pair_of_isOrtho hortho
  have himg : Compl.compl '' ({b, aᶜ} : Set L) = {a, bᶜ} := by
    rw [Set.image_pair, OrthocomplementedPoset.compl_compl, Set.pair_comm]
  have hd : IsGLB {b, aᶜ} uᶜ :=
    isLUB_compl_image_iff_isGLB.1
      (by simpa only [himg, OrthocomplementedPoset.compl_compl] using hu)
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
      rw [OrthocomplementedPoset.compl_compl]
      exact hwu.trans (hv.1 (by simp))
    exact (isGLB_pair_compl vᶜ).2 fun x hx ↦ by
      rcases hx with rfl | rfl
      · exact hwv
      · exact hwvc
  have hveq : v = b := OrthomodularPoset.eq_of_le_of_isGLB_compl_bot hvb hglb_bot
  exact ⟨uᶜ, hd, hveq ▸ hv⟩

/-- If `a ≤ b` and `d` is the greatest lower bound of `{b, aᶜ}`, then `b` is the least upper bound
of `{a, d}`. -/
theorem _root_.LE.le.isLUB_of_le_of_isGLB_compl (hab : a ≤ b) (hd : IsGLB {b, aᶜ} d) :
    IsLUB {a, d} b := by
  obtain ⟨d', hd', hub⟩ := hab.exists_isGLB_pair_compl_of_le
  have heq : d = d' := hd.unique hd'
  rwa [heq]

/-- Uniqueness of the relative orthocomplement: if `a` and `c` are orthogonal with least upper
bound `b`, then `c` is the greatest lower bound of `{b, aᶜ}`. -/
theorem isGLB_compl_of_isOrtho_of_isLUB (hortho : IsOrtho a c) (h : IsLUB {a, c} b) :
    IsGLB {b, aᶜ} c := by
  have hglb : IsGLB {cᶜ, aᶜ} bᶜ := by
    simpa only [Set.image_pair, Set.pair_comm] using isGLB_compl_image_iff_isLUB.2 h
  have hlub : IsLUB {a, bᶜ} cᶜ := hortho.le_compl.isLUB_of_le_of_isGLB_compl hglb
  simpa only [Set.image_pair, OrthocomplementedPoset.compl_compl, Set.pair_comm] using
    isGLB_compl_image_iff_isLUB.2 hlub

end OrthomodularPoset

/-- A **σ-orthomodular poset**: an orthomodular poset in which every countable pairwise orthogonal
sequence has a least upper bound. -/
class SigmaOrthomodularPoset (L : Type*) extends OrthomodularPoset L where
  /-- Every countable pairwise orthogonal sequence has a least upper bound. -/
  exists_isLUB_range_of_pairwise_isOrtho :
    ∀ (q : ℕ → L), Pairwise (Function.onFun IsOrtho q) → ∃ s, IsLUB (Set.range q) s

section SigmaOrthomodularPoset

variable {L : Type*} [SigmaOrthomodularPoset L]

private theorem exists_isLUB_range_of_pairwise_isOrtho_countable {ι : Type*} [Countable ι]
    (q : ι → L) (hq : Pairwise (Function.onFun IsOrtho q)) : ∃ s, IsLUB (Set.range q) s := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  obtain ⟨s, hs⟩ := SigmaOrthomodularPoset.exists_isLUB_range_of_pairwise_isOrtho
    (Function.extend e q fun _ ↦ ⊥) (pairwise_isOrtho_extend_bot he hq)
  exact ⟨s, (isLUB_range_extend_bot_iff he q).1 hs⟩

section CountableFamily

variable {ι : Type*} [Countable ι]

/-- The least upper bound of a countable pairwise orthogonal family in a σ-orthomodular poset. -/
noncomputable def orthoSup (q : ι → L) (hq : Pairwise (Function.onFun IsOrtho q)) : L :=
  Classical.choose (exists_isLUB_range_of_pairwise_isOrtho_countable q hq)

theorem isLUB_orthoSup (q : ι → L) (hq : Pairwise (Function.onFun IsOrtho q)) :
    IsLUB (Set.range q) (orthoSup q hq) :=
  Classical.choose_spec (exists_isLUB_range_of_pairwise_isOrtho_countable q hq)

theorem _root_.Pairwise.orthoSup_eq_of_isLUB {q : ι → L} (hq : Pairwise (Function.onFun IsOrtho q))
    {s : L} (hs : IsLUB (Set.range q) s) : orthoSup q hq = s :=
  (isLUB_orthoSup q hq).unique hs

theorem le_orthoSup (q : ι → L) (hq : Pairwise (Function.onFun IsOrtho q)) (i : ι) :
    q i ≤ orthoSup q hq :=
  (isLUB_orthoSup q hq).1 ⟨i, rfl⟩

theorem _root_.Pairwise.orthoSup_le_iff {q : ι → L} (hq : Pairwise (Function.onFun IsOrtho q))
    {u : L} : orthoSup q hq ≤ u ↔ ∀ i, q i ≤ u := by
  rw [isLUB_le_iff (isLUB_orthoSup q hq), mem_upperBounds]
  exact Set.forall_mem_range

end CountableFamily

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

@[simp]
theorem orthoJoin_compl_left {L : Type*} [OrthomodularPoset L] (a : L) :
    orthoJoin (isOrtho_compl_left a) = ⊤ := by
  rw [orthoJoin_comm, orthoJoin_compl_right]

section Subjoin

variable {ι : Type*}

private noncomputable def restrictOrthoSeq {L : Type*} [Bot L] (r : ι → L) (I : Set ι) : ι → L :=
  letI := Classical.propDecidable; I.piecewise r fun _ ↦ ⊥

private theorem pairwise_isOrtho_restrictOrthoSeq {L : Type*} [OrthocomplementedPoset L]
    {r : ι → L} (hr : Pairwise (Function.onFun IsOrtho r)) (I : Set ι) :
    Pairwise (Function.onFun IsOrtho (restrictOrthoSeq r I)) := by
  classical
  have hle : restrictOrthoSeq r I ≤ r := Set.piecewise_le (fun _ _ ↦ le_rfl) fun _ _ ↦ bot_le
  exact fun i j hij ↦ (hr hij).mono (hle i) (hle j)

variable [Countable ι]

/-- The subjoin of a countable pairwise orthogonal family `r` over a subset `I : Set ι`. -/
noncomputable def subjoin (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r)) (I : Set ι) : L :=
  orthoSup (restrictOrthoSeq r I) (pairwise_isOrtho_restrictOrthoSeq hr I)

theorem subjoin_le_iff (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r)) (I : Set ι) {u : L} :
    subjoin r hr I ≤ u ↔ ∀ k ∈ I, r k ≤ u := by
  classical
  rw [subjoin, Pairwise.orthoSup_le_iff]
  exact ⟨fun h k hk ↦ by simpa [restrictOrthoSeq, hk] using h k,
    fun h ↦ Set.piecewise_le h fun _ _ ↦ bot_le⟩

theorem le_subjoin_of_mem (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r))
    {I : Set ι} {k : ι} (hk : k ∈ I) : r k ≤ subjoin r hr I :=
  (subjoin_le_iff r hr I).1 le_rfl k hk

theorem isLUB_subjoin (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r)) (I : Set ι) :
    IsLUB (r '' I) (subjoin r hr I) :=
  ⟨by rintro _ ⟨k, hk, rfl⟩; exact le_subjoin_of_mem r hr hk,
    fun _ hu ↦ (subjoin_le_iff r hr I).2 fun k hk ↦ hu ⟨k, hk, rfl⟩⟩

@[simp]
theorem subjoin_empty (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r)) :
    subjoin r hr ∅ = ⊥ :=
  le_bot_iff.1 ((subjoin_le_iff r hr ∅).2 fun _ hk ↦ False.elim hk)

@[simp]
theorem subjoin_singleton (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r)) (k : ι) :
    subjoin r hr {k} = r k :=
  le_antisymm ((subjoin_le_iff r hr {k}).2 fun j hj ↦ by rw [Set.mem_singleton_iff.1 hj])
    (le_subjoin_of_mem r hr (Set.mem_singleton k))

theorem isLUB_subjoin_univ (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r)) :
    IsLUB (Set.range r) (subjoin r hr Set.univ) := by
  simpa only [Set.image_univ] using isLUB_subjoin r hr Set.univ

theorem isOrtho_subjoin_of_disjoint (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r))
    {I J : Set ι} (hIJ : Disjoint I J) : IsOrtho (subjoin r hr I) (subjoin r hr J) :=
  (isLUB_subjoin r hr I).isOrtho_of_isLUB (isLUB_subjoin r hr J) fun _ ⟨_, hi, hia⟩ _ ⟨_, hj, hjb⟩ ↦
    hia ▸ hjb ▸ hr fun h ↦ Set.disjoint_left.1 hIJ hi (h ▸ hj)

theorem isLUB_subjoin_iUnion {κ : Type*} (r : ι → L) (hr : Pairwise (Function.onFun IsOrtho r))
    (E : κ → Set ι) :
    IsLUB (Set.range fun i ↦ subjoin r hr (E i)) (subjoin r hr (⋃ i, E i)) := by
  rw [isLUB_iUnion_iff_of_isLUB (fun i ↦ isLUB_subjoin r hr (E i)), ← Set.image_iUnion]
  exact isLUB_subjoin r hr (⋃ i, E i)

end Subjoin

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

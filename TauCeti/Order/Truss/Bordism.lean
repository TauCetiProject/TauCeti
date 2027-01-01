/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.OneTruss
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Atoms.Finite

/-!
# Bordisms of 1-trusses and singular determination

A *bordism* `R` from a 1-truss `T` to a 1-truss `S` is a relation between their elements that models
passing from one slice of a diagram to the next: points of `T` go to points of `S`, and open
intervals of `S` come from open intervals of `T`. Precisely (`OneTruss.IsBordism`), `R` is nonempty,
downward closed in `T` and upward closed in `S` for the face orders, a function on singular
elements, the converse of a function on regular elements, and bimonotone for the frame orders.

This file proves that a bordism of finite 1-trusses is determined by its action on points, and that
between finite nonempty 1-trusses every monotone map of points that respects endpoints occurs. It
also shows that bordisms compose and have identities; the resulting category is `TauCeti.TBord`.

* `OneTruss.IsBordism.singFun`: the function `sing_R : sing T → sing S` of a bordism `R`. It is
  monotone for the frame orders and sends a singular endpoint of `T` to the endpoint of `S` on the
  same side (`OneTruss.IsBordism.isSingFun`).
* `OneTruss.IsBordism.rel_iff_singRel`: `R a b` holds exactly when `b` lies in the frame interval
  cut out by the values of `sing_R` at the singular elements on either side of `a`.
* `OneTruss.bordismEquivSingFun`: **singular determination**, the bijection `R ↦ sing_R`
  between bordisms from `T` to `S` and maps `sing T → sing S` with these two properties.
* `OneTruss.IsBordism.dim_le`, `OneTruss.IsBordism.exists_rel_right`,
  `OneTruss.IsBordism.exists_rel_left`, `OneTruss.IsBordism.rel_endMin`,
  `OneTruss.IsBordism.rel_endMax`: a bordism does not increase the dimension, relates every element
  on either side to some element on the other, and relates endpoints on the same side.
* `OneTruss.IsBordism.rel_of_toFrame_le_of_toFrame_le_right`,
  `OneTruss.IsBordism.rel_of_toFrame_le_of_toFrame_le_left`:
  the elements related to a fixed element form a frame-convex set on the finite side.
* `OneTruss.IsBordism.regFun`: the function `reg^R : reg S → reg T` of a bordism `R`, sending a
  regular element of `S` to the regular element of `T` related to it
  (`OneTruss.IsBordism.rel_iff_eq_regFun`).
* `OneTruss.isBordism_le`: the face order of a nonempty 1-truss is a bordism, the identity
  bordism, and `OneTruss.IsBordism.le_comp`, `OneTruss.IsBordism.comp_le` say that it is a unit
  for relational composition.
* `OneTruss.IsBordism.comp`: the relational composite of bordisms through a finite 1-truss is a
  bordism, with `sing_(R' ∘ R) = sing_R' ∘ sing_R` (`OneTruss.IsBordism.singFun_comp`) and
  `reg^(R' ∘ R) = reg^R ∘ reg^R'` (`OneTruss.IsBordism.regFun_comp`).

* `OneTruss.IsSingFun.of_monotone_of_isOpen`: if the source is open, every frame-monotone map
  of singular elements is a singular function.

* `OneTruss.compFiber`, `OneTruss.mem_compFiber`,
  `OneTruss.IsBordism.mem_compFiber_of_toFrame_le_of_toFrame_le`: the intermediate elements through
  which a composite bordism relates two elements; for composable bordisms with a finite middle
  1-truss, this set is convex in its frame order.
* `OneTruss.IsBordism.rel_of_subsingleton_left`, `OneTruss.IsBordism.rel_of_subsingleton_right`:
  a bordism from a 1-truss with at most one element to a finite 1-truss, or from a finite 1-truss
  to a 1-truss with at most one element, relates every pair.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Definitions 2.30, 2.38 and 2.40, Observation 2.44, Notation 2.45, Lemmas 2.49–2.51 and
  Corollary 2.52.
-/

public section

namespace TauCeti

namespace OneTruss

universe u v w

variable {T : Type u} {S : Type v} [PartialOrder T] [PartialOrder S]

/-! ### Bordisms -/

/-- A **bordism** `R` of 1-trusses from `T` to `S`: a nonempty relation that is downward closed in
the source and upward closed in the target for the face orders, a function on singular elements, the
converse of a function on regular elements, and bimonotone for the frame orders. -/
structure IsBordism (t : OneTruss T) (s : OneTruss S) (R : T → S → Prop) : Prop where
  /-- A bordism relates some pair of elements. -/
  nonempty : ∃ a b, R a b
  /-- A bordism is downward closed in the source and upward closed in the target. -/
  mono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, a' ≤ a → R a b → b ≤ b' → R a' b'
  /-- A singular element of the source is related to exactly one singular element. -/
  existsUnique_sing : ∀ a ∈ t.sing, ∃! b, b ∈ s.sing ∧ R a b
  /-- A regular element of the target is related to exactly one regular element. -/
  existsUnique_reg : ∀ b ∈ s.reg, ∃! a, a ∈ t.reg ∧ R a b
  /-- A bordism does not cross itself: it is bimonotone for the frame orders. -/
  bimono : ∀ ⦃a a' : T⦄ ⦃b b' : S⦄, t.toFrame a < t.toFrame a' → s.toFrame b < s.toFrame b' →
    ¬ (R a b' ∧ R a' b)

/-- A function `sing T → sing S` is a *singular function* if it is monotone for the frame orders and
sends a singular endpoint of `T` to the endpoint of `S` on the same side. For finite nonempty `T`
and `S` these are the functions `sing_R` of bordisms `R` (`OneTruss.bordismEquivSingFun`). -/
structure IsSingFun (t : OneTruss T) (s : OneTruss S) (f : t.sing → s.sing) : Prop where
  /-- The map is monotone for the frame orders. -/
  mono : ∀ ⦃a b : t.sing⦄, t.toFrame a ≤ t.toFrame b → s.toFrame (f a) ≤ s.toFrame (f b)
  /-- A singular left endpoint goes to the left endpoint. -/
  isMin : ∀ a : t.sing, IsMin (t.toFrame a) → IsMin (s.toFrame (f a))
  /-- A singular right endpoint goes to the right endpoint. -/
  isMax : ∀ a : t.sing, IsMax (t.toFrame a) → IsMax (s.toFrame (f a))

/-- The relation determined by a map `f` of singular elements: `a` is related to `b` when `b` lies
in the frame interval from the values of `f` at the singular elements `c ≼ a` to its values at the
singular elements `c ≽ a`. -/
def singRel (t : OneTruss T) (s : OneTruss S) (f : t.sing → s.sing) (a : T) (b : S) : Prop :=
  ∀ c : t.sing, (t.toFrame c ≤ t.toFrame a → s.toFrame (f c) ≤ s.toFrame b) ∧
    (t.toFrame a ≤ t.toFrame c → s.toFrame b ≤ s.toFrame (f c))

variable {t : OneTruss T} {s : OneTruss S} {R : T → S → Prop} {f : t.sing → s.sing}

lemma singRel_iff {a : T} {b : S} :
    t.singRel s f a b ↔
      ∀ c : t.sing, (t.toFrame c ≤ t.toFrame a → s.toFrame (f c) ≤ s.toFrame b) ∧
        (t.toFrame a ≤ t.toFrame c → s.toFrame b ≤ s.toFrame (f c)) :=
  Iff.rfl

/-- A regular element `b` lies in the interval of at most one element: a singular element between
two such elements would be sent to `b`. -/
private lemma eq_of_singRel_of_mem_reg [Finite T] {a a' : T} {b : S} (hb : b ∈ s.reg)
    (h : t.singRel s f a b) (h' : t.singRel s f a' b) : a = a' := by
  by_contra hne
  wlog hlt : t.toFrame a < t.toFrame a' generalizing a a'
  · exact this h' h (Ne.symm hne) ((t.toFrame.injective.ne hne).lt_or_gt.resolve_left hlt)
  obtain ⟨c, hac, hca⟩ := t.exists_sing_between hlt
  exact s.ne_of_mem_sing_of_mem_reg (f c).property hb
    (s.toFrame.injective (((h' c).1 hca).antisymm ((h c).2 hac)))

/-! ### The singular function of a bordism -/

namespace IsBordism

/-- A bordism contains no rectangle: two distinct elements of the source are not both related to
the same two distinct elements of the target. -/
private lemma not_rectangle (h : t.IsBordism s R) {a a' : T} {b b' : S} (ha : a ≠ a') (hb : b ≠ b')
    (h₁ : R a b) (h₂ : R a b') (h₃ : R a' b) (h₄ : R a' b') : False := by
  rcases lt_or_gt_of_ne (t.toFrame.injective.ne ha) with ha | ha <;>
    rcases lt_or_gt_of_ne (s.toFrame.injective.ne hb) with hb | hb
  · exact h.bimono ha hb ⟨h₂, h₃⟩
  · exact h.bimono ha hb ⟨h₁, h₄⟩
  · exact h.bimono ha hb ⟨h₄, h₁⟩
  · exact h.bimono ha hb ⟨h₃, h₂⟩

/-- A bordism from a finite 1-truss relates singular elements only to singular elements. -/
lemma mem_sing_of_rel [Finite T] (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b)
    (ha : a ∈ t.sing) : b ∈ s.sing := by
  by_contra hb
  rw [notMem_sing_iff] at hb
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := h.existsUnique_reg b hb
  obtain ⟨b₀, ⟨hb₀, hab₀⟩, -⟩ := h.existsUnique_sing a ha
  obtain ⟨a', ha'⟩ := t.exists_lt_of_mem_sing ha (t.ne_of_mem_sing_of_mem_reg ha ha₀)
  exact h.not_rectangle ha'.ne' (s.ne_of_mem_sing_of_mem_reg hb₀ hb).symm hab hab₀
    (h.mono ha'.le hab le_rfl) (h.mono ha'.le hab₀ le_rfl)

/-- A bordism from a finite 1-truss does not increase the dimension. -/
lemma dim_le [Finite T] (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b) :
    s.dim b ≤ t.dim a := by
  by_cases ha : a ∈ t.sing
  · rw [mem_sing_iff.1 (h.mem_sing_of_rel hab ha)]
    exact Fin.zero_le _
  · rw [mem_reg_iff.1 (notMem_sing_iff.1 ha)]
    exact Fin.le_last _

/-- The **singular function** `sing_R : sing T → sing S` of a bordism `R` from `T` to `S`: it
sends a singular element of `T` to the singular element of `S` to which it is related. -/
noncomputable def singFun (h : t.IsBordism s R) (a : t.sing) : s.sing :=
  ⟨(h.existsUnique_sing a a.property).choose, (h.existsUnique_sing a a.property).choose_spec.1.1⟩

/-- A singular element is related to its value under the singular function. -/
lemma rel_singFun (h : t.IsBordism s R) (a : t.sing) : R a (h.singFun a) :=
  (h.existsUnique_sing a a.property).choose_spec.1.2

/-- The only singular element related to a singular element `a` is the value of the singular
function at `a`. -/
lemma eq_singFun_of_rel (h : t.IsBordism s R) {a : t.sing} {b : S} (hb : b ∈ s.sing)
    (hab : R a b) : b = h.singFun a :=
  (h.existsUnique_sing a a.property).unique ⟨hb, hab⟩ ⟨(h.singFun a).property, h.rel_singFun a⟩

/-- For a bordism from a finite 1-truss, a singular element is related only to its value under the
singular function. -/
lemma rel_iff_eq_singFun [Finite T] (h : t.IsBordism s R) {a : t.sing} {b : S} :
    R a b ↔ b = h.singFun a :=
  ⟨fun hab => h.eq_singFun_of_rel (h.mem_sing_of_rel hab a.property) hab,
    fun hb => hb ▸ h.rel_singFun a⟩

variable [Finite T]

/-- Related elements lie in the interval given by the singular function. -/
private lemma singRel_of_rel (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b) :
    t.singRel s h.singFun a b := by
  refine fun c => ⟨fun hca => ?_, fun hac => ?_⟩
  · rcases hca.eq_or_lt with hca | hca
    · obtain rfl := t.toFrame.injective hca
      rw [h.rel_iff_eq_singFun.1 hab]
    · exact le_of_not_gt fun hb => h.bimono hca hb ⟨h.rel_singFun c, hab⟩
  · rcases hac.eq_or_lt with hac | hac
    · obtain rfl := t.toFrame.injective hac
      rw [h.rel_iff_eq_singFun.1 hab]
    · exact le_of_not_gt fun hb => h.bimono hac hb ⟨hab, h.rel_singFun c⟩

/-- A regular element of the target is related to every element of the source whose interval
contains it. -/
private lemma rel_of_singRel_of_mem_reg (h : t.IsBordism s R) {a : T} {b : S} (hb : b ∈ s.reg)
    (hab : t.singRel s h.singFun a b) : R a b := by
  obtain ⟨a₀, ⟨-, hab₀⟩, -⟩ := h.existsUnique_reg b hb
  exact eq_of_singRel_of_mem_reg hb (h.singRel_of_rel hab₀) hab ▸ hab₀

/-- Every element of the source of a bordism from a finite 1-truss is related to some element. -/
lemma exists_rel_right (h : t.IsBordism s R) (a : T) : ∃ b, R a b := by
  by_cases ha : a ∈ t.sing
  · exact ⟨_, h.rel_singFun ⟨a, ha⟩⟩
  obtain ⟨a₁, b₁, h₁⟩ := h.nonempty
  by_cases haa : a = a₁
  · exact ⟨b₁, haa ▸ h₁⟩
  obtain ⟨c, hc⟩ := t.exists_gt_of_mem_reg (notMem_sing_iff.1 ha) haa
  exact ⟨_, h.mono hc.le (h.rel_singFun ⟨c, t.mem_sing_of_lt hc⟩) le_rfl⟩

variable [Finite S]

/-- A bordism of finite 1-trusses is recovered from its singular function: `a` is related to `b`
exactly when `b` lies in the frame interval from the values of the singular function at the singular
elements `c ≼ a` to its values at the singular elements `c ≽ a`. -/
theorem rel_iff_singRel (h : t.IsBordism s R) {a : T} {b : S} :
    R a b ↔ t.singRel s h.singFun a b := by
  refine ⟨h.singRel_of_rel, fun hab => ?_⟩
  by_cases ha : a ∈ t.sing
  · exact h.rel_iff_eq_singFun.2 (s.toFrame.injective
      (((hab ⟨a, ha⟩).2 le_rfl).antisymm ((hab ⟨a, ha⟩).1 le_rfl)))
  rw [notMem_sing_iff] at ha
  by_cases hb : b ∈ s.sing
  swap
  · exact h.rel_of_singRel_of_mem_reg (notMem_sing_iff.1 hb) hab
  by_cases hc : ∃ c, (h.singFun c : S) = b
  · -- `b` is the value at the singular neighbour `d` of `a` on the side of `c`
    obtain ⟨c, rfl⟩ := hc
    suffices ∃ d : t.sing, a < d ∧ (h.singFun c : S) = h.singFun d by
      obtain ⟨d, had, hcd⟩ := this
      exact h.mono had.le (hcd ▸ h.rel_singFun d) le_rfl
    rcases lt_or_gt_of_ne (t.toFrame.injective.ne (t.ne_of_mem_sing_of_mem_reg c.property ha))
      with hca | hac
    · obtain ⟨d, hcd, hd⟩ := exists_le_covBy_of_lt hca
      obtain ⟨d, rfl⟩ := t.toFrame.surjective d
      have had := t.lt_iff_covBy.2 ⟨Or.inr hd, mem_reg_iff.1 ha⟩
      exact ⟨⟨d, t.mem_sing_of_lt had⟩, had, s.toFrame.injective
        (((h.singRel_of_rel (h.rel_singFun ⟨d, _⟩) c).1 hcd).antisymm ((hab ⟨d, _⟩).1 hd.le))⟩
    · obtain ⟨d, hd, hdc⟩ := exists_covBy_le_of_lt hac
      obtain ⟨d, rfl⟩ := t.toFrame.surjective d
      have had := t.lt_iff_covBy.2 ⟨Or.inl hd, mem_reg_iff.1 ha⟩
      exact ⟨⟨d, t.mem_sing_of_lt had⟩, had, s.toFrame.injective
        (((hab ⟨d, _⟩).2 hd.le).antisymm ((h.singRel_of_rel (h.rel_singFun ⟨d, _⟩) c).2 hdc))⟩
  · -- otherwise the regular neighbours of `b` are related to `a` too
    push Not at hc
    by_cases hS : ∃ b₀, b ≠ b₀
    · obtain ⟨b₀, hb₀⟩ := hS
      obtain ⟨b', hb'⟩ := s.exists_lt_of_mem_sing hb hb₀
      refine h.mono le_rfl (h.rel_of_singRel_of_mem_reg (s.mem_reg_of_lt hb')
        fun c => ⟨fun hca => ?_, fun hac => ?_⟩) hb'.le
      · exact s.toFrame_le_toFrame_of_lt_or_lt (Or.inr hb') (hc c) ((hab c).1 hca)
      · exact s.toFrame_ge_toFrame_of_lt_or_lt (Or.inr hb') (hc c) ((hab c).2 hac)
    · push Not at hS
      obtain ⟨b₁, h₁⟩ := h.exists_rel_right a
      obtain rfl := hS b₁
      exact h₁

omit [Finite T] in
/-- The singular function of a bordism to a finite 1-truss is monotone for the frame orders and
sends singular endpoints to the endpoints on the same side. -/
theorem isSingFun (h : t.IsBordism s R) : t.IsSingFun s h.singFun where
  mono a b hab := by
    rcases hab.eq_or_lt with hab | hab
    · obtain rfl := Subtype.ext (t.toFrame.injective hab)
      exact le_rfl
    · exact le_of_not_gt fun hb => h.bimono hab hb ⟨h.rel_singFun a, h.rel_singFun b⟩
  isMin a ha := by
    -- otherwise the regular element just before the value at `a` comes from an element after `a`
    by_contra hmin
    obtain ⟨b, hb⟩ := exists_covBy_of_wellFoundedGT hmin
    obtain ⟨b, rfl⟩ := s.toFrame.surjective b
    obtain ⟨a₀, ⟨ha₀, hab₀⟩, -⟩ := h.existsUnique_reg b
      (s.mem_reg_of_mem_sing_of_covBy (h.singFun a).property (Or.inr hb))
    refine h.bimono (lt_of_le_of_ne (ha.isBot _) (t.toFrame.injective.ne
      (t.ne_of_mem_sing_of_mem_reg a.property ha₀))) hb.lt ⟨h.rel_singFun a, hab₀⟩
  isMax a ha := by
    by_contra hmax
    obtain ⟨b, hb⟩ := exists_covBy_of_wellFoundedLT hmax
    obtain ⟨b, rfl⟩ := s.toFrame.surjective b
    obtain ⟨a₀, ⟨ha₀, hab₀⟩, -⟩ := h.existsUnique_reg b
      (s.mem_reg_of_mem_sing_of_covBy (h.singFun a).property (Or.inl hb))
    refine h.bimono (lt_of_le_of_ne (ha.isTop _) (t.toFrame.injective.ne
      (t.ne_of_mem_sing_of_mem_reg a.property ha₀).symm)) hb.lt ⟨hab₀, h.rel_singFun a⟩

omit [Finite T] in
/-- Every element of the target of a bordism to a finite 1-truss is related to some element. -/
lemma exists_rel_left (h : t.IsBordism s R) (b : S) : ∃ a, R a b := by
  by_cases hb : b ∈ s.reg
  · exact (h.existsUnique_reg b hb).exists.imp fun _ => And.right
  obtain ⟨a₁, b₁, h₁⟩ := h.nonempty
  by_cases hbb : b = b₁
  · exact ⟨a₁, hbb ▸ h₁⟩
  obtain ⟨c, hc⟩ := s.exists_lt_of_mem_sing (notMem_reg_iff.1 hb) hbb
  exact (h.existsUnique_reg c (s.mem_reg_of_lt hc)).exists.imp fun _ h' => h.mono le_rfl h'.2 hc.le

omit [Finite T] [Finite S] in
/-- If a relation cannot cross in the two truss frames, a point between two elements
related to the same source is also related to that source, provided it has a preimage. -/
private lemma rel_of_toFrame_le_of_toFrame_le
    (hnc : ∀ {a a' : T} {b b' : S}, t.toFrame a < t.toFrame a' →
      s.toFrame b' < s.toFrame b → R a b ∧ R a' b' → False)
    {a : T} {b b' b'' : S} (h₁ : R a b) (h₂ : R a b'') (hb : s.toFrame b ≤ s.toFrame b')
    (hb' : s.toFrame b' ≤ s.toFrame b'') (hne : ∃ a', R a' b') : R a b' := by
  rcases hb.eq_or_lt with heq | hlt
  · obtain rfl := s.toFrame.injective heq
    exact h₁
  rcases hb'.eq_or_lt with heq | hlt'
  · obtain rfl := s.toFrame.injective heq
    exact h₂
  obtain ⟨a', ha'⟩ := hne
  rcases lt_trichotomy (t.toFrame a') (t.toFrame a) with ha | ha | ha
  · exact (hnc ha hlt ⟨ha', h₁⟩).elim
  · obtain rfl := t.toFrame.injective ha
    exact ha'
  · exact (hnc ha hlt' ⟨h₂, ha'⟩).elim

omit [Finite T] in
/-- If two elements of the finite target are related to a fixed source element,
then so is each element between them in the frame order. -/
lemma rel_of_toFrame_le_of_toFrame_le_right (h : t.IsBordism s R) {a : T}
    {b b' b'' : S} (h₁ : R a b) (h₂ : R a b'') (hb : s.toFrame b ≤ s.toFrame b')
    (hb' : s.toFrame b' ≤ s.toFrame b'') : R a b' :=
  rel_of_toFrame_le_of_toFrame_le (t := t) (s := s) (fun ha hb hR => h.bimono ha hb hR)
    h₁ h₂ hb hb' (h.exists_rel_left b')

omit [Finite S] in
/-- If two elements of the finite source are related to a fixed target element,
then so is each element between them in the frame order. -/
lemma rel_of_toFrame_le_of_toFrame_le_left (h : t.IsBordism s R) {c : S}
    {b b' b'' : T} (h₁ : R b c) (h₂ : R b'' c) (hb : t.toFrame b ≤ t.toFrame b')
    (hb' : t.toFrame b' ≤ t.toFrame b'') : R b' c :=
  rel_of_toFrame_le_of_toFrame_le (t := s) (s := t) (R := fun b a => R a b)
    (fun hb ha hR => h.bimono ha hb ⟨hR.2, hR.1⟩) h₁ h₂ hb hb' (h.exists_rel_right b')

omit [Finite T] in
/-- A bordism from a 1-truss with at most one element to a finite 1-truss relates every pair. -/
lemma rel_of_subsingleton_left [Subsingleton T] (h : t.IsBordism s R) (a : T) (b : S) : R a b := by
  obtain ⟨a', ha'⟩ := h.exists_rel_left b
  rwa [Subsingleton.elim a a']

omit [Finite S] in
/-- A bordism from a finite 1-truss to a 1-truss with at most one element relates every pair. -/
lemma rel_of_subsingleton_right [Subsingleton S] (h : t.IsBordism s R) (a : T) (b : S) : R a b := by
  obtain ⟨b', hb'⟩ := h.exists_rel_right a
  rwa [Subsingleton.elim b b']

section Endpoints

variable {T : Type u} {S : Type v} [PartialOrder T] [PartialOrder S] [Fintype T] [Fintype S]
  [Nonempty T] [Nonempty S] {t : OneTruss T} {s : OneTruss S} {R : T → S → Prop}

/-- A bordism of finite 1-trusses relates the frame-minimum to the frame-minimum. -/
lemma rel_endMin (h : t.IsBordism s R) : R t.endMin s.endMin := by
  refine h.rel_iff_singRel.2 fun c => ⟨fun hc => ?_, fun _ => s.toFrame_endMin_le _⟩
  exact (h.isSingFun.isMin c ((t.isMin_toFrame_iff.2 rfl).mono hc)).isBot _

/-- A bordism of finite 1-trusses relates the frame-maximum to the frame-maximum. -/
lemma rel_endMax (h : t.IsBordism s R) : R t.endMax s.endMax := by
  refine h.rel_iff_singRel.2 fun c => ⟨fun _ => s.le_toFrame_endMax _, fun hc => ?_⟩
  exact (h.isSingFun.isMax c ((t.isMax_toFrame_iff.2 rfl).mono hc)).isTop _

end Endpoints

end IsBordism

/-! ### Singular determination -/

namespace IsSingFun

/-- For a singular function `f`, the relation `singRel` is on singular elements the graph of `f`. -/
lemma singRel_iff_eq (hf : t.IsSingFun s f) {a : t.sing} {b : S} : t.singRel s f a b ↔ b = f a := by
  refine ⟨fun h => s.toFrame.injective (((h a).2 le_rfl).antisymm ((h a).1 le_rfl)), ?_⟩
  rintro rfl c
  exact ⟨fun h => hf.mono h, fun h => hf.mono h⟩

variable [Finite T] [Nonempty T]

/-- A regular element of the target lies in the interval of some regular element. -/
private lemma exists_reg_singRel (hf : t.IsSingFun s f) {b : S} (hb : b ∈ s.reg) :
    ∃ a ∈ t.reg, t.singRel s f a b := by
  have hne (c : t.sing) : s.toFrame (f c) ≠ s.toFrame b :=
    s.toFrame.injective.ne (s.ne_of_mem_sing_of_mem_reg (f c).property hb)
  -- take the first element `a` after all singular elements whose value is before `b`
  obtain ⟨m, hm⟩ := Finite.exists_max (id : t.Frame → t.Frame)
  let A : Set t.Frame := {x | ∀ c : t.sing, s.toFrame (f c) < s.toFrame b → t.toFrame c < x}
  have hA : m ∈ A := fun c hc => (hm _).lt_of_ne fun (h : t.toFrame c = m) =>
    ((hf.isMax c (h ▸ fun x _ => hm x)).isTop _).not_gt hc
  obtain ⟨a, haA, hmin⟩ := wellFounded_lt.has_min A ⟨_, hA⟩
  obtain ⟨a, rfl⟩ := t.toFrame.surjective a
  have ha : a ∈ t.reg := by
    by_contra ha
    rw [notMem_reg_iff] at ha
    have hba : s.toFrame b < s.toFrame (f ⟨a, ha⟩) :=
      (hne ⟨a, ha⟩).lt_or_gt.resolve_left fun h => (haA ⟨a, ha⟩ h).false
    obtain ⟨y, hy⟩ := exists_covBy_of_wellFoundedGT fun h =>
      ((hf.isMin ⟨a, ha⟩ h).isBot _).not_gt hba
    obtain ⟨y, rfl⟩ := t.toFrame.surjective y
    have hyreg := t.mem_reg_of_mem_sing_of_covBy ha (Or.inr hy)
    exact hmin _ (fun c hc => (hy.le_of_lt (haA c hc)).lt_of_ne
      (t.toFrame.injective.ne (t.ne_of_mem_sing_of_mem_reg c.property hyreg))) hy.lt
  refine ⟨a, ha, fun c => ⟨fun hca => ?_, fun hac => ?_⟩⟩
  · by_contra! hbc
    exact hmin _ (fun d hd => lt_of_not_ge fun hcd => ((hf.mono hcd).trans_lt hd).not_gt hbc)
      (hca.lt_of_ne (t.toFrame.injective.ne (t.ne_of_mem_sing_of_mem_reg c.property ha)))
  · by_contra! hcb
    exact (haA c hcb).not_ge hac

variable [Nonempty S]

/-- For `T` finite and nonempty and `S` nonempty, every singular function occurs: the relation
`singRel` of a function on singular elements that is monotone for the frame orders and respects
singular endpoints is a bordism. -/
theorem isBordism (hf : t.IsSingFun s f) : t.IsBordism s (t.singRel s f) where
  nonempty := by
    rcases isEmpty_or_nonempty t.sing with h | ⟨⟨c⟩⟩
    · exact ⟨Classical.arbitrary T, Classical.arbitrary S, fun c => h.elim c⟩
    · exact ⟨c, f c, hf.singRel_iff_eq.2 rfl⟩
  mono a a' b b' ha hab hb c :=
    ⟨fun hc => s.toFrame_le_toFrame_of_le hb (f c).property
      ((hab c).1 (t.toFrame_le_toFrame_of_le ha c.property hc)),
    fun hc => s.toFrame_ge_toFrame_of_le hb (f c).property
      ((hab c).2 (t.toFrame_ge_toFrame_of_le ha c.property hc))⟩
  existsUnique_sing a ha := ⟨f ⟨a, ha⟩, ⟨(f _).property, (hf.singRel_iff_eq (a := ⟨a, ha⟩)).2 rfl⟩,
    fun _ hb => (hf.singRel_iff_eq (a := ⟨a, ha⟩)).1 hb.2⟩
  existsUnique_reg b hb := by
    obtain ⟨a, ha, hab⟩ := hf.exists_reg_singRel hb
    exact ⟨a, ⟨ha, hab⟩, fun _ h' => eq_of_singRel_of_mem_reg hb h'.2 hab⟩
  bimono a a' b b' ha hb := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨c, hac, hca⟩ := t.exists_sing_between ha
    exact (((h₁ c).2 hac).trans ((h₂ c).1 hca)).not_gt hb

/-- The singular function of the bordism determined by a singular function `f` is `f`. -/
@[simp]
lemma singFun_isBordism (hf : t.IsSingFun s f) : hf.isBordism.singFun = f :=
  funext fun a => Subtype.ext (hf.singRel_iff_eq.1 (hf.isBordism.rel_singFun a))

end IsSingFun

/-- **Singular determination.** Bordisms from `T` to `S`, for finite nonempty 1-trusses, correspond
to the maps `sing T → sing S` that are monotone for the frame orders and send singular endpoints to
the endpoints on the same side, through the singular function of a bordism. -/
noncomputable def bordismEquivSingFun (t : OneTruss T) (s : OneTruss S) [Finite T] [Finite S]
    [Nonempty T] [Nonempty S] :
    {R : T → S → Prop // t.IsBordism s R} ≃ {f : t.sing → s.sing // t.IsSingFun s f} where
  toFun R := ⟨R.property.singFun, R.property.isSingFun⟩
  invFun f := ⟨t.singRel s f, f.property.isBordism⟩
  left_inv R := Subtype.ext <| funext₂ fun _ _ => propext R.property.rel_iff_singRel.symm
  right_inv f := Subtype.ext f.property.singFun_isBordism

section Equiv

variable [Finite T] [Finite S] [Nonempty T] [Nonempty S]

@[simp]
lemma coe_bordismEquivSingFun_apply (R : {R : T → S → Prop // t.IsBordism s R}) :
    (t.bordismEquivSingFun s R : t.sing → s.sing) = R.property.singFun :=
  (rfl)

@[simp]
lemma coe_bordismEquivSingFun_symm_apply (f : {f : t.sing → s.sing // t.IsSingFun s f}) :
    ((t.bordismEquivSingFun s).symm f : T → S → Prop) = t.singRel s f :=
  (rfl)

end Equiv

section Open

variable {T S : Type*} [PartialOrder T] [PartialOrder S] {t : OneTruss T} {s : OneTruss S}

/-! ### Singular functions from an open 1-truss -/

/-- If the source is open, a frame-monotone map of singular elements is a singular function:
there is no singular endpoint to constrain. -/
lemma IsSingFun.of_monotone_of_isOpen [Fintype T] [Nonempty T] (ht : t.IsOpen)
    {f : t.sing → s.sing}
    (hf : ∀ ⦃a b : t.sing⦄, t.toFrame (a : T) ≤ t.toFrame (b : T) →
      s.toFrame (f a : S) ≤ s.toFrame (f b : S)) :
    t.IsSingFun s f where
  mono := hf
  isMin _ ha := (not_isMin_toFrame_of_mem_sing_of_isOpen ht ha).elim
  isMax _ ha := (not_isMax_toFrame_of_mem_sing_of_isOpen ht ha).elim

/-- If the source is open, a singular function is exactly a frame-monotone map of singular
elements. -/
lemma isSingFun_iff_monotone_of_isOpen [Fintype T] [Nonempty T] (ht : t.IsOpen)
    {f : t.sing → s.sing} :
    t.IsSingFun s f ↔
      ∀ ⦃a b : t.sing⦄, t.toFrame (a : T) ≤ t.toFrame (b : T) →
        s.toFrame (f a : S) ≤ s.toFrame (f b : S) :=
  ⟨fun hf => hf.mono, IsSingFun.of_monotone_of_isOpen ht⟩

end Open

/-! ### Regular functions -/

namespace IsBordism

/-- A bordism to a finite 1-truss relates regular elements of the target only to regular elements.
For a bordism from a finite 1-truss this is the contrapositive of
`OneTruss.IsBordism.mem_sing_of_rel`. -/
lemma mem_reg_of_rel [Finite S] (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b)
    (hb : b ∈ s.reg) : a ∈ t.reg := by
  by_contra ha
  rw [notMem_reg_iff] at ha
  obtain ⟨a₀, ⟨ha₀, ha₀b⟩, -⟩ := h.existsUnique_reg b hb
  obtain ⟨b₀, ⟨hb₀, -⟩, -⟩ := h.existsUnique_sing a ha
  obtain ⟨b', hb'⟩ := s.exists_gt_of_mem_reg hb (s.ne_of_mem_sing_of_mem_reg hb₀ hb).symm
  exact h.not_rectangle (t.ne_of_mem_sing_of_mem_reg ha ha₀) hb'.ne hab
    (h.mono le_rfl hab hb'.le) ha₀b (h.mono le_rfl ha₀b hb'.le)

/-- The **regular function** `reg^R : reg S → reg T` of a bordism `R` from `T` to `S`: it sends a
regular element of `S` to the regular element of `T` that is related to it. -/
noncomputable def regFun (h : t.IsBordism s R) (b : s.reg) : t.reg :=
  ⟨(h.existsUnique_reg b b.property).choose, (h.existsUnique_reg b b.property).choose_spec.1.1⟩

/-- The value of the regular function at a regular element is related to it. -/
lemma rel_regFun (h : t.IsBordism s R) (b : s.reg) : R (h.regFun b) b :=
  (h.existsUnique_reg b b.property).choose_spec.1.2

/-- The only regular element related to a regular element `b` is the value of the regular
function at `b`. -/
lemma eq_regFun_of_rel (h : t.IsBordism s R) {a : T} {b : s.reg} (ha : a ∈ t.reg)
    (hab : R a b) : a = h.regFun b :=
  (h.existsUnique_reg b b.property).unique ⟨ha, hab⟩ ⟨(h.regFun b).property, h.rel_regFun b⟩

/-- For a bordism to a finite 1-truss, only the value of the regular function at a regular
element `b` is related to `b`. -/
lemma rel_iff_eq_regFun [Finite S] (h : t.IsBordism s R) {a : T} {b : s.reg} :
    R a b ↔ a = h.regFun b :=
  ⟨fun hab => h.eq_regFun_of_rel (h.mem_reg_of_rel hab b.property) hab,
    fun ha => ha ▸ h.rel_regFun b⟩

end IsBordism

/-! ### Identity and composition -/

/-- The face order of a nonempty 1-truss is a bordism from it to itself, the **identity
bordism**. -/
theorem isBordism_le [Nonempty T] (t : OneTruss T) : t.IsBordism t (· ≤ ·) where
  nonempty := ⟨Classical.arbitrary T, _, le_rfl⟩
  mono _ _ _ _ ha hab hb := ha.trans (hab.trans hb)
  existsUnique_sing a ha := ⟨a, ⟨ha, le_rfl⟩, fun _ ⟨_, hab⟩ =>
    (hab.eq_or_lt.resolve_right fun h => notMem_reg_iff.2 ha (t.mem_reg_of_lt h)).symm⟩
  existsUnique_reg b hb := ⟨b, ⟨hb, le_rfl⟩, fun _ ⟨_, hab⟩ =>
    hab.eq_or_lt.resolve_right fun h => notMem_sing_iff.2 hb (t.mem_sing_of_lt h)⟩
  bimono a a' b b' ha hb := by
    rintro ⟨hab', ha'b⟩
    -- `a ≼ b` and `b' ≼ a'`, since face-comparable elements are frame-adjacent
    have hab : t.toFrame a ≤ t.toFrame b := by
      rcases ha'b.eq_or_lt with rfl | h
      · exact ha.le
      · exact t.toFrame_le_toFrame_of_lt_or_lt (Or.inl h) (ne_of_apply_ne _ ha.ne) ha.le
    have hb'a' : t.toFrame b' ≤ t.toFrame a' := by
      rcases hab'.eq_or_lt with rfl | h
      · exact ha.le
      · exact t.toFrame_ge_toFrame_of_lt_or_lt (Or.inl h) (ne_of_apply_ne _ ha.ne') ha.le
    rcases hab'.eq_or_lt with rfl | hab'
    · exact (hab.trans_lt hb).false
    rcases ha'b.eq_or_lt with rfl | ha'b
    · exact (hb'a'.trans_lt hb).false
    -- now `a` is regular and `b` singular, and `b` lies strictly between `a` and `b'`
    have hab := hab.lt_of_ne (t.toFrame.injective.ne
      (t.ne_of_mem_sing_of_mem_reg (t.mem_sing_of_lt ha'b) (t.mem_reg_of_lt hab')).symm)
    rcases t.lt_or_lt_iff_covBy.1 (Or.inl hab') with h | h
    · exact h.2 hab hb
    · exact (h.lt.trans (hab.trans hb)).false

/-- The singular function of the identity bordism is the identity. -/
@[simp]
lemma singFun_isBordism_le [Nonempty T] (t : OneTruss T) : t.isBordism_le.singFun = id :=
  funext fun a => Subtype.ext (t.isBordism_le.eq_singFun_of_rel a.property le_rfl).symm

/-- The regular function of the identity bordism is the identity. -/
@[simp]
lemma regFun_isBordism_le [Nonempty T] (t : OneTruss T) : t.isBordism_le.regFun = id :=
  funext fun b => Subtype.ext (t.isBordism_le.eq_regFun_of_rel b.property le_rfl).symm

namespace IsBordism

/-- Precomposing a bordism with the face order of its source does not change it. -/
lemma le_comp (h : t.IsBordism s R) : Relation.Comp (· ≤ ·) R = R :=
  funext₂ fun a _ => propext
    ⟨fun ⟨_, ha, hab⟩ => h.mono ha hab le_rfl, fun hab => ⟨a, le_rfl, hab⟩⟩

/-- Postcomposing a bordism with the face order of its target does not change it. -/
lemma comp_le (h : t.IsBordism s R) : Relation.Comp R (· ≤ ·) = R :=
  funext₂ fun _ b => propext
    ⟨fun ⟨_, hab, hb⟩ => h.mono le_rfl hab hb, fun hab => ⟨b, hab, le_rfl⟩⟩

variable {U : Type w} [PartialOrder U] {u : OneTruss U} {R' : S → U → Prop} [Finite S]

/-- **Composition of bordisms.** The relational composite of a bordism from `T` to `S` and a
bordism from `S` to `U`, for finite `S`, is a bordism from `T` to `U`. -/
theorem comp (h : t.IsBordism s R) (h' : s.IsBordism u R') :
    t.IsBordism u (Relation.Comp R R') where
  nonempty := by
    obtain ⟨a, b, hab⟩ := h.nonempty
    obtain ⟨c, hbc⟩ := h'.exists_rel_right b
    exact ⟨a, c, b, hab, hbc⟩
  mono _ _ _ _ ha := fun ⟨b, hab, hbc⟩ hc => ⟨b, h.mono ha hab le_rfl, h'.mono le_rfl hbc hc⟩
  existsUnique_sing a ha := by
    refine ⟨h'.singFun (h.singFun ⟨a, ha⟩), ⟨(h'.singFun _).property, _,
      h.rel_singFun ⟨a, ha⟩, h'.rel_singFun _⟩, ?_⟩
    rintro c ⟨-, b, hab, hbc⟩
    have hb : b ∈ s.sing := notMem_reg_iff.1 fun hb =>
      notMem_reg_iff.2 ha (h.mem_reg_of_rel hab hb)
    obtain rfl := h.eq_singFun_of_rel (a := ⟨a, ha⟩) hb hab
    exact h'.rel_iff_eq_singFun.1 hbc
  existsUnique_reg c hc := by
    refine ⟨h.regFun (h'.regFun ⟨c, hc⟩), ⟨(h.regFun _).property, _,
      h.rel_regFun _, h'.rel_regFun ⟨c, hc⟩⟩, ?_⟩
    rintro a ⟨-, b, hab, hbc⟩
    have hb : b ∈ s.reg := notMem_sing_iff.1 fun hb =>
      notMem_sing_iff.2 hc (h'.mem_sing_of_rel hbc hb)
    obtain rfl := h'.eq_regFun_of_rel (b := ⟨c, hc⟩) hb hbc
    exact h.rel_iff_eq_regFun.1 hab
  bimono a a' c c' ha hc := by
    rintro ⟨⟨b, hab, hbc'⟩, ⟨b', ha'b', hb'c⟩⟩
    rcases lt_trichotomy (s.toFrame b) (s.toFrame b') with hb | hb | hb
    · exact h'.bimono hb hc ⟨hbc', hb'c⟩
    · obtain rfl := s.toFrame.injective hb
      by_cases hbs : b ∈ s.sing
      · -- a singular `b` is related to a single element of `U`
        have h₁ := (h'.rel_iff_eq_singFun (a := ⟨b, hbs⟩)).1 hbc'
        have h₂ := (h'.rel_iff_eq_singFun (a := ⟨b, hbs⟩)).1 hb'c
        exact hc.ne (congrArg u.toFrame (h₂.trans h₁.symm))
      · -- a regular `b` is related to a single element of `T`
        rw [notMem_sing_iff] at hbs
        have h₁ := (h.rel_iff_eq_regFun (b := ⟨b, hbs⟩)).1 hab
        have h₂ := (h.rel_iff_eq_regFun (b := ⟨b, hbs⟩)).1 ha'b'
        exact ha.ne (congrArg t.toFrame (h₁.trans h₂.symm))
    · exact h.bimono ha hb ⟨hab, ha'b'⟩

end IsBordism

variable {U : Type w} [PartialOrder U] {u : OneTruss U} {R' : S → U → Prop} [Finite S]

/-- The elements of `S` witnessing that the relation `R' ∘ R` connects `a` to `c`. -/
def compFiber (R : T → S → Prop) (R' : S → U → Prop) (a : T) (c : U) : Set S := {b | R a b ∧ R' b c}

omit [PartialOrder T] [PartialOrder S] [PartialOrder U] [Finite S] in
/-- Membership in the composite fiber unfolds to the two relations at the intermediate element. -/
@[simp] lemma mem_compFiber {a : T} {c : U} {b : S} : b ∈ compFiber R R' a c ↔
    R a b ∧ R' b c := Iff.rfl

namespace IsBordism

/-- For composable bordisms with a finite middle 1-truss, any element between two members
of the composite fiber in frame order also belongs to the fiber. -/
lemma mem_compFiber_of_toFrame_le_of_toFrame_le (h : t.IsBordism s R)
    (h' : s.IsBordism u R') {a : T} {c : U} {b b' b'' : S} (h₁ : b ∈ compFiber R R' a c)
    (h₂ : b'' ∈ compFiber R R' a c) (hb : s.toFrame b ≤ s.toFrame b')
    (hb' : s.toFrame b' ≤ s.toFrame b'') : b' ∈ compFiber R R' a c :=
  mem_compFiber.2
    ⟨h.rel_of_toFrame_le_of_toFrame_le_right (mem_compFiber.1 h₁).1 (mem_compFiber.1 h₂).1 hb hb',
      h'.rel_of_toFrame_le_of_toFrame_le_left
        (mem_compFiber.1 h₁).2 (mem_compFiber.1 h₂).2 hb hb'⟩

/-- The singular function of a composite of bordisms is the composite of their singular
functions. -/
lemma singFun_comp (h : t.IsBordism s R) (h' : s.IsBordism u R') :
    (h.comp h').singFun = h'.singFun ∘ h.singFun :=
  funext fun a => Subtype.ext ((h.comp h').eq_singFun_of_rel (h'.singFun _).property
    ⟨_, h.rel_singFun a, h'.rel_singFun _⟩).symm

/-- The regular function of a composite of bordisms is the composite of their regular functions,
in the opposite order. -/
lemma regFun_comp (h : t.IsBordism s R) (h' : s.IsBordism u R') :
    (h.comp h').regFun = h.regFun ∘ h'.regFun :=
  funext fun c => Subtype.ext ((h.comp h').eq_regFun_of_rel (h.regFun _).property
    ⟨_, h.rel_regFun _, h'.rel_regFun c⟩).symm

end IsBordism

end OneTruss

end TauCeti

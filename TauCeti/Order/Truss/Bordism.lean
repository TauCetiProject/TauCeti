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
between finite nonempty 1-trusses every monotone map of points that respects endpoints occurs.

* `OneTruss.IsBordism.singMap`: the function `sing_R : sing T → sing S` of a bordism `R`. It is
  monotone for the frame orders and sends a singular endpoint of `T` to the endpoint of `S` on the
  same side (`OneTruss.IsBordism.isSingMap`).
* `OneTruss.IsBordism.rel_iff_singRel`: `R a b` holds exactly when `b` lies in the frame interval
  cut out by the values of `sing_R` at the singular elements on either side of `a`.
* `OneTruss.bordismEquivSingMap`: **singular determination**, the bijection `R ↦ sing_R`
  between bordisms from `T` to `S` and maps `sing T → sing S` with these two properties.
* `OneTruss.IsBordism.dim_le`, `OneTruss.IsBordism.exists_rel_right`,
  `OneTruss.IsBordism.exists_rel_left`, `OneTruss.IsBordism.rel_endMin`,
  `OneTruss.IsBordism.rel_endMax`: a bordism does not increase the dimension, relates every element
  on either side to some element on the other, and relates endpoints on the same side.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Definitions 2.30, 2.38 and 2.40, Lemmas 2.49–2.51 and Corollary 2.52.
-/

public section

namespace TauCeti

namespace OneTruss

universe u v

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

/-- A map `sing T → sing S` is a *singular map* if it is monotone for the frame orders and sends a
singular endpoint of `T` to the endpoint of `S` on the same side. For finite nonempty `T` and `S`
these are the singular functions of bordisms (`OneTruss.bordismEquivSingMap`). -/
structure IsSingMap (t : OneTruss T) (s : OneTruss S) (f : t.sing → s.sing) : Prop where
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

/-- A bordism of finite 1-trusses relates singular elements only to singular elements. -/
lemma mem_sing_of_rel [Finite T] [Finite S] (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b)
    (ha : a ∈ t.sing) : b ∈ s.sing := by
  by_contra hb
  rw [notMem_sing_iff] at hb
  obtain ⟨a₀, ⟨ha₀, -⟩, -⟩ := h.existsUnique_reg b hb
  obtain ⟨b₀, ⟨hb₀, -⟩, -⟩ := h.existsUnique_sing a ha
  obtain ⟨a', ha'⟩ := t.exists_lt_of_mem_sing ha (t.ne_of_mem_sing_of_mem_reg ha ha₀)
  obtain ⟨b', hb'⟩ := s.exists_gt_of_mem_reg hb (s.ne_of_mem_sing_of_mem_reg hb₀ hb).symm
  exact h.not_rectangle ha'.ne' hb'.ne hab (h.mono le_rfl hab hb'.le) (h.mono ha'.le hab le_rfl)
    (h.mono ha'.le hab hb'.le)

/-- A bordism of finite 1-trusses does not increase the dimension. -/
lemma dim_le [Finite T] [Finite S] (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b) :
    s.dim b ≤ t.dim a := by
  by_cases ha : a ∈ t.sing
  · rw [mem_sing_iff.1 (h.mem_sing_of_rel hab ha)]
    exact Fin.zero_le _
  · rw [mem_reg_iff.1 (notMem_sing_iff.1 ha)]
    exact Fin.le_last _

/-- The **singular function** `sing_R : sing T → sing S` of a bordism `R` from `T` to `S`: it
sends a singular element of `T` to the singular element of `S` to which it is related. -/
noncomputable def singMap (h : t.IsBordism s R) (a : t.sing) : s.sing :=
  ⟨(h.existsUnique_sing a a.property).choose, (h.existsUnique_sing a a.property).choose_spec.1.1⟩

/-- A singular element is related to its value under the singular function. -/
lemma rel_singMap (h : t.IsBordism s R) (a : t.sing) : R a (h.singMap a) :=
  (h.existsUnique_sing a a.property).choose_spec.1.2

/-- A singular element is related only to its value under the singular function. -/
lemma rel_iff_eq_singMap [Finite T] [Finite S] (h : t.IsBordism s R) {a : t.sing} {b : S} :
    R a b ↔ b = h.singMap a :=
  ⟨fun hab => (h.existsUnique_sing a a.property).unique ⟨h.mem_sing_of_rel hab a.property, hab⟩
    ⟨(h.singMap a).property, h.rel_singMap a⟩, fun hb => hb ▸ h.rel_singMap a⟩

variable [Finite T] [Finite S]

/-- Related elements lie in the interval given by the singular function. -/
private lemma singRel_of_rel (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b) :
    t.singRel s h.singMap a b := by
  refine fun c => ⟨fun hca => ?_, fun hac => ?_⟩
  · rcases hca.eq_or_lt with hca | hca
    · obtain rfl := t.toFrame.injective hca
      rw [h.rel_iff_eq_singMap.1 hab]
    · exact le_of_not_gt fun hb => h.bimono hca hb ⟨h.rel_singMap c, hab⟩
  · rcases hac.eq_or_lt with hac | hac
    · obtain rfl := t.toFrame.injective hac
      rw [h.rel_iff_eq_singMap.1 hab]
    · exact le_of_not_gt fun hb => h.bimono hac hb ⟨hab, h.rel_singMap c⟩

/-- A regular element of the target is related to every element of the source whose interval
contains it. -/
private lemma rel_of_singRel_of_mem_reg (h : t.IsBordism s R) {a : T} {b : S} (hb : b ∈ s.reg)
    (hab : t.singRel s h.singMap a b) : R a b := by
  obtain ⟨a₀, ⟨-, hab₀⟩, -⟩ := h.existsUnique_reg b hb
  exact eq_of_singRel_of_mem_reg hb (h.singRel_of_rel hab₀) hab ▸ hab₀

/-- A bordism of finite 1-trusses is recovered from its singular function: `a` is related to `b`
exactly when `b` lies in the frame interval from the values of the singular function at the singular
elements `c ≼ a` to its values at the singular elements `c ≽ a`. -/
theorem rel_iff_singRel (h : t.IsBordism s R) {a : T} {b : S} :
    R a b ↔ t.singRel s h.singMap a b := by
  refine ⟨h.singRel_of_rel, fun hab => ?_⟩
  by_cases ha : a ∈ t.sing
  · exact h.rel_iff_eq_singMap.2 (s.toFrame.injective
      (((hab ⟨a, ha⟩).2 le_rfl).antisymm ((hab ⟨a, ha⟩).1 le_rfl)))
  rw [notMem_sing_iff] at ha
  by_cases hb : b ∈ s.sing
  swap
  · exact h.rel_of_singRel_of_mem_reg (notMem_sing_iff.1 hb) hab
  by_cases hc : ∃ c, (h.singMap c : S) = b
  · -- `b` is the value at the singular neighbour `d` of `a` on the side of `c`
    obtain ⟨c, rfl⟩ := hc
    suffices ∃ d : t.sing, a < d ∧ (h.singMap c : S) = h.singMap d by
      obtain ⟨d, had, hcd⟩ := this
      exact h.mono had.le (hcd ▸ h.rel_singMap d) le_rfl
    rcases lt_or_gt_of_ne (t.toFrame.injective.ne (t.ne_of_mem_sing_of_mem_reg c.property ha))
      with hca | hac
    · obtain ⟨d, hcd, hd⟩ := exists_le_covBy_of_lt hca
      obtain ⟨d, rfl⟩ := t.toFrame.surjective d
      have had := t.lt_iff_covBy.2 ⟨Or.inr hd, mem_reg_iff.1 ha⟩
      exact ⟨⟨d, t.mem_sing_of_lt had⟩, had, s.toFrame.injective
        (((h.singRel_of_rel (h.rel_singMap ⟨d, _⟩) c).1 hcd).antisymm ((hab ⟨d, _⟩).1 hd.le))⟩
    · obtain ⟨d, hd, hdc⟩ := exists_covBy_le_of_lt hac
      obtain ⟨d, rfl⟩ := t.toFrame.surjective d
      have had := t.lt_iff_covBy.2 ⟨Or.inl hd, mem_reg_iff.1 ha⟩
      exact ⟨⟨d, t.mem_sing_of_lt had⟩, had, s.toFrame.injective
        (((hab ⟨d, _⟩).2 hd.le).antisymm ((h.singRel_of_rel (h.rel_singMap ⟨d, _⟩) c).2 hdc))⟩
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
      obtain ⟨a₁, b₁, h₁⟩ := h.nonempty
      obtain rfl := hS b₁
      by_cases haa : a₁ = a
      · exact haa ▸ h₁
      rcases lt_or_gt_of_ne (t.toFrame.injective.ne haa) with hlt | hlt <;>
        obtain ⟨c, -, -⟩ := t.exists_sing_between hlt <;>
        exact (hc c (hS _).symm).elim

/-- The singular function of a bordism of finite 1-trusses is monotone for the frame orders and
sends singular endpoints to the endpoints on the same side. -/
theorem isSingMap (h : t.IsBordism s R) : t.IsSingMap s h.singMap where
  mono a b hab := (h.singRel_of_rel (h.rel_singMap b) a).1 hab
  isMin a ha := by
    -- otherwise the regular element just before the value at `a` comes from an element after `a`
    by_contra hmin
    obtain ⟨b, hb⟩ := not_isMin_iff.1 hmin
    obtain ⟨b, -, hb⟩ := exists_le_covBy_of_lt hb
    obtain ⟨b, rfl⟩ := s.toFrame.surjective b
    obtain ⟨a₀, ⟨ha₀, hab₀⟩, -⟩ := h.existsUnique_reg b
      (s.mem_reg_of_mem_sing_of_covBy (h.singMap a).property (Or.inr hb))
    refine h.bimono (lt_of_le_of_ne (ha.isBot _) (t.toFrame.injective.ne
      (t.ne_of_mem_sing_of_mem_reg a.property ha₀))) hb.lt ⟨h.rel_singMap a, hab₀⟩
  isMax a ha := by
    by_contra hmax
    obtain ⟨b, hb⟩ := not_isMax_iff.1 hmax
    obtain ⟨b, hb, -⟩ := exists_covBy_le_of_lt hb
    obtain ⟨b, rfl⟩ := s.toFrame.surjective b
    obtain ⟨a₀, ⟨ha₀, hab₀⟩, -⟩ := h.existsUnique_reg b
      (s.mem_reg_of_mem_sing_of_covBy (h.singMap a).property (Or.inl hb))
    refine h.bimono (lt_of_le_of_ne (ha.isTop _) (t.toFrame.injective.ne
      (t.ne_of_mem_sing_of_mem_reg a.property ha₀).symm)) hb.lt ⟨hab₀, h.rel_singMap a⟩

omit [Finite S] in
/-- Every element of the source of a bordism of finite 1-trusses is related to some element. -/
lemma exists_rel_right (h : t.IsBordism s R) (a : T) : ∃ b, R a b := by
  by_cases ha : a ∈ t.sing
  · exact ⟨_, h.rel_singMap ⟨a, ha⟩⟩
  obtain ⟨a₁, b₁, h₁⟩ := h.nonempty
  by_cases haa : a = a₁
  · exact ⟨b₁, haa ▸ h₁⟩
  obtain ⟨c, hc⟩ := t.exists_gt_of_mem_reg (notMem_sing_iff.1 ha) haa
  exact ⟨_, h.mono hc.le (h.rel_singMap ⟨c, t.mem_sing_of_lt hc⟩) le_rfl⟩

omit [Finite T] in
/-- Every element of the target of a bordism of finite 1-trusses is related to some element. -/
lemma exists_rel_left (h : t.IsBordism s R) (b : S) : ∃ a, R a b := by
  by_cases hb : b ∈ s.reg
  · exact (h.existsUnique_reg b hb).exists.imp fun _ => And.right
  obtain ⟨a₁, b₁, h₁⟩ := h.nonempty
  by_cases hbb : b = b₁
  · exact ⟨a₁, hbb ▸ h₁⟩
  obtain ⟨c, hc⟩ := s.exists_lt_of_mem_sing (notMem_reg_iff.1 hb) hbb
  exact (h.existsUnique_reg c (s.mem_reg_of_lt hc)).exists.imp fun _ h' => h.mono le_rfl h'.2 hc.le

section Endpoints

variable {T : Type u} {S : Type v} [PartialOrder T] [PartialOrder S] [Fintype T] [Fintype S]
  [Nonempty T] [Nonempty S] {t : OneTruss T} {s : OneTruss S} {R : T → S → Prop}

/-- A bordism of finite 1-trusses relates the frame-minimum to the frame-minimum. -/
lemma rel_endMin (h : t.IsBordism s R) : R t.endMin s.endMin := by
  refine h.rel_iff_singRel.2 fun c => ⟨fun hc => ?_, fun _ => s.toFrame_endMin_le _⟩
  exact (h.isSingMap.isMin c ((t.isMin_toFrame_iff.2 rfl).mono hc)).isBot _

/-- A bordism of finite 1-trusses relates the frame-maximum to the frame-maximum. -/
lemma rel_endMax (h : t.IsBordism s R) : R t.endMax s.endMax := by
  refine h.rel_iff_singRel.2 fun c => ⟨fun _ => s.le_toFrame_endMax _, fun hc => ?_⟩
  exact (h.isSingMap.isMax c ((t.isMax_toFrame_iff.2 rfl).mono hc)).isTop _

end Endpoints

end IsBordism

/-! ### Singular determination -/

namespace IsSingMap

/-- For a singular map `f`, the relation `singRel` is on singular elements the graph of `f`. -/
lemma singRel_iff_eq (hf : t.IsSingMap s f) {a : t.sing} {b : S} : t.singRel s f a b ↔ b = f a := by
  refine ⟨fun h => s.toFrame.injective (((h a).2 le_rfl).antisymm ((h a).1 le_rfl)), ?_⟩
  rintro rfl c
  exact ⟨fun h => hf.mono h, fun h => hf.mono h⟩

variable [Finite T] [Nonempty T]

/-- A regular element of the target lies in the interval of some regular element. -/
private lemma exists_reg_singRel (hf : t.IsSingMap s f) {b : S} (hb : b ∈ s.reg) :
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
    obtain ⟨x, hx⟩ := not_isMin_iff.1 fun h => ((hf.isMin ⟨a, ha⟩ h).isBot _).not_gt hba
    obtain ⟨y, -, hy⟩ := exists_le_covBy_of_lt hx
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

/-- For `T` finite and nonempty and `S` nonempty, every singular map occurs: the relation `singRel`
of a map of singular elements that is monotone for the frame orders and respects singular endpoints
is a bordism. -/
theorem isBordism (hf : t.IsSingMap s f) : t.IsBordism s (t.singRel s f) where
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

/-- The singular function of the bordism of a singular map `f` is `f`. -/
@[simp]
lemma singMap_isBordism (hf : t.IsSingMap s f) : hf.isBordism.singMap = f :=
  funext fun a => Subtype.ext (hf.singRel_iff_eq.1 (hf.isBordism.rel_singMap a))

end IsSingMap

/-- **Singular determination.** Bordisms from `T` to `S`, for finite nonempty 1-trusses, correspond
to the maps `sing T → sing S` that are monotone for the frame orders and send singular endpoints to
the endpoints on the same side, through the singular function of a bordism. -/
noncomputable def bordismEquivSingMap (t : OneTruss T) (s : OneTruss S) [Finite T] [Finite S]
    [Nonempty T] [Nonempty S] :
    {R : T → S → Prop // t.IsBordism s R} ≃ {f : t.sing → s.sing // t.IsSingMap s f} where
  toFun R := ⟨R.property.singMap, R.property.isSingMap⟩
  invFun f := ⟨t.singRel s f, f.property.isBordism⟩
  left_inv R := Subtype.ext <| funext₂ fun _ _ => propext R.property.rel_iff_singRel.symm
  right_inv f := Subtype.ext f.property.singMap_isBordism

section Equiv

variable [Finite T] [Finite S] [Nonempty T] [Nonempty S]

@[simp]
lemma coe_bordismEquivSingMap_apply (R : {R : T → S → Prop // t.IsBordism s R}) :
    (t.bordismEquivSingMap s R : t.sing → s.sing) = R.property.singMap :=
  (rfl)

@[simp]
lemma coe_bordismEquivSingMap_symm_apply (f : {f : t.sing → s.sing // t.IsSingMap s f}) :
    ((t.bordismEquivSingMap s).symm f : T → S → Prop) = t.singRel s f :=
  (rfl)

end Equiv

end OneTruss

end TauCeti

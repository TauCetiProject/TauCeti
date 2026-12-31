/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.Bordism
import Mathlib.Data.Fintype.Lattice
import Mathlib.Order.Atoms.Finite

/-!
# Regular determination of bordisms

A bordism of finite 1-trusses is determined by its action on open intervals, dually to singular
determination. The *regular function* `reg^R : reg S → reg T` of a bordism `R` from `T` to `S` is
monotone for the frame orders and sends a regular endpoint of `S` to the endpoint of `T` on the
same side. Conversely, between finite nonempty 1-trusses, every such map of regular elements is
the regular function of a unique bordism.

* `OneTruss.IsRegFun`: a map `reg S → reg T` that is monotone for the frame orders and respects
  regular endpoints.
* `OneTruss.IsBordism.isRegFun`: the regular function of a bordism from a finite 1-truss is a
  regular function.
* `OneTruss.IsBordism.rel_iff_regRel`: `R a b` holds exactly when `a` lies in the frame interval
  cut out by the values of `reg^R` at the regular elements on either side of `b`.
* `OneTruss.bordismEquivRegFun`: **regular determination**, the bijection `R ↦ reg^R` between
  bordisms from `T` to `S`, for finite nonempty 1-trusses, and maps `reg S → reg T` with these
  two properties.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Lemma 2.51.
-/

public section

namespace TauCeti

namespace OneTruss

universe u v

variable {T : Type u} {S : Type v} [PartialOrder T] [PartialOrder S]

/-- For 1-trusses `t` on `T` and `s` on `S`, a function `g : reg S → reg T` is a *regular function*
if it is monotone for the frame orders and sends a regular endpoint of `S` to the endpoint of `T`
on the same side. For finite nonempty `T` and `S` these are the functions `reg^R` of bordisms `R`
from `T` to `S` (`OneTruss.bordismEquivRegFun`). -/
structure IsRegFun (t : OneTruss T) (s : OneTruss S) (g : s.reg → t.reg) : Prop where
  /-- The map `g` preserves the frame order: if a regular element `a` of `S` precedes or equals a
  regular element `b` of `S`, then `g a` precedes or equals `g b` in `T`. -/
  mono : ∀ ⦃a b : s.reg⦄, s.toFrame a ≤ s.toFrame b → t.toFrame (g a) ≤ t.toFrame (g b)
  /-- If a regular element of `S` is the minimum of the frame order, its image under `g` is the
  minimum of the frame order of `T`. -/
  isMin : ∀ b : s.reg, IsMin (s.toFrame b) → IsMin (t.toFrame (g b))
  /-- If a regular element of `S` is the maximum of the frame order, its image under `g` is the
  maximum of the frame order of `T`. -/
  isMax : ∀ b : s.reg, IsMax (s.toFrame b) → IsMax (t.toFrame (g b))

/-- The relation determined by a map `g : reg S → reg T` between the regular elements of 1-trusses
`s` on `S` and `t` on `T`: `a ∈ T` is related to `b ∈ S` when `a` lies in the frame interval from
the values of `g` at the regular elements `c ≼ b` to its values at the regular elements `c ≽ b`.
For a regular function `g`, with `S` finite and nonempty and `T` nonempty, this is the bordism
whose regular function is `g`. -/
def regRel (t : OneTruss T) (s : OneTruss S) (g : s.reg → t.reg) (a : T) (b : S) : Prop :=
  ∀ c : s.reg, (s.toFrame b ≤ s.toFrame c → t.toFrame a ≤ t.toFrame (g c)) ∧
    (s.toFrame c ≤ s.toFrame b → t.toFrame (g c) ≤ t.toFrame a)

variable {t : OneTruss T} {s : OneTruss S} {R : T → S → Prop} {g : s.reg → t.reg}

/-- Unfolding lemma for `regRel`: an element `a` of `T` is related to an element `b` of `S` by the
relation determined by `g : reg S → reg T` exactly when `a` lies after every value `g c` with
`c ≼ b` and before every value `g c` with `b ≼ c` in the frame order, equality being allowed. -/
lemma regRel_iff {a : T} {b : S} :
    t.regRel s g a b ↔
      ∀ c : s.reg, (s.toFrame b ≤ s.toFrame c → t.toFrame a ≤ t.toFrame (g c)) ∧
        (s.toFrame c ≤ s.toFrame b → t.toFrame (g c) ≤ t.toFrame a) :=
  -- Both sides are identical by the definition of `regRel`.
  Iff.rfl

/-- A singular element `a` lies in the interval of at most one element: a regular element between
two such elements would come from `a`. -/
private lemma eq_of_regRel_of_mem_sing [Finite S] {a : T} {b b' : S} (ha : a ∈ t.sing)
    (h : t.regRel s g a b) (h' : t.regRel s g a b') : b = b' := by
  by_contra hne
  wlog hlt : s.toFrame b < s.toFrame b' generalizing b b'
  · exact this h' h (Ne.symm hne) ((s.toFrame.injective.ne hne).lt_or_gt.resolve_left hlt)
  obtain ⟨c, hbc, hcb⟩ := s.exists_reg_between hlt
  exact t.ne_of_mem_sing_of_mem_reg ha (g c).property
    (t.toFrame.injective (((h c).1 hbc).antisymm ((h' c).2 hcb)))

/-! ### The regular function of a bordism -/

namespace IsBordism

variable [Finite S]

/-- Related elements lie in the interval given by the regular function. -/
private lemma regRel_of_rel (h : t.IsBordism s R) {a : T} {b : S} (hab : R a b) :
    t.regRel s h.regFun a b := by
  refine fun c => ⟨fun hbc => ?_, fun hcb => ?_⟩
  · rcases hbc.eq_or_lt with hbc | hbc
    · obtain rfl := s.toFrame.injective hbc
      rw [h.rel_iff_eq_regFun.1 hab]
    · exact le_of_not_gt fun ha => h.bimono ha hbc ⟨h.rel_regFun c, hab⟩
  · rcases hcb.eq_or_lt with hcb | hcb
    · obtain rfl := s.toFrame.injective hcb
      rw [h.rel_iff_eq_regFun.1 hab]
    · exact le_of_not_gt fun ha => h.bimono ha hcb ⟨hab, h.rel_regFun c⟩

/-- A singular element of the source is related to every element of the target whose interval
contains it. -/
private lemma rel_of_regRel_of_mem_sing (h : t.IsBordism s R) {a : T} {b : S}
    (ha : a ∈ t.sing) (hab : t.regRel s h.regFun a b) : R a b := by
  obtain ⟨b₀, ⟨-, hab₀⟩, -⟩ := h.existsUnique_sing a ha
  exact eq_of_regRel_of_mem_sing ha (h.regRel_of_rel hab₀) hab ▸ hab₀

variable [Finite T]

/-- A bordism `R` between finite 1-trusses `t` on `T` and `s` on `S` is recovered from its regular
function `reg^R`: `R a b` holds exactly when `a` lies in the frame interval from the values of
`reg^R` at the regular elements `c ≼ b` to its values at the regular elements `c ≽ b`. -/
theorem rel_iff_regRel (h : t.IsBordism s R) {a : T} {b : S} :
    R a b ↔ t.regRel s h.regFun a b := by
  refine ⟨h.regRel_of_rel, fun hab => ?_⟩
  by_cases hb : b ∈ s.reg
  · exact h.rel_iff_eq_regFun.2 (t.toFrame.injective
      (((hab ⟨b, hb⟩).1 le_rfl).antisymm ((hab ⟨b, hb⟩).2 le_rfl)))
  rw [notMem_reg_iff] at hb
  by_cases ha : a ∈ t.reg
  swap
  · exact h.rel_of_regRel_of_mem_sing (notMem_reg_iff.1 ha) hab
  by_cases hc : ∃ c, (h.regFun c : T) = a
  · -- `a` is the value at the regular neighbour `d` of `b` on the side of `c`
    obtain ⟨c, rfl⟩ := hc
    suffices ∃ d : s.reg, d < b ∧ (h.regFun c : T) = h.regFun d by
      obtain ⟨d, hdb, hcd⟩ := this
      exact h.mono le_rfl (hcd ▸ h.rel_regFun d) hdb.le
    rcases lt_or_gt_of_ne (s.toFrame.injective.ne (s.ne_of_mem_sing_of_mem_reg hb c.property).symm)
      with hcb | hbc
    · obtain ⟨d, hcd, hd⟩ := exists_le_covBy_of_lt hcb
      obtain ⟨d, rfl⟩ := s.toFrame.surjective d
      have hdreg := s.mem_reg_of_mem_sing_of_covBy hb (Or.inr hd)
      have hdb := s.lt_iff_covBy.2 ⟨Or.inl hd, mem_reg_iff.1 hdreg⟩
      exact ⟨⟨d, hdreg⟩, hdb, t.toFrame.injective
        (((h.regRel_of_rel (h.rel_regFun ⟨d, hdreg⟩) c).2 hcd).antisymm
          ((hab ⟨d, hdreg⟩).2 hd.le))⟩
    · obtain ⟨d, hd, hdc⟩ := exists_covBy_le_of_lt hbc
      obtain ⟨d, rfl⟩ := s.toFrame.surjective d
      have hdreg := s.mem_reg_of_mem_sing_of_covBy hb (Or.inl hd)
      have hdb := s.lt_iff_covBy.2 ⟨Or.inr hd, mem_reg_iff.1 hdreg⟩
      exact ⟨⟨d, hdreg⟩, hdb, t.toFrame.injective
        (((hab ⟨d, hdreg⟩).1 hd.le).antisymm
          ((h.regRel_of_rel (h.rel_regFun ⟨d, hdreg⟩) c).1 hdc))⟩
  · -- otherwise the singular neighbours of `a` are related to `b` too
    push Not at hc
    by_cases hT : ∃ a₀, a ≠ a₀
    · obtain ⟨a₀, ha₀⟩ := hT
      obtain ⟨a', ha'⟩ := t.exists_gt_of_mem_reg ha ha₀
      refine h.mono ha'.le (h.rel_of_regRel_of_mem_sing (t.mem_sing_of_lt ha')
        fun c => ⟨fun hbc => ?_, fun hcb => ?_⟩) le_rfl
      · exact t.toFrame_ge_toFrame_of_lt_or_lt (Or.inl ha') (hc c) ((hab c).1 hbc)
      · exact t.toFrame_le_toFrame_of_lt_or_lt (Or.inl ha') (hc c) ((hab c).2 hcb)
    · push Not at hT
      obtain ⟨a₁, h₁⟩ := h.exists_rel_left b
      obtain rfl := hT a₁
      exact h₁

omit [Finite S] in
/-- For a bordism `R` from a finite 1-truss `t` on `T` to a 1-truss `s` on `S`, the regular function
`reg^R : reg S → reg T` is monotone for the frame orders and sends regular endpoints of `S` to the
endpoints of `T` on the same side. -/
theorem isRegFun (h : t.IsBordism s R) : t.IsRegFun s h.regFun where
  mono a b hab := by
    rcases hab.eq_or_lt with hab | hab
    · obtain rfl := Subtype.ext (s.toFrame.injective hab)
      exact le_rfl
    · exact le_of_not_gt fun ha => h.bimono ha hab ⟨h.rel_regFun b, h.rel_regFun a⟩
  isMin b hb := by
    -- otherwise the singular element just before the value at `b` is related
    -- to an element after `b`
    by_contra hmin
    obtain ⟨a, ha⟩ := exists_covBy_of_wellFoundedGT hmin
    obtain ⟨a, rfl⟩ := t.toFrame.surjective a
    obtain ⟨b₀, ⟨hb₀, hab₀⟩, -⟩ := h.existsUnique_sing a
      (t.mem_sing_of_mem_reg_of_covBy (h.regFun b).property (Or.inr ha))
    refine h.bimono ha.lt (lt_of_le_of_ne (hb.isBot _) (s.toFrame.injective.ne
      (s.ne_of_mem_sing_of_mem_reg hb₀ b.property).symm)) ⟨hab₀, h.rel_regFun b⟩
  isMax b hb := by
    by_contra hmax
    obtain ⟨a, ha⟩ := exists_covBy_of_wellFoundedLT hmax
    obtain ⟨a, rfl⟩ := t.toFrame.surjective a
    obtain ⟨b₀, ⟨hb₀, hab₀⟩, -⟩ := h.existsUnique_sing a
      (t.mem_sing_of_mem_reg_of_covBy (h.regFun b).property (Or.inl ha))
    refine h.bimono ha.lt (lt_of_le_of_ne (hb.isTop _) (s.toFrame.injective.ne
      (s.ne_of_mem_sing_of_mem_reg hb₀ b.property))) ⟨h.rel_regFun b, hab₀⟩

end IsBordism

/-! ### Regular determination -/

namespace IsRegFun

/-- Let `g : reg S → reg T` be monotone for the frame orders and send regular endpoints of `S` to
the endpoints of `T` on the same side. For a regular element `b` of `S` and an element `a` of `T`,
the relation `regRel` determined by `g` relates `a` to `b` exactly when `a = g b`. -/
lemma regRel_iff_eq (hg : t.IsRegFun s g) {a : T} {b : s.reg} : t.regRel s g a b ↔ a = g b := by
  refine ⟨fun h => t.toFrame.injective (((h b).1 le_rfl).antisymm ((h b).2 le_rfl)), ?_⟩
  rintro rfl c
  exact ⟨fun h => hg.mono h, fun h => hg.mono h⟩

variable [Finite S] [Nonempty S]

/-- A singular element of the source lies in the interval of some singular element. -/
private lemma exists_sing_regRel (hg : t.IsRegFun s g) {a : T} (ha : a ∈ t.sing) :
    ∃ b ∈ s.sing, t.regRel s g a b := by
  have hne (c : s.reg) : t.toFrame (g c) ≠ t.toFrame a :=
    t.toFrame.injective.ne (t.ne_of_mem_sing_of_mem_reg ha (g c).property).symm
  -- take the first element `b` after all regular elements whose value is before `a`
  obtain ⟨m, hm⟩ := Finite.exists_max (id : s.Frame → s.Frame)
  let A : Set s.Frame := {x | ∀ c : s.reg, t.toFrame (g c) < t.toFrame a → s.toFrame c < x}
  have hA : m ∈ A := fun c hc => (hm _).lt_of_ne fun (h : s.toFrame c = m) =>
    ((hg.isMax c (h ▸ fun x _ => hm x)).isTop _).not_gt hc
  obtain ⟨b, hbA, hmin⟩ := wellFounded_lt.has_min A ⟨_, hA⟩
  obtain ⟨b, rfl⟩ := s.toFrame.surjective b
  have hb : b ∈ s.sing := by
    by_contra hb
    rw [notMem_sing_iff] at hb
    have hab : t.toFrame a < t.toFrame (g ⟨b, hb⟩) :=
      (hne ⟨b, hb⟩).lt_or_gt.resolve_left fun h => (hbA ⟨b, hb⟩ h).false
    obtain ⟨y, hy⟩ := exists_covBy_of_wellFoundedGT fun h =>
      ((hg.isMin ⟨b, hb⟩ h).isBot _).not_gt hab
    obtain ⟨y, rfl⟩ := s.toFrame.surjective y
    have hysing := s.mem_sing_of_mem_reg_of_covBy hb (Or.inr hy)
    exact hmin _ (fun c hc => (hy.le_of_lt (hbA c hc)).lt_of_ne
      (s.toFrame.injective.ne (s.ne_of_mem_sing_of_mem_reg hysing c.property).symm)) hy.lt
  refine ⟨b, hb, fun c => ⟨fun hbc => ?_, fun hcb => ?_⟩⟩
  · by_contra! hac
    exact (hbA c hac).not_ge hbc
  · by_contra! hca
    have hcb' : s.toFrame c < s.toFrame b :=
      hcb.lt_of_ne (s.toFrame.injective.ne
        (s.ne_of_mem_sing_of_mem_reg hb c.property).symm)
    obtain ⟨y, hy⟩ := exists_covBy_of_wellFoundedGT fun hminb => (hminb.isBot _).not_gt hcb'
    obtain ⟨y, rfl⟩ := s.toFrame.surjective y
    refine hmin _ (fun d hd => ?_) hy.lt
    have hdc : s.toFrame d < s.toFrame c :=
      lt_of_not_ge fun hcd => (hd.trans hca).not_ge (hg.mono hcd)
    exact hdc.trans_le (hy.le_of_lt hcb')

variable [Nonempty T]

/-- For `S` finite and nonempty and `T` nonempty, the relation `regRel` determined by `g` is a
bordism from `T` to `S` whenever `g : reg S → reg T` is monotone for the frame orders and sends
regular endpoints of `S` to the endpoints of `T` on the same side. That the regular function of
this bordism is `g` is `regFun_isBordism`. -/
theorem isBordism (hg : t.IsRegFun s g) : t.IsBordism s (t.regRel s g) where
  nonempty := by
    rcases isEmpty_or_nonempty s.reg with h | ⟨⟨c⟩⟩
    · exact ⟨Classical.arbitrary T, Classical.arbitrary S, fun c => h.elim c⟩
    · exact ⟨g c, c, hg.regRel_iff_eq.2 rfl⟩
  mono a a' b b' ha hab hb c :=
    ⟨fun hb'c => t.toFrame_le_toFrame_of_le_of_mem_reg ha (g c).property
      ((hab c).1 (s.toFrame_le_toFrame_of_le_of_mem_reg hb c.property hb'c)),
    fun hcb' => t.toFrame_ge_toFrame_of_le_of_mem_reg ha (g c).property
      ((hab c).2 (s.toFrame_ge_toFrame_of_le_of_mem_reg hb c.property hcb'))⟩
  existsUnique_sing a ha := by
    obtain ⟨b, hb, hab⟩ := hg.exists_sing_regRel ha
    exact ⟨b, ⟨hb, hab⟩, fun _ h' => eq_of_regRel_of_mem_sing ha h'.2 hab⟩
  existsUnique_reg b hb :=
    ⟨g ⟨b, hb⟩, ⟨(g _).property, (hg.regRel_iff_eq (b := ⟨b, hb⟩)).2 rfl⟩,
      fun _ h' => (hg.regRel_iff_eq (b := ⟨b, hb⟩)).1 h'.2⟩
  bimono a a' b b' ha hb := by
    rintro ⟨h₁, h₂⟩
    obtain ⟨c, hbc, hcb⟩ := s.exists_reg_between hb
    exact (((h₂ c).1 hbc).trans ((h₁ c).2 hcb)).not_gt ha

/-- Let `S` be finite and nonempty and `T` nonempty, and let `g : reg S → reg T` be monotone for
the frame orders and send regular endpoints of `S` to the endpoints of `T` on the same side. The
regular function of the bordism `regRel` determined by `g` is `g`. With this lemma the bordisms
constructed from regular functions are known to have the prescribed regular function. -/
@[simp]
lemma regFun_isBordism (hg : t.IsRegFun s g) : hg.isBordism.regFun = g :=
  funext fun b => Subtype.ext (hg.regRel_iff_eq.1 (hg.isBordism.rel_regFun b))

end IsRegFun

/-- **Regular determination.** Bordisms from `T` to `S`, for finite nonempty 1-trusses, correspond
to the maps `reg S → reg T` that are monotone for the frame orders and send regular endpoints to
the endpoints on the same side, through the regular function of a bordism. -/
noncomputable def bordismEquivRegFun (t : OneTruss T) (s : OneTruss S) [Finite T] [Finite S]
    [Nonempty T] [Nonempty S] :
    {R : T → S → Prop // t.IsBordism s R} ≃ {g : s.reg → t.reg // t.IsRegFun s g} where
  toFun R := ⟨R.property.regFun, R.property.isRegFun⟩
  invFun g := ⟨t.regRel s g, g.property.isBordism⟩
  left_inv R := Subtype.ext <| funext₂ fun _ _ => propext R.property.rel_iff_regRel.symm
  right_inv g := Subtype.ext g.property.regFun_isBordism

section Equiv

variable [Finite T] [Finite S] [Nonempty T] [Nonempty S]

/-- For finite nonempty 1-trusses `t` on `T` and `s` on `S`, regular determination sends a bordism
`R` from `T` to `S` to its regular function `reg^R : reg S → reg T`. -/
@[simp]
lemma coe_bordismEquivRegFun_apply (R : {R : T → S → Prop // t.IsBordism s R}) :
    (t.bordismEquivRegFun s R : s.reg → t.reg) = R.property.regFun :=
  -- The forward map of `bordismEquivRegFun` is defined to be the regular function.
  (rfl)

/-- For finite nonempty 1-trusses `t` on `T` and `s` on `S`, the inverse of regular determination
sends a map `g : reg S → reg T`, monotone for the frame orders and sending regular endpoints to
the endpoints on the same side, to the bordism `regRel` determined by `g`. -/
@[simp]
lemma coe_bordismEquivRegFun_symm_apply (g : {g : s.reg → t.reg // t.IsRegFun s g}) :
    ((t.bordismEquivRegFun s).symm g : T → S → Prop) = t.regRel s g :=
  -- The inverse map of `bordismEquivRegFun` is defined to be `regRel`.
  (rfl)

end Equiv

end OneTruss

end TauCeti

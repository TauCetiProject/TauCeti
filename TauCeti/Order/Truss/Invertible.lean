/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.TBord
public import Mathlib.CategoryTheory.Skeletal

/-!
# Invertible bordisms of 1-trusses

An isomorphism `φ` of 1-trusses determines the relation `φ a ⊴ b`. For a nonempty source this
relation is a bordism. For arbitrary 1-trusses these are exactly the invertible bordisms, and an
invertible bordism determines a unique isomorphism. Consequently `TBord` is skeletal: isomorphic
objects are equal, and the only automorphism of an object is the identity.

* `OneTruss.Iso.rel`: the relation `φ a ⊴ b` of an isomorphism `φ`.
* `OneTruss.Iso.isBordism_rel`: for a nonempty source this relation is a bordism.
* `OneTruss.IsBordism.IsInvertible`: a bordism with a two-sided inverse for relational
  composition. For a nonempty source the bordism of an isomorphism is invertible, with inverse the
  relation of `φ⁻¹` (`OneTruss.Iso.isInvertible_isBordism_rel`).
* `OneTruss.IsBordism.isInvertible_iff_exists_iso_rel`: a bordism is
  invertible if and only if it is the relation of an isomorphism.
  `OneTruss.IsBordism.existsUnique_iso_rel_of_isInvertible`: that isomorphism is unique.
  `OneTruss.IsBordism.eq_of_isInvertible`: if the source is finite there is at most one
  invertible bordism.
* `TBord.skeletal`: isomorphic objects of `TBord` are equal, and
  `TBord.eq_id_of_isIso`: an automorphism of `TBord` is the identity.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Remark 2.47.
-/

public section

namespace TauCeti

open CategoryTheory Relation

namespace OneTruss

universe u v w

variable {T : Type u} {S : Type v} [PartialOrder T] [PartialOrder S]
variable {t : OneTruss T} {s : OneTruss S}

/-! ### The bordism of an isomorphism -/

namespace Iso

variable {U : Type w} [PartialOrder U] {r : OneTruss U}

/-- The relation of an isomorphism `φ : T → S` of 1-trusses: an element `a` of `T` is related
to an element `b` of `S` when `φ a ⊴ b` in the face order of `S`, that is, `φ a` equals `b`,
or `φ a` is a regular element (open interval) and `b` is a singular element (point) in its
closure. For nonempty `T` this is the bordism induced by `φ` (`OneTruss.Iso.isBordism_rel`). -/
def rel (f : t.Iso s) (a : T) (b : S) : Prop :=
  f a ≤ b

/-- The relation of an isomorphism `φ` relates `a` to `b` exactly when `φ a ⊴ b` in the
face order of the target. -/
@[simp]
lemma rel_iff (f : t.Iso s) {a : T} {b : S} : f.rel a b ↔ f a ≤ b :=
  -- The relation is defined by this inequality.
  Iff.rfl

/-- The relation of the identity isomorphism is the face order. -/
@[simp]
lemma rel_refl (t : OneTruss T) : (Iso.refl t).rel = (· ≤ ·) :=
  funext₂ fun a _ => propext <| by rw [rel_iff, refl_apply]

/-- For isomorphisms `f : T → S` and `g : S → U` of 1-trusses, the relational composite of
the relation of `f` and the relation of `g` is the relation of the composite isomorphism
`f.trans g`. -/
@[simp]
lemma rel_comp_rel (f : t.Iso s) (g : s.Iso r) : Comp f.rel g.rel = (f.trans g).rel :=
  funext₂ fun a c => propext <| by
    rw [rel_iff, trans_apply]
    constructor
    · rintro ⟨b, hab, hbc⟩
      rw [rel_iff] at hab hbc
      exact ((OrderIso.le_iff_le g.toOrderIso).2 hab).trans hbc
    · intro hac
      exact ⟨f a, (rel_iff f).2 le_rfl, (rel_iff g).2 hac⟩

/-- **The bordism of an isomorphism.** If the source `T` is nonempty, the relation
`φ a ⊴ b` of an isomorphism `φ : T → S` of 1-trusses is a bordism. -/
theorem isBordism_rel [Nonempty T] (f : t.Iso s) : t.IsBordism s f.rel where
  nonempty := ⟨Classical.arbitrary T, f (Classical.arbitrary T), (rel_iff f).2 le_rfl⟩
  mono _ _ _ _ ha hab hb := by
    rw [rel_iff] at hab ⊢
    exact ((OrderIso.le_iff_le f.toOrderIso).2 ha).trans (hab.trans hb)
  existsUnique_sing a ha := by
    have : Nonempty S := ⟨f a⟩
    simpa only [rel_iff] using
      s.isBordism_le.existsUnique_sing (f a) ((f.apply_mem_sing_iff).2 ha)
  existsUnique_reg b hb := by
    have : Nonempty S := ⟨b⟩
    refine (f.toOrderIso.toEquiv.existsUnique_congr ?_).2
      (s.isBordism_le.existsUnique_reg b hb)
    intro a
    simp
  bimono a a' b b' ha hb := by
    -- Transport the bimonotonicity of the identity bordism of `S` along `f`.
    have : Nonempty S := ⟨b⟩
    rw [rel_iff, rel_iff]
    apply s.isBordism_le.bimono (a := f a) (a' := f a') _ hb
    rw [← f.toFrameIso_apply, ← f.toFrameIso_apply]
    exact f.toFrameIso.strictMono ha

/-- If the source is nonempty, the singular function `sing_R : sing T → sing S` of the bordism
`R` of an isomorphism `φ : T → S` is the restriction of `φ` to singular elements. -/
@[simp]
lemma singFun_isBordism_rel [Nonempty T] (f : t.Iso s) :
    f.isBordism_rel.singFun = fun a => ⟨f a, (f.apply_mem_sing_iff).2 a.property⟩ :=
  funext fun a => Subtype.ext
    (f.isBordism_rel.eq_singFun_of_rel ((f.apply_mem_sing_iff).2 a.property)
      ((rel_iff f).2 le_rfl)).symm

/-- If the source is nonempty, the regular function `reg^R : reg S → reg T` of the bordism `R`
of an isomorphism `φ : T → S` sends each regular element `b` of `S` to `φ⁻¹ b`. -/
@[simp]
lemma regFun_isBordism_rel [Nonempty T] (f : t.Iso s) :
    f.isBordism_rel.regFun = fun b => ⟨f.symm b, (f.symm.apply_mem_reg_iff).2 b.property⟩ :=
  funext fun b => Subtype.ext
    (f.isBordism_rel.eq_regFun_of_rel ((f.symm.apply_mem_reg_iff).2 b.property)
      ((rel_iff f).2 (f.apply_symm_apply b).le)).symm

end Iso

/-! ### Invertible bordisms -/

namespace IsBordism

variable {R : T → S → Prop}

/-- A bordism is **invertible** if there is a bordism in the opposite direction such that
both relational composites are identity bordisms. For a bordism `R` from `T` to `S` and an
inverse `R'` from `S` to `T`, `R' ∘ R` is the face order of `T` and `R ∘ R'` is the face order
of `S`. For coordinate 1-trusses this means that the corresponding morphism of `TBord` is an
isomorphism. -/
def IsInvertible (_h : t.IsBordism s R) : Prop :=
  ∃ (R' : S → T → Prop) (_h' : s.IsBordism t R'),
    Comp R R' = (· ≤ ·) ∧ Comp R' R = (· ≤ ·)

/-- A bordism `R` from `T` to `S` is invertible exactly when some bordism `R'` from `S` to `T`
satisfies that the relational composites `R' ∘ R` and `R ∘ R'` are the face orders of `T` and of
`S`, respectively. -/
lemma isInvertible_iff (h : t.IsBordism s R) :
    h.IsInvertible ↔ ∃ (R' : S → T → Prop) (_h' : s.IsBordism t R'),
      Comp R R' = (· ≤ ·) ∧ Comp R' R = (· ≤ ·) :=
  -- Unfolds the definition of `IsInvertible`.
  Iff.rfl

/-- The identity bordism of a nonempty 1-truss is invertible: it is its own inverse. -/
lemma isInvertible_isBordism_le [Nonempty T] (t : OneTruss T) :
    t.isBordism_le.IsInvertible :=
  (isInvertible_iff _).2
    ⟨(· ≤ ·), t.isBordism_le, t.isBordism_le.le_comp, t.isBordism_le.le_comp⟩

/-- The composite of two invertible bordisms is invertible, with inverse the composite of their
inverses in the reverse order. -/
lemma IsInvertible.comp {U : Type w} [PartialOrder U] {u : OneTruss U}
    {R₂ : S → U → Prop} [Finite S] {h : t.IsBordism s R} {hR₂ : s.IsBordism u R₂}
    (hi : h.IsInvertible) (hi₂ : hR₂.IsInvertible) : (h.comp hR₂).IsInvertible := by
  obtain ⟨A, hA, h₁, h₂⟩ := (isInvertible_iff h).1 hi
  obtain ⟨B, hB, h₃, h₄⟩ := (isInvertible_iff hR₂).1 hi₂
  refine (isInvertible_iff _).2 ⟨Comp B A, hB.comp hA, ?_, ?_⟩
  · calc
      Comp (Comp R R₂) (Comp B A) = Comp R (Comp (Comp R₂ B) A) := by
        simp only [Relation.comp_assoc]
      _ = (· ≤ ·) := by rw [h₃, hA.le_comp, h₁]
  · calc
      Comp (Comp B A) (Comp R R₂) = Comp B (Comp (Comp A R) R₂) := by
        simp only [Relation.comp_assoc]
      _ = (· ≤ ·) := by rw [h₂, hR₂.le_comp, h₄]

end IsBordism

/-- If the source is nonempty, the bordism of an isomorphism is invertible, with inverse the
bordism of the inverse isomorphism. -/
lemma Iso.isInvertible_isBordism_rel [Nonempty T] (f : t.Iso s) :
    f.isBordism_rel.IsInvertible :=
  have : Nonempty S := ⟨f (Classical.arbitrary T)⟩
  (IsBordism.isInvertible_iff _).2 ⟨f.symm.rel, f.symm.isBordism_rel,
    by rw [Iso.rel_comp_rel, Iso.self_trans_symm, Iso.rel_refl],
    by rw [Iso.rel_comp_rel, Iso.symm_trans_self, Iso.rel_refl]⟩

/-! ### Classification of invertible bordisms -/

namespace IsBordism

variable {R : T → S → Prop}

/-- Two elements of the same dimension that are comparable in the face order are equal. -/
private lemma eq_of_le_of_dim_eq {a b : T} (hab : a ≤ b) (hd : t.dim a = t.dim b) : a = b :=
  hab.eq_or_lt.resolve_right fun hlt => by
    obtain ⟨h₁, h₀⟩ := t.dim_of_lt hlt
    rw [h₁, h₀] at hd
    exact absurd hd (by decide)

/-- Mutually inverse bordisms send each element to an element of the same dimension, which the
inverse bordism sends back. -/
private lemma exists_dim_eq_of_comp {R' : S → T → Prop} (h : t.IsBordism s R)
    (h' : s.IsBordism t R') (hc : Comp R R' = (· ≤ ·)) (a : T) :
    ∃ b : S, R a b ∧ R' b a ∧ s.dim b = t.dim a := by
  by_cases ha : a ∈ t.sing
  · let b := h.singFun ⟨a, ha⟩
    let c := h'.singFun b
    have hab : R a b := h.rel_singFun ⟨a, ha⟩
    have hbc : R' b c := h'.rel_singFun _
    have hac : a ≤ (c : T) := by
      have : Comp R R' a c := ⟨b, hab, hbc⟩
      rwa [hc] at this
    have heq : a = c :=
      eq_of_le_of_dim_eq (t := t) hac ((mem_sing_iff.1 ha).trans (mem_sing_iff.1 c.property).symm)
    exact ⟨b, hab, heq ▸ hbc, (mem_sing_iff.1 b.property).trans (mem_sing_iff.1 ha).symm⟩
  · rw [notMem_sing_iff] at ha
    let b := h'.regFun ⟨a, ha⟩
    let c := h.regFun b
    have hba : R' b a := h'.rel_regFun _
    have hcb : R c b := h.rel_regFun _
    have hca : (c : T) ≤ a := by
      have : Comp R R' c a := ⟨b, hcb, hba⟩
      rwa [hc] at this
    have heq : (c : T) = a :=
      eq_of_le_of_dim_eq (t := t) hca ((mem_reg_iff.1 c.property).trans (mem_reg_iff.1 ha).symm)
    exact ⟨b, heq ▸ hcb, hba, (mem_reg_iff.1 b.property).trans (mem_reg_iff.1 ha).symm⟩

end IsBordism

namespace IsBordism

variable {R : T → S → Prop}

/-- An invertible bordism of arbitrary 1-trusses is the relation of an isomorphism of
1-trusses. -/
theorem exists_iso_rel_of_isInvertible (h : t.IsBordism s R) (hinv : h.IsInvertible) :
    ∃ f : t.Iso s, R = f.rel := by
  obtain ⟨R', h', hc, hc'⟩ := (isInvertible_iff h).1 hinv
  choose F hF hF' hFd using exists_dim_eq_of_comp h h' hc
  choose G hG hG' hGd using exists_dim_eq_of_comp h' h hc'
  have hR (a : T) (b : S) : R a b ↔ F a ≤ b := by
    refine ⟨fun hab => ?_, fun hab => h.mono le_rfl (hF a) hab⟩
    have : Comp R' R (F a) b := ⟨a, hF' a, hab⟩
    rwa [hc'] at this
  have hR' (b : S) (a : T) : R' b a ↔ G b ≤ a := by
    refine ⟨fun hba => ?_, fun hba => h'.mono le_rfl (hG b) hba⟩
    have : Comp R R' (G b) a := ⟨b, hG' b, hba⟩
    rwa [hc] at this
  have hGF (a : T) : G (F a) = a :=
    eq_of_le_of_dim_eq (t := t) ((hR' _ _).1 (hF' a)) ((hGd _).trans (hFd a))
  have hFG (b : S) : F (G b) = b :=
    eq_of_le_of_dim_eq (t := s) ((hR _ _).1 (hG' b)) ((hFd _).trans (hGd b))
  let e : T ≃ S := ⟨F, G, hGF, hFG⟩
  have hframe (a a' : T) (haa : t.toFrame a < t.toFrame a') :
      s.toFrame (F a) < s.toFrame (F a') := by
    rcases lt_trichotomy (s.toFrame (F a)) (s.toFrame (F a')) with hl | he | hr
    · exact hl
    · exact (haa.ne (congrArg t.toFrame (e.injective (s.toFrame.injective he)))).elim
    · exact (h.bimono haa hr ⟨hF a, hF a'⟩).elim
  let φ : t.Iso s := Iso.ofFrame e (fun a a' => by
        change t.toFrame a ≤ t.toFrame a' ↔ s.toFrame (F a) ≤ s.toFrame (F a')
        constructor
        · intro haa
          rcases haa.eq_or_lt with he | hl
          · rw [t.toFrame.injective he]
          · exact (hframe a a' hl).le
        · intro haa
          by_contra hn
          exact (hframe a' a (lt_of_not_ge hn)).not_ge haa
      ) hFd
  exact ⟨φ, funext₂ fun a b => propext <| (hR a b).trans <| by
    rw [Iso.rel_iff]
    simp only [φ, Iso.ofFrame_apply]
    rfl⟩

/-- An invertible bordism is the relation of a unique isomorphism. -/
theorem existsUnique_iso_rel_of_isInvertible (h : t.IsBordism s R)
    (hinv : h.IsInvertible) : ∃! f : t.Iso s, R = f.rel := by
  obtain ⟨f, rfl⟩ := h.exists_iso_rel_of_isInvertible hinv
  refine ⟨f, rfl, fun g hg => Iso.ext fun a => le_antisymm ?_ ?_⟩
  · rw [← Iso.rel_iff g, ← hg, Iso.rel_iff]
  · rw [← Iso.rel_iff f, hg, Iso.rel_iff]

/-- A bordism is invertible if and only if it is the relation of an isomorphism of
1-trusses. -/
theorem isInvertible_iff_exists_iso_rel (h : t.IsBordism s R) :
    h.IsInvertible ↔ ∃ f : t.Iso s, R = f.rel :=
  ⟨h.exists_iso_rel_of_isInvertible, fun ⟨f, hf⟩ => by
    subst hf
    have : Nonempty T := ⟨h.nonempty.choose⟩
    exact f.isInvertible_isBordism_rel⟩

/-- An invertible bordism has a bijective singular function
`sing_R : sing T → sing S`. -/
theorem singFun_bijective_of_isInvertible (h : t.IsBordism s R)
    (hinv : h.IsInvertible) : Function.Bijective h.singFun := by
  obtain ⟨f, rfl⟩ := h.exists_iso_rel_of_isInvertible hinv
  have : Nonempty T := ⟨h.nonempty.choose⟩
  rw [Iso.singFun_isBordism_rel]
  exact Function.bijective_iff_has_inverse.2
    ⟨fun b => ⟨f.symm b, f.symm.apply_mem_sing_iff.2 b.property⟩,
      fun a => Subtype.ext (f.symm_apply_apply a),
      fun b => Subtype.ext (f.apply_symm_apply b)⟩

/-- An invertible bordism has a bijective regular function
`reg^R : reg S → reg T`. -/
theorem regFun_bijective_of_isInvertible (h : t.IsBordism s R)
    (hinv : h.IsInvertible) : Function.Bijective h.regFun := by
  obtain ⟨f, rfl⟩ := h.exists_iso_rel_of_isInvertible hinv
  have : Nonempty T := ⟨h.nonempty.choose⟩
  rw [Iso.regFun_isBordism_rel]
  exact Function.bijective_iff_has_inverse.2
    ⟨fun a => ⟨f a, f.apply_mem_reg_iff.2 a.property⟩,
      fun b => Subtype.ext (f.apply_symm_apply b),
      fun a => Subtype.ext (f.symm_apply_apply a)⟩

/-- If the source is finite, there is at most one invertible bordism between two 1-trusses. -/
theorem eq_of_isInvertible [Finite T] {R' : T → S → Prop} (h : t.IsBordism s R)
    (h' : t.IsBordism s R') (hinv : h.IsInvertible) (hinv' : h'.IsInvertible) : R = R' := by
  obtain ⟨f, rfl⟩ := h.exists_iso_rel_of_isInvertible hinv
  obtain ⟨g, rfl⟩ := h'.exists_iso_rel_of_isInvertible hinv'
  rw [Subsingleton.elim f g]

end IsBordism

end OneTruss

/-! ### `TBord` is skeletal -/

namespace TBord

variable {X Y : TBord}

/-- A morphism of `TBord` is an isomorphism if and only if its underlying bordism is
invertible, that is, has a two-sided inverse bordism for relational composition. -/
lemma isIso_iff_isInvertible (f : X ⟶ Y) : IsIso f ↔ f.isBordism.IsInvertible := by
  rw [OneTruss.IsBordism.isInvertible_iff]
  constructor
  · intro _
    refine ⟨(inv f).rel, (inv f).isBordism, ?_, ?_⟩
    · rw [← comp_rel, ← id_rel, IsIso.hom_inv_id]
    · rw [← comp_rel, ← id_rel, IsIso.inv_hom_id]
  · rintro ⟨R', h', hc, hc'⟩
    exact ⟨⟨⟨R', h'⟩, hom_ext ((comp_rel f ⟨R', h'⟩).trans (hc.trans (id_rel X).symm)),
      hom_ext ((comp_rel ⟨R', h'⟩ f).trans (hc'.trans (id_rel Y).symm))⟩⟩

/-- An isomorphism of `TBord` is the bordism of an isomorphism of the underlying 1-trusses. -/
lemma exists_iso_rel_of_isIso (f : X ⟶ Y) [IsIso f] :
    ∃ φ : X.truss.Iso Y.truss, f.rel = φ.rel := by
  exact f.isBordism.exists_iso_rel_of_isInvertible ((isIso_iff_isInvertible f).1 ‹_›)

/-- **`TBord` is skeletal.** Any two isomorphic objects of `TBord`, the category of nonempty
coordinate 1-trusses and bordisms, are equal. -/
theorem skeletal : Skeletal TBord := by
  rintro X Y ⟨e⟩
  obtain ⟨φ, _⟩ := exists_iso_rel_of_isIso e.hom
  have := (OneTruss.nonempty_iso_coord_coord_iff (n := X.card) (d := X.dim)).1 ⟨φ⟩
  exact TBord.ext this.1 this.2

/-- The only automorphism of an object of `TBord` is the identity. -/
lemma eq_id_of_isIso (f : X ⟶ X) [IsIso f] : f = 𝟙 X := by
  obtain ⟨φ, hφ⟩ := exists_iso_rel_of_isIso f
  have hrefl : φ = OneTruss.Iso.refl X.truss := Subsingleton.elim _ _
  rw [hrefl] at hφ
  exact hom_ext ((hφ.trans (OneTruss.Iso.rel_refl X.truss)).trans (id_rel X).symm)

end TBord

end TauCeti

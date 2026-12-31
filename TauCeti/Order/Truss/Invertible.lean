/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.TBord
public import Mathlib.CategoryTheory.Skeletal
import Mathlib.Data.Set.Card

/-!
# Invertible bordisms of 1-trusses

An isomorphism `φ` of 1-trusses determines the relation `φ a ⊴ b`. For a nonempty source this
relation is a bordism. Between finite 1-trusses these are exactly the invertible bordisms, and an
invertible bordism determines a unique isomorphism. Consequently `TBord` is skeletal: isomorphic
objects are equal, and the only automorphism of an object is the identity.

* `OneTruss.Iso.rel`: the relation `φ a ⊴ b` of an isomorphism `φ`.
* `OneTruss.Iso.isBordism_rel`: for a nonempty source this relation is a bordism.
* `OneTruss.IsBordism.IsInvertible`: a bordism with a two-sided inverse for relational
  composition. For a nonempty source the bordism of an isomorphism is invertible, with inverse the
  relation of `φ⁻¹` (`OneTruss.IsBordism.isInvertible_rel`).
* `OneTruss.IsBordism.isInvertible_iff_exists_iso_rel`: a bordism of finite 1-trusses is
  invertible if and only if it is the relation of an isomorphism.
  `OneTruss.IsBordism.existsUnique_iso_rel_of_isInvertible`: that isomorphism is unique.
  `OneTruss.IsBordism.eq_of_isInvertible`: between two finite 1-trusses there is at most one
  invertible bordism.
* `TBord.skeletal`: isomorphic objects of `TBord` are equal, and
  `TBord.eq_id_of_isIso`: an isomorphism of `TBord` is an identity.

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
to an element `b` of `S` when `φ a ⊴ b` in the face order of `S`, that is, `φ a` is a face of
`b` or equal to it. For nonempty `T` this is the bordism induced by `φ`
(`OneTruss.Iso.isBordism_rel`). -/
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
lemma rel_trans (f : t.Iso s) (g : s.Iso r) : Comp f.rel g.rel = (f.trans g).rel :=
  funext₂ fun a c => propext <| by
    rw [rel_iff, trans_apply]
    constructor
    · rintro ⟨b, hab, hbc⟩
      rw [rel_iff] at hab hbc
      exact ((OrderIso.le_iff_le g.toOrderIso).2 hab).trans hbc
    · intro hac
      exact ⟨f a, (rel_iff f).2 le_rfl, (rel_iff g).2 hac⟩

/-- The relation of an isomorphism composed with the relation of its inverse is the face order of
the source. -/
lemma rel_comp_rel_symm (f : t.Iso s) : Comp f.rel f.symm.rel = (· ≤ ·) := by
  rw [rel_trans, self_trans_symm, rel_refl]

/-- The relation of the inverse of an isomorphism composed with the relation of the isomorphism
is the face order of the target. -/
lemma rel_symm_comp_rel (f : t.Iso s) : Comp f.symm.rel f.rel = (· ≤ ·) := by
  rw [rel_trans, symm_trans_self, rel_refl]

/-- **The bordism of an isomorphism.** If the source `T` is nonempty, the relation
`φ a ⊴ b` of an isomorphism `φ : T → S` of 1-trusses is a bordism. -/
theorem isBordism_rel [Nonempty T] (f : t.Iso s) : t.IsBordism s f.rel where
  nonempty := ⟨Classical.arbitrary T, f (Classical.arbitrary T), (rel_iff f).2 le_rfl⟩
  mono _ _ _ _ ha hab hb := by
    rw [rel_iff] at hab ⊢
    exact ((OrderIso.le_iff_le f.toOrderIso).2 ha).trans (hab.trans hb)
  existsUnique_sing a ha := by
    refine ⟨f a, ⟨(f.apply_mem_sing_iff).2 ha, (rel_iff f).2 le_rfl⟩, ?_⟩
    rintro b ⟨_, hab⟩
    rw [rel_iff] at hab
    exact (hab.eq_or_lt.resolve_right fun hlt =>
      notMem_reg_iff.2 ((f.apply_mem_sing_iff).2 ha) (s.mem_reg_of_lt hlt)).symm
  existsUnique_reg b hb := by
    refine ⟨f.symm b, ⟨(f.symm.apply_mem_reg_iff).2 hb, ?_⟩, ?_⟩
    · rw [rel_iff, f.apply_symm_apply]
    · rintro a ⟨_, hab⟩
      rw [rel_iff] at hab
      refine f.toOrderIso.injective ?_
      exact (hab.eq_or_lt.resolve_right fun hlt =>
        notMem_sing_iff.2 hb (s.mem_sing_of_lt hlt)).trans (f.apply_symm_apply b).symm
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

/-- If the source is nonempty, the bordism of an isomorphism is invertible, with inverse the
bordism of the inverse isomorphism. -/
lemma isInvertible_rel [Nonempty T] (f : t.Iso s) :
    f.isBordism_rel.IsInvertible :=
  have : Nonempty S := ⟨f (Classical.arbitrary T)⟩
  (isInvertible_iff _).2 ⟨f.symm.rel, f.symm.isBordism_rel, f.rel_comp_rel_symm,
    f.rel_symm_comp_rel⟩


/-- If a composite of bordisms is the identity, the singular functions compose to the identity. -/
private lemma singFun_comp_eq_id [Finite S] {R' : S → T → Prop} (h : t.IsBordism s R)
    (h' : s.IsBordism t R')
    (hc : Comp R R' = (· ≤ ·)) [Nonempty T] :
    h'.singFun ∘ h.singFun = id := by
  refine funext fun a => Subtype.ext ?_
  have hcomp := h.singFun_comp h'
  have hval : ((h.comp h').singFun a : T) = a := by
    have hle : (a : T) ≤ (h.comp h').singFun a := by
      simp [hc]
    exact (hle.eq_or_lt.resolve_right fun hlt =>
      notMem_reg_iff.2 a.property (t.mem_reg_of_lt hlt)).symm
  simpa [hcomp] using hval

/-- If a composite of bordisms is the identity of the source, the regular functions compose to
the identity. -/
private lemma regFun_comp_eq_id {R' : S → T → Prop} (h : t.IsBordism s R)
    (h' : s.IsBordism t R')
    (hc : Comp R' R = (· ≤ ·)) [Finite T] :
    h'.regFun ∘ h.regFun = id := by
  refine funext fun b => Subtype.ext ?_
  have hcomp := h'.regFun_comp h
  have hle : ((h'.comp h).regFun b : S) ≤ b := by
    simpa [hc] using (h'.comp h).rel_regFun b
  have hval : ((h'.comp h).regFun b : S) = b :=
    hle.eq_or_lt.resolve_right fun hlt =>
      notMem_sing_iff.2 b.property (s.mem_sing_of_lt hlt)
  simpa [hcomp] using hval

/-- An invertible bordism of finite 1-trusses has bijective singular function
`sing_R : sing T → sing S` and bijective regular function `reg^R : reg S → reg T`. -/
theorem bijective_singFun_regFun_of_isInvertible [Finite T] [Finite S] (h : t.IsBordism s R)
    (hinv : h.IsInvertible) :
    Function.Bijective h.singFun ∧ Function.Bijective h.regFun := by
  obtain ⟨a, b, -⟩ := h.nonempty
  have : Nonempty T := ⟨a⟩
  have : Nonempty S := ⟨b⟩
  obtain ⟨R', h', hc, hc'⟩ := (isInvertible_iff h).1 hinv
  refine ⟨Function.bijective_iff_has_inverse.2 ⟨h'.singFun,
      fun a => congrFun (h.singFun_comp_eq_id h' hc) a,
      fun b => congrFun (h'.singFun_comp_eq_id h hc') b⟩,
    Function.bijective_iff_has_inverse.2 ⟨h'.regFun,
      fun b => congrFun (h.regFun_comp_eq_id h' hc') b,
      fun a => congrFun (h'.regFun_comp_eq_id h hc) a⟩⟩

end IsBordism

/-! ### Classification of invertible bordisms -/

section Finite

variable [Finite T] [Finite S]
variable {R : T → S → Prop}

omit [Finite S] in
/-- If `T` is finite, two bijections `sing T → sing S` that are monotone for the frame orders
are equal. -/
private lemma eq_of_monotone_bijective_sing {f g : t.sing → s.sing}
    (hf : ∀ ⦃a b : t.sing⦄,
      t.toFrame a ≤ t.toFrame b → s.toFrame (f a) ≤ s.toFrame (f b))
    (hg : ∀ ⦃a b : t.sing⦄,
      t.toFrame a ≤ t.toFrame b → s.toFrame (g a) ≤ s.toFrame (g b))
    (fbij : Function.Bijective f) (gbij : Function.Bijective g) : f = g := by
  classical
  let := Fintype.ofFinite (α := t.Frame)
  let α := {x : t.Frame // t.toFrame.symm x ∈ t.sing}
  let β := {y : s.Frame // s.toFrame.symm y ∈ s.sing}
  let ofα (x : α) : t.sing := ⟨t.toFrame.symm x, x.property⟩
  let ofβ (y : β) : s.sing := ⟨s.toFrame.symm y, y.property⟩
  let toα (a : t.sing) : α := ⟨t.toFrame a, by simp [t.toFrame.symm_apply_apply]⟩
  let toβ (b : s.sing) : β := ⟨s.toFrame b, by simp [s.toFrame.symm_apply_apply]⟩
  let f' : α → β := fun x => toβ (f (ofα x))
  let g' : α → β := fun x => toβ (g (ofα x))
  have ofα_toα (a : t.sing) : ofα (toα a) = a :=
    Subtype.ext (t.toFrame.symm_apply_apply a)
  have ofβ_toβ (b : s.sing) : ofβ (toβ b) = b :=
    Subtype.ext (s.toFrame.symm_apply_apply b)
  have hf_mono : Monotone f' := fun a b hab =>
    hf (by simpa [ofα, t.toFrame.apply_symm_apply] using hab)
  have hg_mono : Monotone g' := fun a b hab =>
    hg (by simpa [ofα, t.toFrame.apply_symm_apply] using hab)
  have hf_inj : Function.Injective f' := fun a b hab =>
    Subtype.ext <| t.toFrame.symm.injective <| Subtype.ext_iff.1 <| fbij.1 <|
      Subtype.ext <| s.toFrame.injective <| Subtype.ext_iff.1 hab
  have hg_inj : Function.Injective g' := fun a b hab =>
    Subtype.ext <| t.toFrame.symm.injective <| Subtype.ext_iff.1 <| gbij.1 <|
      Subtype.ext <| s.toFrame.injective <| Subtype.ext_iff.1 hab
  have hf_surj : Function.Surjective f' := fun y => by
    obtain ⟨a, ha⟩ := fbij.2 (ofβ y)
    refine ⟨toα a, ?_⟩
    simp only [f', ofα_toα, ha]
    exact Subtype.ext (s.toFrame.apply_symm_apply y)
  have hg_surj : Function.Surjective g' := fun y => by
    obtain ⟨a, ha⟩ := gbij.2 (ofβ y)
    refine ⟨toα a, ?_⟩
    simp only [g', ofα_toα, ha]
    exact Subtype.ext (s.toFrame.apply_symm_apply y)
  let ef : α ≃o β :=
    (hf_mono.strictMono_of_injective hf_inj).orderIsoOfSurjective _ hf_surj
  let eg : α ≃o β :=
    (hg_mono.strictMono_of_injective hg_inj).orderIsoOfSurjective _ hg_surj
  have heq : ef = eg := Subsingleton.elim _ _
  refine funext fun a => Subtype.ext ?_
  have hfa : f' (toα a) = g' (toα a) := congrArg (fun e : α ≃o β => e (toα a)) heq
  have hf_eq : f a = ofβ (f' (toα a)) := by
    simp only [f', ofα_toα, ofβ_toβ]
  have hg_eq : g a = ofβ (g' (toα a)) := by
    simp only [g', ofα_toα, ofβ_toβ]
  exact congrArg Subtype.val (hf_eq.trans ((congrArg ofβ hfa).trans hg_eq.symm))

/-- Two finite 1-trusses connected by an invertible bordism have the same number of elements. -/
private lemma card_eq_of_isInvertible (h : t.IsBordism s R) (hinv : h.IsInvertible) :
    Nat.card T = Nat.card S := by
  obtain ⟨hsing, hreg⟩ := h.bijective_singFun_regFun_of_isInvertible hinv
  classical
  have hsT : Nat.card t.sing = Nat.card s.sing :=
    Nat.card_congr (Equiv.ofBijective _ hsing)
  have hrT : Nat.card t.reg = Nat.card s.reg :=
    (Nat.card_congr (Equiv.ofBijective _ hreg)).symm
  have hsumT : Nat.card T = Nat.card t.sing + Nat.card t.reg := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← t.compl_sing,
      Set.ncard_add_ncard_compl]
  have hsumS : Nat.card S = Nat.card s.sing + Nat.card s.reg := by
    rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← s.compl_sing,
      Set.ncard_add_ncard_compl]
  rw [hsumT, hsumS, hsT, hrT]

/-- An invertible bordism of finite 1-trusses is the relation of an isomorphism of
1-trusses. -/
theorem IsBordism.exists_iso_rel_of_isInvertible (h : t.IsBordism s R) (hinv : h.IsInvertible) :
    ∃ f : t.Iso s, R = f.rel := by
  obtain ⟨a, b, -⟩ := h.nonempty
  have : Nonempty T := ⟨a⟩
  have : Nonempty S := ⟨b⟩
  let := Fintype.ofFinite (α := T)
  let := Fintype.ofFinite (α := S)
  obtain ⟨hsing, _⟩ := h.bijective_singFun_regFun_of_isInvertible hinv
  have hcards : Nat.card T = Nat.card S := card_eq_of_isInvertible h hinv
  obtain ⟨R', h', _, _⟩ := (IsBordism.isInvertible_iff h).1 hinv
  have hdim : t.dim t.endMin = s.dim s.endMin :=
    le_antisymm (h'.dim_le h'.rel_endMin) (h.dim_le h.rel_endMin)
  let φ : t.Iso s :=
    t.isoCoord.trans <| by
      have hcardF : Fintype.card T = Fintype.card S := by
        rwa [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card]
      have hs : s.Iso (coord (Fintype.card T) (t.dim t.endMin)) := by
        rw [hcardF, hdim]
        exact s.isoCoord
      exact hs.symm
  refine ⟨φ, ?_⟩
  have hsingφ : h.singFun = φ.isBordism_rel.singFun := by
    refine eq_of_monotone_bijective_sing (fun _ _ hab => h.isSingFun.mono hab) ?_ hsing ?_
    · intro a b hab
      simpa [Iso.singFun_isBordism_rel] using φ.toFrame_apply_le_toFrame_apply_iff.2 hab
    · refine Function.bijective_iff_has_inverse.2
        ⟨fun b => ⟨φ.symm b, (φ.symm.apply_mem_sing_iff).2 b.property⟩, ?_, ?_⟩
      · intro a; ext; simp
      · intro b; ext; simp
  have hφ : t.IsBordism s φ.rel := φ.isBordism_rel
  refine funext₂ fun a b => propext ?_
  rw [h.rel_iff_singRel, hsingφ, ← hφ.rel_iff_singRel]

/-- An invertible bordism of finite 1-trusses is the relation of a unique isomorphism. -/
theorem IsBordism.existsUnique_iso_rel_of_isInvertible (h : t.IsBordism s R)
    (hinv : h.IsInvertible) : ∃! f : t.Iso s, R = f.rel := by
  obtain ⟨f, hf⟩ := h.exists_iso_rel_of_isInvertible hinv
  exact ⟨f, hf, fun g _ => Subsingleton.elim _ _⟩

/-- A bordism of finite 1-trusses is invertible if and only if it is the relation of an
isomorphism of 1-trusses. -/
theorem IsBordism.isInvertible_iff_exists_iso_rel (h : t.IsBordism s R) :
    h.IsInvertible ↔ ∃ f : t.Iso s, R = f.rel :=
  ⟨h.exists_iso_rel_of_isInvertible, fun ⟨f, hf⟩ => by
    subst hf
    have : Nonempty T := ⟨h.nonempty.choose⟩
    exact IsBordism.isInvertible_rel f⟩

/-- Between two finite 1-trusses there is at most one invertible bordism. -/
theorem IsBordism.eq_of_isInvertible {R' : T → S → Prop} (h : t.IsBordism s R)
    (h' : t.IsBordism s R') (hinv : h.IsInvertible) (hinv' : h'.IsInvertible) : R = R' := by
  obtain ⟨f, rfl⟩ := h.exists_iso_rel_of_isInvertible hinv
  obtain ⟨g, rfl⟩ := h'.exists_iso_rel_of_isInvertible hinv'
  rw [Subsingleton.elim f g]

end Finite

end OneTruss

/-! ### `TBord` is skeletal -/

namespace TBord

variable {X Y : TBord}

/-- The morphism of `TBord` given by an isomorphism `φ` of the coordinate 1-trusses underlying
`X` and `Y`: it relates `a` to `b` when `φ a ⊴ b`. -/
noncomputable def Hom.ofIso (f : X.truss.Iso Y.truss) : X ⟶ Y :=
  ⟨f.rel, f.isBordism_rel⟩

/-- The underlying relation of the morphism of `TBord` induced by an isomorphism `φ` of 1-trusses is the relation `φ a ⊴ b`. -/
/-- The underlying relation of the morphism of `TBord` induced by an isomorphism `φ` of 1-trusses
is the relation `φ a ⊴ b`. -/|
lemma Hom.ofIso_rel (f : X.truss.Iso Y.truss) : (Hom.ofIso f).rel = f.rel :=
  -- The morphism is defined to carry this relation.
  (rfl)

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

/-- Isomorphic objects of `TBord` are equal: coordinate 1-trusses are unique representatives. -/
lemma eq_of_isomorphic (h : IsIsomorphic X Y) : X = Y := by
  obtain ⟨e⟩ := h
  obtain ⟨φ, _⟩ := exists_iso_rel_of_isIso e.hom
  have := (OneTruss.nonempty_iso_coord_coord_iff (n := X.card) (d := X.dim)).1 ⟨φ⟩
  exact TBord.ext this.1 this.2

/-- If a morphism `f : X ⟶ Y` of `TBord` is an isomorphism, then `X = Y` and `f` is the
identity morphism of `X`. -/
lemma eq_id_of_isIso (f : X ⟶ Y) [IsIso f] : X = Y ∧ HEq f (𝟙 X) := by
  have hXY := eq_of_isomorphic ⟨asIso f⟩
  subst hXY
  refine ⟨rfl, ?_⟩
  obtain ⟨φ, hφ⟩ := exists_iso_rel_of_isIso f
  have hrefl : φ = OneTruss.Iso.refl X.truss := Subsingleton.elim _ _
  rw [hrefl] at hφ
  exact heq_of_eq (hom_ext (hφ.trans (OneTruss.Iso.rel_refl X.truss)))

/-- **`TBord` is skeletal.** Any two isomorphic objects of `TBord`, the category of nonempty
coordinate 1-trusses and bordisms, are equal. -/
theorem skeletal : Skeletal TBord :=
  fun _ _ h => eq_of_isomorphic h

end TBord

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Truss.SingReg

/-!
# Maps of 1-trusses

A *map of 1-trusses* is a function that is monotone for both the face order and the frame
order. It is *singular* when it sends singular elements to singular elements, *regular* when
it sends regular elements to regular elements, and *balanced* when it is both.

Injectivity is essential for the comparison of these classes: an injective map that is regular or
singular is balanced when the source is finite and nontrivial.
The constant maps `𝕋(3, 1) → 𝕋(1, 1)` and `𝕋(3, 0) → 𝕋(1, 0)` show that injectivity cannot be
dropped. An isomorphism of 1-trusses is a balanced map (`OneTruss.Iso.isBalanced_toHom`).

* `OneTruss.Hom`: maps of 1-trusses, with identity and composition.
* `OneTruss.Hom.IsSingular`, `OneTruss.Hom.IsRegular`, `OneTruss.Hom.IsBalanced`.
* `OneTruss.Hom.IsRegular.isBalanced_of_injective` and
  `OneTruss.Hom.IsSingular.isBalanced_of_injective`.
* `OneTruss.Iso.toHom`, `OneTruss.Iso.isBalanced_toHom`: the map underlying an isomorphism,
  which is balanced.

## References

* C. Dorn and C. L. Douglas, *Framed combinatorial topology*, arXiv:2112.14700, Chapter 2:
  Definitions 2.15–2.16, Remark 2.20, Observation 2.25, Terminology 2.212 and
  Observation 2.213.
-/

public section

namespace TauCeti

namespace OneTruss

universe u v w

variable {T : Type u} {S : Type v} {U : Type w} [PartialOrder T] [PartialOrder S]
  [PartialOrder U]

/-- A **map of 1-trusses**: a function monotone for the face orders and for the frame
orders. -/
structure Hom (t : OneTruss T) (s : OneTruss S) where
  /-- The underlying function of a map of 1-trusses. -/
  toFun : T → S
  /-- A map of 1-trusses is monotone for the face orders. -/
  monotone_face' : Monotone toFun
  /-- A map of 1-trusses is monotone for the frame orders. -/
  toFrame_mono' : ∀ ⦃a b : T⦄,
    t.toFrame a ≤ t.toFrame b → s.toFrame (toFun a) ≤ s.toFrame (toFun b)

namespace Hom

variable {t : OneTruss T} {s : OneTruss S} {r : OneTruss U}

instance : FunLike (t.Hom s) T S where
  coe := toFun
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- The underlying function of a map of 1-trusses `f` between the 1-trusses `t` and `s` is its
coercion to a function. The partial orders on the carriers are the face orders of $t$ and $s$. -/
@[simp]
lemma toFun_eq_coe (f : t.Hom s) : f.toFun = ⇑f :=
  -- The coercion of a map to a function is its underlying function.
  (rfl)

@[simp]
lemma coe_mk (f : T → S) (hf hs) : ⇑(mk f hf hs : t.Hom s) = f :=
  rfl

@[ext]
lemma ext {f g : t.Hom s} (h : ∀ a, f a = g a) : f = g :=
  DFunLike.ext _ _ h

/-- A map of 1-trusses is monotone for the face orders. -/
lemma monotone_face (f : t.Hom s) : Monotone f :=
  f.monotone_face'

/-- A map of 1-trusses is monotone for the frame orders. -/
lemma toFrame_mono (f : t.Hom s) {a b : T} (h : t.toFrame a ≤ t.toFrame b) :
    s.toFrame (f a) ≤ s.toFrame (f b) :=
  f.toFrame_mono' h

/-- The identity map of a 1-truss. -/
def id (t : OneTruss T) : t.Hom t where
  toFun := _root_.id
  monotone_face' := monotone_id
  toFrame_mono' := fun {_ _} h => h

/-- The composite of two maps of 1-trusses. -/
def comp (g : s.Hom r) (f : t.Hom s) : t.Hom r where
  toFun := g ∘ f
  monotone_face' := g.monotone_face.comp f.monotone_face
  toFrame_mono' := fun {_ _} h => g.toFrame_mono (f.toFrame_mono h)

@[simp]
lemma id_apply (a : T) : id t a = a :=
  (rfl)

@[simp]
lemma comp_apply (g : s.Hom r) (f : t.Hom s) (a : T) : g.comp f a = g (f a) :=
  (rfl)

@[simp]
lemma id_comp (f : t.Hom s) : (id s).comp f = f :=
  ext fun _ => rfl

@[simp]
lemma comp_id (f : t.Hom s) : f.comp (id t) = f :=
  ext fun _ => rfl

lemma comp_assoc {V : Type*} [PartialOrder V] {q : OneTruss V} (h : r.Hom q) (g : s.Hom r)
    (f : t.Hom s) : (h.comp g).comp f = h.comp (g.comp f) :=
  ext fun _ => rfl

/-- A map of 1-trusses is **singular** when it sends singular elements to singular elements,
equivalently when it does not increase dimension. -/
def IsSingular (f : t.Hom s) : Prop :=
  ∀ a, s.dim (f a) ≤ t.dim a

/-- A map of 1-trusses is **regular** when it sends regular elements to regular elements,
equivalently when it does not decrease dimension. -/
def IsRegular (f : t.Hom s) : Prop :=
  ∀ a, t.dim a ≤ s.dim (f a)

/-- A map of 1-trusses is **balanced** when it is both singular and regular, equivalently when
it preserves dimension. -/
def IsBalanced (f : t.Hom s) : Prop :=
  f.IsSingular ∧ f.IsRegular

lemma isSingular_iff (f : t.Hom s) : f.IsSingular ↔ ∀ a, s.dim (f a) ≤ t.dim a :=
  Iff.rfl

lemma isRegular_iff (f : t.Hom s) : f.IsRegular ↔ ∀ a, t.dim a ≤ s.dim (f a) :=
  Iff.rfl

lemma isBalanced_iff_isSingular_and_isRegular (f : t.Hom s) :
    f.IsBalanced ↔ f.IsSingular ∧ f.IsRegular :=
  Iff.rfl

lemma isBalanced_iff (f : t.Hom s) : f.IsBalanced ↔ ∀ a, s.dim (f a) = t.dim a := by
  constructor
  · intro ⟨hs, hr⟩ a
    exact le_antisymm (hs a) (hr a)
  · intro h
    exact ⟨fun a => (h a).le, fun a => (h a).ge⟩

lemma IsSingular.apply_mem_sing {f : t.Hom s} (hf : f.IsSingular) {a : T} (ha : a ∈ t.sing) :
    f a ∈ s.sing := by
  rw [mem_sing_iff] at ha ⊢
  exact le_antisymm (ha ▸ hf a) (Fin.zero_le _)

lemma IsRegular.apply_mem_reg {f : t.Hom s} (hf : f.IsRegular) {a : T} (ha : a ∈ t.reg) :
    f a ∈ s.reg := by
  rw [mem_reg_iff] at ha ⊢
  exact le_antisymm (Fin.le_last _) (ha ▸ hf a)

/-- A map is singular exactly when it sends singular elements to singular elements. -/
lemma isSingular_iff_forall_mem_sing (f : t.Hom s) :
    f.IsSingular ↔ ∀ a ∈ t.sing, f a ∈ s.sing := by
  constructor
  · intro hf a ha
    exact hf.apply_mem_sing ha
  · intro hf a
    by_cases ha : a ∈ t.sing
    · have := hf a ha
      rw [mem_sing_iff] at ha this
      simp [ha, this]
    · have ha' : t.dim a = 1 := mem_reg_iff.1 (notMem_sing_iff.1 ha)
      simpa [ha'] using Fin.le_last (s.dim (f a))

/-- A map is regular exactly when it sends regular elements to regular elements. -/
lemma isRegular_iff_forall_mem_reg (f : t.Hom s) :
    f.IsRegular ↔ ∀ a ∈ t.reg, f a ∈ s.reg := by
  constructor
  · intro hf a ha
    exact hf.apply_mem_reg ha
  · intro hf a
    by_cases ha : a ∈ t.reg
    · have := hf a ha
      rw [mem_reg_iff] at ha this
      simp [ha, this]
    · have ha' : t.dim a = 0 := mem_sing_iff.1 (notMem_reg_iff.1 ha)
      simp [ha']

lemma IsBalanced.isSingular {f : t.Hom s} (hf : f.IsBalanced) : f.IsSingular :=
  hf.1

lemma IsBalanced.isRegular {f : t.Hom s} (hf : f.IsBalanced) : f.IsRegular :=
  hf.2

lemma isSingular_id (t : OneTruss T) : (id t).IsSingular :=
  fun _ => le_rfl

lemma isRegular_id (t : OneTruss T) : (id t).IsRegular :=
  fun _ => le_rfl

lemma isBalanced_id (t : OneTruss T) : (id t).IsBalanced :=
  ⟨isSingular_id t, isRegular_id t⟩

lemma IsSingular.comp {f : t.Hom s} {g : s.Hom r} (hg : g.IsSingular) (hf : f.IsSingular) :
    (g.comp f).IsSingular :=
  fun a => (hg (f a)).trans (hf a)

lemma IsRegular.comp {f : t.Hom s} {g : s.Hom r} (hg : g.IsRegular) (hf : f.IsRegular) :
    (g.comp f).IsRegular :=
  fun a => (hf a).trans (hg (f a))

lemma IsBalanced.comp {f : t.Hom s} {g : s.Hom r} (hg : g.IsBalanced) (hf : f.IsBalanced) :
    (g.comp f).IsBalanced :=
  ⟨hg.1.comp hf.1, hg.2.comp hf.2⟩

/-- A constant map of 1-trusses, available because a constant function is monotone for both
orders. -/
def const (t : OneTruss T) (s : OneTruss S) (b : S) : t.Hom s where
  toFun := Function.const T b
  monotone_face' := monotone_const
  toFrame_mono' := fun {_ _} _ => le_rfl

@[simp]
lemma const_apply (t : OneTruss T) (s : OneTruss S) (b : S) (a : T) : const t s b a = b :=
  (rfl)

/-- A constant map out of a nontrivial 1-truss is not injective. -/
lemma not_injective_const [Nontrivial T] (t : OneTruss T) (s : OneTruss S) (b : S) :
    ¬ Function.Injective (const t s b) :=
  Function.not_injective_const

/-- A constant map to a regular element is regular. -/
lemma isRegular_const (t : OneTruss T) {s : OneTruss S} {b : S} (hb : b ∈ s.reg) :
    (const t s b).IsRegular :=
  (isRegular_iff_forall_mem_reg _).2 fun _ _ => by simpa using hb

/-- A constant map to a singular element is singular. -/
lemma isSingular_const (t : OneTruss T) {s : OneTruss S} {b : S} (hb : b ∈ s.sing) :
    (const t s b).IsSingular :=
  (isSingular_iff_forall_mem_sing _).2 fun _ _ => by simpa using hb

end Hom

/-! ### Isomorphisms are balanced maps -/

/-- The map of 1-trusses underlying an isomorphism. -/
def Iso.toHom {t : OneTruss T} {s : OneTruss S} (f : t.Iso s) : t.Hom s where
  toFun := f
  monotone_face' := fun _ _ h => (OrderIsoClass.map_le_map_iff f).2 h
  toFrame_mono' := fun {_ _} h => (Iso.toFrame_apply_le_toFrame_apply_iff f).2 h

@[simp]
lemma Iso.toHom_apply {t : OneTruss T} {s : OneTruss S} (f : t.Iso s) (a : T) : f.toHom a = f a :=
  (rfl)

/-- An isomorphism of 1-trusses is a balanced map. -/
lemma Iso.isBalanced_toHom {t : OneTruss T} {s : OneTruss S} (f : t.Iso s) :
    f.toHom.IsBalanced :=
  (Hom.isBalanced_iff _).2 fun a => f.dim_apply a

@[simp]
lemma Iso.toHom_refl (t : OneTruss T) : (Iso.refl t).toHom = Hom.id t :=
  Hom.ext fun _ => by simp

@[simp]
lemma Iso.toHom_trans {U : Type*} [PartialOrder U] {t : OneTruss T} {s : OneTruss S}
    {r : OneTruss U} (f : t.Iso s) (g : s.Iso r) : (f.trans g).toHom = g.toHom.comp f.toHom :=
  Hom.ext fun _ => by simp

@[simp]
lemma Iso.toHom_symm_comp_toHom {t : OneTruss T} {s : OneTruss S} (f : t.Iso s) :
    f.symm.toHom.comp f.toHom = Hom.id t :=
  Hom.ext fun _ => by simp

/-! ### Injective regular and singular maps -/

section Nontrivial

variable [Finite T] [Nontrivial T]
variable {t : OneTruss T} {s : OneTruss S}

/-- **Injective regular maps out of nontrivial finite 1-trusses are balanced.** -/
theorem Hom.IsRegular.isBalanced_of_injective {f : t.Hom s} (hf : f.IsRegular)
    (hinj : Function.Injective f) : f.IsBalanced := by
  refine ⟨fun a => ?_, hf⟩
  by_cases ha : a ∈ t.reg
  · have hfa := hf.apply_mem_reg ha
    rw [mem_reg_iff] at hfa ha
    simp [hfa, ha]
  · have ha' : a ∈ t.sing := notMem_reg_iff.1 ha
    obtain ⟨_, hne⟩ := exists_ne a
    obtain ⟨b, hba⟩ := t.exists_lt_of_mem_sing ha' hne.symm
    have hle : f b ≤ f a := f.monotone_face hba.le
    have hfa : f a ∈ s.sing := by
      by_contra h
      have hfareg : f a ∈ s.reg := notMem_sing_iff.1 h
      rcases hle.eq_or_lt with heq | hlt
      · exact hinj.ne hba.ne heq
      · exact notMem_reg_iff.2 (s.mem_sing_of_lt hlt) hfareg
    rw [mem_sing_iff] at hfa ha'
    simp [hfa, ha']

/-- **Injective singular maps out of nontrivial finite 1-trusses are balanced.** -/
theorem Hom.IsSingular.isBalanced_of_injective {f : t.Hom s} (hf : f.IsSingular)
    (hinj : Function.Injective f) : f.IsBalanced := by
  refine ⟨hf, fun a => ?_⟩
  by_cases ha : a ∈ t.sing
  · have hfa := hf.apply_mem_sing ha
    rw [mem_sing_iff] at hfa ha
    simp [hfa, ha]
  · have ha' : a ∈ t.reg := notMem_sing_iff.1 ha
    obtain ⟨_, hne⟩ := exists_ne a
    obtain ⟨b, hab⟩ := t.exists_gt_of_mem_reg ha' hne.symm
    have hle : f a ≤ f b := f.monotone_face hab.le
    have hfa : f a ∈ s.reg := by
      by_contra h
      have hfasing : f a ∈ s.sing := notMem_reg_iff.1 h
      rcases hle.eq_or_lt with heq | hlt
      · exact hinj.ne hab.ne heq
      · exact notMem_sing_iff.2 (s.mem_reg_of_lt hlt) hfasing
    rw [mem_reg_iff] at hfa ha'
    simp [hfa, ha']

end Nontrivial

section Finite

variable [Fintype T] [Nonempty T]
variable {t : OneTruss T} {s : OneTruss S}

/-- **Injective regular maps out of open 1-trusses are balanced.** -/
theorem Hom.IsRegular.isBalanced_of_injective_of_isOpen {f : t.Hom s} (hf : f.IsRegular)
    (hinj : Function.Injective f) (ht : t.IsOpen) : f.IsBalanced := by
  rcases subsingleton_or_nontrivial T with hsub | hnt
  · refine ⟨fun a => ?_, hf⟩
    have ha : a ∈ t.reg := (Subsingleton.elim a t.endMin).symm ▸ ht.endMin_mem_reg
    have hfa := hf.apply_mem_reg ha
    rw [mem_reg_iff] at ha hfa
    simp [ha, hfa]
  · have := hnt
    exact hf.isBalanced_of_injective hinj

/-- **Injective singular maps out of closed 1-trusses are balanced.** -/
theorem Hom.IsSingular.isBalanced_of_injective_of_isClosed {f : t.Hom s} (hf : f.IsSingular)
    (hinj : Function.Injective f) (ht : t.IsClosed) : f.IsBalanced := by
  rcases subsingleton_or_nontrivial T with hsub | hnt
  · refine ⟨hf, fun a => ?_⟩
    have ha : a ∈ t.sing := (Subsingleton.elim a t.endMin).symm ▸ ht.endMin_mem_sing
    have hfa := hf.apply_mem_sing ha
    rw [mem_sing_iff] at ha hfa
    simp [ha, hfa]
  · have := hnt
    exact hf.isBalanced_of_injective hinj

end Finite

/-! ### Checks: injectivity cannot be dropped -/

/-- The constant map `𝕋(3, 1) → 𝕋(1, 1)` is regular. -/
lemma isRegular_const_coord_three_one :
    (Hom.const (coord 3 1) (coord 1 1) (coord 1 1).endMin).IsRegular :=
  Hom.isRegular_const _ (mem_reg_iff.2 (coord_one_dim _))

/-- The constant map `𝕋(3, 1) → 𝕋(1, 1)` is not singular: it sends the singular middle element
to a regular element. -/
lemma not_isSingular_const_coord_three_one :
    ¬ (Hom.const (coord 3 1) (coord 1 1) (coord 1 1).endMin).IsSingular := by
  intro h
  let x : Coord 3 1 := Coord.toFin.symm ⟨1, by decide⟩
  have hx : (coord 3 1).dim x = 0 := by
    ext
    simp [x, val_coord_dim]
  have := h x
  simp [hx] at this

/-- The constant map `𝕋(3, 0) → 𝕋(1, 0)` is singular. -/
lemma isSingular_const_coord_three_zero :
    (Hom.const (coord 3 0) (coord 1 0) (coord 1 0).endMin).IsSingular :=
  Hom.isSingular_const _ (mem_sing_iff.2 (coord_one_dim _))

/-- The constant map `𝕋(3, 0) → 𝕋(1, 0)` is not regular: it sends a regular element to a
singular element. -/
lemma not_isRegular_const_coord_three_zero :
    ¬ (Hom.const (coord 3 0) (coord 1 0) (coord 1 0).endMin).IsRegular := by
  intro h
  let x : Coord 3 0 := Coord.toFin.symm ⟨1, by decide⟩
  have hx : (coord 3 0).dim x = 1 := by
    ext
    simp [x, val_coord_dim]
  have := h x
  simp [hx] at this

/-- The constant map `𝕋(3, 1) → 𝕋(1, 1)` is not injective, so injectivity cannot be dropped
from the comparison of regular maps with balanced maps. -/
lemma not_injective_const_coord_three_one :
    ¬ Function.Injective (Hom.const (coord 3 1) (coord 1 1) (coord 1 1).endMin) := by
  have : Nontrivial (Coord 3 1) := (Coord.toFin (n := 3) (d := 1)).symm.injective.nontrivial
  exact Hom.not_injective_const _ _ _

/-- The constant map `𝕋(3, 0) → 𝕋(1, 0)` is not injective, so injectivity cannot be dropped
from the comparison of singular maps with balanced maps. -/
lemma not_injective_const_coord_three_zero :
    ¬ Function.Injective (Hom.const (coord 3 0) (coord 1 0) (coord 1 0).endMin) := by
  have : Nontrivial (Coord 3 0) := (Coord.toFin (n := 3) (d := 0)).symm.injective.nontrivial
  exact Hom.not_injective_const _ _ _

end OneTruss

end TauCeti

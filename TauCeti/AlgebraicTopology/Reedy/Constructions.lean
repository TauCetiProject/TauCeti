/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module
public import TauCeti.AlgebraicTopology.Reedy.Basic
public import Mathlib.CategoryTheory.Products.Basic
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.CategoryTheory.Sigma.Basic
public import Mathlib.CategoryTheory.EssentialImage
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Transport and products of generalized Reedy categories

The degree on a product may be any strictly monotone combination for the componentwise
order. In particular one may iterate binary products with lexicographic degrees or add
natural number degrees. See Riehl, *Inductive presentations of generalized Reedy categories*,
Remark 4.3.
-/

public section

open CategoryTheory MorphismProperty

namespace TauCeti.ReedyData

variable {C : Type*} [Category* C] {W₁ W₂ : MorphismProperty C}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative]
  {α : Type*} [LinearOrder α] [OrderBot α] [SuccOrder α] [WellFoundedLT α]
  (R : ReedyData W₁ W₂ α) {X Y Z : C}

/-- The opposite Reedy category exchanges increasing and decreasing maps. -/
def op : ReedyData W₂.op W₁.op α where
  deg X := R.deg X.unop
  deg_eq_of_iso e := (R.deg_eq_of_iso e.unop).symm
  lt₁ f hf hn := R.lt₂ f.unop hf (mt (isIso_unop_iff f).mp hn)
  lt₂ f hf hn := R.lt₁ f.unop hf (mt (isIso_unop_iff f).mp hn)
  inf_eq := by
    ext X Y f
    change W₂ f.unop ∧ W₁ f.unop ↔ IsIso f
    rw [and_comm, ← isIso_unop_iff]
    exact (inf_iff ..).symm.trans (by rw [R.inf_eq])
  exists_fac f := ⟨(R.mapFactorizationData f.unop).op _ _⟩
  exists_iso f p q := by
    obtain ⟨e, hi, hp⟩ := R.exists_iso _ q.unop p.unop
    exact ⟨e.op, congrArg Quiver.Hom.op hp, congrArg Quiver.Hom.op hi⟩

@[simp]
lemma op_deg (X : Cᵒᵖ) : R.op.deg X = R.deg X.unop := (rfl)

variable {D : Type*} [Category* D]

/-- Pull a Reedy structure back along an equivalence. Essential surjectivity supplies
a representative for each midpoint and full faithfulness lifts the comparison. -/
noncomputable def inverseImage (F : D ⥤ C) [F.IsEquivalence] :
    ReedyData (W₁.inverseImage F) (W₂.inverseImage F) α where
  deg X := R.deg (F.obj X)
  deg_eq_of_iso e := R.deg_eq_of_iso (F.mapIso e)
  lt₁ f hf hn := R.lt₁ (F.map f) hf (fun _ ↦ hn (isIso_of_reflects_iso f F))
  lt₂ f hf hn := R.lt₂ (F.map f) hf (fun _ ↦ hn (isIso_of_reflects_iso f F))
  inf_eq := by
    ext X Y f
    change (W₁ ⊓ W₂) (F.map f) ↔ IsIso f
    rw [R.inf_eq]
    exact ⟨fun _ ↦ isIso_of_reflects_iso f F, fun _ ↦ F.map_isIso f⟩
  exists_fac f := by
    obtain ⟨p⟩ := R.exists_fac (F.map f)
    let e := F.objObjPreimageIso p.Z
    refine ⟨⟨F.objPreimage p.Z, F.preimage (p.i ≫ e.inv), F.preimage (e.hom ≫ p.p),
      F.map_injective (by simp), ?_, ?_⟩⟩
    · change W₁ (F.map _)
      rw [F.map_preimage]
      exact W₁.comp_mem _ _ p.hi (R.prop₁_of_isIso _)
    · change W₂ (F.map _)
      rw [F.map_preimage]
      exact W₂.comp_mem _ _ (R.prop₂_of_isIso _) p.hp
  exists_iso f p q := by
    let image (a : (W₁.inverseImage F).MapFactorizationData (W₂.inverseImage F) f) :
        W₁.MapFactorizationData W₂ (F.map f) :=
      ⟨F.obj a.Z, F.map a.i, F.map a.p, by rw [← F.map_comp, a.fac], a.hi, a.hp⟩
    obtain ⟨e, hi, hp⟩ := R.exists_iso _ (image p) (image q)
    refine ⟨F.preimageIso e, F.map_injective ?_, F.map_injective ?_⟩
    · rw [F.map_comp, F.preimageIso_hom, F.map_preimage]
      exact hi
    · rw [F.map_comp, F.preimageIso_hom, F.map_preimage]
      exact hp

@[simp]
lemma inverseImage_deg (F : D ⥤ C) [F.IsEquivalence] (X : D) :
    (R.inverseImage F).deg X = R.deg (F.obj X) := (rfl)

variable {V₁ V₂ : MorphismProperty D} [V₁.IsMultiplicative] [V₂.IsMultiplicative]
  {β γ : Type*} [LinearOrder β] [OrderBot β] [SuccOrder β] [WellFoundedLT β]
  [LinearOrder γ] [OrderBot γ] [SuccOrder γ] [WellFoundedLT γ] (S : ReedyData V₁ V₂ β)

instance _root_.CategoryTheory.MorphismProperty.prod_isMultiplicative
    (P : MorphismProperty C) (Q : MorphismProperty D)
    [P.IsMultiplicative] [Q.IsMultiplicative] : (P.prod Q).IsMultiplicative where
  comp_mem _ _ hf hg := ⟨P.comp_mem _ _ hf.1 hg.1, Q.comp_mem _ _ hf.2 hg.2⟩

/-- Product with any grading strictly monotone for the pointwise order. -/
def prod (degree : α × β → γ) (strict : StrictMono degree) :
    ReedyData (W₁.prod V₁) (W₂.prod V₂) γ where
  deg X := degree (R.deg X.1, S.deg X.2)
  deg_eq_of_iso e := by
    have h := R.deg_eq_of_iso ((CategoryTheory.Prod.fst C D).mapIso e)
    have k := S.deg_eq_of_iso ((CategoryTheory.Prod.snd C D).mapIso e)
    exact congrArg degree (Prod.ext h k)
  lt₁ f hf hn := strict (lt_of_le_not_ge ⟨R.le₁ _ hf.1, S.le₁ _ hf.2⟩ fun h ↦
    hn ((isIso_prod_iff C D).mpr ⟨R.isIso_of_prop₁_of_le hf.1 h.1,
      S.isIso_of_prop₁_of_le hf.2 h.2⟩))
  lt₂ f hf hn := strict (lt_of_le_not_ge ⟨R.le₂ _ hf.1, S.le₂ _ hf.2⟩ fun h ↦
    hn ((isIso_prod_iff C D).mpr ⟨R.isIso_of_prop₂_of_le hf.1 h.1,
      S.isIso_of_prop₂_of_le hf.2 h.2⟩))
  inf_eq := by
    ext X Y f
    change (W₁ f.1 ∧ V₁ f.2) ∧ W₂ f.1 ∧ V₂ f.2 ↔ IsIso f
    rw [and_and_and_comm, isIso_prod_iff]
    change (W₁ ⊓ W₂) f.1 ∧ (V₁ ⊓ V₂) f.2 ↔ _
    rw [R.inf_eq, S.inf_eq]
  exists_fac f := by
    obtain ⟨p⟩ := R.exists_fac f.1
    obtain ⟨q⟩ := S.exists_fac f.2
    exact ⟨⟨(p.Z, q.Z), (p.i, q.i), (p.p, q.p), Prod.hom_ext p.fac q.fac,
      ⟨p.hi, q.hi⟩, ⟨p.hp, q.hp⟩⟩⟩
  exists_iso f p q := by
    obtain ⟨e, hi, hp⟩ := R.exists_iso f.1
      ⟨p.Z.1, p.i.1, p.p.1, congrArg Prod.fst p.fac, p.hi.1, p.hp.1⟩
      ⟨q.Z.1, q.i.1, q.p.1, congrArg Prod.fst q.fac, q.hi.1, q.hp.1⟩
    obtain ⟨e', hi', hp'⟩ := S.exists_iso f.2
      ⟨p.Z.2, p.i.2, p.p.2, congrArg Prod.snd p.fac, p.hi.2, p.hp.2⟩
      ⟨q.Z.2, q.i.2, q.p.2, congrArg Prod.snd q.fac, q.hi.2, q.hp.2⟩
    exact ⟨e.prod e', Prod.hom_ext hi hi', Prod.hom_ext hp hp'⟩

@[simp]
lemma prod_deg (degree : α × β → γ) (strict : StrictMono degree) (x : C × D) :
    (R.prod S degree strict).deg x = degree (R.deg x.1, S.deg x.2) := (rfl)

/-- Product graded lexicographically, using the successor of the well-order. -/
noncomputable abbrev lexProd :
    letI : SuccOrder (α ×ₗ β) := SuccOrder.ofLinearWellFoundedLT _
    ReedyData (W₁.prod V₁) (W₂.prod V₂) (α ×ₗ β) :=
  letI : SuccOrder (α ×ₗ β) := SuccOrder.ofLinearWellFoundedLT _
  R.prod S toLex Prod.Lex.toLex_strictMono

/-- The sum grading on a product of naturally graded Reedy categories. -/
abbrev addProd (P : ReedyData W₁ W₂ ℕ) (Q : ReedyData V₁ V₂ ℕ) :
    ReedyData (W₁.prod V₁) (W₂.prod V₂) ℕ :=
  P.prod Q (fun x ↦ x.1 + x.2) (by
    rintro ⟨a, b⟩ ⟨c, d⟩ h
    obtain ⟨⟨hac, hbd⟩, hn⟩ := lt_iff_le_not_ge.mp h
    exact lt_of_le_not_ge (Nat.add_le_add hac hbd) fun hle ↦
      hn ⟨Nat.le_of_add_le_add_right (hle.trans (Nat.add_le_add_left hbd _)),
        Nat.le_of_add_le_add_left (hle.trans (Nat.add_le_add_right hac _))⟩)

section Coproduct

open CategoryTheory.Sigma

variable {I : Type*} {A : I → Type*} [∀ i, Category (A i)]
  (P Q : ∀ i, MorphismProperty (A i))

/-- A morphism in a disjoint union satisfies the property of its own summand. -/
def _root_.CategoryTheory.MorphismProperty.sigma : MorphismProperty (Σ i, A i)
  | _, _, SigmaHom.mk (i := i) f => P i f

instance _root_.CategoryTheory.MorphismProperty.sigma_isMultiplicative
    [∀ i, (P i).IsMultiplicative] : (MorphismProperty.sigma P).IsMultiplicative where
  id_mem
    | ⟨i, x⟩ => (P i).id_mem x
  comp_mem
    | SigmaHom.mk (i := i) f, SigmaHom.mk g, hf, hg => (P i).comp_mem f g hf hg

variable {P Q} [∀ i, (P i).IsMultiplicative] [∀ i, (Q i).IsMultiplicative]

/-- Disjoint unions with a common degree order are Reedy, with no finiteness restriction. -/
def sigma (family : ∀ i, ReedyData (P i) (Q i) α) :
    ReedyData (MorphismProperty.sigma P) (MorphismProperty.sigma Q) α where
  deg x := (family x.1).deg x.2
  deg_eq_of_iso := by
    intro x y e
    have he := e.isIso_hom
    generalize e.hom = f at he
    cases f with
    | @mk i x y f =>
      change IsIso ((incl i : A i ⥤ Σ i, A i).map f) at he
      have := isIso_of_reflects_iso f (incl i : A i ⥤ Σ i, A i)
      exact (family i).deg_eq_of_iso (asIso f)
  lt₁ := by
    rintro _ _ ⟨f⟩ hf hn
    exact (family _).lt₁ f hf fun _ ↦ hn ((incl _).map_isIso f)
  lt₂ := by
    rintro _ _ ⟨f⟩ hf hn
    exact (family _).lt₂ f hf fun _ ↦ hn ((incl _).map_isIso f)
  inf_eq := by
    ext x y f
    cases f with
    | @mk i x y f =>
      change (P i ⊓ Q i) f ↔ IsIso ((incl i : A i ⥤ Σ i, A i).map f)
      rw [(family i).inf_eq]
      exact ⟨fun _ ↦ (incl i).map_isIso f, fun _ ↦ isIso_of_reflects_iso f (incl i)⟩
  exists_fac := by
    rintro _ _ ⟨f⟩
    obtain ⟨p⟩ := (family _).exists_fac f
    exact ⟨⟨⟨_, p.Z⟩, SigmaHom.mk p.i, SigmaHom.mk p.p,
      congrArg SigmaHom.mk p.fac, p.hi, p.hp⟩⟩
  exists_iso := by
    rintro _ _ ⟨f⟩ ⟨_, ⟨a⟩, ⟨b⟩, h, ha, hb⟩ ⟨_, ⟨c⟩, ⟨d⟩, k, hc, hd⟩
    have h : a ≫ b = f := (incl _ : A _ ⥤ Σ i, A i).map_injective h
    have k : c ≫ d = f := (incl _ : A _ ⥤ Σ i, A i).map_injective k
    obtain ⟨e, he, he'⟩ := (family _).exists_iso f ⟨_, a, b, h, ha, hb⟩ ⟨_, c, d, k, hc, hd⟩
    exact ⟨(incl _).mapIso e, congrArg SigmaHom.mk he, congrArg SigmaHom.mk he'⟩

end Coproduct

end TauCeti.ReedyData

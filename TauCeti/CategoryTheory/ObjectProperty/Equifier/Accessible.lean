/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
public import TauCeti.CategoryTheory.ObjectProperty.CardinalInd
public import TauCeti.CategoryTheory.ObjectProperty.Equifier.Basic

import Mathlib.CategoryTheory.Presentable.Directed
import Mathlib.CategoryTheory.Presentable.Retracts
import Mathlib.CategoryTheory.Presentable.Uniformization
import TauCeti.CategoryTheory.Presentable.IsCardinalFiltered

/-!
# Equifiers of accessible functors are accessible

Let `φ i, ψ i : F i ⟶ G i` be fewer than `κ` pairs of natural transformations between functors
`K ⥤ L`.

* Suppose that `K` is `κ`-accessible, that every `F i` and `G i` is `κ`-accessible and every `F i`
  preserves `κ`-presentable objects, and that for some infinite cardinal `lam < κ` the category `K`
  has and every `F i` preserves colimits of chains indexed by `lam`. Then every map from a
  `κ`-presentable object to an object of the joint equifier factors through an object of the joint
  equifier that is `κ`-presentable in `K` (`exists_fac_of_prop_jointEquifier`). So the objects of
  the joint equifier are the `κ`-filtered colimits of its objects that are `κ`-presentable in `K`
  (`cardinalInd_jointEquifier_inf_isCardinalPresentable`), the joint equifier is `κ`-accessible
  (`isCardinalAccessibleCategory_jointEquifier`), and an object of it is `κ`-presentable exactly
  when it is so in `K` (`isCardinalPresentable_jointEquifier_iff`).
* If `K` and `L` are accessible categories and all `F i` and `G i` are accessible functors, then the
  joint equifier of a small family is accessible (`isAccessibleCategory_jointEquifier`), and so is
  its inclusion into `K` (`isAccessible_ι_jointEquifier`). For the inclusion it is enough that the
  `F i` are accessible and that `K` has `κ₀`-filtered colimits for some regular cardinal `κ₀`
  (`isAccessible_ι_jointEquifier_of_hasCardinalFilteredColimits`).

The statements for a single pair are in the namespace `CategoryTheory.NatTrans`.

For the factorization, the target `X` is written as a colimit of `κ`-presentable objects over a
`κ`-filtered partially ordered set. Every index `a` has a later index at which all `φ i` and `ψ i`
at `a` become equal. A monotone map from `lam` to the index set that passes such an index at every
step gives a chain, and the colimit of this chain is the intermediate object. The passage to a
partially ordered set replaces the inductive construction of a functor on `lam` in the source by
that of a monotone map. The step from `κ`-accessible to accessible is the same as for inserters in
`TauCeti/CategoryTheory/Inserter/Accessible/Limits.lean`.

## References

* L. Positselski, *Notes on limits of accessible categories*, Theorem 3.1, Proposition 3.2 and
  Remark 3.3.
-/

public section

namespace CategoryTheory

open Limits

universe w t v₁ v₂ u₁ u₂

variable {K : Type u₁} {L : Type u₂} [Category.{v₁} K] [Category.{v₂} L]
  {ι : Type t} {F G : ι → K ⥤ L}

section Factorization

variable (φ ψ : ∀ i, F i ⟶ G i) (κ : Cardinal.{w}) [Fact κ.IsRegular]

/-- Let `c` be a colimit cocone of a diagram `D` over a `κ`-filtered preorder. Suppose that every
`F i` sends the objects of `D` to `κ`-presentable objects, that every `G i` is `κ`-accessible, and
that the colimit lies in the joint equifier of fewer than `κ` pairs `φ i`, `ψ i`. Then every index
`a` has a later index `b` such that `φ i` and `ψ i` at `D.obj a` become equal in `G i` of `D.obj b`,
for all `i`. -/
private lemma exists_le_forall_app_comp_map_eq {α : Type w} [Preorder α] [IsCardinalFiltered α κ]
    (hι : HasCardinalLT ι κ) [∀ i, (G i).IsCardinalAccessible κ] {D : α ⥤ K} {c : Cocone D}
    (hc : IsColimit c) (hX : jointEquifier φ ψ c.pt)
    [∀ i a, IsCardinalPresentable ((F i).obj (D.obj a)) κ] (a : α) :
    ∃ b, ∃ h : a ≤ b, ∀ i, (φ i).app (D.obj a) ≫ (G i).map (D.map (homOfLE h)) =
      (ψ i).app (D.obj a) ≫ (G i).map (D.map (homOfLE h)) := by
  have (i : ι) : PreservesColimitsOfShape α (G i) :=
    (G i).preservesColimitsOfShape_of_isCardinalAccessible κ α
  have key (i : ι) : (φ i).app (D.obj a) ≫ (G i).map (c.ι.app a) =
      (ψ i).app (D.obj a) ≫ (G i).map (c.ι.app a) := by
    rw [← (φ i).naturality, ← (ψ i).naturality]
    exact congrArg _ (app_eq_of_prop_jointEquifier hX i)
  choose b u hu using fun i ↦ IsCardinalPresentable.exists_eq_of_isColimit' κ
    (isColimitOfPreserves (G i) hc) _ _ (key i)
  obtain ⟨m, v, w, hw⟩ := IsCardinalFiltered.wideSpan u hι
  refine ⟨m, leOfHom w, fun i ↦ ?_⟩
  have hi := hu i
  simp only [Functor.comp_map] at hi
  have h : homOfLE (leOfHom w) = u i ≫ v i := (homOfLE_leOfHom w).trans (hw i).symm
  rw [h, D.map_comp, (G i).map_comp, reassoc_of% hi]

variable (Λ : Type*) [PartialOrder Λ] [Nonempty Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
  [HasCardinalFilteredGenerator K κ] [∀ i, (G i).IsCardinalAccessible κ]
  [∀ i, (F i).PreservesCardinalPresentable κ]
  [HasColimitsOfShape Λ K] [∀ i, PreservesColimitsOfShape Λ (F i)]

/-- Let every object of `K` be a `κ`-filtered colimit of objects of a fixed essentially small family
of `κ`-presentable objects, let `φ i, ψ i : F i ⟶ G i` be fewer than `κ` pairs of natural
transformations, let every `G i` be `κ`-accessible and let every `F i` preserve `κ`-presentable
objects. Suppose that `K` has and every `F i` preserves colimits indexed by a nonempty well-founded
partially ordered set `Λ` without maximal elements and with fewer than `κ` elements, for example an
infinite cardinal less than `κ`. Then every map from a `κ`-presentable object to an object of the
joint equifier factors through an object of the joint equifier that is `κ`-presentable in `K`. -/
theorem exists_fac_of_prop_jointEquifier (hι : HasCardinalLT ι κ) (hΛ : HasCardinalLT Λ κ)
    {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X) (hX : jointEquifier φ ψ X) :
    ∃ (Y : K) (g : A ⟶ Y) (h : Y ⟶ X), g ≫ h = f ∧ jointEquifier φ ψ Y ∧
      IsCardinalPresentable Y κ := by
  obtain ⟨P, _, hP⟩ := HasCardinalFilteredGenerator.exists_generator K κ
  obtain ⟨J, _, _, ⟨p⟩⟩ := hP.exists_colimitsOfShape X
  obtain ⟨α, _, _, E, _⟩ := IsCardinalFiltered.exists_cardinal_directed J κ
  let q := p.reindex E
  have hq (a : α) : IsCardinalPresentable (q.diag.obj a) κ :=
    hP.le_isCardinalPresentable _ (p.prop_diag_obj (E.obj a))
  have (i : ι) (a : α) : IsCardinalPresentable ((F i).obj (q.diag.obj a)) κ :=
    inferInstance
  obtain ⟨a₀, g₀, hg₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ q.isColimit f
  obtain ⟨m, hm, hm₀, hm'⟩ := IsCardinalFiltered.exists_monotone_forall_lt κ
    (exists_le_forall_app_comp_map_eq φ ψ κ hι q.isColimit hX) (by
      rintro a b c ⟨hab, h⟩ hbc
      refine ⟨hab.trans hbc, fun i ↦ ?_⟩
      rw [← homOfLE_comp hab hbc, q.diag.map_comp, (G i).map_comp, reassoc_of% h i]) a₀ Λ
      fun j ↦ hΛ.of_injective _ Subtype.val_injective
  let D : Λ ⥤ K := hm.functor ⋙ q.diag
  let i₀ : Λ := Classical.arbitrary Λ
  refine ⟨colimit D, g₀ ≫ q.diag.map (homOfLE (hm₀ i₀)) ≫ colimit.ι D i₀,
    colimit.desc D (q.cocone.whisker hm.functor), ?_, ?_, ?_⟩
  · simp [D, hg₀]
  · refine prop_jointEquifier φ ψ fun i ↦ (isColimitOfPreserves (F i) (colimit.isColimit D)).hom_ext
      fun j ↦ ?_
    obtain ⟨k, hjk⟩ := exists_gt j
    obtain ⟨h, hh⟩ := hm' hjk
    -- The leg at `j` of the image of the colimit cocone is the image of `colimit.ι D j`.
    change (F i).map (colimit.ι D j) ≫ (φ i).app (colimit D) =
      (F i).map (colimit.ι D j) ≫ (ψ i).app (colimit D)
    rw [(φ i).naturality, (ψ i).naturality, ← colimit.w D (homOfLE hjk.le), (G i).map_comp]
    -- The map `D.map (homOfLE hjk.le)` is `q.diag.map (homOfLE h)`, by the definition of `D`.
    exact (reassoc_of% hh i) _
  · have : Small.{w} Λ := hΛ.small
    have := isClosedUnderColimitsOfShape_isCardinalPresentable K (κ := κ) (J := Λ)
      ((hasCardinalLT_arrow_iff_of_isThin _ κ (Cardinal.IsRegular.aleph0_le Fact.out)).2 hΛ)
    exact (isCardinalPresentable K κ).prop_colimit D fun j ↦ hq (m j)

end Factorization

section Accessible

variable (φ ψ : ∀ i, F i ⟶ G i)

/-- If every `F i` is `κ`-accessible, then the joint equifier of `φ` and `ψ` is closed under
`κ`-filtered colimits. -/
instance isClosedUnderCardinalFilteredColimits_jointEquifier (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [∀ i, (F i).IsCardinalAccessible κ] :
    (jointEquifier φ ψ).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have (i : ι) := (F i).preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

variable (κ lam : Cardinal.{w}) [Fact κ.IsRegular]

/-- Let `K` be `κ`-accessible, let `φ i, ψ i : F i ⟶ G i` be fewer than `κ` pairs of natural
transformations between `κ`-accessible functors, and let every `F i` preserve `κ`-presentable
objects. Suppose that for some infinite cardinal `lam < κ` the category `K` has and every `F i`
preserves colimits of `lam`-indexed chains. Then the objects of the joint equifier are exactly the
`κ`-filtered colimits in `K` of objects of the joint equifier that are `κ`-presentable in `K`. -/
theorem cardinalInd_jointEquifier_inf_isCardinalPresentable (hι : HasCardinalLT ι κ)
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) [IsCardinalAccessibleCategory K κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)] :
    (jointEquifier φ ψ ⊓ isCardinalPresentable K κ).cardinalInd κ = jointEquifier φ ψ := by
  have hlam : HasCardinalLT lam.ord.ToType κ := by
    rw [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord]
    exact hlamκ
  have : Nonempty lam.ord.ToType := Cardinal.nonempty_ord_toType
    (ne_of_gt (Cardinal.aleph0_pos.trans_le hlam₀))
  have : NoMaxOrder lam.ord.ToType := Cardinal.noMaxOrder hlam₀
  exact le_antisymm (ObjectProperty.cardinalInd_le_iff.2 inf_le_left) fun X hX ↦
    (ObjectProperty.cardinalInd_iff_exists inf_le_right).2 fun g _ ↦
      exists_fac_of_prop_jointEquifier φ ψ κ lam.ord.ToType hι hlam g hX

/-- Under the hypotheses of `cardinalInd_jointEquifier_inf_isCardinalPresentable`, the joint
equifier is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_jointEquifier (hι : HasCardinalLT ι κ)
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) [IsCardinalAccessibleCategory K κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)] :
    IsCardinalAccessibleCategory (jointEquifier φ ψ).FullSubcategory κ := by
  rw [← cardinalInd_jointEquifier_inf_isCardinalPresentable φ ψ κ lam hι hlam₀ hlamκ]
  exact ObjectProperty.isCardinalAccessibleCategory_cardinalInd inf_le_right

/-- Under the hypotheses of `cardinalInd_jointEquifier_inf_isCardinalPresentable`, an object of the
joint equifier is `κ`-presentable exactly when it is `κ`-presentable in `K`. -/
theorem isCardinalPresentable_jointEquifier_iff (hι : HasCardinalLT ι κ)
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) [IsCardinalAccessibleCategory K κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)]
    (X : (jointEquifier φ ψ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  -- Generalize `X` first, since its type mentions the joint equifier.
  revert X
  rw [← cardinalInd_jointEquifier_inf_isCardinalPresentable φ ψ κ lam hι hlam₀ hlamκ]
  exact ObjectProperty.isCardinalPresentable_cardinalInd_iff inf_le_right

/-- Under the hypotheses of `cardinalInd_jointEquifier_inf_isCardinalPresentable`, the
inclusion of the joint equifier preserves `κ`-presentable objects. -/
theorem preservesCardinalPresentable_ι_jointEquifier (hι : HasCardinalLT ι κ)
    (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) [IsCardinalAccessibleCategory K κ]
    [∀ i, (F i).IsCardinalAccessible κ] [∀ i, (G i).IsCardinalAccessible κ]
    [∀ i, (F i).PreservesCardinalPresentable κ]
    [HasColimitsOfShape lam.ord.ToType K] [∀ i, PreservesColimitsOfShape lam.ord.ToType (F i)] :
    (jointEquifier φ ψ).ι.PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_jointEquifier_iff φ ψ κ lam hι hlam₀ hlamκ X).mp hX

/-- The joint equifier of a small family of pairs of natural transformations between accessible
functors between accessible categories is accessible. -/
instance isAccessibleCategory_jointEquifier [Small.{w} ι]
    [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [∀ i, (F i).IsAccessible.{w}] [∀ i, (G i).IsAccessible.{w}] :
    IsAccessibleCategory.{w} (jointEquifier φ ψ).FullSubcategory := by
  have (j : ι ⊕ ι) : (Sum.elim F G j).IsAccessible.{w} := by
    cases j <;> dsimp <;> infer_instance
  obtain ⟨κ₀, _, _, _, h₁, h₂⟩ :=
    IsCardinalAccessibleCategory.uniformization_of_small (Sum.elim F G)
  have (i : ι) : (F i).IsCardinalAccessible κ₀ := h₁ (.inl i)
  have (i : ι) : (G i).IsCardinalAccessible κ₀ := h₁ (.inr i)
  have (i : ι) : (F i).PreservesCardinalPresentable κ₀ := h₂ (.inl i)
  have : HasColimitsOfShape κ₀.ord.ToType K :=
    HasCardinalFilteredColimits.hasColimitsOfShape K κ₀ κ₀.ord.ToType
  have (i : ι) : PreservesColimitsOfShape κ₀.ord.ToType (F i) :=
    (F i).preservesColimitsOfShape_of_isCardinalAccessible κ₀ κ₀.ord.ToType
  -- `κ` is sharply larger than `κ₀` and larger than the number of pairs.
  obtain ⟨κ₁, _, hκ₁⟩ := HasCardinalLT.exists_regular_cardinal.{w} ι
  have : Fact κ₁.IsRegular := ⟨‹_›⟩
  obtain ⟨κ, _, hκ₀κ, hκ₁κ⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₁
  have : IsCardinalAccessibleCategory K κ := hκ₀κ.isCardinalAccessibleCategory K
  have (i : ι) : (F i).IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le (F i) hκ₀κ.le
  have (i : ι) : (G i).IsCardinalAccessible κ := Functor.isCardinalAccessible_of_le (G i) hκ₀κ.le
  have (i : ι) : (F i).PreservesCardinalPresentable κ :=
    IsCardinalAccessibleCategory.uniformization_aux (F i) hκ₀κ fun X hX ↦
      isCardinalPresentable_monotone _ hκ₀κ.le _
        (Functor.le_inverseImage_isCardinalPresentable (F i) κ₀ X hX)
  exact ⟨κ, inferInstance, isCardinalAccessibleCategory_jointEquifier φ ψ κ κ₀
    (hκ₁.of_le hκ₁κ.le) (Cardinal.IsRegular.aleph0_le (Fact.out : κ₀.IsRegular)) hκ₀κ.lt⟩

/-- If `K` has `κ₀`-filtered colimits for some regular cardinal `κ₀` and the functors `F i` of a
small family are accessible, then the inclusion into `K` of the joint equifier of
`φ i, ψ i : F i ⟶ G i` is accessible, for any functors `G i`. -/
theorem isAccessible_ι_jointEquifier_of_hasCardinalFilteredColimits (κ₀ : Cardinal.{w})
    [Fact κ₀.IsRegular] [HasCardinalFilteredColimits K κ₀] [Small.{w} ι]
    [∀ i, (F i).IsAccessible.{w}] : (jointEquifier φ ψ).ι.IsAccessible.{w} := by
  choose κ' _ _ using fun i ↦ Functor.IsAccessible.exists_cardinal.{w} (F := F i)
  obtain ⟨κ₁, _, h₁⟩ := Cardinal.SharplyLT.exists_of_small κ'
  obtain ⟨κ, _, h₀, h₂⟩ := Cardinal.SharplyLT.exists_of_pair κ₀ κ₁
  have : HasCardinalFilteredColimits K κ := .of_le h₀.le
  have (i : ι) : (F i).IsCardinalAccessible κ :=
    Functor.isCardinalAccessible_of_le (F i) ((h₁ i).le.trans h₂.le)
  exact Functor.isAccessible_of_isCardinalAccessible (jointEquifier φ ψ).ι κ

/-- If `K` is an accessible category and the functors `F i` of a small family are accessible, then
the inclusion into `K` of the joint equifier of `φ i, ψ i : F i ⟶ G i` is accessible, for any
functors `G i`. -/
instance isAccessible_ι_jointEquifier [Small.{w} ι] [IsAccessibleCategory.{w} K]
    [∀ i, (F i).IsAccessible.{w}] : (jointEquifier φ ψ).ι.IsAccessible.{w} := by
  obtain ⟨κ₀, _, _⟩ := IsAccessibleCategory.exists_cardinal.{w} K
  exact isAccessible_ι_jointEquifier_of_hasCardinalFilteredColimits φ ψ κ₀

end Accessible

namespace NatTrans

variable {F G : K ⥤ L} (φ ψ : F ⟶ G)

/-- Let every object of `K` be a `κ`-filtered colimit of objects of a fixed essentially small family
of `κ`-presentable objects, let `φ, ψ : F ⟶ G` with `G` `κ`-accessible and let `F` preserve
`κ`-presentable objects. Suppose that `K` has and `F` preserves colimits indexed by a nonempty
well-founded partially ordered set `Λ` without maximal elements and with fewer than `κ` elements.
Then every map from a `κ`-presentable object to an object of the equifier factors through an object
of the equifier that is `κ`-presentable in `K`. -/
theorem exists_fac_of_prop_equifier (κ : Cardinal.{w}) [Fact κ.IsRegular]
    (Λ : Type*) [PartialOrder Λ] [Nonempty Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
    [HasCardinalFilteredGenerator K κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ] [HasColimitsOfShape Λ K] [PreservesColimitsOfShape Λ F]
    (hΛ : HasCardinalLT Λ κ) {A X : K} [IsCardinalPresentable A κ] (f : A ⟶ X)
    (hX : equifier φ ψ X) :
    ∃ (Y : K) (g : A ⟶ Y) (h : Y ⟶ X), g ≫ h = f ∧ equifier φ ψ Y ∧
      IsCardinalPresentable Y κ := by
  rw [← jointEquifier_const (ι := Unit) φ ψ] at hX ⊢
  exact exists_fac_of_prop_jointEquifier _ _ κ Λ
    (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)) hΛ f hX

section Cardinal

variable (κ lam : Cardinal.{w}) [Fact κ.IsRegular] [IsCardinalAccessibleCategory K κ]
  [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ]
  [HasColimitsOfShape lam.ord.ToType K] [PreservesColimitsOfShape lam.ord.ToType F]

/-- Let `K` be `κ`-accessible, let `φ, ψ : F ⟶ G` be natural transformations between
`κ`-accessible functors and let `F` preserve `κ`-presentable objects. Suppose that for some infinite
cardinal `lam < κ` the category `K` has and `F` preserves colimits of `lam`-indexed chains. Then the
equifier of `φ` and `ψ` is `κ`-accessible. -/
theorem isCardinalAccessibleCategory_equifier (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) :
    IsCardinalAccessibleCategory (equifier φ ψ).FullSubcategory κ := by
  rw [← jointEquifier_const (ι := Unit) φ ψ]
  exact isCardinalAccessibleCategory_jointEquifier _ _ κ lam
    (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)) hlam₀ hlamκ

/-- Under the hypotheses of `isCardinalAccessibleCategory_equifier`, an object of the equifier is
`κ`-presentable exactly when it is `κ`-presentable in `K`. -/
theorem isCardinalPresentable_equifier_iff (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ)
    (X : (equifier φ ψ).FullSubcategory) :
    IsCardinalPresentable X κ ↔ IsCardinalPresentable X.obj κ := by
  -- Generalize `X` first, since its type mentions the equifier.
  revert X
  rw [← jointEquifier_const (ι := Unit) φ ψ]
  exact isCardinalPresentable_jointEquifier_iff _ _ κ lam
    (hasCardinalLT_of_finite _ _ (Cardinal.IsRegular.aleph0_le Fact.out)) hlam₀ hlamκ

/-- Under the hypotheses of `isCardinalAccessibleCategory_equifier`, the inclusion of the equifier
preserves `κ`-presentable objects. -/
theorem preservesCardinalPresentable_ι_equifier (hlam₀ : Cardinal.aleph0 ≤ lam) (hlamκ : lam < κ) :
    (equifier φ ψ).ι.PreservesCardinalPresentable κ where
  le_inverseImage_isCardinalPresentable X hX :=
    (isCardinalPresentable_equifier_iff φ ψ κ lam hlam₀ hlamκ X).mp hX

end Cardinal

/-- If `F` is `κ`-accessible, then the equifier of `φ, ψ : F ⟶ G` is closed under `κ`-filtered
colimits. -/
instance isClosedUnderCardinalFilteredColimits_equifier (κ : Cardinal.{w}) [Fact κ.IsRegular]
    [F.IsCardinalAccessible κ] : (equifier φ ψ).IsClosedUnderCardinalFilteredColimits κ := by
  rw [← jointEquifier_const (ι := Unit) φ ψ]
  infer_instance

/-- The equifier of two natural transformations between accessible functors between accessible
categories is accessible. -/
instance isAccessibleCategory_equifier [IsAccessibleCategory.{w} K] [IsAccessibleCategory.{w} L]
    [F.IsAccessible.{w}] [G.IsAccessible.{w}] :
    IsAccessibleCategory.{w} (equifier φ ψ).FullSubcategory := by
  rw [← jointEquifier_const (ι := Unit) φ ψ]
  infer_instance

/-- If `K` has `κ₀`-filtered colimits for some regular cardinal `κ₀` and `F` is an accessible
functor, then the inclusion into `K` of the equifier of `φ, ψ : F ⟶ G` is accessible, for any
functor `G`. -/
theorem isAccessible_ι_equifier_of_hasCardinalFilteredColimits (κ₀ : Cardinal.{w})
    [Fact κ₀.IsRegular] [HasCardinalFilteredColimits K κ₀] [F.IsAccessible.{w}] :
    (equifier φ ψ).ι.IsAccessible.{w} := by
  rw [← jointEquifier_const (ι := Unit) φ ψ]
  exact isAccessible_ι_jointEquifier_of_hasCardinalFilteredColimits _ _ κ₀

/-- If `K` is an accessible category and `F` is an accessible functor, then the inclusion into `K`
of the equifier of `φ, ψ : F ⟶ G` is accessible, for any functor `G`. -/
instance isAccessible_ι_equifier [IsAccessibleCategory.{w} K] [F.IsAccessible.{w}] :
    (equifier φ ψ).ι.IsAccessible.{w} := by
  rw [← jointEquifier_const (ι := Unit) φ ψ]
  infer_instance

end NatTrans

end CategoryTheory

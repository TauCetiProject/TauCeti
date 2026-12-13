/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.LineBundle.Limit
import Mathlib.CategoryTheory.Comma.CardinalArrow

/-!
# Finite diagrams of line bundles over inverse limits

A diagram of line bundles of finite shape on a cofiltered limit of qcqs schemes with
affine transition maps descends to one stage. The comparison is a natural isomorphism:
it remembers the specified morphisms, not just the classes of the line bundles. In
particular a diagram of isomorphisms indexed by a finite groupoid descends with its
inverse maps and their identities.

This is the finite diagram argument of the Stacks Project, Lemma 32.10.2 (01ZR),
applied to line bundles. We use the object, morphism and equality results of
`TauCeti.AlgebraicGeometry.LineBundle.Limit`. The intermediate result
`CategoryTheory.Limits.IsLimit.exists_forall_pullback_map_eq_of_invertibleSheaf`
also applies to a finite family of maps between fixed models, even when the maps
generate infinitely many composites. For isomorphisms,
`CategoryTheory.Limits.IsLimit.exists_forall_pullback_mapIso_eq_of_invertibleSheaf`
retains both the fixed models and the specified isomorphisms.
-/

public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.InvertibleSheaf

universe u v

namespace CategoryTheory.Limits.IsLimit

local notation "PB" => InvertibleSheaf.pullback

-- A map descended along `s` still represents the same map after refinement along `q`.
private lemma pullback_map_refinement {W X Y Z : Scheme.{u}} {p : W ⟶ X} {q : X ⟶ Y}
    {r : W ⟶ Y} {s : Y ⟶ Z} {t : W ⟶ Z} {v : X ⟶ Z}
    (hpq : p ≫ q = r) (hrs : r ≫ s = t) (hqs : q ≫ s = v) (hpv : p ≫ v = t)
    {L M : InvertibleSheaf Z} (a : (PB t).obj L ⟶ (PB t).obj M)
    (b : (PB s).obj L ⟶ (PB s).obj M)
    (hb : (PB r).map b ≫ (pullbackCompIsoOfEq hrs).hom.app M =
      (pullbackCompIsoOfEq hrs).hom.app L ≫ a) :
    let e := pullbackCompIsoOfEq hqs
    (PB p).map (e.inv.app L ≫ (PB q).map b ≫ e.hom.app M) ≫ (pullbackCompIsoOfEq hpv).hom.app M =
      (pullbackCompIsoOfEq hpv).hom.app L ≫ a := by
  subst hpq hrs
  rw [pullbackCompIsoOfEq_rfl] at hb
  intro e
  have he (K : InvertibleSheaf Z) : (PB p).map (e.hom.app K) ≫
      (pullbackCompIsoOfEq hpv).hom.app K =
      (pullbackComp p q).hom.app ((PB s).obj K) ≫ (pullbackComp (p ≫ q) s).hom.app K := by
    simpa only [pullbackCompIsoOfEq_rfl, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom] using
      congrArg Iso.hom (pullbackCompIsoOfEq_comp hqs hpv K)
  rw [← cancel_epi ((PB p).map (e.hom.app L)), ← Functor.map_comp_assoc]
  simp only [Iso.hom_inv_id_app_assoc, Functor.map_comp, Category.assoc, he]
  rw [← Category.assoc _ _ a, he L, Category.assoc _ _ a, ← hb]
  exact (pullbackComp p q).hom.naturality_assoc b _

-- Convert the module-level comparison of `exists_pullback_map_eq_of_invertibleSheaf`
-- to the naturality square in the category of line bundles.
private lemma pullback_map_eq_of_hom_eq {X Y Z : Scheme.{u}} {p : X ⟶ Y} {q : Y ⟶ Z}
    {r : X ⟶ Z} (w : p ≫ q = r) {L M : InvertibleSheaf Z}
    (a : (PB r).obj L ⟶ (PB r).obj M) (b : (PB q).obj L ⟶ (PB q).obj M)
    (hb : let e := Scheme.Modules.pullbackComp p q ≪≫ Scheme.Modules.pullbackCongr w
          e.inv.app L.obj ≫ ((PB p).map b).hom ≫ e.hom.app M.obj = a.hom) :
    (PB p).map b ≫ (pullbackCompIsoOfEq w).hom.app M =
      (pullbackCompIsoOfEq w).hom.app L ≫ a := by
  subst w
  rw [pullbackCompIsoOfEq_rfl, ← cancel_epi ((pullbackComp p q).inv.app L),
    Iso.inv_hom_id_app_assoc]
  apply ObjectProperty.hom_ext
  -- The object transports in the comparison are identities by `pullback_obj_obj`.
  simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.trans_refl] at hb
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackComp_inv_app_hom,
    pullbackComp_hom_app_hom]
  exact hb

variable {I : Type u} [SmallCategory I] [IsCofiltered I] {F : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (F.map f)] {c : Cone F}
  [∀ i, CompactSpace (F.obj i)] [∀ i, QuasiSeparatedSpace (F.obj i)]

/-- A finite family of morphisms between line bundles pulled back from a fixed stage
comes from one common refinement, via the canonical pullback comparisons. -/
theorem exists_forall_pullback_map_eq_of_invertibleSheaf (hc : IsLimit c) {i : I}
    {A : Type*} [Finite A] (L M : A → InvertibleSheaf (F.obj i))
    (a : ∀ x, (PB (c.π.app i)).obj (L x) ⟶ (PB (c.π.app i)).obj (M x)) :
    ∃ (j : I) (f : j ⟶ i) (b : ∀ x, (PB (F.map f)).obj (L x) ⟶ (PB (F.map f)).obj (M x)),
      ∀ x, (PB (c.π.app j)).map (b x) ≫ (pullbackCompIsoOfEq (c.w f)).hom.app (M x) =
        (pullbackCompIsoOfEq (c.w f)).hom.app (L x) ≫ a x := by
  choose j f b hb using fun x ↦ hc.exists_pullback_map_eq_of_invertibleSheaf (a x)
  obtain ⟨k, g, q, hq⟩ := IsCofiltered.wideCospan f
  have hs (x : A) : F.map (q x) ≫ F.map (f x) = F.map g := by rw [← F.map_comp, hq]
  refine ⟨k, g, fun x ↦ (pullbackCompIsoOfEq (hs x)).inv.app (L x) ≫
    (PB (F.map (q x))).map (b x) ≫ (pullbackCompIsoOfEq (hs x)).hom.app (M x), fun x ↦ ?_⟩
  exact pullback_map_refinement (c.w (q x)) (c.w (f x)) (hs x) (c.w g) (a x) (b x)
    (pullback_map_eq_of_hom_eq (c.w (f x)) (a x) (b x) (hb x))

/-- A finite family of specified isomorphisms between pullbacks of line bundles on
one stage descends to isomorphisms on a common refinement of that stage. -/
theorem exists_forall_pullback_mapIso_eq_of_invertibleSheaf (hc : IsLimit c) {i : I}
    {A : Type*} [Finite A] (L M : A → InvertibleSheaf (F.obj i))
    (a : ∀ x, (PB (c.π.app i)).obj (L x) ≅ (PB (c.π.app i)).obj (M x)) :
    ∃ (j : I) (f : j ⟶ i) (b : ∀ x, (PB (F.map f)).obj (L x) ≅ (PB (F.map f)).obj (M x)),
      ∀ x, (PB (c.π.app j)).mapIso (b x) ≪≫ (pullbackCompIsoOfEq (c.w f)).app (M x) =
        (pullbackCompIsoOfEq (c.w f)).app (L x) ≪≫ a x := by
  -- Index both directions together so that they use the same refinement.
  let S : A ⊕ A → InvertibleSheaf (F.obj i) := Sum.elim L M
  let T : A ⊕ A → InvertibleSheaf (F.obj i) := Sum.elim M L
  let u : ∀ r, (PB (c.π.app i)).obj (S r) ⟶ (PB (c.π.app i)).obj (T r)
    | .inl x => (a x).hom
    | .inr x => (a x).inv
  obtain ⟨j, f, b, hb⟩ := hc.exists_forall_pullback_map_eq_of_invertibleSheaf S T u
  let d : ∀ r, (PB (F.map f)).obj (T r) ⟶ (PB (F.map f)).obj (S r)
    | .inl x => b (.inr x)
    | .inr x => b (.inl x)
  have h (r : A ⊕ A) : (PB (c.π.app j)).map (b r ≫ d r) =
      (PB (c.π.app j)).map (𝟙 ((PB (F.map f)).obj (S r))) := by
    rw [← cancel_mono ((pullbackCompIsoOfEq (c.w f)).hom.app (S r)), Functor.map_comp,
      Functor.map_id, Category.id_comp, Category.assoc]
    -- Reduce the source and target of the opposite arrow via the sum eliminators.
    cases r with
    | inl x =>
      erw [hb (.inr x), reassoc_of% hb (.inl x), (a x).hom_inv_id, Category.comp_id]
    | inr x =>
      erw [hb (.inl x), reassoc_of% hb (.inr x), (a x).inv_hom_id, Category.comp_id]
  obtain ⟨k, g, hg⟩ := exists_forall_pullback_map_eq_of_isLimit hc h
  simp only [Functor.map_comp, Functor.map_id] at hg
  let B (x : A) : (PB (F.map g)).obj ((PB (F.map f)).obj (L x)) ≅
      (PB (F.map g)).obj ((PB (F.map f)).obj (M x)) :=
    { hom := (PB (F.map g)).map (b (.inl x))
      inv := (PB (F.map g)).map (b (.inr x))
      hom_inv_id := hg (.inl x)
      inv_hom_id := hg (.inr x) }
  let e := pullbackCompIsoOfEq (F.map_comp g f).symm
  refine ⟨k, g ≫ f, fun x ↦ (e.app (L x)).symm ≪≫ B x ≪≫ e.app (M x), fun x ↦ ?_⟩
  apply Iso.ext
  exact pullback_map_refinement (c.w g) (c.w f) (F.map_comp g f).symm (c.w (g ≫ f))
    (a x).hom (b (.inl x)) (hb (.inl x))

variable {J : Type v} [SmallCategory J] [FinCategory J]

-- Choose models of the objects and arrows at a common stage, without yet requiring
-- that the arrows preserve identities and composition there.
private lemma exists_diagram_maps (hc : IsLimit c) (D : J ⥤ InvertibleSheaf c.pt) :
    ∃ (j : I) (M : J → InvertibleSheaf (F.obj j))
      (b : ∀ {x y : J}, (x ⟶ y) → (M x ⟶ M y))
      (e : ∀ x, (PB (c.π.app j)).obj (M x) ≅ D.obj x),
      ∀ {x y : J} (f : x ⟶ y), (PB (c.π.app j)).map (b f) ≫ (e y).hom =
        (e x).hom ≫ D.map f := by
  choose i L hL using fun x ↦ hc.exists_pullback_obj_iso_of_invertibleSheaf (D.obj x)
  let C := IsCofiltered.cone (Discrete.functor i)
  let p (x : J) : C.pt ⟶ i x := C.π.app ⟨x⟩
  let N (x : J) := (PB (F.map (p x))).obj (L x)
  let u (x : J) : (PB (c.π.app C.pt)).obj (N x) ≅ D.obj x :=
    (pullbackCompIsoOfEq (c.w (p x))).app (L x) ≪≫ (hL x).some
  obtain ⟨j, g, b, hb⟩ := hc.exists_forall_pullback_map_eq_of_invertibleSheaf
    (fun f : Arrow J ↦ N f.left) (fun f ↦ N f.right)
    (fun f ↦ (u f.left).hom ≫ D.map f.hom ≫ (u f.right).inv)
  refine ⟨j, fun x ↦ (PB (F.map g)).obj (N x), fun f ↦ b (Arrow.mk f),
    fun x ↦ (pullbackCompIsoOfEq (c.w g)).app (N x) ≪≫ u x, ?_⟩
  intro x y f
  simpa only [Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom, Iso.trans_hom, Iso.app_hom,
    Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (· ≫ (u y).hom) (hb (Arrow.mk f))

-- The two kinds of functor laws are a single finite family of parallel pairs.
omit [∀ i, QuasiSeparatedSpace (F.obj i)] [∀ i, CompactSpace (F.obj i)] in
private lemma exists_functor_laws (hc : IsLimit c) {i : I} [CompactSpace (F.obj i)]
    (M : J → InvertibleSheaf (F.obj i))
    (b : ∀ {x y : J}, (x ⟶ y) → (M x ⟶ M y))
    (hid : ∀ x, (PB (c.π.app i)).map (b (𝟙 x)) = (PB (c.π.app i)).map (𝟙 (M x)))
    (hcomp : ∀ {x y z : J} (f : x ⟶ y) (g : y ⟶ z),
      (PB (c.π.app i)).map (b (f ≫ g)) = (PB (c.π.app i)).map (b f ≫ b g)) :
    ∃ (j : I) (p : j ⟶ i),
      (∀ x, (PB (F.map p)).map (b (𝟙 x)) = 𝟙 _) ∧
      ∀ {x y z : J} (f : x ⟶ y) (g : y ⟶ z),
        (PB (F.map p)).map (b (f ≫ g)) = (PB (F.map p)).map (b f) ≫ (PB (F.map p)).map (b g) := by
  let R := J ⊕ (Σ x y z : J, (x ⟶ y) × (y ⟶ z))
  let S : R → InvertibleSheaf (F.obj i) := Sum.elim M fun r ↦ M r.1
  let T : R → InvertibleSheaf (F.obj i) := Sum.elim M fun r ↦ M r.2.2.1
  let lhs : ∀ r, S r ⟶ T r
    | .inl x => b (𝟙 x)
    | .inr ⟨_, _, _, f, g⟩ => b (f ≫ g)
  let rhs : ∀ r, S r ⟶ T r
    | .inl x => 𝟙 (M x)
    | .inr ⟨_, _, _, f, g⟩ => b f ≫ b g
  have h (r : R) : (PB (c.π.app i)).map (lhs r) = (PB (c.π.app i)).map (rhs r) := by
    rcases r with x | ⟨x, y, z, f, g⟩
    · exact hid x
    · exact hcomp f g
  obtain ⟨j, p, hp⟩ := exists_forall_pullback_map_eq_of_isLimit hc h
  refine ⟨j, p, fun x ↦ ?_, fun {x y z} f g ↦ ?_⟩
  · rw [← Functor.map_id]
    exact hp (.inl x)
  · rw [← Functor.map_comp]
    exact hp (.inr ⟨x, y, z, f, g⟩)

/-- Every finite diagram of line bundles on a cofiltered limit of qcqs schemes with
affine transition maps descends up to natural isomorphism to a single stage. -/
theorem exists_pullback_diagram_iso_of_invertibleSheaf (hc : IsLimit c)
    (D : J ⥤ InvertibleSheaf c.pt) :
    ∃ (i : I) (E : J ⥤ InvertibleSheaf (F.obj i)), Nonempty (E ⋙ PB (c.π.app i) ≅ D) := by
  obtain ⟨i, M, b, e, he⟩ := hc.exists_diagram_maps D
  have hid (x : J) : (PB (c.π.app i)).map (b (𝟙 x)) = (PB (c.π.app i)).map (𝟙 (M x)) := by
    simp only [← cancel_mono (e x).hom, he, Functor.map_id, Category.id_comp, Category.comp_id]
  have hcomp {x y z : J} (f : x ⟶ y) (g : y ⟶ z) :
      (PB (c.π.app i)).map (b (f ≫ g)) = (PB (c.π.app i)).map (b f ≫ b g) := by
    rw [← cancel_mono (e z).hom]
    simp only [Functor.map_comp, Category.assoc, he, reassoc_of% he]
  obtain ⟨j, p, h₁, h₂⟩ := hc.exists_functor_laws M b hid hcomp
  let E : J ⥤ InvertibleSheaf (F.obj j) :=
    { obj x := (PB (F.map p)).obj (M x)
      map f := (PB (F.map p)).map (b f)
      map_id := h₁
      map_comp := h₂ }
  refine ⟨j, E, ⟨NatIso.ofComponents
    (fun x ↦ (pullbackCompIsoOfEq (c.w p)).app (M x) ≪≫ e x) ?_⟩⟩
  intro x y f
  dsimp only [E, Functor.comp_map, Iso.trans_hom, Iso.app_hom]
  rw [← Functor.comp_map, (pullbackCompIsoOfEq (c.w p)).hom.naturality_assoc, he,
    Category.assoc]

end CategoryTheory.Limits.IsLimit

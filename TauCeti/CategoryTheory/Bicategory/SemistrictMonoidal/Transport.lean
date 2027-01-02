/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Jin-Cheng Guu
-/
module

public import TauCeti.CategoryTheory.Bicategory.SemistrictMonoidal.Functor
public import TauCeti.CategoryTheory.Bicategory.Functor.Pseudofunctor

/-!
# Transport of Gray monoids along inverse strict 2-functors

A semistrict monoidal structure can be transported across strict 2-functors which are inverse
on the nose.  The tensor operations are obtained by applying the inverse functor to the operations
in the target.  Exact inverse equations, rather than a general biequivalence, provide all endpoint
equalities needed by the heterogeneous Gray-monoid laws.

## Main declarations

For strict 2-functors `F : A ⥤ B` and `G : B ⥤ A` with `F.comp G = id A` and `G.comp F = id B`,
where `B` is a Gray monoid:

* `CategoryTheory.StrictPseudofunctor.transportedTensorLeft` and
  `CategoryTheory.StrictPseudofunctor.transportedTensorRight`: left and right tensoring by an
  object, transported to `A`, with their laws for the unit, the object tensor and each other;
* `CategoryTheory.StrictPseudofunctor.transportedTensorator_hom_heq` and
  `CategoryTheory.StrictPseudofunctor.transportedTensorator_roundtrip`: the tensorator of `B`,
  conjugated by the compositors of `G`, is `G.map₂` of the tensorator, and `F` maps it back;
* `CategoryTheory.StrictPseudofunctor.transportSemistrictMonoidal`: the transported Gray-monoid
  structure on `A`, with the projections `transportSemistrictMonoidal_tensorObj` and its
  companions, and `transportSemistrictMonoidal_tensorLeft`/`_tensorRight` identifying its
  fixed-slot functors with the transported tensoring functors;
* `CategoryTheory.StrictPseudofunctor.transportSemistrictMonoidalForward` and
  `CategoryTheory.StrictPseudofunctor.transportSemistrictMonoidalBackward`: `F` and `G` as
  structure-preserving maps, which are mutually inverse.

## References

* J. Baez, M. Neuchl, *Higher dimensional algebra I: braided monoidal 2-categories*,
  Adv. Math. 121 (1996), §2.1.
* P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*,
  Exercise 2.8.8.
-/

public section

universe w₁ w₂ v₁ v₂ u₁ u₂

namespace CategoryTheory.StrictPseudofunctor

open Bicategory TauCeti SemistrictMonoidal

variable {A : Type u₁} [Bicategory.{w₁, v₁} A]
  {B : Type u₂} [Bicategory.{w₂, v₂} B] [SemistrictMonoidal B]
  (F : StrictPseudofunctor A B) (G : StrictPseudofunctor B A)

/-- Left tensoring transported to the source of inverse strict 2-functors. -/
@[expose]
def transportedTensorLeft (a : A) : StrictPseudofunctor A A :=
  (F.comp (tensorLeft (F.obj a))).comp G

/-- Right tensoring transported to the source of inverse strict 2-functors. -/
@[expose]
def transportedTensorRight (b : A) : StrictPseudofunctor A A :=
  (F.comp (tensorRight (F.obj b))).comp G

@[simp]
theorem transportedTensorLeft_obj (a b : A) :
    (F.transportedTensorLeft G a).obj b = G.obj (F.obj a ⊠ F.obj b) := (rfl)

@[simp]
theorem transportedTensorLeft_map (a : A) {b c : A} (f : b ⟶ c) :
    (F.transportedTensorLeft G a).map f = G.map (tensorLeftMap (F.obj a) (F.map f)) := (rfl)

@[simp]
theorem transportedTensorLeft_map₂ (a : A) {b c : A} {f g : b ⟶ c} (η : f ⟶ g) :
    (F.transportedTensorLeft G a).map₂ η = G.map₂ (tensorLeftMap₂ (F.obj a) (F.map₂ η)) := (rfl)

@[simp]
theorem transportedTensorRight_obj (a b : A) :
    (F.transportedTensorRight G b).obj a = G.obj (F.obj a ⊠ F.obj b) := (rfl)

@[simp]
theorem transportedTensorRight_map {a c : A} (f : a ⟶ c) (b : A) :
    (F.transportedTensorRight G b).map f = G.map (tensorRightMap (F.map f) (F.obj b)) := (rfl)

@[simp]
theorem transportedTensorRight_map₂ {a c : A} {f g : a ⟶ c} (η : f ⟶ g) (b : A) :
    (F.transportedTensorRight G b).map₂ η = G.map₂ (tensorRightMap₂ (F.map₂ η) (F.obj b)) :=
  (rfl)

/-- Transported left tensoring by the transported unit is the identity. -/
theorem transportedTensorLeft_tensorUnit (hFG : F.comp G = id A) (hGF : G.comp F = id B) :
    F.transportedTensorLeft G (G.obj tensorUnit) = id A := by
  rw [transportedTensorLeft, F.obj_inverse G hGF, tensorLeft_tensorUnit, comp_id, hFG]

/-- Transported right tensoring by the transported unit is the identity. -/
theorem transportedTensorRight_tensorUnit (hFG : F.comp G = id A) (hGF : G.comp F = id B) :
    F.transportedTensorRight G (G.obj tensorUnit) = id A := by
  rw [transportedTensorRight, F.obj_inverse G hGF, tensorRight_tensorUnit, comp_id, hFG]

/-- Transported left tensoring respects the transported object tensor. -/
theorem transportedTensorLeft_tensorObj (hGF : G.comp F = id B) (a b : A) :
    F.transportedTensorLeft G ((F.transportedTensorLeft G a).obj b) =
      (F.transportedTensorLeft G b).comp (F.transportedTensorLeft G a) := by
  rw [transportedTensorLeft_obj]
  simp only [transportedTensorLeft]
  rw [F.obj_inverse G hGF, tensorLeft_tensorObj]
  simp only [comp_assoc]
  rw [← comp_assoc G F, hGF, id_comp]

/-- Transported right tensoring respects the transported object tensor. -/
theorem transportedTensorRight_tensorObj (hGF : G.comp F = id B) (a b : A) :
    F.transportedTensorRight G ((F.transportedTensorLeft G a).obj b) =
      (F.transportedTensorRight G a).comp (F.transportedTensorRight G b) := by
  rw [transportedTensorLeft_obj]
  simp only [transportedTensorRight]
  rw [F.obj_inverse G hGF, tensorRight_tensorObj]
  simp only [comp_assoc]
  rw [← comp_assoc G F, hGF, id_comp]

/-- Transported left and right tensoring commute. -/
theorem transportedTensorRight_comp_tensorLeft (hGF : G.comp F = id B) (a b : A) :
    (F.transportedTensorRight G b).comp (F.transportedTensorLeft G a) =
      (F.transportedTensorLeft G a).comp (F.transportedTensorRight G b) := by
  simp only [transportedTensorLeft, transportedTensorRight, comp_assoc]
  rw [← comp_assoc G F, hGF, id_comp, ← comp_assoc G F, hGF, id_comp]
  simpa only [comp_assoc] using
    congrArg (fun H : StrictPseudofunctor B B ↦ F.comp (H.comp G))
      (tensorRight_comp_tensorLeft (F.obj a) (F.obj b))

/-- The tensorator of `B` conjugated by the compositors of `G` is heterogeneously equal to its
image under `G`; the two compositors only align its boundaries. -/
theorem transportedTensorator_hom_heq {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :
    ((G.mapComp (tensorLeftMap s g) (tensorRightMap f t')).symm ≪≫
        G.map₂Iso (tensorator f g) ≪≫
      G.mapComp (tensorRightMap f s') (tensorLeftMap t g)).hom ≍
      G.map₂ (tensorator f g).hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    PrelaxFunctor.map₂Iso_hom, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact HEq.rfl

/-- Mapping the conjugated tensorator of `B` along the inverse `F` of `G` recovers the
tensorator. -/
theorem transportedTensorator_roundtrip (hGF : G.comp F = id B) {s t s' t' : B}
    (f : s ⟶ t) (g : s' ⟶ t') :
    F.map₂ ((G.mapComp (tensorLeftMap s g) (tensorRightMap f t')).symm ≪≫
        G.map₂Iso (tensorator f g) ≪≫
      G.mapComp (tensorRightMap f s') (tensorLeftMap t g)).hom ≍
      (tensorator f g).hom :=
  (F.map₂_congr_heq rfl rfl (heq_of_eq (G.map_comp _ _).symm) (heq_of_eq (G.map_comp _ _).symm)
    (G.transportedTensorator_hom_heq f g)).trans (F.map₂_inverse G hGF (tensorator f g).hom)

/-- The tensorator of `B` conjugated by the compositors of `G`. -/
private abbrev conjTensorator {s t s' t' : B} (f : s ⟶ t) (g : s' ⟶ t') :=
  (G.mapComp (tensorLeftMap s g) (tensorRightMap f t')).symm ≪≫
    G.map₂Iso (tensorator f g) ≪≫ G.mapComp (tensorRightMap f s') (tensorLeftMap t g)

/-- The tensorator transported along inverse strict 2-functors, before it is bundled into
`transportSemistrictMonoidal`. -/
private abbrev transportTensorator {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :=
  conjTensorator G (F.map f) (F.map g)

omit [SemistrictMonoidal B] in
/-- Conjugating by the compositors of `G` carries a naturality square for left whiskering in `B`
to the corresponding square in `A`. -/
private theorem conj_whiskerLeft_naturality {x y z w : B} {l : x ⟶ y} {r r' : y ⟶ z}
    {m m' : x ⟶ w} {k : w ⟶ z} {ρ : r ⟶ r'} {σ : m ⟶ m'} {τ : l ≫ r ⟶ m ≫ k}
    {τ' : l ≫ r' ⟶ m' ≫ k} (h : l ◁ ρ ≫ τ' = τ ≫ σ ▷ k) :
    G.map l ◁ G.map₂ ρ ≫ (G.mapComp l r').inv ≫ G.map₂ τ' ≫ (G.mapComp m' k).hom =
      ((G.mapComp l r).inv ≫ G.map₂ τ ≫ (G.mapComp m k).hom) ≫ G.map₂ σ ▷ G.map k := by
  have e := congrArg (fun θ ↦ (G.mapComp l r).inv ≫ G.map₂ θ ≫ (G.mapComp m' k).hom) h
  simpa only [PrelaxFunctor.map₂_comp, G.map₂_whisker_left, G.map₂_whisker_right,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using e

omit [SemistrictMonoidal B] in
/-- Conjugating by the compositors of `G` carries a naturality square for right whiskering in
`B` to the corresponding square in `A`. -/
private theorem conj_whiskerRight_naturality {x y z w : B} {l l' : x ⟶ y} {r : y ⟶ z}
    {m : x ⟶ w} {k k' : w ⟶ z} {ρ : l ⟶ l'} {σ : k ⟶ k'} {τ : l ≫ r ⟶ m ≫ k}
    {τ' : l' ≫ r ⟶ m ≫ k'} (h : ρ ▷ r ≫ τ' = τ ≫ m ◁ σ) :
    G.map₂ ρ ▷ G.map r ≫ (G.mapComp l' r).inv ≫ G.map₂ τ' ≫ (G.mapComp m k').hom =
      ((G.mapComp l r).inv ≫ G.map₂ τ ≫ (G.mapComp m k).hom) ≫ G.map m ◁ G.map₂ σ := by
  have e := congrArg (fun θ ↦ (G.mapComp l r).inv ≫ G.map₂ θ ≫ (G.mapComp m k').hom) h
  simpa only [PrelaxFunctor.map₂_comp, G.map₂_whisker_left, G.map₂_whisker_right,
    Category.assoc, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id] using e

/-- The conjugated tensorator is compatible with composition in the first variable. The
composite is given as `φ` with `hφ : φ = φ₁ ≫ φ₂`, so that it can be instantiated at `F.map`
of a composite. -/
private theorem conjTensorator_comp_left [Bicategory.Strict A] {s t u s' t' : B} {φ : s ⟶ u}
    (φ₁ : s ⟶ t) (φ₂ : t ⟶ u) (ψ : s' ⟶ t') (hφ : φ = φ₁ ≫ φ₂) :
    (conjTensorator G φ ψ).hom =
      G.map (tensorLeftMap s ψ) ◁ eqToHom (by rw [hφ, tensorRightMap_comp, G.map_comp] :
          G.map (tensorRightMap φ t') =
            G.map (tensorRightMap φ₁ t') ≫ G.map (tensorRightMap φ₂ t')) ≫
        (α_ _ _ _).inv ≫ (conjTensorator G φ₁ ψ).hom ▷ G.map (tensorRightMap φ₂ t') ≫
          (α_ _ _ _).hom ≫ G.map (tensorRightMap φ₁ s') ◁ (conjTensorator G φ₂ ψ).hom ≫
            (α_ _ _ _).inv ≫ eqToHom (by rw [hφ, tensorRightMap_comp, G.map_comp] :
              G.map (tensorRightMap φ s') =
                G.map (tensorRightMap φ₁ s') ≫ G.map (tensorRightMap φ₂ s')).symm ▷
              G.map (tensorLeftMap u ψ) := by
  subst hφ
  -- Both sides are `G.map₂` of the two tensorators, whiskered and separated by equality
  -- 2-morphisms, since `A`, `B` and `G` are strict.
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, tensorator_hom_comp_left,
    PrelaxFunctor.map₂_comp, G.map₂_whisker_left, G.map₂_whisker_right,
    PrelaxFunctor.map₂_eqToHom, G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Strict.associator_eqToIso, whiskerLeft_eqToHom, eqToHom_whiskerRight, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- The conjugated tensorator is compatible with composition in the second variable. The
composite is given as `ψ` with `hψ : ψ = ψ₁ ≫ ψ₂`, so that it can be instantiated at `F.map`
of a composite. -/
private theorem conjTensorator_comp_right [Bicategory.Strict A] {s t s' t' u' : B} (φ : s ⟶ t)
    {ψ : s' ⟶ u'} (ψ₁ : s' ⟶ t') (ψ₂ : t' ⟶ u') (hψ : ψ = ψ₁ ≫ ψ₂) :
    (conjTensorator G φ ψ).hom =
      eqToHom (by rw [hψ, tensorLeftMap_comp, G.map_comp] :
          G.map (tensorLeftMap s ψ) =
            G.map (tensorLeftMap s ψ₁) ≫ G.map (tensorLeftMap s ψ₂)) ▷
          G.map (tensorRightMap φ u') ≫
        (α_ _ _ _).hom ≫ G.map (tensorLeftMap s ψ₁) ◁ (conjTensorator G φ ψ₂).hom ≫
          (α_ _ _ _).inv ≫ (conjTensorator G φ ψ₁).hom ▷ G.map (tensorLeftMap t ψ₂) ≫
            (α_ _ _ _).hom ≫ G.map (tensorRightMap φ s') ◁
              eqToHom (by rw [hψ, tensorLeftMap_comp, G.map_comp] :
                G.map (tensorLeftMap t ψ) =
                  G.map (tensorLeftMap t ψ₁) ≫ G.map (tensorLeftMap t ψ₂)).symm := by
  subst hψ
  -- As for `conjTensorator_comp_left`, both sides reduce to whiskered images of tensorators.
  simp only [Iso.trans_hom, Iso.symm_hom, PrelaxFunctor.map₂Iso_hom, tensorator_hom_comp_right,
    PrelaxFunctor.map₂_comp, G.map₂_whisker_left, G.map₂_whisker_right,
    PrelaxFunctor.map₂_eqToHom, G.mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv,
    Strict.associator_eqToIso, whiskerLeft_eqToHom, eqToHom_whiskerRight, whiskerLeft_comp,
    comp_whiskerRight, Category.assoc, eqToHom_trans, eqToHom_trans_assoc]

/-- Heterogeneous congruence for the source `tensorLeftMap s g ≫ tensorRightMap f t'` of a
tensorator. -/
private theorem tensorator_source_congr_heq
    {s t s' t' S T S' T' : B} (hs : s = S) (ht : t = T) (hs' : s' = S') (ht' : t' = T')
    {f : s ⟶ t} {f' : S ⟶ T} {g : s' ⟶ t'} {g' : S' ⟶ T'} (hf : f ≍ f') (hg : g ≍ g') :
    tensorLeftMap s g ≫ tensorRightMap f t' ≍ tensorLeftMap S g' ≫ tensorRightMap f' T' := by
  subst hs ht hs' ht'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

/-- Heterogeneous congruence for the target `tensorRightMap f s' ≫ tensorLeftMap t g` of a
tensorator. -/
private theorem tensorator_target_congr_heq
    {s t s' t' S T S' T' : B} (hs : s = S) (ht : t = T) (hs' : s' = S') (ht' : t' = T')
    {f : s ⟶ t} {f' : S ⟶ T} {g : s' ⟶ t'} {g' : S' ⟶ T'} (hf : f ≍ f') (hg : g ≍ g') :
    tensorRightMap f s' ≫ tensorLeftMap t g ≍ tensorRightMap f' S' ≫ tensorLeftMap T g' := by
  subst hs ht hs' ht'
  obtain rfl := eq_of_heq hf
  obtain rfl := eq_of_heq hg
  rfl

private theorem transport_tensorLeftMap_source (hGF : G.comp F = id B)
    (a : A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    tensorLeftMap (F.obj (G.obj (F.obj a ⊠ F.obj s))) (F.map g) ≫
        tensorRightMap (F.map (G.map (tensorLeftMap (F.obj a) (F.map f)))) (F.obj t') ≍
      tensorLeftMap (F.obj a) (F.map (G.map (tensorLeftMap (F.obj s) (F.map g)) ≫
        G.map (tensorRightMap (F.map f) (F.obj t')))) :=
  (tensorator_source_congr_heq (F.obj_inverse G hGF _) (F.obj_inverse G hGF _) rfl rfl
    (F.map_inverse G hGF _) HEq.rfl).trans
    ((tensorator_tensorLeftMap_source_heq (F.obj a) (F.map f) (F.map g)).trans
      (tensorLeftMap_congr_heq rfl (F.obj_inverse G hGF _) (F.obj_inverse G hGF _)
        (F.map_comp_inverse G hGF _ _)).symm)

private theorem transport_tensorLeftMap_target (hGF : G.comp F = id B)
    (a : A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    tensorRightMap (F.map (G.map (tensorLeftMap (F.obj a) (F.map f)))) (F.obj s') ≫
        tensorLeftMap (F.obj (G.obj (F.obj a ⊠ F.obj t))) (F.map g) ≍
      tensorLeftMap (F.obj a) (F.map (G.map (tensorRightMap (F.map f) (F.obj s')) ≫
        G.map (tensorLeftMap (F.obj t) (F.map g)))) :=
  (tensorator_target_congr_heq (F.obj_inverse G hGF _) (F.obj_inverse G hGF _) rfl rfl
    (F.map_inverse G hGF _) HEq.rfl).trans
    ((tensorator_tensorLeftMap_target_heq (F.obj a) (F.map f) (F.map g)).trans
      (tensorLeftMap_congr_heq rfl (F.obj_inverse G hGF _) (F.obj_inverse G hGF _)
        (F.map_comp_inverse G hGF _ _)).symm)

private theorem transport_tensorator_hom_tensorLeftMap (hGF : G.comp F = id B)
    (a : A) {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    (transportTensorator F G (G.map (tensorLeftMap (F.obj a) (F.map f))) g).hom ≍
      G.map₂ (tensorLeftMap₂ (F.obj a) (F.map₂ (transportTensorator F G f g).hom)) := by
  have has := F.obj_inverse G hGF (F.obj a ⊠ F.obj s)
  have hat := F.obj_inverse G hGF (F.obj a ⊠ F.obj t)
  have hss := F.obj_inverse G hGF (F.obj s ⊠ F.obj s')
  have htt := F.obj_inverse G hGF (F.obj t ⊠ F.obj t')
  have hcell := (tensorator_hom_congr_heq has hat rfl rfl (F.map_inverse G hGF _) HEq.rfl).trans
    ((tensorator_hom_tensorLeftMap (F.obj a) (F.map f) (F.map g)).trans
      (tensorLeftMap₂_congr_heq rfl hss htt (F.map_comp_inverse G hGF _ _)
        (F.map_comp_inverse G hGF _ _)
        (F.transportedTensorator_roundtrip G hGF (F.map f) (F.map g))).symm)
  exact (G.transportedTensorator_hom_heq _ _).trans
    (G.map₂_congr_heq (by rw [has, hss, tensorObj_assoc]) (by rw [hat, htt, tensorObj_assoc])
      (transport_tensorLeftMap_source F G hGF a f g) (transport_tensorLeftMap_target F G hGF a f g)
      hcell)

private theorem transport_tensorRightMap_left_source (hGF : G.comp F = id B)
    {s t : A} (f : s ⟶ t) (a : A) {s' t' : A} (g : s' ⟶ t') :
    tensorLeftMap (F.obj (G.obj (F.obj s ⊠ F.obj a))) (F.map g) ≫
        tensorRightMap (F.map (G.map (tensorRightMap (F.map f) (F.obj a)))) (F.obj t') ≍
      tensorLeftMap (F.obj s) (F.map (G.map (tensorLeftMap (F.obj a) (F.map g)))) ≫
        tensorRightMap (F.map f) (F.obj (G.obj (F.obj a ⊠ F.obj t'))) :=
  (tensorator_source_congr_heq (F.obj_inverse G hGF _) (F.obj_inverse G hGF _) rfl rfl
    (F.map_inverse G hGF _) HEq.rfl).trans
    ((tensorator_tensorRightMap_left_source_heq (F.map f) (F.obj a) (F.map g)).trans
      (tensorator_source_congr_heq rfl rfl (F.obj_inverse G hGF _) (F.obj_inverse G hGF _)
        HEq.rfl (F.map_inverse G hGF _)).symm)

private theorem transport_tensorRightMap_left_target (hGF : G.comp F = id B)
    {s t : A} (f : s ⟶ t) (a : A) {s' t' : A} (g : s' ⟶ t') :
    tensorRightMap (F.map (G.map (tensorRightMap (F.map f) (F.obj a)))) (F.obj s') ≫
        tensorLeftMap (F.obj (G.obj (F.obj t ⊠ F.obj a))) (F.map g) ≍
      tensorRightMap (F.map f) (F.obj (G.obj (F.obj a ⊠ F.obj s'))) ≫
        tensorLeftMap (F.obj t) (F.map (G.map (tensorLeftMap (F.obj a) (F.map g)))) :=
  (tensorator_target_congr_heq (F.obj_inverse G hGF _) (F.obj_inverse G hGF _) rfl rfl
    (F.map_inverse G hGF _) HEq.rfl).trans
    ((tensorator_tensorRightMap_left_target_heq (F.map f) (F.obj a) (F.map g)).trans
      (tensorator_target_congr_heq rfl rfl (F.obj_inverse G hGF _) (F.obj_inverse G hGF _)
        HEq.rfl (F.map_inverse G hGF _)).symm)

private theorem transport_tensorator_hom_tensorRightMap_left (hGF : G.comp F = id B)
    {s t : A} (f : s ⟶ t) (a : A) {s' t' : A} (g : s' ⟶ t') :
    (transportTensorator F G (G.map (tensorRightMap (F.map f) (F.obj a))) g).hom ≍
      (transportTensorator F G f (G.map (tensorLeftMap (F.obj a) (F.map g)))).hom := by
  have hsa := F.obj_inverse G hGF (F.obj s ⊠ F.obj a)
  have hta := F.obj_inverse G hGF (F.obj t ⊠ F.obj a)
  have has := F.obj_inverse G hGF (F.obj a ⊠ F.obj s')
  have hat := F.obj_inverse G hGF (F.obj a ⊠ F.obj t')
  have hcell := (tensorator_hom_congr_heq hsa hta rfl rfl (F.map_inverse G hGF _) HEq.rfl).trans
    ((tensorator_hom_tensorRightMap_left (F.map f) (F.obj a) (F.map g)).trans
      (tensorator_hom_congr_heq rfl rfl has hat HEq.rfl (F.map_inverse G hGF _)).symm)
  exact (G.transportedTensorator_hom_heq _ _).trans
    ((G.map₂_congr_heq (by rw [hsa, has, tensorObj_assoc]) (by rw [hta, hat, tensorObj_assoc])
      (transport_tensorRightMap_left_source F G hGF f a g)
      (transport_tensorRightMap_left_target F G hGF f a g) hcell).trans
      (G.transportedTensorator_hom_heq _ _).symm)

private theorem transport_tensorRightMap_right_source (hGF : G.comp F = id B)
    {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') (a : A) :
    tensorLeftMap (F.obj s) (F.map (G.map (tensorRightMap (F.map g) (F.obj a)))) ≫
        tensorRightMap (F.map f) (F.obj (G.obj (F.obj t' ⊠ F.obj a))) ≍
      tensorRightMap (F.map (G.map (tensorLeftMap (F.obj s) (F.map g)) ≫
        G.map (tensorRightMap (F.map f) (F.obj t')))) (F.obj a) :=
  (tensorator_source_congr_heq rfl rfl (F.obj_inverse G hGF _) (F.obj_inverse G hGF _)
    HEq.rfl (F.map_inverse G hGF _)).trans
    ((tensorator_tensorRightMap_right_source_heq (F.map f) (F.map g) (F.obj a)).trans
      (tensorRightMap_congr_heq (F.obj_inverse G hGF _) (F.obj_inverse G hGF _) rfl
        (F.map_comp_inverse G hGF _ _)).symm)

private theorem transport_tensorRightMap_right_target (hGF : G.comp F = id B)
    {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') (a : A) :
    tensorRightMap (F.map f) (F.obj (G.obj (F.obj s' ⊠ F.obj a))) ≫
        tensorLeftMap (F.obj t) (F.map (G.map (tensorRightMap (F.map g) (F.obj a)))) ≍
      tensorRightMap (F.map (G.map (tensorRightMap (F.map f) (F.obj s')) ≫
        G.map (tensorLeftMap (F.obj t) (F.map g)))) (F.obj a) :=
  (tensorator_target_congr_heq rfl rfl (F.obj_inverse G hGF _) (F.obj_inverse G hGF _)
    HEq.rfl (F.map_inverse G hGF _)).trans
    ((tensorator_tensorRightMap_right_target_heq (F.map f) (F.map g) (F.obj a)).trans
      (tensorRightMap_congr_heq (F.obj_inverse G hGF _) (F.obj_inverse G hGF _) rfl
        (F.map_comp_inverse G hGF _ _)).symm)

private theorem transport_tensorator_hom_tensorRightMap_right (hGF : G.comp F = id B)
    {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') (a : A) :
    (transportTensorator F G f (G.map (tensorRightMap (F.map g) (F.obj a)))).hom ≍
      G.map₂ (tensorRightMap₂ (F.map₂ (transportTensorator F G f g).hom) (F.obj a)) := by
  have hsa := F.obj_inverse G hGF (F.obj s' ⊠ F.obj a)
  have hta := F.obj_inverse G hGF (F.obj t' ⊠ F.obj a)
  have hss := F.obj_inverse G hGF (F.obj s ⊠ F.obj s')
  have htt := F.obj_inverse G hGF (F.obj t ⊠ F.obj t')
  have hcell := (tensorator_hom_congr_heq rfl rfl hsa hta HEq.rfl (F.map_inverse G hGF _)).trans
    ((tensorator_hom_tensorRightMap_right (F.map f) (F.map g) (F.obj a)).trans
      (tensorRightMap₂_congr_heq hss htt rfl (F.map_comp_inverse G hGF _ _)
        (F.map_comp_inverse G hGF _ _)
        (F.transportedTensorator_roundtrip G hGF (F.map f) (F.map g))).symm)
  exact (G.transportedTensorator_hom_heq _ _).trans
    (G.map₂_congr_heq (by rw [hsa, hss, tensorObj_assoc]) (by rw [hta, htt, tensorObj_assoc])
      (transport_tensorRightMap_right_source F G hGF f g a)
      (transport_tensorRightMap_right_target F G hGF f g a) hcell)

/-- Transport a Gray-monoid structure along mutually inverse strict 2-functors. -/
@[instance_reducible, expose]
def transportSemistrictMonoidal (hFG : F.comp G = id A) (hGF : G.comp F = id B) :
    SemistrictMonoidal A where
  toStrict := F.strict_of_comp_eq_id G hFG
  tensorObj a b := G.obj (F.obj a ⊠ F.obj b)
  tensorUnit := G.obj (tensorUnit (B := B))
  tensorLeftMap a _ _ f := G.map (tensorLeftMap (F.obj a) (F.map f))
  tensorRightMap f b := G.map (tensorRightMap (F.map f) (F.obj b))
  tensorLeftMap₂ a _ _ _ _ α := G.map₂ (tensorLeftMap₂ (F.obj a) (F.map₂ α))
  tensorRightMap₂ α b := G.map₂ (tensorRightMap₂ (F.map₂ α) (F.obj b))
  tensorator f g :=
    (G.mapComp _ _).symm ≪≫ G.map₂Iso (tensorator (F.map f) (F.map g)) ≪≫ G.mapComp _ _
  -- The fixed-slot laws are those of the strict 2-functors `transportedTensorLeft` and
  -- `transportedTensorRight`, whose compositors are equalities. Their statements unfold
  -- `transportedTensorLeft` and `transportedTensorRight` to the operations given above.
  tensorLeftMap₂_id a _ _ f := (F.transportedTensorLeft G a).map₂_id f
  tensorLeftMap₂_comp a _ _ _ _ _ α β := (F.transportedTensorLeft G a).map₂_comp α β
  tensorLeftMap_id a b := (F.transportedTensorLeft G a).map_id b
  tensorLeftMap_comp a _ _ _ f g := (F.transportedTensorLeft G a).map_comp f g
  tensorLeftMap₂_whiskerLeft a _ _ _ f _ _ α := by
    have h := (F.transportedTensorLeft G a).map₂_whisker_left f α
    rw [mapComp_eq_eqToIso, mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  tensorLeftMap₂_whiskerRight a _ _ _ _ _ α f := by
    have h := (F.transportedTensorLeft G a).map₂_whisker_right α f
    rw [mapComp_eq_eqToIso, mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  tensorRightMap₂_id f b := (F.transportedTensorRight G b).map₂_id f
  tensorRightMap₂_comp α β b := (F.transportedTensorRight G b).map₂_comp α β
  tensorRightMap_id a b := (F.transportedTensorRight G b).map_id a
  tensorRightMap_comp f g b := (F.transportedTensorRight G b).map_comp f g
  tensorRightMap₂_whiskerLeft f _ _ α b := by
    have h := (F.transportedTensorRight G b).map₂_whisker_left f α
    rw [mapComp_eq_eqToIso, mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  tensorRightMap₂_whiskerRight α f b := by
    have h := (F.transportedTensorRight G b).map₂_whisker_right α f
    rw [mapComp_eq_eqToIso, mapComp_eq_eqToIso, eqToIso.hom, eqToIso.inv] at h
    exact h
  -- The object, unit and interchange laws are components of equalities of strict 2-functors.
  tensorObj_assoc a b c :=
    congrArg (fun H : StrictPseudofunctor A A ↦ H.obj c)
      (F.transportedTensorLeft_tensorObj G hGF a b)
  tensorUnit_tensorObj a :=
    congrArg (fun H : StrictPseudofunctor A A ↦ H.obj a)
      (F.transportedTensorLeft_tensorUnit G hFG hGF)
  tensorObj_tensorUnit a :=
    congrArg (fun H : StrictPseudofunctor A A ↦ H.obj a)
      (F.transportedTensorRight_tensorUnit G hFG hGF)
  tensorLeftMap_tensorUnit f :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (F.transportedTensorLeft_tensorUnit G hFG hGF)
  tensorLeftMap₂_tensorUnit α :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (F.transportedTensorLeft_tensorUnit G hFG hGF)
  tensorRightMap_tensorUnit f :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (F.transportedTensorRight_tensorUnit G hFG hGF)
  tensorRightMap₂_tensorUnit α :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (F.transportedTensorRight_tensorUnit G hFG hGF)
  tensorLeftMap_tensorObj a b _ _ f :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (F.transportedTensorLeft_tensorObj G hGF a b)
  tensorLeftMap₂_tensorObj a b _ _ _ _ α :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (F.transportedTensorLeft_tensorObj G hGF a b)
  tensorLeftMap_tensorRightMap a _ _ f b :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (F.transportedTensorRight_comp_tensorLeft G hGF a b)
  tensorLeftMap₂_tensorRightMap₂ a _ _ _ _ α b :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (F.transportedTensorRight_comp_tensorLeft G hGF a b)
  tensorRightMap_tensorObj f a b :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map f)
      (F.transportedTensorRight_tensorObj G hGF a b)
  tensorRightMap₂_tensorObj α a b :=
    congr_arg_heq (fun H : StrictPseudofunctor A A ↦ H.map₂ α)
      (F.transportedTensorRight_tensorObj G hGF a b)
  -- The tensorator laws are images under `G` of those of `B`.
  tensorator_hom_naturality_left {_ _ _ _} {_ _} α g := by
    exact conj_whiskerLeft_naturality G (tensorator_hom_naturality_left (F.map₂ α) (F.map g))
  tensorator_hom_naturality_right {_ _ _ _} f {_ _} α := by
    exact conj_whiskerRight_naturality G (tensorator_hom_naturality_right (F.map f) (F.map₂ α))
  tensorator_hom_comp_left {_ _ _ _ _} f g h := by
    let := F.strict_of_comp_eq_id G hFG
    exact conjTensorator_comp_left G (F.map f) (F.map g) (F.map h) (F.map_comp f g)
  tensorator_hom_comp_right {_ _ _ _ _} f g h := by
    let := F.strict_of_comp_eq_id G hFG
    exact conjTensorator_comp_right G (F.map f) (F.map g) (F.map h) (F.map_comp g h)
  tensorator_hom_tensorLeftMap a {_ _ _ _} f g := by
    exact transport_tensorator_hom_tensorLeftMap F G hGF a f g
  tensorator_hom_tensorRightMap_left {_ _} f a {_ _} g := by
    exact transport_tensorator_hom_tensorRightMap_left F G hGF f a g
  tensorator_hom_tensorRightMap_right {_ _ _ _} f g a := by
    exact transport_tensorator_hom_tensorRightMap_right F G hGF f g a

section Projections

variable (hFG : F.comp G = id A) (hGF : G.comp F = id B)

@[simp]
theorem transportSemistrictMonoidal_tensorObj (a b : A) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    a ⊠ b = G.obj (F.obj a ⊠ F.obj b) := (rfl)

@[simp]
theorem transportSemistrictMonoidal_tensorUnit :
    letI := F.transportSemistrictMonoidal G hFG hGF
    (tensorUnit : A) = G.obj tensorUnit := (rfl)

@[simp]
theorem transportSemistrictMonoidal_tensorLeftMap (a : A) {b c : A} (f : b ⟶ c) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    tensorLeftMap a f = G.map (tensorLeftMap (F.obj a) (F.map f)) := (rfl)

@[simp]
theorem transportSemistrictMonoidal_tensorRightMap {a c : A} (f : a ⟶ c) (b : A) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    tensorRightMap f b = G.map (tensorRightMap (F.map f) (F.obj b)) := (rfl)

@[simp]
theorem transportSemistrictMonoidal_tensorLeftMap₂ (a : A) {b c : A} {f g : b ⟶ c}
    (η : f ⟶ g) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    tensorLeftMap₂ a η = G.map₂ (tensorLeftMap₂ (F.obj a) (F.map₂ η)) := (rfl)

@[simp]
theorem transportSemistrictMonoidal_tensorRightMap₂ {a c : A} {f g : a ⟶ c} (η : f ⟶ g)
    (b : A) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    tensorRightMap₂ η b = G.map₂ (tensorRightMap₂ (F.map₂ η) (F.obj b)) := (rfl)

-- The two tensorator components are characteristic equations for rewriting, not `simp`
-- lemmas: unfolding both components first would stop `simp` from cancelling
-- `(tensorator f g).hom ≫ (tensorator f g).inv` by `Iso.hom_inv_id`.

/-- The hom of the transported tensorator: the image of the tensorator of `B` under `G`,
conjugated by the compositors of `G`. -/
theorem transportSemistrictMonoidal_tensorator_hom {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    letI := F.transportSemistrictMonoidal G hFG hGF
    (tensorator f g).hom =
      (G.mapComp (tensorLeftMap (F.obj s) (F.map g)) (tensorRightMap (F.map f) (F.obj t'))).inv ≫
        G.map₂ (tensorator (F.map f) (F.map g)).hom ≫
          (G.mapComp (tensorRightMap (F.map f) (F.obj s'))
            (tensorLeftMap (F.obj t) (F.map g))).hom :=
  (rfl)

/-- The inverse of the transported tensorator. -/
theorem transportSemistrictMonoidal_tensorator_inv {s t s' t' : A} (f : s ⟶ t) (g : s' ⟶ t') :
    letI := F.transportSemistrictMonoidal G hFG hGF
    (tensorator f g).inv =
      (G.mapComp (tensorRightMap (F.map f) (F.obj s'))
          (tensorLeftMap (F.obj t) (F.map g))).inv ≫
        G.map₂ (tensorator (F.map f) (F.map g)).inv ≫
          (G.mapComp (tensorLeftMap (F.obj s) (F.map g))
            (tensorRightMap (F.map f) (F.obj t'))).hom :=
  Category.assoc _ _ _

/-- Left tensoring for the transported structure is the transported left tensoring. -/
@[simp]
theorem transportSemistrictMonoidal_tensorLeft (a : A) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    tensorLeft a = F.transportedTensorLeft G a :=
  hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

/-- Right tensoring for the transported structure is the transported right tensoring. -/
@[simp]
theorem transportSemistrictMonoidal_tensorRight (b : A) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    tensorRight b = F.transportedTensorRight G b :=
  hext (fun _ ↦ rfl) (fun _ ↦ HEq.rfl) (fun _ ↦ HEq.rfl)

end Projections

/-- The forward strict 2-functor preserves the Gray-monoid structure transported along its
strict inverse. -/
def transportSemistrictMonoidalForward (hFG : F.comp G = id A) (hGF : G.comp F = id B) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    SemistrictMonoidalFunctor A B := by
  letI := F.transportSemistrictMonoidal G hFG hGF
  exact
    { toStrictPseudofunctor := F
      obj_tensorObj a b := F.obj_inverse G hGF (F.obj a ⊠ F.obj b)
      obj_tensorUnit := F.obj_inverse G hGF tensorUnit
      map_tensorLeftMap a _ _ f := F.map_inverse G hGF (tensorLeftMap (F.obj a) (F.map f))
      map_tensorRightMap f b := F.map_inverse G hGF (tensorRightMap (F.map f) (F.obj b))
      map₂_tensorLeftMap₂ a _ _ _ _ η :=
        F.map₂_inverse G hGF (tensorLeftMap₂ (F.obj a) (F.map₂ η))
      map₂_tensorRightMap₂ η b := F.map₂_inverse G hGF (tensorRightMap₂ (F.map₂ η) (F.obj b))
      map₂_tensorator_hom f g := F.transportedTensorator_roundtrip G hGF (F.map f) (F.map g) }

/-- The strict inverse also preserves the transported Gray-monoid structure. Each law is the
corresponding identity of `B` transported along `hGF : G.comp F = id B`. -/
def transportSemistrictMonoidalBackward (hFG : F.comp G = id A) (hGF : G.comp F = id B) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    SemistrictMonoidalFunctor B A := by
  letI := F.transportSemistrictMonoidal G hFG hGF
  exact
    { toStrictPseudofunctor := G
      obj_tensorObj a b :=
        congrArg (fun H : StrictPseudofunctor B B ↦ G.obj (H.obj a ⊠ H.obj b)) hGF.symm
      obj_tensorUnit := rfl
      map_tensorLeftMap a _ _ f :=
        congr_arg_heq
          (fun H : StrictPseudofunctor B B ↦ G.map (tensorLeftMap (H.obj a) (H.map f))) hGF.symm
      map_tensorRightMap f c :=
        congr_arg_heq
          (fun H : StrictPseudofunctor B B ↦ G.map (tensorRightMap (H.map f) (H.obj c))) hGF.symm
      map₂_tensorLeftMap₂ a _ _ _ _ η :=
        congr_arg_heq
          (fun H : StrictPseudofunctor B B ↦ G.map₂ (tensorLeftMap₂ (H.obj a) (H.map₂ η)))
          hGF.symm
      map₂_tensorRightMap₂ η c :=
        congr_arg_heq
          (fun H : StrictPseudofunctor B B ↦ G.map₂ (tensorRightMap₂ (H.map₂ η) (H.obj c)))
          hGF.symm
      map₂_tensorator_hom f g :=
        (congr_arg_heq
          (fun H : StrictPseudofunctor B B ↦ G.map₂ (tensorator (H.map f) (H.map g)).hom)
          hGF.symm).trans (G.transportedTensorator_hom_heq _ _).symm }

@[simp]
theorem transportSemistrictMonoidalForward_toStrictPseudofunctor (hFG : F.comp G = id A)
    (hGF : G.comp F = id B) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    (F.transportSemistrictMonoidalForward G hFG hGF).toStrictPseudofunctor = F := (rfl)

@[simp]
theorem transportSemistrictMonoidalBackward_toStrictPseudofunctor (hFG : F.comp G = id A)
    (hGF : G.comp F = id B) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    (F.transportSemistrictMonoidalBackward G hFG hGF).toStrictPseudofunctor = G := (rfl)

/-- The two transported structure-preserving maps compose to the identity on the source. -/
@[simp]
theorem transportSemistrictMonoidalForward_comp_transportSemistrictMonoidalBackward
    (hFG : F.comp G = id A) (hGF : G.comp F = id B) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    (F.transportSemistrictMonoidalForward G hFG hGF).comp
        (F.transportSemistrictMonoidalBackward G hFG hGF) =
      SemistrictMonoidalFunctor.id A := by
  let := F.transportSemistrictMonoidal G hFG hGF
  apply SemistrictMonoidalFunctor.ext
  rw [SemistrictMonoidalFunctor.comp_toStrictPseudofunctor,
    transportSemistrictMonoidalForward_toStrictPseudofunctor,
    transportSemistrictMonoidalBackward_toStrictPseudofunctor,
    SemistrictMonoidalFunctor.id_toStrictPseudofunctor]
  exact hFG

/-- The two transported structure-preserving maps compose to the identity on the target. -/
@[simp]
theorem transportSemistrictMonoidalBackward_comp_transportSemistrictMonoidalForward
    (hFG : F.comp G = id A) (hGF : G.comp F = id B) :
    letI := F.transportSemistrictMonoidal G hFG hGF
    (F.transportSemistrictMonoidalBackward G hFG hGF).comp
        (F.transportSemistrictMonoidalForward G hFG hGF) =
      SemistrictMonoidalFunctor.id B := by
  let := F.transportSemistrictMonoidal G hFG hGF
  apply SemistrictMonoidalFunctor.ext
  rw [SemistrictMonoidalFunctor.comp_toStrictPseudofunctor,
    transportSemistrictMonoidalBackward_toStrictPseudofunctor,
    transportSemistrictMonoidalForward_toStrictPseudofunctor,
    SemistrictMonoidalFunctor.id_toStrictPseudofunctor]
  exact hGF

end CategoryTheory.StrictPseudofunctor

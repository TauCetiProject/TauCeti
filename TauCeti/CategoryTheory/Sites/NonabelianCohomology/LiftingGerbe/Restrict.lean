/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.LiftingGerbe.Band
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.RestrictionComparison

/-!
# Restriction of the groupoids of lifts of a torsor

Let `u : E ⥤ C` be a continuous and cocontinuous functor between sites, such as `Over.map f` or
`Over.forget U` for slice sites. For a homomorphism `φ : B ⟶ D` of sheaves of groups on `C` and a
`D`-torsor `P`, `Torsor.LiftingFiber.restrict` sends a lift `(Q, α)` of `P` through `φ` to the
restriction of `Q`, with the restriction of `α` composed with the comparison
`Torsor.mapRestrictCanonicalIso`. These are the restriction functors between the fibres of the
lifting gerbe of `P`.

## Main results

* `Torsor.LiftingFiber.restrict_mapAut_kernelTranslation` and
  `Torsor.LiftingFiber.restrict_mapAut_kernelTranslationEquiv`: restriction commutes with the
  positive band, for the restriction of compatible sections of the kernel.
* `Torsor.LiftingFiber.restrictTrivialIso`: the restriction of the trivial lift is the trivial lift
  of the restricted homomorphism, over the trivialization `Torsor.restrictTrivialIso`.

## References

J. S. Milne, *Étale Cohomology*, IV §2, p. 9, for the lifting gerbe with its kernel band.
-/

public noncomputable section

open CategoryTheory Opposite

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf.Torsor.LiftingFiber

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {E : Type u₂} [Category.{v₂} E] (K : GrothendieckTopology E)
  (u : E ⥤ C) [u.IsContinuous K J] [u.IsCocontinuous K J]
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
  {A B D : Sheaf J GrpCat.{w}}

/-- Restriction of lifts along a continuous and cocontinuous functor `u`: a lift `(Q, α)` of `P`
through `φ` restricts to a lift of the restriction of `P` through the restriction of `φ`.

The body is exposed because the torsor underlying the restricted lift is, by definition, the
restriction of `Q`: the statements of `restrict_map_left` and `toMap_restrict_obj_hom` rely on it.
Use these lemmas rather than unfolding it. -/
@[expose] def restrict (φ : B ⟶ D) (P : Torsor D) :
    LiftingFiber φ P ⥤ LiftingFiber ((u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)
      (P.restrict K u) where
  obj L := CostructuredArrow.mk
    ((L.left.mapRestrictCanonicalIso u φ).hom ≫ Torsor.restrictMap K u L.hom)
  map {L M} f := CostructuredArrow.homMk (Torsor.restrictMap K u f.left) (by
    -- `(mapFunctor φ).obj` and `Torsor.map φ` are only definitionally equal, so `rw` cannot
    -- match these lemmas and they are applied by unification.
    exact (mapRestrictCanonicalIso_hom_naturality_assoc u L.left φ f.left _).trans <|
      (Category.assoc _ _ _).trans <| congrArg (_ ≫ ·) <|
        (restrictMap_comp K u _ _).symm.trans (congrArg (restrictMap K u) (CostructuredArrow.w f)))
  map_id L := by ext1; ext1; simp
  map_comp {_ _ _} f g := by ext1; ext1; simp

variable {φ : B ⟶ D} {P : Torsor D}

/-- The torsor underlying a restricted lift is the restricted torsor. -/
@[simp]
lemma restrict_obj_left (L : LiftingFiber φ P) :
    ((restrict K u φ P).obj L).left = L.left.restrict K u := (rfl)

/-- The arrow underlying the restriction of an arrow of lifts is the restricted arrow. -/
@[simp]
lemma restrict_map_left {L M : LiftingFiber φ P} (f : L ⟶ M) :
    ((restrict K u φ P).map f).left = Torsor.restrictMap K u f.left := (rfl)

/-- The structure isomorphism of a restricted lift is the canonical comparison followed by the
restriction of the structure isomorphism. -/
lemma restrict_obj_hom (L : LiftingFiber φ P) :
    ((restrict K u φ P).obj L).hom =
      (L.left.mapRestrictCanonicalIso u φ).hom ≫ Torsor.restrictMap K u L.hom := (rfl)

/-- The structure isomorphism of a restricted lift, on the image of the restricted torsor, is the
restriction of the structure isomorphism of the lift. -/
@[reassoc (attr := simp)]
lemma toMap_restrict_obj_hom (L : LiftingFiber φ P) :
    (L.left.restrict K u).toMap ((u.sheafPushforwardContinuous GrpCat.{w} K J).map φ) ≫
        ((restrict K u φ P).obj L).hom.hom =
      (u.sheafPushforwardContinuous (Type w) K J).map (L.left.toMap φ ≫ L.hom.hom) := by
  rw [restrict_obj_hom]
  -- The restricted sheaf is only definitionally the pushforward of the sheaf, so `restrictMap_hom`
  -- and `Functor.map_comp` are applied by unification rather than by `rw`.
  exact (L.left.toMap_mapRestrictCanonicalIso_hom_assoc u φ _).trans
    ((congrArg (_ ≫ ·) (restrictMap_hom K u L.hom)).trans (Functor.map_comp _ _ _).symm)

/-- On sections, the structure isomorphism of a restricted lift sends the image of `q` to the value
of the structure isomorphism of the lift at the image of `q`. -/
lemma restrict_obj_hom_app_toMap (L : LiftingFiber φ P) (U : Eᵒᵖ)
    (q : L.left.sheaf.obj.obj (u.op.obj U)) :
    ((restrict K u φ P).obj L).hom.hom.hom.app U
        (((L.left.restrict K u).toMap
          ((u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)).hom.app U q) =
      L.hom.hom.hom.app (u.op.obj U) ((L.left.toMap φ).hom.app (u.op.obj U) q) :=
  congrArg (fun k ↦ k.hom.app U q) (toMap_restrict_obj_hom K u L)

section Band

variable {i : A ⟶ B} [∀ U, IsMulCommutative (B.obj.obj U)]
  (hi : ∀ U, Function.Injective (i.hom.app U))
  (hle : ∀ U, (i.hom.app U).hom.range ≤ (φ.hom.app U).hom.ker)
  (hker : ∀ U, (i.hom.app U).hom.range = (φ.hom.app U).hom.ker)
  (L : LiftingFiber φ P) (a : (A.obj ⋙ forget GrpCat).sections)

/-- Restriction sends the positive translation of a lift by a kernel section to the positive
translation of the restricted lift by the restricted section. -/
@[simp]
lemma restrict_map_kernelTranslationHom :
    (restrict K u φ P).map (kernelTranslationHom hle L a) =
      kernelTranslationHom (i := (u.sheafPushforwardContinuous GrpCat.{w} K J).map i)
        (φ := (u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)
        (fun U ↦ hle (u.op.obj U)) ((restrict K u φ P).obj L)
        (GrpCat.sectionsPrecomp u.op a) :=
  CostructuredArrow.hom_ext _ _ <| by
    simp only [restrict_map_left, kernelTranslationHom_left, restrictMap_translationHom,
      ← GrpCat.sectionsMap_whiskerLeft_sectionsPrecomp]
    -- The right side is `kernelTranslationHom_left` for the restricted lift, up to the
    -- definitional equality `(u.sheafPushforwardContinuous _ K J).map i = whiskerLeft u.op i`.
    exact (kernelTranslationHom_left (i := (u.sheafPushforwardContinuous GrpCat.{w} K J).map i)
      (φ := (u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)
      (fun U ↦ hle (u.op.obj U)) ((restrict K u φ P).obj L) (GrpCat.sectionsPrecomp u.op a)).symm

/-- Restriction of lifts commutes with the positive action of kernel sections on automorphisms. -/
@[simp]
lemma restrict_mapAut_kernelTranslation :
    (restrict K u φ P).mapAut L (kernelTranslation hle L a) =
      kernelTranslation (i := (u.sheafPushforwardContinuous GrpCat.{w} K J).map i)
        (φ := (u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)
        (fun U ↦ hle (u.op.obj U)) ((restrict K u φ P).obj L)
        (GrpCat.sectionsPrecomp u.op a) :=
  -- `simp`/`rw` with `kernelTranslation_asIso_hom` does not fire on the restricted lift, since
  -- `(u.sheafPushforwardContinuous _ K J).map i` only definitionally equals `whiskerLeft u.op i`;
  -- the lemma is therefore instantiated explicitly and applied by unification.
  Aut.ext <| Iso.ext <|
    (congrArg (restrict K u φ P).map (kernelTranslation_asIso_hom hle L a)).trans <|
    (restrict_map_kernelTranslationHom K u hle L a).trans
    (kernelTranslation_asIso_hom (i := (u.sheafPushforwardContinuous GrpCat.{w} K J).map i)
      (φ := (u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)
      (fun U ↦ hle (u.op.obj U)) ((restrict K u φ P).obj L)
      (GrpCat.sectionsPrecomp u.op a)).symm

/-- Restriction of lifts commutes with the identification of their automorphisms with the
kernel sections. -/
lemma restrict_mapAut_kernelTranslationEquiv :
    (restrict K u φ P).mapAut L (kernelTranslationEquiv hi hker L a) =
      kernelTranslationEquiv (i := (u.sheafPushforwardContinuous GrpCat.{w} K J).map i)
        (φ := (u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)
        (fun U ↦ hi (u.op.obj U)) (fun U ↦ hker (u.op.obj U)) ((restrict K u φ P).obj L)
        (GrpCat.sectionsPrecomp u.op a) := by
  rw [kernelTranslationEquiv_apply, restrict_mapAut_kernelTranslation]
  -- `rw [kernelTranslationEquiv_apply]` cannot rewrite the right side: its `i` and `φ` are the
  -- pushforwards, which only definitionally equal `whiskerLeft u.op i` and `whiskerLeft u.op φ`.
  -- The lemma is therefore instantiated explicitly and closes the goal by unification.
  exact (kernelTranslationEquiv_apply (i := (u.sheafPushforwardContinuous GrpCat.{w} K J).map i)
    (φ := (u.sheafPushforwardContinuous GrpCat.{w} K J).map φ)
    (fun U ↦ hi (u.op.obj U)) (fun U ↦ hker (u.op.obj U)) ((restrict K u φ P).obj L)
    (GrpCat.sectionsPrecomp u.op a)).symm

end Band

variable (φ) in
/-- Over the trivialization of the restricted trivial torsor, the restriction of the trivial lift
is the trivial lift of the restricted homomorphism. -/
def restrictTrivialIso :
    (CostructuredArrow.map (Torsor.restrictTrivialIso K u D).hom).obj
        ((restrict K u φ (Torsor.trivial D)).obj (trivial φ)) ≅
      trivial ((u.sheafPushforwardContinuous GrpCat.{w} K J).map φ) :=
  CostructuredArrow.isoMk (Torsor.restrictTrivialIso K u B) (by
    apply map_hom_ext
    let φ' := (u.sheafPushforwardContinuous GrpCat.{w} K J).map φ
    -- Both composites send a section `b` of the restriction of `B` to `φ b`. The torsors involved
    -- are only definitionally equal (`(mapFunctor φ').obj` and `Torsor.map φ'`, the restricted
    -- trivial torsor and the trivial torsor of the restriction), so `simp` cannot rewrite with
    -- `toMap_mapFunctor_map` or `toMap_restrict_obj_hom`: they are applied by unification.
    refine (toMap_mapFunctor_map_assoc φ' (Torsor.restrictTrivialIso K u B).hom _).trans
      (Eq.trans ?_ (toMap_restrict_obj_hom_assoc K u (trivial φ) _).symm)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toMap_trivial_hom φ')).trans
      (Eq.trans ?_ (congrArg (fun k ↦ (u.sheafPushforwardContinuous (Type w) K J).map k ≫ _)
        (toMap_trivial_hom φ).symm)))
    ext U b
    exact (congrArg (φ'.hom.app U) (restrictTrivialIso_hom_hom_app K u U b)).trans
      (restrictTrivialIso_hom_hom_app K u U (φ.hom.app (u.op.obj U) b)).symm)

/-- The isomorphism from the restricted trivial lift is the trivialization of the restricted
trivial torsor. -/
@[simp]
lemma restrictTrivialIso_hom_left :
    (restrictTrivialIso K u φ).hom.left = (Torsor.restrictTrivialIso K u B).hom := (rfl)

end CategoryTheory.Sheaf.Torsor.LiftingFiber

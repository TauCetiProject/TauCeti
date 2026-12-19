/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

/-!
# Restriction of torsors is a symmetric monoidal functor

Let `G` be a sheaf of groups with commutative groups of sections on a site `(D, K)`, and let
`u : C ⥤ D` be a continuous and cocontinuous functor from a site `(C, J)`. The restriction of
torsors `Torsor.restrictFunctor J u G` commutes with the contracted product: for `G`-torsors `P`
and `Q`, the classes `[p, q]` give an isomorphism of torsors `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q`
(`Torsor.restrictMulIso`), natural in `P` and `Q`. It is compatible with the associativity, the
commutativity and the unit isomorphisms of the contracted product, the latter through
`Torsor.restrictTrivialIso`, so it makes `Torsor.restrictFunctor J u G` a braided monoidal functor
for the symmetric monoidal structures of the contracted product.

For a sheaf of groups `G` on `(C, J)` with commutative groups of sections and `a : V ⟶ U`, the
pullback `Torsor.overMapPullback a` of the pseudofunctor of torsors
`CategoryTheory.Sheaf.torsorPseudofunctor G` is by definition the restriction of torsors along
`Over.map a`, so it is a braided monoidal functor, and the isomorphisms
`Torsor.overMapPullbackId` and `Torsor.overMapPullbackCompSymm` of the pseudofunctor are monoidal.
This is what makes the contracted product of torsors compatible with the pullbacks of the stack of
torsors, as needed for the action of a torsor on the stack of torsors by contracted product.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.restrictMulIso`: the isomorphism `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q`,
  `[p, q] ↦ [p, q]`, with its naturality `Torsor.restrictMulIso_hom_naturality` and its
  compatibility with the coherence isomorphisms (`Torsor.restrictMulIso_inv_mulAssocIso`,
  `Torsor.restrictMulIso_inv_mulCommIso`, `Torsor.restrictMulIso_inv_trivialMulIso` and
  `Torsor.restrictMulIso_inv_mulTrivialIso`).
* The instances `Functor.Monoidal (Torsor.restrictFunctor J u G)` and
  `Functor.Braided (Torsor.restrictFunctor J u G)`, with `Torsor.restrictFunctor_μ`,
  `Torsor.restrictFunctor_ε`, `Torsor.restrictFunctor_δ` and `Torsor.restrictFunctor_η`.
* The instances `Functor.Braided (Torsor.overMapPullback a)`,
  `NatTrans.IsMonoidal (Torsor.overMapPullbackId G U).hom` and
  `NatTrans.IsMonoidal (Torsor.overMapPullbackCompSymm G a b ab h).hom`.
* Checks: `Torsor.restrictMulIso_hom_mulMap_trivialMulIso` on two trivial torsors, and
  `Torsor.restrictMulIso_eq_of_subsingleton`: for a sheaf of trivial groups, `restrictMulIso` is
  the only such isomorphism.

## References

* L. Breen, *On the classification of 2-gerbes and 2-stacks*, Astérisque 225 (1994),
  Proposition 2.14, and M. Groechenig, D. Wyss and P. Ziegler, *Mirror symmetry for moduli of
  Higgs bundles via p-adic integration*, Invent. Math. 221 (2020), §2.2.1, where torsors under an
  abelian band act by contracted product, compatibly with restriction.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

universe w v₁ v₂ u₁ u₂

namespace CategoryTheory.Sheaf.Torsor

section Restrict

variable {C : Type u₁} [Category.{v₁} C] (J : GrothendieckTopology C)
  {D : Type u₂} [Category.{v₂} D] {K : GrothendieckTopology D}
  [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify K (Type w)] [K.WEqualsLocallyBijective (Type w)]
  (u : C ⥤ D) [u.IsContinuous J K] [u.IsCocontinuous J K]
  {G : Sheaf K GrpCat.{w}} [∀ U, IsMulCommutative (G.obj.obj U)]

/-- The morphism of sheaves `u_* P × u_* Q ⟶ u_*(P ∧ Q)`, `(p, q) ↦ [p, q]`. -/
private def restrictToMul (P Q : Torsor G) :
    (P.restrict J u).sheaf ⊗ (Q.restrict J u).sheaf ⟶ ((P.mul Q).restrict J u).sheaf :=
  ObjectProperty.homMk
    { app U := ↾fun x ↦ mulMk (P := P) (Q := Q) (U := u.op.obj U) x.1 x.2
      naturality U V f := by
        ext x
        exact (map_mulMk (u.op.map f) x.1 x.2).symm }

/-- The contracted product commutes with restriction: `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q`, sending the
class `[p, q]` of two sections over `u(U)` to the class `[p, q]` of the same sections, seen as
sections of the restrictions over `U` (`restrictMulIso_hom_hom_hom_app_mulMk`). -/
def restrictMulIso (P Q : Torsor G) :
    (P.mul Q).restrict J u ≅ (P.restrict J u).mul (Q.restrict J u) :=
  (asIso (mulLift (restrictToMul J u P Q)
    (fun U a p q ↦ mulMk_smul_left (P := P) (Q := Q) (U := u.op.obj U) a p q)
    (fun U a p q ↦ mulMk_smul_right (P := P) (Q := Q) (U := u.op.obj U) a p q))).symm

/-- The inverse of the isomorphism `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` sends `[p, q]` to `[p, q]`. Here
`p` and `q` are sections of `P` and `Q` over `u(U)`, that is, sections of their restrictions over
`U`. It is not a `simp` lemma, because `Torsor.restrict_sheaf` rewrites the type of the sections
of the restrictions in its left-hand side. -/
lemma restrictMulIso_inv_hom_hom_app_mulMk (P Q : Torsor G) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj (u.op.obj U)) (q : Q.sheaf.obj.obj (u.op.obj U)) :
    (restrictMulIso J u P Q).inv.hom.hom.app U
        (mulMk (P := P.restrict J u) (Q := Q.restrict J u) (U := U) p q) =
      mulMk p q := by
  rw [restrictMulIso, Iso.symm_inv, asIso_hom]
  exact mulLift_hom_app_mulMk _ _ _ _ _

/-- The isomorphism `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` sends `[p, q]` to `[p, q]`. Here `p` and `q` are
sections of `P` and `Q` over `u(U)`, that is, sections of their restrictions over `U`. It is not a
`simp` lemma, for the reason given at `restrictMulIso_inv_hom_hom_app_mulMk`. -/
lemma restrictMulIso_hom_hom_hom_app_mulMk (P Q : Torsor G) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj (u.op.obj U)) (q : Q.sheaf.obj.obj (u.op.obj U)) :
    (restrictMulIso J u P Q).hom.hom.hom.app U (mulMk p q) =
      mulMk (P := P.restrict J u) (Q := Q.restrict J u) (U := U) p q :=
  injective_app (restrictMulIso J u P Q).inv U ((Iso.torsor_hom_inv_id_apply _ _).trans
    (restrictMulIso_inv_hom_hom_app_mulMk J u P Q p q).symm)

variable {P P' Q Q' : Torsor G}

-- The sections of a restricted torsor over `U` are by definition its sections over `u(U)`, but not
-- reducibly so, and the elementwise computations below apply the lemmas on the classes `[p, q]`
-- of the restricted torsors and of the torsors themselves to the same sections at these two
-- types. The rewrites across this identification therefore use `erw`.

/-- The inverse of the isomorphism `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` is natural in `P` and `Q`. -/
@[reassoc]
lemma restrictMulIso_inv_naturality (f : P ⟶ P') (g : Q ⟶ Q') :
    mulMap (restrictMap J u f) (restrictMap J u g) ≫ (restrictMulIso J u P' Q').inv =
      (restrictMulIso J u P Q).inv ≫ restrictMap J u (mulMap f g) :=
  mul_hom_ext fun U p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, mulMap_hom_app_mulMk]
    erw [restrictMulIso_inv_hom_hom_app_mulMk, restrictMulIso_inv_hom_hom_app_mulMk,
      restrictMap_hom_hom_app J u (mulMap f g), mulMap_hom_app_mulMk, restrictMap_hom_hom_app J u f,
      restrictMap_hom_hom_app J u g]

/-- The isomorphism `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` is natural in `P` and `Q`. -/
@[reassoc]
lemma restrictMulIso_hom_naturality (f : P ⟶ P') (g : Q ⟶ Q') :
    restrictMap J u (mulMap f g) ≫ (restrictMulIso J u P' Q').hom =
      (restrictMulIso J u P Q).hom ≫ mulMap (restrictMap J u f) (restrictMap J u g) := by
  rw [← Iso.inv_comp_eq, ← restrictMulIso_inv_naturality_assoc, Iso.inv_hom_id, Category.comp_id]

variable (P Q R : Torsor G)

/-- The isomorphisms `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` are compatible with the associativity
isomorphisms of the contracted product. -/
@[reassoc]
lemma restrictMulIso_inv_mulAssocIso :
    mulMap (restrictMulIso J u P Q).inv (𝟙 (R.restrict J u)) ≫
        (restrictMulIso J u (P.mul Q) R).inv ≫ restrictMap J u (mulAssocIso P Q R).hom =
      (mulAssocIso (P.restrict J u) (Q.restrict J u) (R.restrict J u)).hom ≫
        mulMap (𝟙 (P.restrict J u)) (restrictMulIso J u Q R).inv ≫
          (restrictMulIso J u P (Q.mul R)).inv :=
  mul_mul_hom_ext fun U p q r ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, mulMap_hom_app_mulMk, id_hom,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, types_id_apply,
      mulAssocIso_hom_hom_hom_app_mulMk]
    erw [restrictMulIso_inv_hom_hom_app_mulMk, restrictMulIso_inv_hom_hom_app_mulMk,
      restrictMulIso_inv_hom_hom_app_mulMk, restrictMulIso_inv_hom_hom_app_mulMk,
      restrictMap_hom_hom_app, mulAssocIso_hom_hom_hom_app_mulMk]

variable {P Q R}

/-- The isomorphisms `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` are compatible with the commutativity
isomorphisms of the contracted product. -/
@[reassoc]
lemma restrictMulIso_inv_mulCommIso :
    (restrictMulIso J u P Q).inv ≫ restrictMap J u (mulCommIso P Q).hom =
      (mulCommIso (P.restrict J u) (Q.restrict J u)).hom ≫ (restrictMulIso J u Q P).inv :=
  mul_hom_ext fun U p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, mulCommIso_hom_hom_hom_app_mulMk]
    erw [restrictMulIso_inv_hom_hom_app_mulMk, restrictMulIso_inv_hom_hom_app_mulMk,
      restrictMap_hom_hom_app, mulCommIso_hom_hom_hom_app_mulMk]

variable (P)

/-- The isomorphisms `u_*(G ∧ P) ≅ u_* G ∧ u_* P` and `Torsor.restrictTrivialIso` are compatible
with the left unit isomorphisms `Torsor.trivialMulIso`. -/
@[reassoc]
lemma restrictMulIso_inv_trivialMulIso :
    mulMap (restrictTrivialIso J u G).inv (𝟙 (P.restrict J u)) ≫
        (restrictMulIso J u (trivial G) P).inv ≫ restrictMap J u (trivialMulIso P).hom =
      (trivialMulIso (P.restrict J u)).hom :=
  mul_hom_ext fun U a p ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, mulMap_hom_app_mulMk, id_hom,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, types_id_apply,
      trivialMulIso_hom_hom_hom_app_mulMk]
    erw [restrictTrivialIso_inv_hom_hom_app, restrictMulIso_inv_hom_hom_app_mulMk,
      restrictMap_hom_hom_app, trivialMulIso_hom_hom_hom_app_mulMk]
    rfl

/-- The isomorphisms `u_*(P ∧ G) ≅ u_* P ∧ u_* G` and `Torsor.restrictTrivialIso` are compatible
with the right unit isomorphisms `Torsor.mulTrivialIso`. -/
@[reassoc]
lemma restrictMulIso_inv_mulTrivialIso :
    mulMap (𝟙 (P.restrict J u)) (restrictTrivialIso J u G).inv ≫
        (restrictMulIso J u P (trivial G)).inv ≫ restrictMap J u (mulTrivialIso P).hom =
      (mulTrivialIso (P.restrict J u)).hom :=
  mul_hom_ext fun U p a ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, mulMap_hom_app_mulMk, id_hom,
      ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, types_id_apply,
      mulTrivialIso_hom_hom_hom_app_mulMk]
    erw [restrictTrivialIso_inv_hom_hom_app, restrictMulIso_inv_hom_hom_app_mulMk,
      restrictMap_hom_hom_app, mulTrivialIso_hom_hom_hom_app_mulMk]
    rfl

/-- On two trivial torsors, `Torsor.restrictMulIso` followed by the trivializations
`Torsor.restrictTrivialIso` of the restrictions and by `Torsor.trivialMulIso` is the restriction
of `Torsor.trivialMulIso` followed by `Torsor.restrictTrivialIso`. -/
theorem restrictMulIso_hom_mulMap_trivialMulIso :
    (restrictMulIso J u (trivial G) (trivial G)).hom ≫
        mulMap (restrictTrivialIso J u G).hom (restrictTrivialIso J u G).hom ≫
          (trivialMulIso (trivial _)).hom =
      restrictMap J u (trivialMulIso (trivial G)).hom ≫ (restrictTrivialIso J u G).hom := by
  have h := trivialMulIso_hom_naturality (restrictTrivialIso J u G).hom
  rw [← restrictMulIso_inv_trivialMulIso J u (trivial G)] at h
  -- Split `mulMap η η` as `mulMap η 𝟙 ≫ mulMap 𝟙 η`, move `η` past the left unit isomorphism by
  -- its naturality, and cancel with the compatibility `restrictMulIso_inv_trivialMulIso`.
  have e : mulMap (restrictTrivialIso J u G).hom (restrictTrivialIso J u G).hom =
      mulMap (restrictTrivialIso J u G).hom (𝟙 _) ≫
        mulMap (𝟙 _) (restrictTrivialIso J u G).hom := by
    rw [← mulMap_comp, Category.comp_id, Category.id_comp]
  rw [e, Category.assoc, h]
  simp [← mulMap_comp_assoc]

variable {P} in
/-- For a sheaf of trivial groups, `Torsor.restrictMulIso` is the only isomorphism
`u_*(P ∧ Q) ≅ u_* P ∧ u_* Q`: two sections of a torsor under a trivial group over the same
object agree. -/
theorem restrictMulIso_eq_of_subsingleton [∀ U, Subsingleton (G.obj.obj U)]
    (e : (P.mul Q).restrict J u ≅ (P.restrict J u).mul (Q.restrict J u)) :
    restrictMulIso J u P Q = e := by
  ext U x
  let G' := (u.sheafPushforwardContinuous GrpCat.{w} J K).obj G
  have : Subsingleton (G'.obj.obj U) := inferInstanceAs (Subsingleton (G.obj.obj (u.op.obj U)))
  obtain ⟨g, hg⟩ := MulAction.exists_smul_eq (G'.obj.obj U)
    ((restrictMulIso J u P Q).hom.hom.hom.app U x) (e.hom.hom.hom.app U x)
  rw [Subsingleton.elim g 1, one_smul] at hg
  exact hg

variable (G)

/-- Restriction of torsors along a continuous and cocontinuous functor is a monoidal functor for
the contracted product: its structure isomorphisms are `Torsor.restrictTrivialIso` and
`Torsor.restrictMulIso` (`Torsor.restrictFunctor_ε` and `Torsor.restrictFunctor_μ`). -/
instance : (restrictFunctor J u G).Monoidal :=
  letI : (restrictFunctor J u G).LaxMonoidal := .ofTensorHom (restrictTrivialIso J u G).inv
    (fun P Q ↦ (restrictMulIso J u P Q).inv) (fun f g ↦ restrictMulIso_inv_naturality J u f g)
    (fun P Q R ↦ restrictMulIso_inv_mulAssocIso J u P Q R)
    (fun P ↦ (restrictMulIso_inv_trivialMulIso J u P).symm)
    (fun P ↦ (restrictMulIso_inv_mulTrivialIso J u P).symm)
  .ofLaxMonoidal _

/-- The tensorator of the restriction of torsors is the inverse of `Torsor.restrictMulIso`. -/
@[simp]
lemma restrictFunctor_μ (P Q : Torsor G) :
    Functor.LaxMonoidal.μ (restrictFunctor J u G) P Q = (restrictMulIso J u P Q).inv :=
  (rfl)

/-- The unit morphism of the restriction of torsors is the inverse of
`Torsor.restrictTrivialIso`. -/
@[simp]
lemma restrictFunctor_ε :
    Functor.LaxMonoidal.ε (restrictFunctor J u G) = (restrictTrivialIso J u G).inv :=
  (rfl)

/-- The inverse of the tensorator of the restriction of torsors is `Torsor.restrictMulIso`. -/
@[simp]
lemma restrictFunctor_δ (P Q : Torsor G) :
    Functor.OplaxMonoidal.δ (restrictFunctor J u G) P Q = (restrictMulIso J u P Q).hom :=
  (cancel_epi (Functor.LaxMonoidal.μ (restrictFunctor J u G) P Q)).1
    ((Functor.Monoidal.μ_δ _ P Q).trans (restrictMulIso J u P Q).inv_hom_id.symm)

/-- The inverse of the unit morphism of the restriction of torsors is
`Torsor.restrictTrivialIso`. -/
@[simp]
lemma restrictFunctor_η :
    Functor.OplaxMonoidal.η (restrictFunctor J u G) = (restrictTrivialIso J u G).hom :=
  (cancel_epi (Functor.LaxMonoidal.ε (restrictFunctor J u G))).1
    ((Functor.Monoidal.ε_η _).trans (restrictTrivialIso J u G).inv_hom_id.symm)

/-- Restriction of torsors along a continuous and cocontinuous functor is a braided, indeed
symmetric, monoidal functor: `Torsor.restrictMulIso` is compatible with the commutativity
isomorphisms `Torsor.mulCommIso`. -/
instance : (restrictFunctor J u G).Braided where
  braided _ _ := restrictMulIso_inv_mulCommIso J u

end Restrict

section Over

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  [∀ V : C, HasWeakSheafify (J.over V) (Type w)]
  [∀ V : C, (J.over V).WEqualsLocallyBijective (Type w)]
  {G : Sheaf J GrpCat.{w}} [∀ U, IsMulCommutative (G.obj.obj U)] {U V W : C}

/-- The pullback of torsors along `a : V ⟶ U` is a braided monoidal functor for the contracted
product: it is the restriction of torsors along `Over.map a`. -/
instance (a : V ⟶ U) : (overMapPullback (G := G) a).Braided :=
  inferInstanceAs (restrictFunctor (J.over V) (Over.map a) (G.over U)).Braided

/-- The tensorator of the pullback of torsors along `a` is the inverse of `Torsor.restrictMulIso`
for `Over.map a`. -/
@[simp]
lemma overMapPullback_μ (a : V ⟶ U) (P Q : Torsor (G.over U)) :
    Functor.LaxMonoidal.μ (overMapPullback a) P Q =
      (restrictMulIso (J.over V) (Over.map a) P Q).inv :=
  (rfl)

/-- The unit morphism of the pullback of torsors along `a` is the inverse of
`Torsor.restrictTrivialIso` for `Over.map a`. -/
@[simp]
lemma overMapPullback_ε (a : V ⟶ U) :
    Functor.LaxMonoidal.ε (overMapPullback (G := G) a) =
      (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).inv :=
  (rfl)

variable (G) in
/-- The identification of the pullback of torsors along an identity with the identity functor is
monoidal. -/
instance (U : C) : NatTrans.IsMonoidal (overMapPullbackId G U).hom where
  -- Both sides send a section `g` of the trivial torsor to `g`: the unit morphism is the identity
  -- on sections, and so is the restriction of `G` along a morphism of `Over U` whose underlying
  -- morphism is an identity.
  unit := by
    ext X g
    exact (congrArg (((overMapPullbackId G U).hom.app (trivial _)).hom.hom.app X)
      (restrictTrivialIso_inv_hom_hom_app (J.over U) (Over.map (𝟙 U)) (G := G.over U) X g)).trans
        ((congrArg (fun k ↦ k.hom.app X g) (overMapPullbackId_hom_app_hom U (trivial _))).trans
          ((congrArg (fun k ↦ k g) (GrothendieckTopology.overMapPullbackId_hom_app_hom_app J
            (Type w) U (trivial (G.over U)).sheaf X)).trans
              (over_obj_map_apply_of_left_eq_id G ((Over.mapId U).inv.app X.unop) rfl g)))
  tensor P Q := mul_hom_ext fun X p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, Functor.LaxMonoidal.id_μ, tensorHom_eq_mulMap,
      overMapPullbackId_hom_app_hom, id_hom, ObjectProperty.FullSubcategory.id_hom,
      NatTrans.id_app, types_id_apply]
    -- Both sides are `[p, q]` restricted along `Over.mapId`; `erw` crosses the identification of
    -- the sections of the restricted torsors with those of the torsors.
    erw [NatTrans.comp_app, ConcreteCategory.comp_apply, overMapPullback_μ,
      restrictMulIso_inv_hom_hom_app_mulMk, mulMap_hom_app_mulMk,
      GrothendieckTopology.overMapPullbackId_hom_app_hom_app, map_mulMk,
      overMapPullbackId_hom_app_hom, overMapPullbackId_hom_app_hom,
      GrothendieckTopology.overMapPullbackId_hom_app_hom_app,
      GrothendieckTopology.overMapPullbackId_hom_app_hom_app]
    rfl

variable (G) in
/-- The identification of the pullback of torsors along a composite with the composite of the
pullbacks is monoidal. -/
instance (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab) :
    NatTrans.IsMonoidal (overMapPullbackCompSymm G a b ab h).hom where
  unit := by
    ext X g
    -- Both sides send a section `g` of the trivial torsor to `g`: the unit morphisms are the
    -- identity on sections, and so is the restriction of `G` along a morphism of `Over U` whose
    -- underlying morphism is an identity.
    exact ((congrArg (((overMapPullbackCompSymm G a b ab h).hom.app (trivial _)).hom.hom.app X)
      (restrictTrivialIso_inv_hom_hom_app (J.over W) (Over.map ab) (G := G.over U) X g)).trans
        ((congrArg (fun k ↦ k.hom.app X g)
          (overMapPullbackCompSymm_hom_app_hom a b ab h (trivial (G.over U)))).trans
          ((congrArg (fun k ↦ k g) (GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab
            h (trivial (G.over U)).sheaf X.unop)).trans
              (over_obj_map_apply_of_left_eq_id (U := U) G _ rfl g)))).trans
      ((congrArg (((overMapPullback b).map (restrictTrivialIso (J.over V) (Over.map a)
          (G.over U)).inv).hom.hom.app X)
        (restrictTrivialIso_inv_hom_hom_app (J.over W) (Over.map b) (G := G.over V) X g)).trans
          ((restrictMap_hom_hom_app (J.over W) (Over.map b)
            (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).inv X g).trans
            (restrictTrivialIso_inv_hom_hom_app (J.over V) (Over.map a) (G := G.over U)
              ((Over.map b).op.obj X) g))).symm
  tensor P Q := mul_hom_ext fun X p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, Functor.LaxMonoidal.comp_μ, tensorHom_eq_mulMap,
      overMapPullbackCompSymm_hom_app_hom]
    -- Both sides are `[p, q]` restricted along the identification of `Over.map ab` with the
    -- composite of `Over.map a` and `Over.map b`; `erw` crosses the identification of the
    -- sections of the restricted torsors with those of the torsors.
    erw [NatTrans.comp_app, ConcreteCategory.comp_apply, overMapPullback_μ,
      restrictMulIso_inv_hom_hom_app_mulMk, mulMap_hom_app_mulMk, overMapPullback_μ,
      restrictMulIso_inv_hom_hom_app_mulMk,
      GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h (P ⊗ Q).sheaf X.unop,
      map_mulMk, restrictMap_hom_hom_app, restrictMulIso_inv_hom_hom_app_mulMk,
      overMapPullbackCompSymm_hom_app_hom, overMapPullbackCompSymm_hom_app_hom,
      GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h P.sheaf X.unop,
      GrothendieckTopology.pseudofunctorOver_mapComp'_hom_app b a ab h Q.sheaf X.unop]
    rfl

end Over

end CategoryTheory.Sheaf.Torsor

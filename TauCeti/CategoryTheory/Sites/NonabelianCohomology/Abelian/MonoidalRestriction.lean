/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Abelian.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Over

import TauCeti.CategoryTheory.Monoidal.NaturalTransformation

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
  (u.sheafPushforwardContinuous (Type w) J K).map (toMul P Q)

omit [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] in
/-- The morphism `u_* P × u_* Q ⟶ u_*(P ∧ Q)` sends `(p, q)` to `[p, q]`. -/
private lemma restrictToMul_hom_app (P Q : Torsor G) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj (u.op.obj U)) (q : Q.sheaf.obj.obj (u.op.obj U)) :
    (restrictToMul J u P Q).hom.app U (p, q) = mulMk p q :=
  toMul_hom_app_apply (P := P) (Q := Q) (U := u.op.obj U) (p, q)

-- By definition, the sections of `u_* G`, `u_* P` and `u_*(P ∧ Q)` over `U` are the sections of
-- `G`, `P` and `P ∧ Q` over `u(U)`, and the action of `u_* G` over `U` is that of `G` over `u(U)`:
-- this is `Torsor.restrict_smul`. The types agree by unfolding `Torsor.restrict` and the
-- pushforward of sheaves, but not reducibly. So the next two proofs name the sections over `u(U)`
-- given by `a`, `p` and `q` as `a'`, `p'` and `q'`, move the action to `u(U)` with
-- `restrict_smul`, and apply the lemmas on `[p, q]` there.

omit [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] in
/-- The morphism `u_* P × u_* Q ⟶ u_*(P ∧ Q)` is equivariant in the first variable. -/
private lemma restrictToMul_smul_left (P Q : Torsor G) {U : Cᵒᵖ}
    (a : ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G).obj.obj U)
    (p : (P.restrict J u).sheaf.obj.obj U) (q : (Q.restrict J u).sheaf.obj.obj U) :
    (restrictToMul J u P Q).hom.app U (a • p, q) =
      a • (restrictToMul J u P Q).hom.app U (p, q) := by
  let a' : G.obj.obj (u.op.obj U) := a
  let p' : P.sheaf.obj.obj (u.op.obj U) := p
  let q' : Q.sheaf.obj.obj (u.op.obj U) := q
  have h : (restrictToMul J u P Q).hom.app U (a' • p', q') = a' • mulMk p' q' :=
    (restrictToMul_hom_app J u P Q _ q').trans (mulMk_smul_left a' p' q')
  exact (congrArg (fun x ↦ (restrictToMul J u P Q).hom.app U (x, q))
    (restrict_smul J u P a p)).trans
    (h.trans ((restrict_smul J u (P.mul Q) a _).trans
      (congrArg (a' • ·) (restrictToMul_hom_app J u P Q p' q'))).symm)

omit [HasWeakSheafify J (Type w)] [J.WEqualsLocallyBijective (Type w)] in
/-- The morphism `u_* P × u_* Q ⟶ u_*(P ∧ Q)` is equivariant in the second variable. -/
private lemma restrictToMul_smul_right (P Q : Torsor G) {U : Cᵒᵖ}
    (a : ((u.sheafPushforwardContinuous GrpCat.{w} J K).obj G).obj.obj U)
    (p : (P.restrict J u).sheaf.obj.obj U) (q : (Q.restrict J u).sheaf.obj.obj U) :
    (restrictToMul J u P Q).hom.app U (p, a • q) =
      a • (restrictToMul J u P Q).hom.app U (p, q) := by
  let a' : G.obj.obj (u.op.obj U) := a
  let p' : P.sheaf.obj.obj (u.op.obj U) := p
  let q' : Q.sheaf.obj.obj (u.op.obj U) := q
  have h : (restrictToMul J u P Q).hom.app U (p', a' • q') = a' • mulMk p' q' :=
    (restrictToMul_hom_app J u P Q p' _).trans (mulMk_smul_right a' p' q')
  exact (congrArg (fun x ↦ (restrictToMul J u P Q).hom.app U (p, x))
    (restrict_smul J u Q a q)).trans
    (h.trans ((restrict_smul J u (P.mul Q) a _).trans
      (congrArg (a' • ·) (restrictToMul_hom_app J u P Q p' q'))).symm)

/-- The contracted product commutes with restriction: `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q`, sending the
class `[p, q]` of two sections over `u(U)` to the class `[p, q]` of the same sections, seen as
sections of the restrictions over `U` (`restrictMulIso_hom_hom_hom_app_mulMk`). -/
def restrictMulIso (P Q : Torsor G) :
    (P.mul Q).restrict J u ≅ (P.restrict J u).mul (Q.restrict J u) :=
  (asIso (mulLift (restrictToMul J u P Q)
    (fun _ a p q ↦ restrictToMul_smul_left J u P Q a p q)
    (fun _ a p q ↦ restrictToMul_smul_right J u P Q a p q))).symm

/-- The inverse of the isomorphism `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` sends `[p, q]` to `[p, q]`. Here
`p` and `q` are sections of `P` and `Q` over `u(U)`, that is, sections of their restrictions over
`U`. It is a `simp↓` lemma, so that it applies before `Torsor.restrict_sheaf` rewrites the type of
the sections of the restrictions in its left-hand side. -/
@[simp↓]
lemma restrictMulIso_inv_hom_hom_app_mulMk (P Q : Torsor G) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj (u.op.obj U)) (q : Q.sheaf.obj.obj (u.op.obj U)) :
    (restrictMulIso J u P Q).inv.hom.hom.app U
        (mulMk (P := P.restrict J u) (Q := Q.restrict J u) (U := U) p q) =
      mulMk p q := by
  rw [restrictMulIso, Iso.symm_inv, asIso_hom]
  exact (mulLift_hom_app_mulMk _ _ _ _ _).trans (restrictToMul_hom_app J u P Q p q)

/-- The isomorphism `u_*(P ∧ Q) ≅ u_* P ∧ u_* Q` sends `[p, q]` to `[p, q]`. Here `p` and `q` are
sections of `P` and `Q` over `u(U)`, that is, sections of their restrictions over `U`. It is a
`simp↓` lemma, for the reason given at `restrictMulIso_inv_hom_hom_app_mulMk`. -/
@[simp↓]
lemma restrictMulIso_hom_hom_hom_app_mulMk (P Q : Torsor G) {U : Cᵒᵖ}
    (p : P.sheaf.obj.obj (u.op.obj U)) (q : Q.sheaf.obj.obj (u.op.obj U)) :
    (restrictMulIso J u P Q).hom.hom.hom.app U (mulMk p q) =
      mulMk (P := P.restrict J u) (Q := Q.restrict J u) (U := U) p q :=
  injective_app (restrictMulIso J u P Q).inv U ((Iso.torsor_hom_inv_id_apply _ _).trans
    (restrictMulIso_inv_hom_hom_app_mulMk J u P Q p q).symm)

variable {P P' Q Q' : Torsor G}

-- As above, the elementwise computations below apply the lemmas on the classes `[p, q]` of the
-- restricted torsors and of the torsors themselves to the same sections over `U` and over `u(U)`.
-- The two types of sections agree by definition but not reducibly, so the rewrites use `erw`.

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
    exact (restrict_smul J u P a p).symm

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
    exact (restrict_smul J u P a p).symm

variable (G)

/-- Restriction of torsors along a continuous and cocontinuous functor is a monoidal functor for
the contracted product: its structure isomorphisms are `Torsor.restrictTrivialIso` and
`Torsor.restrictMulIso` (`Torsor.restrictFunctor_ε` and `Torsor.restrictFunctor_μ`). -/
instance : (restrictFunctor J u G).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := (restrictTrivialIso J u G).symm
      μIso P Q := (restrictMulIso J u P Q).symm
      μIso_hom_natural_left f Q := by
        have h := restrictMulIso_inv_naturality J u f (𝟙 Q)
        rw [restrictMap_id] at h
        exact h
      μIso_hom_natural_right P g := by
        have h := restrictMulIso_inv_naturality J u (𝟙 P) g
        rw [restrictMap_id] at h
        exact h
      associativity P Q R := restrictMulIso_inv_mulAssocIso J u P Q R
      left_unitality P := (restrictMulIso_inv_trivialMulIso J u P).symm
      right_unitality P := (restrictMulIso_inv_mulTrivialIso J u P).symm }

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
  (rfl)

/-- The inverse of the unit morphism of the restriction of torsors is
`Torsor.restrictTrivialIso`. -/
@[simp]
lemma restrictFunctor_η :
    Functor.OplaxMonoidal.η (restrictFunctor J u G) = (restrictTrivialIso J u G).hom :=
  (rfl)

/-- Restriction of torsors along a continuous and cocontinuous functor is a braided, indeed
symmetric, monoidal functor: `Torsor.restrictMulIso` is compatible with the commutativity
isomorphisms `Torsor.mulCommIso`. -/
instance : (restrictFunctor J u G).Braided where
  braided _ _ := restrictMulIso_inv_mulCommIso J u

end Restrict

section Over

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} [∀ U, IsMulCommutative (G.obj.obj U)] {U V W : C}
  [HasWeakSheafify (J.over U) (Type w)] [(J.over U).WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify (J.over V) (Type w)] [(J.over V).WEqualsLocallyBijective (Type w)]
  [HasWeakSheafify (J.over W) (Type w)] [(J.over W).WEqualsLocallyBijective (Type w)]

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

/-- The inverse of the tensorator of the pullback of torsors along `a` is
`Torsor.restrictMulIso` for `Over.map a`. -/
@[simp]
lemma overMapPullback_δ (a : V ⟶ U) (P Q : Torsor (G.over U)) :
    Functor.OplaxMonoidal.δ (overMapPullback a) P Q =
      (restrictMulIso (J.over V) (Over.map a) P Q).hom :=
  (rfl)

/-- The inverse of the unit morphism of the pullback of torsors along `a` is
`Torsor.restrictTrivialIso` for `Over.map a`. -/
@[simp]
lemma overMapPullback_η (a : V ⟶ U) :
    Functor.OplaxMonoidal.η (overMapPullback (G := G) a) =
      (restrictTrivialIso (J.over V) (Over.map a) (G.over U)).hom :=
  (rfl)

-- In the coherence proofs, evaluate compositions before rewriting the structure maps: their
-- sources and targets are only definitionally the corresponding contracted or trivial torsors.
-- Compatibility with the units follows from compatibility with the tensorators, by
-- `NatTrans.IsMonoidal.of_tensor`.
variable (G) in
/-- The identification of the pullback of torsors along an identity with the identity functor is
monoidal. -/
instance : NatTrans.IsMonoidal (overMapPullbackId G U).hom :=
  .of_tensor _ fun P Q ↦ mul_hom_ext fun X p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, Functor.LaxMonoidal.id_μ, tensorHom_eq_mulMap,
      id_hom, ObjectProperty.FullSubcategory.id_hom, NatTrans.id_app, types_id_apply]
    simp only [overMapPullback_μ]
    -- Both sides restrict [p, q] along Over.mapId.
    erw [restrictMulIso_inv_hom_hom_app_mulMk,
      overMapPullbackId_hom_app_hom_hom_app, map_mulMk, mulMap_hom_app_mulMk,
      overMapPullbackId_hom_app_hom_hom_app, overMapPullbackId_hom_app_hom_hom_app]

variable (G) in
/-- The identification of the pullback of torsors along a composite with the composite of the
pullbacks is monoidal. -/
instance (a : V ⟶ U) (b : W ⟶ V) (ab : W ⟶ U) (h : b ≫ a = ab) :
    NatTrans.IsMonoidal (overMapPullbackCompSymm G a b ab h).hom :=
  .of_tensor _ fun P Q ↦ mul_hom_ext fun X p q ↦ by
    simp only [comp_hom, ObjectProperty.FullSubcategory.comp_hom, NatTrans.comp_app,
      ConcreteCategory.comp_apply, Functor.LaxMonoidal.comp_μ, tensorHom_eq_mulMap]
    simp only [overMapPullback_μ]
    -- Both sides restrict [p, q] along the identification of the composite and iterated images.
    erw [restrictMulIso_inv_hom_hom_app_mulMk, mulMap_hom_app_mulMk,
      restrictMulIso_inv_hom_hom_app_mulMk, overMapPullbackCompSymm_hom_app_hom_hom_app,
      map_mulMk, restrictMap_hom_hom_app, restrictMulIso_inv_hom_hom_app_mulMk,
      overMapPullbackCompSymm_hom_app_hom_hom_app, overMapPullbackCompSymm_hom_app_hom_hom_app]

end Over

end CategoryTheory.Sheaf.Torsor

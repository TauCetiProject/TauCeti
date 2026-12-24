/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.ContractedProduct
public import TauCeti.CategoryTheory.Sites.NonabelianCohomology.Torsor.Restrict

/-!
# The sheaf of isomorphisms between two torsors

Let `G` be a sheaf of groups on a site `(C, J)`, and let `P` and `Q` be `G`-torsors. This file
constructs the sheaf of sets `Isom(P, Q)` of `G`-equivariant morphisms from `P` to `Q`, all of which
are isomorphisms. It is the contracted product `P ×^G Q`, the sheafification of the quotient of
`P × Q` by the diagonal action of `G`: the class of a pair `(p, q)` is the unique equivariant
morphism that sends `p` to `q`. This construction stays in the universe of the sections of `P` and
`Q`, whereas the morphisms between the restrictions of `P` and `Q` to a slice site live in a larger
universe.

A section `x` of `Isom(P, Q)` over `U` is evaluated on a section `p` of `P` over `U`, and it is
determined by these values after restriction to the objects over `U`. The sheaf is characterized by
evaluation: a morphism `X ⟶ Isom(P, Q)` is the same as a morphism `P × X ⟶ Q` that is equivariant
in `P`.

## Main declarations

* `CategoryTheory.Sheaf.Torsor.isomSheaf P Q`: the sheaf `Isom(P, Q)`.
* `CategoryTheory.Sheaf.Torsor.isomMk p q`: the section of `Isom(P, Q)` that sends `p` to `q`.
* `CategoryTheory.Sheaf.Torsor.isomSheafIsoContractedProduct`: the identification with `P ×^G Q`.
* `CategoryTheory.Sheaf.Torsor.isomApply x p`: the value of a section `x` of `Isom(P, Q)` at `p`.
* `CategoryTheory.Sheaf.Torsor.isom_ext`: sections with the same values are equal.
* `CategoryTheory.Sheaf.Torsor.isomSheafLift` and `CategoryTheory.Sheaf.Torsor.isomSheafDesc`:
  morphisms into and out of `Isom(P, Q)`.
* `CategoryTheory.Sheaf.Torsor.isomSheafMap`: functoriality in both torsors.
* `CategoryTheory.Sheaf.Torsor.isomOfHom`, `CategoryTheory.Sheaf.Torsor.isomSheafComp` and
  `CategoryTheory.Sheaf.Torsor.isomSheafSymm`: the section given by a morphism of torsors, the
  composition and the inverse.
* `CategoryTheory.Sheaf.Torsor.isomSheafEquivHom`: the sections of `Isom(P, Q)` over `U` are the
  morphisms from `P` to `Q` over the slice site of `U`.

## References

* [Jean Giraud, *Cohomologie non abélienne*][giraud1971], Chapitre III, §1, for the
  contracted product and the sheaf of isomorphisms of torsors.
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory

universe w v u

namespace CategoryTheory.Sheaf.Torsor

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {G : Sheaf J GrpCat.{w}} [HasWeakSheafify J (Type w)]

variable (P Q R : Torsor G)

/-- The sheaf `Isom(P, Q)` of equivariant morphisms from the `G`-torsor `P` to the `G`-torsor `Q`:
the contracted product `P ×^G Q`. Use `isomMk`, `isomApply`, `isom_ext`, `isomSheafLift` and
`isomSheafDesc` rather than unfolding it. -/
def isomSheaf : Sheaf J (Type w) :=
  P.contractedProduct { sheaf := Q.sheaf, map_smul := Q.map_smul }

variable {P Q R}

/-- The section of `Isom(P, Q)` that sends the section `p` of `P` to the section `q` of `Q`. -/
def isomMk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) : (isomSheaf P Q).obj.obj U :=
  contractedProductMk (X := { sheaf := Q.sheaf, map_smul := Q.map_smul }) p q

/-- The isomorphism that sends `g • p` to `g • q` is the one that sends `p` to `q`. -/
@[simp]
lemma isomMk_smul_smul {U : Cᵒᵖ} (g : G.obj.obj U) (p : P.sheaf.obj.obj U)
    (q : Q.sheaf.obj.obj U) : isomMk (g • p) (g • q) = isomMk p q :=
  contractedProductMk_smul (X := { sheaf := Q.sheaf, map_smul := Q.map_smul }) g p q

/-- The restriction of the isomorphism that sends `p` to `q` sends the restriction of `p` to
the restriction of `q`. -/
@[simp]
lemma map_isomMk {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
    (isomSheaf P Q).obj.map f (isomMk p q) = isomMk (P.sheaf.obj.map f p) (Q.sheaf.obj.map f q) :=
  contractedProduct_map_contractedProductMk (X := { sheaf := Q.sheaf, map_smul := Q.map_smul })
    f p q

variable (P Q) in
/-- The sheaf `Isom(P, Q)` is the contracted product `P ×^G Q`. -/
def isomSheafIsoContractedProduct :
    isomSheaf P Q ≅ P.contractedProduct { sheaf := Q.sheaf, map_smul := Q.map_smul } :=
  Iso.refl _

/-- The isomorphism that sends `p` to `q` corresponds to the class of the pair `(p, q)` in the
contracted product. -/
@[simp]
lemma isomSheafIsoContractedProduct_hom_hom_app_isomMk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U)
    (q : Q.sheaf.obj.obj U) :
    (isomSheafIsoContractedProduct P Q).hom.hom.app U (isomMk p q) =
      contractedProductMk (X := { sheaf := Q.sheaf, map_smul := Q.map_smul }) p q :=
  (rfl)

section Desc

variable {Y : Sheaf J (Type w)} (u : P.sheaf ⊗ Q.sheaf ⟶ Y)
  (hu : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
    u.hom.app U (g • p, g • q) = u.hom.app U (p, q))

/-- A morphism `u : P × Q ⟶ Y` which is invariant under the diagonal action of `G` descends to a
morphism `Isom(P, Q) ⟶ Y`. Its value at the isomorphism that sends `p` to `q` is `u (p, q)`. -/
def isomSheafDesc : isomSheaf P Q ⟶ Y :=
  contractedProductDesc (X := { sheaf := Q.sheaf, map_smul := Q.map_smul }) u hu

/-- The morphism induced by an invariant `u : P × Q ⟶ Y` sends `isomMk p q` to `u (p, q)`. -/
@[simp]
lemma isomSheafDesc_hom_app_isomMk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
    (isomSheafDesc u hu).hom.app U (isomMk p q) = u.hom.app U (p, q) :=
  contractedProductDesc_hom_app_contractedProductMk
    (X := { sheaf := Q.sheaf, map_smul := Q.map_smul }) u hu p q

variable (P Q) in
/-- Two morphisms out of `Isom(P, Q)` are equal if they agree on the sections `isomMk p q`. -/
lemma isomSheaf_hom_ext {f f' : isomSheaf P Q ⟶ Y}
    (h : ∀ (U : Cᵒᵖ) (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U),
      f.hom.app U (isomMk p q) = f'.hom.app U (isomMk p q)) : f = f' :=
  contractedProduct_hom_ext (by
    ext U a
    have key := toContractedProduct_hom_app P { sheaf := Q.sheaf, map_smul := Q.map_smul } a
    exact (congrArg (f.hom.app U) key).trans
      ((h U a.1 a.2).trans (congrArg (f'.hom.app U) key).symm))

end Desc

variable {P' Q' : Torsor G}

/-- Morphisms of torsors `φ : P ⟶ P'` and `ψ : Q ⟶ Q'` induce the morphism
`Isom(P, Q) ⟶ Isom(P', Q')` that sends `x` to `ψ ∘ x ∘ φ⁻¹`. -/
def isomSheafMap (φ : P ⟶ P') (ψ : Q ⟶ Q') : isomSheaf P Q ⟶ isomSheaf P' Q' :=
  isomSheafDesc (ObjectProperty.homMk
    { app U := ↾fun a : P.sheaf.obj.obj U × Q.sheaf.obj.obj U ↦
        isomMk (φ.hom.hom.app U a.1) (ψ.hom.hom.app U a.2)
      naturality U V f := by
        ext a
        exact (congrArg₂ isomMk (NatTrans.naturality_apply φ.hom.hom f a.1)
          (NatTrans.naturality_apply ψ.hom.hom f a.2)).trans (map_isomMk f _ _).symm })
    fun U g p q ↦ (congrArg₂ isomMk (φ.map_smul U g p) (ψ.map_smul U g q)).trans
      (isomMk_smul_smul g _ _)

/-- The morphism induced by `φ` and `ψ` sends the isomorphism `p ↦ q` to `φ p ↦ ψ q`. -/
@[simp]
lemma isomSheafMap_hom_app_isomMk (φ : P ⟶ P') (ψ : Q ⟶ Q') {U : Cᵒᵖ} (p : P.sheaf.obj.obj U)
    (q : Q.sheaf.obj.obj U) : (isomSheafMap φ ψ).hom.app U (isomMk p q) =
      isomMk (φ.hom.hom.app U p) (ψ.hom.hom.app U q) :=
  isomSheafDesc_hom_app_isomMk _ _ p q

/-- Identities induce the identity of `Isom(P, Q)`. -/
@[simp]
lemma isomSheafMap_id : isomSheafMap (𝟙 P) (𝟙 Q) = 𝟙 (isomSheaf P Q) :=
  isomSheaf_hom_ext P Q fun _ _ _ ↦ isomSheafMap_hom_app_isomMk _ _ _ _

/-- The morphism induced by composites is the composite of the induced morphisms. -/
@[reassoc]
lemma isomSheafMap_comp {P'' Q'' : Torsor G} (φ : P ⟶ P') (φ' : P' ⟶ P'') (ψ : Q ⟶ Q')
    (ψ' : Q' ⟶ Q'') :
    isomSheafMap (φ ≫ φ') (ψ ≫ ψ') = isomSheafMap φ ψ ≫ isomSheafMap φ' ψ' :=
  isomSheaf_hom_ext P Q fun U p q ↦ by simp

variable (P Q) in
/-- The inverse `x ↦ x⁻¹` of isomorphisms of torsors, as a morphism of sheaves. -/
def isomSheafSymm : isomSheaf P Q ⟶ isomSheaf Q P :=
  isomSheafDesc (ObjectProperty.homMk
    { app U := ↾fun a : P.sheaf.obj.obj U × Q.sheaf.obj.obj U ↦ isomMk a.2 a.1
      naturality U V f := by
        ext a
        exact (map_isomMk f _ _).symm })
    fun U g p q ↦ isomMk_smul_smul g q p

/-- The inverse of the isomorphism that sends `p` to `q` sends `q` to `p`. -/
@[simp]
lemma isomSheafSymm_hom_app_isomMk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
    (isomSheafSymm P Q).hom.app U (isomMk p q) = isomMk q p :=
  isomSheafDesc_hom_app_isomMk _ _ p q

variable [J.WEqualsLocallyBijective (Type w)]

/-- The value of a section `x` of `Isom(P, Q)` at a section `p` of `P`. -/
def isomApply {U : Cᵒᵖ} (x : (isomSheaf P Q).obj.obj U) (p : P.sheaf.obj.obj U) :
    Q.sheaf.obj.obj U :=
  (contractedProductObjEquiv (X := { sheaf := Q.sheaf, map_smul := Q.map_smul }) p).symm x

/-- The isomorphism that sends `p` to `q` has value `q` at `p`. -/
@[simp]
lemma isomApply_isomMk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U) :
    isomApply (isomMk p q) p = q :=
  contractedProductObjEquiv_symm_apply_toContractedProduct
    (X := { sheaf := Q.sheaf, map_smul := Q.map_smul }) p q

/-- A section of `Isom(P, Q)` is the isomorphism that sends `p` to its value at `p`. -/
@[simp]
lemma isomMk_isomApply {U : Cᵒᵖ} (x : (isomSheaf P Q).obj.obj U) (p : P.sheaf.obj.obj U) :
    isomMk p (isomApply x p) = x :=
  (contractedProductObjEquiv_apply (X := { sheaf := Q.sheaf, map_smul := Q.map_smul })
    p _).symm.trans (Equiv.apply_symm_apply _ x)

/-- A section of `Isom(P, Q)` over an object over which `P` has a section `p` is determined by its
value at `p`. -/
lemma isomApply_eq_iff {U : Cᵒᵖ} {x : (isomSheaf P Q).obj.obj U} {p : P.sheaf.obj.obj U}
    {q : Q.sheaf.obj.obj U} : isomApply x p = q ↔ x = isomMk p q :=
  ⟨fun h ↦ by rw [← h, isomMk_isomApply], fun h ↦ by rw [h, isomApply_isomMk]⟩

/-- Sections of `Isom(P, Q)` are `G`-equivariant. -/
@[simp]
lemma isomApply_smul {U : Cᵒᵖ} (x : (isomSheaf P Q).obj.obj U) (g : G.obj.obj U)
    (p : P.sheaf.obj.obj U) : isomApply x (g • p) = g • isomApply x p := by
  rw [isomApply_eq_iff, isomMk_smul_smul, isomMk_isomApply]

/-- Evaluation commutes with restriction. -/
lemma map_isomApply {U V : Cᵒᵖ} (f : U ⟶ V) (x : (isomSheaf P Q).obj.obj U)
    (p : P.sheaf.obj.obj U) :
    Q.sheaf.obj.map f (isomApply x p) =
      isomApply ((isomSheaf P Q).obj.map f x) (P.sheaf.obj.map f p) := by
  rw [eq_comm, isomApply_eq_iff, ← map_isomMk, isomMk_isomApply]

/-- Two sections of `Isom(P, Q)` over `U` are equal if their restrictions to every object over `U`
have the same values. -/
lemma isom_ext {U : Cᵒᵖ} {x y : (isomSheaf P Q).obj.obj U}
    (h : ∀ (V : Cᵒᵖ) (f : U ⟶ V) (p : P.sheaf.obj.obj V),
      isomApply ((isomSheaf P Q).obj.map f x) p = isomApply ((isomSheaf P Q).obj.map f y) p) :
    x = y :=
  P.coversTop.ext_of_sheaf (isomSheaf P Q) fun V f i b ↦ by
    have p := P.sheaf.obj.map b.op i.property.some
    rw [← isomMk_isomApply ((isomSheaf P Q).obj.map f.op x) p, h _ f.op p, isomMk_isomApply]

/-- Two morphisms to `Isom(P, Q)` are equal if their values are sections with the same values. -/
lemma hom_isomSheaf_ext {X : Sheaf J (Type w)} {f f' : X ⟶ isomSheaf P Q}
    (h : ∀ (U : Cᵒᵖ) (x : X.obj.obj U) (p : P.sheaf.obj.obj U),
      isomApply (f.hom.app U x) p = isomApply (f'.hom.app U x) p) : f = f' := by
  ext U x
  refine isom_ext fun V a p ↦ ?_
  have key (k : X ⟶ isomSheaf P Q) : (isomSheaf P Q).obj.map a (k.hom.app U x) =
      k.hom.app V (X.obj.map a x) := (NatTrans.naturality_apply k.hom a x).symm
  exact (congrArg (isomApply · p) (key f)).trans
    ((h V _ p).trans (congrArg (isomApply · p) (key f')).symm)

/-- Two sections of `Isom(P, Q)` over `U` are equal if, over every object over `U`, they have the
same values at the sections in the image of a morphism of torsors `φ : P' ⟶ P`. -/
lemma isom_ext_of_hom (φ : P' ⟶ P) {U : Cᵒᵖ} {x y : (isomSheaf P Q).obj.obj U}
    (h : ∀ (V : Cᵒᵖ) (f : U ⟶ V) (p : P'.sheaf.obj.obj V),
      isomApply ((isomSheaf P Q).obj.map f x) (φ.hom.hom.app V p) =
        isomApply ((isomSheaf P Q).obj.map f y) (φ.hom.hom.app V p)) :
    x = y :=
  isom_ext fun V f p ↦ by
    obtain ⟨p, rfl⟩ := ((isIso_iff_bijective (φ.hom.hom.app V)).1 inferInstance).2 p
    exact h V f p

section Lift

variable {X : Sheaf J (Type w)} (u : P.sheaf ⊗ X ⟶ Q.sheaf)
  (hu : ∀ (U : Cᵒᵖ) (g : G.obj.obj U) (p : P.sheaf.obj.obj U) (x : X.obj.obj U),
    u.hom.app U (g • p, x) = g • u.hom.app U (p, x))

/-- A morphism `u : P × X ⟶ Q` which is equivariant in `P` gives a morphism `X ⟶ Isom(P, Q)`, whose
value at `x` is the isomorphism `p ↦ u (p, x)`. -/
def isomSheafLift : X ⟶ isomSheaf P Q :=
  P.descOfSMulInvariant (ObjectProperty.homMk
    { app U := ↾fun a : P.sheaf.obj.obj U × X.obj.obj U ↦ isomMk a.1 (u.hom.app U a)
      naturality U V f := by
        ext a
        exact (congrArg (isomMk _) (NatTrans.naturality_apply u.hom f a)).trans
          (map_isomMk f _ _).symm })
    fun U g p x ↦ (congrArg (isomMk _) (hu U g p x)).trans (isomMk_smul_smul g _ _)

/-- The morphism `X ⟶ Isom(P, Q)` induced by `u : P × X ⟶ Q` sends `x` to `p ↦ u (p, x)`. -/
@[simp]
lemma isomApply_isomSheafLift {U : Cᵒᵖ} (x : X.obj.obj U) (p : P.sheaf.obj.obj U) :
    isomApply ((isomSheafLift u hu).hom.app U x) p = u.hom.app U (p, x) :=
  isomApply_eq_iff.2 (P.descOfSMulInvariant_hom_app _ _ p x)

end Lift

/-- The morphism induced by `φ` and `ψ` sends `x` to an isomorphism with value `ψ (x p)` at
`φ p`. -/
@[simp]
lemma isomApply_isomSheafMap (φ : P ⟶ P') (ψ : Q ⟶ Q') {U : Cᵒᵖ}
    (x : (isomSheaf P Q).obj.obj U) (p : P.sheaf.obj.obj U) :
    isomApply ((isomSheafMap φ ψ).hom.app U x) (φ.hom.hom.app U p) =
      ψ.hom.hom.app U (isomApply x p) := by
  rw [isomApply_eq_iff, ← isomSheafMap_hom_app_isomMk, isomMk_isomApply]

variable (P Q R) in
/-- The composition `(y, x) ↦ y ∘ x` of isomorphisms of torsors, as a morphism of sheaves. -/
def isomSheafComp : isomSheaf Q R ⊗ isomSheaf P Q ⟶ isomSheaf P R :=
  isomSheafLift (ObjectProperty.homMk
    { app U := ↾fun a : P.sheaf.obj.obj U ×
          ((isomSheaf Q R).obj.obj U × (isomSheaf P Q).obj.obj U) ↦
        isomApply a.2.1 (isomApply a.2.2 a.1)
      naturality U V f := by
        ext a
        exact ((map_isomApply f _ _).trans (congrArg _ (map_isomApply f _ _))).symm })
    fun U g p a ↦ (congrArg (isomApply a.1) (isomApply_smul a.2 g p)).trans
      (isomApply_smul a.1 g _)

/-- The value of a composite is the composite of the values. -/
lemma isomApply_isomSheafComp {U : Cᵒᵖ} (y : (isomSheaf Q R).obj.obj U)
    (x : (isomSheaf P Q).obj.obj U) (p : P.sheaf.obj.obj U) :
    isomApply ((isomSheafComp P Q R).hom.app U (y, x)) p = isomApply y (isomApply x p) :=
  isomApply_isomSheafLift (X := isomSheaf Q R ⊗ isomSheaf P Q) _ _ (y, x) p

/-- The composite of the isomorphisms `p ↦ q` and `q ↦ r` is the isomorphism `p ↦ r`. -/
lemma isomSheafComp_hom_app_isomMk {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) (q : Q.sheaf.obj.obj U)
    (r : R.sheaf.obj.obj U) :
    (isomSheafComp P Q R).hom.app U (isomMk q r, isomMk p q) = isomMk p r :=
  isomApply_eq_iff.1 (by rw [isomApply_isomSheafComp, isomApply_isomMk, isomApply_isomMk])

/-- Composition commutes with restriction. -/
lemma map_isomSheafComp {U V : Cᵒᵖ} (f : U ⟶ V) (y : (isomSheaf Q R).obj.obj U)
    (x : (isomSheaf P Q).obj.obj U) :
    (isomSheaf P R).obj.map f ((isomSheafComp P Q R).hom.app U (y, x)) =
      (isomSheafComp P Q R).hom.app V
        ((isomSheaf Q R).obj.map f y, (isomSheaf P Q).obj.map f x) :=
  (NatTrans.naturality_apply (isomSheafComp P Q R).hom f
    (show (isomSheaf Q R ⊗ isomSheaf P Q).obj.obj U from (y, x))).symm

/-- The inverse of `x` sends the value of `x` at `p` to `p`. -/
@[simp]
lemma isomApply_isomSheafSymm {U : Cᵒᵖ} (x : (isomSheaf P Q).obj.obj U) (p : P.sheaf.obj.obj U) :
    isomApply ((isomSheafSymm P Q).hom.app U x) (isomApply x p) = p := by
  rw [isomApply_eq_iff, ← isomSheafSymm_hom_app_isomMk, isomMk_isomApply]

/-- A morphism of torsors `φ : P ⟶ Q` as a morphism from the terminal sheaf to `Isom(P, Q)`. -/
private def homToIsomSheaf (φ : P ⟶ Q) :
    Sheaf.terminal J Limits.Types.isTerminalPUnit ⟶ isomSheaf P Q :=
  isomSheafLift (ObjectProperty.homMk
    { app U := ↾fun a : P.sheaf.obj.obj U × PUnit ↦ φ.hom.hom.app U a.1
      naturality U V f := by
        ext a
        exact NatTrans.naturality_apply φ.hom.hom f a.1 })
    fun U g p _ ↦ φ.map_smul U g p

/-- The section of `Isom(P, Q)` over `U` given by a morphism of torsors `φ : P ⟶ Q`. -/
def isomOfHom (φ : P ⟶ Q) (U : Cᵒᵖ) : (isomSheaf P Q).obj.obj U :=
  (homToIsomSheaf φ).hom.app U PUnit.unit

/-- The section given by a morphism of torsors `φ` has value `φ p` at `p`. -/
@[simp]
lemma isomApply_isomOfHom (φ : P ⟶ Q) {U : Cᵒᵖ} (p : P.sheaf.obj.obj U) :
    isomApply (isomOfHom φ U) p = φ.hom.hom.app U p :=
  isomApply_isomSheafLift (X := Sheaf.terminal J Limits.Types.isTerminalPUnit) _ _ PUnit.unit p

/-- The sections given by a morphism of torsors restrict to each other. -/
@[simp]
lemma map_isomOfHom (φ : P ⟶ Q) {U V : Cᵒᵖ} (f : U ⟶ V) :
    (isomSheaf P Q).obj.map f (isomOfHom φ U) = isomOfHom φ V :=
  (NatTrans.naturality_apply (homToIsomSheaf φ).hom f PUnit.unit).symm

section Over

variable {U : C}

/-- The morphism between the restrictions of `P` and `Q` to the slice site over `U` given by a
section of `Isom(P, Q)` over `U`. -/
private def isomOverHom (x : (isomSheaf P Q).obj.obj (op U)) :
    P.restrict (J.over U) (Over.forget U) ⟶ Q.restrict (J.over U) (Over.forget U) where
  hom := ObjectProperty.homMk
    { app V := ↾fun p : P.sheaf.obj.obj (op V.unop.left) ↦
        isomApply (P := P) (Q := Q) (U := op V.unop.left)
          ((isomSheaf P Q).obj.map V.unop.hom.op x) p
      naturality V W f := by
        ext p
        refine Eq.trans ?_ (map_isomApply (P := P) (Q := Q) f.unop.left.op _ _).symm
        refine congrArg (isomApply (P := P) (Q := Q) (U := op W.unop.left) · _) ?_
        rw [← Functor.map_comp_apply, ← op_comp, Over.w] }
  map_smul V g p := isomApply_smul (P := P) (Q := Q) (U := op V.unop.left) _ g p

private lemma bijective_isomOverHom :
    Function.Bijective (isomOverHom : (isomSheaf P Q).obj.obj (op U) → _) := by
  refine ⟨fun x y h ↦ isom_ext fun V f p ↦ ?_, fun ψ ↦ ?_⟩
  · exact congrArg (fun k ↦ k.hom.hom.app (op (Over.mk f.unop)) p) h
  · -- `p ↦ (p ↦ ψ p)` is an invariant morphism on the slice site, so it is a global section.
    let F := ((Over.forget U).sheafPushforwardContinuous (Type w) (J.over U) J).obj (isomSheaf P Q)
    let f : (P.restrict (J.over U) (Over.forget U)).sheaf ⟶ F := ObjectProperty.homMk
      { app V := ↾fun p : P.sheaf.obj.obj (op V.unop.left) ↦
          isomMk (P := P) (Q := Q) (U := op V.unop.left) p (ψ.hom.hom.app V p)
        naturality V W a := by
          ext p
          exact (congrArg (isomMk (P := P) (Q := Q) (U := op W.unop.left) _)
            (NatTrans.naturality_apply ψ.hom.hom a p)).trans
              (map_isomMk (P := P) (Q := Q) a.unop.left.op _ _).symm }
    obtain ⟨s, hs⟩ := exists_sections_eq_of_smul_invariant _ f fun V g p ↦
      (congrArg (isomMk (P := P) (Q := Q) (U := op V.unop.left) _) (ψ.map_smul V g p)).trans
        (isomMk_smul_smul (P := P) (Q := Q) (U := op V.unop.left) g _ _)
    refine ⟨s.val (op (Over.mk (𝟙 U))), hom_ext ?_⟩
    ext V p
    exact isomApply_eq_iff.2
      ((s.property (Over.homMk V.unop.hom : V.unop ⟶ Over.mk (𝟙 U)).op).trans (hs V p).symm)

/-- **The sheaf `Isom(P, Q)` represents morphisms of torsors.** Its sections over `U` are the
morphisms from `P` to `Q` over the slice site of `U`. -/
def isomSheafEquivHom (U : C) : (isomSheaf P Q).obj.obj (op U) ≃
    (P.restrict (J.over U) (Over.forget U) ⟶ Q.restrict (J.over U) (Over.forget U)) :=
  Equiv.ofBijective isomOverHom bijective_isomOverHom

/-- The morphism over the slice site of `U` given by a section `x` of `Isom(P, Q)` over `U` sends a
section `p` over `V ⟶ U` to the value at `p` of the restriction of `x` to `V`. -/
lemma isomSheafEquivHom_apply_hom_hom_app (x : (isomSheaf P Q).obj.obj (op U)) (V : (Over U)ᵒᵖ)
    (p : P.sheaf.obj.obj (op V.unop.left)) :
    (isomSheafEquivHom U x).hom.hom.app V p =
      isomApply ((isomSheaf P Q).obj.map V.unop.hom.op x) p :=
  (rfl)

end Over

end CategoryTheory.Sheaf.Torsor

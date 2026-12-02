/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.AffineSpace
public import TauCeti.AlgebraicGeometry.FunctorOfPoints.Infinitesimal.BaseChange

/-!
# The tangent-bundle functor

For a presheaf `F` on the algebraic affine site, the tangent-bundle functor is
`tangentFunctor F : A ↦ F(A[ε])`, obtained by precomposing `F` with the dual-number functor
`A ↦ A[ε]` on test algebras. The projections `π_A : A[ε] → A` give a natural transformation
`tangentFunctorπ F : tangentFunctor F ⟶ F`, whose fibre over `x : F(A)` is the tangent space
`tangentSpace F x`.

For affine space, `tangentFunctor 𝔸^σ ≅ 𝔸^(σ ⊕ σ)`: an `A[ε]`-point `X_i ↦ a_i + b_i ε` of `𝔸^σ` is
the `A`-point `(a, b)` of `𝔸^(σ ⊕ σ)`, and the projection to `𝔸^σ` forgets `b`.

## Main declarations

* `CommAlgCat.dualNumberFunctor R`: the functor `A ↦ A[ε]` on `CommAlgCat R`, with the natural
  projection `CommAlgCat.dualNumberFunctorFst R : dualNumberFunctor R ⟶ 𝟭 _`.
* `TauCeti.FunctorOfPoints.tangentFunctor F` and `TauCeti.FunctorOfPoints.tangentFunctorπ F`.
* `TauCeti.FunctorOfPoints.tangentFunctorFibreEquiv`: the fibre of `tangentFunctorπ F` over `x`
  is `tangentSpace F x`.
* `TauCeti.FunctorOfPoints.tangentFunctorAffineSpaceIso`: `tangentFunctor 𝔸^σ ≅ 𝔸^(σ ⊕ σ)`, with
  `tangentFunctorAffineSpaceIso_hom_comp_π` identifying the projection.
-/

public section

open CategoryTheory Opposite TrivSqZeroExt CommAlgCat MvPolynomial

universe u

variable {R : Type u} [CommRing R]

namespace CommAlgCat

variable (R)

-- The functor and its projection are exposed: `tangentFunctor` and its projection are stated in
-- terms of `sqZeroExt A A` and `sqZeroExtFst A A`, which must be its values definitionally.
/-- The dual-number functor `A ↦ A[ε]` on commutative `R`-algebras. -/
@[expose, simps]
noncomputable def dualNumberFunctor : CommAlgCat.{u} R ⥤ CommAlgCat.{u} R where
  obj A := sqZeroExt A A
  map φ := dualNumberBaseChange φ
  map_id _ := dualNumberBaseChange_id
  map_comp φ ψ := (dualNumberBaseChange_comp φ ψ).symm

/-- The projections `π_A : A[ε] → A`, natural in `A`. -/
@[expose, simps]
noncomputable def dualNumberFunctorFst : dualNumberFunctor R ⟶ 𝟭 (CommAlgCat.{u} R) where
  app A := sqZeroExtFst A A
  naturality _ _ φ := dualNumberBaseChange_fst φ

end CommAlgCat

namespace TauCeti.FunctorOfPoints

/-- The tangent-bundle functor `A ↦ F(A[ε])` of a presheaf `F` on the algebraic affine site. -/
@[expose] noncomputable def tangentFunctor (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u :=
  (dualNumberFunctor R).op.op ⋙ F

lemma tangentFunctor_obj (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) (A : CommAlgCat.{u} R) :
    (tangentFunctor F).obj (op (op A)) = F.obj (op (op (sqZeroExt A A))) :=
  (rfl)

lemma tangentFunctor_map (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) {A A' : CommAlgCat.{u} R}
    (φ : A ⟶ A') : (tangentFunctor F).map φ.op.op = F.map (dualNumberBaseChange φ).op.op :=
  (rfl)

/-- The projection `tangentFunctor F ⟶ F` induced by `π_A : A[ε] → A`. -/
noncomputable def tangentFunctorπ (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) :
    tangentFunctor F ⟶ F where
  app X := F.map (sqZeroExtFst X.unop.unop X.unop.unop).op.op
  naturality X Y f := by
    obtain ⟨⟨A⟩⟩ := X
    obtain ⟨⟨A'⟩⟩ := Y
    obtain ⟨⟨φ⟩⟩ := f
    change F.map (dualNumberBaseChange φ).op.op ≫ F.map (sqZeroExtFst A' A').op.op =
      F.map (sqZeroExtFst A A).op.op ≫ F.map φ.op.op
    rw [← F.map_comp, ← F.map_comp, ← op_comp, ← op_comp, ← op_comp, ← op_comp,
      dualNumberBaseChange_fst]

lemma tangentFunctorπ_app (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u) (A : CommAlgCat.{u} R) :
    (tangentFunctorπ F).app (op (op A)) = F.map (sqZeroExtFst A A).op.op :=
  (rfl)

/-- The tangent-bundle functor is functorial in the presheaf. -/
noncomputable def tangentFunctorMap {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    tangentFunctor F ⟶ tangentFunctor G :=
  Functor.whiskerLeft _ α

/-- The induced map of tangent-bundle functors lies over the original map. -/
@[reassoc (attr := simp)]
lemma tangentFunctorMap_π {F G : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u} (α : F ⟶ G) :
    tangentFunctorMap α ≫ tangentFunctorπ G = tangentFunctorπ F ≫ α := by
  ext X : 2
  exact (α.naturality _).symm

/-- The fibre of `tangentFunctorπ F` over `x : F(A)` is the tangent space of `F` at `x`. -/
noncomputable def tangentFunctorFibreEquiv (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A))) :
    {v : (tangentFunctor F).obj (op (op A)) // (tangentFunctorπ F).app _ v = x} ≃
      tangentSpace F x where
  toFun v := .mk v.val v.property
  invFun v := ⟨v.val, v.map_val⟩
  left_inv _ := Subtype.ext (tangentSpace.mk_val _ _)
  right_inv v := tangentSpace.mk_val_map_val v

@[simp]
lemma tangentFunctorFibreEquiv_apply_val (F : (CommAlgCat.{u} R)ᵒᵖᵒᵖ ⥤ Type u)
    {A : CommAlgCat.{u} R} (x : F.obj (op (op A)))
    (v : {v : (tangentFunctor F).obj (op (op A)) // (tangentFunctorπ F).app _ v = x}) :
    (tangentFunctorFibreEquiv F x v).val = v.val :=
  tangentSpace.mk_val _ _

section AffineSpace

variable {σ : Type u}

/-- The `A`-points of `h_B` are the `R`-algebra maps `B → A`. -/
private def pointsEquiv (B A : CommAlgCat.{u} R) :
    (yoneda.obj (op B)).obj (op (op A)) ≃ (B →ₐ[R] A) where
  toFun ψ := ψ.unop.hom
  invFun f := (CommAlgCat.ofHom f).op
  left_inv _ := rfl
  right_inv _ := rfl

/-- An algebra map `X_i ↦ a_i + b_i ε` from `MvPolynomial σ R` to `A[ε]` is the algebra map
`(a, b)` from `MvPolynomial (σ ⊕ σ) R` to `A`. -/
private noncomputable def dualNumberPointEquiv (A : Type u) [CommRing A] [Algebra R A] :
    (MvPolynomial σ R →ₐ[R] DualNumber A) ≃ (MvPolynomial (σ ⊕ σ) R →ₐ[R] A) where
  toFun ψ := aeval (Sum.elim (fun i ↦ fst (ψ (X i))) fun i ↦ snd (ψ (X i)))
  invFun ψ := aeval fun i ↦ inl (ψ (X (Sum.inl i))) + inr (ψ (X (Sum.inr i)))
  left_inv ψ := algHom_ext fun i ↦ by refine TrivSqZeroExt.ext ?_ ?_ <;> simp
  right_inv ψ := algHom_ext fun i ↦ by cases i <;> simp

/-- `dualNumberPointEquiv` is natural in the coefficient algebra. -/
private lemma dualNumberPointEquiv_naturality {A A' : CommAlgCat.{u} R} (φ : A ⟶ A')
    (ψ : MvPolynomial σ R →ₐ[R] DualNumber A) :
    dualNumberPointEquiv A' ((dualNumberBaseChange φ).hom.comp ψ) =
      φ.hom.comp (dualNumberPointEquiv A ψ) :=
  algHom_ext fun i ↦ by
    cases i <;> simp [dualNumberPointEquiv, AlgHom.dualNumberMap_fst, AlgHom.dualNumberMap_snd]

/-- The first projection of the inverse of `dualNumberPointEquiv` is restriction to the first
copy of the variables. -/
private lemma fstHom_comp_dualNumberPointEquiv_symm (A : Type u) [CommRing A] [Algebra R A]
    (ψ : MvPolynomial (σ ⊕ σ) R →ₐ[R] A) :
    (fstHom R A A).comp ((dualNumberPointEquiv A).symm ψ) = ψ.comp (rename Sum.inl) :=
  algHom_ext fun i ↦ by simp [dualNumberPointEquiv]

/-- An `A[ε]`-point `X_i ↦ a_i + b_i ε` of `𝔸^σ` is the `A`-point `(a, b)` of `𝔸^(σ ⊕ σ)`. -/
private noncomputable def tangentFunctorAffineSpaceEquiv (A : CommAlgCat.{u} R) :
    (tangentFunctor (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R))))).obj (op (op A)) ≃
      (yoneda.obj (op (CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R)))).obj (op (op A)) :=
  (pointsEquiv (CommAlgCat.of R (MvPolynomial σ R)) (sqZeroExt A A)).trans
    ((dualNumberPointEquiv A).trans (pointsEquiv (CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R)) A).symm)

/-- **The tangent bundle of affine space.** `tangentFunctor 𝔸^σ ≅ 𝔸^(σ ⊕ σ)`: an `A[ε]`-point
`X_i ↦ a_i + b_i ε` of `𝔸^σ` corresponds to the `A`-point `(a, b)`. -/
noncomputable def tangentFunctorAffineSpaceIso :
    tangentFunctor (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) ≅
      yoneda.obj (op (CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R))) :=
  NatIso.ofComponents (fun X ↦ (tangentFunctorAffineSpaceEquiv X.unop.unop).toIso)
    fun {X Y} f ↦ by
      obtain ⟨⟨A⟩⟩ := X
      obtain ⟨⟨A'⟩⟩ := Y
      obtain ⟨⟨φ⟩⟩ := f
      ext ψ
      exact Quiver.Hom.unop_inj <| CommAlgCat.hom_ext <|
        dualNumberPointEquiv_naturality φ ψ.unop.hom

/-- Under `tangentFunctorAffineSpaceIso`, the projection to `𝔸^σ` is restriction to the first
copy of the variables. -/
lemma tangentFunctorAffineSpaceIso_hom_comp_π :
    (tangentFunctorAffineSpaceIso (R := R) (σ := σ)).inv ≫
        tangentFunctorπ (yoneda.obj (op (CommAlgCat.of R (MvPolynomial σ R)))) =
      yoneda.map (CommAlgCat.ofHom (rename (R := R) (Sum.inl : σ → σ ⊕ σ)) :
        CommAlgCat.of R (MvPolynomial σ R) ⟶ CommAlgCat.of R (MvPolynomial (σ ⊕ σ) R)).op := by
  ext ⟨⟨A⟩⟩ ψ
  exact Quiver.Hom.unop_inj <| CommAlgCat.hom_ext <|
    fstHom_comp_dualNumberPointEquiv_symm A ψ.unop.hom

end AffineSpace

end TauCeti.FunctorOfPoints

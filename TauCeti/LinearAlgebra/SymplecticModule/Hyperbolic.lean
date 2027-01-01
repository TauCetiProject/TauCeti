/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import TauCeti.LinearAlgebra.BilinearForm.PolarizationForm
public import TauCeti.LinearAlgebra.FiniteProjectiveModule.Basic
public import TauCeti.LinearAlgebra.SymplecticModule.Monoidal

/-!
# The forgetful and hyperbolic functors of symplectic modules

Two braided monoidal functors relate the groupoid `TauCeti.SymplecticModule R` of symplectic modules
under orthogonal sum and the groupoid `TauCeti.FiniteProjectiveModule R` of finitely generated
projective modules under direct sum: the functor `TauCeti.SymplecticModule.forget` forgets the form,
and the functor `TauCeti.SymplecticModule.hyperbolic` sends `P` to `P ⊕ P^∨` with the form
`((x, ξ), (y, η)) ↦ η x - ξ y`, which is `TauCeti.polarizationForm`.

The module underlying the hyperbolic module of `P` is `P ⊕ P^∨`, and the module underlying a
symplectic module is self-dual through its form. Both statements are monoidal natural isomorphisms,
so they give relations between the induced maps of K-groups.

On automorphism groups of standard objects, `forget` is the inclusion of the symplectic group into
the invertible matrices, and `hyperbolic` is `A ↦ diag(A, (A⁻¹)ᵀ)`.

## Main definitions

* `TauCeti.SymplecticModule.forget`: the forgetful functor.
* `TauCeti.SymplecticModule.hyperbolic`: the hyperbolic functor.
* `TauCeti.SymplecticModule.hyperbolicIsoStandard`: the isometry from the hyperbolic module of a
  free module to the standard symplectic module.
* `TauCeti.SymplecticModule.hyperbolicCompForgetIso`: the isomorphism of `P ↦ P ⊕ P^∨` with the
  composite of the two functors.
* `TauCeti.SymplecticModule.forgetIsoForgetCompDual`: the isomorphism of a symplectic module with
  its dual.

## Main results

* `TauCeti.SymplecticModule.toMatrix'_autEquiv_forget_mapAut`,
  `TauCeti.SymplecticModule.autStandardEquiv_hyperbolic_mapAut`: the two functors on automorphism
  groups, in matrices.
* `TauCeti.SymplecticModule.halfRank_hyperbolic_obj`: the hyperbolic module of a free module of rank
  `r` has half-rank `r`.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §§3.1–3.2.
-/

public section

open CategoryTheory MonoidalCategory Module Matrix
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w v u

namespace TauCeti.SymplecticModule

variable (R : Type u) [CommRing R]

/-! ### The forgetful functor -/

/-- The functor from symplectic modules and isometries to finitely generated projective modules and
linear equivalences which forgets the form. -/
-- Exposed so that the underlying module of `(forget R).obj X` is that of `X`.
@[expose, implicit_reducible]
def forget : SymplecticModule.{v} R ⥤ FiniteProjectiveModule.{v} R where
  obj X := { carrier := X }
  map f := (ConcreteCategory.hom f).toLinearEquiv
  map_id _ := rfl
  map_comp _ _ := rfl

variable {R}

@[simp]
theorem forget_map_apply {X Y : SymplecticModule.{v} R} (f : X ⟶ Y) (x : X) :
    (forget R).map f x = f x :=
  (rfl)

instance : (forget.{v} R).Faithful where
  map_injective h := by ext x; simpa using congr($h x)

/-- The module underlying an orthogonal sum is the direct sum of the underlying modules. -/
instance : (forget.{v} R).Monoidal :=
  -- Both comparisons are identities: the underlying modules of `X ⊗ Y` and of the unit are
  -- `X × Y` and `PUnit` on both sides, by definition. So each identity says that a structure map of
  -- symplectic modules and the structure map of their underlying modules have the same values.
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (FiniteProjectiveModule R))
      μIso X Y := Iso.refl ((forget R).obj X ⊗ (forget R).obj Y)
      μIso_hom_natural_left f Y := by ext x; exact (whiskerRight_apply f Y x).symm
      μIso_hom_natural_right X f := by ext x; exact (whiskerLeft_apply X f x).symm
      associativity X Y Z := by
        ext x
        exact (associator_hom_apply X Y Z x).trans
          (FiniteProjectiveModule.associator_hom_apply _ _ _ x).symm
      left_unitality X := by
        ext x
        exact (FiniteProjectiveModule.leftUnitor_hom_apply _ x).trans
          (leftUnitor_hom_apply X x).symm
      right_unitality X := by
        ext x
        exact (FiniteProjectiveModule.rightUnitor_hom_apply _ x).trans
          (rightUnitor_hom_apply X x).symm }

@[simp]
theorem forget_μ_apply (X Y : SymplecticModule.{v} R) (x : X × Y) :
    μ (forget R) X Y x = x :=
  (rfl)

@[simp]
theorem forget_δ_apply (X Y : SymplecticModule.{v} R) (x : X × Y) :
    δ (forget R) X Y x = x :=
  (rfl)

instance : (forget.{v} R).Braided where
  braided X Y := by ext x; simp

/-- On automorphisms of the standard symplectic module, forgetting the form is the inclusion of the
symplectic group into the matrices: the matrix of the underlying linear automorphism is the
symplectic matrix. -/
theorem toMatrix'_autEquiv_forget_mapAut (l : Type w) [Fintype l] [DecidableEq l]
    (f : Aut (standard R l)) :
    LinearMap.toMatrix' (((forget R).obj (standard R l)).autEquiv
      ((forget R).mapAut _ f)).toLinearMap = (autStandardEquiv R l f : Matrix (l ⊕ l) (l ⊕ l) R) :=
  Matrix.mulVec_injective <| funext fun x ↦ by
    rw [LinearMap.toMatrix'_mulVec, autStandardEquiv_mulVec]
    refine (FiniteProjectiveModule.autEquiv_apply ((forget R).obj (standard R l)) _ x).trans ?_
    rw [Functor.mapAut_apply_asIso, Functor.mapIso_hom, forget_map_apply]

/-! ### The hyperbolic functor -/

variable (R)

/-- **The hyperbolic functor** sends a finitely generated projective module `P` to the symplectic
module `P × P^∨` with the form `((x, ξ), (y, η)) ↦ η x - ξ y`, and a linear equivalence `f` to
`(x, ξ) ↦ (f x, ξ ∘ f⁻¹)`. -/
-- Exposed so that the underlying module of `(hyperbolic R).obj P` is `P × Dual R P`.
@[expose, implicit_reducible]
def hyperbolic : FiniteProjectiveModule.{u} R ⥤ SymplecticModule.{u} R where
  obj P :=
    { carrier := P × Dual R P
      form := polarizationForm R P
      isAlt := polarizationForm_isAlt R P }
  map f := (ConcreteCategory.hom f).polarizationFormCongr
  map_id P := LinearEquiv.polarizationFormCongr_refl R P
  map_comp f g := LinearEquiv.polarizationFormCongr_trans f g

variable {R}

@[simp]
theorem hyperbolic_obj_form (P : FiniteProjectiveModule.{u} R) :
    ((hyperbolic R).obj P).form = polarizationForm R P :=
  (rfl)

@[simp]
theorem hyperbolic_map_apply {P Q : FiniteProjectiveModule.{u} R} (f : P ⟶ Q)
    (x : P × Dual R P) :
    (hyperbolic R).map f x = (f x.1, (ConcreteCategory.hom f).symm.dualMap x.2) :=
  (ConcreteCategory.hom f).polarizationFormCongr_apply x

/-- The hyperbolic module of a free module of rank `r` has half-rank `r`. -/
@[simp]
theorem halfRank_hyperbolic_obj [Nontrivial R] (P : FiniteProjectiveModule.{u} R)
    [Module.Free R P] : ((hyperbolic R).obj P).halfRank = finrank R P := by
  classical
  rw [finrank_eq_card_chooseBasisIndex]
  exact halfRank_eq_card_of_basis _ (Free.chooseBasis R P).polarizationBasis

section Basis

-- The index type is in `Type` so that `standard R l` is in the universe of `R`.
variable {l : Type} [Fintype l] [DecidableEq l] {P : FiniteProjectiveModule.{u} R}

/-- **The hyperbolic module of a free module is standard.** A basis `b` of `P` gives the symplectic
basis `(bᵢ, 0)`, `(0, -bᵢ*)` of the hyperbolic module of `P`. -/
noncomputable def hyperbolicIsoStandard (b : Basis l R P) :
    (hyperbolic R).obj P ≅ standard R l :=
  isoMk (b.polarizationBasis.isometryEquivOfToMatrixEq (Pi.basisFun R (l ⊕ l)) <|
    (toMatrix_polarizationForm b).trans (toMatrix_basisFun_standard_form R l).symm)

/-- The isometry `hyperbolicIsoStandard` takes coordinates in the symplectic basis. -/
theorem hyperbolicIsoStandard_hom_apply (b : Basis l R P) (x : P × Dual R P) :
    (hyperbolicIsoStandard b).hom x = b.polarizationBasis.equivFun x := by
  have h : b.polarizationBasis.equiv (Pi.basisFun R (l ⊕ l)) (Equiv.refl _) =
      b.polarizationBasis.equivFun := by simp
  exact (isoMk_hom_apply (X := (hyperbolic R).obj P) (Y := standard R l) _ x).trans <|
    (b.polarizationBasis.isometryEquivOfToMatrixEq_apply _ _ x).trans (congr($h x))

/-- The inverse of `hyperbolicIsoStandard` takes the linear combination of the symplectic basis with
given coefficients. -/
theorem hyperbolicIsoStandard_inv_apply (b : Basis l R P) (y : l ⊕ l → R) :
    (hyperbolicIsoStandard b).inv y = b.polarizationBasis.equivFun.symm y := by
  refine (b.polarizationBasis.equivFun.symm_apply_eq.2 ?_).symm
  rw [← hyperbolicIsoStandard_hom_apply]
  exact ((hyperbolicIsoStandard b).inv_hom_id_apply y).symm

/-- **On automorphism groups the hyperbolic functor is `A ↦ diag(A, (A⁻¹)ᵀ)`**: if `f` has the
matrix `A` in the basis `b` of `P`, then `diag(A, (A⁻¹)ᵀ)` is the symplectic matrix of the induced
isometry of the hyperbolic module of `P`. -/
theorem autStandardEquiv_hyperbolic_mapAut (b : Basis l R P) (f : Aut P) :
    (autStandardEquiv R l (Aut.autMulEquivOfIso (hyperbolicIsoStandard b)
      ((hyperbolic R).mapAut P f)) : Matrix (l ⊕ l) (l ⊕ l) R) =
      fromBlocks (LinearMap.toMatrix b b (P.autEquiv f).toLinearMap) 0 0
        (LinearMap.toMatrix b b (P.autEquiv f).toLinearMap)⁻¹ᵀ := by
  have hf : P.autEquiv f = ConcreteCategory.hom f.asIso.hom := LinearEquiv.ext (P.autEquiv_apply f)
  have hinv : (LinearMap.toMatrix b b (P.autEquiv f).toLinearMap)⁻¹ =
      LinearMap.toMatrix b b (P.autEquiv f).symm.toLinearMap :=
    Matrix.inv_eq_left_inv <| by
      rw [← LinearMap.toMatrix_comp, LinearEquiv.symm_comp, LinearMap.toMatrix_id]
  have hcol (j : l ⊕ l) : (hyperbolicIsoStandard b).hom (b.polarizationBasis j) =
      Pi.single j 1 := by
    rw [hyperbolicIsoStandard_hom_apply]
    ext i
    simp [Pi.single_apply, eq_comm]
  -- The columns of the symplectic matrix are the coordinates of the images of the basis vectors.
  have key (i j : l ⊕ l) : (autStandardEquiv R l (Aut.autMulEquivOfIso (hyperbolicIsoStandard b)
      ((hyperbolic R).mapAut P f)) : Matrix (l ⊕ l) (l ⊕ l) R) i j =
        b.polarizationBasis.repr
          ((P.autEquiv f).polarizationFormCongr (b.polarizationBasis j)) i := by
    refine (congrFun (Matrix.mulVec_single_one _ j) i).symm.trans ?_
    rw [← hcol, autStandardEquiv_mulVec]
    refine Eq.trans ?_ (congrFun (hyperbolicIsoStandard_hom_apply b _) i)
    rw [hf]
    -- By definition the left side is `e (F (e⁻¹ (e x)))`, for `e` the isometry with the standard
    -- module, `F` the isometry induced by `f` and `x` the basis vector.
    exact congrFun (congrArg (hyperbolicIsoStandard b).hom <|
      congrArg ((hyperbolic R).map f.asIso.hom) <|
        (hyperbolicIsoStandard b).hom_inv_id_apply (b.polarizationBasis j)) i
  rw [hinv]
  ext (i | i) (j | j) <;> rw [key] <;> simp [LinearMap.toMatrix_apply]

end Basis

section Tensorator

variable (P Q : FiniteProjectiveModule.{u} R) (x : (P × Dual R P) × (Q × Dual R Q))

private theorem isoMk_polarizationFormProd_hom_apply :
    (isoMk (X := (hyperbolic R).obj P ⊗ (hyperbolic R).obj Q) (Y := (hyperbolic R).obj (P ⊗ Q))
      (polarizationFormProd R P Q)).hom x = ((x.1.1, x.2.1), x.1.2.coprod x.2.2) :=
  (isoMk_hom_apply _ _).trans (polarizationFormProd_apply x)

-- The two components in the form in which `simp` meets them below. The lemmas
-- `polarizationFormProd_apply` and `LinearMap.coprod_apply` are about products of modules, and do
-- not match at the modules underlying tensor products.
private theorem isoMk_polarizationFormProd_hom_apply_fst :
    ((isoMk (X := (hyperbolic R).obj P ⊗ (hyperbolic R).obj Q) (Y := (hyperbolic R).obj (P ⊗ Q))
      (polarizationFormProd R P Q)).hom x).1 = (x.1.1, x.2.1) :=
  congrArg Prod.fst (isoMk_polarizationFormProd_hom_apply P Q x)

private theorem isoMk_polarizationFormProd_hom_apply_snd
    (y : (P ⊗ Q : FiniteProjectiveModule.{u} R)) :
    ((isoMk (X := (hyperbolic R).obj P ⊗ (hyperbolic R).obj Q) (Y := (hyperbolic R).obj (P ⊗ Q))
      (polarizationFormProd R P Q)).hom x).2 y = x.1.2 y.1 + x.2.2 y.2 :=
  (congrArg (fun z : (P × Q) × Dual R (P × Q) ↦ z.2 y)
    (isoMk_polarizationFormProd_hom_apply P Q x)).trans (LinearMap.coprod_apply _ _ y)

end Tensorator

/-- The hyperbolic module of a direct sum is the orthogonal sum of the hyperbolic modules. -/
noncomputable instance : (hyperbolic R).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := isoMk (X := 𝟙_ _) (Y := (hyperbolic R).obj (𝟙_ _))
        { __ := LinearEquiv.ofSubsingleton PUnit (PUnit × Dual R PUnit)
          -- `ofSubsingleton` is the zero map and the form of the unit is zero, by definition.
          map_app' _ _ := (polarizationForm_apply _ _).trans (sub_self 0) }
      μIso P Q := isoMk (X := (hyperbolic R).obj P ⊗ (hyperbolic R).obj Q)
        (Y := (hyperbolic R).obj (P ⊗ Q)) (polarizationFormProd R P Q)
      μIso_hom_natural_left _ _ := by
        ext x
        exact Prod.ext (by simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_fst])
          (LinearMap.ext fun y ↦ by
            simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_snd])
      μIso_hom_natural_right _ _ := by
        ext x
        exact Prod.ext (by simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_fst])
          (LinearMap.ext fun y ↦ by
            simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_snd])
      associativity _ _ _ := by
        ext x
        exact Prod.ext (by simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_fst])
          (LinearMap.ext fun y ↦ by
            simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_snd, add_assoc])
      left_unitality _ := by
        ext x
        exact Prod.ext (by simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_fst])
          (LinearMap.ext fun y ↦ by
            simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_snd])
      right_unitality _ := by
        ext x
        exact Prod.ext (by simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_fst])
          (LinearMap.ext fun y ↦ by
            simp [-hom_isoMk_hom, isoMk_polarizationFormProd_hom_apply_snd]) }

@[simp]
theorem hyperbolic_μ_apply (P Q : FiniteProjectiveModule.{u} R)
    (x : (P × Dual R P) × (Q × Dual R Q)) :
    μ (hyperbolic R) P Q x = ((x.1.1, x.2.1), x.1.2.coprod x.2.2) :=
  isoMk_polarizationFormProd_hom_apply P Q x

@[simp]
theorem hyperbolic_δ_apply (P Q : FiniteProjectiveModule.{u} R) (x : (P × Q) × Dual R (P × Q)) :
    δ (hyperbolic R) P Q x =
      ((x.1.1, x.2 ∘ₗ LinearMap.inl R P Q), (x.1.2, x.2 ∘ₗ LinearMap.inr R P Q)) :=
  (isoMk_inv_apply (X := (hyperbolic R).obj P ⊗ (hyperbolic R).obj Q)
    (Y := (hyperbolic R).obj (P ⊗ Q)) (polarizationFormProd R P Q) x).trans
      (polarizationFormProd_symm_apply x)

noncomputable instance : (hyperbolic R).Braided where
  braided _ _ := by
    ext x
    refine Prod.ext (by simp) (LinearMap.ext fun y ↦ ?_)
    simp only [ConcreteCategory.comp_apply, braiding_hom_apply, hyperbolic_map_apply,
      hyperbolic_μ_apply, LinearEquiv.dualMap_apply]
    rw [LinearMap.coprod_apply, LinearMap.coprod_apply]
    simp [add_comm]

/-! ### The composites with duality -/

variable (R)

private theorem isoMk_refl_hom_apply (P : FiniteProjectiveModule.{u} R) (x : P × Dual R P) :
    (FiniteProjectiveModule.isoMk (X := (forget R).obj ((hyperbolic R).obj P))
      (Y := P ⊗ (FiniteProjectiveModule.dual R).obj P) (.refl R (P × Dual R P))).hom x = x :=
  FiniteProjectiveModule.isoMk_hom_apply (X := (forget R).obj ((hyperbolic R).obj P))
    (Y := P ⊗ (FiniteProjectiveModule.dual R).obj P) (.refl R (P × Dual R P)) x

/-- **The module underlying the hyperbolic module of `P` is `P ⊕ P^∨`**, naturally in `P`. -/
def hyperbolicCompForgetIso :
    hyperbolic R ⋙ forget R ≅
      (𝟭 _).prod' (FiniteProjectiveModule.dual R) ⋙ tensor (FiniteProjectiveModule.{u} R) :=
  NatIso.ofComponents (fun P ↦ FiniteProjectiveModule.isoMk
      (X := (forget R).obj ((hyperbolic R).obj P))
      (Y := P ⊗ (FiniteProjectiveModule.dual R).obj P) (.refl R (P × Dual R P)))
    fun _ ↦ by ext x; simp [isoMk_refl_hom_apply, -FiniteProjectiveModule.hom_isoMk_hom]

variable {R}

/-- The isomorphism `hyperbolicCompForgetIso` is the identity of `P × P^∨`. Not
`@[simp]`, because `simp` first rewrites the source and target, by `Functor.comp_obj`. -/
theorem hyperbolicCompForgetIso_hom_app_apply (P : FiniteProjectiveModule.{u} R)
    (x : P × Dual R P) : (hyperbolicCompForgetIso R).hom.app P x = x :=
  isoMk_refl_hom_apply R P x

/-- The inverse of `hyperbolicCompForgetIso` is the identity of `P × P^∨`. Not
`@[simp]`, because `simp` first rewrites the source and target, by `Functor.comp_obj`. -/
theorem hyperbolicCompForgetIso_inv_app_apply (P : FiniteProjectiveModule.{u} R)
    (x : P × Dual R P) : (hyperbolicCompForgetIso R).inv.app P x = x :=
  FiniteProjectiveModule.isoMk_inv_apply (X := (forget R).obj ((hyperbolic R).obj P))
    (Y := P ⊗ (FiniteProjectiveModule.dual R).obj P) (.refl R (P × Dual R P)) x

instance : NatTrans.IsMonoidal (hyperbolicCompForgetIso R).hom where
  unit := by
    ext x
    -- The module underlying the hyperbolic module of the unit is `PUnit × Dual R PUnit`, by
    -- definition.
    exact Subsingleton.elim (α := PUnit.{u + 1} × Dual R PUnit.{u + 1}) _ _
  tensor _ _ := by
    ext x
    -- Both sides are `((p, q), φ.coprod ψ)` for `x = ((p, φ), (q, ψ))`.
    rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
      FiniteProjectiveModule.tensorHom_apply, hyperbolicCompForgetIso_hom_app_apply,
      hyperbolicCompForgetIso_hom_app_apply, hyperbolicCompForgetIso_hom_app_apply]
    simp [tensorμ]

variable (R)

/-- **The module underlying a symplectic module is self-dual**, by `x ↦ b x`, naturally for
isometries. -/
noncomputable def forgetIsoForgetCompDual :
    forget.{u} R ≅ forget R ⋙ FiniteProjectiveModule.dual R :=
  NatIso.ofComponents (fun X ↦ FiniteProjectiveModule.isoMk (X := (forget R).obj X)
      (Y := (FiniteProjectiveModule.dual R).obj ((forget R).obj X)) X.form.toPerfPair)
    fun {X Y} f ↦ by
      ext x
      refine LinearMap.ext fun y ↦ ?_
      -- For `y = f z` the claim is `b (f x) (f z) = b x z`.
      obtain ⟨z, rfl⟩ := (ConcreteCategory.hom ((forget R).map f)).surjective y
      simp only [Functor.comp_obj, Functor.comp_map, ConcreteCategory.comp_apply,
        FiniteProjectiveModule.hom_isoMk_hom, FiniteProjectiveModule.dual_map_apply,
        LinearEquiv.dualMap_apply]
      rw [LinearEquiv.symm_apply_apply, LinearMap.toPerfPair_apply, LinearMap.toPerfPair_apply,
        forget_map_apply, forget_map_apply]
      exact (ConcreteCategory.hom f).map_app z x

variable {R}

/-- The isomorphism of a symplectic module with its dual sends `x` to the functional `b x`. Not
`@[simp]`, as for `hyperbolicCompForgetIso_hom_app_apply`. -/
theorem forgetIsoForgetCompDual_hom_app_apply (X : SymplecticModule.{u} R) (x : X) :
    (forgetIsoForgetCompDual R).hom.app X x = X.form x :=
  (FiniteProjectiveModule.isoMk_hom_apply (X := (forget R).obj X)
    (Y := (FiniteProjectiveModule.dual R).obj ((forget R).obj X)) X.form.toPerfPair x).trans <|
      X.form.toLinearMap_toPerfPair x

/-- The inverse of `forgetIsoForgetCompDual` sends a functional `φ` to the vector representing it.
Not `@[simp]`, as for `hyperbolicCompForgetIso_hom_app_apply`. -/
theorem form_forgetIsoForgetCompDual_inv_app_apply (X : SymplecticModule.{u} R) (φ : Dual R X) :
    X.form ((forgetIsoForgetCompDual R).inv.app X φ) = φ :=
  (congrArg X.form (FiniteProjectiveModule.isoMk_inv_apply (X := (forget R).obj X)
    (Y := (FiniteProjectiveModule.dual R).obj ((forget R).obj X)) X.form.toPerfPair φ)).trans <|
      X.form.apply_symm_toPerfPair_self φ

instance : NatTrans.IsMonoidal (forgetIsoForgetCompDual R).hom where
  unit := by
    ext x
    -- The dual of the unit is `Dual R PUnit`, by definition.
    exact Subsingleton.elim (α := Dual R PUnit.{u + 1}) _ _
  tensor X Y := by
    ext x
    refine LinearMap.ext fun y ↦ ?_
    simp only [Functor.comp_obj, comp_μ, ConcreteCategory.comp_apply,
      FiniteProjectiveModule.tensorHom_apply, FiniteProjectiveModule.dual_μ_apply,
      FiniteProjectiveModule.dual_map_apply, LinearEquiv.dualMap_apply]
    obtain ⟨z, rfl⟩ := (ConcreteCategory.hom (μ (forget R) X Y)).surjective y
    rw [LinearEquiv.symm_apply_apply, forget_μ_apply, LinearMap.coprod_apply,
      forgetIsoForgetCompDual_hom_app_apply, forgetIsoForgetCompDual_hom_app_apply,
      forgetIsoForgetCompDual_hom_app_apply]
    exact tensorObj_form_apply x z

end TauCeti.SymplecticModule

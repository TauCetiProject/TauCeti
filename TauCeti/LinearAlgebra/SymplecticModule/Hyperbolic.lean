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
* `TauCeti.SymplecticModule.forgetCompDualIso`: the isomorphism of a symplectic module with its
  dual.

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
@[expose]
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
  map_injective h := by ext x; exact congr($h x)

/-- The module underlying an orthogonal sum is the direct sum of the underlying modules. -/
instance : (forget.{v} R).Monoidal :=
  -- Both comparisons are identities: the underlying modules of `X ⊗ Y` and of the unit are
  -- `X × Y` and `PUnit` on both sides, by definition. So the identities hold by definition once
  -- the structure maps of symplectic modules are evaluated.
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (FiniteProjectiveModule R))
      μIso X Y := Iso.refl ((forget R).obj X ⊗ (forget R).obj Y)
      μIso_hom_natural_left f Y := by ext x; exact (whiskerRight_apply f Y x).symm
      μIso_hom_natural_right X f := by ext x; exact (whiskerLeft_apply X f x).symm
      associativity X Y Z := by ext x; exact associator_hom_apply X Y Z x
      left_unitality X := by ext x; exact (leftUnitor_hom_apply X x).symm
      right_unitality X := by ext x; exact (rightUnitor_hom_apply X x).symm }

@[simp]
theorem forget_μ_apply (X Y : SymplecticModule.{v} R) (x : X × Y) :
    μ (forget R) X Y x = x :=
  (rfl)

instance : (forget.{v} R).Braided where
  braided X Y := by ext x; exact braiding_hom_apply X Y x

/-- On automorphisms of the standard symplectic module, forgetting the form is the inclusion of the
symplectic group into the matrices: the matrix of the underlying linear automorphism is the
symplectic matrix. -/
theorem toMatrix'_autEquiv_forget_mapAut (l : Type w) [Fintype l] [DecidableEq l]
    (f : Aut (standard R l)) :
    LinearMap.toMatrix' (((forget R).obj (standard R l)).autEquiv
      ((forget R).mapAut _ f)).toLinearMap = (autStandardEquiv R l f : Matrix (l ⊕ l) (l ⊕ l) R) :=
  Matrix.mulVec_injective <| funext fun x ↦
    (LinearMap.toMatrix'_mulVec _ x).trans <|
      (FiniteProjectiveModule.autEquiv_apply ((forget R).obj (standard R l)) _ x).trans
        (autStandardEquiv_mulVec R l f x).symm

/-! ### The hyperbolic functor -/

variable (R)

/-- **The hyperbolic functor** sends a finitely generated projective module `P` to the symplectic
module `P × P^∨` with the form `((x, ξ), (y, η)) ↦ η x - ξ y`, and a linear equivalence `f` to
`(x, ξ) ↦ (f x, ξ ∘ f⁻¹)`. -/
-- Exposed so that the underlying module of `(hyperbolic R).obj P` is `P × Dual R P`.
@[expose]
def hyperbolic : FiniteProjectiveModule.{u} R ⥤ SymplecticModule.{u} R where
  obj P :=
    { carrier := P × Dual R P
      form := polarizationForm R P
      isAlt := polarizationForm_isAlt R P }
  map f := polarizationFormCongr (ConcreteCategory.hom f)
  map_id P := polarizationFormCongr_refl R P
  map_comp f g := polarizationFormCongr_trans f g

variable {R}

theorem hyperbolic_obj_form (P : FiniteProjectiveModule.{u} R) :
    ((hyperbolic R).obj P).form = polarizationForm R P :=
  (rfl)

theorem hyperbolic_map_apply {P Q : FiniteProjectiveModule.{u} R} (f : P ⟶ Q)
    (x : P × Dual R P) :
    (hyperbolic R).map f x = (f x.1, (ConcreteCategory.hom f).symm.dualMap x.2) :=
  (rfl)

/-- The hyperbolic module of a free module of rank `r` has half-rank `r`. -/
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
      b.polarizationBasis.equivFun := b.polarizationBasis.ext' fun j ↦ by
    ext i
    simp
  exact (isoMk_hom_apply (X := (hyperbolic R).obj P) (Y := standard R l) _ x).trans <|
    (b.polarizationBasis.isometryEquivOfToMatrixEq_apply _ _ x).trans (congr($h x))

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
          (polarizationFormCongr (P.autEquiv f) (b.polarizationBasis j)) i := by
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

/-- The hyperbolic module of a direct sum is the orthogonal sum of the hyperbolic modules. -/
noncomputable instance : (hyperbolic R).Monoidal :=
  -- In each identity the structure maps of symplectic modules are evaluated first. Both sides are
  -- then pairs of a vector and a functional, equal by definition up to the law of `R` named.
  Functor.CoreMonoidal.toMonoidal
    { εIso := (Groupoid.isoEquivHom (𝟙_ _) ((hyperbolic R).obj (𝟙_ _))).symm
        { __ := LinearEquiv.ofBijective (0 : PUnit →ₗ[R] PUnit × Dual R PUnit)
            ⟨Function.injective_of_subsingleton _, fun _ ↦ ⟨0, Subsingleton.elim _ _⟩⟩
          map_app' _ _ := (polarizationForm_apply _ _).trans (sub_self 0) }
      μIso P Q := (Groupoid.isoEquivHom ((hyperbolic R).obj P ⊗ (hyperbolic R).obj Q)
        ((hyperbolic R).obj (P ⊗ Q))).symm (polarizationFormProd R P Q)
      μIso_hom_natural_left _ _ := by
        ext
        simp only [ConcreteCategory.comp_apply, whiskerRight_apply]
        exact Prod.ext rfl (LinearMap.ext fun _ ↦ rfl)
      μIso_hom_natural_right _ _ := by
        ext
        simp only [ConcreteCategory.comp_apply, whiskerLeft_apply]
        exact Prod.ext rfl (LinearMap.ext fun _ ↦ rfl)
      associativity _ _ _ := by
        ext
        simp only [ConcreteCategory.comp_apply, whiskerRight_apply, whiskerLeft_apply,
          associator_hom_apply]
        exact Prod.ext rfl (LinearMap.ext fun _ ↦ add_assoc _ _ _)
      left_unitality _ := by
        ext
        simp only [ConcreteCategory.comp_apply, whiskerRight_apply, leftUnitor_hom_apply]
        exact Prod.ext rfl (LinearMap.ext fun _ ↦ (zero_add _).symm)
      right_unitality _ := by
        ext
        simp only [ConcreteCategory.comp_apply, whiskerLeft_apply, rightUnitor_hom_apply]
        exact Prod.ext rfl (LinearMap.ext fun _ ↦ (add_zero _).symm) }

theorem hyperbolic_μ_apply (P Q : FiniteProjectiveModule.{u} R)
    (x : (P × Dual R P) × (Q × Dual R Q)) :
    μ (hyperbolic R) P Q x = ((x.1.1, x.2.1), x.1.2.coprod x.2.2) :=
  (rfl)

noncomputable instance : (hyperbolic R).Braided where
  braided _ _ := by
    ext
    simp only [ConcreteCategory.comp_apply, braiding_hom_apply]
    exact Prod.ext rfl (LinearMap.ext fun _ ↦ add_comm _ _)

/-! ### The composites with duality -/

variable (R)

/-- **The module underlying the hyperbolic module of `P` is `P ⊕ P^∨`**, naturally in `P`. -/
def hyperbolicCompForgetIso :
    hyperbolic R ⋙ forget R ≅
      (𝟭 _).prod' (FiniteProjectiveModule.dual R) ⋙ tensor (FiniteProjectiveModule.{u} R) :=
  NatIso.ofComponents (fun P ↦ FiniteProjectiveModule.isoMk
      (X := (forget R).obj ((hyperbolic R).obj P))
      (Y := P ⊗ (FiniteProjectiveModule.dual R).obj P) (.refl R (P × Dual R P)))
    fun _ ↦ rfl

instance : NatTrans.IsMonoidal (hyperbolicCompForgetIso R).hom where
  unit := by ext; exact Prod.ext rfl (LinearMap.ext fun _ ↦ rfl)
  tensor _ _ := by ext; exact Prod.ext rfl (LinearMap.ext fun _ ↦ rfl)

/-- **The module underlying a symplectic module is self-dual**, by `x ↦ b x`, naturally for
isometries. -/
noncomputable def forgetCompDualIso :
    forget.{u} R ≅ forget R ⋙ FiniteProjectiveModule.dual R :=
  NatIso.ofComponents (fun X ↦ FiniteProjectiveModule.isoMk (X := (forget R).obj X)
      (Y := (FiniteProjectiveModule.dual R).obj ((forget R).obj X)) X.form.toPerfPair)
    fun {X Y} f ↦ by
      ext x
      refine LinearMap.ext fun y ↦ ?_
      -- The claim is `b (f x) y = b x (f⁻¹ y)`, by definition.
      refine Eq.trans ?_ ((ConcreteCategory.hom f).map_app ((ConcreteCategory.hom f).symm y) x)
      exact congrArg (Y.form (f x)) ((ConcreteCategory.hom f).apply_symm_apply y).symm

instance : NatTrans.IsMonoidal (forgetCompDualIso R).hom where
  unit := by ext; exact LinearMap.ext fun _ ↦ rfl
  tensor X Y := by ext x; exact LinearMap.ext fun y ↦ tensorObj_form_apply (X := X) (Y := Y) x y

end TauCeti.SymplecticModule

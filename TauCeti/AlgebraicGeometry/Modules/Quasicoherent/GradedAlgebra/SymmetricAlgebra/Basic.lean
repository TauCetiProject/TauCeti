/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.Mul
public import TauCeti.Algebra.Category.ModuleCat.Sheaf.SymmetricPower.TensorPow
public import TauCeti.AlgebraicGeometry.Modules.Quasicoherent.GradedAlgebra.Basic
public import TauCeti.AlgebraicGeometry.Modules.SymmetricPower.Quasicoherent

/-!
# The graded symmetric algebra of a quasicoherent sheaf

For a quasicoherent sheaf `F` on a scheme `X`, the symmetric powers `Symⁿ F` are quasicoherent,
and the multiplications `Symⁱ F ⊗ Symʲ F ⟶ Symⁱ⁺ʲ F` together with the unit `𝒪_X ≅ Sym⁰ F` make
`Sym F = ⨁ₙ Symⁿ F` a commutative nonnegatively graded quasicoherent `𝒪_X`-algebra. This file
packages that construction as a functor

`gradedSymmetricAlgebra X : QuasicoherentSheaf X ⥤ GradedQuasicoherentAlgebra X`,

whose value on a morphism `φ : F ⟶ G` is the family of symmetric powers `Symⁿ φ`. Its degree-`n`
component is naturally the symmetric power functor `QuasicoherentSheaf.symmetricPower X n`
(`gradedSymmetricAlgebraDegreeIso`), and its degree-one component recovers `F`
(`gradedSymmetricAlgebraDegreeOneIso`), so the functor is faithful. Its unit and multiplications
are epimorphisms, so `Sym F` is generated in degree one and a graded algebra morphism out of it is
determined in degree one; hence the functor is also full. The graded algebras isomorphic to some
`Sym F` are the coordinate algebras of linear schemes `Spec_X Sym F` over `X` (Stacks Project,
tag 01M1).

## Main declarations

* `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra`: the graded symmetric algebra functor;
* `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_obj_obj_X`,
  `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_map_hom_hom_hom`,
  `TauCeti.AlgebraicGeometry.mul_gradedSymmetricAlgebra` and
  `TauCeti.AlgebraicGeometry.one_gradedSymmetricAlgebra`: its homogeneous components, its action
  on morphisms, its homogeneous multiplication and its unit;
* `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeIso`: the natural isomorphism between
  the degree-`n` component of `Sym F` and the quasicoherent symmetric power `Symⁿ F`;
* `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraDegreeOneIso`: the natural isomorphism between
  the degree-one component of `Sym F` and `F`, and its component
  `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraXOneIso` as an isomorphism of module sheaves;
* `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebraXOneIso_inv_naturality`: naturality of the
  identification of `F` with the degree-one component of `Sym F`;
* `TauCeti.AlgebraicGeometry.tensorPowToGradedSymmetricAlgebra`: the multiplication
  `F^{⊗ n} ⟶ Symⁿ F` into the degree-`n` component (`tensorPowToGradedSymmetricAlgebra_def`),
  computed in degree zero and in degree `n + 1`
  by `tensorPowToGradedSymmetricAlgebra_zero` and `tensorPowToGradedSymmetricAlgebra_succ`, and
  natural in `F` (`tensorPowToGradedSymmetricAlgebra_naturality`), multiplicative
  (`tensorPowAddIso_hom_comp_tensorPowToGradedSymmetricAlgebra`) and an epimorphism
  (`epi_tensorPowToGradedSymmetricAlgebra`);
* `TauCeti.AlgebraicGeometry.isIso_one_gradedSymmetricAlgebra` and
  `TauCeti.AlgebraicGeometry.epi_mul_gradedSymmetricAlgebra`: the unit and the multiplications of
  `Sym F` are respectively an isomorphism and epimorphisms;
* `TauCeti.AlgebraicGeometry.isZero_gradedSymmetricAlgebra_obj_X`: the symmetric powers of
  positive degree of a zero sheaf vanish;
* `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_hom_ext`: a graded algebra morphism out of
  `Sym F` is determined by its degree-one component;
* `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_map_degreeOne`: a graded algebra morphism
  `Sym F ⟶ Sym G` is the graded symmetric algebra of its degree-one component, and
  `TauCeti.AlgebraicGeometry.gradedSymmetricAlgebra_preimage` computes its preimage accordingly;
* `TauCeti.AlgebraicGeometry.QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one`:
  the symmetric algebra map of an epimorphism is an epimorphism in degree one.;
* the instances `(gradedSymmetricAlgebra X).Faithful` and `(gradedSymmetricAlgebra X).Full`.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

namespace AlgebraicGeometry

open _root_.AlgebraicGeometry GradedQuasicoherentAlgebra

universe u

noncomputable section

variable (X : Scheme.{u})

/-- The graded symmetric algebra of a single quasicoherent sheaf, assembled from its homogeneous
components by `GradedQuasicoherentAlgebra.ofHomogeneous`. -/
private def gradedSymmetricAlgebraObj (F : QuasicoherentSheaf X) : GradedQuasicoherentAlgebra X :=
  ofHomogeneous (fun n ↦ (SheafOfModules.symmetricPower X.sheaf n).obj F.obj)
    ((SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app F.obj)
    (SheafOfModules.symmetricPowerMul F.obj) (SheafOfModules.symmetricPowerMul_one_mul F.obj)
    (SheafOfModules.symmetricPowerMul_mul_one F.obj)
    (SheafOfModules.symmetricPowerMul_assoc F.obj) (SheafOfModules.symmetricPowerMul_comm F.obj)

variable {X} in
/-- The homogeneous components of `gradedSymmetricAlgebraObj X F` are the symmetric powers. -/
private theorem gradedSymmetricAlgebraObj_X (F : QuasicoherentSheaf X) :
    (gradedSymmetricAlgebraObj X F).obj.X =
      fun n ↦ (SheafOfModules.symmetricPower X.sheaf n).obj F.obj :=
  ofHomogeneous_obj_X _ _ _ _ _ _ _

variable {X} in
/-- The unit of `gradedSymmetricAlgebraObj X F` is the identification `𝒪_X ≅ Sym⁰ F`. -/
private theorem one_gradedSymmetricAlgebraObj (F : QuasicoherentSheaf X) :
    (gradedSymmetricAlgebraObj X F).obj.toMon.one =
      (SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app F.obj ≫
        eqToHom (congrFun (gradedSymmetricAlgebraObj_X F) 0).symm :=
  one_ofHomogeneous _ _ _ _ _ _ _

variable {X} in
/-- The multiplication of `gradedSymmetricAlgebraObj X F` is the multiplication of symmetric
powers. -/
private theorem mul_gradedSymmetricAlgebraObj (F : QuasicoherentSheaf X) (i j : ℕ) :
    (gradedSymmetricAlgebraObj X F).obj.toMon.mul i j =
      (eqToHom (by rw [gradedSymmetricAlgebraObj_X]; rfl) :
        (gradedSymmetricAlgebraObj X F).obj.X i ⊗ (gradedSymmetricAlgebraObj X F).obj.X j ⟶ _) ≫
        SheafOfModules.symmetricPowerMul F.obj i j ≫
        eqToHom (congrFun (gradedSymmetricAlgebraObj_X F) (i + j)).symm :=
  mul_ofHomogeneous _ _ _ _ _ _ _ i j

/-- The graded symmetric algebra `Sym F = ⨁ₙ Symⁿ F` of a quasicoherent sheaf `F`, as a graded
quasicoherent algebra, functorially in `F`: its homogeneous components are the symmetric powers
`Symⁿ F`, its unit is `𝒪_X ≅ Sym⁰ F`, its homogeneous multiplication is the multiplication of
symmetric powers `Symⁱ F ⊗ Symʲ F ⟶ Symⁱ⁺ʲ F`, and a morphism `φ : F ⟶ G` acts by `Symⁿ φ` in
degree `n`. -/
def gradedSymmetricAlgebra : QuasicoherentSheaf X ⥤ GradedQuasicoherentAlgebra X where
  obj := gradedSymmetricAlgebraObj X
  map {F G} φ := homMkOfEq (gradedSymmetricAlgebraObj_X F) (gradedSymmetricAlgebraObj_X G)
    (one_gradedSymmetricAlgebraObj F) (one_gradedSymmetricAlgebraObj G)
    (mul_gradedSymmetricAlgebraObj F) (mul_gradedSymmetricAlgebraObj G)
    (fun n ↦ (SheafOfModules.symmetricPower X.sheaf n).map φ.hom)
    (((SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.naturality φ.hom).symm.trans
      (Category.id_comp _))
    (SheafOfModules.symmetricPowerMul_naturality φ.hom)
  map_id F := homMkOfEq_id _ _ _ _ _ _ fun n ↦
    (SheafOfModules.symmetricPower X.sheaf n).map_id F.obj
  map_comp φ ψ := homMkOfEq_comp _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ fun n ↦
    ((SheafOfModules.symmetricPower X.sheaf n).map_comp φ.hom ψ.hom).symm

variable {X}

/-- The degree-`n` component of the graded symmetric algebra of `F` is the symmetric power
`Symⁿ F`. -/
@[simp]
theorem gradedSymmetricAlgebra_obj_obj_X (F : QuasicoherentSheaf X) (n : ℕ) :
    ((gradedSymmetricAlgebra X).obj F).obj.X n =
      (SheafOfModules.symmetricPower X.sheaf n).obj F.obj :=
  congrFun (gradedSymmetricAlgebraObj_X F) n

/-- In degree `n`, the graded symmetric algebra acts on a morphism `φ` by `Symⁿ φ`, up to the
identifications `gradedSymmetricAlgebra_obj_obj_X` of the homogeneous components with the
symmetric powers. -/
@[simp]
theorem gradedSymmetricAlgebra_map_hom_hom_hom {F G : QuasicoherentSheaf X} (φ : F ⟶ G) (n : ℕ) :
    ((gradedSymmetricAlgebra X).map φ).hom.hom.hom n =
      eqToHom (gradedSymmetricAlgebra_obj_obj_X F n) ≫
        (SheafOfModules.symmetricPower X.sheaf n).map φ.hom ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X G n).symm :=
  homMkOfEq_hom_hom_hom _ _ _ _ _ _ _ _ _ n

/-- The homogeneous multiplication of the graded symmetric algebra of `F` is the multiplication
of symmetric powers `Symⁱ F ⊗ Symʲ F ⟶ Symⁱ⁺ʲ F`, up to the identifications
`gradedSymmetricAlgebra_obj_obj_X`. -/
@[simp]
theorem mul_gradedSymmetricAlgebra (F : QuasicoherentSheaf X) (i j : ℕ) :
    ((gradedSymmetricAlgebra X).obj F).obj.toMon.mul i j =
      (eqToHom (by rw [gradedSymmetricAlgebra_obj_obj_X, gradedSymmetricAlgebra_obj_obj_X]; rfl) :
        ((gradedSymmetricAlgebra X).obj F).obj.X i ⊗ ((gradedSymmetricAlgebra X).obj F).obj.X j ⟶
          _) ≫
        SheafOfModules.symmetricPowerMul F.obj i j ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X F (i + j)).symm :=
  mul_gradedSymmetricAlgebraObj F i j

/-- The unit of the graded symmetric algebra of `F` is the identification `𝒪_X ≅ Sym⁰ F`, up to
the identification `gradedSymmetricAlgebra_obj_obj_X`. -/
@[simp]
theorem one_gradedSymmetricAlgebra (F : QuasicoherentSheaf X) :
    ((gradedSymmetricAlgebra X).obj F).obj.toMon.one =
      (SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app F.obj ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X F 0).symm :=
  one_gradedSymmetricAlgebraObj F

/-- The degree-`n` component of the graded symmetric algebra of `F`, as a quasicoherent sheaf, has
underlying module sheaf the symmetric power `Symⁿ F`. -/
theorem degree_obj_gradedSymmetricAlgebra_obj (F : QuasicoherentSheaf X) (n : ℕ) :
    ((degree n).obj ((gradedSymmetricAlgebra X).obj F)).obj =
      (SheafOfModules.symmetricPower X.sheaf n).obj F.obj :=
  (degree_obj_obj _ n).trans (gradedSymmetricAlgebra_obj_obj_X F n)

/-- The degree-`n` component functor acts on the graded symmetric algebra of a morphism `φ` by
`Symⁿ φ`, up to the identifications `degree_obj_gradedSymmetricAlgebra_obj`.

This is not a `simp` lemma: `degree_map_hom` and `gradedSymmetricAlgebra_map_hom_hom_hom` already
rewrite its left-hand side, so pass it to `simp` explicitly in place of `degree_map_hom`. -/
theorem degree_map_gradedSymmetricAlgebra_map_hom {F G : QuasicoherentSheaf X} (φ : F ⟶ G)
    (n : ℕ) :
    ((degree n).map ((gradedSymmetricAlgebra X).map φ)).hom =
      eqToHom (degree_obj_gradedSymmetricAlgebra_obj F n) ≫
        (SheafOfModules.symmetricPower X.sheaf n).map φ.hom ≫
        eqToHom (degree_obj_gradedSymmetricAlgebra_obj G n).symm := by
  rw [degree_map_hom, gradedSymmetricAlgebra_map_hom_hom_hom]
  -- The outer transports are composed in `SheafOfModules X.ringCatSheaf` and the inner ones in
  -- `X.Modules`, whose instances `simp` does not identify, so the transports are removed up to
  -- heterogeneous equality.
  exact eq_of_heq (((eqToHom_comp_heq _ _).trans ((comp_eqToHom_heq _ _).trans
    ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)))).trans
      ((eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _)).symm)

variable (X) in
/-- The degree-`n` component of the graded symmetric algebra of a quasicoherent sheaf `F` is
naturally isomorphic to the symmetric power `Symⁿ F` of quasicoherent sheaves. -/
def gradedSymmetricAlgebraDegreeIso (n : ℕ) :
    gradedSymmetricAlgebra X ⋙ degree n ≅ QuasicoherentSheaf.symmetricPower X n :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (eqToIso ((degree_obj_gradedSymmetricAlgebra_obj F n).trans
      (QuasicoherentSheaf.symmetricPower_obj_obj X n F).symm)))
    (fun φ ↦ ObjectProperty.hom_ext _ (by
      simp [-degree_map_hom, degree_map_gradedSymmetricAlgebra_map_hom]))

/-- The component of `gradedSymmetricAlgebraDegreeIso` at `F` is the identification of the
degree-`n` component of the graded symmetric algebra of `F` with `Symⁿ F`. -/
@[simp]
theorem gradedSymmetricAlgebraDegreeIso_hom_app_hom (n : ℕ) (F : QuasicoherentSheaf X) :
    ((gradedSymmetricAlgebraDegreeIso X n).hom.app F).hom =
      eqToHom ((degree_obj_gradedSymmetricAlgebra_obj F n).trans
        (QuasicoherentSheaf.symmetricPower_obj_obj X n F).symm) :=
  (rfl)

/-- The inverse component of `gradedSymmetricAlgebraDegreeIso` at `F` is the identification of
`Symⁿ F` with the degree-`n` component of the graded symmetric algebra of `F`. -/
@[simp]
theorem gradedSymmetricAlgebraDegreeIso_inv_app_hom (n : ℕ) (F : QuasicoherentSheaf X) :
    ((gradedSymmetricAlgebraDegreeIso X n).inv.app F).hom =
      eqToHom ((QuasicoherentSheaf.symmetricPower_obj_obj X n F).trans
        (degree_obj_gradedSymmetricAlgebra_obj F n).symm) :=
  (rfl)

variable (X)

/-- The degree-one component of the graded symmetric algebra of a quasicoherent sheaf `F` is
naturally isomorphic to `F`, through the identification `Sym¹ F ≅ F`. -/
def gradedSymmetricAlgebraDegreeOneIso :
    gradedSymmetricAlgebra X ⋙ degreeOne ≅ 𝟭 (QuasicoherentSheaf X) :=
  NatIso.ofComponents
    (fun F ↦ ObjectProperty.isoMk _ (eqToIso (degree_obj_gradedSymmetricAlgebra_obj F 1) ≪≫
      (SheafOfModules.symmetricPowerOneIso X.sheaf).app F.obj))
    (fun {F G} φ ↦ ObjectProperty.hom_ext _ (by
      -- Naturality is now an equality of underlying module morphisms. Display the
      -- degree-one transport so `degree_map_gradedSymmetricAlgebra_map_hom` matches.
      change ((degree 1).map ((gradedSymmetricAlgebra X).map φ)).hom ≫
          (eqToHom (degree_obj_gradedSymmetricAlgebra_obj G 1) ≫
            (SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app G.obj) =
        (eqToHom (degree_obj_gradedSymmetricAlgebra_obj F 1) ≫
          (SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app F.obj) ≫ φ.hom
      rw [degree_map_gradedSymmetricAlgebra_map_hom]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      erw [(SheafOfModules.symmetricPowerOneIso X.sheaf).hom.naturality]
      rfl))

variable {X}

/-- The component of `gradedSymmetricAlgebraDegreeOneIso` at `F` is the identification
`Sym¹ F ≅ F`, after identifying the degree-one component with `Sym¹ F`. -/
@[simp]
theorem gradedSymmetricAlgebraDegreeOneIso_hom_app_hom (F : QuasicoherentSheaf X) :
    ((gradedSymmetricAlgebraDegreeOneIso X).hom.app F).hom =
      eqToHom (degree_obj_gradedSymmetricAlgebra_obj F 1) ≫
        (SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app F.obj :=
  (rfl)

/-- The inverse component of `gradedSymmetricAlgebraDegreeOneIso` at `F` is the identification
`F ≅ Sym¹ F`, followed by the identification of `Sym¹ F` with the degree-one component. -/
@[simp]
theorem gradedSymmetricAlgebraDegreeOneIso_inv_app_hom (F : QuasicoherentSheaf X) :
    ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F).hom =
      (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F.obj ≫
        eqToHom (degree_obj_gradedSymmetricAlgebra_obj F 1).symm :=
  (rfl)

/-- The degree-one component of the graded symmetric algebra of `F` is isomorphic to `F`, through
the identification `Sym¹ F ≅ F`. This is the isomorphism of module sheaves underlying the component
of `gradedSymmetricAlgebraDegreeOneIso` at `F`. -/
def gradedSymmetricAlgebraXOneIso (F : QuasicoherentSheaf X) :
    ((gradedSymmetricAlgebra X).obj F).obj.X 1 ≅ F.obj :=
  eqToIso (gradedSymmetricAlgebra_obj_obj_X F 1) ≪≫
    (SheafOfModules.symmetricPowerOneIso X.sheaf).app F.obj

/-- The isomorphism `gradedSymmetricAlgebraXOneIso` is the identification `Sym¹ F ≅ F`, after
identifying the degree-one component with `Sym¹ F`. -/
@[simp]
theorem gradedSymmetricAlgebraXOneIso_hom (F : QuasicoherentSheaf X) :
    (gradedSymmetricAlgebraXOneIso F).hom =
      eqToHom (gradedSymmetricAlgebra_obj_obj_X F 1) ≫
        (SheafOfModules.symmetricPowerOneIso X.sheaf).hom.app F.obj :=
  (rfl)

/-- The inverse of `gradedSymmetricAlgebraXOneIso` is the identification `F ≅ Sym¹ F`, followed
by the identification of `Sym¹ F` with the degree-one component. -/
@[simp]
theorem gradedSymmetricAlgebraXOneIso_inv (F : QuasicoherentSheaf X) :
    (gradedSymmetricAlgebraXOneIso F).inv =
      (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.app F.obj ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X F 1).symm :=
  (rfl)

/-- The identification `F ≅ Sym¹ F` is natural: it intertwines a morphism `φ : F ⟶ G` with the
degree-one component of the induced morphism of graded symmetric algebras. -/
theorem gradedSymmetricAlgebraXOneIso_inv_naturality {F G : QuasicoherentSheaf X} (φ : F ⟶ G) :
    (gradedSymmetricAlgebraXOneIso F).inv ≫ ((gradedSymmetricAlgebra X).map φ).hom.hom.hom 1 =
      φ.hom ≫ (gradedSymmetricAlgebraXOneIso G).inv := by
  rw [gradedSymmetricAlgebraXOneIso_inv, gradedSymmetricAlgebraXOneIso_inv,
    gradedSymmetricAlgebra_map_hom_hom_hom]
  have h := (SheafOfModules.symmetricPowerOneIso X.sheaf).inv.naturality φ.hom
  -- The two transports between `Sym¹ F` and the degree-one component cancel. The transports are
  -- typed in `X.Modules` and the other factors in `SheafOfModules X.ringCatSheaf`; the two
  -- category instances agree only up to unfolding, so `simp` cannot reassociate the composite
  -- and the steps are spelled out.
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (eqToHom_trans_assoc _ _ _)).trans ?_)
  refine (congrArg (_ ≫ ·) ((congrArg (· ≫ _) (eqToHom_refl _ _)).trans
    (Category.id_comp _))).trans ?_
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h.symm).trans (Category.assoc _ _ _))

/-- The multiplication `F^{⊗ n} ⟶ Symⁿ F` (`SheafOfModules.tensorPowToSymmetricPower`), with values
in the degree-`n` component of the graded symmetric algebra of `F`. -/
def tensorPowToGradedSymmetricAlgebra (F : QuasicoherentSheaf X) (n : ℕ) :
    TauCeti.tensorPow (C := X.Modules) F.obj n ⟶ ((gradedSymmetricAlgebra X).obj F).obj.X n :=
  SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) F.obj n ≫
    eqToHom (gradedSymmetricAlgebra_obj_obj_X F n).symm

/-- The map `tensorPowToGradedSymmetricAlgebra` is the multiplication `F^{⊗ n} ⟶ Symⁿ F`, followed
by the identification of `Symⁿ F` with the degree-`n` component. -/
theorem tensorPowToGradedSymmetricAlgebra_def (F : QuasicoherentSheaf X) (n : ℕ) :
    tensorPowToGradedSymmetricAlgebra F n =
      SheafOfModules.tensorPowToSymmetricPower (R := X.sheaf) F.obj n ≫
        eqToHom (gradedSymmetricAlgebra_obj_obj_X F n).symm :=
  (rfl)

/-- In degree zero, `F^{⊗ 0} ⟶ Sym⁰ F` is the unit of the graded symmetric algebra. -/
@[simp]
theorem tensorPowToGradedSymmetricAlgebra_zero (F : QuasicoherentSheaf X) :
    tensorPowToGradedSymmetricAlgebra F 0 = ((gradedSymmetricAlgebra X).obj F).obj.toMon.one :=
  (congrArg (· ≫ _) (SheafOfModules.tensorPowToSymmetricPower_zero (R := X.sheaf) F.obj)).trans
    (one_gradedSymmetricAlgebra F).symm

/-- Moving the identifications of a family `Z` with a family `Y` across a tensor product and a
multiplication. -/
private theorem tensorHom_comp_eqToHom_comp {C : Type*} [Category C] [MonoidalCategory C]
    {Y Z : ℕ → C} (h : ∀ k, Z k = Y k) {M N : C} {i j : ℕ} (a : M ⟶ Y i) (b : N ⟶ Y j)
    (mul : Y i ⊗ Y j ⟶ Y (i + j)) :
    ((a ⊗ₘ b) ≫ mul ≫ eqToHom (congrArg Y (add_comm i j))) ≫ eqToHom (h (j + i)).symm =
      ((a ≫ eqToHom (h i).symm) ⊗ₘ (b ≫ eqToHom (h j).symm)) ≫
        (eqToHom (by rw [h, h]) ≫ mul ≫ eqToHom (h (i + j)).symm) ≫
          eqToHom (congrArg Z (add_comm i j)) := by
  obtain rfl : Z = Y := funext h
  simp

/-- In degree `n + 1`, `F^{⊗(n + 1)} ⟶ Symⁿ⁺¹ F` multiplies the first factor, in `Sym¹ F ≅ F`,
with the image of the remaining `n` factors. -/
theorem tensorPowToGradedSymmetricAlgebra_succ (F : QuasicoherentSheaf X) (n : ℕ) :
    tensorPowToGradedSymmetricAlgebra F (n + 1) =
      ((gradedSymmetricAlgebraXOneIso F).inv ⊗ₘ tensorPowToGradedSymmetricAlgebra F n) ≫
        ((gradedSymmetricAlgebra X).obj F).obj.toMon.mul 1 n ≫
          eqToHom (congrArg ((gradedSymmetricAlgebra X).obj F).obj.X (add_comm 1 n)) := by
  rw [tensorPowToGradedSymmetricAlgebra_def, tensorPowToGradedSymmetricAlgebra_def]
  -- the symmetric powers of `F` as sheaves of modules and as `𝒪_X`-modules agree only up to
  -- unfolding
  erw [SheafOfModules.tensorPowToSymmetricPower_succ (R := X.sheaf) F.obj n]
  rw [gradedSymmetricAlgebraXOneIso_inv, mul_gradedSymmetricAlgebra]
  exact tensorHom_comp_eqToHom_comp (fun k ↦ gradedSymmetricAlgebra_obj_obj_X F k) _ _ _

/-- **Multiplicativity.** The multiplication `F^{⊗ n} ⟶ Symⁿ F` into the degree-`n` component
carries the block decomposition `F^{⊗i} ⊗ F^{⊗j} ≅ F^{⊗(j + i)}` of tensor powers to the
multiplication `Symⁱ F ⊗ Symʲ F ⟶ Symⁱ⁺ʲ F` of the graded symmetric algebra. -/
@[reassoc]
theorem tensorPowAddIso_hom_comp_tensorPowToGradedSymmetricAlgebra (F : QuasicoherentSheaf X)
    (i j : ℕ) :
    (TauCeti.tensorPowAddIso (C := X.Modules) F.obj i j).hom ≫
        tensorPowToGradedSymmetricAlgebra F (j + i) =
      (tensorPowToGradedSymmetricAlgebra F i ⊗ₘ tensorPowToGradedSymmetricAlgebra F j) ≫
        ((gradedSymmetricAlgebra X).obj F).obj.toMon.mul i j ≫
          eqToHom (congrArg ((gradedSymmetricAlgebra X).obj F).obj.X (add_comm i j)) := by
  rw [tensorPowToGradedSymmetricAlgebra_def, tensorPowToGradedSymmetricAlgebra_def,
    tensorPowToGradedSymmetricAlgebra_def, mul_gradedSymmetricAlgebra]
  refine (Category.assoc _ _ _).symm.trans ?_
  -- the tensor powers of `F` as sheaves of modules and as `𝒪_X`-modules agree only up to
  -- unfolding
  erw [SheafOfModules.tensorPowAddIso_hom_comp_tensorPowToSymmetricPower (R := X.sheaf) F.obj i j]
  exact tensorHom_comp_eqToHom_comp (fun k ↦ gradedSymmetricAlgebra_obj_obj_X F k) _ _ _

/-- The multiplication `F^{⊗ n} ⟶ Symⁿ F` into the degree-`n` component is natural in `F`: it
intertwines the tensor powers of a morphism `φ : F ⟶ G` with the degree-`n` component of the
induced morphism of graded symmetric algebras. -/
@[reassoc]
theorem tensorPowToGradedSymmetricAlgebra_naturality {F G : QuasicoherentSheaf X} (φ : F ⟶ G)
    (n : ℕ) :
    TauCeti.tensorPowMap φ.hom n ≫ tensorPowToGradedSymmetricAlgebra G n =
      tensorPowToGradedSymmetricAlgebra F n ≫ ((gradedSymmetricAlgebra X).map φ).hom.hom.hom n := by
  rw [tensorPowToGradedSymmetricAlgebra_def, tensorPowToGradedSymmetricAlgebra_def,
    gradedSymmetricAlgebra_map_hom_hom_hom]
  have h := SheafOfModules.tensorPowToSymmetricPower_naturality (R := X.sheaf) φ.hom n
  -- After `h`, the two transports between `Symⁿ F` and the degree-`n` component cancel. As in
  -- `gradedSymmetricAlgebraXOneIso_inv_naturality`, the factors are typed in two category
  -- instances on module sheaves that agree only up to unfolding, so `simp` cannot reassociate the
  -- composite and the steps are spelled out.
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine congrArg (_ ≫ ·) ?_
  exact ((Category.id_comp _).symm.trans (congrArg (· ≫ _) (eqToHom_refl _ _).symm)).trans
    (eqToHom_trans_assoc _ _ _).symm

/-- The multiplication `F^{⊗ n} ⟶ Symⁿ F` into the degree-`n` component is an epimorphism. -/
instance epi_tensorPowToGradedSymmetricAlgebra (F : QuasicoherentSheaf X) (n : ℕ) :
    Epi (tensorPowToGradedSymmetricAlgebra F n) := by
  -- The factors live in the sheaf category, so supply their epimorphism instances explicitly.
  have h {A B : X.Modules} (p : A = B) : Epi (eqToHom p) := (eqToIso p).isIso_hom.epi_of_iso
  rw [tensorPowToGradedSymmetricAlgebra_def]
  exact epi_comp' (SheafOfModules.epi_tensorPowToSymmetricPower (R := X.sheaf) F.obj n) (h _)

/-- The graded symmetric algebra functor is faithful: a morphism of quasicoherent sheaves is
recovered from its action in degree one. -/
instance : (gradedSymmetricAlgebra X).Faithful :=
  CategoryTheory.Functor.Faithful.of_comp_iso (gradedSymmetricAlgebraDegreeOneIso X)

/-- The unit `𝒪_X ⟶ Sym⁰ F` of the graded symmetric algebra is an isomorphism. -/
instance isIso_one_gradedSymmetricAlgebra (F : QuasicoherentSheaf X) :
    IsIso ((gradedSymmetricAlgebra X).obj F).obj.toMon.one := by
  -- The factors live in the sheaf category, so supply their isomorphism instances explicitly.
  have h {A B : X.Modules} (p : A = B) : IsIso (eqToHom p) := (eqToIso p).isIso_hom
  rw [one_gradedSymmetricAlgebra]
  exact IsIso.comp_isIso'
    (inferInstanceAs (IsIso ((SheafOfModules.symmetricPowerZeroIso X.sheaf).inv.app F.obj))) (h _)

/-- The multiplications `Symⁱ F ⊗ Symʲ F ⟶ Symⁱ⁺ʲ F` of the graded symmetric algebra are
epimorphisms; in particular the graded symmetric algebra is generated in degree one. -/
instance epi_mul_gradedSymmetricAlgebra (F : QuasicoherentSheaf X) (i j : ℕ) :
    Epi (((gradedSymmetricAlgebra X).obj F).obj.toMon.mul i j) := by
  -- The factors live in the sheaf category, so supply their epimorphism instances explicitly.
  have h {A B : X.Modules} (p : A = B) : Epi (eqToHom p) := (eqToIso p).isIso_hom.epi_of_iso
  rw [mul_gradedSymmetricAlgebra]
  exact epi_comp' (h _) (epi_comp' (SheafOfModules.epi_symmetricPowerMul (R := X.sheaf) F.obj i j)
    (h _))

open Limits in
/-- The symmetric powers `Symⁿ F` of positive degree of a zero quasicoherent sheaf `F` vanish:
the multiplication `Symⁿ⁻¹ F ⊗ F ⟶ Symⁿ F` is an epimorphism out of a zero sheaf. -/
theorem isZero_gradedSymmetricAlgebra_obj_X {F : QuasicoherentSheaf X} (hF : IsZero F.obj)
    {n : ℕ} (hn : n ≠ 0) : IsZero (((gradedSymmetricAlgebra X).obj F).obj.X n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  set A := ((gradedSymmetricAlgebra X).obj F).obj
  have h1 : IsZero (A.X 1) := hF.of_iso (gradedSymmetricAlgebraXOneIso F)
  have h : IsZero (A.X m ⊗ A.X 1) := (MonoidalCategory.tensorLeft (A.X m)).map_isZero h1
  -- `mul m 1` lands in `A.X (m + 1)` with the addition of the grading monoid `ℕ`, which
  -- instance search does not identify with the goal's `m + 1`; elaborating without the expected
  -- type (`(e :)`) lets it find `epi_mul_gradedSymmetricAlgebra` before unifying with the goal.
  exact (IsZero.of_epi (A.toMon.mul m 1) h :)

/-- Morphisms of graded quasicoherent algebras out of the graded symmetric algebra `Sym F` are
determined by their degree-one components. -/
theorem gradedSymmetricAlgebra_hom_ext {F : QuasicoherentSheaf X}
    {A : GradedQuasicoherentAlgebra X} {f g : (gradedSymmetricAlgebra X).obj F ⟶ A}
    (h : degreeOne.map f = degreeOne.map g) :
    f = g := by
  refine hom_ext_of_epi_mul ?_
  have h' := congrArg (fun f ↦ f.hom) h
  simp only [degree_map_hom] at h'
  -- Cancel the transports explicitly as isomorphisms of scheme modules.
  exact (Iso.cancel_iso_hom_right _ _ (eqToIso (degree_obj_obj A 1).symm)).1
    ((Iso.cancel_iso_hom_left (eqToIso (degree_obj_obj ((gradedSymmetricAlgebra X).obj F) 1))
      _ _).1 h')

/-- Since `Sym F` is generated in degree one, a morphism of graded algebras `φ : Sym F ⟶ Sym G` is
the graded symmetric algebra of its degree-one component `F ⟶ G`. -/
theorem gradedSymmetricAlgebra_map_degreeOne {F G : QuasicoherentSheaf X}
    (φ : (gradedSymmetricAlgebra X).obj F ⟶ (gradedSymmetricAlgebra X).obj G) :
    (gradedSymmetricAlgebra X).map ((gradedSymmetricAlgebraDegreeOneIso X).inv.app F ≫
      degreeOne.map φ ≫ (gradedSymmetricAlgebraDegreeOneIso X).hom.app G) = φ := by
  refine gradedSymmetricAlgebra_hom_ext ?_
  rw [← cancel_mono ((gradedSymmetricAlgebraDegreeOneIso X).hom.app G)]
  exact ((gradedSymmetricAlgebraDegreeOneIso X).hom.naturality _).trans (by simp)

/-- The symmetric algebra map of an epimorphism of quasi-coherent modules is epic in degree one. -/
theorem QuasicoherentSheaf.epi_gradedSymmetricAlgebra_map_one
    (F : QuasicoherentSheaf X) {G : QuasicoherentSheaf X} (q : F.obj ⟶ G.obj) [Epi q] :
    Epi (((gradedSymmetricAlgebra X).map (ObjectProperty.homMk q)).hom.hom.hom 1) := by
  apply GradedQuasicoherentAlgebra.epi_hom_hom_of_epi_degree_map _ 1
  let e := gradedSymmetricAlgebraDegreeOneIso X
  have h :
      ((degree 1).map ((gradedSymmetricAlgebra X).map (ObjectProperty.homMk q))).hom ≫
          (ObjectProperty.ι _).map (e.hom.app G) =
        (ObjectProperty.ι _).map (e.hom.app F) ≫ q :=
    (ObjectProperty.ι _).congr_map (e.hom.naturality (ObjectProperty.homMk q))
  have he : Epi ((ObjectProperty.ι _).map (e.hom.app F) ≫ q) := inferInstance
  rw [← h] at he
  exact (epi_comp_iff_of_isIso _ ((ObjectProperty.ι _).map (e.hom.app G))).mp he

/-- The graded symmetric algebra functor is full: a morphism of graded algebras `Sym F ⟶ Sym G`
is the graded symmetric algebra of its degree-one component
(`gradedSymmetricAlgebra_map_degreeOne`). -/
instance : (gradedSymmetricAlgebra X).Full where
  map_surjective φ := ⟨_, gradedSymmetricAlgebra_map_degreeOne φ⟩

/-- The preimage of a morphism of graded algebras `φ : Sym F ⟶ Sym G` under the graded symmetric
algebra functor is its degree-one component `F ⟶ G`. -/
theorem gradedSymmetricAlgebra_preimage {F G : QuasicoherentSheaf X}
    (φ : (gradedSymmetricAlgebra X).obj F ⟶ (gradedSymmetricAlgebra X).obj G) :
    (gradedSymmetricAlgebra X).preimage φ = (gradedSymmetricAlgebraDegreeOneIso X).inv.app F ≫
      degreeOne.map φ ≫ (gradedSymmetricAlgebraDegreeOneIso X).hom.app G :=
  (gradedSymmetricAlgebra X).map_injective (by
    rw [CategoryTheory.Functor.map_preimage, gradedSymmetricAlgebra_map_degreeOne])

end

end AlgebraicGeometry

end TauCeti

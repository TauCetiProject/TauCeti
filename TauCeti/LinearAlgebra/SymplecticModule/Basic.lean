/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
public import Mathlib.LinearAlgebra.SymplecticGroup
public import TauCeti.LinearAlgebra.BilinearForm.Isometry.Symplectic.Coordinates
public import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis
public import TauCeti.LinearAlgebra.SymplecticGroup
import TauCeti.LinearAlgebra.BilinearForm.BaseChange
import TauCeti.LinearAlgebra.BilinearForm.SymplecticBasis.Unimodular
import TauCeti.LinearAlgebra.PerfectPairing.BaseChange

/-!
# The groupoid of symplectic modules

A *symplectic module* over a commutative ring `R` is a finitely generated projective `R`-module
with a unimodular alternating bilinear form, that is, an alternating form `b` for which
`x ↦ b x` is an isomorphism onto the dual module. Symplectic modules and their isometries form a
groupoid `TauCeti.SymplecticModule R`. For `R = ℤ` its objects are the finite free abelian groups
with a unimodular alternating form, and its group completion under orthogonal sum is the
symplectic K-theory of `ℤ`.

The standard symplectic module `TauCeti.SymplecticModule.standard R l` is `R^{l ⊕ l}` with the form
whose matrix is `Matrix.J l R`. Its automorphism group is the symplectic group
`Matrix.symplecticGroup l R`. Over a principal ideal domain every symplectic module is isometric to
exactly one of the modules `standard R (Fin g)`, so a symplectic module is determined up to
isometry by its rank, which is even.

## Main definitions

* `TauCeti.SymplecticModule R`: symplectic modules over `R`, a groupoid under isometries.
* `TauCeti.SymplecticModule.isoMk`: the isomorphism given by an isometric equivalence.
* `TauCeti.SymplecticModule.standard`: the standard symplectic module on `R^{l ⊕ l}`.
* `TauCeti.SymplecticModule.autStandardEquiv`: `Aut (standard R l) ≃* Matrix.symplecticGroup l R`.
* `TauCeti.SymplecticModule.halfRank`: half the rank of a symplectic module.

## Main results

* `TauCeti.SymplecticModule.two_mul_halfRank`: over an integral domain the rank is even.
* `TauCeti.SymplecticModule.nonempty_iso_standard`: over a principal ideal domain, a symplectic
  module `X` is isometric to `standard R (Fin X.halfRank)`.
* `TauCeti.SymplecticModule.nonempty_iso_iff_halfRank_eq`: over a principal ideal domain, symplectic
  modules are isometric exactly when they have the same half-rank.

## Implementation notes

`Matrix.J l R` takes the value `-1` on the basis vectors at `inl i` and `inr i`. The other sign
gives an isometric module, by exchanging the two halves of the basis.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*,
  Invent. Math. 230 (2022), §3.1.
-/

public section

open CategoryTheory Module Matrix
open scoped TensorProduct

universe w v u

namespace TauCeti

/-- A *symplectic module* over `R`: a finitely generated projective `R`-module with a unimodular
alternating bilinear form. -/
structure SymplecticModule (R : Type u) [CommRing R] where
  /-- The underlying module. -/
  carrier : Type v
  [addCommGroup : AddCommGroup carrier]
  [module : Module R carrier]
  [finite : Module.Finite R carrier]
  [projective : Module.Projective R carrier]
  /-- The bilinear form. -/
  form : LinearMap.BilinForm R carrier
  /-- The form is alternating. -/
  isAlt : form.IsAlt
  /-- The form is unimodular. -/
  [isPerfPair : form.IsPerfPair]

namespace SymplecticModule

attribute [instance] addCommGroup module finite projective isPerfPair

variable {R : Type u} [CommRing R]

instance : CoeSort (SymplecticModule.{v} R) (Type v) := ⟨carrier⟩

/-- Symplectic modules and their isometries form a groupoid. -/
instance : Groupoid (SymplecticModule.{v} R) where
  Hom X Y := X.form.IsometryEquiv Y.form
  id X := .refl X.form
  comp f g := f.trans g
  inv f := f.symm
  inv_comp f := DFunLike.ext _ _ f.apply_symm_apply
  comp_inv f := DFunLike.ext _ _ f.symm_apply_apply

/-- Morphisms of symplectic modules act on the underlying modules as isometric equivalences. -/
instance : ConcreteCategory (SymplecticModule.{v} R) fun X Y ↦ X.form.IsometryEquiv Y.form where
  hom f := f
  ofHom f := f

/-- An isometry is determined by its values. -/
@[ext]
theorem hom_ext {X Y : SymplecticModule.{v} R} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g :=
  ConcreteCategory.hom_ext _ _ h

/-- The isomorphism of symplectic modules given by an isometric equivalence of their forms. -/
def isoMk {X Y : SymplecticModule.{v} R} (e : X.form.IsometryEquiv Y.form) : X ≅ Y :=
  (Groupoid.isoEquivHom X Y).symm (ConcreteCategory.ofHom e)

@[simp]
theorem hom_isoMk_hom {X Y : SymplecticModule.{v} R} (e : X.form.IsometryEquiv Y.form) :
    ConcreteCategory.hom (isoMk e).hom = e :=
  (rfl)

@[simp]
theorem hom_isoMk_inv {X Y : SymplecticModule.{v} R} (e : X.form.IsometryEquiv Y.form) :
    ConcreteCategory.hom (isoMk e).inv = e.symm :=
  (rfl)

theorem isoMk_hom_apply {X Y : SymplecticModule.{v} R} (e : X.form.IsometryEquiv Y.form) (x : X) :
    (isoMk e).hom x = e x :=
  (rfl)

theorem isoMk_inv_apply {X Y : SymplecticModule.{v} R} (e : X.form.IsometryEquiv Y.form) (y : Y) :
    (isoMk e).inv y = e.symm y :=
  (rfl)

/-- Two symplectic modules are isomorphic exactly when their forms are equivalent. -/
theorem nonempty_iso_iff_equivalent {X Y : SymplecticModule.{v} R} :
    Nonempty (X ≅ Y) ↔ X.form.Equivalent Y.form :=
  (Groupoid.isoEquivHom X Y).nonempty_congr

/-! ### Automorphism groups -/

section Aut

variable (X : SymplecticModule.{v} R)

/-- The automorphisms of a symplectic module are the isometries of its form. -/
def autEquivIsometryGroup : Aut X ≃* X.form.isometryGroup where
  toFun f := (LinearMap.BilinForm.isometryGroupEquivIsometryEquiv X.form).symm
    (ConcreteCategory.hom (C := SymplecticModule.{v} R) f.asIso.hom)
  invFun g := .of <| isoMk (LinearMap.BilinForm.isometryGroupEquivIsometryEquiv X.form g)
  left_inv f := by
    ext x
    simp
  right_inv _ := Equiv.symm_apply_apply _ _
  map_mul' f g := by
    ext x
    simp

@[simp]
theorem autEquivIsometryGroup_apply (f : Aut X) (x : X) :
    (X.autEquivIsometryGroup f : X ≃ₗ[R] X) x = f.asIso.hom x :=
  congrFun (LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv_symm X.form _) x

@[simp]
theorem autEquivIsometryGroup_symm_apply (g : X.form.isometryGroup) (x : X) :
    (X.autEquivIsometryGroup.symm g).asIso.hom x = (g : X ≃ₗ[R] X) x :=
  congrFun (LinearMap.BilinForm.coe_isometryGroupEquivIsometryEquiv X.form g) x

end Aut

/-! ### Standard symplectic modules -/

section Standard

variable (R) (l : Type w) [Fintype l] [DecidableEq l]

/-- The standard symplectic module on `R^{l ⊕ l}`, whose form has the matrix `Matrix.J l R` in the
standard basis. -/
abbrev standard : SymplecticModule.{max u w} R where
  carrier := l ⊕ l → R
  form := Matrix.toBilin' (J l R)
  isAlt := isAlt_toBilin'_J l R
  isPerfPair := LinearMap.BilinForm.isPerfPair_of_toMatrix_eq_J (b := Pi.basisFun R (l ⊕ l)) <| by
    rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']

/-- The standard basis is a symplectic basis of the standard symplectic module. -/
@[simp]
theorem toMatrix_basisFun_standard_form :
    LinearMap.BilinForm.toMatrix (Pi.basisFun R (l ⊕ l)) (standard R l).form = J l R := by
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin']

/-- **The automorphism group of the standard symplectic module** on `R^{l ⊕ l}` is the symplectic
group. An automorphism corresponds to its matrix in the standard basis. -/
noncomputable def autStandardEquiv : Aut (standard R l) ≃* symplecticGroup l R :=
  (standard R l).autEquivIsometryGroup.trans <|
    LinearMap.BilinForm.isometryGroupEquivSymplecticGroup (Pi.basisFun R (l ⊕ l))
      (toMatrix_basisFun_standard_form R l)

/-- The symplectic matrix of an automorphism of the standard symplectic module acts on vectors as
the automorphism does. -/
@[simp]
theorem autStandardEquiv_mulVec (f : Aut (standard R l)) (x : l ⊕ l → R) :
    (autStandardEquiv R l f : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ x = f.asIso.hom x := by
  rw [autStandardEquiv, MulEquiv.trans_apply,
    LinearMap.BilinForm.coe_isometryGroupEquivSymplecticGroup, LinearMap.toMatrix_eq_toMatrix',
    LinearMap.toMatrix'_mulVec, LinearEquiv.coe_toLinearMap, autEquivIsometryGroup_apply]

/-- The automorphism of the standard symplectic module given by a symplectic matrix is
multiplication by this matrix. -/
theorem autStandardEquiv_symm_apply (A : symplecticGroup l R) (x : l ⊕ l → R) :
    ((autStandardEquiv R l).symm A).asIso.hom x =
      (A : Matrix (l ⊕ l) (l ⊕ l) R) *ᵥ x := by
  rw [← autStandardEquiv_mulVec, MulEquiv.apply_symm_apply]

end Standard

/-! ### Half-rank -/

/-- Half the rank of a symplectic module. Over an integral domain the rank is even, see
`TauCeti.SymplecticModule.two_mul_halfRank`. -/
noncomputable def halfRank (X : SymplecticModule.{v} R) : ℕ := finrank R X / 2

theorem halfRank_def (X : SymplecticModule.{v} R) : X.halfRank = finrank R X / 2 :=
  (rfl)

/-- A symplectic module with a symplectic basis indexed by `l ⊕ l` has half-rank `#l`. -/
theorem halfRank_eq_card_of_basis [Nontrivial R] {l : Type*} [Fintype l]
    (X : SymplecticModule.{v} R) (b : Basis (l ⊕ l) R X) : X.halfRank = Fintype.card l := by
  rw [halfRank_def, finrank_eq_card_basis b, Fintype.card_sum]
  lia

@[simp]
theorem halfRank_standard [Nontrivial R] (l : Type w) [Fintype l] [DecidableEq l] :
    (standard R l).halfRank = Fintype.card l :=
  halfRank_eq_card_of_basis _ (Pi.basisFun R (l ⊕ l))

/-- Isomorphic symplectic modules have the same half-rank. -/
theorem halfRank_eq_of_iso {X Y : SymplecticModule.{v} R} (e : X ≅ Y) :
    X.halfRank = Y.halfRank := by
  rw [halfRank_def, halfRank_def, (ConcreteCategory.hom e.hom).toLinearEquiv.finrank_eq]

/-- Over an integral domain the rank of a symplectic module is even. -/
theorem two_mul_halfRank [IsDomain R] (X : SymplecticModule.{v} R) :
    2 * X.halfRank = finrank R X := by
  -- After extending scalars to the fraction field there is a symplectic basis.
  let K := FractionRing R
  obtain ⟨m, b, -⟩ :=
    (X.isAlt.baseChange (A := K)).exists_basis_toMatrix_eq_J_of_isPerfPair
  have h : finrank R X = finrank K (K ⊗[R] X) := by
    rw [IsLocalization.finrank_eq K (nonZeroDivisors R) le_rfl,
      IsLocalizedModule.finrank_eq (nonZeroDivisors R) (TensorProduct.mk R K X 1) le_rfl]
  rw [halfRank_def, h, finrank_eq_card_basis b, Fintype.card_sum, Fintype.card_fin]
  lia

/-! ### Classification over a principal ideal domain -/

section PID

variable [IsDomain R] [IsPrincipalIdealRing R]

/-- **The symplectic basis theorem** for symplectic modules over a principal ideal domain. -/
theorem exists_basis_toMatrix_eq_J (X : SymplecticModule.{v} R) :
    ∃ b : Basis (Fin X.halfRank ⊕ Fin X.halfRank) R X,
      LinearMap.BilinForm.toMatrix b X.form = J (Fin X.halfRank) R := by
  obtain ⟨m, b, hb⟩ := X.isAlt.exists_basis_toMatrix_eq_J_of_isPerfPair
  obtain rfl : X.halfRank = m := by simpa using X.halfRank_eq_card_of_basis b
  exact ⟨b, hb⟩

/-- **Classification of symplectic modules.** Over a principal ideal domain, two symplectic modules
are isometric exactly when they have the same half-rank. -/
theorem nonempty_iso_iff_halfRank_eq {X Y : SymplecticModule.{v} R} :
    Nonempty (X ≅ Y) ↔ X.halfRank = Y.halfRank := by
  refine ⟨fun ⟨e⟩ ↦ halfRank_eq_of_iso e, fun h ↦ ?_⟩
  obtain ⟨b, hb⟩ := X.exists_basis_toMatrix_eq_J
  obtain ⟨c, hc⟩ := h ▸ Y.exists_basis_toMatrix_eq_J
  exact ⟨isoMk (b.isometryEquivOfToMatrixEq c (hb.trans hc.symm))⟩

/-- Over a principal ideal domain, every symplectic module is isometric to the standard symplectic
module of the same half-rank. -/
theorem nonempty_iso_standard (X : SymplecticModule.{u} R) :
    Nonempty (X ≅ standard R (Fin X.halfRank)) :=
  nonempty_iso_iff_halfRank_eq.2 (by simp)

end PID

end SymplecticModule

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Linear.SplitSimpleFamily.Opposite
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Contragredient
public import TauCeti.CategoryTheory.Monoidal.FSymbols.FusionBasis.SplittingBasis
public import TauCeti.CategoryTheory.Monoidal.Preadditive.Opposite

/-!
# The contragredient F-symbols and the opposite category

Let `φ` be a fusion basis of a split simple family `S` in a monoidal `R`-linear category `C`, with
dual splitting bases `ψ^{ab→c}` of `S c ⟶ S a ⊗ S b`. The opposite category `Cᵒᵖ` is monoidal, with
the same tensor product of objects, and `ψ^{ab→c}`, read as a basis of
`op (S a) ⊗ op (S b) ⟶ op (S c)`, is a fusion basis of the family `op (S a)`, for the same fusion
rules. The F-symbols of `Cᵒᵖ` in this basis are the contragredient of those of `C` in `φ`: the
F-matrices are `((F^{abc}_d)⁻¹)ᵀ`.

## Main definitions

* `TauCeti.FusionBasis.op`: the fusion basis of `Cᵒᵖ` given by the splitting bases.

## Main results

* `TauCeti.FusionBasis.op_left` and `TauCeti.FusionBasis.op_right`: its left and right families are
  the left and right splitting families.
* `TauCeti.FusionBasis.op_splittingBasis`, `TauCeti.FusionBasis.op_splittingLeft` and
  `TauCeti.FusionBasis.op_splittingRight`: its splitting bases and splitting families are the
  original fusion bases and families.
* `TauCeti.FusionBasis.op_fSymbols`: its F-symbols are the contragredient F-symbols.

## References

* A. Kitaev, *Anyons in an exactly solved model and beyond*, Ann. Physics 321 (2006),
  Appendix E, §E.1, for the fusion and splitting spaces of a fusion category.
-/

public section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Linear CategoryTheory.MonoidalCategory
  Opposite

universe w v u u'

namespace TauCeti.FusionBasis

variable {R : Type w} [CommSemiring R]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear R C] [MonoidalCategory C]
variable [HasFiniteBiproducts C]
variable {ι : Type u'} {S : ι → C} {N : FusionRules ι} (φ : FusionBasis R S N)
variable (hS : IsSplitSimpleFamily R S)

/-- The **opposite of a fusion basis**: the splitting bases `ψ^{ab→c}` of `S c ⟶ S a ⊗ S b`, as
bases of `op (S a) ⊗ op (S b) ⟶ op (S c)`, are a fusion basis of the family `op (S a)` in the
opposite category. -/
protected def op : FusionBasis R (fun a ↦ op (S a)) N where
  unitIso := φ.unitIso.symm.op
  basis a b c := (φ.splittingBasis hS a b c).map (opLinearEquiv R (S c) (S a ⊗ S b))
  basis_unitLeft a := by
    rw [Module.Basis.map_apply, splittingBasis_unitLeft]
    exact (opLinearEquiv_apply R _).trans (by simp)
  basis_unitRight a := by
    rw [Module.Basis.map_apply, splittingBasis_unitRight]
    exact (opLinearEquiv_apply R _).trans (by simp)

@[simp]
theorem op_unitIso : (φ.op hS).unitIso = φ.unitIso.symm.op := (rfl)

/-- The basis vectors of the opposite fusion basis are the splitting basis vectors. -/
@[simp]
theorem op_basis (a b c : ι) (i : Fin (N.N a b c)) :
    (φ.op hS).basis a b c i = (φ.splittingBasis hS a b c i).op := by
  rw [FusionBasis.op, Module.Basis.map_apply, opLinearEquiv_apply]

/-- The splitting basis vectors of the opposite fusion basis are the original fusion basis
vectors. -/
@[simp]
theorem op_splittingBasis (a b c : ι) (i : Fin (N.N a b c)) :
    (φ.op hS).splittingBasis hS.op a b c i = (φ.basis a b c i).op := by
  rw [splittingBasis_eq_homToDual, FusionBasis.op]
  simp only [splittingBasis_eq_homToDual]
  exact (DFunLike.congr_fun (hS.homToDual_op (φ.basis a b c)) i).trans
    ((Module.Basis.map_apply _ _ _).trans (opLinearEquiv_apply R _))

/-- The left family of the opposite fusion basis is the left splitting family. -/
@[simp]
theorem op_left (a b c d : ι) (x : N.Left a b c d) :
    (φ.op hS).left a b c d x = (φ.splittingLeft hS a b c d x).op := by
  obtain ⟨e, i, j⟩ := x
  simp

/-- The right family of the opposite fusion basis is the right splitting family. -/
@[simp]
theorem op_right (a b c d : ι) (y : N.Right a b c d) :
    (φ.op hS).right a b c d y = (φ.splittingRight hS a b c d y).op := by
  obtain ⟨f, k, l⟩ := y
  simp

/-- The left splitting family of the opposite fusion basis is the left family. -/
@[simp]
theorem op_splittingLeft (a b c d : ι) (x : N.Left a b c d) :
    (φ.op hS).splittingLeft hS.op a b c d x = (φ.left a b c d x).op := by
  obtain ⟨e, i, j⟩ := x
  simp

/-- The right splitting family of the opposite fusion basis is the right family. -/
@[simp]
theorem op_splittingRight (a b c d : ι) (y : N.Right a b c d) :
    (φ.op hS).splittingRight hS.op a b c d y = (φ.right a b c d y).op := by
  obtain ⟨f, k, l⟩ := y
  simp

variable [MonoidalPreadditive C] [MonoidalLinear R C] [Fintype ι] [DecidableEq ι]

/-- **The contragredient is the F-symbol system of the opposite category**: in the opposite fusion
basis, the F-symbols of `Cᵒᵖ` are the contragredient of the F-symbols of `C`. -/
@[simp]
theorem op_fSymbols : (φ.op hS).fSymbols hS.op = (φ.fSymbols hS).contragredient := by
  refine ((φ.op hS).eq_fSymbols_of_left_eq hS.op fun a b c d x ↦ Quiver.Hom.unop_inj ?_).symm
  have h := φ.splittingLeft_comp_associator hS a b c d x
  rw [← Iso.eq_comp_inv] at h
  simpa using h

end TauCeti.FusionBasis

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Norm.Defs
public import Mathlib.RingTheory.TensorProduct.Free
public import Mathlib.RingTheory.TensorProduct.Maps
public import TauCeti.Algebra.MvPolynomial.Lift
import TauCeti.RingTheory.Localization.AlgHom
import TauCeti.RingTheory.NormTrace.BaseChange

/-!
# Units of a finite free algebra as a principal open

Let `A` be an associative algebra with a finite basis `b` over a commutative ring `R`.
The determinant `N` of left multiplication by the universal element is a polynomial in
the coordinates. The principal open `D(N)` represents the units of `A`. Over an arbitrary
commutative `R`-algebra `S` one must require the determinant to be a unit of `S`.
The weaker condition that it be nonzero does suffice over fields.

* `TauCeti.UnitGroup.pointsEquiv` identifies the `S`-points with `(A ⊗[R] S)ˣ`.
* `TauCeti.UnitGroup.pointsEquiv_comp` proves naturality in `S`.
* `TauCeti.UnitGroup.basePointsEquiv` specializes this identification to `Aˣ`.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti.UnitGroup

section Affine

variable {R A ι : Type*} [CommSemiring R] [AddCommMonoid A] [Module R A]
    (b : Module.Basis ι R A)
variable (S : Type*) [CommSemiring S] [Algebra R S]

/-- Affine space in the basis `b`, written with the scalar extension on the left. -/
def affinePointsEquiv [Finite ι] : (MvPolynomial ι R →ₐ[R] S) ≃ S ⊗[R] A :=
  (aevalEquiv ι R S).symm.trans (Algebra.TensorProduct.basis S b).equivFun.symm.toEquiv

variable {S}

/-- Evaluating the variables gives the coordinates of the corresponding tensor. -/
theorem affinePointsEquiv_apply [Fintype ι] (f : MvPolynomial ι R →ₐ[R] S) :
    affinePointsEquiv b S f = ∑ i, f (X i) ⊗ₜ[R] b i := by
  simp [affinePointsEquiv, Module.Basis.equivFun_symm_apply, TensorProduct.smul_tmul']

end Affine

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] [Fintype ι]
    (b : Module.Basis ι R A)

/-- The determinant of left multiplication by the universal element in the basis `b`. -/
@[expose]
def normPolynomial : MvPolynomial ι R :=
  Algebra.norm (MvPolynomial ι R) (∑ i, (X i : MvPolynomial ι R) ⊗ₜ[R] b i)

/-- The coordinate ring of the principal open where the norm is invertible. -/
abbrev CoordinateRing := Localization.Away (normPolynomial b)

variable {S : Type*} [CommRing S] [Algebra R S]

/-- Evaluation of the norm polynomial computes the norm after extension of scalars. -/
theorem map_normPolynomial (f : MvPolynomial ι R →ₐ[R] S) :
    f (normPolynomial b) = Algebra.norm S (affinePointsEquiv b S f) := by
  rw [affinePointsEquiv_apply, b.norm_sum_tmul_eq_aeval]
  exact DFunLike.congr_fun (aeval_unique f) (normPolynomial b)

/-- The generic determinant evaluates to one at the identity, so it is nonzero. -/
theorem normPolynomial_ne_zero [Nontrivial R] : normPolynomial b ≠ 0 := by
  let f := (affinePointsEquiv b R).symm 1
  have h : f (normPolynomial b) = 1 := by simp [map_normPolynomial, f]
  exact fun hz ↦ zero_ne_one ((map_zero f).symm.trans (hz ▸ h))

/-- Invertibility is detected by the norm, even in a noncommutative algebra. -/
theorem isUnit_map_normPolynomial_iff (f : MvPolynomial ι R →ₐ[R] S) :
    IsUnit (f (normPolynomial b)) ↔ IsUnit (affinePointsEquiv b S f) := by
  let := Module.Free.of_basis (Algebra.TensorProduct.basis S b)
  let := Module.Finite.of_basis (Algebra.TensorProduct.basis S b)
  rw [map_normPolynomial, Algebra.norm_apply, ← LinearMap.isUnit_iff_isUnit_det,
    Algebra.lmul_isUnit_iff]

variable (S)

/-- The points of the principal open `D(N)` are exactly the units after scalar extension. -/
def pointsEquiv : (CoordinateRing b →ₐ[R] S) ≃ (A ⊗[R] S)ˣ := by
  let j := IsScalarTower.toAlgHom R (MvPolynomial ι R) (CoordinateRing b)
  let e := Equiv.ofInjective (fun f : CoordinateRing b →ₐ[R] S ↦ f.comp j)
    (fun _ _ h ↦ IsLocalization.algHom_ext (Submonoid.powers (normPolynomial b)) h)
  let u := Submonoid.unitsTypeEquivIsUnitSubmonoid (M := S ⊗[R] A)
  refine e.trans ((Equiv.subtypeEquiv (affinePointsEquiv b S) ?_).trans
    (u.symm.toEquiv.trans (Units.mapEquiv (Algebra.TensorProduct.comm R S A).toMulEquiv).toEquiv))
  intro f
  simp only [j, IsLocalization.Away.range_comp_toAlgHom (normPolynomial b), Set.mem_ofPred_eq,
    IsUnit.mem_submonoid_iff, isUnit_map_normPolynomial_iff]

variable {S}

/-- The underlying tensor has coordinates given by the images of the variables. -/
theorem coe_pointsEquiv (f : CoordinateRing b →ₐ[R] S) :
    (pointsEquiv b S f : A ⊗[R] S) =
      ∑ i, b i ⊗ₜ[R] f (algebraMap (MvPolynomial ι R) (CoordinateRing b) (X i)) := by
  change Algebra.TensorProduct.comm R S A (affinePointsEquiv b S
    (f.comp (IsScalarTower.toAlgHom R (MvPolynomial ι R) (CoordinateRing b)))) = _
  rw [affinePointsEquiv_apply]
  simp

/-- The inverse correspondence evaluates a coordinate at the matching coefficient. -/
theorem pointsEquiv_symm_apply_X (u : (A ⊗[R] S)ˣ) (i : ι) :
    (pointsEquiv b S).symm u (algebraMap _ (CoordinateRing b) (X i : MvPolynomial ι R)) =
      (Algebra.TensorProduct.basis S b).repr
        (Algebra.TensorProduct.comm R A S (u : A ⊗[R] S)) i := by
  obtain ⟨f, rfl⟩ := (pointsEquiv b S).surjective u
  rw [Equiv.symm_apply_apply, coe_pointsEquiv]
  classical
  simp [Algebra.TensorProduct.basis_repr_tmul, Module.Basis.repr_self, Finsupp.single_apply]

/-- The identification with units is natural for every map of scalar algebras. -/
theorem pointsEquiv_comp {T : Type*} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (f : CoordinateRing b →ₐ[R] S) :
    pointsEquiv b T (g.comp f) = Units.map
      (Algebra.TensorProduct.map (AlgHom.id R A) g : A ⊗[R] S →* A ⊗[R] T)
      (pointsEquiv b S f) := by
  apply Units.ext
  simp [coe_pointsEquiv]

/-- Over the base ring, the principal open recovers the group of units of `A`. -/
def basePointsEquiv : (CoordinateRing b →ₐ[R] R) ≃ Aˣ :=
  (pointsEquiv b R).trans (Units.mapEquiv (Algebra.TensorProduct.rid R R A).toMulEquiv).toEquiv

end TauCeti.UnitGroup

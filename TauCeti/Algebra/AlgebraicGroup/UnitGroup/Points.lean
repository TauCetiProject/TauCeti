/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.Norm.Generic
import TauCeti.RingTheory.Localization.AlgHom

/-!
# Units of a finite free algebra as a principal open

Let `A` be an associative algebra with a finite basis `b` over a commutative ring `R`.
The determinant `N` of left multiplication by the universal element is a polynomial in
the coordinates. The principal open `D(N)` represents the units of `A`. Over an arbitrary
commutative `R`-algebra `S` one must require the determinant to be a unit of `S`.
The weaker condition that it be nonzero does suffice over fields. The generic determinant
evaluates to one at the identity and is nonzero over any nontrivial base ring.

* `TauCeti.UnitGroup.pointsEquiv` identifies the `S`-points with `(A ⊗[R] S)ˣ`.
* `TauCeti.UnitGroup.pointsEquiv_comp` proves naturality in `S`.
* `TauCeti.UnitGroup.algEquivOfUniversalUnit` identifies the coordinate ring with any algebra
  carrying a universal unit.
* `TauCeti.UnitGroup.basePointsEquiv` specializes this identification to `Aˣ`.

For the commutative case see `TauCeti.Algebra.WeilRestriction.multiplicativeGroupAlgEquiv`.

## References

* P. Gille, *Torsors over affine curves* (PCMI, July 2024),
  [§2.2(c)](https://www.ias.edu/sites/default/files/pcmi5juillet%20Gille.pdf), the GL₁ construction.
-/

public section

noncomputable section

open scoped TensorProduct
open MvPolynomial

namespace TauCeti.UnitGroup

variable {R A ι : Type*} [CommRing R] [Ring A] [Algebra R A] (b : Module.Basis ι R A)

/-- The coordinate ring of the principal open where the norm is invertible. -/
abbrev CoordinateRing [Finite ι] := Localization.Away b.normForm

variable {S : Type*} [CommRing S] [Algebra R S]

variable (S) in
/-- The points of the principal open `D(N)` are exactly the units after scalar extension. -/
def pointsEquiv [Finite ι] : (CoordinateRing b →ₐ[R] S) ≃ (A ⊗[R] S)ˣ := by
  let j := IsScalarTower.toAlgHom R (MvPolynomial ι R) (CoordinateRing b)
  let e := Equiv.ofInjective (fun f : CoordinateRing b →ₐ[R] S ↦ f.comp j)
    (fun _ _ h ↦ IsLocalization.algHom_ext (Submonoid.powers (b.normForm)) h)
  let u := Submonoid.unitsTypeEquivIsUnitSubmonoid (M := S ⊗[R] A)
  refine e.trans ((Equiv.subtypeEquiv (b.affinePointsEquiv S) ?_).trans
    (u.symm.toEquiv.trans (Units.mapEquiv (Algebra.TensorProduct.comm R S A).toMulEquiv).toEquiv))
  intro f
  simp only [j, IsLocalization.Away.range_comp_toAlgHom (b.normForm), Set.mem_ofPred_eq,
    IsUnit.mem_submonoid_iff, b.isUnit_map_normForm_iff]

/-- Forgetting the unit gives the affine point with the tensor factors exchanged. -/
theorem coe_pointsEquiv_eq_comm_affinePointsEquiv [Finite ι]
    (f : CoordinateRing b →ₐ[R] S) :
    (pointsEquiv b S f : A ⊗[R] S) = Algebra.TensorProduct.comm R S A
      (b.affinePointsEquiv S
        (f.comp (IsScalarTower.toAlgHom R (MvPolynomial ι R) (CoordinateRing b)))) := by
  simp only [pointsEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply]
  -- `Equiv.ofInjective` stores the composite with `j` as its subtype value. The inverse
  -- unit-submonoid equivalence takes `IsUnit.unit`, whose underlying value is the given
  -- subtype value by definition (`IsUnit.unit_spec`).
  exact Units.coe_mapEquiv (Algebra.TensorProduct.comm R S A).toMulEquiv _

/-- The underlying tensor has coordinates given by the images of the variables. -/
@[simp]
theorem coe_pointsEquiv [Fintype ι] (f : CoordinateRing b →ₐ[R] S) :
    (pointsEquiv b S f : A ⊗[R] S) =
      ∑ i, b i ⊗ₜ[R] f (algebraMap (MvPolynomial ι R) (CoordinateRing b) (X i)) := by
  rw [coe_pointsEquiv_eq_comm_affinePointsEquiv, b.affinePointsEquiv_apply]
  simp

section Finite

variable [Finite ι]

/-- The inverse correspondence evaluates a coordinate at the matching coefficient. -/
@[simp]
theorem pointsEquiv_symm_apply_X (u : (A ⊗[R] S)ˣ) (i : ι) :
    (pointsEquiv b S).symm u (algebraMap _ (CoordinateRing b) (X i : MvPolynomial ι R)) =
      (Algebra.TensorProduct.basis S b).repr
        (Algebra.TensorProduct.comm R A S (u : A ⊗[R] S)) i := by
  have h := coe_pointsEquiv_eq_comm_affinePointsEquiv b ((pointsEquiv b S).symm u)
  rw [Equiv.apply_symm_apply] at h
  have he := (Algebra.TensorProduct.comm R S A).symm_apply_eq.mpr h
  rw [Algebra.TensorProduct.comm_symm] at he
  have he' := congrArg (fun x ↦ (b.affinePointsEquiv S).symm x (X i)) he
  simpa only [Equiv.symm_apply_apply, AlgHom.comp_apply, IsScalarTower.toAlgHom_apply,
    b.affinePointsEquiv_symm_apply_X] using he'.symm

/-- The identification with units is natural for every map of scalar algebras. -/
theorem pointsEquiv_comp {T : Type*} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (f : CoordinateRing b →ₐ[R] S) :
    pointsEquiv b T (g.comp f) = Units.map
      (Algebra.TensorProduct.map (AlgHom.id R A) g : A ⊗[R] S →* A ⊗[R] T)
      (pointsEquiv b S f) := by
  let := Fintype.ofFinite ι
  apply Units.ext
  simp

section UniversalUnit

variable {H : Type*} [CommRing H] [Algebra R H]

/-- If `f` carries `u` to the universal unit, then `g.comp f` carries `u` to the unit classified by
`g`. -/
private theorem map_comp_eq_pointsEquiv {u : (A ⊗[R] H)ˣ} {f : H →ₐ[R] CoordinateRing b}
    (hf : Units.map (Algebra.TensorProduct.map (AlgHom.id R A) f :
      A ⊗[R] H →* A ⊗[R] CoordinateRing b) u = pointsEquiv b _ (.id R _))
    (g : CoordinateRing b →ₐ[R] S) :
    Units.map (Algebra.TensorProduct.map (AlgHom.id R A) (g.comp f) : A ⊗[R] H →* A ⊗[R] S) u =
      pointsEquiv b S g := by
  rw [← AlgHom.comp_id g, pointsEquiv_comp, ← hf, AlgHom.comp_id]
  ext
  simp [Algebra.TensorProduct.map_id_comp]

variable (u : (A ⊗[R] H)ˣ)
  (hinj : Function.Injective fun f : H →ₐ[R] H ↦
    Units.map (Algebra.TensorProduct.map (AlgHom.id R A) f : A ⊗[R] H →* A ⊗[R] H) u)
  (hsurj : Function.Surjective fun f : H →ₐ[R] CoordinateRing b ↦
    Units.map (Algebra.TensorProduct.map (AlgHom.id R A) f :
      A ⊗[R] H →* A ⊗[R] CoordinateRing b) u)

/-- **The coordinate ring of the unit group is characterized by its points.** Let `u` be a unit of
`A ⊗[R] H` such that sending an algebra map `f : H → S` to the image of `u` in `A ⊗[R] S` is
injective for `S = H` and surjective for `S = CoordinateRing b`. Then `H` is isomorphic to
`CoordinateRing b`, by an isomorphism carrying `u` to the universal unit
(`TauCeti.UnitGroup.map_comp_algEquivOfUniversalUnit`). -/
def algEquivOfUniversalUnit : H ≃ₐ[R] CoordinateRing b :=
  have h := (hsurj (pointsEquiv b _ (.id R _))).choose_spec
  .ofAlgHom (hsurj (pointsEquiv b _ (.id R _))).choose ((pointsEquiv b H).symm u)
    ((pointsEquiv b _).injective <| by rw [pointsEquiv_comp, Equiv.apply_symm_apply]; exact h)
    (hinj <| by
      dsimp only
      rw [map_comp_eq_pointsEquiv b h, Equiv.apply_symm_apply]
      ext
      simp)

/-- For an algebra map `f` out of `CoordinateRing b`, the image of the universal unit `u` under the
composite of `f` and `algEquivOfUniversalUnit` is the unit classified by `f`. -/
theorem map_comp_algEquivOfUniversalUnit (f : CoordinateRing b →ₐ[R] S) :
    Units.map (Algebra.TensorProduct.map (AlgHom.id R A)
        (f.comp (algEquivOfUniversalUnit b u hinj hsurj).toAlgHom) : A ⊗[R] H →* A ⊗[R] S) u =
      pointsEquiv b S f := by
  rw [algEquivOfUniversalUnit, AlgEquiv.toAlgHom_ofAlgHom]
  exact map_comp_eq_pointsEquiv b (hsurj (pointsEquiv b _ (.id R _))).choose_spec f

end UniversalUnit

/-- Over the base ring, the principal open recovers the group of units of `A`. -/
def basePointsEquiv : (CoordinateRing b →ₐ[R] R) ≃ Aˣ :=
  (pointsEquiv b R).trans (Units.mapEquiv (Algebra.TensorProduct.rid R R A).toMulEquiv).toEquiv

end Finite

/-- Over the base ring, the underlying unit is the linear combination of the basis
vectors with coefficients given by the coordinate functions. -/
@[simp]
theorem coe_basePointsEquiv [Fintype ι] (f : CoordinateRing b →ₐ[R] R) :
    (basePointsEquiv b f : A) =
      ∑ i, f (algebraMap (MvPolynomial ι R) (CoordinateRing b) (X i)) • b i := by
  simp [basePointsEquiv]

/-- The inverse correspondence on base points sends each variable to the matching
basis coefficient of the unit. -/
@[simp]
theorem basePointsEquiv_symm_apply_X [Finite ι] (u : Aˣ) (i : ι) :
    (basePointsEquiv b).symm u (algebraMap _ (CoordinateRing b) (X i : MvPolynomial ι R)) =
      b.repr (u : A) i := by
  rw [basePointsEquiv, Equiv.symm_trans_apply, pointsEquiv_symm_apply_X]
  simp [Units.mapEquiv_symm]

end TauCeti.UnitGroup

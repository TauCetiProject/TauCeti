/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.GeometricCyclicQuotient
public import TauCeti.NumberTheory.ModularForms.LevelOne.ModularPolynomial.Plane.Projection
public import TauCeti.AlgebraicGeometry.ModularCurve.JLine
public import TauCeti.AlgebraicGeometry.ModularCurve.Gamma.Zero.Quotient
import TauCeti.AlgebraicGeometry.ModularCurve.Rigidifier.LevelThree.FieldPointInvariants
import TauCeti.AlgebraicGeometry.Scheme.CoefficientInvertibility

/-!
# The modular equation in families

For an elliptic curve with a cyclic subgroup over a scheme in characteristic zero, the
source and quotient j-invariants satisfy the modular equation as global sections. To include
nonreduced bases, we test this natural invariant on the smooth marked parameter scheme.
The resulting map to the modular plane commutes with pullback of families.
-/

public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite Polynomial
open scoped Polynomial.Bivariate

namespace TauCeti.ModularForm

open TauCeti.AlgebraicGeometry EllipticCurveGeom ModuliProblem

universe u

variable {N : ℕ} [NeZero N] {K : Type u} [Field K] [CharZero K]

local notation "B" => Spec (CommRingCat.of K)
local notation "hn" => Scheme.Hom.natCast_residueField_ne_zero_of_invertible (𝟙 B)

/-- The source and quotient j-invariants satisfy the integral modular equation on every
scheme over a field of characteristic zero, including schemes with nilpotents. -/
theorem aevalAeval_modularPolynomial_cyclicQuotient (X : EllObj B)
    (c : (gammaZero B N).obj (op X)) :
    aevalAeval X.curve.j (gammaZeroEquiv X c).property.quotient.toEllipticCurveGeom.j
      (modularPolynomial N) = 0 := by
  let v := Spec.algebraMap K (AlgebraicClosure K)
  let t (Z : EllObj B) (a : (gammaZero B N).obj (op Z)) :=
    AffineSpace.homOfVector Z.structureMap fun _ : PUnit ↦
      aevalAeval Z.curve.j (gammaZeroEquiv Z a).property.quotient.toEllipticCurveGeom.j
        (modularPolynomial N)
  let z (Z : EllObj B) (_ : (gammaZero B N).obj (op Z)) :=
    AffineSpace.homOfVector Z.structureMap fun _ : PUnit ↦ 0
  have h := gammaZero_invariant_ext_of_fieldPoints v (hn 3) (hn N) t z ?_ ?_ ?_ X c
  · simpa [t, z] using congrArg (fun f ↦ f.appTop (AffineSpace.coord B PUnit.unit)) h
  · intro W Z p a
    simp only [t, AffineSpace.comp_homOfVector, p.base_structureMap]
    apply congrArg (AffineSpace.homOfVector W.structureMap)
    funext _
    exact (aevalAeval_algHom_apply p.base.appTop.hom.toIntAlgHom _ _ _).symm.trans
      (congrArg₂ (fun x y ↦ aevalAeval x y (modularPolynomial N))
        (appTop_j_of_isPullback p.isPullback p.zero_total) (appTop_cyclicQuotientJ p a))
  · intro W Z p a
    simp [z, AffineSpace.comp_homOfVector, Function.comp_def]
  · intro E a
    let ha := (gammaZeroEquiv (⟨_, v, E⟩ : EllObj B) a).property
    apply congrArg (AffineSpace.homOfVector v)
    funext _
    let e := ΓSpecRingEquiv (AlgebraicClosure K)
    apply (aevalAeval_algHom_apply_eq_zero_iff e.toRingHom.toIntAlgHom e.injective _ _ _).mp
    simpa [e] using ha.quotient.aevalAeval_j_toEllipticCurveGeom_modularPolynomial ha

/-- The point of the modular plane given by the source and quotient of a cyclic isogeny. -/
def cyclicFamilyToPlane (X : EllObj B) (c : (gammaZero B N).obj (op X)) :
    X.base ⟶ modularPolynomialPlane N K :=
  X.base.toSpecΓ ≫ Spec.map (CommRingCat.ofHom
    (ModularPolynomialCoordinateRing.eval₂ (n := N) X.structureMap.specHomRingHom X.curve.j
      (gammaZeroEquiv X c).property.quotient.toEllipticCurveGeom.j
      (aevalAeval_modularPolynomial_cyclicQuotient (K := K) (N := N) X c)))

/-- The pullback of a plane polynomial is its evaluation at the two j-invariants. -/
@[simp]
theorem cyclicFamilyToPlane_specHomRingHom_mk (X : EllObj B) (c : (gammaZero B N).obj (op X))
    (p : K[X][Y]) :
    (cyclicFamilyToPlane X c).specHomRingHom (Ideal.Quotient.mk _ p) =
      p.eval₂ (eval₂RingHom X.structureMap.specHomRingHom X.curve.j)
        (gammaZeroEquiv X c).property.quotient.toEllipticCurveGeom.j := by
  rw [cyclicFamilyToPlane, Scheme.Hom.comp_SpecMap_specHomRingHom,
    Scheme.toSpecΓ_specHomRingHom, RingHom.id_comp, ModularPolynomialCoordinateRing.eval₂_mk]

/-- The plane point commutes with every cartesian morphism of elliptic families. -/
@[reassoc]
theorem comp_cyclicFamilyToPlane {W X : EllObj B} (p : W ⟶ X)
    (c : (gammaZero B N).obj (op X)) :
    p.base ≫ cyclicFamilyToPlane X c = cyclicFamilyToPlane W ((gammaZero B N).map p.op c) := by
  apply Scheme.Hom.ext_of_specHomRingHom_eq
  rw [Scheme.Hom.comp_specHomRingHom]
  refine RingHom.ext fun x ↦ ?_
  obtain ⟨q, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [RingHom.comp_apply, cyclicFamilyToPlane_specHomRingHom_mk,
    cyclicFamilyToPlane_specHomRingHom_mk, hom_eval₂, ← p.base_structureMap,
    Scheme.Hom.comp_specHomRingHom]
  rw [← appTop_cyclicQuotientJ p c, ← appTop_j_of_isPullback p.isPullback p.zero_total]
  congr 1
  ext <;> simp

/-- Projection to the first coordinate recovers the relative j-map of the source. -/
@[reassoc (attr := simp)]
theorem cyclicFamilyToPlane_source (X : EllObj B) (c : (gammaZero B N).obj (op X)) :
    cyclicFamilyToPlane X c ≫ modularPolynomialPlaneToSourceLine N K =
      X.curve.toJLine X.structureMap := by
  apply Scheme.Hom.ext_of_specHomRingHom_eq
  rw [Scheme.Hom.comp_SpecMap_specHomRingHom]
  refine RingHom.ext fun p ↦ ?_
  rw [RingHom.comp_apply, ← Ideal.Quotient.mk_algebraMap, Polynomial.algebraMap_eq,
    cyclicFamilyToPlane_specHomRingHom_mk, eval₂_C, coe_eval₂RingHom,
    Scheme.Hom.specHomRingHom_def, Scheme.Hom.specHomRingHom_def]
  exact (toJLine_appTop X.curve X.structureMap p).symm

/-- The plane point of a cyclic family lies over its given coefficient map. -/
@[reassoc (attr := simp)]
theorem cyclicFamilyToPlane_structureMap (X : EllObj B) (c : (gammaZero B N).obj (op X)) :
    cyclicFamilyToPlane X c ≫ modularPolynomialPlaneToSpec N K = X.structureMap := by
  rw [modularPolynomialPlaneToSpec, ← Spec.algebraMap_comp_algebraMap K K[X],
    cyclicFamilyToPlane_source_assoc, Spec.algebraMap, Polynomial.algebraMap_eq,
    toJLine_comp_SpecMap_C]

end TauCeti.ModularForm

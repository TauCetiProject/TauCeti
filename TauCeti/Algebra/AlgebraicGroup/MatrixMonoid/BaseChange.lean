/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.MatrixMonoid.Homogeneous
public import Mathlib.RingTheory.Bialgebra.TensorProduct
public import TauCeti.Algebra.Coalgebra.Hom
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# Change of scalars for homogeneous matrix coordinates

Extending scalars in the matrix-coordinate bialgebra gives the matrix-coordinate bialgebra
over the new ring. The same comparison restricts to a coalgebra equivalence in each homogeneous
degree and carries each scalar-extended monomial to the corresponding monomial.
These comparisons require no flatness assumption on the coefficient algebra.

## References

* J. A. Green, *Polynomial Representations of GLₙ*, §2, homogeneous coordinate coalgebras.
-/

public noncomputable section

open scoped TensorProduct

namespace TauCeti.MatrixMonoid

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
  (ι : Type*) [Fintype ι] [DecidableEq ι]

private def baseChangeAlgEquiv :
    S ⊗[R] coordinateBialgebra R ι ≃ₐ[S] coordinateBialgebra S ι :=
  (Algebra.TensorProduct.congr (AlgEquiv.refl : S ≃ₐ[S] S)
    (coordinateBialgebraAlgEquiv R ι).symm).trans
    ((MvPolynomial.algebraTensorAlgEquiv R S).trans (coordinateBialgebraAlgEquiv S ι))

private theorem baseChangeAlgEquiv_tmul (s : S) (p : CoordinateRing R ι) :
    baseChangeAlgEquiv R S ι (s ⊗ₜ[R] coordinateBialgebraAlgEquiv R ι p) =
      s • coordinateBialgebraAlgEquiv S ι (MvPolynomial.map (algebraMap R S) p) := by
  simp [baseChangeAlgEquiv]

private theorem baseChangeAlgEquiv_counit :
    (Bialgebra.counitAlgHom S (coordinateBialgebra S ι)).comp (baseChangeAlgEquiv R S ι).toAlgHom =
      Bialgebra.counitAlgHom S (S ⊗[R] coordinateBialgebra R ι) := by
  apply Algebra.TensorProduct.ext
  · ext
  · apply (AlgHom.cancel_right (f := (coordinateBialgebraAlgEquiv R ι).toAlgHom)
      (coordinateBialgebraAlgEquiv R ι).surjective).mp
    ext ⟨i, j⟩
    simp [baseChangeAlgEquiv_tmul]

private theorem baseChangeAlgEquiv_comul :
    (Algebra.TensorProduct.map (baseChangeAlgEquiv R S ι).toAlgHom
        (baseChangeAlgEquiv R S ι).toAlgHom).comp
      (Bialgebra.comulAlgHom S (S ⊗[R] coordinateBialgebra R ι)) =
      (Bialgebra.comulAlgHom S (coordinateBialgebra S ι)).comp
        (baseChangeAlgEquiv R S ι).toAlgHom := by
  let : Algebra R (coordinateBialgebra S ι) := Algebra.compHom _ (algebraMap R S)
  let : IsScalarTower R S (coordinateBialgebra S ι) := .of_algebraMap_eq' rfl
  apply Algebra.TensorProduct.ext
  · ext
  · apply (AlgHom.cancel_right (f := (coordinateBialgebraAlgEquiv R ι).toAlgHom)
      (coordinateBialgebraAlgEquiv R ι).surjective).mp
    ext ⟨i, j⟩
    simp [baseChangeAlgEquiv_tmul, TensorProduct.comul_tmul,
      CommSemiring.comul_apply, TensorProduct.tmul_sum]

/-- Scalar extension of matrix coordinates preserves their matrix-multiplication bialgebra. -/
def baseChangeBialgEquiv :
    S ⊗[R] coordinateBialgebra R ι ≃ₐc[S] coordinateBialgebra S ι :=
  BialgEquiv.ofAlgEquiv (baseChangeAlgEquiv R S ι)
    (baseChangeAlgEquiv_counit R S ι) (baseChangeAlgEquiv_comul R S ι)

/-- On pure tensors, the coordinate comparison maps polynomial coefficients and multiplies
by the tensor's scalar. -/
@[simp]
theorem baseChangeBialgEquiv_tmul (s : S) (p : CoordinateRing R ι) :
    baseChangeBialgEquiv R S ι (s ⊗ₜ[R] coordinateBialgebraAlgEquiv R ι p) =
      s • coordinateBialgebraAlgEquiv S ι (MvPolynomial.map (algebraMap R S) p) :=
  baseChangeAlgEquiv_tmul R S ι s p

private def homogeneousBaseChangeLinearEquiv (d : ℕ) :
    S ⊗[R] (homogeneousSubcoalgebra R ι d).toSubmodule ≃ₗ[S]
      (homogeneousSubcoalgebra S ι d).toSubmodule :=
  ((homogeneousSubcoalgebraBasis R ι d).baseChange S).equiv
    (homogeneousSubcoalgebraBasis S ι d) (Equiv.refl _)

private theorem subtype_homogeneousBaseChangeLinearEquiv (d : ℕ) :
    (homogeneousSubcoalgebra S ι d).toSubmodule.subtype ∘ₗ
        (homogeneousBaseChangeLinearEquiv R S ι d).toLinearMap =
      (baseChangeBialgEquiv R S ι).toLinearMap ∘ₗ
        (homogeneousSubcoalgebra R ι d).toSubmodule.subtype.baseChange S := by
  apply ((homogeneousSubcoalgebraBasis R ι d).baseChange S).ext
  intro m
  dsimp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    homogeneousBaseChangeLinearEquiv]
  rw [Module.Basis.equiv_apply]
  simp

private def homogeneousBaseChangeCoalgHom (d : ℕ) :
    S ⊗[R] (homogeneousSubcoalgebra R ι d).toSubmodule →ₗc[S]
      (homogeneousSubcoalgebra S ι d).toSubmodule := by
  let : Module.Free R (coordinateBialgebra R ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv R ι).toLinearEquiv
  let : Module.Free S (coordinateBialgebra S ι) :=
    Module.Free.of_equiv (coordinateBialgebraAlgEquiv S ι).toLinearEquiv
  let jR := (homogeneousSubcoalgebra R ι d).subtypeCoalgHom
  let jS := (homogeneousSubcoalgebra S ι d).subtypeCoalgHom
  let J := Coalgebra.TensorProduct.map (CoalgHom.id S S) jR
  have hJ : J.toLinearMap =
      (homogeneousSubcoalgebra R ι d).toSubmodule.subtype.baseChange S := by
    ext p
    simp [J, jR]
  have hjS : Function.Injective jS.toLinearMap := by
    intro x y h
    exact Subtype.ext (by simpa [jS] using h)
  refine jS.ofComp (homogeneousBaseChangeLinearEquiv R S ι d).toLinearMap
    ((baseChangeBialgEquiv R S ι).toCoalgEquiv.toCoalgHom.comp J)
    (TensorProduct.map_injective_of_flat_flat _ _ hjS hjS) ?_
  apply LinearMap.ext
  intro z
  simpa [jS, ← hJ]
    using DFunLike.congr_fun (subtype_homogeneousBaseChangeLinearEquiv R S ι d) z

private theorem homogeneousBaseChangeCoalgHom_toLinearMap (d : ℕ) :
    (homogeneousBaseChangeCoalgHom R S ι d).toLinearMap =
      (homogeneousBaseChangeLinearEquiv R S ι d).toLinearMap := by
  simp only [homogeneousBaseChangeCoalgHom, CoalgHom.toLinearMap_eq_ofClass,
    CoalgHom.ofComp_toLinearMap]

/-- Homogeneous matrix-coordinate coalgebras commute with arbitrary extension of scalars. -/
def homogeneousSubcoalgebraBaseChangeEquiv (d : ℕ) :
    S ⊗[R] (homogeneousSubcoalgebra R ι d).toSubmodule ≃ₗc[S]
      (homogeneousSubcoalgebra S ι d).toSubmodule :=
  CoalgEquiv.ofBijective (f := homogeneousBaseChangeCoalgHom R S ι d)
    (by simpa only [← CoalgHom.coe_toLinearMap, homogeneousBaseChangeCoalgHom_toLinearMap,
      LinearEquiv.coe_toLinearMap] using (homogeneousBaseChangeLinearEquiv R S ι d).bijective)

private theorem homogeneousSubcoalgebraBaseChangeEquiv_toLinearEquiv (d : ℕ) :
    (homogeneousSubcoalgebraBaseChangeEquiv R S ι d).toLinearEquiv =
      homogeneousBaseChangeLinearEquiv R S ι d := by
  apply LinearEquiv.ext
  intro z
  exact LinearMap.congr_fun (homogeneousBaseChangeCoalgHom_toLinearMap R S ι d) z

/-- The homogeneous comparison commutes with inclusion into all matrix coordinates. -/
@[simp]
theorem coe_homogeneousSubcoalgebraBaseChangeEquiv (d : ℕ)
    (z : S ⊗[R] (homogeneousSubcoalgebra R ι d).toSubmodule) :
    (homogeneousSubcoalgebraBaseChangeEquiv R S ι d z : coordinateBialgebra S ι) =
      baseChangeBialgEquiv R S ι
        ((homogeneousSubcoalgebra R ι d).toSubmodule.subtype.baseChange S z) := by
  simpa [← homogeneousSubcoalgebraBaseChangeEquiv_toLinearEquiv]
    using DFunLike.congr_fun (subtype_homogeneousBaseChangeLinearEquiv R S ι d) z

/-- A scalar-extended homogeneous monomial is the corresponding monomial over the new ring. -/
@[simp]
theorem homogeneousSubcoalgebraBaseChangeEquiv_one_tmul_basis (d : ℕ)
    (m : {m : (ι × ι) →₀ ℕ // m.degree = d}) :
    homogeneousSubcoalgebraBaseChangeEquiv R S ι d (1 ⊗ₜ[R] homogeneousSubcoalgebraBasis R ι d m) =
      homogeneousSubcoalgebraBasis S ι d m := by
  apply Subtype.ext
  simp

/-- The inverse homogeneous comparison returns the scalar-extended monomial. -/
@[simp]
theorem homogeneousSubcoalgebraBaseChangeEquiv_symm_basis (d : ℕ)
    (m : {m : (ι × ι) →₀ ℕ // m.degree = d}) :
    (homogeneousSubcoalgebraBaseChangeEquiv R S ι d).symm (homogeneousSubcoalgebraBasis S ι d m) =
      1 ⊗ₜ[R] homogeneousSubcoalgebraBasis R ι d m := by
  apply (homogeneousSubcoalgebraBaseChangeEquiv R S ι d).injective
  simp

/-- On a pure tensor of homogeneous coordinates, change the polynomial coefficients and
multiply by the tensor's scalar.

Use this as an explicit rewrite: the generic inclusion simp rule first moves the left-hand
side into the ambient coordinate bialgebra. -/
theorem coe_homogeneousSubcoalgebraBaseChangeEquiv_tmul (d : ℕ) (s : S)
    (p : (homogeneousSubcoalgebra R ι d).toSubmodule) :
    (homogeneousSubcoalgebraBaseChangeEquiv R S ι d (s ⊗ₜ[R] p) : coordinateBialgebra S ι) =
      s • coordinateBialgebraAlgEquiv S ι
        (MvPolynomial.map (algebraMap R S)
          ((coordinateBialgebraAlgEquiv R ι).symm (p : coordinateBialgebra R ι))) := by
  rw [coe_homogeneousSubcoalgebraBaseChangeEquiv, LinearMap.baseChange_tmul]
  simpa using baseChangeBialgEquiv_tmul R S ι s
    ((coordinateBialgebraAlgEquiv R ι).symm (p : coordinateBialgebra R ι))

end TauCeti.MatrixMonoid

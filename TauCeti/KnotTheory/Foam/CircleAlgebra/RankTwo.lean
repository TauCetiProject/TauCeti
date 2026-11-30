/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.KnotTheory.Foam.CircleAlgebra.Basic
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The equivariant rank-two circle algebra

The one-labelled circle at evaluation rank two has algebra
`R[e₁,e₂][x]/(x² - e₁x + e₂)`. We identify the Chern-generator presentation with
Mathlib's quadratic algebra, retaining its coefficient-ring action. The transported basis
is `(1,x)`. The normalized sphere functional sends `1` to zero and `x` to a prescribed
unit `σ`; its perfect pairing has dual basis `(σ⁻¹(x-e₁), σ⁻¹)`.

The `e₁` correction is essential before setting the equivariant parameters to zero.
These are algebraic calculations over an arbitrary commutative base ring, with no field
or characteristic assumptions. The circle presentation and normalization conventions follow
H. Wu, *Equivariant colored sl(N)-homology for links*, arXiv:1002.2662v2, §2.3, and
M. Ehrig, D. Tubbenhauer and P. Wedrich, *Functoriality of colored link homologies*,
arXiv:1703.06691v2, Example 2.5 and Remark 2.24.
-/

public section

noncomputable section

namespace TauCeti.CircleAlgebra

open MvPolynomial
open scoped QuadraticAlgebra

variable (R : Type*) [CommRing R]

/-- The equivariant parameter ring for evaluation rank two. -/
abbrev RankTwoCoefficients := MvPolynomial (Fin 2) R

/-- The one-labelled circle presentation at evaluation rank two. -/
abbrev RankTwo := CircleAlgebra R 2 1

namespace RankTwo

/-- The class of the first Chern generator. -/
def x : RankTwo R := c 0

/-- The quadratic generator is the first Chern class in the circle presentation. -/
theorem x_eq_c : x R = c (R := R) (N := 2) (a := 1) 0 := (rfl)

/-- The complementary Chern generator is `e₁-x`. -/
theorem b_zero_eq : b (R := R) (N := 2) (a := 1) 0 = e 0 - x R := by
  have h := coeff_mul_chernPolynomial (R := R) (N := 2) (a := 1) 0
  simp only [Fin.val_zero, zero_add, Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
    Finset.Nat.antidiagonal_zero, Finset.sum_singleton, chernPolynomial_coeff_zero,
    mul_one, one_mul] at h
  have hc : (chernPolynomial (c (R := R) (N := 2) (a := 1))).coeff 1 = x R :=
    chernPolynomial_coeff_succ _ 0
  have hb : (chernPolynomial (b (R := R) (N := 2) (a := 1))).coeff 1 = b 0 :=
    chernPolynomial_coeff_succ _ 0
  rw [hc, hb] at h
  exact eq_sub_of_add_eq h

/-- The quadratic relation `x²=e₁x-e₂` in the circle presentation. -/
theorem x_sq : x R ^ 2 = e 0 * x R - e 1 := by
  have h := coeff_mul_chernPolynomial (R := R) (N := 2) (a := 1) 1
  have hc : (chernPolynomial (c (R := R) (N := 2) (a := 1))).coeff 1 = x R :=
    chernPolynomial_coeff_succ _ 0
  have hb : (chernPolynomial (b (R := R) (N := 2) (a := 1))).coeff 1 = b 0 :=
    chernPolynomial_coeff_succ _ 0
  norm_num [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.antidiagonal_zero,
    hc, hb, chernPolynomial_coeff_eq_zero, b_zero_eq] at h
  linear_combination -h

private def fromQuadratic :
    QuadraticAlgebra (RankTwoCoefficients R) (-X 1) (X 0) →ₐ[RankTwoCoefficients R] RankTwo R :=
  QuadraticAlgebra.lift ⟨x R, by
    simpa [Algebra.smul_def, e_def, sq, sub_eq_add_neg, add_comm] using x_sq R⟩

private def toQuadratic :
    RankTwo R →ₐ[RankTwoCoefficients R]
      QuadraticAlgebra (RankTwoCoefficients R) (-X 1) (X 0) :=
  lift (R := R) (N := 2) (a := 1) (fun _ : Fin 1 ↦ QuadraticAlgebra.omega)
    (fun _ : Fin 1 ↦ algebraMap (RankTwoCoefficients R) _ (X (0 : Fin 2)) -
      QuadraticAlgebra.omega) (by
      have h1 (f : Fin 1 → QuadraticAlgebra (RankTwoCoefficients R) (-X 1) (X 0)) :
          (chernPolynomial f).coeff 1 = f 0 := chernPolynomial_coeff_succ f 0
      have h2 (f : Fin 2 → QuadraticAlgebra (RankTwoCoefficients R) (-X 1) (X 0)) :
          (chernPolynomial f).coeff 2 = f 1 := chernPolynomial_coeff_succ f 1
      have h0 (f : Fin 2 → QuadraticAlgebra (RankTwoCoefficients R) (-X 1) (X 0)) :
          (chernPolynomial f).coeff 1 = f 0 := chernPolynomial_coeff_succ f 0
      apply AddMonoidAlgebra.ext
      apply Finsupp.ext
      intro i
      rcases i with _ | _ | i
      · simp [Polynomial.mul_coeff_zero]
      · simp [Polynomial.mul_coeff_one, h1, h0]
      · rcases i with _ | i
        · simp only [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ,
            Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
            chernPolynomial_coeff_eq_zero _ (by omega : 1 < 2),
            zero_mul, mul_zero, zero_add, add_zero, h1, h2]
          rw [mul_sub, QuadraticAlgebra.omega_mul_omega_eq_algebraMap]
          simp only [map_neg]
          ring
        · rw [chernPolynomial_coeff_eq_zero _ (by omega)]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt
            (lt_of_le_of_lt (le_trans (Polynomial.natDegree_mul_le ..)
              (Nat.add_le_add (natDegree_chernPolynomial_le _)
                (natDegree_chernPolynomial_le _))) (by omega)))

/-- The Chern presentation is the quadratic algebra with `x²=e₁x-e₂`.
This is an equivalence over the full equivariant coefficient ring. -/
def quadraticEquiv : RankTwo R ≃ₐ[RankTwoCoefficients R]
    QuadraticAlgebra (RankTwoCoefficients R) (-X 1) (X 0) :=
  AlgEquiv.ofAlgHom (toQuadratic R) (fromQuadratic R)
    (by
      apply QuadraticAlgebra.algHom_ext
      simp [toQuadratic, fromQuadratic, x])
    (by
      refine hom_ext (R := R) (N := 2) (a := 1) (S := RankTwo R)
        (f := (fromQuadratic R).comp (toQuadratic R)) (g := AlgHom.id _ _) ?_ ?_
      · intro i; fin_cases i; simp [toQuadratic, fromQuadratic, x]
      · intro i
        fin_cases i
        simp [toQuadratic, fromQuadratic, b_zero_eq, x, e_def, Algebra.smul_def,
          sub_eq_add_neg]
        ring)

@[simp] theorem quadraticEquiv_x : quadraticEquiv R (x R) = QuadraticAlgebra.omega := by
  simp [quadraticEquiv, toQuadratic, x]

@[simp] theorem quadraticEquiv_symm_omega :
    (quadraticEquiv R).symm QuadraticAlgebra.omega = x R := by
  apply (quadraticEquiv R).injective
  simp

/-- The basis `(1,x)` over `R[e₁,e₂]`. -/
def basis : Module.Basis (Fin 2) (RankTwoCoefficients R) (RankTwo R) :=
  (QuadraticAlgebra.basis (-X 1) (X 0)).map (quadraticEquiv R).symm.toLinearEquiv

@[simp] theorem basis_zero : basis R 0 = 1 := by simp [basis]

@[simp] theorem basis_one : basis R 1 = x R := by simp [basis]

instance : Module.Free (RankTwoCoefficients R) (RankTwo R) := .of_basis (basis R)

instance : Module.Finite (RankTwoCoefficients R) (RankTwo R) := .of_basis (basis R)

/-- Coordinates in the circle basis are the real and imaginary coordinates in the
quadratic algebra. -/
theorem basis_repr (z : RankTwo R) :
    (basis R).repr z = ![(quadraticEquiv R z).re, (quadraticEquiv R z).im] := by
  simp [basis, Module.Basis.map_repr, QuadraticAlgebra.basis_repr_apply]

/-- Multiplication by `x` in the ordered basis `(1,x)`. -/
theorem toMatrix_mulLeft_x :
    LinearMap.toMatrix (basis R) (basis R)
      (LinearMap.mulLeft (RankTwoCoefficients R) (x R)) = !![0, -X 1; 1, X 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [LinearMap.toMatrix_apply, basis_repr, QuadraticAlgebra.omega_mul_omega_eq_mk]

variable (σ : (RankTwoCoefficients R)ˣ)

/-- The normalized sphere functional, `ε(1)=0` and `ε(x)=σ`.
This is the top basis coordinate, not the algebraic field trace. -/
def sphereTrace : RankTwo R →ₗ[RankTwoCoefficients R] RankTwoCoefficients R :=
  (σ : RankTwoCoefficients R) • (basis R).coord 1

/-- The sphere functional in quadratic coordinates. -/
theorem sphereTrace_apply (z : RankTwo R) :
    sphereTrace R σ z = (σ : RankTwoCoefficients R) * (quadraticEquiv R z).im := by
  simp [sphereTrace, Module.Basis.coord_apply, basis_repr]

@[simp] theorem sphereTrace_one : sphereTrace R σ 1 = 0 := by
  simp [sphereTrace_apply]

@[simp] theorem sphereTrace_x : sphereTrace R σ (x R) = σ := by
  simp [sphereTrace_apply]

/-- The sphere functional is uniquely specified by its values on `1` and `x`. -/
theorem eq_sphereTrace_iff (f : RankTwo R →ₗ[RankTwoCoefficients R] RankTwoCoefficients R) :
    f = sphereTrace R σ ↔ f 1 = 0 ∧ f (x R) = σ := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h1, hx⟩
    apply (basis R).ext
    intro i
    fin_cases i <;> simp [h1, hx]

/-- The full equivariant sphere pairing matrix. -/
theorem sphereTrace_mul_basis :
    (fun i j : Fin 2 ↦ sphereTrace R σ (basis R i * basis R j)) =
      !![0, (σ : RankTwoCoefficients R); (σ : RankTwoCoefficients R),
        (σ : RankTwoCoefficients R) * X 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sphereTrace_apply, QuadraticAlgebra.omega_mul_omega_eq_mk]

/-- The sphere pairing is perfect over the integral coefficient ring and over every
commutative base ring, including in positive characteristic. -/
instance instIsPerfPairSphereTrace :
    ((LinearMap.mul (RankTwoCoefficients R) (RankTwo R)).compr₂
      (sphereTrace R σ)).IsPerfPair := by
  apply LinearMap.IsPerfPair.of_bijective
  constructor
  · intro z w h
    have h1 := congrArg (fun f : Module.Dual (RankTwoCoefficients R) (RankTwo R) ↦ f 1) h
    have hx := congrArg (fun f : Module.Dual (RankTwoCoefficients R) (RankTwo R) ↦ f (x R)) h
    simp only [LinearMap.compr₂_apply, LinearMap.mul_apply_apply, mul_one,
      sphereTrace_apply, map_mul, quadraticEquiv_x, QuadraticAlgebra.im_mul,
      QuadraticAlgebra.re_omega, QuadraticAlgebra.im_omega, mul_zero, mul_one] at h1 hx
    apply (quadraticEquiv R).injective
    apply QuadraticAlgebra.ext
    · have hi := (Units.mul_right_inj σ).mp h1
      have hr := (Units.mul_right_inj σ).mp hx
      linear_combination hr - X 0 * hi
    · exact (Units.mul_right_inj σ).mp h1
  · intro f
    refine ⟨((σ⁻¹ : (RankTwoCoefficients R)ˣ) : RankTwoCoefficients R) •
      (f (x R) • (1 : RankTwo R) + f 1 • (x R - e 0)), ?_⟩
    apply (basis R).ext
    intro i
    fin_cases i <;>
      simp [sphereTrace_apply, e_def, map_mul, QuadraticAlgebra.im_mul,
        mul_comm, mul_left_comm]

/-- The equivariant correction in the element dual to `1`. -/
@[simp] theorem traceDualBasis_zero :
    (sphereTrace R σ).traceDualBasis (basis R) 0 =
      ((σ⁻¹ : (RankTwoCoefficients R)ˣ) : RankTwoCoefficients R) • (x R - e 0) := by
  apply ((LinearMap.mul (RankTwoCoefficients R) (RankTwo R)).compr₂
    (sphereTrace R σ)).toPerfPair.injective
  apply (basis R).ext
  intro i
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply]
  rw [LinearMap.traceDualBasis_mul (R := RankTwoCoefficients R) (A := RankTwo R)]
  fin_cases i <;>
    simp [basis_repr, sphereTrace_apply, e_def, map_mul,
      QuadraticAlgebra.im_mul, mul_comm]

/-- The element dual to `x` is the inverse sphere-normalization scalar. -/
@[simp] theorem traceDualBasis_one :
    (sphereTrace R σ).traceDualBasis (basis R) 1 =
      ((σ⁻¹ : (RankTwoCoefficients R)ˣ) : RankTwoCoefficients R) • (1 : RankTwo R) := by
  apply ((LinearMap.mul (RankTwoCoefficients R) (RankTwo R)).compr₂
    (sphereTrace R σ)).toPerfPair.injective
  apply (basis R).ext
  intro i
  simp only [LinearMap.toPerfPair_apply, LinearMap.compr₂_apply, LinearMap.mul_apply_apply]
  rw [LinearMap.traceDualBasis_mul (R := RankTwoCoefficients R) (A := RankTwo R)]
  fin_cases i <;>
    simp [basis_repr, sphereTrace_apply, mul_comm]

open scoped TensorProduct

/-- The coproduct reconstructed from the perfect sphere trace, in the basis `(1,x)`.
Together with the usual multiplication and unit, this is the Frobenius structure of
the equivariant quadratic presentation. -/
theorem comul_apply (z : RankTwo R) :
    (sphereTrace R σ).frobeniusCoalgebra.comul z =
      ((σ⁻¹ : (RankTwoCoefficients R)ˣ) : RankTwoCoefficients R) •
        ((1 : RankTwo R) ⊗ₜ[RankTwoCoefficients R] ((x R - e 0) * z) +
          x R ⊗ₜ[RankTwoCoefficients R] z) := by
  have h := LinearMap.frobeniusCoalgebra_comul_eq_sum (R := RankTwoCoefficients R)
    (A := RankTwo R) (sphereTrace R σ) (basis R) z
  simpa only [Fin.sum_univ_two, basis_zero, basis_one, traceDualBasis_zero,
    traceDualBasis_one, smul_mul_assoc, one_mul, TensorProduct.tmul_smul,
    smul_add] using h

end RankTwo
end TauCeti.CircleAlgebra

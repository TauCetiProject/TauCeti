/-
Copyright (c) 2026 Mischa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mischa
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.NumericalAnalysis.Symplectic.Physics.Classical.Symplectic.Basic

/-! # Symplectic Integrators

Proves pure-kernel canonical symplecticity for symplectic Euler, velocity/position
Störmer-Verlet, triple-jump Yoshida composition (with order-1 and order-3 weight identities).

## Implementation Notes

Proving yoshida_order3 requires two_sub_cbrt_two_ne_zero and cbrt_two_cube with field_simp and
nlinarith, ContDiff^2 Riesz-gradient theorems require CompleteSpace Q, and scope=clauses
reflects.
-/

@[expose] public section

namespace PhysProof.Symplectic

open scoped Matrix

/-- Defines `symplecticEulerA` (symplectic Euler A) in Symplectic Integrators. -/
def symplecticEulerA {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  driftMap h Tgrad ∘ kickMap h Vgrad

/-- Defines `symplecticEulerB` (symplectic Euler B) in Symplectic Integrators. -/
def symplecticEulerB {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  kickMap h Vgrad ∘ driftMap h Tgrad

/-- Defines `stormerVerlet` (stormer Verlet) in Symplectic Integrators. -/
noncomputable def stormerVerlet {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  kickMap (h / 2) Vgrad ∘ driftMap h Tgrad ∘ kickMap (h / 2) Vgrad

/-- Defines `stormerVerletPosition` (stormer Verlet Position) in Symplectic Integrators. -/
noncomputable def stormerVerletPosition {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  driftMap (h / 2) Tgrad ∘ kickMap h Vgrad ∘ driftMap (h / 2) Tgrad

/-- Defines `yoshidaW1` (yoshida W1) in Symplectic Integrators. -/
noncomputable def yoshidaW1 : ℝ :=
  1 / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

/-- Defines `yoshidaW0` (yoshida W0) in Symplectic Integrators. -/
noncomputable def yoshidaW0 : ℝ :=
  -((2 : ℝ) ^ ((1 : ℝ) / 3)) / (2 - (2 : ℝ) ^ ((1 : ℝ) / 3))

/-- Defines `yoshida4` (yoshida4) in Symplectic Integrators. -/
noncomputable def yoshida4 {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q]
    (h : ℝ) (Tgrad Vgrad : Q → Q) : Q × Q → Q × Q :=
  stormerVerlet (yoshidaW1 * h) Tgrad Vgrad ∘
    stormerVerlet (yoshidaW0 * h) Tgrad Vgrad ∘
    stormerVerlet (yoshidaW1 * h) Tgrad Vgrad

/-- Defines `momentumFlip` (momentum Flip) in Symplectic Integrators. -/
def momentumFlip {Q : Type*} [NormedAddCommGroup Q] [InnerProductSpace ℝ Q] :
    Q × Q → Q × Q :=
  fun z => (z.1, -z.2)

/-- Establishes `cbrt_two_cube` (cbrt two cube) in Symplectic Integrators. -/
theorem cbrt_two_cube : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Establishes `two_sub_cbrt_two_ne_zero` (two sub cbrt two ne zero) in Symplectic Integrators. -/
theorem two_sub_cbrt_two_ne_zero : (2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := by
  intro h
  have h1 : (2 : ℝ) ^ ((1 : ℝ) / 3) = 2 := by linarith
  have h2 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 ^ 3 := congrArg (· ^ 3) h1
  rw [cbrt_two_cube] at h2
  norm_num at h2

/-- Establishes `yoshida_order1` (yoshida order1) in Symplectic Integrators. -/
theorem yoshida_order1 : 2 * yoshidaW1 + yoshidaW0 = 1 := by
  unfold yoshidaW1 yoshidaW0
  have hd : (2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := two_sub_cbrt_two_ne_zero
  field_simp [hd]
  ring

/-- Establishes `yoshida_order3` (yoshida order3) in Symplectic Integrators. -/
theorem yoshida_order3 : 2 * yoshidaW1 ^ 3 + yoshidaW0 ^ 3 = 0 := by
  unfold yoshidaW1 yoshidaW0
  have hd : (2 : ℝ) - (2 : ℝ) ^ ((1 : ℝ) / 3) ≠ 0 := two_sub_cbrt_two_ne_zero
  have hc : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 = 2 := cbrt_two_cube
  field_simp [hd]
  nlinarith [hc]

/-- Establishes `symplecticEulerA_isSymplectic` (symplectic Euler A is Symplectic) in Symplectic
Integrators. -/
theorem symplecticEulerA_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (symplecticEulerA h Tgrad Vgrad) :=
  isSymplecticMap_comp (driftMap_isSymplectic h hT) (kickMap_isSymplectic h hV)

/-- Establishes `symplecticEulerB_isSymplectic` (symplectic Euler B is Symplectic) in Symplectic
Integrators. -/
theorem symplecticEulerB_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (symplecticEulerB h Tgrad Vgrad) :=
  isSymplecticMap_comp (kickMap_isSymplectic h hV) (driftMap_isSymplectic h hT)

/-- Establishes `stormerVerlet_isSymplectic` (stormer Verlet is Symplectic) in Symplectic
Integrators. -/
theorem stormerVerlet_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (stormerVerlet h Tgrad Vgrad) :=
  isSymplecticMap_comp (kickMap_isSymplectic (h / 2) hV)
    (isSymplecticMap_comp (driftMap_isSymplectic h hT)
      (kickMap_isSymplectic (h / 2) hV))

/-- Establishes `stormerVerletPosition_isSymplectic` (stormer Verlet Position is Symplectic) in
Symplectic Integrators. -/
theorem stormerVerletPosition_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (stormerVerletPosition h Tgrad Vgrad) :=
  isSymplecticMap_comp (driftMap_isSymplectic (h / 2) hT)
    (isSymplecticMap_comp (kickMap_isSymplectic h hV)
      (driftMap_isSymplectic (h / 2) hT))

/-- Establishes `stormerVerlet_contDiff_isSymplectic` (stormer Verlet cont Diff is Symplectic)
in Symplectic Integrators. -/
theorem stormerVerlet_contDiff_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (h : ℝ) (T V : Q → ℝ)
    (hT : ContDiff ℝ 2 T) (hV : ContDiff ℝ 2 V) :
    IsSymplecticMap (stormerVerlet h (rieszGrad T) (rieszGrad V)) :=
  stormerVerlet_isSymplectic h (hasSymmetricJacobian_rieszGrad T hT)
    (hasSymmetricJacobian_rieszGrad V hV)

/-- Establishes `yoshida4_isSymplectic` (yoshida4 is Symplectic) in Symplectic Integrators. -/
theorem yoshida4_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {Tgrad Vgrad : Q → Q}
    (hT : HasSymmetricJacobian Tgrad) (hV : HasSymmetricJacobian Vgrad) :
    IsSymplecticMap (yoshida4 h Tgrad Vgrad) :=
  isSymplecticMap_comp (stormerVerlet_isSymplectic (yoshidaW1 * h) hT hV)
    (isSymplecticMap_comp (stormerVerlet_isSymplectic (yoshidaW0 * h) hT hV)
      (stormerVerlet_isSymplectic (yoshidaW1 * h) hT hV))

/-- Establishes `yoshida4_contDiff_isSymplectic` (yoshida4 cont Diff is Symplectic) in
Symplectic Integrators. -/
theorem yoshida4_contDiff_isSymplectic {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] [CompleteSpace Q] (h : ℝ) (T V : Q → ℝ)
    (hT : ContDiff ℝ 2 T) (hV : ContDiff ℝ 2 V) :
    IsSymplecticMap (yoshida4 h (rieszGrad T) (rieszGrad V)) :=
  yoshida4_isSymplectic h (hasSymmetricJacobian_rieszGrad T hT)
    (hasSymmetricJacobian_rieszGrad V hV)

/-- Establishes `stormerVerlet_symm_inv` (stormer Verlet symm inv) in Symplectic Integrators. -/
theorem stormerVerlet_symm_inv {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (Tgrad Vgrad : Q → Q) (z : Q × Q) :
    stormerVerlet (-h) Tgrad Vgrad (stormerVerlet h Tgrad Vgrad z) = z := by
  rcases z with ⟨q, p⟩
  simp only [stormerVerlet, Function.comp_apply, kickMap, driftMap]
  ext
  · simp [neg_div, neg_smul, sub_neg_eq_add]
  · simp [neg_div, neg_smul, sub_neg_eq_add]

/-- Establishes `stormerVerlet_timeReversible` (stormer Verlet time Reversible) in Symplectic
Integrators. -/
theorem stormerVerlet_timeReversible {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (Tgrad Vgrad : Q → Q)
    (hodd : ∀ p : Q, Tgrad (-p) = -Tgrad p) (z : Q × Q) :
    momentumFlip (stormerVerlet h Tgrad Vgrad
      (momentumFlip (stormerVerlet h Tgrad Vgrad z))) = z := by
  rcases z with ⟨q, p⟩
  simp only [stormerVerlet, momentumFlip, Function.comp_apply, kickMap, driftMap]
  have h2 : -(p - (h / 2) • Vgrad q - (h / 2) • Vgrad (q + h • Tgrad (p - (h / 2) • Vgrad q)))
      - (h / 2) • Vgrad (q + h • Tgrad (p - (h / 2) • Vgrad q)) =
      -(p - (h / 2) • Vgrad q) := by abel
  rw [h2, hodd]
  have hq : q + h • Tgrad (p - (h / 2) • Vgrad q) + h • -Tgrad (p - (h / 2) • Vgrad q) = q := by
    rw [smul_neg]; abel
  rw [hq]
  ext
  · rfl
  · simp only [neg_sub]
    abel

/-- Defines `IsInfinitesimalSymplecticCLM` (Is Infinitesimal Symplectic CLM) in Symplectic
Integrators. -/
def IsInfinitesimalSymplecticCLM {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (A : (Q × Q) →L[ℝ] (Q × Q)) : Prop :=
  ∀ u v : Q × Q,
    canonicalSymplecticForm (A u) v + canonicalSymplecticForm u (A v) = 0

/-- Defines `IsHamiltonianVectorFieldAt` (Is Hamiltonian Vector Field At) in Symplectic
Integrators. -/
def IsHamiltonianVectorFieldAt {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (X : Q × Q → Q × Q) (z : Q × Q) : Prop :=
  DifferentiableAt ℝ X z ∧ IsInfinitesimalSymplecticCLM (fderiv ℝ X z)

/-- Defines `IsImplicitMidpointStep` (Is Implicit Midpoint Step) in Symplectic Integrators. -/
def IsImplicitMidpointStep {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) (X Φ : Q × Q → Q × Q) : Prop :=
  ∀ z : Q × Q, Φ z - z = h • X ((1 / 2 : ℝ) • (z + Φ z))

/-- Establishes `implicitMidpoint_isSymplecticAt` (implicit Midpoint is Symplectic At) in
Symplectic Integrators. -/
theorem implicitMidpoint_isSymplecticAt {Q : Type*} [NormedAddCommGroup Q]
    [InnerProductSpace ℝ Q] (h : ℝ) {X Φ : Q × Q → Q × Q} (z : Q × Q)
    (hstep : IsImplicitMidpointStep h X Φ)
    (hΦ : DifferentiableAt ℝ Φ z)
    (hX : IsHamiltonianVectorFieldAt X ((1 / 2 : ℝ) • (z + Φ z))) :
    IsSymplecticAt Φ z := by
  refine ⟨hΦ, ?_⟩
  set DΦ : (Q × Q) →L[ℝ] (Q × Q) := fderiv ℝ Φ z
  set DX : (Q × Q) →L[ℝ] (Q × Q) := fderiv ℝ X ((1 / 2 : ℝ) • (z + Φ z))
  have hlhs : HasFDerivAt (fun w => Φ w - w)
      (DΦ - ContinuousLinearMap.id ℝ (Q × Q)) z :=
    hΦ.hasFDerivAt.sub (hasFDerivAt_id z)
  have hmid : HasFDerivAt (fun w => (1 / 2 : ℝ) • (w + Φ w))
      ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Q × Q) + DΦ)) z :=
    ((hasFDerivAt_id z).add hΦ.hasFDerivAt).const_smul (1 / 2 : ℝ)
  have hrhs : HasFDerivAt (fun w => h • X ((1 / 2 : ℝ) • (w + Φ w)))
      (h • (DX.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Q × Q) + DΦ)))) z :=
    (hX.1.hasFDerivAt.comp z hmid).const_smul h
  have heq_fn : (fun w => Φ w - w) = (fun w => h • X ((1 / 2 : ℝ) • (w + Φ w))) :=
    funext hstep
  have hDeq : DΦ - ContinuousLinearMap.id ℝ (Q × Q) =
      h • (DX.comp ((1 / 2 : ℝ) • (ContinuousLinearMap.id ℝ (Q × Q) + DΦ))) := by
    rw [heq_fn] at hlhs
    exact hlhs.unique hrhs
  have hrel : ∀ w : Q × Q, DΦ w - w = (h / 2) • DX (DΦ w + w) := by
    intro w
    have hw := congrArg (fun L : (Q × Q) →L[ℝ] (Q × Q) => L w) hDeq
    simp only [sub_apply, ContinuousLinearMap.id_apply,
      smul_apply, ContinuousLinearMap.comp_apply,
      add_apply, map_smul, smul_smul] at hw
    rw [hw, add_comm (DΦ w) w]
    congr 1
    ring
  intro u v
  have hpol := canonicalSymplecticForm_polarization (DΦ u) u (DΦ v) v
  rw [hrel u, hrel v, canonicalSymplecticForm_smul_left, canonicalSymplecticForm_smul_right] at hpol
  have hinf := hX.2 (DΦ u + u) (DΦ v + v)
  have hzero : 2 * (canonicalSymplecticForm (DΦ u) (DΦ v) - canonicalSymplecticForm u v) = 0 := by
    rw [hpol]
    have : (h / 2) * canonicalSymplecticForm (DX (DΦ u + u)) (DΦ v + v) +
        (h / 2) * canonicalSymplecticForm (DΦ u + u) (DX (DΦ v + v)) =
        (h / 2) * (canonicalSymplecticForm (DX (DΦ u + u)) (DΦ v + v) +
          canonicalSymplecticForm (DΦ u + u) (DX (DΦ v + v))) := by ring
    rw [this, hinf, mul_zero]
  linarith

/-- Defines `IsInfinitesimalSymplecticMatrix` (Is Infinitesimal Symplectic Matrix) in Symplectic
Integrators. -/
def IsInfinitesimalSymplecticMatrix {n : ℕ}
    (A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) : Prop :=
  Aᵀ * canonicalJ n + canonicalJ n * A = 0

/-- Establishes `hamiltonianMatrix_isInfinitesimalSymplectic` (hamiltonian Matrix is
Infinitesimal Symplectic) in Symplectic Integrators. -/
theorem hamiltonianMatrix_isInfinitesimalSymplectic {n : ℕ}
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hS : Sᵀ = S) :
    IsInfinitesimalSymplecticMatrix (canonicalJ n * S) := by
  unfold IsInfinitesimalSymplecticMatrix
  rw [Matrix.transpose_mul, hS, canonicalJ_transpose, Matrix.mul_neg, Matrix.neg_mul,
    Matrix.mul_assoc, canonicalJ_sq, Matrix.mul_neg, Matrix.mul_one, neg_neg,
    ← Matrix.mul_assoc (canonicalJ n), canonicalJ_sq, Matrix.neg_mul, Matrix.one_mul]
  exact add_neg_cancel S

private theorem cayley_matrix_symplectic_aux {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℝ) (J A Pinv : Matrix ι ι ℝ)
    (hA : Aᵀ * J + J * A = 0)
    (hP_left : Pinv * (1 - c • A) = 1)
    (hP_right : (1 - c • A) * Pinv = 1) :
    (Pinv * (1 + c • A))ᵀ * J * (Pinv * (1 + c • A)) = J := by
  have hPQ : (1 - c • A) * (1 + c • A) = (1 + c • A) * (1 - c • A) := by
    rw [sub_mul, mul_add, mul_add, add_mul, mul_sub, mul_sub, one_mul, mul_one, one_mul]
    abel
  have hcomm : Pinv * (1 + c • A) = (1 + c • A) * Pinv := by
    calc Pinv * (1 + c • A)
        = Pinv * (1 + c • A) * 1 := (mul_one _).symm
      _ = Pinv * (1 + c • A) * ((1 - c • A) * Pinv) := by rw [hP_right]
      _ = Pinv * ((1 + c • A) * (1 - c • A)) * Pinv := by simp only [mul_assoc]
      _ = Pinv * ((1 - c • A) * (1 + c • A)) * Pinv := by rw [hPQ]
      _ = (Pinv * (1 - c • A)) * (1 + c • A) * Pinv := by simp only [mul_assoc]
      _ = 1 * (1 + c • A) * Pinv := by rw [hP_left]
      _ = (1 + c • A) * Pinv := by rw [one_mul]
  have hAtJ : Aᵀ * J = -(J * A) := eq_neg_of_add_eq_zero_left hA
  have hP_exp : (1 - c • A)ᵀ * J * (1 - c • A) = J + (c * c) • (Aᵀ * J * A) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_smul,
      sub_mul, one_mul, Matrix.smul_mul, sub_mul, mul_sub, mul_sub, mul_one, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAtJ, smul_neg]
    abel
  have hQ_exp : (1 + c • A)ᵀ * J * (1 + c • A) = J + (c * c) • (Aᵀ * J * A) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, Matrix.transpose_smul,
      add_mul, one_mul, Matrix.smul_mul, add_mul, mul_add, mul_add, mul_one, mul_one,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hAtJ, smul_neg]
    abel
  have hQP : (1 + c • A)ᵀ * J * (1 + c • A) = (1 - c • A)ᵀ * J * (1 - c • A) := by
    rw [hQ_exp, hP_exp]
  rw [hcomm, Matrix.transpose_mul]
  calc Pinvᵀ * (1 + c • A)ᵀ * J * ((1 + c • A) * Pinv)
      = Pinvᵀ * ((1 + c • A)ᵀ * J * (1 + c • A)) * Pinv := by simp only [mul_assoc]
    _ = Pinvᵀ * ((1 - c • A)ᵀ * J * (1 - c • A)) * Pinv := by rw [hQP]
    _ = (Pinvᵀ * (1 - c • A)ᵀ) * J * ((1 - c • A) * Pinv) := by simp only [mul_assoc]
    _ = ((1 - c • A) * Pinv)ᵀ * J * ((1 - c • A) * Pinv) := by rw [Matrix.transpose_mul]
    _ = (1 : Matrix ι ι ℝ)ᵀ * J * 1 := by rw [hP_right]
    _ = J := by simp

/-- Establishes `cayley_transform_isSymplectic` (cayley transform is Symplectic) in Symplectic
Integrators. -/
theorem cayley_transform_isSymplectic {n : ℕ} (h : ℝ)
    {A : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hA : IsInfinitesimalSymplecticMatrix A)
    {Pinv : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ}
    (hP_left : Pinv * (1 - (h / 2) • A) = 1)
    (hP_right : (1 - (h / 2) • A) * Pinv = 1) :
    IsSymplecticMatrix (Pinv * (1 + (h / 2) • A)) :=
  cayley_matrix_symplectic_aux (h / 2) (canonicalJ n) A Pinv hA hP_left hP_right

end PhysProof.Symplectic

namespace PhysProof.Symplectic
end PhysProof.Symplectic

end

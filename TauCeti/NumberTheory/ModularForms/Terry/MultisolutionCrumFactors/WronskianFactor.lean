/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu
-/

module

public import TauCeti.NumberTheory.ModularForms.Terry.MultisolutionCrumFactors.RightDivision

/-!
# Covariant Wronskians and canonical right factors

Wronskian determinants, constant basis changes, canonical right-factor coefficients, selected
solution spans, flag quotients, and their modular covariance.

Roadmap: `TauCetiRoadmap/ModularCovariantDifferentialEquations/README.md`, accepted in PR #5007.
Accepted-files packet SHA256:
`a5b3f7d59b738920afd55b87424cb0aecf9b22a00fa120067dda9b4c5dbdbeb6`.
-/


open Matrix UpperHalfPlane
open scoped BigOperators Manifold MatrixGroups ModularForm Topology

namespace TauCeti

@[expose] public noncomputable section

namespace MultisolutionCrum
/-- The `r × r` changing-weight covariant Wronskian matrix, with solution rows. -/
def wronskianMatrix {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (z : ℍ) : Matrix (Fin r) (Fin r) ℂ :=
  fun i j => serreIterate k j (f i) z

/-- The changing-weight covariant Wronskian. -/
def wronskian {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (z : ℍ) : ℂ :=
  (wronskianMatrix k f z).det

private theorem matrix_det_mdifferentiable {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℍ → Matrix n n ℂ) (hA : ∀ i j, MDiff (fun z ↦ A z i j)) :
    MDiff (fun z ↦ (A z).det) := by
  simp_rw [Matrix.det_apply']
  have hprod (σ : Equiv.Perm n) : MDiff (fun z ↦ ∏ i, A z (σ i) i) := by
    convert MDifferentiable.prod (t := Finset.univ) (f := fun i z ↦ A z (σ i) i)
      (fun i _ ↦ hA (σ i) i) using 1
    funext z
    simp
  have hsum : MDiff (∑ σ : Equiv.Perm n,
      fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A z (σ i) i) := by
    apply MDifferentiable.sum
    intro σ _
    exact mdifferentiable_const.mul (hprod σ)
  convert hsum using 1
  funext z
  simp

private theorem matrix_det_mdifferentiableOn {n : Type*} [Fintype n] [DecidableEq n]
    (A : ℍ → Matrix n n ℂ) {U : Set ℍ} (hA : ∀ i j, MDiff[U] (fun z ↦ A z i j)) :
    MDiff[U] (fun z ↦ (A z).det) := by
  simp_rw [Matrix.det_apply']
  have hprod (σ : Equiv.Perm n) : MDiff[U] (fun z ↦ ∏ i, A z (σ i) i) := by
    convert MDifferentiableOn.prod (t := Finset.univ) (f := fun i z ↦ A z (σ i) i)
      (fun i hi ↦ hA (σ i) i) using 1
    funext z
    simp
  have hsum : MDiff[U] (∑ σ : Equiv.Perm n,
      fun z ↦ ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, A z (σ i) i) := by
    apply MDifferentiableOn.sum
    intro σ hσ
    exact mdifferentiable_const.mdifferentiableOn.mul (hprod σ)
  convert hsum using 1
  funext z
  simp

/-- The covariant Wronskian of holomorphic functions is holomorphic. -/
theorem wronskian_mdifferentiable {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) : MDiff (wronskian k f) := by
  apply matrix_det_mdifferentiable
  intro i j
  exact serreIterate_mdifferentiable k (hf i) j

/-- The covariant Wronskian is holomorphic wherever the selected functions are holomorphic. -/
theorem wronskian_mdifferentiableOn {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i)) :
    MDiff[U] (wronskian k f) := by
  apply matrix_det_mdifferentiableOn
  intro i j
  exact serreIterate_mdifferentiableOn k hU (hf i) j

/-- A constant change of the ordered solution basis. -/
def changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (f : Fin r → ℍ → ℂ) :
    Fin r → ℍ → ℂ :=
  fun i ↦ ∑ j, A i j • f j

/-- Serre iterates pass through a constant change of solution basis. -/
theorem serreIterate_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (i : Fin r) (j : ℕ) :
    serreIterate k j (changeBasis A f i) = ∑ l, A i l • serreIterate k j (f l) := by
  rw [changeBasis, serreIterate_sum Finset.univ]
  · apply Finset.sum_congr rfl
    intro l _
    exact serreIterate_smul k (A i l) (hf l) j
  · intro l _
    exact MDifferentiable.const_smul (A i l) (hf l)

/-- Serre iterates pass through a constant basis change on an open subdomain. -/
theorem serreIterate_changeBasis_on {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (k : ℤ) (i : Fin r) (j : ℕ) : ∀ z ∈ U,
    serreIterate k j (changeBasis A f i) z =
      ∑ l, A i l * serreIterate k j (f l) z := by
  intro z hz
  rw [changeBasis]
  rw [serreIterate_sum_on_open Finset.univ k (fun l ↦ A i l • f l) hU
    (fun l hl ↦ MDifferentiableOn.const_smul (A i l) (hf l)) j hz]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro l hl
  rw [serreIterate_smul_on_open k (A i l) hU (hf l) j hz]
  simp only [Pi.smul_apply, smul_eq_mul]

/-- The Wronskian matrix is left-multiplied by a constant basis-change matrix. -/
theorem wronskianMatrix_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (z : ℍ) :
    wronskianMatrix k (changeBasis A f) z = A * wronskianMatrix k f z := by
  ext i j
  simp [wronskianMatrix, Matrix.mul_apply, serreIterate_changeBasis A f hf k i j]

/-- The Wronskian matrix is left-multiplied by a constant basis-change matrix on an open
subdomain. -/
theorem wronskianMatrix_changeBasis_on {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (k : ℤ) (z : ℍ) (hz : z ∈ U) :
    wronskianMatrix k (changeBasis A f) z = A * wronskianMatrix k f z := by
  ext i j
  rw [show wronskianMatrix k (changeBasis A f) z i j =
      serreIterate k j (changeBasis A f i) z by rfl]
  rw [serreIterate_changeBasis_on A f hU hf k i j z hz]
  simp only [Matrix.mul_apply, wronskianMatrix]

/-- The covariant Wronskian scales by the determinant of a constant basis change. -/
theorem wronskian_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (z : ℍ) :
    wronskian k (changeBasis A f) z = A.det * wronskian k f z := by
  rw [wronskian, wronskianMatrix_changeBasis A f hf, Matrix.det_mul, wronskian]

/-- The Wronskian scales by the determinant of a constant basis change on an open subdomain. -/
theorem wronskian_changeBasis_on {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (k : ℤ) (z : ℍ) (hz : z ∈ U) :
    wronskian k (changeBasis A f) z = A.det * wronskian k f z := by
  rw [wronskian, wronskianMatrix_changeBasis_on A f hU hf k z hz,
    Matrix.det_mul, wronskian]

/-- The total changing weight of the first `r` Serre iterates. -/
private theorem sum_serre_column_weights (r : ℕ) (k : ℤ) :
    (∑ j : Fin r, (k + 2 * (j : ℤ))) =
      (r : ℤ) * k + (r : ℤ) * ((r : ℤ) - 1) := by
  induction r with
  | zero => simp
  | succ r ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last, ih]
      push_cast
      ring

/-- The product of the slash factors of the first `r` Serre iterates is the slash factor for
their total weight. -/
private theorem prod_serre_slash_factors {r : ℕ} (k : ℤ) (γ : SL(2, ℤ)) (z : ℍ) :
    (∏ j : Fin r, denom γ z ^ (-(k + 2 * (j : ℤ)))) =
      denom γ z ^ (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) - 1))) := by
  have hx : denom γ z ≠ 0 := denom_ne_zero _ _
  have hprod (s : Finset (Fin r)) :
      (∏ j ∈ s, denom γ z ^ (-(k + 2 * (j : ℤ)))) =
        denom γ z ^ (∑ j ∈ s, -(k + 2 * (j : ℤ))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.prod_insert ha, Finset.sum_insert ha]
        rw [ih, ← zpow_add₀ hx]
  calc
    (∏ j : Fin r, denom γ z ^ (-(k + 2 * (j : ℤ)))) =
        denom γ z ^ (∑ j : Fin r, -(k + 2 * (j : ℤ))) := by
          simpa using hprod (Finset.univ : Finset (Fin r))
    _ = denom γ z ^ (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) - 1))) := by
      congr 1
      rw [Finset.sum_neg_distrib, sum_serre_column_weights]

/-- Exact continuation law for the Wronskian of a stable solution subspace.  The product records
the actual changing weight of every derivative column; its sum is `r * k + r * (r - 1)`. -/
theorem wronskian_slash_stable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i) (z : ℍ) :
    (∏ j : Fin r, denom γ z ^ (-(k + 2 * (j : ℤ)))) *
        wronskian k f (γ • z) =
      A.det * wronskian k f z := by
  let v : Fin r → ℂ := fun j ↦ denom γ z ^ (-(k + 2 * (j : ℤ)))
  have hmatrix :
      wronskianMatrix k (fun i ↦ f i ∣[k] γ) z =
        Matrix.of fun i j ↦ v j * wronskianMatrix k f (γ • z) i j := by
    ext i j
    rw [show wronskianMatrix k (fun i ↦ f i ∣[k] γ) z i j =
      serreIterate k j (f i ∣[k] γ) z by rfl]
    rw [← serreIterate_slash_equivariant k (hf i) γ j,
      ModularForm.SL_slash_apply]
    simp only [v, wronskianMatrix, Matrix.of_apply, mul_comm]
  calc
    (∏ j : Fin r, denom γ z ^ (-(k + 2 * (j : ℤ)))) *
          wronskian k f (γ • z) =
        (Matrix.of fun i j ↦ v j * wronskianMatrix k f (γ • z) i j).det := by
          exact (Matrix.det_mul_row v (wronskianMatrix k f (γ • z))).symm
    _ = wronskian k (fun i ↦ f i ∣[k] γ) z := by
      rw [wronskian, hmatrix]
    _ = wronskian k (changeBasis A f) z := by
      exact congrArg (fun g ↦ wronskian k g z) (funext hstable)
    _ = A.det * wronskian k f z := wronskian_changeBasis A f hf k z

/-- Weight-form version of stable-subspace Wronskian continuation. -/
theorem wronskian_slash_stable_weight {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i) (z : ℍ) :
    denom γ z ^ (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) - 1))) *
        wronskian k f (γ • z) =
      A.det * wronskian k f z := by
  rw [← prod_serre_slash_factors k γ z]
  exact wronskian_slash_stable A f hf k γ hstable z

/-- Extend a solution-basis change by the identity on the final variable row. -/
def extendBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  Fin.lastCases (fun j ↦ if j = Fin.last r then 1 else 0)
    (fun i ↦ Fin.lastCases 0 (A i))

@[simp]
theorem extendBasis_castSucc_castSucc {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (i j : Fin r) : extendBasis A i.castSucc j.castSucc = A i j := by
  simp [extendBasis]

@[simp]
theorem extendBasis_castSucc_last {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (i : Fin r) :
    extendBasis A i.castSucc (Fin.last r) = 0 := by
  simp [extendBasis]

@[simp]
theorem extendBasis_last {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) (j : Fin (r + 1)) :
    extendBasis A (Fin.last r) j = if j = Fin.last r then 1 else 0 := by
  simp [extendBasis]

/-- Extending a basis change by the final identity row preserves its determinant. -/
@[simp]
theorem det_extendBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ) :
    (extendBasis A).det = A.det := by
  have hminor : (extendBasis A).submatrix Fin.castSucc Fin.castSucc = A := by
    ext i j
    simp [extendBasis]
  rw [Matrix.det_succ_row _ (Fin.last r), Fin.sum_univ_castSucc]
  simp [extendBasis, hminor]

/-- Append the variable function after all solution rows. -/
def appendVariable {r : ℕ} (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ) :
    Fin (r + 1) → ℍ → ℂ :=
  Fin.lastCases y f

@[simp]
theorem appendVariable_last {r : ℕ} (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ) :
    appendVariable f y (Fin.last r) = y := by
  simp [appendVariable]

@[simp]
theorem appendVariable_castSucc {r : ℕ} (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ)
    (i : Fin r) : appendVariable f y i.castSucc = f i := by
  simp [appendVariable]

/-- The augmented `(r + 1) × (r + 1)` Wronskian matrix, with the variable row last. -/
def augmentedWronskianMatrix {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ)
    (z : ℍ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  wronskianMatrix k (appendVariable f y) z

@[simp]
theorem augmentedWronskianMatrix_last {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ)
    (z : ℍ) (j : Fin (r + 1)) :
    augmentedWronskianMatrix k f y z (Fin.last r) j = serreIterate k j y z := by
  simp [augmentedWronskianMatrix, wronskianMatrix, appendVariable]

@[simp]
theorem augmentedWronskianMatrix_castSucc {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (y : ℍ → ℂ) (z : ℍ) (i : Fin r) (j : Fin (r + 1)) :
    augmentedWronskianMatrix k f y z i.castSucc j = serreIterate k j (f i) z := by
  simp [augmentedWronskianMatrix, wronskianMatrix, appendVariable]

/-- Deleting the variable row leaves a minor independent of the variable function. -/
theorem augmentedWronskianMatrix_minor_last {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (y : ℍ → ℂ) (z : ℍ) (j : Fin (r + 1)) :
    (augmentedWronskianMatrix k f y z).submatrix (Fin.last r).succAbove j.succAbove =
      (augmentedWronskianMatrix k f 0 z).submatrix (Fin.last r).succAbove j.succAbove := by
  ext i l
  simp [augmentedWronskianMatrix, wronskianMatrix, appendVariable]

/-- A constant solution-basis change left-multiplies the augmented matrix by its extension that
fixes the variable row. -/
theorem augmentedWronskianMatrix_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (y : ℍ → ℂ) (z : ℍ) :
    augmentedWronskianMatrix k (changeBasis A f) y z =
      extendBasis A * augmentedWronskianMatrix k f y z := by
  ext i j
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp [Matrix.mul_apply]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, augmentedWronskianMatrix,
      wronskianMatrix, appendVariable, serreIterate_changeBasis A f hf]

/-- The augmented `(r + 1) × (r + 1)` Wronskian, with the variable row last. -/
def augmentedWronskian {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ) (z : ℍ) : ℂ :=
  (augmentedWronskianMatrix k f y z).det

/-- The augmented Wronskian scales by the same determinant as the terminal Wronskian. -/
theorem augmentedWronskian_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (y : ℍ → ℂ) (z : ℍ) :
    augmentedWronskian k (changeBasis A f) y z = A.det * augmentedWronskian k f y z := by
  rw [augmentedWronskian, augmentedWronskianMatrix_changeBasis A f hf,
    Matrix.det_mul, det_extendBasis, augmentedWronskian]

/-- The canonical monic order-`r` right factor as a Wronskian quotient. -/
def rightFactor {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ)
    (z : ℍ) : ℂ :=
  augmentedWronskian k f y z / wronskian k f z

/-- The canonical terminal right factor is invariant under every constant invertible change of
the selected solution basis. -/
theorem rightFactor_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (k : ℤ) (y : ℍ → ℂ) (z : ℍ) :
    rightFactor k (changeBasis A f) y z = rightFactor k f y z := by
  rw [rightFactor, augmentedWronskian_changeBasis A f hf, wronskian_changeBasis A f hf,
    rightFactor]
  exact mul_div_mul_left _ _ hA

/-- The coefficient of `∂ₖ^[l]` in the Wronskian right factor, with the sign fixed by last-row
Laplace expansion. -/
def rightFactorCoeff {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (l : Fin (r + 1)) (z : ℍ) : ℂ :=
  (-1 : ℂ) ^ ((Fin.last r : ℕ) + l) *
      ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det /
    wronskian k f z

/-- The signed cofactor numerator of a canonical right-factor coefficient. -/
def rightFactorNumerator {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (l : Fin (r + 1)) (z : ℍ) : ℂ :=
  (-1 : ℂ) ^ ((Fin.last r : ℕ) + l) *
    ((augmentedWronskianMatrix k f 0 z).submatrix
      (Fin.last r).succAbove l.succAbove).det

@[simp]
theorem rightFactorCoeff_eq_numerator_div {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (l : Fin (r + 1)) :
    rightFactorCoeff k f l = rightFactorNumerator k f l / wronskian k f := by
  rfl

/-- Exact Laurent quotient for a right-factor coefficient under the supplied expansion map's
division law for the actual signed minor and Wronskian. -/
theorem laurentSeries_rightFactorCoeff {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (l : Fin (r + 1)) (E : (ℍ → ℂ) → LaurentSeries ℂ)
    (hdiv : E (rightFactorNumerator k f l / wronskian k f) =
      E (rightFactorNumerator k f l) / E (wronskian k f)) :
    E (rightFactorCoeff k f l) =
      E (rightFactorNumerator k f l) / E (wronskian k f) := by
  rw [rightFactorCoeff_eq_numerator_div, hdiv]

/-- The actual Laurent order of a right-factor coefficient supplies its finite principal
cutoff, independently of how that order was computed. -/
theorem laurentSeries_rightFactorCoeff_coeff_eq_zero_below {r : ℕ} (k : ℤ)
    (f : Fin r → ℍ → ℂ) (l : Fin (r + 1))
    (E : (ℍ → ℂ) → LaurentSeries ℂ) {B n : ℤ}
    (hB : (B : WithTop ℤ) ≤ (E (rightFactorCoeff k f l)).orderTop)
    (hn : n < B) : (E (rightFactorCoeff k f l)).coeff n = 0 := by
  exact SerreOperator.laurentSeries_coeff_eq_zero_below_order _ hB hn

/-- Canonical right-factor coefficients are holomorphic when the solution functions are
holomorphic and their terminal Wronskian is nowhere zero. -/
theorem rightFactorCoeff_mdifferentiable {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (hW : ∀ z, wronskian k f z ≠ 0) (l : Fin (r + 1)) :
    MDiff (rightFactorCoeff k f l) := by
  have hminor : MDiff (fun z ↦
      ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det) := by
    apply matrix_det_mdifferentiable
    intro i q
    simpa [augmentedWronskianMatrix, wronskianMatrix, appendVariable] using
      serreIterate_mdifferentiable k (hf i) (l.succAbove q)
  change MDiff (fun z ↦
    (-1 : ℂ) ^ ((Fin.last r : ℕ) + l) *
      ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det / wronskian k f z)
  exact (mdifferentiable_const.mul hminor).div (wronskian_mdifferentiable k f hf) hW

/-- Canonical right-factor coefficients are holomorphic on every open subdomain where the
solutions are holomorphic and their terminal Wronskian is nonzero. -/
theorem rightFactorCoeff_mdifferentiableOn {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    {U : Set ℍ} (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (hW : ∀ z ∈ U, wronskian k f z ≠ 0) (l : Fin (r + 1)) :
    MDiff[U] (rightFactorCoeff k f l) := by
  have hminor : MDiff[U] (fun z ↦
      ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det) := by
    apply matrix_det_mdifferentiableOn
    intro i q
    simpa [augmentedWronskianMatrix, wronskianMatrix, appendVariable] using
      serreIterate_mdifferentiableOn k hU (hf i) (l.succAbove q)
  change MDiff[U] (fun z ↦
    (-1 : ℂ) ^ ((Fin.last r : ℕ) + l) *
      ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det / wronskian k f z)
  exact (mdifferentiable_const.mdifferentiableOn.mul hminor).div
    (wronskian_mdifferentiableOn k f hU hf) hW

/-- Deleting the variable row and one derivative column commutes with a constant solution-basis
change, up to left multiplication by the basis-change matrix. -/
theorem cofactorMatrix_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (l : Fin (r + 1)) (z : ℍ) :
    (augmentedWronskianMatrix k (changeBasis A f) 0 z).submatrix
        (Fin.last r).succAbove l.succAbove =
      A * (augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove := by
  ext i j
  simp [augmentedWronskianMatrix, wronskianMatrix, appendVariable, Matrix.mul_apply,
    serreIterate_changeBasis A f hf]

/-- Cofactor minors commute with a constant basis change on an open subdomain. -/
theorem cofactorMatrix_changeBasis_on {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (k : ℤ) (l : Fin (r + 1)) (z : ℍ) (hz : z ∈ U) :
    (augmentedWronskianMatrix k (changeBasis A f) 0 z).submatrix
        (Fin.last r).succAbove l.succAbove =
      A * (augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove := by
  ext i q
  simpa [augmentedWronskianMatrix, wronskianMatrix, appendVariable, Matrix.mul_apply]
    using serreIterate_changeBasis_on A f hU hf k i (l.succAbove q) z hz

/-- The total changing weight after deleting derivative column `l`. -/
private theorem sum_cofactor_column_weights {r : ℕ} (k : ℤ) (l : Fin (r + 1)) :
    (∑ q : Fin r, (k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ))) =
      (r : ℤ) * k + (r : ℤ) * ((r : ℤ) + 1) - 2 * (l : ℤ) := by
  have hsplit := Fin.sum_univ_succAbove
    (fun j : Fin (r + 1) ↦ k + 2 * (j : ℤ)) l
  rw [sum_serre_column_weights (r + 1) k] at hsplit
  push_cast at hsplit ⊢
  nlinarith [hsplit]

/-- The product of the slash factors in a cofactor minor has the expected deleted-column
weight. -/
private theorem prod_cofactor_slash_factors {r : ℕ} (k : ℤ) (γ : SL(2, ℤ)) (z : ℍ)
    (l : Fin (r + 1)) :
    (∏ q : Fin r, denom γ z ^ (-(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ)))) =
      denom γ z ^ (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) + 1) - 2 * (l : ℤ))) := by
  have hx : denom γ z ≠ 0 := denom_ne_zero _ _
  have hprod (s : Finset (Fin r)) :
      (∏ q ∈ s, denom γ z ^ (-(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ)))) =
        denom γ z ^ (∑ q ∈ s,
          -(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ))) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
        simp only [Finset.prod_insert ha, Finset.sum_insert ha]
        rw [ih, ← zpow_add₀ hx]
  calc
    (∏ q : Fin r, denom γ z ^ (-(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ)))) =
        denom γ z ^ (∑ q : Fin r,
          -(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ))) := by
            simpa using hprod (Finset.univ : Finset (Fin r))
    _ = denom γ z ^
        (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) + 1) - 2 * (l : ℤ))) := by
      congr 1
      rw [Finset.sum_neg_distrib, sum_cofactor_column_weights]

/-- Exact continuation law for a cofactor minor of a stable solution subspace.  Its columns are
all changing-weight derivatives of orders `0, ..., r` except the deleted order `l`. -/
theorem cofactorMinor_slash_stable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i) (l : Fin (r + 1)) (z : ℍ) :
    (∏ q : Fin r, denom γ z ^ (-(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ)))) *
        ((augmentedWronskianMatrix k f 0 (γ • z)).submatrix
          (Fin.last r).succAbove l.succAbove).det =
      A.det * ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det := by
  let v : Fin r → ℂ := fun q ↦
    denom γ z ^ (-(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ)))
  let M : Matrix (Fin r) (Fin r) ℂ :=
    (augmentedWronskianMatrix k f 0 (γ • z)).submatrix
      (Fin.last r).succAbove l.succAbove
  have hmatrix :
      (augmentedWronskianMatrix k (fun i ↦ f i ∣[k] γ) 0 z).submatrix
          (Fin.last r).succAbove l.succAbove =
        Matrix.of fun i q ↦ v q * M i q := by
    ext i q
    rw [Matrix.submatrix_apply, Fin.succAbove_last_apply,
      augmentedWronskianMatrix_castSucc]
    rw [← serreIterate_slash_equivariant k (hf i) γ (l.succAbove q),
      ModularForm.SL_slash_apply]
    simp only [v, M, Matrix.of_apply, Matrix.submatrix_apply,
      Fin.succAbove_last_apply, augmentedWronskianMatrix_castSucc, mul_comm]
  calc
    (∏ q : Fin r, denom γ z ^ (-(k + 2 * ((l.succAbove q : Fin (r + 1)) : ℤ)))) *
          ((augmentedWronskianMatrix k f 0 (γ • z)).submatrix
            (Fin.last r).succAbove l.succAbove).det =
        (Matrix.of fun i q ↦ v q * M i q).det := by
          exact (Matrix.det_mul_row v M).symm
    _ = ((augmentedWronskianMatrix k (fun i ↦ f i ∣[k] γ) 0 z).submatrix
          (Fin.last r).succAbove l.succAbove).det := by rw [hmatrix]
    _ = ((augmentedWronskianMatrix k (changeBasis A f) 0 z).submatrix
          (Fin.last r).succAbove l.succAbove).det := by
      rw [show (fun i ↦ f i ∣[k] γ) = changeBasis A f by funext i; exact hstable i]
    _ = A.det * ((augmentedWronskianMatrix k f 0 z).submatrix
          (Fin.last r).succAbove l.succAbove).det := by
      rw [cofactorMatrix_changeBasis A f hf, Matrix.det_mul]

/-- Weight-form continuation law for a cofactor minor of a stable solution subspace. -/
theorem cofactorMinor_slash_stable_weight {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i) (l : Fin (r + 1)) (z : ℍ) :
    denom γ z ^
        (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) + 1) - 2 * (l : ℤ))) *
        ((augmentedWronskianMatrix k f 0 (γ • z)).submatrix
          (Fin.last r).succAbove l.succAbove).det =
      A.det * ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det := by
  rw [← prod_cofactor_slash_factors k γ z l]
  exact cofactorMinor_slash_stable A f hf k γ hstable l z

private theorem div_mul_eq_div_of_scaled {a b c D Nγ N Wγ W : ℂ}
    (hc : c ≠ 0) (hD : D ≠ 0) (hW : W ≠ 0) (hab : a = b * c)
    (hN : a * Nγ = D * N) (hden : c * Wγ = D * W) :
    Nγ / Wγ * b = N / W := by
  have hWγ : Wγ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hden
    exact (mul_ne_zero hD hW) hden.symm
  have hN' : b * c * Nγ = D * N := by rwa [← hab]
  apply (mul_left_cancel₀ hc)
  calc
    c * (Nγ / Wγ * b) = (b * c * Nγ) / Wγ := by field_simp
    _ = (D * N) / Wγ := by rw [hN']
    _ = c * (N / W) := by
      field_simp
      calc
        D * N * W = N * (D * W) := by ring
        _ = N * (c * Wγ) := by rw [← hden]
        _ = N * Wγ * c := by ring

private theorem div_mul_eq_div_mul_div_of_scaled {a b c D₁ D₀ Nγ N Wγ W : ℂ}
    (hc : c ≠ 0) (hD₀ : D₀ ≠ 0) (hW : W ≠ 0) (hab : a = b * c)
    (hN : a * Nγ = D₁ * N) (hden : c * Wγ = D₀ * W) :
    Nγ / Wγ * b = (D₁ / D₀) * (N / W) := by
  have hWγ : Wγ ≠ 0 := by
    intro hzero
    rw [hzero, mul_zero] at hden
    exact (mul_ne_zero hD₀ hW) hden.symm
  have hN' : b * c * Nγ = D₁ * N := by rwa [← hab]
  apply (mul_left_cancel₀ hc)
  calc
    c * (Nγ / Wγ * b) = (b * c * Nγ) / Wγ := by field_simp
    _ = (D₁ * N) / Wγ := by rw [hN']
    _ = c * ((D₁ / D₀) * (N / W)) := by
      field_simp
      calc
        D₁ * N * D₀ * W = D₁ * N * (D₀ * W) := by ring
        _ = D₁ * N * (c * Wγ) := by rw [hden]
        _ = D₁ * N * Wγ * c := by ring

/-- For a stable solution subspace, coefficient `l` of the canonical right factor transforms
with scalar weight `2 * (r - l)`; the continuation determinant cancels from the cofactor
quotient. -/
theorem rightFactorCoeff_slash_stable {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (k : ℤ) (hW : ∀ z, wronskian k f z ≠ 0) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i) (l : Fin (r + 1)) :
    rightFactorCoeff k f l ∣[2 * ((r : ℤ) - (l : ℤ))] γ =
      rightFactorCoeff k f l := by
  funext z
  rw [ModularForm.SL_slash_apply]
  let Nγ := ((augmentedWronskianMatrix k f 0 (γ • z)).submatrix
    (Fin.last r).succAbove l.succAbove).det
  let N := ((augmentedWronskianMatrix k f 0 z).submatrix
    (Fin.last r).succAbove l.succAbove).det
  let Wγ := wronskian k f (γ • z)
  let W := wronskian k f z
  let a := denom γ z ^
    (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) + 1) - 2 * (l : ℤ)))
  let b := denom γ z ^ (-(2 * ((r : ℤ) - (l : ℤ))))
  let c := denom γ z ^ (-((r : ℤ) * k + (r : ℤ) * ((r : ℤ) - 1)))
  have hnum : a * Nγ = A.det * N := by
    exact cofactorMinor_slash_stable_weight A f hf k γ hstable l z
  have hden : c * Wγ = A.det * W := by
    exact wronskian_slash_stable_weight A f hf k γ hstable z
  have hc : c ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
  have hab : a = b * c := by
    dsimp only [a, b, c]
    rw [← zpow_add₀ (denom_ne_zero _ _)]
    congr 1
    ring
  have hratio : Nγ / Wγ * b = N / W :=
    div_mul_eq_div_of_scaled hc hA (hW z) hab hnum hden
  change
    ((-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) * Nγ / Wγ) * b =
      (-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) * N / W
  rw [show ((-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) * Nγ / Wγ) * b =
      (-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) * (Nγ / Wγ * b) by ring,
    hratio]
  ring

/-- Every coefficient of the terminal right factor is invariant under a constant invertible
change of the selected solution basis. -/
theorem rightFactorCoeff_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (k : ℤ) (l : Fin (r + 1)) (z : ℍ) :
    rightFactorCoeff k (changeBasis A f) l z = rightFactorCoeff k f l z := by
  rw [rightFactorCoeff, cofactorMatrix_changeBasis A f hf, Matrix.det_mul,
    wronskian_changeBasis A f hf, rightFactorCoeff]
  rw [show (-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) *
      (A.det * ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det) =
      A.det * ((-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) *
        ((augmentedWronskianMatrix k f 0 z).submatrix
          (Fin.last r).succAbove l.succAbove).det) by ring]
  exact mul_div_mul_left _ _ hA

/-- Every canonical right-factor coefficient is invariant under an invertible constant basis
change on an open subdomain. -/
theorem rightFactorCoeff_changeBasis_on {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hf : ∀ i, MDiff[U] (f i)) (k : ℤ) (l : Fin (r + 1)) (z : ℍ) (hz : z ∈ U) :
    rightFactorCoeff k (changeBasis A f) l z = rightFactorCoeff k f l z := by
  rw [rightFactorCoeff, cofactorMatrix_changeBasis_on A f hU hf k l z hz,
    Matrix.det_mul, wronskian_changeBasis_on A f hU hf k z hz, rightFactorCoeff]
  rw [show (-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) *
      (A.det * ((augmentedWronskianMatrix k f 0 z).submatrix
        (Fin.last r).succAbove l.succAbove).det) =
      A.det * ((-1 : ℂ) ^ ((Fin.last r : ℕ) + (l : ℕ)) *
        ((augmentedWronskianMatrix k f 0 z).submatrix
          (Fin.last r).succAbove l.succAbove).det) by ring]
  exact mul_div_mul_left _ _ hA

/-- Complete coefficient expansion of the Wronskian quotient in the changing-weight Serre basis. -/
theorem rightFactor_eq_sum {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ) (z : ℍ) :
    rightFactor k f y z =
      ∑ l : Fin (r + 1), rightFactorCoeff k f l z * serreIterate k l y z := by
  rw [rightFactor, augmentedWronskian, Matrix.det_succ_row _ (Fin.last r)]
  simp_rw [augmentedWronskianMatrix_last, augmentedWronskianMatrix_minor_last]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro l _
  rw [rightFactorCoeff]
  ring

/-- The top cofactor is one wherever the terminal Wronskian is nonzero. -/
theorem rightFactorCoeff_last {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (z : ℍ)
    (hW : wronskian k f z ≠ 0) : rightFactorCoeff k f (Fin.last r) z = 1 := by
  have hminor :
      (augmentedWronskianMatrix k f 0 z).submatrix
          (Fin.last r).succAbove (Fin.last r).succAbove = wronskianMatrix k f z := by
    ext i j
    simp [augmentedWronskianMatrix, wronskianMatrix, appendVariable]
  rw [rightFactorCoeff, hminor]
  have hsign : (-1 : ℂ) ^ ((Fin.last r : ℕ) + (Fin.last r : ℕ)) = 1 := by
    rw [Fin.val_last, pow_add]
    calc
      (-1 : ℂ) ^ r * (-1 : ℂ) ^ r = (-1 : ℂ) ^ (r + r) := (pow_add _ _ _).symm
      _ = ((-1 : ℂ) ^ 2) ^ r := by rw [← two_mul, pow_mul]
      _ = 1 := by norm_num
  rw [hsign, one_mul]
  exact div_self (by simpa [wronskian] using hW)

/-- The canonical right factor packaged as an order-`r` Serre operator. -/
def rightFactorOperator {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) : SerreOperator r where
  coeff := rightFactorCoeff k f

/-- Dividing a covariant MLDE by the canonical factor of a stable solution subspace gives a
quotient whose coefficient `a` has the expected weight `2(d-a)`. -/
theorem rightQuotient_rightFactorOperator_slash_stable {r d : ℕ}
    (L : SerreOperator (r + d)) (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (k : ℤ) (hW : ∀ z, wronskian k f z ≠ 0) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i)
    (hLcov : L.CoeffCovariantAt ((r + d : ℕ) : ℤ) γ) :
    (SerreOperator.rightQuotient L (rightFactorOperator k f) k).CoeffCovariantAt
      (d : ℤ) γ := by
  apply SerreOperator.rightQuotient_coeffCovariantAt
  · intro l
    exact rightFactorCoeff_mdifferentiable k f hf hW l
  · exact hLcov
  · intro l
    exact rightFactorCoeff_slash_stable A hA f hf k hW γ hstable l

/-- The canonical factor of a stable solution subspace intertwines the weight-`k` and
weight-`k+2r` slash actions on arbitrary holomorphic inputs. -/
theorem rightFactorOperator_apply_slash_stable {r : ℕ}
    (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.det ≠ 0)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ)
    (hW : ∀ z, wronskian k f z ≠ 0) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i)
    (y : ℍ → ℂ) (hy : MDiff y) :
    (fun z ↦ (rightFactorOperator k f).apply k y z) ∣[k + 2 * (r : ℤ)] γ =
      fun z ↦ (rightFactorOperator k f).apply k (y ∣[k] γ) z := by
  apply SerreOperator.apply_slash_equivariant
  intro l
  exact rightFactorCoeff_slash_stable A hA f hf k hW γ hstable l
  exact hy

/-- The quotient in stable-subspace right division intertwines the slash actions after the
weight shift contributed by the canonical right factor. -/
theorem rightQuotient_apply_slash_stable {r d : ℕ}
    (L : SerreOperator (r + d)) (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i))
    (k : ℤ) (hW : ∀ z, wronskian k f z ≠ 0) (γ : SL(2, ℤ))
    (hstable : ∀ i, f i ∣[k] γ = changeBasis A f i)
    (hLcov : L.CoeffCovariantAt ((r + d : ℕ) : ℤ) γ)
    (y : ℍ → ℂ) (hy : MDiff y) :
    (fun z ↦ (SerreOperator.rightQuotient L (rightFactorOperator k f) k).apply
      (k + 2 * (r : ℤ)) y z) ∣[k + 2 * (r : ℤ) + 2 * (d : ℤ)] γ =
      fun z ↦ (SerreOperator.rightQuotient L (rightFactorOperator k f) k).apply
        (k + 2 * (r : ℤ)) (y ∣[k + 2 * (r : ℤ)] γ) z := by
  apply SerreOperator.apply_slash_equivariant
  exact rightQuotient_rightFactorOperator_slash_stable
    L A hA f hf k hW γ hstable hLcov
  exact hy

/-- The packaged canonical right factor is independent of every invertible constant change of
the selected solution basis. -/
theorem rightFactorOperator_changeBasis {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) :
    rightFactorOperator k (changeBasis A f) = rightFactorOperator k f := by
  apply congrArg (fun c ↦ SerreOperator.mk c)
  funext l z
  exact rightFactorCoeff_changeBasis A hA f hf k l z

/-- The canonical right-factor operator is coefficientwise basis-independent on an open
subdomain. -/
theorem rightFactorOperator_changeBasis_on {r : ℕ} (A : Matrix (Fin r) (Fin r) ℂ)
    (hA : A.det ≠ 0) (f : Fin r → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hf : ∀ i, MDiff[U] (f i)) (k : ℤ) :
    ∀ l z, z ∈ U →
      (rightFactorOperator k (changeBasis A f)).coeff l z =
        (rightFactorOperator k f).coeff l z := by
  intro l z hz
  exact rightFactorCoeff_changeBasis_on A hA f hU hf k l z hz

/-- Under global holomorphy, the explicitly constructed right quotient is unchanged by an
invertible constant change of the selected solution basis. -/
theorem SerreOperator.rightQuotient_rightFactorOperator_changeBasis {r d : ℕ}
    (L : SerreOperator (r + d)) (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.det ≠ 0)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (k : ℤ) :
    SerreOperator.rightQuotient L (rightFactorOperator k (changeBasis A f)) k =
      SerreOperator.rightQuotient L (rightFactorOperator k f) k := by
  rw [rightFactorOperator_changeBasis A hA f hf k]

/-- On an open subdomain, the explicitly constructed quotient is coefficientwise independent
of an invertible constant change of the selected solution basis. -/
theorem SerreOperator.rightQuotient_rightFactorOperator_changeBasis_on {r d : ℕ}
    (L : SerreOperator (r + d)) (A : Matrix (Fin r) (Fin r) ℂ) (hA : A.det ≠ 0)
    (f : Fin r → ℍ → ℂ) {U : Set ℍ} (hU : IsOpen U)
    (hf : ∀ i, MDiff[U] (f i)) (k : ℤ) :
    ∀ a z, z ∈ U →
      (SerreOperator.rightQuotient L (rightFactorOperator k (changeBasis A f)) k).coeff a z =
        (SerreOperator.rightQuotient L (rightFactorOperator k f) k).coeff a z := by
  apply SerreOperator.rightQuotient_coeff_eqOn_of_right_eqOn L _ _ k hU
  intro l z hz
  exact rightFactorOperator_changeBasis_on A hA f hU hf k l z hz

@[simp]
theorem rightFactorOperator_apply {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (y : ℍ → ℂ)
    (z : ℍ) : (rightFactorOperator k f).apply k y z = rightFactor k f y z := by
  rw [SerreOperator.apply, rightFactor_eq_sum]
  rfl

/-- A nowhere-zero terminal Wronskian makes the canonical right factor monic. -/
theorem rightFactorOperator_isMonic {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (hW : ∀ z, wronskian k f z ≠ 0) : (rightFactorOperator k f).IsMonic := by
  funext z
  exact rightFactorCoeff_last k f z (hW z)

/-- The canonical right factor is pointwise monic wherever its terminal Wronskian is nonzero. -/
theorem rightFactorOperator_isMonicOn {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hW : ∀ z ∈ U, wronskian k f z ≠ 0) :
    ∀ z, z ∈ U → (rightFactorOperator k f).coeff (Fin.last r) z = 1 := by
  intro z hz
  exact rightFactorCoeff_last k f z (hW z hz)

/-- Every coefficient of the canonical right factor is holomorphic on a regular open domain. -/
theorem rightFactorOperator_coeff_mdifferentiableOn {r : ℕ} (U : Set ℍ) (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hU : IsOpen U) (hf : ∀ i, MDiff[U] (f i))
    (hW : ∀ z ∈ U, wronskian k f z ≠ 0) :
    ∀ l, MDiff[U] ((rightFactorOperator k f).coeff l) := by
  intro l
  exact rightFactorCoeff_mdifferentiableOn k f hU hf hW l

/-- Every selected solution is annihilated by the canonical right factor. -/
@[simp]
theorem rightFactor_solution {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (i : Fin r) (z : ℍ) :
    rightFactor k f (f i) z = 0 := by
  rw [rightFactor, augmentedWronskian]
  have hdet : (augmentedWronskianMatrix k f (f i) z).det = 0 := by
    apply Matrix.det_zero_of_row_eq (Fin.castSucc_ne_last i)
    funext j
    simp [augmentedWronskianMatrix, wronskianMatrix, appendVariable]
  rw [hdet, zero_div]

/-- A constant linear combination of the selected solutions. -/
def solutionCombination {r : ℕ} (c : Fin r → ℂ) (f : Fin r → ℍ → ℂ) : ℍ → ℂ :=
  ∑ i, c i • f i

/-- Constant linear combinations preserve holomorphy on an open domain. -/
theorem solutionCombination_mdifferentiableOn {r : ℕ} {U : Set ℍ}
    (c : Fin r → ℂ) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff[U] (f i)) :
    MDiff[U] (solutionCombination c f) := by
  apply MDifferentiableOn.sum
  intro i hi
  exact (hf i).const_smul (c i)

/-- The initial Serre jet of a constant solution combination is the transpose Wronskian matrix
applied to its coefficient vector. -/
theorem jet_solutionCombination {r : ℕ} (U : Set ℍ) (hU : IsOpen U) (k : ℤ)
    (c : Fin r → ℂ) (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff[U] (f i))
    (z : ℍ) (hz : z ∈ U) :
    SerreOperator.jet r k (solutionCombination c f) z = (wronskianMatrix k f z)ᵀ *ᵥ c := by
  funext j
  rw [show SerreOperator.jet r k (solutionCombination c f) z j =
    serreIterate k j (∑ i, c i • f i) z by rfl]
  rw [serreIterate_sum_on_open Finset.univ k (fun i ↦ c i • f i) hU
    (fun i hi ↦ (hf i).const_smul (c i)) j hz]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    wronskianMatrix]
  apply Finset.sum_congr rfl
  intro i hi
  rw [serreIterate_smul_on_open k (c i) hU (hf i) j hz]
  simp [mul_comm]

/-- Every Serre operator acts linearly on constant combinations of holomorphic inputs. -/
theorem SerreOperator.apply_solutionCombination {s r : ℕ} (L : SerreOperator s)
    (U : Set ℍ) (hU : IsOpen U) (k : ℤ) (c : Fin r → ℂ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff[U] (f i)) (z : ℍ) (hz : z ∈ U) :
    L.apply k (solutionCombination c f) z = ∑ i, c i * L.apply k (f i) z := by
  rw [SerreOperator.apply]
  simp only [solutionCombination]
  have hs (j : Fin (s + 1)) :
      serreIterate k j (∑ i, c i • f i) z =
        ∑ i, c i * serreIterate k j (f i) z := by
    rw [serreIterate_sum_on_open Finset.univ k (fun i ↦ c i • f i) hU
      (fun i hi ↦ (hf i).const_smul (c i)) j hz]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro i hi
    rw [serreIterate_smul_on_open k (c i) hU (hf i) j hz]
    rfl
  simp_rw [hs]
  calc
    (∑ j, L.coeff j z * ∑ i, c i * serreIterate k j (f i) z) =
        ∑ j, ∑ i, c i * (L.coeff j z * serreIterate k j (f i) z) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = ∑ i, c i * L.apply k (f i) z := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i hi
      rw [SerreOperator.apply, Finset.mul_sum]

/-- Every constant linear combination of the selected solutions lies in the kernel of the
canonical right factor on the regular domain. -/
theorem rightFactorOperator_solutionCombination {r : ℕ} (U : Set ℍ) (hU : IsOpen U)
    (k : ℤ) (c : Fin r → ℂ) (f : Fin r → ℍ → ℂ)
    (hf : ∀ i, MDiff[U] (f i)) (z : ℍ) (hz : z ∈ U) :
    (rightFactorOperator k f).apply k (solutionCombination c f) z = 0 := by
  rw [SerreOperator.apply_solutionCombination _ U hU k c f hf z hz]
  apply Finset.sum_eq_zero
  intro i hi
  rw [rightFactorOperator_apply, rightFactor_solution, mul_zero]

/-- The order-zero right factor is the identity. -/
@[simp]
theorem rightFactor_zero (k : ℤ) (f : Fin 0 → ℍ → ℂ) (y : ℍ → ℂ) (z : ℍ) :
    rightFactor k f y z = y z := by
  simp [rightFactor, augmentedWronskian, augmentedWronskianMatrix, wronskian, wronskianMatrix,
    appendVariable]
  change appendVariable f y (0 : Fin 1) z = y z
  have hi : (0 : Fin 1) = Fin.last 0 := Subsingleton.elim _ _
  rw [hi]
  exact congrFun (appendVariable_last f y) z

/-- For one selected solution, the Wronskian construction is the usual first-order Darboux
factor. -/
theorem rightFactor_one (k : ℤ) (f : Fin 1 → ℍ → ℂ) (y : ℍ → ℂ) (z : ℍ)
    (hf : f 0 z ≠ 0) :
    rightFactor k f y z =
      serreIterate k 1 y z - serreIterate k 1 (f 0) z / f 0 z * y z := by
  rw [rightFactor, augmentedWronskian, Matrix.det_fin_two]
  rw [show (0 : Fin 2) = (0 : Fin 1).castSucc by rfl,
    show (1 : Fin 2) = Fin.last 1 by rfl]
  simp only [augmentedWronskianMatrix_castSucc, augmentedWronskianMatrix_last]
  have hw : wronskian k f z = f 0 z := by
    simp [wronskian, wronskianMatrix]
  rw [hw]
  simp only [Fin.val_castSucc, Fin.val_zero, Fin.val_last, serreIterate_zero]
  field_simp

/-- The order-one Wronskian factor agrees with the packaged first-order Darboux operator. -/
theorem rightFactor_one_eq_firstOrderFactor (k : ℤ) (f : Fin 1 → ℍ → ℂ)
    (y : ℍ → ℂ) (z : ℍ) (hf : f 0 z ≠ 0) :
    rightFactor k f y z = (SerreOperator.firstOrderFactor k (f 0)).apply k y z := by
  rw [rightFactor_one k f y z hf, SerreOperator.firstOrderFactor_apply]

/-- Pointwise nonvanishing of the terminal covariant Wronskian on a domain. -/
def WronskianNonzeroOn {r : ℕ} (U : Set ℍ) (k : ℤ) (f : Fin r → ℍ → ℂ) : Prop :=
  ∀ z ∈ U, wronskian k f z ≠ 0

/-- The first `j` members of an ordered solution family. -/
def solutionPrefix {r : ℕ} (f : Fin r → ℍ → ℂ) (j : Fin (r + 1)) : Fin j → ℍ → ℂ :=
  fun i ↦ f (Fin.castLE j.is_le i)

/-- Appending the next solution to a prefix gives the succeeding prefix, with the same order. -/
theorem appendVariable_prefix {r : ℕ} (f : Fin r → ℍ → ℂ) (j : Fin r) :
    appendVariable (solutionPrefix f j.castSucc) (f j) = solutionPrefix f j.succ := by
  funext i
  refine Fin.lastCases ?_ (fun i ↦ ?_) i
  · simp only [appendVariable_last, solutionPrefix]
    congr 1
  · simp [appendVariable, solutionPrefix]

/-- The transformed next flag solution `gⱼ = Rⱼ fⱼ₊₁`. -/
def flagSolution {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ) (j : Fin r) : ℍ → ℂ :=
  rightFactor k (solutionPrefix f j.castSucc) (f j)

/-- The transformed flag solution is exactly the quotient of consecutive covariant
Wronskians, including the empty-prefix case. -/
theorem flagSolution_eq_wronskian_div {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (j : Fin r) (z : ℍ) :
    flagSolution k f j z =
      wronskian k (solutionPrefix f j.succ) z /
        wronskian k (solutionPrefix f j.castSucc) z := by
  rw [flagSolution, rightFactor, augmentedWronskian, augmentedWronskianMatrix,
    appendVariable_prefix]
  rfl

/-- For a Γ-stable complete flag, the transformed solution at step `j` has weight `k + 2j`
and scalar character equal to the quotient of the determinants on two consecutive prefixes. -/
theorem flagSolution_slash_stable {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (j : Fin r) (γ : SL(2, ℤ))
    (A₀ : Matrix (Fin j) (Fin j) ℂ) (A₁ : Matrix (Fin j.succ) (Fin j.succ) ℂ)
    (hA₀ : A₀.det ≠ 0)
    (hstable₀ : ∀ i, solutionPrefix f j.castSucc i ∣[k] γ =
      changeBasis A₀ (solutionPrefix f j.castSucc) i)
    (hstable₁ : ∀ i, solutionPrefix f j.succ i ∣[k] γ =
      changeBasis A₁ (solutionPrefix f j.succ) i)
    (hW₀ : ∀ z, wronskian k (solutionPrefix f j.castSucc) z ≠ 0) :
    flagSolution k f j ∣[k + 2 * (j : ℤ)] γ =
      (A₁.det / A₀.det) • flagSolution k f j := by
  funext z
  rw [ModularForm.SL_slash_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [flagSolution_eq_wronskian_div, flagSolution_eq_wronskian_div]
  let Nγ := wronskian k (solutionPrefix f j.succ) (γ • z)
  let N := wronskian k (solutionPrefix f j.succ) z
  let Wγ := wronskian k (solutionPrefix f j.castSucc) (γ • z)
  let W := wronskian k (solutionPrefix f j.castSucc) z
  let a := denom γ z ^
    (-((j.succ : ℤ) * k + (j.succ : ℤ) * ((j.succ : ℤ) - 1)))
  let b := denom γ z ^ (-(k + 2 * (j : ℤ)))
  let c := denom γ z ^
    (-((j : ℤ) * k + (j : ℤ) * ((j : ℤ) - 1)))
  have hnum : a * Nγ = A₁.det * N := by
    apply wronskian_slash_stable_weight A₁ (solutionPrefix f j.succ)
    · intro i
      exact hf _
    · exact hstable₁
  have hden : c * Wγ = A₀.det * W := by
    apply wronskian_slash_stable_weight A₀ (solutionPrefix f j.castSucc)
    · intro i
      exact hf _
    · exact hstable₀
  have hc : c ≠ 0 := zpow_ne_zero _ (denom_ne_zero _ _)
  have hab : a = b * c := by
    dsimp only [a, b, c]
    rw [← zpow_add₀ (denom_ne_zero _ _)]
    congr 1
    have hj : (j.succ : ℤ) = (j : ℤ) + 1 := by
      change ((j : ℕ) + 1 : ℤ) = (j : ℤ) + 1
      rfl
    rw [hj]
    ring
  exact div_mul_eq_div_mul_div_of_scaled hc hA₀ (hW₀ z) hab hnum hden

/-- A transformed flag solution is holomorphic when the two consecutive solution families are
holomorphic and the preceding Wronskian is nowhere zero. -/
theorem flagSolution_mdifferentiable {r : ℕ} (k : ℤ) (f : Fin r → ℍ → ℂ)
    (hf : ∀ i, MDiff (f i)) (j : Fin r)
    (hW₀ : ∀ z, wronskian k (solutionPrefix f j.castSucc) z ≠ 0) :
    MDiff (flagSolution k f j) := by
  have hnum : MDiff (wronskian k (solutionPrefix f j.succ)) := by
    apply wronskian_mdifferentiable
    intro i
    exact hf _
  have hden : MDiff (wronskian k (solutionPrefix f j.castSucc)) := by
    apply wronskian_mdifferentiable
    intro i
    exact hf _
  have hquot := hnum.div hden hW₀
  convert hquot using 1
  funext z
  exact flagSolution_eq_wronskian_div k f j z

/-- Every coefficient in the first-order factor at a Γ-stable Crum-flag step has its expected
weight.  The determinant quotient is the scalar character of the transformed solution and
cancels from the logarithmic derivative. -/
theorem flagFirstOrderFactor_coeff_slash_stable {r : ℕ} (k : ℤ)
    (f : Fin r → ℍ → ℂ) (hf : ∀ i, MDiff (f i)) (j : Fin r) (γ : SL(2, ℤ))
    (A₀ : Matrix (Fin j) (Fin j) ℂ) (A₁ : Matrix (Fin j.succ) (Fin j.succ) ℂ)
    (hA₀ : A₀.det ≠ 0) (hA₁ : A₁.det ≠ 0)
    (hstable₀ : ∀ i, solutionPrefix f j.castSucc i ∣[k] γ =
      changeBasis A₀ (solutionPrefix f j.castSucc) i)
    (hstable₁ : ∀ i, solutionPrefix f j.succ i ∣[k] γ =
      changeBasis A₁ (solutionPrefix f j.succ) i)
    (hW₀ : ∀ z, wronskian k (solutionPrefix f j.castSucc) z ≠ 0) :
    ∀ l : Fin 2,
      (SerreOperator.firstOrderFactor (k + 2 * (j : ℤ)) (flagSolution k f j)).coeff l
          ∣[2 * (1 - (l : ℤ))] γ =
        (SerreOperator.firstOrderFactor
          (k + 2 * (j : ℤ)) (flagSolution k f j)).coeff l := by
  apply SerreOperator.firstOrderFactor_coeff_slash_of_character
  · exact flagSolution_mdifferentiable k f hf j hW₀
  · exact div_ne_zero hA₁ hA₀
  · exact flagSolution_slash_stable k f hf j γ A₀ A₁ hA₀ hstable₀ hstable₁ hW₀


end MultisolutionCrum

end

end TauCeti

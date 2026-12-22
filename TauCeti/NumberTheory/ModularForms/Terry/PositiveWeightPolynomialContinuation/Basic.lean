/-
Copyright (c) 2026 Joseph Tooby-Smith. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gu Jin Cheng
-/
module
public import TauCeti.NumberTheory.ModularForms.Terry.PositiveWeightPolynomialContinuation.Matrix
public import Mathlib.NumberTheory.ModularForms.Basic
public import Mathlib.NumberTheory.ModularForms.QExpansion
public import Mathlib.Algebra.Polynomial.Eval.Degree
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Algebra.Group.ForwardDiff
public import Mathlib.GroupTheory.Index
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Algebra.Polynomial.OfFn
public import TauCeti.Analysis.Calculus.IteratedDeriv.Wronskian
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold
import TauCeti.LinearAlgebra.Matrix.Triangular
import TauCeti.NumberTheory.Modular.ConjugateTranslation
import TauCeti.NumberTheory.ModularForms.Basic
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
/-!
# Polynomial continuation of positive-weight modular forms
This file constructs the degree-`k` polynomial continuation attached to a positive-weight
modular form.  Its matrix entries are the coefficients of
`(aX + b)^i (cX + d)^(k-i)`, with the convention matching Mathlib's left action on the upper
half-plane. Automorphy translates are the weight-zero slash translates `h ∣[0] γ`, and the scalar
differential equation is read in the complex coordinate through Mathlib's extension
`↑ₕf = f ∘ ofComplex`.
-/
open scoped Manifold Matrix MatrixGroups ModularForm Topology
noncomputable section
public section
namespace ModularForm.PositiveWeightPolynomialContinuation
open Complex Polynomial UpperHalfPlane
/-- The central sign of the degree-`k` continuation is `(-1)^k`. -/
theorem continuationMatrix_neg_one (k : ℕ) :
    continuationMatrix k (-1) = ((-1 : ℂ) ^ k) • 1 := by
  ext i j
  have hM : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (-1 : SL(2, ℤ)) :
      Matrix (Fin 2) (Fin 2) ℂ) = Matrix.scalar (Fin 2) (-1) := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp
  rw [continuationMatrix, hM, homogSubst_scalar _ ((natDegree_X_pow_le _).trans (Fin.is_le i)),
    coeff_C_mul_X_pow, Matrix.smul_apply, Matrix.one_apply]
  simp [Fin.ext_iff, eq_comm]
/-- The translation monodromy matrix is the coefficient matrix of the shifted monomials. -/
theorem continuationMatrix_T_zpow_apply (k : ℕ) (w : ℤ) (i j : Fin (k + 1)) :
    continuationMatrix k (ModularGroup.T ^ w) i j =
      ((X + C (w : ℂ)) ^ (i : ℕ)).coeff (j : ℕ) := by
  have hM : (Matrix.SpecialLinearGroup.map (Int.castRingHom ℂ) (ModularGroup.T ^ w) :
      Matrix (Fin 2) (Fin 2) ℂ) = !![1, (w : ℂ); 0, 1] := by
    ext a b
    simp only [Matrix.SpecialLinearGroup.map_apply_coe, Matrix.map_apply, ModularGroup.coe_T_zpow]
    fin_cases a <;> fin_cases b <;> simp
  rw [continuationMatrix, hM, homogSubst_eq_comp _ ((natDegree_X_pow_le _).trans (Fin.is_le i))]
  simp
/-- The nilpotent part of translation monodromy is strictly lower triangular. -/
theorem continuationMatrix_T_zpow_sub_one_isStrictlyLowerTriangular (k : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1).IsStrictlyLowerTriangular := by
  intro i j hij
  have hijNat : (i : ℕ) ≤ (j : ℕ) := by exact_mod_cast hij
  rw [Matrix.sub_apply, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  by_cases hEq : i = j
  · subst j
    simp
  · have hlt : (i : ℕ) < (j : ℕ) :=
      lt_of_le_of_ne hijNat (fun h ↦ hEq (Fin.ext h))
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp [hEq]
/-- The nilpotent part of the degree-`k` translation monodromy dies in power `k + 1`. -/
theorem continuationMatrix_T_zpow_sub_one_pow (k : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0 := by
  have hpow := Matrix.pow_card_eq_zero_of_apply_eq_zero_of_le
    (M := continuationMatrix k (ModularGroup.T ^ w) - 1) (b := OrderDual.toDual)
    fun i j h ↦ continuationMatrix_T_zpow_sub_one_isStrictlyLowerTriangular k w h
  rwa [Fintype.card_fin] at hpow
/-- In positive degree, the first subdiagonal entry records the translation width. -/
theorem continuationMatrix_T_zpow_sub_one_one_zero (k : ℕ) (hk : 0 < k) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1)
      ⟨1, Nat.succ_lt_succ hk⟩ 0 = (w : ℂ) := by
  rw [Matrix.sub_apply, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  simp
/-- Natural powers of translation monodromy multiply the signed width. -/
theorem continuationMatrix_T_zpow_pow (k n : ℕ) (w : ℤ) :
    continuationMatrix k (ModularGroup.T ^ w) ^ n =
      continuationMatrix k (ModularGroup.T ^ (w * (n : ℤ))) := by
  rw [zpow_mul, zpow_natCast, ← continuationMonoidHom_apply k ((ModularGroup.T ^ w) ^ n), map_pow,
    continuationMonoidHom_apply]
private theorem translation_binomial_term_apply_last_zero (k c : ℕ) (w : ℤ) :
    (continuationMatrix k (ModularGroup.T ^ w) ^ c * (-1) ^ (k - c) * (k.choose c))
        ⟨k, Nat.lt_succ_self k⟩ 0 =
      ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (((c : ℂ) * (w : ℂ)) ^ k) := by
  let M := continuationMatrix k (ModularGroup.T ^ w)
  have hMc : M ^ c = continuationMatrix k (ModularGroup.T ^ (w * (c : ℤ))) := by
    simpa [M] using continuationMatrix_T_zpow_pow k c w
  have hneg : (-1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) ^ (k - c) =
      ((-1 : ℂ) ^ (k - c)) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, map_pow, map_neg, map_one]
  have hnat : (k.choose c : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) =
      (k.choose c : ℂ) • 1 := by
    rw [← Algebra.algebraMap_eq_smul_one, map_natCast]
  have hscalar : M ^ c * (-1) ^ (k - c) * (k.choose c) =
      (((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) • M ^ c) := by
    rw [hneg, hnat, Matrix.mul_smul, Matrix.mul_one]
    rw [Matrix.mul_smul, Matrix.mul_one]
    simp only [smul_smul]
    congr 1
    ring
  rw [show continuationMatrix k (ModularGroup.T ^ w) = M from rfl, hscalar,
    Matrix.smul_apply, hMc, continuationMatrix_T_zpow_apply, coeff_X_add_C_pow]
  simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one,
    Int.cast_mul, Int.cast_natCast]
  ring
/-- The top-to-bottom entry of the `k`-th nilpotent power is `k! w^k`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_apply_last_zero (k : ℕ) (w : ℤ) :
    ((continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k)
      ⟨k, Nat.lt_succ_self k⟩ 0 = (k.factorial : ℂ) * (w : ℂ) ^ k := by
  let M := continuationMatrix k (ModularGroup.T ^ w)
  have hcomm : Commute M (-1) := (Commute.one_right M).neg_right
  change ((M - 1) ^ k) ⟨k, Nat.lt_succ_self k⟩ 0 = _
  rw [sub_eq_add_neg, hcomm.add_pow]
  simp only [Matrix.sum_apply]
  calc
    _ = ∑ c ∈ Finset.range (k + 1),
        ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (((c : ℂ) * (w : ℂ)) ^ k) := by
      apply Finset.sum_congr rfl
      intro c _hc
      simpa [M] using translation_binomial_term_apply_last_zero k c w
    _ = (k.factorial : ℂ) * (w : ℂ) ^ k := by
      have hfd := congrFun (fwdDiff_iter_eq_factorial (R := ℂ) (n := k)) 0
      rw [fwdDiff_iter_eq_sum_shift] at hfd
      have hfd' : ∑ c ∈ Finset.range (k + 1),
          ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (c : ℂ) ^ k =
            (k.factorial : ℂ) := by
        simpa [smul_eq_mul, mul_comm, mul_left_comm, mul_assoc] using hfd
      simp_rw [mul_pow]
      calc
        _ = (∑ c ∈ Finset.range (k + 1), ((-1 : ℂ) ^ (k - c) * (k.choose c : ℂ)) * (c : ℂ) ^ k) *
              (w : ℂ) ^ k := by
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro c _hc
          ring
        _ = _ := by rw [hfd']
/-- For nonzero width, the translation nilpotent has exact index `k + 1`. -/
theorem continuationMatrix_T_zpow_sub_one_pow_ne_zero (k : ℕ) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k ≠ 0 := by
  intro hzero
  have hentry := congrArg
    (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦
      M ⟨k, Nat.lt_succ_self k⟩ 0) hzero
  rw [continuationMatrix_T_zpow_sub_one_pow_apply_last_zero] at hentry
  have hfactorial : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
  have hwComplex : (w : ℂ) ≠ 0 := by exact_mod_cast hw
  exact (mul_ne_zero hfactorial (pow_ne_zero k hwComplex)) (by simpa using hentry)
/-- Exact nilpotent-block statement for nonzero-width translation monodromy. -/
theorem continuationMatrix_T_zpow_exact_nilpotent_index (k : ℕ) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0 ∧
      (continuationMatrix k (ModularGroup.T ^ w) - 1) ^ k ≠ 0 :=
  ⟨continuationMatrix_T_zpow_sub_one_pow k w, continuationMatrix_T_zpow_sub_one_pow_ne_zero k w hw⟩
/-- Every positive natural power of nonzero-width translation monodromy is nonidentity. -/
theorem continuationMatrix_T_zpow_pow_ne_one (k : ℕ) (hk : 0 < k) (w : ℤ)
    (hw : w ≠ 0) (n : ℕ) (hn : 0 < n) :
    continuationMatrix k (ModularGroup.T ^ w) ^ n ≠ 1 := by
  rw [continuationMatrix_T_zpow_pow]
  intro hOne
  have hEntry := congrArg
    (fun M : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ M ⟨1, Nat.succ_lt_succ hk⟩ 0) hOne
  rw [continuationMatrix_T_zpow_apply, coeff_X_add_C_pow] at hEntry
  have hwn : w * (n : ℤ) ≠ 0 := mul_ne_zero hw (Int.ofNat_ne_zero.mpr hn.ne')
  apply hwn
  exact_mod_cast (by simpa using hEntry)
/-- Cusp transport conjugates the actual translation monodromy matrix. -/
theorem continuationMatrix_conjugate_T_zpow (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) =
      continuationMatrix k g * continuationMatrix k (ModularGroup.T ^ w) *
        continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_mul, continuationMatrix_mul]
/-- Subtracting the identity commutes with cusp transport. -/
theorem continuationMatrix_conjugate_T_zpow_sub_one (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1 = continuationMatrix k g *
        (continuationMatrix k (ModularGroup.T ^ w) - 1) * continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_conjugate_T_zpow, mul_sub, sub_mul, mul_one,
    ← continuationRepresentation_apply k g, ← continuationRepresentation_inv_apply, Units.mul_inv]
/-- Cusp conjugation preserves the nilpotence bound `k + 1`. -/
theorem continuationMatrix_conjugate_T_zpow_sub_one_pow
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ (k + 1) = 0 := by
  rw [continuationMatrix_conjugate_T_zpow_sub_one, ← continuationRepresentation_apply k g,
    ← continuationRepresentation_inv_apply, Units.conj_pow, continuationMatrix_T_zpow_sub_one_pow,
    mul_zero, zero_mul]
/-- Cusp conjugation preserves the exact nilpotent index `k + 1`. -/
theorem continuationMatrix_conjugate_T_zpow_exact_nilpotent_index
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) (hw : w ≠ 0) :
    (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ (k + 1) = 0 ∧
      (continuationMatrix k (g * ModularGroup.T ^ w * g⁻¹) - 1) ^ k ≠ 0 := by
  refine ⟨continuationMatrix_conjugate_T_zpow_sub_one_pow k g w, fun hzero ↦ ?_⟩
  rw [continuationMatrix_conjugate_T_zpow_sub_one, ← continuationRepresentation_apply k g,
    ← continuationRepresentation_inv_apply, Units.conj_pow] at hzero
  exact continuationMatrix_T_zpow_sub_one_pow_ne_zero k w hw
    ((Units.mul_right_eq_zero _).mp ((Units.mul_left_eq_zero _).mp hzero))
/-- An irregular signed cusp contributes exactly the central sign `(-1)^k` to the conjugate
translation monodromy. -/
theorem continuationMatrix_neg_conjugate_T_zpow (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) = ((-1 : ℂ) ^ k) •
        (continuationMatrix k g * continuationMatrix k (ModularGroup.T ^ w) *
          continuationMatrix k g⁻¹) := by
  rw [continuationMatrix_mul, continuationMatrix_neg_one, continuationMatrix_conjugate_T_zpow]
  ext i j
  simp
/-- Squaring signed cusp monodromy removes the central sign and doubles the width. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sq (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) ^ 2 =
      continuationMatrix k (g * ModularGroup.T ^ (2 * w) * g⁻¹) := by
  rw [continuationMatrix_neg_conjugate_T_zpow, smul_pow, ← pow_mul, mul_comm k, pow_mul, neg_one_sq,
    one_pow, one_smul, ← continuationRepresentation_apply k g,
    ← continuationRepresentation_inv_apply, Units.conj_pow, continuationMatrix_T_zpow_pow,
    continuationMatrix_conjugate_T_zpow, continuationRepresentation_apply,
    continuationRepresentation_inv_apply, Nat.cast_ofNat, mul_comm w]
/-- Every signed cusp monodromy has unipotent square. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sq_sub_one_pow
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) ^ 2 - 1) ^
      (k + 1) = 0 := by
  rw [continuationMatrix_neg_conjugate_T_zpow_sq]
  exact continuationMatrix_conjugate_T_zpow_sub_one_pow k g (2 * w)
private theorem scalar_translation_eq_one_of_pow_sub_one_eq_zero
    (k : ℕ) (w : ℤ) (s : ℂ)
    (hzero : (s • continuationMatrix k (ModularGroup.T ^ w) - 1) ^ (k + 1) = 0) :
    s = 1 := by
  have htri : (s • continuationMatrix k (ModularGroup.T ^ w) - 1)ᵀ.IsUpperTriangular := by
    intro i j hij
    have h0 := continuationMatrix_T_zpow_sub_one_isStrictlyLowerTriangular k w
      (show OrderDual.toDual i ≤ OrderDual.toDual j from hij.le)
    have hne : (1 : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) j i = 0 := Matrix.one_apply_ne hij.ne
    simp only [Matrix.transpose_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, hne,
      sub_zero] at h0 ⊢
    rw [h0, mul_zero]
  have hentry := congrArg (fun N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ ↦ Nᵀ 0 0) hzero
  simp only [Matrix.transpose_pow, Matrix.pow_apply_diag_of_isUpperTriangular htri] at hentry
  simpa [continuationMatrix_T_zpow_apply, sub_eq_zero] using hentry
private theorem signedCuspMatrix_sub_one_eq_conjugate (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1 = continuationMatrix k g *
        (((-1 : ℂ) ^ k) • continuationMatrix k (ModularGroup.T ^ w) - 1) *
          continuationMatrix k g⁻¹ := by
  rw [continuationMatrix_neg_conjugate_T_zpow, mul_sub, sub_mul, mul_one, Matrix.mul_smul,
    Matrix.smul_mul, ← continuationRepresentation_apply k g,
    ← continuationRepresentation_inv_apply, Units.mul_inv]
/-- Signed cusp monodromy itself is unipotent precisely when its central sign is trivial. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_eq_zero_iff
    (k : ℕ) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^
        (k + 1) = 0 ↔
      (-1 : ℂ) ^ k = 1 := by
  rw [signedCuspMatrix_sub_one_eq_conjugate, ← continuationRepresentation_apply k g,
    ← continuationRepresentation_inv_apply, Units.conj_pow]
  refine ⟨fun hzero ↦ scalar_translation_eq_one_of_pow_sub_one_eq_zero k w _
    ((Units.mul_right_eq_zero _).mp ((Units.mul_left_eq_zero _).mp hzero)), fun hs ↦ ?_⟩
  rw [hs, one_smul, continuationMatrix_T_zpow_sub_one_pow, mul_zero, zero_mul]
/-- At odd weight an irregular signed cusp is genuinely non-unipotent, not merely a different
presentation of an unsigned cusp. -/
theorem continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_ne_zero_of_odd
    (k : ℕ) (hk : Odd k) (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix k (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^
        (k + 1) ≠ 0 := by
  intro hzero
  have hsign := (continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_eq_zero_iff k g w).mp hzero
  rw [hk.neg_one_pow] at hsign
  norm_num at hsign
/-- The degree-one model records the nontrivial irregular central sign explicitly. -/
theorem continuationMatrix_neg_conjugate_T_zpow_degree_one_not_unipotent
    (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix 1 (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^ 2 ≠ 0 := by
  simpa using continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_ne_zero_of_odd
    1 (by exact ⟨0, by omega⟩) g w
/-- The degree-twelve model, including the one attached to `Δ`, has unipotent signed cusp
monodromy. -/
theorem continuationMatrix_neg_conjugate_T_zpow_degree_twelve_unipotent
    (g : SL(2, ℤ)) (w : ℤ) :
    (continuationMatrix 12 (-1 * (g * ModularGroup.T ^ w * g⁻¹)) - 1) ^ 13 = 0 := by
  apply (continuationMatrix_neg_conjugate_T_zpow_sub_one_pow_eq_zero_iff 12 g w).mpr
  norm_num
/-- For the zero input every continuation component collapses, explaining the nonzero hypothesis
in the dimension and minimality theorems. -/
@[simp]
theorem continuationFunction_zero (i : ℕ) :
    continuationFunction (0 : ℍ → ℂ) i = 0 := by
  funext τ
  simp [continuationFunction]
/-- The native partial sums of the cusp `q`-expansion, evaluated back on the upper half-plane. -/
def qExpansionPartialSum {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (width : ℝ)
    (h : ModularForm Γ k) (N : ℕ) (τ : ℍ) : ℂ :=
  (qExpansionFormalMultilinearSeries width h).partialSum N
    (Function.Periodic.qParam width τ)
/-- The actual continuation component has the logarithmic Fourier expression
`τ^i ∑ₙ aₙ q_width(τ)^n`. -/
theorem hasSum_continuationFunction_qExpansion
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (i : ℕ) (τ : ℍ) :
    HasSum
      (fun n ↦ (τ : ℂ) ^ i * ((qExpansion width h).coeff n * Function.Periodic.qParam width τ ^ n))
      (continuationFunction h i τ) := by
  let : Fact (IsCusp OnePoint.infty Γ) :=
    ⟨Γ.isCusp_of_mem_strictPeriods hwidth hΓ⟩
  have hsum := ModularForm.hasSum_qExpansion (f := h) hwidth hΓ τ
  simpa [continuationFunction, mul_assoc] using hsum.mul_left ((τ : ℂ) ^ i)
/-- Native cusp Fourier partial sums converge locally normally on the upper half-plane. -/
theorem tendstoLocallyUniformly_qExpansionPartialSum
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) :
    TendstoLocallyUniformly (qExpansionPartialSum width h) h Filter.atTop := by
  let : Fact (IsCusp OnePoint.infty Γ) :=
    ⟨Γ.isCusp_of_mem_strictPeriods hwidth hΓ⟩
  have hsum : ∀ τ : ℍ, HasSum (fun n ↦ (qExpansion width h).coeff n •
        Function.Periodic.qParam width τ ^ n) (h τ) := by
    intro τ
    simpa [smul_eq_mul] using ModularForm.hasSum_qExpansion (f := h) hwidth hΓ τ
  have hfps : HasFPowerSeriesOnBall (cuspFunction width h)
      (qExpansionFormalMultilinearSeries width h) 0 1 :=
    UpperHalfPlane.hasFPowerSeries_cuspFunction (h := width) (f := h) hwidth
      (ModularFormClass.analyticAt_cuspFunction_zero h hwidth hΓ) hsum
  have hqmaps : Set.MapsTo (fun τ : ℍ ↦ Function.Periodic.qParam width τ) Set.univ
      (Metric.eball (0 : ℂ) 1) := by
    intro τ _hτ
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact Function.Periodic.norm_qParam_lt_one hwidth τ.im_pos
  have hcomp := hfps.tendstoLocallyUniformlyOn.comp
    (fun τ : ℍ ↦ Function.Periodic.qParam width τ) hqmaps
    (by fun_prop : ContinuousOn (fun τ : ℍ ↦ Function.Periodic.qParam width τ) Set.univ)
  have hcomp' := tendstoLocallyUniformlyOn_univ.mp hcomp
  have hcusp : ∀ τ : ℍ, ((fun y ↦ cuspFunction width h (0 + y)) ∘
        fun z : ℍ ↦ Function.Periodic.qParam width z) τ = h τ := by
    intro τ
    simpa [Function.comp_def] using
      (SlashInvariantFormClass.eq_cuspFunction (f := h) τ hΓ hwidth.ne')
  change TendstoLocallyUniformly
    (fun N (τ : ℍ) ↦ (qExpansionFormalMultilinearSeries width h).partialSum N
      (Function.Periodic.qParam width τ)) (fun τ : ℍ ↦ h τ) Filter.atTop
  exact hcomp'.congr_right hcusp
/-- Every logarithmic continuation component inherits local-normal convergence from the native
Fourier expansion. -/
theorem tendstoLocallyUniformly_continuationFunction_qExpansion
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (i : ℕ) :
    TendstoLocallyUniformly
      (fun N (τ : ℍ) ↦ (τ : ℂ) ^ i * qExpansionPartialSum width h N τ)
      (continuationFunction h i) Filter.atTop := by
  have hpoly := TauCeti.tendstoLocallyUniformly_const (ι := ℕ) (l := Filter.atTop)
    (fun τ : ℍ ↦ (τ : ℂ) ^ i)
  have hfourier := tendstoLocallyUniformly_qExpansionPartialSum k h width hwidth hΓ
  change TendstoLocallyUniformly
    ((fun _ : ℕ ↦ fun τ : ℍ ↦ (τ : ℂ) ^ i) * qExpansionPartialSum width h)
    ((fun τ : ℍ ↦ (τ : ℂ) ^ i) * fun τ ↦ h τ) Filter.atTop
  exact hpoly.mul₀ hfourier (by fun_prop) (ModularFormClass.continuous h)
/-- One logarithmic Fourier term, restricted to a compact set of upper-half-plane points. -/
@[expose] def continuationQExpansionTerm {Γ : Subgroup SL(2, ℤ)} {k : ℤ} (width : ℝ)
    (h : ModularForm Γ k) (i : ℕ) (K : Set ℍ) (n : ℕ) : C(K, ℂ) :=
  ⟨fun τ ↦ (τ.val : ℂ) ^ i * ((qExpansion width h).coeff n *
    Function.Periodic.qParam width τ.val ^ n), by fun_prop⟩
/-- The logarithmic Fourier series converges normally on every compact subset of the upper
half-plane: the sum of the termwise supremum norms is finite.
The empty compact set is included. -/
theorem summable_norm_continuationQExpansionTerm {Γ : Subgroup SL(2, ℤ)} {k : ℤ}
    (h : ModularForm Γ k) (width : ℝ) (hwidth : 0 < width)
    (hΓ : width ∈ Γ.strictPeriods) (i : ℕ) (K : Set ℍ) [CompactSpace K] :
    Summable (fun n ↦ ‖continuationQExpansionTerm width h i K n‖) := by
  let : Fact (IsCusp OnePoint.infty Γ) :=
    ⟨Γ.isCusp_of_mem_strictPeriods hwidth hΓ⟩
  let q : C(K, ℂ) := ⟨fun τ ↦ Function.Periodic.qParam width τ.val, by fun_prop⟩
  let poly : C(K, ℂ) := ⟨fun τ ↦ (τ.val : ℂ) ^ i, by fun_prop⟩
  let r : NNReal := ‖q‖₊
  have hq : ‖q‖ < 1 := (q.norm_lt_iff zero_lt_one).mpr fun τ ↦
    Function.Periodic.norm_qParam_lt_one hwidth τ.val.im_pos
  have hr : (r : ENNReal) < 1 := by exact_mod_cast hq
  have hp : 1 ≤ (qExpansionFormalMultilinearSeries width h).radius :=
    UpperHalfPlane.qExpansionFormalMultilinearSeries_radius h hwidth
      (SlashInvariantFormClass.periodic_comp_ofComplex h hΓ)
      (ModularFormClass.holo h) (ModularFormClass.bdd_at_infty h)
  have hs : Summable (fun n ↦ ‖(qExpansion width h).coeff n‖ * (r : ℝ) ^ n) := by
    simpa only [UpperHalfPlane.qExpansionFormalMultilinearSeries_apply_norm] using
      (qExpansionFormalMultilinearSeries width h).summable_norm_mul_pow (hr.trans_le hp)
  refine Summable.of_nonneg_of_le (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
    (hs.mul_left ‖poly‖)
  apply (ContinuousMap.norm_le _ (by positivity)).mpr
  intro τ
  change ‖(τ.val : ℂ) ^ i * ((qExpansion width h).coeff n * q τ ^ n)‖ ≤
    ‖poly‖ * (‖(qExpansion width h).coeff n‖ * (r : ℝ) ^ n)
  simp only [norm_mul, norm_pow]
  gcongr
  · simpa only [poly, ContinuousMap.coe_mk, norm_pow] using poly.norm_coe_le_norm τ
  · exact q.norm_coe_le_norm τ
/-- Evaluation of the polynomial with a prescribed finite coefficient vector. -/
private theorem eval_ofFn (k : ℕ) (c : Fin (k + 1) → ℂ) (z : ℂ) :
    (ofFn (k + 1) c).eval z = ∑ i : Fin (k + 1), c i * z ^ (i : ℕ) := by
  simp [ofFn_eq_sum_monomial, eval_finsetSum, eval_monomial]
/-- The functions `τ^i h(τ)`, for `0 ≤ i ≤ k`, are complex-linearly independent whenever
`h` is a nonzero modular form. -/
theorem linearIndependent_continuationFunction {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (hh : h ≠ 0) :
    LinearIndependent ℂ (fun i : Fin (k + 1) ↦ continuationFunction h i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  let p := ofFn (k + 1) c
  have hprod : (fun τ : ℍ ↦ p.eval (τ : ℂ)) * (h : ℍ → ℂ) = 0 := by
    funext τ
    have hτ := congrFun hc τ
    change p.eval (τ : ℂ) * h τ = 0
    dsimp only [p]
    rw [eval_ofFn, Finset.sum_mul]
    have hτ' : ∑ i, c i * continuationFunction h i τ = 0 := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using hτ
    simpa only [continuationFunction, mul_assoc] using hτ'
  have hpeval : MDiff (fun τ : ℍ ↦ p.eval (τ : ℂ)) := by
    simpa [Function.comp_def] using
      p.differentiable.mdifferentiable.comp UpperHalfPlane.mdifferentiable_coe
  have hzero := (UpperHalfPlane.mul_eq_zero_iff hpeval (ModularFormClass.holo h)).mp hprod
  have hp : ∀ τ : ℍ, p.eval (τ : ℂ) = 0 := by
    rcases hzero with hp | hhzero
    · exact fun τ ↦ congrFun hp τ
    · exact (hh (DFunLike.ext _ _ fun τ ↦ congrFun hhzero τ)).elim
  have hpoly : p = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine (infinite_of_mem_nhds Complex.I
      (isOpen_upperHalfPlaneSet.mem_nhds (by simp))).mono fun z hz ↦ ?_
    exact hp ⟨z, hz⟩
  exact congrFun (injective_ofFn (k + 1) (hpoly.trans (ofFn_zero (k + 1)).symm)) i
/-- Coefficients of the affine powers used in the parabolic Vandermonde argument. -/
theorem coeff_C_mul_X_add_one_pow (v : ℂ) (k j : ℕ) :
    ((C v * X + 1) ^ k).coeff j = (k.choose j : ℂ) * v ^ j := by
  rw [show (C v * X + 1) ^ k = ((X + 1) ^ k).comp (C v * X) by simp]
  rw [comp_C_mul_X_coeff, coeff_X_add_one_pow]
/-- The coefficient matrix of `(1 + a(r+1)X)^k`, indexed by `0 ≤ r ≤ k`. -/
def affinePowerCoefficientMatrix (k : ℕ) (a : ℂ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ := fun r j ↦ ((C (a * ((r : ℕ) + 1)) * X + 1) ^ k).coeff j
/-- The affine-power coefficient matrix is a Vandermonde matrix followed by the diagonal
matrix of binomial coefficients. -/
theorem affinePowerCoefficientMatrix_eq (k : ℕ) (a : ℂ) :
    affinePowerCoefficientMatrix k a =
      Matrix.vandermonde (fun r : Fin (k + 1) ↦ a * ((r : ℕ) + 1)) *
        Matrix.diagonal (fun j : Fin (k + 1) ↦ (k.choose (j : ℕ) : ℂ)) := by
  ext r j
  change ((C (a * ((r : ℕ) + 1)) * X + 1) ^ k).coeff j = _
  rw [coeff_C_mul_X_add_one_pow]
  simp [Matrix.vandermonde, mul_comm]
/-- For nonzero spacing, the explicit affine-power coefficient matrix is nonsingular. -/
theorem det_affinePowerCoefficientMatrix_ne_zero (k : ℕ) {a : ℂ} (ha : a ≠ 0) :
    (affinePowerCoefficientMatrix k a).det ≠ 0 := by
  rw [affinePowerCoefficientMatrix_eq, Matrix.det_mul, Matrix.det_diagonal]
  apply mul_ne_zero
  · rw [Matrix.det_vandermonde_ne_zero_iff]
    intro r s hrs
    have hrs₀ : a * ((((r : ℕ) + 1 : ℕ) : ℂ)) =
        a * ((((s : ℕ) + 1 : ℕ) : ℂ)) := by
      simpa [Nat.cast_add, Nat.cast_one] using hrs
    have hrs' : (((r : ℕ) + 1 : ℕ) : ℂ) = ((s : ℕ) + 1 : ℕ) := mul_left_cancel₀ ha hrs₀
    have hrsNat : (r : ℕ) + 1 = (s : ℕ) + 1 := by
      exact_mod_cast hrs'
    apply Fin.ext
    exact Nat.add_right_cancel hrsNat
  · rw [Finset.prod_ne_zero_iff]
    intro j _hj
    exact_mod_cast Nat.choose_ne_zero (Nat.lt_succ_iff.mp j.isLt)
/-- The concrete `(k + 1)`-dimensional candidate continuation space generated by `τⁱ h(τ)`. -/
def continuationSpace (k : ℕ) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i)
/-- The span of the weight-zero slash translates `τ ↦ h (γ • τ)` by elements of `Γ`. -/
def automorphyTranslateSpace (Γ : Subgroup SL(2, ℤ)) (h : ℍ → ℂ) : Submodule ℂ (ℍ → ℂ) :=
  Submodule.span ℂ (Set.range fun γ : Γ ↦ h ∣[(0 : ℤ)] (γ : SL(2, ℤ)))
/-- A modular form's polynomial components transform by the coefficient matrix. -/
theorem continuationFunction_transform {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) {γ : SL(2, ℤ)} (hγ : γ ∈ Γ)
    (i : Fin (k + 1)) (τ : ℍ) :
    continuationFunction h i (γ • τ) = ∑ j : Fin (k + 1),
        continuationMatrix k γ i j * continuationFunction h j τ := by
  rw [continuationFunction, SlashInvariantForm.slash_action_eqn_SL'' h hγ τ, zpow_natCast]
  simp_rw [continuationFunction, ← mul_assoc]
  rw [← Finset.sum_mul, ← powerVector_transform]
  rfl
/-- Every actual `Γ`-automorphy translate is a degree-at-most-`k` polynomial multiple of
`h`, so its span is contained in the concrete polynomial continuation space. -/
theorem automorphyTranslateSpace_le_continuationSpace {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) :
    automorphyTranslateSpace Γ h ≤ continuationSpace k h := by
  rw [automorphyTranslateSpace, Submodule.span_le]
  rintro f ⟨γ, rfl⟩
  change (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ : SL(2, ℤ)) ∈ continuationSpace k h
  have hf : (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ : SL(2, ℤ)) = ∑ j : Fin (k + 1),
      continuationMatrix k γ 0 j • continuationFunction h j := by
    funext τ
    simpa [TauCeti.ModularForm.SL_slash_zero, continuationFunction] using
      continuationFunction_transform k h γ.property (0 : Fin (k + 1)) τ
  rw [hf]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
private theorem exists_linearIndependent_automorphyTranslate {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (k : ℕ) (h : ModularForm Γ (k : ℤ)) (hh : h ≠ 0) :
    ∃ γ : Fin (k + 1) → Γ,
      LinearIndependent ℂ (fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ))) := by
  let P := ModularGroup.S * ModularGroup.T * ModularGroup.S⁻¹
  obtain ⟨n, hn, -, hnΓ⟩ := Γ.exists_pow_mem_of_index_ne_zero Γ.index_ne_zero P
  let γ : Fin (k + 1) → Γ := fun r ↦
    ⟨(P ^ n) ^ ((r : ℕ) + 1), Subgroup.pow_mem _ hnΓ ((r : ℕ) + 1)⟩
  refine ⟨γ, ?_⟩
  let t : Fin (k + 1) → ℍ → ℂ := fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ))
  let a : ℂ := -(n : ℂ)
  let A := affinePowerCoefficientMatrix k a
  let L : (Fin (k + 1) → ℂ) →ₗ[ℂ] (ℍ → ℂ) :=
    Fintype.linearCombination ℂ (fun j : Fin (k + 1) ↦ continuationFunction h j)
  have ha : a ≠ 0 := by
    have hn₀ : (n : ℂ) ≠ 0 := by
      exact_mod_cast hn.ne'
    simpa [a] using neg_ne_zero.mpr hn₀
  have hA : A.det ≠ 0 := by
    simpa [A] using det_affinePowerCoefficientMatrix_ne_zero k ha
  have hγ (r : Fin (k + 1)) :
      ((γ r : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
        !![1, 0; -(n * ((r : ℕ) + 1) : ℤ), 1] := by
    change ((((P ^ n) ^ ((r : ℕ) + 1) : SL(2, ℤ))) : Matrix (Fin 2) (Fin 2) ℤ) = _
    rw [← pow_mul, conj_pow, ← zpow_natCast ModularGroup.T, ModularGroup.S.coe_conj_T_zpow]
    simp [ModularGroup.coe_S]
  have hcoeff (r j : Fin (k + 1)) :
      continuationMatrix k (γ r) 0 j = A r j := by
    rw [continuationMatrix_apply]
    simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_zero]
    rw [show ((γ r : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![1, 0; -(n * ((r : ℕ) + 1) : ℤ), 1] from hγ r]
    simp [A, affinePowerCoefficientMatrix, a]
  have ht (r : Fin (k + 1)) : t r = L (A.row r) := by
    funext τ
    have htr := continuationFunction_transform k h (γ r).property (0 : Fin (k + 1)) τ
    simp only [continuationFunction] at htr
    rw [Fintype.linearCombination_apply]
    simpa [t, TauCeti.ModularForm.SL_slash_zero, L, hcoeff, continuationFunction, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] using htr
  have hF := linearIndependent_continuationFunction k h hh
  have hL : Function.Injective L := by
    simpa [L] using hF.fintypeLinearCombination_injective
  have htLI : LinearIndependent ℂ t := by
    have hrows := Matrix.linearIndependent_rows_of_det_ne_zero hA
    have hmapped := hrows.map' L (LinearMap.ker_eq_bot.mpr hL)
    rw [show t = L ∘ A.row by funext r; exact ht r]
    exact hmapped
  exact htLI
/-- Actual automorphy translates span exactly the concrete continuation space. -/
theorem automorphyTranslateSpace_eq_continuationSpace {Γ : Subgroup SL(2, ℤ)}
    [Γ.FiniteIndex] (k : ℕ) (h : ModularForm Γ (k : ℤ)) :
    automorphyTranslateSpace Γ h = continuationSpace k h := by
  by_cases hh : h = 0
  · subst h; apply le_antisymm (automorphyTranslateSpace_le_continuationSpace k 0)
    rw [continuationSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩; change continuationFunction (0 : ℍ → ℂ) i ∈ _
    rw [continuationFunction_zero]
    exact Submodule.zero_mem _
  obtain ⟨γ, hγ⟩ := exists_linearIndependent_automorphyTranslate k h hh
  let t : Fin (k + 1) → ℍ → ℂ := fun r ↦ (h : ℍ → ℂ) ∣[(0 : ℤ)] (γ r : SL(2, ℤ))
  have htLI : LinearIndependent ℂ t := by simpa [t] using hγ
  let W := Submodule.span ℂ (Set.range t)
  have hW_le_translate : W ≤ automorphyTranslateSpace Γ h := by
    dsimp only [W]; rw [Submodule.span_le]
    rintro _ ⟨r, rfl⟩; exact Submodule.subset_span ⟨γ r, rfl⟩
  have hW_le : W ≤ continuationSpace k h := hW_le_translate.trans
    (automorphyTranslateSpace_le_continuationSpace k h)
  have hfinW : Module.finrank ℂ W = k + 1 := by
    simpa [W] using finrank_span_eq_card htLI
  have hF := linearIndependent_continuationFunction k h hh
  have hfinContinuation : Module.finrank ℂ (continuationSpace k h) = k + 1 := by
    change Module.finrank ℂ (Submodule.span ℂ
      (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i)) = k + 1
    simpa only [Fintype.card_fin] using finrank_span_eq_card hF
  let : FiniteDimensional ℂ (continuationSpace k h) := by
    change FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun i : Fin (k + 1) ↦ continuationFunction h i))
    exact FiniteDimensional.span_of_finite ℂ (Set.finite_range _)
  have hW_eq : W = continuationSpace k h :=
    Submodule.eq_of_le_of_finrank_eq hW_le (hfinW.trans hfinContinuation.symm)
  apply le_antisymm (automorphyTranslateSpace_le_continuationSpace k h)
  rw [← hW_eq]; exact hW_le_translate
/-- The monic order-`k + 1` ordinary differential operator attached to a weight-`k` form:
`y ↦ h · D^(k+1)(y / h)`. -/
def positiveWeightOperator (k : ℕ) (h y : ℍ → ℂ) (z : ℂ) : ℂ :=
  (↑ₕh) z * iteratedDeriv (k + 1)
    (fun w ↦ (↑ₕy) w / (↑ₕh) w) z
/-- The explicit coefficient of the `r`-th derivative in `h · D^n(y / h)`. -/
def positiveWeightOperatorCoefficient (n r : ℕ) (h : ℍ → ℂ) (z : ℂ) : ℂ :=
  (↑ₕh) z * (n.choose r : ℂ) * iteratedDeriv (n - r) (fun w ↦ ((↑ₕh) w)⁻¹) z
/-- The operator coefficients are the ordinary Leibniz coefficients of the reciprocal of `h`. -/
theorem positiveWeightOperator_eq_sum (k : ℕ) (h y : ℍ → ℂ) (z : ℂ)
    (hy : ContDiffAt ℂ (k + 1) (↑ₕy) z)
    (hh : ContDiffAt ℂ (k + 1) (fun w ↦ ((↑ₕh) w)⁻¹) z) :
    positiveWeightOperator k h y z =
      ∑ r ∈ Finset.range (k + 2), positiveWeightOperatorCoefficient (k + 1) r h z *
        iteratedDeriv r (↑ₕy) z := by
  have hdiv : (fun w ↦ (↑ₕy) w / (↑ₕh) w) =
      (↑ₕy) * fun w ↦ ((↑ₕh) w)⁻¹ := by
    funext w
    simp [div_eq_mul_inv]
  rw [positiveWeightOperator, hdiv, iteratedDeriv_mul hy hh, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _hr
  simp only [positiveWeightOperatorCoefficient]
  ring
/-- On the nonvanishing locus of `h`, the highest-derivative coefficient is one. -/
theorem positiveWeightOperatorCoefficient_self (n : ℕ) (h : ℍ → ℂ) (z : ℂ)
    (hh : (↑ₕh) z ≠ 0) :
    positiveWeightOperatorCoefficient n n h z = 1 := by
  have hh' : h (ofComplex z) ≠ 0 := hh
  simp [positiveWeightOperatorCoefficient, hh']
/-- The coefficients of the positive-weight operator are meromorphic on the upper half-plane. -/
theorem meromorphicOn_positiveWeightOperatorCoefficient {Γ : Subgroup SL(2, ℤ)} (w n r : ℕ)
    (h : ModularForm Γ (w : ℤ)) :
    MeromorphicOn (positiveWeightOperatorCoefficient n r h) upperHalfPlaneSet := by
  have ha : AnalyticOnNhd ℂ (↑ₕh) upperHalfPlaneSet := fun _ hz ↦
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo h) hz
  change MeromorphicOn (fun z ↦ (↑ₕh) z * (n.choose r : ℂ) *
    iteratedDeriv (n - r) (fun w ↦ ((↑ₕh) w)⁻¹) z) upperHalfPlaneSet
  rw [iteratedDeriv_eq_iterate]
  generalize (↑ₕh) = H at ha ⊢
  fun_prop
/-- At ordinary points, every coefficient of the positive-weight operator is holomorphic. -/
theorem analyticOnNhd_positiveWeightOperatorCoefficient {Γ : Subgroup SL(2, ℤ)} (w n r : ℕ)
    (h : ModularForm Γ (w : ℤ)) : AnalyticOnNhd ℂ (positiveWeightOperatorCoefficient n r h)
      (upperHalfPlaneSet ∩ {z | (↑ₕh) z ≠ 0}) := by
  have ha : AnalyticOnNhd ℂ (↑ₕh) upperHalfPlaneSet := fun _ hz ↦
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo h) hz
  have ha' := ha.mono (Set.inter_subset_left :
    upperHalfPlaneSet ∩ {z | (↑ₕh) z ≠ 0} ⊆ upperHalfPlaneSet)
  have hi : AnalyticOnNhd ℂ (fun z ↦ ((↑ₕh) z)⁻¹)
      (upperHalfPlaneSet ∩ {z | (↑ₕh) z ≠ 0}) := ha'.inv fun z hz ↦ hz.2
  change AnalyticOnNhd ℂ (fun z ↦ (↑ₕh) z * (n.choose r : ℂ) *
    iteratedDeriv (n - r) (fun w ↦ ((↑ₕh) w)⁻¹) z)
      (upperHalfPlaneSet ∩ {z | (↑ₕh) z ≠ 0})
  rw [iteratedDeriv_eq_iterate]
  generalize (↑ₕh) = H at ha' hi ⊢
  fun_prop
/-- Every actual component `τⁱh(τ)` is annihilated by the order-`k + 1` operator wherever
`h` does not vanish. -/
theorem positiveWeightOperator_continuationFunction {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (i : Fin (k + 1)) (τ : ℍ) (hh : h τ ≠ 0) :
    positiveWeightOperator k h (continuationFunction h i) (τ : ℂ) = 0 := by
  have hdiff : DifferentiableAt ℂ (↑ₕh) (τ : ℂ) :=
    (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo h)
      τ.im_pos).differentiableAt
  have hh' : (↑ₕh) (τ : ℂ) ≠ 0 := by
    simpa [ofComplex_apply] using hh
  have hne : ∀ᶠ z in 𝓝 (τ : ℂ), (↑ₕh) z ≠ 0 := hdiff.continuousAt.eventually_ne hh'
  have hquot :
      (fun z ↦ (↑ₕ(continuationFunction h i)) z / (↑ₕh) z) =ᶠ[𝓝 (τ : ℂ)]
        fun z ↦ z ^ (i : ℕ) := by
    filter_upwards [hne, isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz him
    have hz' : h ⟨z, him⟩ ≠ 0 := by
      simpa [ofComplex_apply_of_im_pos him] using hz
    simp [continuationFunction, ofComplex_apply_of_im_pos him, hz']
  rw [positiveWeightOperator, hquot.iteratedDeriv_eq (k + 1)]
  have hfactorial : (i : ℕ).descFactorial (k + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr i.isLt
  rw [iteratedDeriv_pow, hfactorial]
  simp
/-- The Wronskian of the monomials `1, z, ..., zᵏ` is the product of the factorials. -/
private theorem derivWronskian_pow (k : ℕ) (z : ℂ) :
    TauCeti.derivWronskian (fun i : Fin (k + 1) ↦ fun w : ℂ ↦ w ^ (i : ℕ)) z =
      ∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ) := by
  have htri : (Matrix.of fun i j : Fin (k + 1) ↦
      iteratedDeriv j (fun w : ℂ ↦ w ^ (i : ℕ)) z).IsLowerTriangular := by
    intro i j hij
    have hijNat : (i : ℕ) < (j : ℕ) := by exact_mod_cast hij
    simp [iteratedDeriv_pow, Nat.descFactorial_eq_zero_iff_lt.mpr hijNat]
  rw [TauCeti.derivWronskian_apply, Matrix.det_of_isLowerTriangular _ htri]
  simp [iteratedDeriv_pow, Nat.descFactorial_self]
/-- The Wronskian of the actual components `h, τh, ..., τᵏh`, read in the complex coordinate,
is `(∏ i!, i = 0..k) h^(k+1)` on the whole upper half-plane. -/
theorem derivWronskian_continuationFunction {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (τ : ℍ) :
    TauCeti.derivWronskian (fun i : Fin (k + 1) ↦ ↑ₕ(continuationFunction h i)) τ =
      (∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ)) * h τ ^ (k + 1) := by
  have hgerm (i : Fin (k + 1)) : (↑ₕ(continuationFunction h i)) =ᶠ[𝓝 (τ : ℂ)]
      (fun w : ℂ ↦ w ^ (i : ℕ)) * (↑ₕh) := by
    filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds τ.im_pos] with z hz
    simp [continuationFunction, ofComplex_apply_of_im_pos hz]
  rw [TauCeti.derivWronskian_eq_of_eventuallyEq hgerm,
    TauCeti.derivWronskian_mul_right (f := fun i : Fin (k + 1) ↦ fun w : ℂ ↦ w ^ (i : ℕ))
      (fun i ↦ by fun_prop)
      (TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex (ModularFormClass.holo h)
        τ.im_pos).contDiffAt,
    derivWronskian_pow, comp_ofComplex]
/-- The Wronskian of the actual components vanishes exactly at the zeros of `h`. -/
theorem derivWronskian_continuationFunction_eq_zero_iff {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (τ : ℍ) :
    TauCeti.derivWronskian (fun i : Fin (k + 1) ↦ ↑ₕ(continuationFunction h i)) τ = 0 ↔
      h τ = 0 := by
  rw [derivWronskian_continuationFunction]
  have hfactorial : (∏ i : Fin (k + 1), ((i : ℕ).factorial : ℂ)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr fun i _hi ↦ by exact_mod_cast Nat.factorial_ne_zero (i : ℕ)
  simp [hfactorial]
/-- A pointwise scalar differential expression with derivatives of order at most `k`. -/
def pointwiseDifferentialExpression (k : ℕ) (a : Fin (k + 1) → ℂ) (y : ℂ → ℂ)
    (z : ℂ) : ℂ := ∑ r : Fin (k + 1), a r * iteratedDeriv (r : ℕ) y z
/-- Away from the zeros of `h`, no nonzero scalar differential expression of order at most
`k` annihilates all `k + 1` continuation components.  Thus the order-`k + 1` ordinary
operator constructed above is minimal. -/
theorem pointwiseDifferentialExpression_coefficients_eq_zero
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ) (h : ModularForm Γ (k : ℤ)) (τ : ℍ)
    (a : Fin (k + 1) → ℂ) (hτ : h τ ≠ 0)
    (ha : ∀ i : Fin (k + 1), pointwiseDifferentialExpression k a
      (↑ₕ(continuationFunction h i)) (τ : ℂ) = 0) :
    a = 0 := by
  have hdet := (derivWronskian_continuationFunction_eq_zero_iff k h τ).not.mpr hτ
  rw [TauCeti.derivWronskian_apply] at hdet
  apply Matrix.eq_zero_of_mulVec_eq_zero hdet
  funext i
  simpa [Matrix.mulVec, dotProduct, pointwiseDifferentialExpression, mul_comm] using ha i
private theorem exists_eq_sum_pow_of_iteratedDeriv_eq_zero (k : ℕ) {s : Set ℂ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (f : ℂ → ℂ) (hf : ContDiffOn ℂ ⊤ f s)
    (hzero : s.EqOn (iteratedDeriv (k + 1) f) 0) :
    ∃ a : Fin (k + 1) → ℂ, s.EqOn f (fun z ↦ ∑ i, a i * z ^ (i : ℕ)) := by
  induction k generalizing f with
  | zero =>
      obtain ⟨c, hc⟩ := hs.exists_is_const_of_deriv_eq_zero hsc
        (hf.differentiableOn (by simp)) (by simpa [iteratedDeriv_one] using hzero)
      exact ⟨fun _ ↦ c, fun z hz ↦ by simpa using hc z hz⟩
  | succ k ih =>
      have hdf : ContDiffOn ℂ ⊤ (deriv f) s := hf.deriv_of_isOpen hs (by simp)
      obtain ⟨b, hb⟩ := ih (deriv f) hdf (by simpa only [← iteratedDeriv_succ'] using hzero)
      let g : ℂ → ℂ := fun z ↦ ∑ i : Fin (k + 1), b i / ((i : ℕ) + 1 : ℂ) * z ^ ((i : ℕ) + 1)
      have hg : DifferentiableOn ℂ g s := by fun_prop
      have hdg : s.EqOn (deriv f) (deriv g) := by
        intro z hz
        rw [hb hz]
        exact (show HasDerivAt g (∑ i, b i * z ^ (i : ℕ)) z by
          dsimp only [g]
          apply HasDerivAt.fun_sum; intro i _hi
          convert (hasDerivAt_pow ((i : ℕ) + 1) z).const_mul
            (b i / ((i : ℕ) + 1 : ℂ)) using 1
          field_simp; rw [Nat.add_sub_cancel]; push_cast; ring).deriv.symm
      obtain ⟨c, hc⟩ := hs.exists_eq_add_of_deriv_eq hsc
        (hf.differentiableOn (by simp)) hg hdg
      refine ⟨Fin.cons c (fun i ↦ b i / ((i : ℕ) + 1 : ℂ)), fun z hz ↦ ?_⟩
      rw [hc hz]; simp [g, Fin.sum_univ_succ]; ring
/-- On every connected ordinary coordinate neighborhood, every actual complex-differentiable
solution of the positive-weight equation is uniquely a linear combination of the continuation
components. -/
theorem existsUnique_continuationCombination_of_isSolution
    {Γ : Subgroup SL(2, ℤ)} (k : ℕ) (h : ModularForm Γ (k : ℤ)) {s : Set ℂ}
    (hs : IsOpen s) (hsc : IsPreconnected s) (hsne : s.Nonempty)
    (hupper : s ⊆ upperHalfPlaneSet) (hh : ∀ z ∈ s, (↑ₕh) z ≠ 0) (y : ℍ → ℂ)
    (hy : DifferentiableOn ℂ (fun z ↦ (↑ₕy) z / (↑ₕh) z) s)
    (hLy : ∀ z ∈ s, positiveWeightOperator k h y z = 0) :
    ∃! a : Fin (k + 1) → ℂ, s.EqOn (↑ₕy)
      (fun z ↦ ∑ i, a i * (↑ₕ(continuationFunction h i)) z) := by
  let q : ℂ → ℂ := fun z ↦ (↑ₕy) z / (↑ₕh) z
  have hqzero : s.EqOn (iteratedDeriv (k + 1) q) 0 := by
    intro z hz; exact (mul_eq_zero.mp (hLy z hz)).resolve_left (hh z hz)
  obtain ⟨a, ha⟩ := exists_eq_sum_pow_of_iteratedDeriv_eq_zero k hs hsc q
    (hy.contDiffOn hs) hqzero
  have haY : s.EqOn (↑ₕy)
      (fun z ↦ ∑ i, a i * (↑ₕ(continuationFunction h i)) z) := by
    intro z hz
    have hzupper := hupper hz
    calc
      (↑ₕy) z = (↑ₕh) z * q z := by
        simp only [q]
        exact (mul_div_cancel₀ _ (hh z hz)).symm
      _ = (↑ₕh) z * ∑ i, a i * z ^ (i : ℕ) := by rw [ha hz]
      _ = ∑ i, a i * (↑ₕ(continuationFunction h i)) z := by
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _hi
        simp [continuationFunction, ofComplex_apply_of_im_pos hzupper]
        ring
  refine ⟨a, haY, ?_⟩
  intro b hb
  obtain ⟨z₀, hz₀⟩ := hsne
  have heval (z : ℂ) (hz : z ∈ s) :
      (ofFn (k + 1) a).eval z = (ofFn (k + 1) b).eval z := by
    rw [eval_ofFn, eval_ofFn]
    apply mul_right_cancel₀ (hh z hz)
    simpa [continuationFunction, ofComplex_apply_of_im_pos (hupper hz),
      Finset.sum_mul, mul_assoc] using (haY hz).symm.trans (hb hz)
  exact (injective_ofFn (k + 1) (Polynomial.eq_of_infinite_eval_eq _ _ <|
    (infinite_of_mem_nhds z₀ (hs.mem_nhds hz₀)).mono fun z hz ↦ heval z hz)).symm
/-- A zero of a nonzero modular form is an apparent singularity of the meromorphic scalar
 equation. The holomorphic continuation family extends across the zero; an actual punctured
 coordinate ball is ordinary, and the family is a complete basis on its connected open subsets. -/
theorem zero_is_apparentSingularity {Γ : Subgroup SL(2, ℤ)} (k : ℕ)
    (h : ModularForm Γ (k : ℤ)) (hh : h ≠ 0) (τ : ℍ) (hτ : h τ = 0) :
    TauCeti.derivWronskian (fun i : Fin (k + 1) ↦ ↑ₕ(continuationFunction h i)) τ = 0 ∧
      (∀ i : Fin (k + 1), MDiffAt (continuationFunction h i) τ) ∧
      (∃ ε > 0, Metric.ball (τ : ℂ) ε ⊆ upperHalfPlaneSet ∧
        ∀ z ∈ Metric.ball (τ : ℂ) ε, z ≠ (τ : ℂ) → (↑ₕh) z ≠ 0) ∧
      ∀ {s : Set ℂ}, IsOpen s → IsPreconnected s → s.Nonempty →
        s ⊆ upperHalfPlaneSet → (∀ z ∈ s, (↑ₕh) z ≠ 0) → ∀ y : ℍ → ℂ,
        DifferentiableOn ℂ (fun z ↦ (↑ₕy) z / (↑ₕh) z) s →
        (∀ z ∈ s, positiveWeightOperator k h y z = 0) →
        ∃! a : Fin (k + 1) → ℂ, s.EqOn (↑ₕy)
          (fun z ↦ ∑ i, a i * (↑ₕ(continuationFunction h i)) z) := by
  refine ⟨(derivWronskian_continuationFunction_eq_zero_iff k h τ).mpr hτ, ?_, ?_, ?_⟩
  · intro i; change MDiffAt (fun z : ℍ ↦ (z : ℂ) ^ (i : ℕ) * h z) τ
    exact ((UpperHalfPlane.mdifferentiable_coe.pow (i : ℕ)).mul
      (ModularFormClass.holo h)).mdifferentiableAt
  · obtain ⟨U, hUo, hτU, hUH, hUZ⟩ := TauCeti.UpperHalfPlane.exists_isOpen_zeros_inter
      (ModularFormClass.holo h) (fun h0 ↦ hh (DFunLike.ext _ _ fun z ↦ congrFun h0 z))
      (K := {(τ : ℂ)}) (Set.singleton_subset_iff.mpr τ.im_pos)
    obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.mp hUo τ (hτU rfl)
    refine ⟨ε, hε, hεU.trans hUH, fun z hz hzτ hz0 ↦ hzτ ?_⟩
    have hzZ : z ∈ {z ∈ U | (↑ₕh) z = 0} := ⟨hεU hz, hz0⟩
    rw [hUZ] at hzZ
    exact hzZ.1
  · intro s hs hsc hsne hupper hnonzero y hy hLy
    exact existsUnique_continuationCombination_of_isSolution k h hs hsc hsne
      hupper hnonzero y hy hLy
end ModularForm.PositiveWeightPolynomialContinuation

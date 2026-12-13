/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.SymmetricPowerOperators.Core
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
import TauCeti.RingTheory.Polynomial.Vieta
import TauCeti.Topology.Algebra.Polynomial.Basic

/-!
# Indicial polynomials of symmetric-power Serre operators

This file separates the cusp/Euler calculation from the universal operator and analytic basis
construction.  The actual polynomial is read from Laurent constants; the target polynomial keeps
the expected roots with multiplicity, including collisions.
-/

public section

open Complex UpperHalfPlane Derivative
open Filter
open scoped Manifold MatrixGroups
open scoped Topology

namespace ModularForm

open scoped UpperHalfPlane

noncomputable section

/-- The Euler factor contributed at the cusp by the `r`-th changing-weight Serre iterate.
The normalization is the genuine one coming from `D_w = q d/dq - (w/12) E₂`. -/
def serreIndicialIteratePolynomial (k : ℂ) (r : ℕ) : Polynomial ℂ :=
  ∏ t ∈ Finset.range r,
    (Polynomial.X - Polynomial.C ((k + 2 * (t : ℕ)) * 12⁻¹))

theorem serreIndicialIteratePolynomial_monic (k : ℂ) (r : ℕ) :
    (serreIndicialIteratePolynomial k r).Monic := by
  apply Polynomial.monic_prod_of_monic
  intro t ht
  exact Polynomial.monic_X_sub_C _

@[simp]
theorem serreIndicialIteratePolynomial_natDegree (k : ℂ) (r : ℕ) :
    (serreIndicialIteratePolynomial k r).natDegree = r := by
  rw [serreIndicialIteratePolynomial,
    Polynomial.natDegree_prod_of_monic _ _ fun t _ ↦ Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C]
  simp

/-- The actual indicial polynomial read from the constant Laurent coefficients at `i∞`.
Unlike `symmetricPowerIndicialPolynomial`, this definition is attached to a supplied operator and
therefore cannot silently assume the desired symmetric-power roots. -/
def ChangingSerreOperator.indicialPolynomialAtInfinity {s : ℕ}
    (L : ChangingSerreOperator s) (h : ℝ) (k : ℂ) : Polynomial ℂ :=
  ∑ l : Fin (s + 1),
    Polynomial.C ((TauCeti.UpperHalfPlane.laurentQExpansion h (L l)).coeff 0) *
      serreIndicialIteratePolynomial k l

/-- The genuine second-order cusp polynomial determined by the Laurent constants of `b₁,b₀`.
This is the Euler specialization of `D_[k+2] D_k + b₁ D_k + b₀`. -/
def serreSecondOrderIndicialPolynomialAtInfinity
    (h : ℝ) (k : ℂ) (b₁ b₀ : ℍ → ℂ) : Polynomial ℂ :=
  serreIndicialIteratePolynomial k 2 +
    Polynomial.C ((TauCeti.UpperHalfPlane.laurentQExpansion h b₁).coeff 0) *
      serreIndicialIteratePolynomial k 1 +
    Polynomial.C ((TauCeti.UpperHalfPlane.laurentQExpansion h b₀).coeff 0)

/-- The canonical symmetric-power indicial polynomial expressed directly through the actual
Laurent constants of the triangularly eliminated coefficients. -/
theorem canonicalSymmetricPowerOperator_indicialPolynomialAtInfinity_eq
    (n : ℕ) (h : ℝ) (k : ℂ) (b₁ b₀ : ℍ → ℂ) :
    (canonicalSymmetricPowerOperator n b₁ b₀).indicialPolynomialAtInfinity h k =
      serreIndicialIteratePolynomial k (n + 1) +
        ∑ l : Fin (n + 1),
          Polynomial.C ((TauCeti.UpperHalfPlane.laurentQExpansion h
            (symmetricPowerEliminationCoeff n b₁ b₀ l)).coeff 0) *
              serreIndicialIteratePolynomial k l := by
  rw [ChangingSerreOperator.indicialPolynomialAtInfinity, Fin.sum_univ_castSucc]
  simp only [canonicalSymmetricPowerOperator_castSucc,
    canonicalSymmetricPowerOperator_last, TauCeti.UpperHalfPlane.laurentQExpansion_one]
  simp [add_comm]

/-- The expected indicial roots, retaining repeated values. -/
def symmetricPowerIndicialRoots (n : ℕ) (α β : ℂ) : Multiset ℂ :=
  (Finset.univ : Finset (Fin (n + 1))).val.map (fun j : Fin (n + 1) ↦
    ((n - (j : ℕ) : ℕ) : ℂ) * α + ((j : ℕ) : ℂ) * β)

/-- The monic polynomial with the expected symmetric-power indicial roots. -/
def symmetricPowerIndicialPolynomial (n : ℕ) (α β : ℂ) : Polynomial ℂ :=
  ((symmetricPowerIndicialRoots n α β).map fun a ↦ Polynomial.X - Polynomial.C a).prod

/-- The target polynomial retains every root with its multiplicity, including collisions among
the values `(n-j)α+jβ`. -/
theorem symmetricPowerIndicialPolynomial_roots (n : ℕ) (α β : ℂ) :
    (symmetricPowerIndicialPolynomial n α β).roots = symmetricPowerIndicialRoots n α β :=
  Polynomial.roots_multiset_prod_X_sub_C _

/-- The constant term of `b₁` forced by the two original indicial roots. -/
def symmetricPowerCuspBOne (k α β : ℂ) : ℂ :=
  (k + 1) * 6⁻¹ - α - β

/-- The constant term of `b₀` forced by the two original indicial roots. -/
def symmetricPowerCuspBZero (k α β : ℂ) : ℂ :=
  (α - k * 12⁻¹) * (β - k * 12⁻¹)

/-- In shifted Euler coordinates the middle cusp coefficient is the trace term. -/
theorem symmetricPowerCuspBOne_eq_shifted (k α β : ℂ) :
    symmetricPowerCuspBOne k α β =
      6⁻¹ - (α - k * 12⁻¹) - (β - k * 12⁻¹) := by
  rw [symmetricPowerCuspBOne]
  ring

/-- In shifted Euler coordinates the constant cusp coefficient is the determinant term. -/
theorem symmetricPowerCuspBZero_eq_shifted (k α β : ℂ) :
    symmetricPowerCuspBZero k α β =
      (α - k * 12⁻¹) * (β - k * 12⁻¹) := (rfl)

/-- The expected symmetric-power root, after subtracting the weight `nk/12`, is the corresponding
mixed sum of the two shifted first-order Euler roots. -/
theorem symmetricPowerCuspRoot_sub_weight
    {n s : ℕ} (hsn : s ≤ n) (k α β : ℂ) :
    (((n - s : ℕ) : ℂ) * α + (s : ℂ) * β) - (n : ℂ) * k * 12⁻¹ =
      ((n - s : ℕ) : ℂ) * (α - k * 12⁻¹) +
        (s : ℂ) * (β - k * 12⁻¹) := by
  rw [Nat.cast_sub hsn]
  ring

/-- The original second-order Euler polynomial factors at its two supplied roots. -/
theorem serreSecondOrderCuspPolynomial_factor (k α β : ℂ) :
    serreIndicialIteratePolynomial k 2 +
        Polynomial.C (symmetricPowerCuspBOne k α β) * serreIndicialIteratePolynomial k 1 +
      Polynomial.C (symmetricPowerCuspBZero k α β) =
        (Polynomial.X - Polynomial.C α) * (Polynomial.X - Polynomial.C β) := by
  simp [serreIndicialIteratePolynomial, symmetricPowerCuspBOne,
    symmetricPowerCuspBZero, Finset.prod_range_succ]
  have hC6 : Polynomial.C ((6 : ℂ)⁻¹) =
      Polynomial.C 2 * Polynomial.C ((12 : ℂ)⁻¹) := by
    rw [← map_mul]
    congr 1
    norm_num
  have hC2 : Polynomial.C (2 : ℂ) = (2 : Polynomial ℂ) := by
    ext m
    cases m <;> simp
  rw [hC6, hC2]
  ring

/-- The homogeneous mixed-product state whose `s`-th coefficient records the cusp state of
`f^(n-s) g^s` in recursion column `j`.  Here `a = α-k/12` and `b = β-k/12`. -/
def symmetricPowerCuspEigenPolynomial (n j : ℕ) (a b : ℂ) : Polynomial ℂ :=
  (1 + Polynomial.X) ^ (n - j) *
    (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ j

/-- The three-band cusp matrix is the symmetric-power Euler action on homogeneous mixed-product
states.  Taking coefficient `s` turns the right-hand Euler term into
`((n-s)a+s b)` times that coefficient, without requiring `a ≠ b`. -/
theorem symmetricPowerCuspEigenPolynomial_threeBand
    {n j : ℕ} (hjn : j ≤ n) (a b : ℂ) :
    Polynomial.C ((n - j : ℕ) : ℂ) *
          symmetricPowerCuspEigenPolynomial n (j + 1) a b +
        Polynomial.C ((j : ℕ) : ℂ) * Polynomial.C (a + b) *
          symmetricPowerCuspEigenPolynomial n j a b -
        Polynomial.C ((j : ℕ) : ℂ) * Polynomial.C (a * b) *
          symmetricPowerCuspEigenPolynomial n (j - 1) a b =
      Polynomial.C ((n : ℕ) : ℂ) * Polynomial.C a *
          symmetricPowerCuspEigenPolynomial n j a b +
        Polynomial.C (b - a) * Polynomial.X *
          (symmetricPowerCuspEigenPolynomial n j a b).derivative := by
  by_cases hj : j = 0
  · subst j
    by_cases hn : n = 0
    · subst n
      simp [symmetricPowerCuspEigenPolynomial]
    · have hnpos : 0 < n := Nat.pos_of_ne_zero hn
      have hpred : n = (n - 1) + 1 := by omega
      simp only [symmetricPowerCuspEigenPolynomial, Polynomial.derivative_mul,
        Polynomial.derivative_pow]
      simp only [Nat.sub_zero, Nat.zero_add, Nat.zero_sub, Nat.cast_zero,
        Polynomial.C_0, pow_zero, mul_one, zero_mul, sub_zero]
      rw [show (1 + Polynomial.X : Polynomial ℂ) ^ n =
        (1 + Polynomial.X) ^ (n - 1) * (1 + Polynomial.X) by
          calc
            _ = (1 + Polynomial.X) ^ ((n - 1) + 1) := by rw [← hpred]
            _ = _ := pow_succ _ _]
      simp
      ring
  · by_cases htop : j = n
    · subst j
      have hnpos : 0 < n := Nat.pos_of_ne_zero hj
      have hpred : n = (n - 1) + 1 := by omega
      have hnsubpred : n - (n - 1) = 1 := by omega
      simp only [symmetricPowerCuspEigenPolynomial, Polynomial.derivative_mul,
        Polynomial.derivative_pow]
      rw [show (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ n =
        (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (n - 1) *
          (Polynomial.C a + Polynomial.C b * Polynomial.X) by
            calc
              _ = (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ ((n - 1) + 1) := by
                rw [← hpred]
              _ = _ := pow_succ _ _]
      simp [hnsubpred]
      ring
    · have hjpos : 0 < j := Nat.pos_of_ne_zero hj
      have hjlt : j < n := lt_of_le_of_ne hjn htop
      have hnsub : n - j = (n - (j + 1)) + 1 := by omega
      have hjpred : j = (j - 1) + 1 := by omega
      have hnsubpred : n - (j - 1) = (n - j) + 1 := by omega
      have hqpred : n - j - 1 = n - (j + 1) := by omega
      have hnj : n = (n - j) + j := by omega
      simp only [symmetricPowerCuspEigenPolynomial, Polynomial.derivative_mul,
        Polynomial.derivative_pow]
      rw [show (1 + Polynomial.X : Polynomial ℂ) ^ (n - j) =
          (1 + Polynomial.X) ^ (n - (j + 1)) * (1 + Polynomial.X) by
            calc
              _ = (1 + Polynomial.X) ^ ((n - (j + 1)) + 1) := by rw [← hnsub]
              _ = _ := pow_succ _ _,
        show (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ j =
          (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (j - 1) *
            (Polynomial.C a + Polynomial.C b * Polynomial.X) by
              calc
                _ = (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ ((j - 1) + 1) := by
                  rw [← hjpred]
                _ = _ := pow_succ _ _,
        show (1 + Polynomial.X : Polynomial ℂ) ^ (n - (j - 1)) =
          (1 + Polynomial.X) ^ (n - j) * (1 + Polynomial.X) by
            calc
              _ = (1 + Polynomial.X) ^ ((n - j) + 1) := by rw [← hnsubpred]
              _ = _ := pow_succ _ _,
        show (1 + Polynomial.X : Polynomial ℂ) ^ (n - j) =
          (1 + Polynomial.X) ^ (n - (j + 1)) * (1 + Polynomial.X) by
            calc
              _ = (1 + Polynomial.X) ^ ((n - (j + 1)) + 1) := by rw [← hnsub]
              _ = _ := pow_succ _ _,
        show (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (j + 1) =
          ((Polynomial.C a + Polynomial.C b * Polynomial.X) ^ (j - 1) *
            (Polynomial.C a + Polynomial.C b * Polynomial.X)) *
              (Polynomial.C a + Polynomial.C b * Polynomial.X) by
            rw [pow_succ]
            congr 1
            calc
              _ = (Polynomial.C a + Polynomial.C b * Polynomial.X) ^ ((j - 1) + 1) := by
                rw [← hjpred]
              _ = _ := pow_succ _ _]
      simp [hqpred]
      have hcast : (n : Polynomial ℂ) =
          ((n - j : ℕ) : Polynomial ℂ) + (j : Polynomial ℂ) := by
        exact_mod_cast hnj
      rw [hcast]
      ring

/-- A coordinate of the homogeneous mixed-product cusp state. -/
def symmetricPowerCuspEigenCoeff (n s j : ℕ) (a b : ℂ) : ℂ :=
  (symmetricPowerCuspEigenPolynomial n j a b).coeff s

/-- Coordinate form of the symmetric-power Euler eigenvector identity. -/
theorem symmetricPowerCuspEigenCoeff_threeBand
    {n s j : ℕ} (hsn : s ≤ n) (hjn : j ≤ n) (a b : ℂ) :
    ((n - j : ℕ) : ℂ) * symmetricPowerCuspEigenCoeff n s (j + 1) a b +
        (j : ℂ) * (a + b) * symmetricPowerCuspEigenCoeff n s j a b -
        (j : ℂ) * (a * b) * symmetricPowerCuspEigenCoeff n s (j - 1) a b =
      (((n - s : ℕ) : ℂ) * a + (s : ℂ) * b) *
        symmetricPowerCuspEigenCoeff n s j a b := by
  have h := congrArg (fun p : Polynomial ℂ ↦ p.coeff s)
    (symmetricPowerCuspEigenPolynomial_threeBand hjn a b)
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
    symmetricPowerCuspEigenCoeff] at h ⊢
  have hXD (p : Polynomial ℂ) :
      (Polynomial.X * p.derivative).coeff s = (s : ℂ) * p.coeff s := by
    cases s with
    | zero => simp
    | succ t => simp [Polynomial.coeff_X_mul, Polynomial.coeff_derivative, mul_comm]
  simp only [mul_assoc, Polynomial.coeff_C_mul] at h
  rw [hXD] at h
  rw [Nat.cast_sub hsn]
  linear_combination h

/-- The exact local eigenvector identity for the cusp-specialized recursion, including the
changing-weight Serre correction in row `r`. -/
theorem symmetricPowerCuspEigenCoeff_recursionBand
    {n s j : ℕ} (hsn : s ≤ n) (hjn : j ≤ n) (r : ℕ) (k α β : ℂ) :
    -(((2 * ((r : ℤ) - j) : ℤ) : ℂ) * 12⁻¹) *
          symmetricPowerCuspEigenCoeff n s j (α - k * 12⁻¹) (β - k * 12⁻¹) +
        ((n - j : ℕ) : ℂ) *
          symmetricPowerCuspEigenCoeff n s (j + 1) (α - k * 12⁻¹) (β - k * 12⁻¹) -
        (j : ℂ) * symmetricPowerCuspBOne k α β *
          symmetricPowerCuspEigenCoeff n s j (α - k * 12⁻¹) (β - k * 12⁻¹) -
        (j : ℂ) * symmetricPowerCuspBZero k α β *
          symmetricPowerCuspEigenCoeff n s (j - 1) (α - k * 12⁻¹) (β - k * 12⁻¹) =
      ((((n - s : ℕ) : ℂ) * α + (s : ℂ) * β) -
          (((n : ℂ) * k + 2 * (r : ℕ)) * 12⁻¹)) *
        symmetricPowerCuspEigenCoeff n s j (α - k * 12⁻¹) (β - k * 12⁻¹) := by
  have heigen := symmetricPowerCuspEigenCoeff_threeBand hsn hjn
    (α - k * 12⁻¹) (β - k * 12⁻¹)
  rw [symmetricPowerCuspBOne_eq_shifted, symmetricPowerCuspBZero_eq_shifted]
  simp_rw [Nat.cast_sub hsn] at heigen ⊢
  push_cast at heigen ⊢
  linear_combination heigen

private theorem sum_range_cusp_shift_up (n : ℕ) (f g : ℕ → ℂ) :
    (∑ j ∈ Finset.range (n + 1),
      (if 0 < j then ((n - (j - 1) : ℕ) : ℂ) * f (j - 1) else 0) * g j) =
      ∑ j ∈ Finset.range (n + 1), f j * ((n - j : ℕ) : ℂ) * g (j + 1) := by
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  simp only [lt_self_iff_false, ↓reduceIte, zero_mul, Nat.succ_sub_one,
    Nat.zero_lt_succ, Nat.sub_self, Nat.cast_zero, mul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  ring

private theorem sum_range_cusp_shift_down (n : ℕ) (f g : ℕ → ℂ)
    (htop : f (n + 1) = 0) :
    (∑ j ∈ Finset.range (n + 1), ((j + 1 : ℕ) : ℂ) * f (j + 1) * g j) =
      ∑ j ∈ Finset.range (n + 1), f j * (j : ℂ) * g (j - 1) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  simp only [htop, mul_zero, zero_mul, add_zero, Nat.cast_zero]
  apply Finset.sum_congr rfl
  intro j hj
  simp only [Nat.succ_sub_one]
  ring

/-- The scalar cusp/Euler specialization of the universal three-band recursion.  The first term
is the constant coefficient of the Serre derivative of a weight `2(r-j)` expansion. -/
def symmetricPowerCuspRecursionCoeff (n : ℕ) (k α β : ℂ) : ℕ → ℕ → ℂ
  | 0, j => if j = 0 then 1 else 0
  | r + 1, j =>
      -(((2 * ((r : ℤ) - j) : ℤ) : ℂ) * 12⁻¹) *
          symmetricPowerCuspRecursionCoeff n k α β r j +
        (if 0 < j then
          ((n - (j - 1) : ℕ) : ℂ) * symmetricPowerCuspRecursionCoeff n k α β r (j - 1)
        else 0) -
        (j : ℂ) * symmetricPowerCuspBOne k α β *
          symmetricPowerCuspRecursionCoeff n k α β r j -
        (j + 1 : ℂ) * symmetricPowerCuspBZero k α β *
          symmetricPowerCuspRecursionCoeff n k α β r (j + 1)

/-- Pair the `r`-th cusp recursion row with the explicit mixed-product state of index `s`. -/
def symmetricPowerCuspEigenPairing (n r s : ℕ) (k α β : ℂ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    symmetricPowerCuspRecursionCoeff n k α β r j *
      symmetricPowerCuspEigenCoeff n s j (α - k * 12⁻¹) (β - k * 12⁻¹)

/-- Every cusp recursion coefficient varies continuously with the moving second root. -/
theorem continuous_symmetricPowerCuspRecursionCoeff
    (n r j : ℕ) (k α : ℂ) :
    Continuous fun β : ℂ ↦ symmetricPowerCuspRecursionCoeff n k α β r j := by
  induction r generalizing j with
  | zero =>
      simp only [symmetricPowerCuspRecursionCoeff]
      split_ifs <;> exact continuous_const
  | succ r ih =>
      simp only [symmetricPowerCuspRecursionCoeff]
      have hb₁ : Continuous fun β : ℂ ↦ symmetricPowerCuspBOne k α β := by
        unfold symmetricPowerCuspBOne
        fun_prop
      have hb₀ : Continuous fun β : ℂ ↦ symmetricPowerCuspBZero k α β := by
        unfold symmetricPowerCuspBZero
        fun_prop
      split_ifs <;> fun_prop

/-- No cusp monomial occurs before its triangular index. -/
theorem symmetricPowerCuspRecursionCoeff_eq_zero_of_lt
    {n r j : ℕ} {k α β : ℂ} (hrj : r < j) :
    symmetricPowerCuspRecursionCoeff n k α β r j = 0 := by
  induction r generalizing j with
  | zero =>
      have hj : j ≠ 0 := by omega
      simp [symmetricPowerCuspRecursionCoeff, hj]
  | succ r ih =>
      have hj : 0 < j := by omega
      rw [symmetricPowerCuspRecursionCoeff, ih (by omega), ih (by omega), ih (by omega)]
      simp [hj]

/-- Row pairing evolves by the genuine changing-weight Euler factor. -/
theorem symmetricPowerCuspEigenPairing_succ
    {n r s : ℕ} (hrn : r ≤ n) (hsn : s ≤ n) (k α β : ℂ) :
    symmetricPowerCuspEigenPairing n (r + 1) s k α β =
      ((((n - s : ℕ) : ℂ) * α + (s : ℂ) * β) -
        (((n : ℂ) * k + 2 * (r : ℕ)) * 12⁻¹)) *
          symmetricPowerCuspEigenPairing n r s k α β := by
  let c : ℕ → ℂ := symmetricPowerCuspRecursionCoeff n k α β r
  let v : ℕ → ℂ := fun j ↦
    symmetricPowerCuspEigenCoeff n s j (α - k * 12⁻¹) (β - k * 12⁻¹)
  have htop : c (n + 1) = 0 := by
    exact symmetricPowerCuspRecursionCoeff_eq_zero_of_lt (by omega)
  have hup := sum_range_cusp_shift_up n c v
  have hdown := sum_range_cusp_shift_down n c v htop
  let jp : ℕ → ℂ := fun j ↦ (j : ℂ) + 1
  have hdownB :
      (∑ j ∈ Finset.range (n + 1),
        (jp j * symmetricPowerCuspBZero k α β * c (j + 1)) * v j) =
        ∑ j ∈ Finset.range (n + 1),
          (c j * (j : ℂ) * symmetricPowerCuspBZero k α β) * v (j - 1) := by
    calc
      _ = symmetricPowerCuspBZero k α β *
          ∑ j ∈ Finset.range (n + 1), (((j + 1 : ℕ) : ℂ) * c (j + 1)) * v j := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            dsimp only [jp]
            push_cast
            ring
      _ = symmetricPowerCuspBZero k α β *
          ∑ j ∈ Finset.range (n + 1), (c j * (j : ℂ)) * v (j - 1) := by
            rw [hdown]
      _ = _ := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro j hj
            ring
  let fac : ℂ := (((n - s : ℕ) : ℂ) * α + (s : ℂ) * β) -
    (((n : ℂ) * k + 2 * (r : ℕ)) * 12⁻¹)
  rw [symmetricPowerCuspEigenPairing, symmetricPowerCuspEigenPairing]
  simp_rw [symmetricPowerCuspRecursionCoeff]
  change (∑ j ∈ Finset.range (n + 1),
    (-(((2 * ((r : ℤ) - j) : ℤ) : ℂ) * 12⁻¹) * c j +
      (if 0 < j then ((n - (j - 1) : ℕ) : ℂ) * c (j - 1) else 0) -
      (j : ℂ) * symmetricPowerCuspBOne k α β * c j -
      jp j * symmetricPowerCuspBZero k α β * c (j + 1)) * v j) =
        fac * ∑ j ∈ Finset.range (n + 1), c j * v j
  simp only [add_mul, sub_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hup, hdownB]
  rw [Finset.mul_sum]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  have hjn : j ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hband := symmetricPowerCuspEigenCoeff_recursionBand hsn hjn r k α β
  change _ = _ * (c j * v j)
  dsimp only [v, fac] at hband ⊢
  ring_nf at hband ⊢
  linear_combination c j * hband

/-- Iterating the row-pairing recurrence gives the genuine Euler product at the expected root. -/
theorem symmetricPowerCuspEigenPairing_eq_eval
    {n r s : ℕ} (hrn : r ≤ n + 1) (hsn : s ≤ n) (k α β : ℂ) :
    symmetricPowerCuspEigenPairing n r s k α β =
      (serreIndicialIteratePolynomial ((n : ℂ) * k) r).eval
          (((n - s : ℕ) : ℂ) * α + (s : ℂ) * β) *
        symmetricPowerCuspEigenPairing n 0 s k α β := by
  induction r with
  | zero => simp [serreIndicialIteratePolynomial]
  | succ r ih =>
      rw [symmetricPowerCuspEigenPairing_succ (by omega) hsn k α β, ih (by omega)]
      simp only [serreIndicialIteratePolynomial, Finset.prod_range_succ,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
      ring

/-- The initial mixed-product pairing is the nonzero binomial coefficient. -/
theorem symmetricPowerCuspEigenPairing_zero
    {n s : ℕ} (k α β : ℂ) :
    symmetricPowerCuspEigenPairing n 0 s k α β = (n.choose s : ℂ) := by
  simp [symmetricPowerCuspEigenPairing, symmetricPowerCuspRecursionCoeff,
    symmetricPowerCuspEigenCoeff, symmetricPowerCuspEigenPolynomial,
    Polynomial.coeff_one_add_X_pow]

theorem symmetricPowerCuspEigenPairing_zero_ne
    {n s : ℕ} (hsn : s ≤ n) (k α β : ℂ) :
    symmetricPowerCuspEigenPairing n 0 s k α β ≠ 0 := by
  rw [symmetricPowerCuspEigenPairing_zero]
  exact_mod_cast (Nat.choose_pos hsn).ne'

/-- The cusp recursion has the same nonzero descending-factorial diagonal as the analytic one. -/
theorem symmetricPowerCuspRecursionCoeff_diagonal
    {n r : ℕ} {k α β : ℂ} (hrn : r ≤ n) :
    symmetricPowerCuspRecursionCoeff n k α β r r = n.descFactorial r := by
  induction r with
  | zero => simp [symmetricPowerCuspRecursionCoeff]
  | succ r ih =>
      have hzcur : symmetricPowerCuspRecursionCoeff n k α β r (r + 1) = 0 :=
        symmetricPowerCuspRecursionCoeff_eq_zero_of_lt (Nat.lt_succ_self r)
      have hztop : symmetricPowerCuspRecursionCoeff n k α β r (r + 1 + 1) = 0 :=
        symmetricPowerCuspRecursionCoeff_eq_zero_of_lt (by omega)
      rw [symmetricPowerCuspRecursionCoeff, hzcur, hztop,
        show r + 1 - 1 = r by omega, ih (by omega)]
      simp [Nat.descFactorial_succ]

/-- The finite cusp recursion matrix. -/
def symmetricPowerCuspRecursionMatrix (n : ℕ) (k α β : ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  fun r j ↦ symmetricPowerCuspRecursionCoeff n k α β r j

/-- The cusp recursion matrix is lower triangular. -/
theorem symmetricPowerCuspRecursionMatrix_isLowerTriangular (n : ℕ) (k α β : ℂ) :
    (symmetricPowerCuspRecursionMatrix n k α β).IsLowerTriangular := by
  intro i j hij
  exact symmetricPowerCuspRecursionCoeff_eq_zero_of_lt (by simpa using hij)

/-- The cusp matrix is invertible, with the same triangular determinant as the analytic matrix. -/
theorem symmetricPowerCuspRecursionMatrix_isUnit_det (n : ℕ) (k α β : ℂ) :
    IsUnit (symmetricPowerCuspRecursionMatrix n k α β).det := by
  rw [Matrix.det_of_isLowerTriangular _
    (symmetricPowerCuspRecursionMatrix_isLowerTriangular n k α β)]
  apply isUnit_iff_ne_zero.mpr
  apply Finset.prod_ne_zero_iff.mpr
  intro r _
  rw [symmetricPowerCuspRecursionMatrix,
    symmetricPowerCuspRecursionCoeff_diagonal (Nat.lt_succ_iff.mp r.isLt)]
  exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp r.isLt)).ne'

/-- Cusp coefficients obtained by the same canonical triangular elimination. -/
def symmetricPowerCuspEliminationCoeff (n : ℕ) (k α β : ℂ) : Fin (n + 1) → ℂ :=
  -Matrix.mulVec ((symmetricPowerCuspRecursionMatrix n k α β).transpose)⁻¹
    (fun j ↦ symmetricPowerCuspRecursionCoeff n k α β (n + 1) j)

/-- The algebraic cusp coefficients solve the transposed triangular system. -/
theorem symmetricPowerCuspRecursionMatrix_transpose_mulVec_elimination
    (n : ℕ) (k α β : ℂ) :
    Matrix.mulVec (symmetricPowerCuspRecursionMatrix n k α β).transpose
      (symmetricPowerCuspEliminationCoeff n k α β) =
        -(fun j : Fin (n + 1) ↦ symmetricPowerCuspRecursionCoeff n k α β (n + 1) j) := by
  let A := symmetricPowerCuspRecursionMatrix n k α β
  have hdet : IsUnit A.transpose.det :=
    Matrix.isUnit_det_transpose A (symmetricPowerCuspRecursionMatrix_isUnit_det n k α β)
  rw [symmetricPowerCuspEliminationCoeff, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Row form of the cusp elimination identity. -/
theorem symmetricPowerCuspEliminationCoeff_row (n : ℕ) (k α β : ℂ)
    (j : Fin (n + 1)) :
    (∑ r : Fin (n + 1), symmetricPowerCuspEliminationCoeff n k α β r *
      symmetricPowerCuspRecursionCoeff n k α β r j) +
        symmetricPowerCuspRecursionCoeff n k α β (n + 1) j = 0 := by
  have h := congrFun
    (symmetricPowerCuspRecursionMatrix_transpose_mulVec_elimination n k α β) j
  have hsum : (∑ r : Fin (n + 1), symmetricPowerCuspEliminationCoeff n k α β r *
      symmetricPowerCuspRecursionCoeff n k α β r j) =
        -symmetricPowerCuspRecursionCoeff n k α β (n + 1) j := by
    simpa [Matrix.mulVec, dotProduct, symmetricPowerCuspRecursionMatrix, mul_comm] using h
  rw [hsum, neg_add_cancel]

/-- Canonical cusp elimination coefficients vary continuously with a moving second root. -/
theorem continuous_symmetricPowerCuspEliminationCoeff
    (n : ℕ) (k α : ℂ) (l : Fin (n + 1)) :
    Continuous fun β : ℂ ↦ symmetricPowerCuspEliminationCoeff n k α β l := by
  have solve (i : Fin (n + 1))
      (higher : ∀ r : Fin (n + 1), i < r →
        Continuous fun β : ℂ ↦ symmetricPowerCuspEliminationCoeff n k α β r) :
      Continuous fun β : ℂ ↦ symmetricPowerCuspEliminationCoeff n k α β i := by
    have htop : Continuous fun β : ℂ ↦
        symmetricPowerCuspRecursionCoeff n k α β (n + 1) i :=
      continuous_symmetricPowerCuspRecursionCoeff _ _ _ _ _
    have hterm (r : Fin (n + 1)) (hri : r ≠ i) :
        Continuous fun β : ℂ ↦ symmetricPowerCuspEliminationCoeff n k α β r *
          symmetricPowerCuspRecursionCoeff n k α β r i := by
      by_cases hrlt : r < i
      · have hz : ∀ β : ℂ, symmetricPowerCuspRecursionCoeff n k α β r i = 0 :=
          fun β ↦ symmetricPowerCuspRecursionCoeff_eq_zero_of_lt hrlt
        simp_rw [hz, mul_zero]
        exact continuous_const
      · have hilt : i < r := lt_of_le_of_ne (le_of_not_gt hrlt) hri.symm
        exact (higher r hilt).mul
          (continuous_symmetricPowerCuspRecursionCoeff _ _ _ _ _)
    have htail : Continuous fun β : ℂ ↦ ∑ r ∈ Finset.univ.erase i,
        symmetricPowerCuspEliminationCoeff n k α β r *
          symmetricPowerCuspRecursionCoeff n k α β r i :=
      continuous_finsetSum _ fun r hr ↦ hterm r (Finset.ne_of_mem_erase hr)
    have hfac : (n.descFactorial (i : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp i.isLt)).ne'
    have heq : (fun β : ℂ ↦ symmetricPowerCuspEliminationCoeff n k α β i) =
        fun β ↦ -((n.descFactorial (i : ℕ) : ℂ)⁻¹) *
          (symmetricPowerCuspRecursionCoeff n k α β (n + 1) i +
            ∑ r ∈ Finset.univ.erase i,
              symmetricPowerCuspEliminationCoeff n k α β r *
                symmetricPowerCuspRecursionCoeff n k α β r i) := by
      funext β
      have hrow := symmetricPowerCuspEliminationCoeff_row n k α β i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      rw [symmetricPowerCuspRecursionCoeff_diagonal (Nat.lt_succ_iff.mp i.isLt)] at hrow
      field_simp [hfac]
      ring_nf at hrow ⊢
      linear_combination hrow
    rw [heq]
    exact continuous_const.mul (htop.add htail)
  generalize hd : n - (l : ℕ) = d
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
      apply solve l
      intro r hlr
      apply ih (n - (r : ℕ))
      · omega
      · rfl

/-- Pairing the canonical elimination row with any mixed-product state annihilates it. -/
theorem symmetricPowerCuspEliminationCoeff_pairing
    (n s : ℕ) (k α β : ℂ) :
    (∑ r : Fin (n + 1), symmetricPowerCuspEliminationCoeff n k α β r *
      symmetricPowerCuspEigenPairing n r s k α β) +
        symmetricPowerCuspEigenPairing n (n + 1) s k α β = 0 := by
  unfold symmetricPowerCuspEigenPairing
  simp_rw [← Fin.sum_univ_eq_sum_range]
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro j hj
  rw [← add_mul, symmetricPowerCuspEliminationCoeff_row]
  simp

/-- The cusp/Euler polynomial produced by the universal triangular recursion. -/
def symmetricPowerCuspPolynomial (n : ℕ) (k α β : ℂ) : Polynomial ℂ :=
  serreIndicialIteratePolynomial ((n : ℂ) * k) (n + 1) +
    ∑ l : Fin (n + 1), Polynomial.C (symmetricPowerCuspEliminationCoeff n k α β l) *
      serreIndicialIteratePolynomial ((n : ℂ) * k) l

private theorem symmetricPowerCuspPolynomial_lower_natDegree_le
    (n : ℕ) (k α β : ℂ) :
    (∑ l : Fin (n + 1), Polynomial.C (symmetricPowerCuspEliminationCoeff n k α β l) *
      serreIndicialIteratePolynomial ((n : ℂ) * k) l).natDegree ≤ n := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro l hl
  calc
    (Polynomial.C (symmetricPowerCuspEliminationCoeff n k α β l) *
        serreIndicialIteratePolynomial ((n : ℂ) * k) l).natDegree ≤
      (Polynomial.C (symmetricPowerCuspEliminationCoeff n k α β l)).natDegree +
        (serreIndicialIteratePolynomial ((n : ℂ) * k) l).natDegree :=
          Polynomial.natDegree_mul_le
    _ ≤ 0 + (l : ℕ) := by
      gcongr <;> simp
    _ ≤ n := by omega

/-- The algebraic cusp polynomial is monic of the required order. -/
theorem symmetricPowerCuspPolynomial_monic (n : ℕ) (k α β : ℂ) :
    (symmetricPowerCuspPolynomial n k α β).Monic := by
  let P := serreIndicialIteratePolynomial ((n : ℂ) * k) (n + 1)
  let Q := ∑ l : Fin (n + 1),
    Polynomial.C (symmetricPowerCuspEliminationCoeff n k α β l) *
      serreIndicialIteratePolynomial ((n : ℂ) * k) l
  have hP : P.Monic := serreIndicialIteratePolynomial_monic _ _
  have hPdeg : P.natDegree = n + 1 := serreIndicialIteratePolynomial_natDegree _ _
  have hQdeg : Q.natDegree ≤ n := symmetricPowerCuspPolynomial_lower_natDegree_le n k α β
  have hlt : Q.natDegree < P.natDegree := by omega
  have hdeg : (P + Q).natDegree = P.natDegree :=
    Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt
  rw [symmetricPowerCuspPolynomial]
  change (P + Q).Monic
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, Polynomial.coeff_add,
    hP.coeff_natDegree, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, add_zero]

@[simp]
theorem symmetricPowerCuspPolynomial_natDegree (n : ℕ) (k α β : ℂ) :
    (symmetricPowerCuspPolynomial n k α β).natDegree = n + 1 := by
  rw [symmetricPowerCuspPolynomial,
    Polynomial.natDegree_add_eq_left_of_natDegree_lt]
  · exact serreIndicialIteratePolynomial_natDegree _ _
  · rw [serreIndicialIteratePolynomial_natDegree]
    exact lt_of_le_of_lt (symmetricPowerCuspPolynomial_lower_natDegree_le n k α β)
      (Nat.lt_succ_self n)

/-- Every expected mixed exponent is a root of the cusp polynomial.  This proof comes from the
actual cusp recurrence and canonical elimination, rather than assuming the final polynomial. -/
theorem symmetricPowerCuspPolynomial_eval_root
    {n s : ℕ} (hsn : s ≤ n) (k α β : ℂ) :
    (symmetricPowerCuspPolynomial n k α β).eval
      (((n - s : ℕ) : ℂ) * α + (s : ℂ) * β) = 0 := by
  let root : ℂ := ((n - s : ℕ) : ℂ) * α + (s : ℂ) * β
  let e : ℂ := symmetricPowerCuspEigenPairing n 0 s k α β
  have h := symmetricPowerCuspEliminationCoeff_pairing n s k α β
  have hsum :
      (∑ r : Fin (n + 1), symmetricPowerCuspEliminationCoeff n k α β r *
        symmetricPowerCuspEigenPairing n r s k α β) =
      ∑ r : Fin (n + 1), symmetricPowerCuspEliminationCoeff n k α β r *
        (serreIndicialIteratePolynomial ((n : ℂ) * k) r).eval root * e := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [symmetricPowerCuspEigenPairing_eq_eval (by omega) hsn]
    simp only [root, e, mul_assoc]
  rw [hsum, symmetricPowerCuspEigenPairing_eq_eval (le_refl (n + 1)) hsn] at h
  have hfac : (symmetricPowerCuspPolynomial n k α β).eval root * e = 0 := by
    rw [symmetricPowerCuspPolynomial, Polynomial.eval_add, Polynomial.eval_finsetSum]
    simp only [Polynomial.eval_mul, Polynomial.eval_C]
    rw [add_mul, Finset.sum_mul]
    dsimp only [root, e] at h ⊢
    simpa only [add_comm, mul_assoc, mul_comm, mul_left_comm, Nat.add_comm] using h
  apply (mul_eq_zero.mp hfac).resolve_right
  exact symmetricPowerCuspEigenPairing_zero_ne hsn k α β

/-- Away from the collision diagonal, the `n+1` explicit roots are distinct and determine the
monic cusp polynomial. -/
theorem symmetricPowerCuspPolynomial_eq_indicial_of_ne
    (n : ℕ) (k α β : ℂ) (hαβ : α ≠ β) :
    symmetricPowerCuspPolynomial n k α β = symmetricPowerIndicialPolynomial n α β := by
  let x : Fin (n + 1) → ℂ := fun s ↦
    ((n - (s : ℕ) : ℕ) : ℂ) * α + ((s : ℕ) : ℂ) * β
  have hx : Function.Injective x := by
    intro i j hij
    have hi : (i : ℕ) ≤ n := Nat.le_of_lt_succ i.isLt
    have hj : (j : ℕ) ≤ n := Nat.le_of_lt_succ j.isLt
    dsimp only [x] at hij
    rw [Nat.cast_sub hi, Nat.cast_sub hj] at hij
    have hmul : (((i : ℕ) : ℂ) - (j : ℕ)) * (β - α) = 0 := by
      linear_combination hij
    have hcast : ((i : ℕ) : ℂ) = (j : ℕ) := by
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hαβ.symm))
    exact Fin.ext (Nat.cast_injective hcast)
  have hfactor := Polynomial.eq_prod_X_sub_C_of_monic_of_isRoot
    (s := Finset.univ) (x := x) (symmetricPowerCuspPolynomial_monic n k α β)
    (by simp) hx.injOn
    (fun s hs ↦ symmetricPowerCuspPolynomial_eval_root
      (Nat.le_of_lt_succ s.isLt) k α β)
  simpa only [symmetricPowerIndicialPolynomial, symmetricPowerIndicialRoots,
    Multiset.map_map, Function.comp_apply, Finset.prod_map_val, x] using hfactor

/-- Every coefficient of the cusp polynomial is continuous in a moving second root. -/
theorem continuous_symmetricPowerCuspPolynomial_coeff
    (n : ℕ) (k α : ℂ) (i : ℕ) :
    Continuous fun β : ℂ ↦ (symmetricPowerCuspPolynomial n k α β).coeff i := by
  rw [show (fun β : ℂ ↦ (symmetricPowerCuspPolynomial n k α β).coeff i) =
      fun β ↦ (serreIndicialIteratePolynomial ((n : ℂ) * k) (n + 1)).coeff i +
        ∑ l : Fin (n + 1), symmetricPowerCuspEliminationCoeff n k α β l *
          (serreIndicialIteratePolynomial ((n : ℂ) * k) l).coeff i by
    funext β
    simp [symmetricPowerCuspPolynomial, Polynomial.coeff_C_mul]]
  exact continuous_const.add <| continuous_finsetSum _ fun l _ ↦
    (continuous_symmetricPowerCuspEliminationCoeff n k α l).mul continuous_const

/-- At a collision `β = α`, the distinct-root factorization passes to the limit and retains all
`n+1` copies of the root. -/
theorem symmetricPowerCuspPolynomial_eq_indicial_self
    (n : ℕ) (k α : ℂ) :
    symmetricPowerCuspPolynomial n k α α = symmetricPowerIndicialPolynomial n α α := by
  let F : ℂ → Polynomial ℂ := fun β ↦ symmetricPowerCuspPolynomial n k α β
  let u : Fin (n + 1) → ℂ → ℂ := fun s β ↦
    ((n - (s : ℕ) : ℕ) : ℂ) * α + ((s : ℕ) : ℂ) * β
  have hsplit : ∀ᶠ β in 𝓝[≠] α,
      F β = ∏ s : Fin (n + 1), (Polynomial.X - Polynomial.C (u s β)) := by
    filter_upwards [self_mem_nhdsWithin] with β hβ
    have hne : α ≠ β := Ne.symm (by simpa using hβ)
    simpa only [F, u, symmetricPowerIndicialPolynomial, symmetricPowerIndicialRoots,
      Multiset.map_map, Function.comp_apply, Finset.prod_map_val] using
      symmetricPowerCuspPolynomial_eq_indicial_of_ne n k α β hne
  have hlimit := TauCeti.Polynomial.eq_prod_X_sub_C_of_continuousAt
    (F := F) (c := α) (d := n + 1) (u := u)
    (fun i hi ↦ (continuous_symmetricPowerCuspPolynomial_coeff n k α i).continuousAt)
    (Filter.Eventually.of_forall fun β ↦ by
      rw [show F β = symmetricPowerCuspPolynomial n k α β by rfl,
        symmetricPowerCuspPolynomial_natDegree])
    (fun s ↦ by unfold u; fun_prop) hsplit
  simpa only [F, u, symmetricPowerIndicialPolynomial, symmetricPowerIndicialRoots,
    Multiset.map_map, Function.comp_apply, Finset.prod_map_val] using hlimit

/-- The actual cusp/Euler calculation gives the full symmetric-power indicial polynomial, with
multiplicity also when roots collide. -/
theorem symmetricPowerCuspPolynomial_eq_indicial
    (n : ℕ) (k α β : ℂ) :
    symmetricPowerCuspPolynomial n k α β = symmetricPowerIndicialPolynomial n α β := by
  by_cases hαβ : α = β
  · subst β
    exact symmetricPowerCuspPolynomial_eq_indicial_self n k α
  · exact symmetricPowerCuspPolynomial_eq_indicial_of_ne n k α β hαβ

/-- A genuine analytic expansion at the cusp with specified constant term.  This is deliberately
stated for an original function, not for a coefficient obtained after triangular elimination. -/
structure HasAnalyticCuspValue (h : ℝ) (f : ℍ → ℂ) (c : ℂ) : Prop where
  analytic : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h f) 0
  value : UpperHalfPlane.cuspFunction h f 0 = c

namespace HasAnalyticCuspValue

theorem laurentCoeffZero {h : ℝ} {f : ℍ → ℂ} {c : ℂ}
    (hf : HasAnalyticCuspValue h f c) :
    (TauCeti.UpperHalfPlane.laurentQExpansion h f).coeff 0 = c := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_coeff_zero_of_analyticAt hf.analytic, hf.value]

theorem const (h : ℝ) (c : ℂ) : HasAnalyticCuspValue h (fun _ : ℍ ↦ c) c := by
  constructor
  · rw [TauCeti.UpperHalfPlane.cuspFunction_const]
    exact analyticAt_const
  · rw [TauCeti.UpperHalfPlane.cuspFunction_const]

theorem add {h : ℝ} {f g : ℍ → ℂ} {a b : ℂ}
    (hf : HasAnalyticCuspValue h f a) (hg : HasAnalyticCuspValue h g b) :
    HasAnalyticCuspValue h (f + g) (a + b) := by
  have hcusp := UpperHalfPlane.cuspFunction_add hf.analytic.continuousAt
    hg.analytic.continuousAt
  constructor
  · rw [hcusp]
    exact hf.analytic.add hg.analytic
  · rw [hcusp]
    simp only [Pi.add_apply, hf.value, hg.value]

theorem sub {h : ℝ} {f g : ℍ → ℂ} {a b : ℂ}
    (hf : HasAnalyticCuspValue h f a) (hg : HasAnalyticCuspValue h g b) :
    HasAnalyticCuspValue h (f - g) (a - b) := by
  have hcusp := UpperHalfPlane.cuspFunction_sub hf.analytic.continuousAt
    hg.analytic.continuousAt
  constructor
  · rw [hcusp]
    exact hf.analytic.sub hg.analytic
  · rw [hcusp]
    simp only [Pi.sub_apply, hf.value, hg.value]

theorem smul {h : ℝ} {f : ℍ → ℂ} {a : ℂ}
    (hf : HasAnalyticCuspValue h f a) (c : ℂ) :
    HasAnalyticCuspValue h (c • f) (c * a) := by
  have hcusp := UpperHalfPlane.cuspFunction_smul hf.analytic.continuousAt c
  constructor
  · rw [hcusp]
    exact hf.analytic.const_smul
  · rw [hcusp]
    simp only [Pi.smul_apply, smul_eq_mul, hf.value]

theorem mul {h : ℝ} {f g : ℍ → ℂ} {a b : ℂ}
    (hf : HasAnalyticCuspValue h f a) (hg : HasAnalyticCuspValue h g b) :
    HasAnalyticCuspValue h (f * g) (a * b) := by
  have hcusp := UpperHalfPlane.cuspFunction_mul hf.analytic.continuousAt
    hg.analytic.continuousAt
  constructor
  · rw [hcusp]
    exact hf.analytic.mul hg.analytic
  · rw [hcusp]
    simp only [Pi.mul_apply, hf.value, hg.value]

theorem finsetSum {ι : Type*} (h : ℝ) (s : Finset ι)
    (f : ι → ℍ → ℂ) (c : ι → ℂ)
    (hf : ∀ i ∈ s, HasAnalyticCuspValue h (f i) (c i)) :
    HasAnalyticCuspValue h (∑ i ∈ s, f i) (∑ i ∈ s, c i) := by
  classical
  induction s using Finset.induction with
  | empty =>
      change HasAnalyticCuspValue h (fun _ : ℍ ↦ (0 : ℂ)) 0
      exact const h 0
  | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (hf i (Finset.mem_insert_self i s)).add
        (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- The constant term of a Serre derivative is forced by the original analytic expansion.  The
normalized derivative tends to zero by the general Cauchy-estimate theorem, while `E₂` tends to
one.  Modularity supplies analyticity of the resulting coefficient; no final Laurent coefficient
is assumed. -/
theorem serreDerivative_of_weak
    {Γ : Subgroup (GL (Fin 2) ℝ)} (hΓ : Γ ≤ 𝒮ℒ)
    {h : ℝ} (hh : 0 < h) (hperiod : h ∈ Γ.strictPeriods)
    {w : ℤ} {f : ℍ → ℂ} {c : ℂ} (hf : HasAnalyticCuspValue h f c)
    (hweak : IsWeakModularCoefficient Γ w f) :
    HasAnalyticCuspValue h (serreDerivative w f) (-((w : ℂ) * 12⁻¹) * c) := by
  obtain ⟨F, rfl⟩ := hweak
  let G : ModularForm Γ (w + 2) := serreDerivativeMF w F hΓ
  have hFper : Function.Periodic ((F : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) h :=
    SlashInvariantFormClass.periodic_comp_ofComplex F hperiod
  have hGper : Function.Periodic ((G : ℍ → ℂ) ∘ UpperHalfPlane.ofComplex) h :=
    SlashInvariantFormClass.periodic_comp_ofComplex G hperiod
  have hGan : AnalyticAt ℂ (UpperHalfPlane.cuspFunction h (G : ℍ → ℂ)) 0 :=
    ModularFormClass.analyticAt_cuspFunction_zero G hh hperiod
  have hFlim : Filter.Tendsto (F : ℍ → ℂ) atImInfty
      (𝓝 (UpperHalfPlane.cuspFunction h (F : ℍ → ℂ) 0)) := by
    exact (hf.analytic.continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty hh)).congr fun τ ↦
        UpperHalfPlane.eq_cuspFunction τ hh.ne' hFper
  rw [hf.value] at hFlim
  have hSerre : Filter.Tendsto (serreDerivative w (F : ℍ → ℂ)) atImInfty
      (𝓝 (-((w : ℂ) * 12⁻¹) * c)) := by
    simpa [serreDerivative_eq] using
      (isZeroAtImInfty_normalizedDerivOfComplex F.holo'
          (hFlim.isBigO_one ℝ)).sub
        ((EisensteinSeries.tendsto_E2_atImInfty.const_mul ((w : ℂ) * 12⁻¹)).mul hFlim)
  have hGlim : Filter.Tendsto (serreDerivative w (F : ℍ → ℂ)) atImInfty
      (𝓝 (UpperHalfPlane.cuspFunction h (serreDerivative w (F : ℍ → ℂ)) 0)) := by
    have hlim := (hGan.continuousAt.tendsto.comp
      (UpperHalfPlane.qParam_tendsto_atImInfty hh)).congr fun τ ↦
        UpperHalfPlane.eq_cuspFunction τ hh.ne' hGper
    simpa only [G, coe_serreDerivativeMF] using hlim
  constructor
  · simpa [G] using hGan
  · exact tendsto_nhds_unique hGlim hSerre

end HasAnalyticCuspValue

/-- The independently supplied expansions are only those of the original second-order
coefficients.  Their constants are fixed by the two original indicial roots. -/
def HasSymmetricPowerCuspCoefficientExpansions (h : ℝ) (k α β : ℂ)
    (b₁ b₀ : ℍ → ℂ) : Prop :=
  HasAnalyticCuspValue h b₁ (symmetricPowerCuspBOne k α β) ∧
    HasAnalyticCuspValue h b₀ (symmetricPowerCuspBZero k α β)

/-- Actual derivative and product specialization carries the original two coefficient expansions
through every row of the universal three-band recursion. -/
theorem hasAnalyticCuspValue_symmetricPowerRecursionCoeff
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    {h : ℝ} (hh : 0 < h) (hperiod : h ∈ Γ.strictPeriods)
    (n : ℕ) {k α β : ℂ} {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀)
    (hexp : HasSymmetricPowerCuspCoefficientExpansions h k α β b₁ b₀)
    (r j : ℕ) :
    HasAnalyticCuspValue h (symmetricPowerRecursionCoeff n b₁ b₀ r j)
      (symmetricPowerCuspRecursionCoeff n k α β r j) := by
  induction r generalizing j with
  | zero =>
      simp only [symmetricPowerRecursionCoeff, symmetricPowerCuspRecursionCoeff]
      by_cases hj : j = 0
      · simp only [hj, ↓reduceIte]
        change HasAnalyticCuspValue h (fun _ : ℍ ↦ (1 : ℂ)) 1
        exact HasAnalyticCuspValue.const h 1
      · simp only [hj, ↓reduceIte]
        change HasAnalyticCuspValue h (fun _ : ℍ ↦ (0 : ℂ)) 0
        exact HasAnalyticCuspValue.const h 0
  | succ r ih =>
      have hcur := ih j
      have hprev := ih (j - 1)
      have hnext := ih (j + 1)
      have hwcur := symmetricPowerRecursionCoeff_isWeakModularCoefficient
        hΓ n r j hb₁ hb₀
      have hderiv := hcur.serreDerivative_of_weak hΓ hh hperiod hwcur
      have hshift : HasAnalyticCuspValue h
          (if 0 < j then
            ((n - (j - 1) : ℕ) : ℂ) • symmetricPowerRecursionCoeff n b₁ b₀ r (j - 1)
          else 0)
          (if 0 < j then
            ((n - (j - 1) : ℕ) : ℂ) * symmetricPowerCuspRecursionCoeff n k α β r (j - 1)
          else 0) := by
        split_ifs with hj
        · exact hprev.smul _
        · change HasAnalyticCuspValue h (fun _ : ℍ ↦ (0 : ℂ)) 0
          exact HasAnalyticCuspValue.const h 0
      have hb₁term := (hexp.1.mul hcur).smul (j : ℂ)
      have hb₀term := (hexp.2.mul hnext).smul (j + 1 : ℂ)
      convert ((hderiv.add hshift).sub hb₁term).sub hb₀term using 1
      all_goals
        simp only [symmetricPowerRecursionCoeff, symmetricPowerCuspRecursionCoeff, mul_assoc]
      push_cast
      ring

/-- Descending triangular elimination specializes the actual coefficients to the cusp coefficients.
This is the missing bridge from the original `b₁,b₀` expansions to the final operator. -/
theorem hasAnalyticCuspValue_symmetricPowerEliminationCoeff
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    {h : ℝ} (hh : 0 < h) (hperiod : h ∈ Γ.strictPeriods)
    (n : ℕ) {k α β : ℂ} {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀)
    (hexp : HasSymmetricPowerCuspCoefficientExpansions h k α β b₁ b₀)
    (l : Fin (n + 1)) :
    HasAnalyticCuspValue h (symmetricPowerEliminationCoeff n b₁ b₀ l)
      (symmetricPowerCuspEliminationCoeff n k α β l) := by
  classical
  have hrec (r j : ℕ) := hasAnalyticCuspValue_symmetricPowerRecursionCoeff
    hΓ hh hperiod n hb₁ hb₀ hexp r j
  have solve (i : Fin (n + 1))
      (higher : ∀ r : Fin (n + 1), i < r →
        HasAnalyticCuspValue h (symmetricPowerEliminationCoeff n b₁ b₀ r)
          (symmetricPowerCuspEliminationCoeff n k α β r)) :
      HasAnalyticCuspValue h (symmetricPowerEliminationCoeff n b₁ b₀ i)
        (symmetricPowerCuspEliminationCoeff n k α β i) := by
    have htop := hrec (n + 1) i
    have hterm (r : Fin (n + 1)) (hri : r ≠ i) :
        HasAnalyticCuspValue h
          (symmetricPowerEliminationCoeff n b₁ b₀ r *
            symmetricPowerRecursionCoeff n b₁ b₀ r i)
          (symmetricPowerCuspEliminationCoeff n k α β r *
            symmetricPowerCuspRecursionCoeff n k α β r i) := by
      by_cases hrlt : r < i
      · rw [symmetricPowerRecursionCoeff_eq_zero_of_lt hrlt,
          symmetricPowerCuspRecursionCoeff_eq_zero_of_lt hrlt]
        simp only [mul_zero]
        rw [show (0 : ℍ → ℂ) = fun _ : ℍ ↦ 0 by rfl]
        exact HasAnalyticCuspValue.const h 0
      · have hilt : i < r := lt_of_le_of_ne (le_of_not_gt hrlt) hri.symm
        exact (higher r hilt).mul (hrec r i)
    have htail := HasAnalyticCuspValue.finsetSum h (Finset.univ.erase i)
      (fun r ↦ symmetricPowerEliminationCoeff n b₁ b₀ r *
        symmetricPowerRecursionCoeff n b₁ b₀ r i)
      (fun r ↦ symmetricPowerCuspEliminationCoeff n k α β r *
        symmetricPowerCuspRecursionCoeff n k α β r i)
      (fun r hr ↦ hterm r (Finset.ne_of_mem_erase hr))
    have hfac : (n.descFactorial (i : ℕ) : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.descFactorial_pos.mpr (Nat.lt_succ_iff.mp i.isLt)).ne'
    have heq : symmetricPowerEliminationCoeff n b₁ b₀ i =
        (-((n.descFactorial (i : ℕ) : ℂ)⁻¹) •
          (symmetricPowerRecursionCoeff n b₁ b₀ (n + 1) i +
            ∑ r ∈ Finset.univ.erase i,
              symmetricPowerEliminationCoeff n b₁ b₀ r *
                symmetricPowerRecursionCoeff n b₁ b₀ r i)) := by
      funext z
      have hrow := symmetricPowerEliminationCoeff_row n b₁ b₀ i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      rw [symmetricPowerRecursionCoeff_diagonal (Nat.lt_succ_iff.mp i.isLt)] at hrow
      have hrowz := congrFun hrow z
      simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply] at hrowz ⊢
      simp only [Pi.zero_apply] at hrowz
      field_simp [hfac]
      ring_nf at hrowz ⊢
      linear_combination hrowz
    have heqC : symmetricPowerCuspEliminationCoeff n k α β i =
        -((n.descFactorial (i : ℕ) : ℂ)⁻¹) *
          (symmetricPowerCuspRecursionCoeff n k α β (n + 1) i +
            ∑ r ∈ Finset.univ.erase i,
              symmetricPowerCuspEliminationCoeff n k α β r *
                symmetricPowerCuspRecursionCoeff n k α β r i) := by
      have hrow := symmetricPowerCuspEliminationCoeff_row n k α β i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hrow
      rw [symmetricPowerCuspRecursionCoeff_diagonal
        (Nat.lt_succ_iff.mp i.isLt)] at hrow
      field_simp [hfac]
      ring_nf at hrow ⊢
      linear_combination hrow
    rw [heq, heqC]
    simpa only [smul_eq_mul] using
      (htop.add htail).smul (-((n.descFactorial (i : ℕ) : ℂ)⁻¹))
  generalize hd : n - (l : ℕ) = d
  induction d using Nat.strong_induction_on generalizing l with
  | ind d ih =>
      apply solve l
      intro r hlr
      apply ih (n - (r : ℕ))
      · omega
      · rfl

/-- The final Laurent constants are a theorem from the original analytic expansions, the actual
Serre derivative/product recursion, and canonical triangular elimination. -/
theorem symmetricPowerEliminationCoeff_laurentCoeffZero
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    {h : ℝ} (hh : 0 < h) (hperiod : h ∈ Γ.strictPeriods)
    (n : ℕ) {k α β : ℂ} {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀)
    (hexp : HasSymmetricPowerCuspCoefficientExpansions h k α β b₁ b₀)
    (l : Fin (n + 1)) :
    (TauCeti.UpperHalfPlane.laurentQExpansion h
      (symmetricPowerEliminationCoeff n b₁ b₀ l)).coeff 0 =
        symmetricPowerCuspEliminationCoeff n k α β l :=
  (hasAnalyticCuspValue_symmetricPowerEliminationCoeff
    hΓ hh hperiod n hb₁ hb₀ hexp l).laurentCoeffZero

/-- Original analytic coefficient expansions turn the actual indicial polynomial into the
universal cusp/Euler polynomial. -/
theorem canonical_indicialPolynomial_eq_cuspPolynomial
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    {n : ℕ} {h : ℝ} (hh : 0 < h) (hperiod : h ∈ Γ.strictPeriods)
    {k α β : ℂ} {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀)
    (hexp : HasSymmetricPowerCuspCoefficientExpansions h k α β b₁ b₀) :
    (canonicalSymmetricPowerOperator n b₁ b₀).indicialPolynomialAtInfinity h ((n : ℂ) * k) =
      symmetricPowerCuspPolynomial n k α β := by
  rw [canonicalSymmetricPowerOperator_indicialPolynomialAtInfinity_eq,
    symmetricPowerCuspPolynomial]
  apply congrArg (serreIndicialIteratePolynomial ((n : ℂ) * k) (n + 1) + ·)
  apply Finset.sum_congr rfl
  intro l _
  rw [symmetricPowerEliminationCoeff_laurentCoeffZero
    hΓ hh hperiod n hb₁ hb₀ hexp l]

/-- Independently supplied original analytic expansions give the desired actual indicial
polynomial; the cusp factorization itself was derived above from the universal recursion. -/
theorem canonical_indicialPolynomial_eq_symmetricPowerIndicialPolynomial
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    {n : ℕ} {h : ℝ} (hh : 0 < h) (hperiod : h ∈ Γ.strictPeriods)
    {k α β : ℂ} {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀)
    (hexp : HasSymmetricPowerCuspCoefficientExpansions h k α β b₁ b₀) :
    (canonicalSymmetricPowerOperator n b₁ b₀).indicialPolynomialAtInfinity h ((n : ℂ) * k) =
      symmetricPowerIndicialPolynomial n α β := by
  rw [canonical_indicialPolynomial_eq_cuspPolynomial
    hΓ hh hperiod hb₁ hb₀ hexp, symmetricPowerCuspPolynomial_eq_indicial]

/-- The actual indicial roots, as a multiset, retain all repeated symmetric-power exponents. -/
theorem canonical_indicialPolynomial_roots
    {Γ : Subgroup (GL (Fin 2) ℝ)} [Γ.HasDetOne] (hΓ : Γ ≤ 𝒮ℒ)
    {n : ℕ} {h : ℝ} (hh : 0 < h) (hperiod : h ∈ Γ.strictPeriods)
    {k α β : ℂ} {b₁ b₀ : ℍ → ℂ}
    (hb₁ : IsWeakModularCoefficient Γ 2 b₁)
    (hb₀ : IsWeakModularCoefficient Γ 4 b₀)
    (hexp : HasSymmetricPowerCuspCoefficientExpansions h k α β b₁ b₀) :
    ((canonicalSymmetricPowerOperator n b₁ b₀).indicialPolynomialAtInfinity
      h ((n : ℂ) * k)).roots = symmetricPowerIndicialRoots n α β := by
  rw [canonical_indicialPolynomial_eq_symmetricPowerIndicialPolynomial
    hΓ hh hperiod hb₁ hb₀ hexp, symmetricPowerIndicialPolynomial_roots]

end

end ModularForm

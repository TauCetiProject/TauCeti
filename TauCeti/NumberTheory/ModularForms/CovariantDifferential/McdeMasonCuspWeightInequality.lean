/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The Mason cusp-weight inequality for covariant jets

This file isolates the two inputs in the determinant argument.  A semisimple cusp jet records
the actual jet functions together with normally convergent, nonnegative-index power series after
removing the common shift in each row.  A determinant-character datum records the actual
Wronskian transformation law and an independently supplied exponent killing that character.

No irreducibility, distinctness of cusp shifts, finite image, or inferred character order is used.
-/

public noncomputable section

open scoped Manifold Matrix MatrixGroups ModularForm UpperHalfPlane
open Complex Matrix UpperHalfPlane

namespace TauCeti
namespace ModularForm
namespace MCDE

/-- The standard level-one parameter `q = exp (2 π i τ)`. -/
noncomputable def qParam (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (τ : ℂ))

/-- The fractional cusp factor belonging to a rational shift. -/
noncomputable def shiftFactor (r : ℚ) (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (τ : ℂ))

/-- Actual covariant jets with a normally convergent semisimple cusp expansion.  The power series
indices are natural numbers, so negative integer indices are excluded by construction. -/
structure SemisimpleCuspJets (s : ℕ) where
  /-- The matrix of holomorphic jet functions. -/
  jet : Matrix (Fin s) (Fin s) (ℍ → ℂ)
  /-- The rational cusp shift attached to each row. -/
  shift : Fin s → ℚ
  shift_nonneg : ∀ i, 0 ≤ shift i
  shift_lt_one : ∀ i, shift i < 1
  /-- The coefficients of the unshifted power series for each jet entry. -/
  coeff : Matrix (Fin s) (Fin s) (ℕ → ℂ)
  summable_norm : ∀ i j τ, Summable (fun n ↦ ‖coeff i j n * qParam τ ^ n‖)
  expansion : ∀ i j τ, jet i j τ =
    shiftFactor (shift i) τ * ∑' n, coeff i j n * qParam τ ^ n

variable {s : ℕ}

private theorem hasSum_coeff_finset_prod {ι : Type*}
    (u : Finset ι) (f : ι → PowerSeries ℂ) (z : ℂ)
    (hf : ∀ i ∈ u, Summable (fun n ↦ ‖PowerSeries.coeff n (f i) * z ^ n‖)) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (∏ i ∈ u, f i) * z ^ n‖) ∧
      HasSum (fun n ↦ PowerSeries.coeff n (∏ i ∈ u, f i) * z ^ n)
        (∏ i ∈ u, ∑' n, PowerSeries.coeff n (f i) * z ^ n) := by
  classical
  induction u using Finset.induction_on with
  | empty =>
      have hterm (n : ℕ) :
          PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n =
            if n = 0 then 1 else 0 := by
        split_ifs with hn
        · subst n; simp
        · simp [PowerSeries.coeff_one, hn]
      have hnorm (n : ℕ) :
          ‖PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n‖ =
            if n = 0 then (1 : ℝ) else 0 := by
        rw [hterm]
        split_ifs <;> simp
      have hs : Summable
          (fun n ↦ ‖PowerSeries.coeff n (1 : PowerSeries ℂ) * z ^ n‖) :=
        (hasSum_ite_eq 0 (1 : ℝ)).summable.congr (fun n ↦ (hnorm n).symm)
      constructor
      · simpa using hs
      · apply hs.of_norm.hasSum_iff.mpr
        rw [tsum_congr hterm]
        exact (hasSum_ite_eq 0 (1 : ℂ)).tsum_eq
  | @insert i u hi ih =>
      have hai := hf i (Finset.mem_insert_self i u)
      have hrest := ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
      let a : ℕ → ℂ := fun n ↦ PowerSeries.coeff n (f i) * z ^ n
      let b : ℕ → ℂ := fun n ↦ PowerSeries.coeff n (∏ j ∈ u, f j) * z ^ n
      let c : ℕ → ℂ := fun n ↦ ∑ pq ∈ Finset.antidiagonal n, a pq.1 * b pq.2
      have hcNorm : Summable (fun n ↦ ‖c n‖) :=
        summable_norm_sum_mul_antidiagonal_of_summable_norm hai hrest.1
      have hcSum : HasSum c ((∑' n, a n) * ∑' n, b n) := by
        have heq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hai hrest.1
        rw [heq]
        exact hcNorm.of_norm.hasSum
      have hterm (n : ℕ) :
          PowerSeries.coeff n (f i * ∏ j ∈ u, f j) * z ^ n = c n := by
        rw [PowerSeries.coeff_mul, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro pq hpq
        have hpq' : pq.1 + pq.2 = n := Finset.mem_antidiagonal.mp hpq
        rw [← hpq', pow_add]
        simp only [a, b]
        ring
      rw [Finset.prod_insert hi, Finset.prod_insert hi]
      have htarget : Summable
          (fun n ↦ PowerSeries.coeff n (f i * ∏ j ∈ u, f j) * z ^ n) :=
        hcNorm.of_norm.congr (fun n ↦ (hterm n).symm)
      refine ⟨hcNorm.congr (fun n ↦ congrArg norm (hterm n).symm), ?_⟩
      have hbEq : (∑' n, b n) = ∏ j ∈ u, ∑' n, PowerSeries.coeff n (f j) * z ^ n :=
        hrest.2.tsum_eq
      rw [hbEq] at hcSum
      apply htarget.hasSum_iff.mpr
      rw [tsum_congr hterm, hcSum.tsum_eq]

theorem SemisimpleCuspJets.summable (E : SemisimpleCuspJets s) (i j) (τ : ℍ) :
    Summable (fun n ↦ E.coeff i j n * qParam τ ^ n) :=
  (E.summable_norm i j τ).of_norm

/-- The formal power series of each unshifted jet component. -/
noncomputable def SemisimpleCuspJets.coreSeries (E : SemisimpleCuspJets s) :
    Matrix (Fin s) (Fin s) (PowerSeries ℂ) :=
  fun i j ↦ PowerSeries.mk (E.coeff i j)

/-- The single ordinary power series obtained by taking the determinant formally. -/
noncomputable def SemisimpleCuspJets.determinantSeries (E : SemisimpleCuspJets s) :
    PowerSeries ℂ :=
  Matrix.det E.coreSeries

/-- The matrix obtained by evaluating the unshifted jet power series. -/
noncomputable def SemisimpleCuspJets.coreValue (E : SemisimpleCuspJets s) (τ : ℍ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ ∑' n, E.coeff i j n * qParam τ ^ n

private theorem SemisimpleCuspJets.determinantSeries_converges
    (E : SemisimpleCuspJets s) (τ : ℍ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n E.determinantSeries * qParam τ ^ n‖) ∧
      HasSum (fun n ↦ PowerSeries.coeff n E.determinantSeries * qParam τ ^ n)
        (Matrix.det (E.coreValue τ)) := by
  let p : Equiv.Perm (Fin s) → PowerSeries ℂ := fun σ ↦
    ∏ i, E.coreSeries (σ i) i
  let sgn : Equiv.Perm (Fin s) → ℂ := fun σ ↦
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
  have hpData (σ : Equiv.Perm (Fin s)) := hasSum_coeff_finset_prod Finset.univ
    (fun i ↦ E.coreSeries (σ i) i) (qParam τ)
    (fun i _ ↦ by simpa [SemisimpleCuspJets.coreSeries] using E.summable_norm (σ i) i τ)
  have hp (σ : Equiv.Perm (Fin s)) :
      HasSum (fun n ↦ PowerSeries.coeff n (p σ) * qParam τ ^ n)
        (∏ i, E.coreValue τ (σ i) i) := by
    simpa [p, SemisimpleCuspJets.coreSeries, SemisimpleCuspJets.coreValue] using (hpData σ).2
  have hpNorm (σ : Equiv.Perm (Fin s)) :
      Summable (fun n ↦ ‖PowerSeries.coeff n (p σ) * qParam τ ^ n‖) := by
    simpa [p, SemisimpleCuspJets.coreSeries] using (hpData σ).1
  have hall : HasSum
      (fun n ↦ ∑ σ : Equiv.Perm (Fin s),
        sgn σ * PowerSeries.coeff n (p σ) * qParam τ ^ n)
      (∑ σ : Equiv.Perm (Fin s), sgn σ * ∏ i, E.coreValue τ (σ i) i) := by
    exact hasSum_sum fun σ _ ↦ by
      simpa [mul_assoc] using (hp σ).mul_left (sgn σ)
  have hterm (n : ℕ) :
      PowerSeries.coeff n E.determinantSeries * qParam τ ^ n =
        ∑ σ : Equiv.Perm (Fin s),
          sgn σ * PowerSeries.coeff n (p σ) * qParam τ ^ n := by
    rw [SemisimpleCuspJets.determinantSeries, Matrix.det_apply']
    simp only [map_sum, PowerSeries.coeff_intCast_mul, p, sgn]
    rw [Finset.sum_mul]
  have hsignedNorm (σ : Equiv.Perm (Fin s)) : Summable (fun n ↦
      ‖sgn σ * PowerSeries.coeff n (p σ) * qParam τ ^ n‖) := by
    simpa [norm_mul, mul_assoc] using (hpNorm σ).mul_left ‖sgn σ‖
  have hmajor : Summable (fun n ↦ ∑ σ : Equiv.Perm (Fin s),
      ‖sgn σ * PowerSeries.coeff n (p σ) * qParam τ ^ n‖) :=
    summable_sum fun σ _ ↦ hsignedNorm σ
  have hallNorm : Summable (fun n ↦ ‖∑ σ : Equiv.Perm (Fin s),
      sgn σ * PowerSeries.coeff n (p σ) * qParam τ ^ n‖) :=
    hmajor.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sum_le _ _)
  have htargetNorm : Summable
      (fun n ↦ ‖PowerSeries.coeff n E.determinantSeries * qParam τ ^ n‖) :=
    hallNorm.congr (fun n ↦ congrArg norm (hterm n).symm)
  have htarget : Summable
      (fun n ↦ PowerSeries.coeff n E.determinantSeries * qParam τ ^ n) :=
    htargetNorm.of_norm
  refine ⟨htargetNorm, htarget.hasSum_iff.mpr ?_⟩
  rw [tsum_congr hterm]
  simpa [sgn, Matrix.det_apply'] using hall.tsum_eq

/-- The formal determinant series is normally convergent at every supplied cusp parameter. -/
theorem SemisimpleCuspJets.summableNorm_determinantSeries
    (E : SemisimpleCuspJets s) (τ : ℍ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n E.determinantSeries * qParam τ ^ n‖) :=
  (E.determinantSeries_converges τ).1

/-- Normal convergence of the component expansions justifies all finite Cauchy products in the
Leibniz determinant, producing an actual ordinary power-series expansion. -/
theorem SemisimpleCuspJets.hasSum_determinantSeries (E : SemisimpleCuspJets s) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n E.determinantSeries * qParam τ ^ n)
      (Matrix.det (E.coreValue τ)) :=
  (E.determinantSeries_converges τ).2

/-- Raising the ordinary determinant series to the character-killing exponent keeps a normally
convergent Cauchy product. -/
theorem SemisimpleCuspJets.determinantSeries_pow_converges
    (E : SemisimpleCuspJets s) (t : ℕ) (τ : ℍ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (E.determinantSeries ^ t) * qParam τ ^ n‖) ∧
      HasSum (fun n ↦ PowerSeries.coeff n (E.determinantSeries ^ t) * qParam τ ^ n)
        (Matrix.det (E.coreValue τ) ^ t) := by
  have h := hasSum_coeff_finset_prod (Finset.range t) (fun _ ↦ E.determinantSeries)
    (qParam τ) (fun _ _ ↦ E.summableNorm_determinantSeries τ)
  have hdet : (∑' n, PowerSeries.coeff n E.determinantSeries * qParam τ ^ n) =
      Matrix.det (E.coreValue τ) := (E.hasSum_determinantSeries τ).tsum_eq
  simpa [Finset.prod_const, hdet] using h

/-- The shifted determinant power series whose initial degree is the integral total shift. -/
noncomputable def SemisimpleCuspJets.shiftedDeterminantSeries
    (E : SemisimpleCuspJets s) (t m : ℕ) : PowerSeries ℂ :=
  PowerSeries.X ^ m * E.determinantSeries ^ t

/-- Evaluating the shifted determinant power series gives `q^m` times the actual determinant
power.  No leading coefficient of the determinant series is assumed nonzero. -/
theorem SemisimpleCuspJets.hasSum_shiftedDeterminantSeries
    (E : SemisimpleCuspJets s) (t m : ℕ) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (E.shiftedDeterminantSeries t m) * qParam τ ^ n)
      (qParam τ ^ m * Matrix.det (E.coreValue τ) ^ t) := by
  let Xpow : PowerSeries ℂ := PowerSeries.X ^ m
  have hXterm (n : ℕ) :
      PowerSeries.coeff n Xpow * qParam τ ^ n = if n = m then qParam τ ^ m else 0 := by
    simp only [Xpow, PowerSeries.coeff_X_pow]
    split_ifs with hn
    · subst n; simp
    · simp
  have hXnorm : Summable
      (fun n ↦ ‖PowerSeries.coeff n Xpow * qParam τ ^ n‖) := by
    exact (hasSum_ite_eq m ‖qParam τ ^ m‖).summable.congr
      (fun n ↦ by rw [hXterm]; split_ifs <;> simp)
  have hXsum : HasSum (fun n ↦ PowerSeries.coeff n Xpow * qParam τ ^ n) (qParam τ ^ m) := by
    exact (hasSum_ite_eq m (qParam τ ^ m)).congr_fun (fun n ↦ hXterm n)
  let Ppow : PowerSeries ℂ := E.determinantSeries ^ t
  have hP := E.determinantSeries_pow_converges t τ
  have hprod := hasSum_coeff_finset_prod (Finset.univ : Finset (Fin 2))
    ![Xpow, Ppow] (qParam τ) (by
      intro i _
      fin_cases i
      · exact hXnorm
      · exact hP.1)
  simpa [SemisimpleCuspJets.shiftedDeterminantSeries, Xpow, Ppow,
    Fin.prod_univ_two, hXsum.tsum_eq, hP.2.tsum_eq] using hprod.2

/-- The actual determinant of the supplied covariant jet matrix. -/
noncomputable def SemisimpleCuspJets.wronskian (E : SemisimpleCuspJets s) (τ : ℍ) : ℂ :=
  Matrix.det (fun i j ↦ E.jet i j τ)

/-- The determinant has the sum of the row shifts as its exponential prefactor.  Since the
remaining factor is a determinant power series, cancellation of any number of leading
coefficients is allowed. -/
theorem SemisimpleCuspJets.wronskian_expansion (E : SemisimpleCuspJets s) (τ : ℍ) :
    E.wronskian τ =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ) * (τ : ℂ)) *
        Matrix.det (E.coreValue τ) := by
  let D : Matrix (Fin s) (Fin s) ℂ := diagonal (fun i ↦ shiftFactor (E.shift i) τ)
  have hmatrix : (fun i j ↦ E.jet i j τ) = D * E.coreValue τ := by
    ext i j
    simp [D, SemisimpleCuspJets.coreValue, E.expansion]
  rw [SemisimpleCuspJets.wronskian, hmatrix, det_mul, det_diagonal]
  congr 1
  simp only [shiftFactor, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Translation by one multiplies the actual determinant by the exponential of the total row
shift.  This is derived from the supplied convergent expansions, not assumed as character data. -/
theorem SemisimpleCuspJets.wronskian_translate (E : SemisimpleCuspJets s) (τ : ℍ) :
    E.wronskian ((1 : ℝ) +ᵥ τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ)) * E.wronskian τ := by
  have hq : qParam ((1 : ℝ) +ᵥ τ) = qParam τ := by
    rw [qParam, qParam, UpperHalfPlane.coe_vadd]
    change Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) + (τ : ℂ))) = _
    rw [show 2 * Real.pi * Complex.I * ((1 : ℂ) + (τ : ℂ)) =
      2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I * (τ : ℂ) by ring]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hcore : E.coreValue ((1 : ℝ) +ᵥ τ) = E.coreValue τ := by
    ext i j
    unfold SemisimpleCuspJets.coreValue
    rw [hq]
  rw [E.wronskian_expansion, E.wronskian_expansion, hcore]
  rw [UpperHalfPlane.coe_vadd]
  change Complex.exp
    (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ) * ((1 : ℂ) + (τ : ℂ))) * _ = _
  rw [show 2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ) *
      ((1 : ℂ) + (τ : ℂ)) =
      2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ) +
        2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ) * (τ : ℂ) by ring]
  rw [Complex.exp_add]
  ring

/-- Every unshifted component is represented by its supplied normally convergent series. -/
theorem SemisimpleCuspJets.hasSum_coreValue (E : SemisimpleCuspJets s) (i j) (τ : ℍ) :
    HasSum (fun n ↦ E.coeff i j n * qParam τ ^ n) (E.coreValue τ i j) := by
  exact (E.summable i j τ).hasSum

/-- Actual covariant jet columns.  Column `j` has supplied weight `k + 2j`, while `rho`
accounts for the common component transformation on the left. -/
structure CovariantJets (s : ℕ) (k : ℤ) where
  /-- The matrix of covariant jet functions. -/
  jet : Matrix (Fin s) (Fin s) (ℍ → ℂ)
  /-- The representation governing the jet transformation law. -/
  rho : GL (Fin 2) ℝ → Matrix (Fin s) (Fin s) ℂ
  covariance : ∀ A : GL (Fin 2) ℝ,
    A ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) → ∀ τ,
      ((fun i j ↦ jet i j (A • τ)) : Matrix (Fin s) (Fin s) ℂ) =
        fun i j ↦ (∑ l, rho A i l * jet l j τ) *
          denom A τ ^ (k + 2 * (j : ℤ))

/-- The determinant of the actual covariant jet matrix. -/
noncomputable def CovariantJets.wronskian {k : ℤ} (J : CovariantJets s k) (τ : ℍ) : ℂ :=
  Matrix.det (fun i j ↦ J.jet i j τ)

lemma sum_covariantJet_weights (s : ℕ) (k : ℤ) :
    (∑ j : Fin s, (k + 2 * (j : ℤ))) = (s : ℤ) * (k + (s : ℤ) - 1) := by
  induction s generalizing k with
  | zero => simp
  | succ s ih =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, Int.ofNat_zero, mul_zero, add_zero]
      have htail : (∑ j : Fin s, (k + 2 * (j.succ : ℤ))) =
          (s : ℤ) * ((k + 2) + (s : ℤ) - 1) := by
        calc
          (∑ j : Fin s, (k + 2 * (j.succ : ℤ))) =
              ∑ j : Fin s, ((k + 2) + 2 * (j : ℤ)) := by
                apply Finset.sum_congr rfl
                intro j _
                simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]
                ring
          _ = (s : ℤ) * ((k + 2) + (s : ℤ) - 1) := ih (k + 2)
      rw [htail]
      push_cast
      ring

/-- Taking determinants of the supplied jet covariance gives the expected scalar covariance
with character `det rho` and weight `s (k + s - 1)`. -/
theorem CovariantJets.wronskian_transform {k : ℤ} (J : CovariantJets s k)
    (A : GL (Fin 2) ℝ) (hA : A ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))) (τ : ℍ) :
    J.wronskian (A • τ) = (J.rho A).det *
      denom A τ ^ ((s : ℤ) * (k + (s : ℤ) - 1)) * J.wronskian τ := by
  let M : Matrix (Fin s) (Fin s) ℂ := fun i j ↦ J.jet i j τ
  let R : Matrix (Fin s) (Fin s) ℂ := J.rho A
  let D : Matrix (Fin s) (Fin s) ℂ :=
    diagonal (fun j ↦ denom A τ ^ (k + 2 * (j : ℤ)))
  have hmatrix : (fun i j ↦ J.jet i j (A • τ)) = (R * M) * D := by
    rw [J.covariance A hA τ]
    ext i j
    rw [Matrix.mul_diagonal]
    congr 1
  rw [CovariantJets.wronskian, hmatrix, det_mul, det_mul, det_diagonal]
  have hdenom : (∏ j : Fin s, (denom A τ : ℂ) ^ (k + 2 * (j : ℤ))) =
      (denom A τ : ℂ) ^ ((s : ℤ) * (k + (s : ℤ) - 1)) := by
    rw [← sum_covariantJet_weights]
    have hprod (u : Finset (Fin s)) :
        u.prod (fun j ↦ (denom A τ : ℂ) ^ (k + 2 * (j : ℤ))) =
          (denom A τ : ℂ) ^ u.sum (fun j ↦ k + 2 * (j : ℤ)) := by
      induction u using Finset.induction_on with
      | empty => simp
      | @insert j u hj ih =>
          rw [Finset.prod_insert hj, Finset.sum_insert hj, ih]
          exact (zpow_add₀ (denom_ne_zero A τ) _ _).symm
    simpa using hprod Finset.univ
  rw [hdenom]
  dsimp [R, M]
  rw [CovariantJets.wronskian]
  ring

/-- Transformation data for an actual determinant carrying a possibly nontrivial character. -/
structure DeterminantCharacterData (K : ℤ) (t : ℕ) where
  /-- The determinant function to which the scalar transformation law applies. -/
  W : ℍ → ℂ
  /-- The scalar character occurring in the determinant transformation law. -/
  character : GL (Fin 2) ℝ → ℂ
  covariance : ∀ γ : GL (Fin 2) ℝ, γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) →
    W ∣[K] γ = character γ • W
  killed : ∀ γ : GL (Fin 2) ℝ, γ ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) → character γ ^ t = 1
  holomorphic_pow : MDiff (W ^ t)
  bounded_pow : ∀ {c : OnePoint ℝ}
    (_hc : IsCusp c (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))), c.IsBoundedAt (W ^ t) (t * K)

/-- Build the determinant-character data directly from actual covariant jets. -/
noncomputable def CovariantJets.determinantCharacterData {k : ℤ} (J : CovariantJets s k)
    (t : ℕ) (hkilled : ∀ A, A ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) → (J.rho A).det ^ t = 1)
    (hholo : MDiff (J.wronskian ^ t))
    (hbdd : ∀ {c : OnePoint ℝ} (_hc : IsCusp c (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))),
      c.IsBoundedAt (J.wronskian ^ t) (t * ((s : ℤ) * (k + (s : ℤ) - 1)))) :
    DeterminantCharacterData ((s : ℤ) * (k + (s : ℤ) - 1)) t where
  W := J.wronskian
  character A := (J.rho A).det
  covariance A hA := by
    ext τ
    rw [_root_.ModularForm.slash_apply, J.wronskian_transform A hA]
    have hdetA : A.det = 1 := Subgroup.HasDetOne.det_eq hA
    simp [UpperHalfPlane.σ, hdetA]
    field_simp [denom_ne_zero]
  killed := hkilled
  holomorphic_pow := hholo
  bounded_pow := hbdd

/-- Killing the determinant character constructs an honest native level-one modular form. -/
@[expose]
noncomputable def DeterminantCharacterData.modularForm {K : ℤ} {t : ℕ}
    (D : DeterminantCharacterData K t) :
      _root_.ModularForm (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) (t * K) where
  toFun := D.W ^ t
  slash_action_eq' A hA := by
    rw [_root_.ModularForm.pow_slash]
    rw [D.covariance A hA]
    ext τ
    simp only [Pi.pow_apply, Pi.smul_apply, smul_eq_mul, mul_pow, D.killed A hA,
      one_mul, Subgroup.HasDetOne.det_eq hA]
    norm_num
  holo' := D.holomorphic_pow
  bdd_at_cusps' hc := D.bounded_pow hc

@[simp]
theorem DeterminantCharacterData.modularForm_apply {K : ℤ} {t : ℕ}
    (D : DeterminantCharacterData K t) (τ : ℍ) :
    (D.modularForm : _root_.ModularForm (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) (t * K)) τ =
      D.W τ ^ t := rfl

/-- Identifying the actual cusp jets with the covariant jets identifies their determinants. -/
theorem wronskian_eq_of_jet_eq {k : ℤ} (E : SemisimpleCuspJets s) (J : CovariantJets s k)
    (hjet : E.jet = J.jet) : E.wronskian = J.wronskian := by
  funext τ
  simp only [SemisimpleCuspJets.wronskian, CovariantJets.wronskian]
  rw [hjet]

/-- The determinant character at translation is forced by the actual semisimple cusp expansion.
The nonzero determinant is used only to cancel one actual value. -/
theorem CovariantJets.translation_character_of_cusp_expansion {k : ℤ}
    (E : SemisimpleCuspJets s) (J : CovariantJets s k) (hjet : E.jet = J.jet)
    (hW : J.wronskian ≠ 0) :
    (J.rho (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T)).det =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ)) := by
  let T : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T
  have hT : T ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨ModularGroup.T, rfl⟩
  have hEW := wronskian_eq_of_jet_eq E J hjet
  have hex : ∃ τ : ℍ, J.wronskian τ ≠ 0 := by
    by_contra h
    push Not at h
    exact hW (funext h)
  obtain ⟨τ, hτ⟩ := hex
  have htranslate : J.wronskian (T • τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ)) *
        J.wronskian τ := by
    change J.wronskian (ModularGroup.T • τ) = _
    rw [← hEW, UpperHalfPlane.modular_T_smul]
    exact E.wronskian_translate τ
  have hcov := J.wronskian_transform T hT τ
  rw [htranslate] at hcov
  apply mul_right_cancel₀ hτ
  simpa [T, UpperHalfPlane.denom, ModularGroup.coe_T, mul_assoc] using hcov.symm

/-- The translation phase being killed says exactly that the scaled sum of rational shifts is an
integer.  This is the only character-order consequence used below. -/
theorem exists_int_eq_of_exp_two_pi_I_eq_one {x : ℚ}
    (h : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1) :
    ∃ n : ℤ, x = n := by
  rcases Complex.exp_eq_one_iff.mp h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hc : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
    exact mul_ne_zero
      (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero))
      Complex.I_ne_zero
  have hx : (x : ℂ) = (n : ℂ) := by
    apply (mul_left_cancel₀ hc)
    calc
      (2 * Real.pi * Complex.I : ℂ) * (x : ℂ) =
          2 * Real.pi * Complex.I * (x : ℂ) := by ring
      _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
      _ = (2 * Real.pi * Complex.I : ℂ) * (n : ℂ) := by ring
  exact_mod_cast hx

/-- The independently supplied character-killing exponent makes the scaled total cusp shift
integral once the translation character is identified with its semisimple phase. -/
theorem DeterminantCharacterData.scaled_shift_integral {K : ℤ} {t : ℕ}
    (D : DeterminantCharacterData K t) (T : GL (Fin 2) ℝ)
    (hT : T ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))) (R : ℚ)
    (hcharacter : D.character T = Complex.exp (2 * Real.pi * Complex.I * (R : ℂ))) :
    ∃ n : ℤ, (t : ℚ) * R = n := by
  apply exists_int_eq_of_exp_two_pi_I_eq_one
  rw [show 2 * Real.pi * Complex.I * (((t : ℚ) * R : ℚ) : ℂ) =
      (t : ℂ) * (2 * Real.pi * Complex.I * (R : ℂ)) by push_cast; ring,
    Complex.exp_natCast_mul]
  simpa [hcharacter] using D.killed T hT

/-- The q-expansion of the native character-killed form is exactly the integral shift times the
power of the ordinary determinant series. -/
theorem DeterminantCharacterData.qExpansion_eq_shiftedDeterminantSeries {K : ℤ} {t m : ℕ}
    (D : DeterminantCharacterData K t) (E : SemisimpleCuspJets s)
    (hW : D.W = E.wronskian) (hm : (m : ℚ) = (t : ℚ) * ∑ i, E.shift i) :
    qExpansion 1 D.modularForm = E.shiftedDeterminantSeries t m := by
  have hphase (τ : ℍ) : E.wronskian τ ^ t =
      qParam τ ^ m * Matrix.det (E.coreValue τ) ^ t := by
    rw [E.wronskian_expansion, mul_pow]
    congr 1
    rw [qParam, ← Complex.exp_natCast_mul, ← Complex.exp_natCast_mul]
    congr 1
    have hmC : (m : ℂ) = (t : ℂ) * ((∑ i, E.shift i : ℚ) : ℂ) := by
      exact_mod_cast hm
    rw [hmC]
    ring
  have hseries (τ : ℍ) :
      HasSum (fun n ↦ PowerSeries.coeff n (E.shiftedDeterminantSeries t m) *
        Function.Periodic.qParam 1 (τ : ℂ) ^ n) (D.modularForm τ) := by
    have hs := E.hasSum_shiftedDeterminantSeries t m τ
    simpa [qParam, DeterminantCharacterData.modularForm_apply, hW, hphase τ,
      Function.Periodic.qParam] using hs
  ext n
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hseries n).symm

/-- The actual determinant expansion forces the q-order of the character-killed native form to be
at least the integral total shift.  Extra leading cancellation in the determinant series can only
increase this order. -/
theorem DeterminantCharacterData.qExpansion_order_ge_totalShift {K : ℤ} {t m : ℕ}
    (D : DeterminantCharacterData K t) (E : SemisimpleCuspJets s)
    (hW : D.W = E.wronskian) (hm : (m : ℚ) = (t : ℚ) * ∑ i, E.shift i) :
    (m : ℕ∞) ≤ (qExpansion 1 D.modularForm).order := by
  rw [D.qExpansion_eq_shiftedDeterminantSeries E hW hm]
  simp [SemisimpleCuspJets.shiftedDeterminantSeries, PowerSeries.order_mul,
    PowerSeries.order_X_pow]

end MCDE
end ModularForm
end TauCeti

namespace ModularForm

/-- A nonzero native level-one form cannot have q-order beyond the level-one Sturm bound. -/
theorem sturm_qOrder_bound {K : ℤ} {t m : ℕ} (hK : 0 ≤ K)
    (F : ModularForm (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) (t * K))
    (hF : F ≠ 0) (horder : (m : ℕ∞) ≤ (qExpansion 1 F).order) :
    (12 * m : ℤ) ≤ (t : ℤ) * K := by
  have hm : m ≤ ((t : ℤ) * K).toNat / 12 := by
    by_contra hnot
    have hlt : ((t : ℤ) * K).toNat / 12 < m := Nat.lt_of_not_ge hnot
    have hsturm : (↑(((t : ℤ) * K).toNat / 12) : ℕ∞) < (qExpansion 1 F).order :=
      (ENat.natCast_lt_natCast.mpr hlt).trans_le horder
    exact hF (_root_.ModularForm.sturm_bound_levelOne hsturm)
  have hweight : (((t : ℤ) * K).toNat : ℤ) = (t : ℤ) * K := by
    rw [Int.toNat_of_nonneg]
    exact mul_nonneg (Int.natCast_nonneg t) hK
  omega

end ModularForm

namespace TauCeti
namespace ModularForm
namespace MCDE

/-- Arithmetic conclusion of the Mason argument after character integrality and the native
q-order lower bound have been established. -/
theorem mason_shift_bound {K : ℤ} {t m : ℕ} {R : ℚ} (ht : 0 < t)
    (hm : (m : ℚ) = (t : ℚ) * R) (hbound : (12 * m : ℤ) ≤ (t : ℤ) * K) :
    12 * R ≤ (K : ℚ) := by
  have hboundQ : (12 : ℚ) * (m : ℚ) ≤ (t : ℚ) * (K : ℚ) := by
    exact_mod_cast hbound
  rw [hm] at hboundQ
  have htQ : (0 : ℚ) < t := by exact_mod_cast ht
  nlinarith

/-- Substituting `K = s (k + s - 1)` into the scalar estimate gives the usual Mason lower
bound on the original vector-valued weight. -/
theorem mason_weight_lower_bound {s : ℕ} {k K : ℤ} {R : ℚ} (hs : 0 < s)
    (hK : K = (s : ℤ) * (k + (s : ℤ) - 1)) (hshift : 12 * R ≤ (K : ℚ)) :
    12 * R / (s : ℚ) - ((s : ℚ) - 1) ≤ (k : ℚ) := by
  have hsQ : (0 : ℚ) < s := by exact_mod_cast hs
  have hKQ : (K : ℚ) = (s : ℚ) * ((k : ℚ) + (s : ℚ) - 1) := by
    exact_mod_cast hK
  rw [sub_le_iff_le_add, div_le_iff₀ hsQ]
  rw [hKQ] at hshift
  nlinarith

end MCDE
end ModularForm
end TauCeti

namespace ModularForm

/-- Scalar assembly lemma once an independently proved q-order lower bound is available.  The
public endpoint below derives all of these inputs from the actual cusp jets. -/
theorem mason_cusp_weight_inequality_of_qOrder {s t m : ℕ} {k K : ℤ} {R : ℚ}
    (hs : 0 < s) (ht : 0 < t) (hKnonneg : 0 ≤ K)
    (hK : K = (s : ℤ) * (k + (s : ℤ) - 1))
    (hm : (m : ℚ) = (t : ℚ) * R)
    (F : ModularForm (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) (t * K))
    (hF : F ≠ 0) (horder : (m : ℕ∞) ≤ (qExpansion 1 F).order) :
    12 * R ≤ (K : ℚ) ∧ 12 * R / (s : ℚ) - ((s : ℚ) - 1) ≤ (k : ℚ) := by
  have hscalar := sturm_qOrder_bound hKnonneg F hF horder
  have hshift := TauCeti.ModularForm.MCDE.mason_shift_bound ht hm hscalar
  exact ⟨hshift, TauCeti.ModularForm.MCDE.mason_weight_lower_bound hs hK hshift⟩

end ModularForm

namespace TauCeti
namespace ModularForm
namespace MCDE

/-- The genuine Mason cusp-weight endpoint.  It connects the actual semisimple cusp jets to the
covariant jets, derives the translation character and integral total shift, constructs the native
nonzero scalar form `W^t`, derives its q-order from the convergent determinant series (allowing
arbitrary leading cancellation), and only then invokes the native level-one Sturm bound. -/
theorem mason_cusp_weight_inequality {s t : ℕ} {k : ℤ}
    (E : SemisimpleCuspJets s) (J : CovariantJets s k) (hjet : E.jet = J.jet)
    (hs : 0 < s) (ht : 0 < t)
    (hKnonneg : 0 ≤ (s : ℤ) * (k + (s : ℤ) - 1))
    (hkilled : ∀ A, A ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) → (J.rho A).det ^ t = 1)
    (hholo : MDiff (J.wronskian ^ t))
    (hbdd : ∀ {c : OnePoint ℝ} (_hc : IsCusp c (𝒮ℒ : Subgroup (GL (Fin 2) ℝ))),
      c.IsBoundedAt (J.wronskian ^ t)
        (t * ((s : ℤ) * (k + (s : ℤ) - 1))))
    (hW : J.wronskian ≠ 0) :
    12 * (∑ i, E.shift i : ℚ) ≤ ((s : ℤ) * (k + (s : ℤ) - 1) : ℚ) ∧
      12 * (∑ i, E.shift i : ℚ) / (s : ℚ) - ((s : ℚ) - 1) ≤ (k : ℚ) := by
  let K : ℤ := (s : ℤ) * (k + (s : ℤ) - 1)
  let D : DeterminantCharacterData K t :=
    J.determinantCharacterData t hkilled hholo hbdd
  let T : GL (Fin 2) ℝ := Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T
  have hT : T ∈ (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) := ⟨ModularGroup.T, rfl⟩
  have hcharacter : D.character T =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℚ) : ℂ)) := by
    simpa [D, T, CovariantJets.determinantCharacterData] using
      J.translation_character_of_cusp_expansion E hjet hW
  obtain ⟨n, hn⟩ := D.scaled_shift_integral T hT (∑ i, E.shift i) hcharacter
  have hRnonneg : (0 : ℚ) ≤ ∑ i, E.shift i :=
    Finset.sum_nonneg fun i _ ↦ E.shift_nonneg i
  have hnnonneg : 0 ≤ n := by
    have hprod : (0 : ℚ) ≤ (t : ℚ) * ∑ i, E.shift i :=
      mul_nonneg (by positivity) hRnonneg
    rw [hn] at hprod
    exact_mod_cast hprod
  let m : ℕ := n.toNat
  have hm : (m : ℚ) = (t : ℚ) * ∑ i, E.shift i := by
    calc
      (m : ℚ) = (n : ℚ) := by
        exact_mod_cast (show (m : ℤ) = n by simp [m, Int.toNat_of_nonneg hnnonneg])
      _ = (t : ℚ) * ∑ i, E.shift i := hn.symm
  have hEW := wronskian_eq_of_jet_eq E J hjet
  have hDW : D.W = E.wronskian := by
    rw [hEW]
    rfl
  have horder : (m : ℕ∞) ≤ (qExpansion 1 D.modularForm).order :=
    D.qExpansion_order_ge_totalShift E hDW hm
  have hF : D.modularForm ≠ 0 := by
    intro hzero
    have hex : ∃ τ : ℍ, J.wronskian τ ≠ 0 := by
      by_contra h
      push Not at h
      exact hW (funext h)
    obtain ⟨τ, hτ⟩ := hex
    have hz := congrArg (fun F : _root_.ModularForm
      (𝒮ℒ : Subgroup (GL (Fin 2) ℝ)) (t * K) ↦ F τ) hzero
    have : J.wronskian τ ^ t = 0 := by
      simpa [D, DeterminantCharacterData.modularForm_apply,
        CovariantJets.determinantCharacterData] using hz
    exact (pow_ne_zero t hτ) this
  simpa [K, Int.cast_mul] using
    (_root_.ModularForm.mason_cusp_weight_inequality_of_qOrder
      hs ht hKnonneg rfl hm D.modularForm hF horder)

end MCDE
end ModularForm
end TauCeti

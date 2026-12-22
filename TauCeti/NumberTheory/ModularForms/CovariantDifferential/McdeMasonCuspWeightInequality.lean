/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import Mathlib.Analysis.Normed.Ring.InfiniteSum
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.NumberTheory.Modular.Abelianization
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import TauCeti.NumberTheory.ModularForms.Derivative.IndicialRecurrence
public import TauCeti.NumberTheory.ModularForms.QExpansion.SeriesDerivative
import TauCeti.Analysis.Complex.Periodic.Basic

/-!
# A Mason-type cusp-weight inequality for the modular Wronskian

Let `ρ : SL(2, ℤ) →* GL (Fin s) ℂ` be a representation and let `F = (F₀, …, F_{s-1})` be
holomorphic functions on `ℍ` with `F i ∣[k] γ = ∑ₗ ρ(γ)ᵢₗ F l`, given by semisimple cusp expansions
`F i (τ) = exp (2πi rᵢ τ) ∑_{n ≥ 0} aᵢ(n) qⁿ` with real shifts `rᵢ ≥ 0` and coefficient series
that converge normally on `ℍ`. If the components are linearly independent, their modular
Wronskian `W = det (∂_k^[j] F i)` (`TauCeti.modularWronskian`), built from the changing-weight
Serre iterates `TauCeti.serreIter`, satisfies

`12 ∑ᵢ rᵢ ≤ s (k + s - 1)`, hence `12 (∑ᵢ rᵢ) / s - (s - 1) ≤ k`.

The proof derives every ingredient from `ρ`, `F` and the expansions:

* Each Serre step `∂_w = D - (w / 12) E₂` keeps the shape of a row expansion: the new
  coefficients are `(n + rᵢ) aᵢ(n)` minus `w / 12` times the Cauchy product with the `q`-series of
  `E₂`, i.e. the formal Serre step `TauCeti.FormalSerre.serreStep`
  (`TauCeti.ModularForm.MCDE.serreDerivative_shiftFactor_mul_tsum`). So every entry of the
  Serre jet matrix has the cusp shift of its row
  (`TauCeti.ModularForm.MCDE.SemisimpleCuspExpansion.serreJets`).
* The Leibniz formula turns the jet expansions into `W = exp (2πi (∑ rᵢ) τ) · ∑ cₙ qⁿ`, without
  assuming that any leading coefficient is nonzero.
* `TauCeti.modularWronskian_slash` gives `W ∣[s (k + s - 1)] γ = det ρ(γ) · W`. Since
  `det ∘ ρ` is a character of `SL(2, ℤ)`, its values have order dividing `12`
  (`TauCeti.ModularGroup.apply_pow_twelve_eq_one`), so `W ^ 12` is a level-one modular form,
  bounded at the cusp by the expansion. Comparing the value of the character at `T` with the
  translation behaviour of the expansion makes `12 ∑ rᵢ` an integer.
* `W ≠ 0` by `TauCeti.modularWronskian_ne_zero`, so the `q`-order of the nonzero form `W ^ 12`,
  which is at least `12 ∑ rᵢ`, is bounded by the level-one Sturm bound in weight
  `12 s (k + s - 1)`.

No irreducibility of `ρ`, distinctness of the shifts, finite image or bound `rᵢ < 1` is used.
The roadmap cites this kind of lower weight bound from Gannon, §3.4, Lemma 3.2(c), equation (42);
the theorem here is the inequality stated above, under the hypotheses stated above.

## Main definitions

* `TauCeti.ModularForm.MCDE.SemisimpleCuspExpansion`: a semisimple cusp expansion of a finite
  family of functions on `ℍ`.
* `TauCeti.ModularForm.MCDE.ShiftedCuspMatrix`: a square matrix of functions with row-shifted
  normally convergent `q`-expansions, and its determinant series.
* `TauCeti.ModularForm.MCDE.SemisimpleCuspExpansion.serreJets`: the induced row-shifted
  expansion of the Serre jet matrix `(∂_k^[j] F i)ᵢⱼ`.
* `TauCeti.ModularForm.MCDE.modularWronskianPowForm`: the level-one modular form `W ^ 12`.

## Main results

* `TauCeti.ModularForm.MCDE.SemisimpleCuspExpansion.serreIter_eq`: the cusp expansions of the
  Serre iterates.
* `TauCeti.ModularForm.MCDE.mason_cusp_weight_inequality`: the inequality above.

## References

* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, as cited in the roadmap `ModularCovariantDifferentialEquations`.
-/

public noncomputable section

open scoped Manifold Matrix MatrixGroups ModularForm UpperHalfPlane
open Complex Matrix UpperHalfPlane
open Function.Periodic (qParam)

namespace TauCeti
namespace ModularForm
namespace MCDE

/-- The fractional cusp factor `exp (2 π i r τ)` belonging to a real shift `r`. -/
noncomputable def shiftFactor (r : ℝ) (τ : ℍ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (r : ℂ) * (τ : ℂ))

/-- For a nonnegative shift, the cusp factor has norm at most one on `ℍ`. -/
theorem norm_shiftFactor_le_one {r : ℝ} (hr : 0 ≤ r) (τ : ℍ) : ‖shiftFactor r τ‖ ≤ 1 := by
  rw [shiftFactor, Complex.norm_exp, Real.exp_le_one_iff]
  have : 0 ≤ 2 * Real.pi * r * τ.im := by have := τ.im_pos.le; positivity
  simpa using this

/-- A square matrix of functions on `ℍ` whose row `i` is `exp (2πi rᵢ τ)` times power series in
`q` that converge normally on `ℍ`. The indices are natural numbers, so negative powers of `q` are
excluded by construction. -/
structure ShiftedCuspMatrix (s : ℕ) where
  /-- The entries. -/
  entry : Matrix (Fin s) (Fin s) (ℍ → ℂ)
  /-- The cusp shift attached to each row. -/
  shift : Fin s → ℝ
  shift_nonneg : ∀ i, 0 ≤ shift i
  /-- The coefficients of the unshifted power series of each entry. -/
  coeff : Matrix (Fin s) (Fin s) (ℕ → ℂ)
  summable_norm : ∀ i j (τ : ℍ), Summable (fun n ↦ ‖coeff i j n * qParam 1 τ ^ n‖)
  expansion : ∀ i j (τ : ℍ), entry i j τ =
    shiftFactor (shift i) τ * ∑' n, coeff i j n * qParam 1 τ ^ n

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

theorem ShiftedCuspMatrix.summable (E : ShiftedCuspMatrix s) (i j) (τ : ℍ) :
    Summable (fun n ↦ E.coeff i j n * qParam 1 τ ^ n) :=
  (E.summable_norm i j τ).of_norm

/-- The formal power series of each unshifted entry. -/
noncomputable def ShiftedCuspMatrix.coreSeries (E : ShiftedCuspMatrix s) :
    Matrix (Fin s) (Fin s) (PowerSeries ℂ) :=
  fun i j ↦ PowerSeries.mk (E.coeff i j)

/-- The single ordinary power series obtained by taking the determinant formally. -/
noncomputable def ShiftedCuspMatrix.determinantSeries (E : ShiftedCuspMatrix s) :
    PowerSeries ℂ :=
  Matrix.det E.coreSeries

/-- The matrix obtained by evaluating the unshifted power series of the entries. -/
noncomputable def ShiftedCuspMatrix.coreValue (E : ShiftedCuspMatrix s) (τ : ℍ) :
    Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ ∑' n, E.coeff i j n * qParam 1 τ ^ n

private theorem ShiftedCuspMatrix.determinantSeries_converges
    (E : ShiftedCuspMatrix s) (τ : ℍ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n‖) ∧
      HasSum (fun n ↦ PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n)
        (Matrix.det (E.coreValue τ)) := by
  let p : Equiv.Perm (Fin s) → PowerSeries ℂ := fun σ ↦
    ∏ i, E.coreSeries (σ i) i
  let sgn : Equiv.Perm (Fin s) → ℂ := fun σ ↦
    (((Equiv.Perm.sign σ : ℤˣ) : ℤ) : ℂ)
  have hpData (σ : Equiv.Perm (Fin s)) := hasSum_coeff_finset_prod Finset.univ
    (fun i ↦ E.coreSeries (σ i) i) (qParam 1 τ)
    (fun i _ ↦ by simpa [ShiftedCuspMatrix.coreSeries] using E.summable_norm (σ i) i τ)
  have hp (σ : Equiv.Perm (Fin s)) :
      HasSum (fun n ↦ PowerSeries.coeff n (p σ) * qParam 1 τ ^ n)
        (∏ i, E.coreValue τ (σ i) i) := by
    simpa [p, ShiftedCuspMatrix.coreSeries, ShiftedCuspMatrix.coreValue] using (hpData σ).2
  have hpNorm (σ : Equiv.Perm (Fin s)) :
      Summable (fun n ↦ ‖PowerSeries.coeff n (p σ) * qParam 1 τ ^ n‖) := by
    simpa [p, ShiftedCuspMatrix.coreSeries] using (hpData σ).1
  have hall : HasSum
      (fun n ↦ ∑ σ : Equiv.Perm (Fin s),
        sgn σ * PowerSeries.coeff n (p σ) * qParam 1 τ ^ n)
      (∑ σ : Equiv.Perm (Fin s), sgn σ * ∏ i, E.coreValue τ (σ i) i) := by
    exact hasSum_sum fun σ _ ↦ by
      simpa [mul_assoc] using (hp σ).mul_left (sgn σ)
  have hterm (n : ℕ) :
      PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n =
        ∑ σ : Equiv.Perm (Fin s),
          sgn σ * PowerSeries.coeff n (p σ) * qParam 1 τ ^ n := by
    rw [ShiftedCuspMatrix.determinantSeries, Matrix.det_apply']
    simp only [map_sum, PowerSeries.coeff_intCast_mul, p, sgn]
    rw [Finset.sum_mul]
  have hsignedNorm (σ : Equiv.Perm (Fin s)) : Summable (fun n ↦
      ‖sgn σ * PowerSeries.coeff n (p σ) * qParam 1 τ ^ n‖) := by
    simpa [norm_mul, mul_assoc] using (hpNorm σ).mul_left ‖sgn σ‖
  have hmajor : Summable (fun n ↦ ∑ σ : Equiv.Perm (Fin s),
      ‖sgn σ * PowerSeries.coeff n (p σ) * qParam 1 τ ^ n‖) :=
    summable_sum fun σ _ ↦ hsignedNorm σ
  have hallNorm : Summable (fun n ↦ ‖∑ σ : Equiv.Perm (Fin s),
      sgn σ * PowerSeries.coeff n (p σ) * qParam 1 τ ^ n‖) :=
    hmajor.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ norm_sum_le _ _)
  have htargetNorm : Summable
      (fun n ↦ ‖PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n‖) :=
    hallNorm.congr (fun n ↦ congrArg norm (hterm n).symm)
  have htarget : Summable
      (fun n ↦ PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n) :=
    htargetNorm.of_norm
  refine ⟨htargetNorm, htarget.hasSum_iff.mpr ?_⟩
  rw [tsum_congr hterm]
  simpa [sgn, Matrix.det_apply'] using hall.tsum_eq

/-- The formal determinant series is normally convergent at every point of `ℍ`. -/
theorem ShiftedCuspMatrix.summableNorm_determinantSeries
    (E : ShiftedCuspMatrix s) (τ : ℍ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n‖) :=
  (E.determinantSeries_converges τ).1

/-- Normal convergence of the component expansions justifies all finite Cauchy products in the
Leibniz determinant, producing an ordinary power-series expansion of the determinant. -/
theorem ShiftedCuspMatrix.hasSum_determinantSeries (E : ShiftedCuspMatrix s) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n)
      (Matrix.det (E.coreValue τ)) :=
  (E.determinantSeries_converges τ).2

/-- Raising the ordinary determinant series to a power keeps a normally
convergent Cauchy product. -/
theorem ShiftedCuspMatrix.determinantSeries_pow_converges
    (E : ShiftedCuspMatrix s) (t : ℕ) (τ : ℍ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n (E.determinantSeries ^ t) * qParam 1 τ ^ n‖) ∧
      HasSum (fun n ↦ PowerSeries.coeff n (E.determinantSeries ^ t) * qParam 1 τ ^ n)
        (Matrix.det (E.coreValue τ) ^ t) := by
  have h := hasSum_coeff_finset_prod (Finset.range t) (fun _ ↦ E.determinantSeries)
    (qParam 1 τ) (fun _ _ ↦ E.summableNorm_determinantSeries τ)
  have hdet : (∑' n, PowerSeries.coeff n E.determinantSeries * qParam 1 τ ^ n) =
      Matrix.det (E.coreValue τ) := (E.hasSum_determinantSeries τ).tsum_eq
  simpa [Finset.prod_const, hdet] using h

/-- The power series `X ^ m * D ^ t`, where `D` is the determinant series. -/
noncomputable def ShiftedCuspMatrix.shiftedDeterminantSeries
    (E : ShiftedCuspMatrix s) (t m : ℕ) : PowerSeries ℂ :=
  PowerSeries.X ^ m * E.determinantSeries ^ t

/-- Evaluating the shifted determinant power series gives `q^m` times the determinant
power.  No leading coefficient of the determinant series is assumed nonzero. -/
theorem ShiftedCuspMatrix.hasSum_shiftedDeterminantSeries
    (E : ShiftedCuspMatrix s) (t m : ℕ) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (E.shiftedDeterminantSeries t m) * qParam 1 τ ^ n)
      (qParam 1 τ ^ m * Matrix.det (E.coreValue τ) ^ t) := by
  let Xpow : PowerSeries ℂ := PowerSeries.X ^ m
  have hXterm (n : ℕ) :
      PowerSeries.coeff n Xpow * qParam 1 τ ^ n = if n = m then qParam 1 τ ^ m else 0 := by
    simp only [Xpow, PowerSeries.coeff_X_pow]
    split_ifs with hn
    · subst n; simp
    · simp
  have hXnorm : Summable
      (fun n ↦ ‖PowerSeries.coeff n Xpow * qParam 1 τ ^ n‖) := by
    exact (hasSum_ite_eq m ‖qParam 1 τ ^ m‖).summable.congr
      (fun n ↦ by rw [hXterm]; split_ifs <;> simp)
  have hXsum : HasSum (fun n ↦ PowerSeries.coeff n Xpow * qParam 1 τ ^ n) (qParam 1 τ ^ m) := by
    exact (hasSum_ite_eq m (qParam 1 τ ^ m)).congr_fun (fun n ↦ hXterm n)
  let Ppow : PowerSeries ℂ := E.determinantSeries ^ t
  have hP := E.determinantSeries_pow_converges t τ
  have hprod := hasSum_coeff_finset_prod (Finset.univ : Finset (Fin 2))
    ![Xpow, Ppow] (qParam 1 τ) (by
      intro i _
      fin_cases i
      · exact hXnorm
      · exact hP.1)
  simpa [ShiftedCuspMatrix.shiftedDeterminantSeries, Xpow, Ppow,
    Fin.prod_univ_two, hXsum.tsum_eq, hP.2.tsum_eq] using hprod.2

/-- The determinant of the matrix of entries. -/
noncomputable def ShiftedCuspMatrix.det (E : ShiftedCuspMatrix s) (τ : ℍ) : ℂ :=
  (Matrix.of fun i j ↦ E.entry i j τ).det

/-- The determinant has the sum of the row shifts as its exponential prefactor. Since the
remaining factor is a determinant power series, cancellation of any number of leading
coefficients is allowed. -/
theorem ShiftedCuspMatrix.det_expansion (E : ShiftedCuspMatrix s) (τ : ℍ) :
    E.det τ = shiftFactor (∑ i, E.shift i) τ * Matrix.det (E.coreValue τ) := by
  let D : Matrix (Fin s) (Fin s) ℂ := diagonal (fun i ↦ shiftFactor (E.shift i) τ)
  have hmatrix : (Matrix.of fun i j ↦ E.entry i j τ) = D * E.coreValue τ := by
    ext i j
    simp [D, ShiftedCuspMatrix.coreValue, E.expansion]
  rw [ShiftedCuspMatrix.det, hmatrix, det_mul, det_diagonal]
  congr 1
  simp only [shiftFactor, ← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul]

/-- Translation by one multiplies the determinant by the exponential of the total row shift. -/
theorem ShiftedCuspMatrix.det_translate (E : ShiftedCuspMatrix s) (τ : ℍ) :
    E.det ((1 : ℝ) +ᵥ τ) =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℝ) : ℂ)) * E.det τ := by
  have hq : qParam 1 ((1 : ℝ) +ᵥ τ) = qParam 1 τ := by
    rw [qParam, qParam, UpperHalfPlane.coe_vadd, Complex.ofReal_one, div_one, div_one]
    change Complex.exp (2 * Real.pi * Complex.I * ((1 : ℂ) + (τ : ℂ))) = _
    rw [show 2 * Real.pi * Complex.I * ((1 : ℂ) + (τ : ℂ)) =
      2 * Real.pi * Complex.I + 2 * Real.pi * Complex.I * (τ : ℂ) by ring]
    rw [Complex.exp_add, Complex.exp_two_pi_mul_I, one_mul]
  have hcore : E.coreValue ((1 : ℝ) +ᵥ τ) = E.coreValue τ := by
    ext i j
    unfold ShiftedCuspMatrix.coreValue
    rw [hq]
  rw [E.det_expansion, E.det_expansion, hcore, shiftFactor, shiftFactor,
    UpperHalfPlane.coe_vadd]
  change Complex.exp
    (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℝ) : ℂ) * ((1 : ℂ) + (τ : ℂ))) * _ = _
  rw [show 2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℝ) : ℂ) *
      ((1 : ℂ) + (τ : ℂ)) =
      2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℝ) : ℂ) +
        2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℝ) : ℂ) * (τ : ℂ) by ring]
  rw [Complex.exp_add]
  ring

/-- If `m = t ∑ rᵢ`, then `det ^ t` is `q ^ m` times the `t`-th power of the determinant of the
unshifted values. -/
theorem ShiftedCuspMatrix.det_pow_eq (E : ShiftedCuspMatrix s) {t m : ℕ}
    (hm : (m : ℝ) = t * ∑ i, E.shift i) (τ : ℍ) :
    E.det τ ^ t = qParam 1 τ ^ m * Matrix.det (E.coreValue τ) ^ t := by
  rw [E.det_expansion, mul_pow]
  congr 1
  rw [qParam, Complex.ofReal_one, div_one, shiftFactor, ← Complex.exp_natCast_mul,
    ← Complex.exp_natCast_mul]
  congr 1
  have hmC : (m : ℂ) = (t : ℂ) * ((∑ i, E.shift i : ℝ) : ℂ) := by
    exact_mod_cast hm
  rw [hmC]
  ring

/-- The determinant of a row-shifted matrix with nonnegative shifts is bounded at `i∞`. -/
theorem ShiftedCuspMatrix.isBoundedAtImInfty_det (E : ShiftedCuspMatrix s) :
    IsBoundedAtImInfty E.det := by
  rw [isBoundedAtImInfty_iff]
  refine ⟨∑' n, ‖PowerSeries.coeff n E.determinantSeries * qParam 1 UpperHalfPlane.I ^ n‖, 1,
    fun τ hτ ↦ ?_⟩
  have hq : ‖qParam 1 τ‖ ≤ ‖qParam 1 UpperHalfPlane.I‖ := by
    rw [Function.Periodic.norm_qParam, Function.Periodic.norm_qParam, Real.exp_le_exp, div_one,
      div_one, UpperHalfPlane.coe_im, UpperHalfPlane.coe_im, UpperHalfPlane.I_im]
    nlinarith [Real.pi_pos]
  have hR : 0 ≤ ∑ i, E.shift i := Finset.sum_nonneg fun i _ ↦ E.shift_nonneg i
  rw [E.det_expansion, norm_mul]
  refine (mul_le_of_le_one_left (norm_nonneg _) (norm_shiftFactor_le_one hR τ)).trans ?_
  rw [← (E.hasSum_determinantSeries τ).tsum_eq]
  refine (norm_tsum_le_tsum_norm (E.summableNorm_determinantSeries τ)).trans ?_
  refine Summable.tsum_le_tsum (fun n ↦ ?_) (E.summableNorm_determinantSeries τ)
    (E.summableNorm_determinantSeries UpperHalfPlane.I)
  rw [norm_mul, norm_mul, norm_pow, norm_pow]
  gcongr

/-- The `q`-expansion of a level-one modular form agreeing with `det ^ t` is the integral shift
times the power of the ordinary determinant series. -/
theorem ShiftedCuspMatrix.qExpansion_eq_shiftedDeterminantSeries {K : ℤ} {t m : ℕ}
    {𝓕 : Type*} [FunLike 𝓕 ℍ ℂ] [ModularFormClass 𝓕 𝒮ℒ K]
    (E : ShiftedCuspMatrix s) (G : 𝓕) (hG : ∀ τ, G τ = E.det τ ^ t)
    (hm : (m : ℝ) = t * ∑ i, E.shift i) :
    qExpansion 1 G = E.shiftedDeterminantSeries t m := by
  have hseries (τ : ℍ) :
      HasSum (fun n ↦ PowerSeries.coeff n (E.shiftedDeterminantSeries t m) *
        qParam 1 τ ^ n) (G τ) := by
    have hs := E.hasSum_shiftedDeterminantSeries t m τ
    simpa [qParam, hG, E.det_pow_eq hm τ, Function.Periodic.qParam] using hs
  ext n
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hseries n).symm

/-- The `q`-order of a level-one modular form agreeing with `det ^ t` is at least the integral
total shift `m = t ∑ rᵢ`. Extra leading cancellation can only increase this order. -/
theorem ShiftedCuspMatrix.le_order_qExpansion {K : ℤ} {t m : ℕ}
    {𝓕 : Type*} [FunLike 𝓕 ℍ ℂ] [ModularFormClass 𝓕 𝒮ℒ K]
    (E : ShiftedCuspMatrix s) (G : 𝓕) (hG : ∀ τ, G τ = E.det τ ^ t)
    (hm : (m : ℝ) = t * ∑ i, E.shift i) :
    (m : ℕ∞) ≤ (qExpansion 1 G).order := by
  rw [E.qExpansion_eq_shiftedDeterminantSeries G hG hm]
  simp [ShiftedCuspMatrix.shiftedDeterminantSeries, PowerSeries.order_mul,
    PowerSeries.order_X_pow]

/-! ### Cusp expansions of the Serre iterates -/

private theorem qParam_pow (τ : ℍ) (n : ℕ) :
    qParam 1 τ ^ n = Complex.exp (2 * Real.pi * Complex.I * n * (τ : ℂ) / ((1 : ℝ) : ℂ)) := by
  rw [qParam, ← Complex.exp_natCast_mul]
  congr 1
  ring

/-- A `q`-series converging at every point of `ℍ` converges normally there. -/
private theorem summable_norm_of_forall_summable {a : ℕ → ℂ}
    (h : ∀ τ : ℍ, Summable fun n ↦ a n * qParam 1 τ ^ n) (τ : ℍ) :
    Summable fun n ↦ ‖a n * qParam 1 τ ^ n‖ := by
  have h' : ∀ τ : ℍ, Summable fun n : ℕ ↦
      a n * Complex.exp (2 * Real.pi * Complex.I * n * (τ : ℂ) / ((1 : ℝ) : ℂ)) := fun τ ↦ by
    simpa only [qParam_pow] using h τ
  refine (TauCeti.UpperHalfPlane.summable_norm_mul_exp_of_summable_cexp one_pos h'
    τ.im_pos).congr fun n ↦ ?_
  rw [norm_mul, qParam_pow, TauCeti.Periodic.norm_exp_two_pi_mul_I_mul_natCast_mul_div]
  simp

private theorem hasDerivAt_shiftFactor_comp (r : ℝ) {z : ℂ} (hz : 0 < z.im) :
    HasDerivAt (shiftFactor r ∘ ofComplex)
      (2 * Real.pi * Complex.I * r * Complex.exp (2 * Real.pi * Complex.I * r * z)) z := by
  have h : HasDerivAt (fun w : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * r * w))
      (Complex.exp (2 * Real.pi * Complex.I * r * z) * (2 * Real.pi * Complex.I * r)) z := by
    simpa using ((hasDerivAt_id z).const_mul (2 * Real.pi * Complex.I * (r : ℂ))).cexp
  refine (h.congr_of_eventuallyEq ?_).congr_deriv (by ring)
  filter_upwards [UpperHalfPlane.isOpen_upperHalfPlaneSet.mem_nhds hz] with w hw
  simp [shiftFactor, ofComplex_apply_of_im_pos hw]

private theorem mdifferentiable_shiftFactor (r : ℝ) : MDiff (shiftFactor r) :=
  UpperHalfPlane.mdifferentiable_iff.mpr fun _ hz ↦
    (hasDerivAt_shiftFactor_comp r hz).differentiableAt.differentiableWithinAt

private theorem normalizedDerivOfComplex_shiftFactor (r : ℝ) :
    Derivative.normalizedDerivOfComplex (shiftFactor r) = fun τ ↦ r * shiftFactor r τ := by
  funext τ
  rw [Derivative.normalizedDerivOfComplex, (hasDerivAt_shiftFactor_comp r τ.im_pos).deriv,
    shiftFactor]
  field_simp [Complex.two_pi_I_ne_zero]

private theorem coeff_serreStep (w : ℤ) (r : ℝ) (P : PowerSeries ℂ) (n : ℕ) :
    PowerSeries.coeff n (FormalSerre.serreStep w r formalE2 P) =
      ((n : ℂ) + r) * PowerSeries.coeff n P -
        (w : ℂ) * 12⁻¹ * PowerSeries.coeff n (formalE2 * P) := by
  rw [FormalSerre.serreStep_def, map_sub, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
    PowerSeries.coeff_X_mul_derivative]
  ring

private theorem hasSum_formalE2_mul (P : PowerSeries ℂ)
    (hP : ∀ τ : ℍ, Summable fun n ↦ ‖PowerSeries.coeff n P * qParam 1 τ ^ n‖) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (formalE2 * P) * qParam 1 τ ^ n)
      (EisensteinSeries.E2 τ * ∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n) := by
  have hE2 (τ : ℍ) : HasSum (fun n ↦ PowerSeries.coeff n formalE2 * qParam 1 τ ^ n)
      (EisensteinSeries.E2 τ) := by
    simpa [qParam] using hasSum_formalE2 τ
  have hprod := hasSum_coeff_finset_prod (Finset.univ : Finset (Fin 2)) ![formalE2, P]
    (qParam 1 τ) (by
      intro i _
      fin_cases i
      · exact summable_norm_of_forall_summable (fun τ ↦ (hE2 τ).summable) τ
      · exact hP τ)
  simpa [Fin.prod_univ_two, (hE2 τ).tsum_eq] using hprod.2

/-- A row `exp (2πi r τ) ∑ aₙ qⁿ` with normally convergent coefficient series is holomorphic. -/
theorem mdifferentiable_shiftFactor_mul_tsum (r : ℝ) (P : PowerSeries ℂ)
    (hP : ∀ τ : ℍ, Summable fun n ↦ ‖PowerSeries.coeff n P * qParam 1 τ ^ n‖) :
    MDiff fun τ ↦ shiftFactor r τ * ∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n := by
  have hg : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ PowerSeries.coeff n P *
      Complex.exp (2 * Real.pi * Complex.I * n * (τ : ℂ) / ((1 : ℝ) : ℂ)))
      (∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n) := fun τ ↦ by
    simpa only [qParam_pow] using (hP τ).of_norm.hasSum
  exact (mdifferentiable_shiftFactor r).mul
    (TauCeti.UpperHalfPlane.mdifferentiable_of_hasSum_cexp one_pos hg)

/-- One changing-weight Serre step `∂_w` preserves the shape `exp (2πi r τ) ∑ aₙ qⁿ` of a row:
the new coefficients are those of the formal Serre step `FormalSerre.serreStep w r formalE2 P`,
that is `(n + r) aₙ` minus `w / 12` times the Cauchy product with the `q`-series of `E₂`, and they
are again normally convergent. -/
theorem serreDerivative_shiftFactor_mul_tsum (r : ℝ) (w : ℤ) (P : PowerSeries ℂ)
    (hP : ∀ τ : ℍ, Summable fun n ↦ ‖PowerSeries.coeff n P * qParam 1 τ ^ n‖) :
    (∀ τ : ℍ, Summable fun n ↦
      ‖PowerSeries.coeff n (FormalSerre.serreStep w r formalE2 P) * qParam 1 τ ^ n‖) ∧
    Derivative.serreDerivative (w : ℂ)
        (fun τ ↦ shiftFactor r τ * ∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n) =
      fun τ ↦ shiftFactor r τ *
        ∑' n, PowerSeries.coeff n (FormalSerre.serreStep w r formalE2 P) * qParam 1 τ ^ n := by
  set g : ℍ → ℂ := fun τ ↦ ∑' n, PowerSeries.coeff n P * qParam 1 τ ^ n
  have hg : ∀ τ : ℍ, HasSum (fun n : ℕ ↦ PowerSeries.coeff n P *
      Complex.exp (2 * Real.pi * Complex.I * n * (τ : ℂ) / ((1 : ℝ) : ℂ))) (g τ) := fun τ ↦ by
    convert (hP τ).of_norm.hasSum using 1
    funext n
    rw [qParam_pow]
  have hgM : MDiff g := TauCeti.UpperHalfPlane.mdifferentiable_of_hasSum_cexp one_pos hg
  have hDg (τ : ℍ) : HasSum (fun n : ℕ ↦ (n : ℂ) * PowerSeries.coeff n P * qParam 1 τ ^ n)
      (Derivative.normalizedDerivOfComplex g τ) := by
    simpa only [qParam_pow, Complex.ofReal_one, div_one] using
      TauCeti.UpperHalfPlane.hasSum_normalizedDerivOfComplex_of_hasSum_cexp one_pos hg τ
  have hstep (τ : ℍ) : HasSum
      (fun n ↦ PowerSeries.coeff n (FormalSerre.serreStep w r formalE2 P) * qParam 1 τ ^ n)
      (Derivative.normalizedDerivOfComplex g τ + r * g τ -
        (w : ℂ) * 12⁻¹ * (EisensteinSeries.E2 τ * g τ)) := by
    have h := ((hDg τ).add ((hP τ).of_norm.hasSum.mul_left (r : ℂ))).sub
      ((hasSum_formalE2_mul P hP τ).mul_left ((w : ℂ) * 12⁻¹))
    refine h.congr_fun fun n ↦ ?_
    simp only [coeff_serreStep]
    ring
  refine ⟨summable_norm_of_forall_summable fun τ ↦ (hstep τ).summable, ?_⟩
  have hfun : (fun τ ↦ shiftFactor r τ * g τ) = shiftFactor r * g := rfl
  funext τ
  rw [hfun, Derivative.serreDerivative_apply,
    Derivative.normalizedDerivOfComplex_mul _ _ (mdifferentiable_shiftFactor r) hgM,
    normalizedDerivOfComplex_shiftFactor, (hstep τ).tsum_eq]
  simp only [Pi.add_apply, Pi.mul_apply]
  ring

/-- A semisimple cusp expansion of a family `F : Fin s → ℍ → ℂ`: each component is
`exp (2πi rᵢ τ)` times a power series in `q` that converges normally on `ℍ`, with a real shift
`rᵢ ≥ 0`. -/
structure SemisimpleCuspExpansion (F : Fin s → ℍ → ℂ) where
  /-- The cusp shift of each component. -/
  shift : Fin s → ℝ
  shift_nonneg : ∀ i, 0 ≤ shift i
  /-- The coefficients of the unshifted power series of each component. -/
  coeff : Fin s → ℕ → ℂ
  summable_norm : ∀ i (τ : ℍ), Summable fun n ↦ ‖coeff i n * qParam 1 τ ^ n‖
  expansion : ∀ i (τ : ℍ), F i τ = shiftFactor (shift i) τ * ∑' n, coeff i n * qParam 1 τ ^ n

namespace SemisimpleCuspExpansion

variable {F : Fin s → ℍ → ℂ}

/-- The coefficient series of the Serre iterate `∂_k^[j] F i`: the formal iterated Serre
operator `FormalSerre.serreIterate` with shift `rᵢ` and the `q`-series `formalE2` of `E₂`, applied
to the coefficient series of `F i`. -/
noncomputable def serreJetSeries (E : SemisimpleCuspExpansion F) (k : ℤ) (j : ℕ) (i : Fin s) :
    PowerSeries ℂ :=
  FormalSerre.serreIterate k (E.shift i) formalE2 j (PowerSeries.mk (E.coeff i))

/-- **Cusp expansions of the Serre iterates.** The iterate `∂_k^[j] F i` has the same cusp shift
as `F i`, with the normally convergent coefficient series `E.serreJetSeries k j i`. -/
theorem serreIter_eq (E : SemisimpleCuspExpansion F) (k : ℤ) (j : ℕ) (i : Fin s) :
    (∀ τ : ℍ, Summable fun n ↦
      ‖PowerSeries.coeff n (E.serreJetSeries k j i) * qParam 1 τ ^ n‖) ∧
    serreIter k j (F i) = fun τ ↦ shiftFactor (E.shift i) τ *
      ∑' n, PowerSeries.coeff n (E.serreJetSeries k j i) * qParam 1 τ ^ n := by
  induction j with
  | zero =>
      refine ⟨fun τ ↦ by simpa [serreJetSeries] using E.summable_norm i τ, ?_⟩
      funext τ
      simp [serreJetSeries, E.expansion i τ]
  | succ j ih =>
      have hjs : E.serreJetSeries k (j + 1) i =
          FormalSerre.serreStep (k + 2 * j) (E.shift i) formalE2 (E.serreJetSeries k j i) := by
        simp [serreJetSeries]
      have h := serreDerivative_shiftFactor_mul_tsum (E.shift i) (k + 2 * j) _ ih.1
      rw [hjs]
      refine ⟨h.1, ?_⟩
      rw [serreIter_succ, ih.2, ← h.2]

/-- The components of a family with a semisimple cusp expansion are holomorphic. -/
theorem mdifferentiable (E : SemisimpleCuspExpansion F) (i : Fin s) : MDiff (F i) := by
  have h := (E.serreIter_eq 0 0 i).2
  rw [serreIter_zero] at h
  rw [h]
  exact mdifferentiable_shiftFactor_mul_tsum _ _ (E.serreIter_eq 0 0 i).1

/-- The Serre jet matrix `(∂_k^[j] F i)ᵢⱼ` with the row-shifted expansion of
`serreIter_eq`. -/
noncomputable def serreJets (E : SemisimpleCuspExpansion F) (k : ℤ) : ShiftedCuspMatrix s where
  entry i j := serreIter k j (F i)
  shift := E.shift
  shift_nonneg := E.shift_nonneg
  coeff i j := fun n ↦ PowerSeries.coeff n (E.serreJetSeries k j i)
  summable_norm i j τ := (E.serreIter_eq k j i).1 τ
  expansion i j τ := congrFun (E.serreIter_eq k j i).2 τ

@[simp]
theorem shift_serreJets (E : SemisimpleCuspExpansion F) (k : ℤ) :
    (E.serreJets k).shift = E.shift :=
  (rfl)

/-- The determinant of the Serre jet matrix is the modular Wronskian. -/
theorem det_serreJets (E : SemisimpleCuspExpansion F) (k : ℤ) :
    (E.serreJets k).det = modularWronskian k F := by
  funext τ
  rw [modularWronskian_apply]
  exact (rfl)

end SemisimpleCuspExpansion

/-! ### The modular Wronskian as a level-one form -/

variable {k : ℤ}

/-- `det ∘ ρ` is a character of `SL(2, ℤ)`, so its values have order dividing `12`. -/
theorem det_pow_twelve (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) (γ : SL(2, ℤ)) :
    (ρ γ : Matrix (Fin s) (Fin s) ℂ).det ^ 12 = 1 := by
  have h := congrArg Units.val
    (TauCeti.ModularGroup.apply_pow_twelve_eq_one (Matrix.GeneralLinearGroup.det.comp ρ) γ)
  simpa [Matrix.GeneralLinearGroup.val_det_apply] using h

private theorem modularWronskian_pow_slash (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i))
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (γ : SL(2, ℤ)) :
    (modularWronskian k F ^ 12) ∣[12 * ((s : ℤ) * (k + s - 1))] γ =
      modularWronskian k F ^ 12 := by
  have h := ModularForm.pow_slash_SL2 12 ((s : ℤ) * (k + s - 1)) γ (modularWronskian k F)
  rw [Nat.cast_ofNat] at h
  rw [h, modularWronskian_slash hF (hρ γ)]
  funext τ
  simp [mul_pow, det_pow_twelve ρ γ]

/-- The twelfth power of the modular Wronskian of a family transforming under a representation
`ρ` of `SL(2, ℤ)` and having a semisimple cusp expansion, as a level-one modular form of weight
`12 s (k + s - 1)`. Invariance uses `det ρ(γ) ^ 12 = 1`; holomorphy and boundedness at the cusp
come from the cusp expansion of the Serre jets. -/
noncomputable def modularWronskianPowForm (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) :
    _root_.ModularForm 𝒮ℒ (12 * ((s : ℤ) * (k + s - 1))) where
  toFun := modularWronskian k F ^ 12
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦ hγ ▸ modularWronskian_pow_slash ρ E.mdifferentiable hρ γ
  holo' := (mdifferentiable_modularWronskian E.mdifferentiable k).pow 12
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ by
    rw [modularWronskian_pow_slash ρ E.mdifferentiable hρ γ, ← E.det_serreJets k]
    obtain ⟨M, A, hMA⟩ := isBoundedAtImInfty_iff.mp (E.serreJets k).isBoundedAtImInfty_det
    refine isBoundedAtImInfty_iff.mpr ⟨M ^ 12, A, fun τ hτ ↦ ?_⟩
    rw [Pi.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hMA τ hτ) 12

@[simp]
theorem modularWronskianPowForm_apply (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) (τ : ℍ) :
    modularWronskianPowForm ρ hρ E τ = modularWronskian k F τ ^ 12 :=
  (rfl)

/-- Comparing the multiplier of the modular Wronskian at `T` with the translation behaviour of
its cusp expansion identifies `det ρ(T)` with `exp (2πi ∑ rᵢ)`. -/
theorem det_rho_T_eq (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) (hW : modularWronskian k F ≠ 0) :
    (ρ ModularGroup.T : Matrix (Fin s) (Fin s) ℂ).det =
      Complex.exp (2 * Real.pi * Complex.I * ((∑ i, E.shift i : ℝ) : ℂ)) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, modularWronskian k F τ ≠ 0 := Function.ne_iff.mp hW
  have hslash := congrFun (modularWronskian_slash E.mdifferentiable (hρ ModularGroup.T)) τ
  rw [ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul, ← E.det_serreJets k,
    (E.serreJets k).det_translate, E.det_serreJets k] at hslash
  have hdenom : UpperHalfPlane.denom ModularGroup.T τ = 1 := by
    simp [UpperHalfPlane.denom, ModularGroup.coe_T]
  rw [hdenom, _root_.one_zpow, mul_one, E.shift_serreJets] at hslash
  exact (mul_right_cancel₀ hτ hslash).symm

/-- `exp (2πi x) = 1` for a real `x` says exactly that `x` is an integer. -/
private theorem exists_int_eq_of_exp_two_pi_I_eq_one {x : ℝ}
    (h : Complex.exp (2 * Real.pi * Complex.I * (x : ℂ)) = 1) :
    ∃ n : ℤ, x = n := by
  rcases Complex.exp_eq_one_iff.mp h with ⟨n, hn⟩
  refine ⟨n, ?_⟩
  have hx : (x : ℂ) = (n : ℂ) := by
    apply mul_left_cancel₀ Complex.two_pi_I_ne_zero
    rw [hn]
    ring
  exact_mod_cast hx

/-- **A Mason-type cusp-weight inequality.** Let `F : Fin s → ℍ → ℂ` transform in weight `k`
under a representation `ρ : SL(2, ℤ) →* GL (Fin s) ℂ`, and have a semisimple cusp expansion `E`
with shifts `rᵢ ≥ 0`. If the components are linearly independent, then
`12 ∑ rᵢ ≤ s (k + s - 1)`, and so `12 (∑ rᵢ) / s - (s - 1) ≤ k` for `s > 0`.

The proof applies the level-one Sturm bound to the nonzero form `W ^ 12`, where
`W = modularWronskian k F`, whose `q`-order is at least the integer `12 ∑ rᵢ`. -/
theorem mason_cusp_weight_inequality (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) (hli : LinearIndependent ℂ F) :
    12 * ∑ i, E.shift i ≤ (s : ℝ) * (k + s - 1) ∧
      (0 < s → 12 * (∑ i, E.shift i) / s - (s - 1) ≤ (k : ℝ)) := by
  set R := ∑ i, E.shift i with hRdef
  set K : ℤ := (s : ℤ) * (k + s - 1) with hKdef
  have hW : modularWronskian k F ≠ 0 := modularWronskian_ne_zero E.mdifferentiable hli k
  set G := modularWronskianPowForm ρ hρ E
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, modularWronskian k F τ ≠ 0 := Function.ne_iff.mp hW
  have hGτ₀ : G τ₀ ≠ 0 := by
    rw [modularWronskianPowForm_apply]
    exact pow_ne_zero 12 hτ₀
  have hG : G ≠ 0 := fun h ↦ hGτ₀ (by rw [h]; rfl)
  have hK : 0 ≤ K := by
    by_contra hneg
    have h := ModularFormClass.levelOne_neg_weight_eq_zero (by omega : 12 * K < 0) G
    exact hGτ₀ (congrFun h τ₀)
  -- `12 R` is an integer.
  obtain ⟨n, hn⟩ : ∃ n : ℤ, 12 * R = n := by
    apply exists_int_eq_of_exp_two_pi_I_eq_one
    rw [show 2 * Real.pi * Complex.I * (((12 * R : ℝ)) : ℂ) =
        (12 : ℕ) * (2 * Real.pi * Complex.I * (R : ℂ)) by push_cast; ring,
      Complex.exp_natCast_mul, ← det_rho_T_eq ρ hρ E hW]
    exact det_pow_twelve ρ _
  have hR : 0 ≤ R := Finset.sum_nonneg fun i _ ↦ E.shift_nonneg i
  have hn0 : 0 ≤ n := by exact_mod_cast hn ▸ (by positivity : (0 : ℝ) ≤ 12 * R)
  have hm : ((n.toNat : ℕ) : ℝ) = (12 : ℕ) * ∑ i, (E.serreJets k).shift i := by
    rw [E.shift_serreJets, ← hRdef]
    push_cast
    rw [hn]
    exact_mod_cast Int.toNat_of_nonneg hn0
  have horder := (E.serreJets k).le_order_qExpansion G
    (fun τ ↦ by rw [modularWronskianPowForm_apply, E.det_serreJets]) hm
  -- The level-one Sturm bound in weight `12 K`.
  have hsturm : n.toNat ≤ (12 * K).toNat / 12 := by
    by_contra hnot
    exact hG (_root_.ModularForm.sturm_bound_levelOne
      ((ENat.natCast_lt_natCast.mpr (Nat.lt_of_not_ge hnot)).trans_le horder))
  have hle : (n : ℝ) ≤ K := by
    have : n ≤ K := by omega
    exact_mod_cast this
  have hmain : 12 * R ≤ (s : ℝ) * (k + s - 1) := by
    rw [hn]
    simpa [hKdef] using hle
  refine ⟨hmain, fun hs ↦ ?_⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [sub_le_iff_le_add, div_le_iff₀ hsR]
  nlinarith

end MCDE
end ModularForm
end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Discriminant
public import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
public import TauCeti.NumberTheory.Modular.Abelianization
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.NormalizedJet
public import TauCeti.NumberTheory.ModularForms.Derivative.Serre.ShiftedQExpansion
import TauCeti.Analysis.Complex.Periodic.Basic
import TauCeti.NumberTheory.ModularForms.Cusps.Basic

/-!
# A Mason-type cusp-weight inequality for the modular Wronskian

Let `ρ : SL(2, ℤ) →* GL (Fin s) ℂ` be a representation and let `F = (F₀, …, F_{s-1})` be
functions on `ℍ` with `F i ∣[k] γ = ∑ₗ ρ(γ)ᵢₗ F l`, given by semisimple cusp expansions
`F i (τ) = exp (2πi rᵢ τ) ∑_{n ≥ 0} aᵢ(n) qⁿ` with complex shifts `rᵢ` and coefficient series that
converge on `ℍ`. If the components are linearly independent, their modular Wronskian
`W = det (∂_k^[j] F i)` (`TauCeti.modularWronskian`), built from the changing-weight Serre
iterates `TauCeti.serreIter`, satisfies

`12 ∑ᵢ Re rᵢ ≤ s (k + s - 1)`, hence `12 (∑ᵢ Re rᵢ) / s - (s - 1) ≤ k`.

No sign of the shifts is assumed, so weakly holomorphic components are allowed, and the shifts
may be complex, as for a nonunitary semisimple `ρ(T)`.

The proof derives every ingredient from `ρ`, `F` and the expansions:

* Each Serre step keeps the shape of a row expansion
  (`TauCeti.UpperHalfPlane.serreDerivative_qParam_mul_tsum`), so every entry of the Serre jet
  matrix has the cusp shift of its row (`TauCeti.ModularForm.SemisimpleCuspExpansion.serreJets`).
* The Leibniz formula turns the jet expansions into `W = exp (2πi (∑ rᵢ) τ) · ∑ cₙ qⁿ`, without
  assuming that any leading coefficient is nonzero.
* `TauCeti.modularWronskian_slash` gives `W ∣[s (k + s - 1)] γ = det ρ(γ) · W`. The values of the
  character `det ∘ ρ` have order dividing `12`
  (`TauCeti.ModularGroup.det_apply_pow_twelve_eq_one`), and comparing its value at `T` with the
  expansion of `W` makes `12 ∑ rᵢ` an integer `m`.
* With `N = max 0 (-m)`, the function `W ^ 12 Δ ^ N` is a nonzero level-one modular form of weight
  `12 s (k + s - 1) + 12 N`. For `m < 0`, this weight is nonnegative; for `m ≥ 0`, the `q`-order
  `m` of `W ^ 12` is bounded by the level-one Sturm bound.

No irreducibility of `ρ`, distinctness of the shifts, finite image or bound on the shifts is used.
Compare the lower weight bound in Gannon, §3.4, Lemma 3.2(c), equation (42), which is stated for
`ρ(T)` of finite order and shifts normalized to `0 ≤ rᵢ < 1`.

## Main definitions

* `TauCeti.ModularForm.SemisimpleCuspExpansion`: a semisimple cusp expansion of a finite family of
  functions on `ℍ`.
* `TauCeti.ModularForm.ShiftedCuspMatrix`: a square matrix of functions with row-shifted
  `q`-expansions, and its determinant series.
* `TauCeti.ModularForm.SemisimpleCuspExpansion.serreJets`: the induced row-shifted expansion of
  the Serre jet matrix `(∂_k^[j] F i)ᵢⱼ`.
* `TauCeti.ModularForm.modularWronskianPowForm`: the level-one modular form `W ^ 12 Δ ^ N`.

## Main results

* `TauCeti.ModularForm.SemisimpleCuspExpansion.serreIter_eq`: the cusp expansions of the Serre
  iterates.
* `TauCeti.ModularForm.det_apply_T_eq_exp` and
  `TauCeti.ModularForm.exists_intCast_eq_twelve_mul_sum_shift`: `det ρ(T) = exp (2πi ∑ rᵢ)`, so
  `12 ∑ rᵢ` is an integer.
* `TauCeti.ModularForm.mason_cusp_weight_inequality`: the inequality above.

## References

* G. Mason, *Vector-valued modular forms and linear differential operators*, Int. J. Number
  Theory 3 (2007), 377–390: the original source of the Wronskian weight bound.
* T. Gannon, *The theory of vector-valued modular forms for the modular group*,
  arXiv:1310.4458, §3.4, Lemma 3.2(c), equation (42): the version consulted.
-/

public noncomputable section

open scoped Manifold Matrix MatrixGroups ModularForm UpperHalfPlane Real
open Complex Matrix UpperHalfPlane
open Function.Periodic (qParam)

namespace TauCeti
namespace ModularForm

/-- A square matrix of functions on `ℍ` whose row `i` is `exp (2πi rᵢ τ) = qParam 1 (rᵢ τ)` times
power series in `q` that converge on `ℍ`. The indices are natural numbers, so negative powers of
`q` are excluded by construction; the shifts `rᵢ` are arbitrary complex numbers. -/
structure ShiftedCuspMatrix (s : ℕ) where
  /-- The entries. -/
  entry : Matrix (Fin s) (Fin s) (ℍ → ℂ)
  /-- The cusp shift attached to each row. -/
  shift : Fin s → ℂ
  /-- The coefficients of the unshifted power series of each entry. -/
  coeff : Matrix (Fin s) (Fin s) (ℕ → ℂ)
  summable : ∀ i j (τ : ℍ), Summable (fun n ↦ coeff i j n * qParam 1 τ ^ n)
  expansion : ∀ i j (τ : ℍ), entry i j τ =
    qParam 1 (shift i * τ) * ∑' n, coeff i j n * qParam 1 τ ^ n

variable {s : ℕ}

namespace ShiftedCuspMatrix

variable (E : ShiftedCuspMatrix s)

/-- The unshifted series of each entry converge absolutely on `ℍ`. -/
theorem summable_norm (i j) (τ : ℍ) : Summable fun n ↦ ‖E.coeff i j n * qParam 1 τ ^ n‖ :=
  UpperHalfPlane.summable_norm_mul_qParam_pow_of_summable one_pos (E.summable i j) τ

/-- The formal power series of each unshifted entry. -/
noncomputable def coreSeries : Matrix (Fin s) (Fin s) (PowerSeries ℂ) :=
  fun i j ↦ PowerSeries.mk (E.coeff i j)

@[simp]
theorem coeff_coreSeries (i j) (n : ℕ) : PowerSeries.coeff n (E.coreSeries i j) = E.coeff i j n :=
  PowerSeries.coeff_mk n (E.coeff i j)

/-- The terms of each unshifted entry series are absolutely summable at every `q`. -/
theorem summable_norm_coreSeries (i j) (τ : ℍ) :
    Summable fun n ↦ ‖PowerSeries.coeff n (E.coreSeries i j) • qParam 1 τ ^ n‖ := by
  simpa using E.summable_norm i j τ

/-- The single ordinary power series obtained by taking the determinant formally. -/
noncomputable def determinantSeries : PowerSeries ℂ :=
  Matrix.det E.coreSeries

theorem determinantSeries_def : E.determinantSeries = Matrix.det E.coreSeries :=
  (rfl)

/-- The matrix obtained by evaluating the unshifted power series of the entries. -/
noncomputable def coreValue (τ : ℍ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ (E.coreSeries i j).evalAt (qParam 1 τ)

theorem coreValue_apply (τ : ℍ) (i j) :
    E.coreValue τ i j = (E.coreSeries i j).evalAt (qParam 1 τ) :=
  (rfl)

/-- Each entry is its shift factor times the value of its unshifted series. -/
theorem entry_eq (i j) (τ : ℍ) : E.entry i j τ = qParam 1 (E.shift i * τ) * E.coreValue τ i j := by
  simp [E.expansion, coreValue_apply, PowerSeries.evalAt_def]

private theorem determinantSeries_converges (τ : ℍ) :
    (Summable fun n ↦ ‖PowerSeries.coeff n E.determinantSeries • qParam 1 τ ^ n‖) ∧
      E.determinantSeries.evalAt (qParam 1 τ) = Matrix.det (E.coreValue τ) := by
  set q := qParam 1 τ
  let g : Equiv.Perm (Fin s) → PowerSeries ℂ := fun σ ↦
    ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℂ) * ∏ i, E.coreSeries (σ i) i
  have hp (σ : Equiv.Perm (Fin s)) :
      Summable fun n ↦ ‖PowerSeries.coeff n (∏ i, E.coreSeries (σ i) i) • q ^ n‖ :=
    PowerSeries.summable_norm_coeff_prod_smul_pow Finset.univ
      fun i _ ↦ E.summable_norm_coreSeries (σ i) i τ
  have hpe (σ : Equiv.Perm (Fin s)) :
      (∏ i, E.coreSeries (σ i) i).evalAt q = ∏ i, (E.coreSeries (σ i) i).evalAt q :=
    PowerSeries.evalAt_prod_of_summable_norm Finset.univ
      fun i _ ↦ E.summable_norm_coreSeries (σ i) i τ
  have hsgn (σ : Equiv.Perm (Fin s)) : Summable fun n ↦
      ‖PowerSeries.coeff n ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℂ) • q ^ n‖ := by
    have hk : (((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) : PowerSeries ℂ) =
        ((Equiv.Perm.sign σ : ℤ) : PowerSeries ℂ) :=
      map_intCast (Polynomial.coeToPowerSeries.ringHom (R := ℂ)) _
    have h := PowerSeries.summable_norm_coeff_coe_smul_pow
      ((Equiv.Perm.sign σ : ℤ) : Polynomial ℂ) q
    rwa [hk] at h
  have hg (σ : Equiv.Perm (Fin s)) : Summable fun n ↦ ‖PowerSeries.coeff n (g σ) • q ^ n‖ :=
    PowerSeries.summable_norm_coeff_mul_smul_pow (hsgn σ) (hp σ)
  have hdet : E.determinantSeries = ∑ σ, g σ := by
    rw [determinantSeries_def, Matrix.det_apply']
  refine ⟨?_, ?_⟩
  · rw [hdet]
    refine (summable_sum (s := Finset.univ) fun σ _ ↦ hg σ).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    rw [map_sum, Finset.sum_smul]
    exact norm_sum_le _ _
  · rw [hdet, PowerSeries.evalAt_sum_of_summable_norm _ fun σ _ ↦ hg σ, Matrix.det_apply']
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [PowerSeries.evalAt_mul_of_summable_norm (hsgn σ) (hp σ), hpe σ,
      ← map_intCast (PowerSeries.C (R := ℂ)), PowerSeries.evalAt_C,
      Algebra.algebraMap_self_apply]
    simp only [coreValue_apply, q]

/-- The formal determinant series converges absolutely at every point of `ℍ`. -/
theorem summable_norm_determinantSeries (τ : ℍ) :
    Summable (fun n ↦ ‖PowerSeries.coeff n E.determinantSeries • qParam 1 τ ^ n‖) :=
  (E.determinantSeries_converges τ).1

/-- At `q = qParam 1 τ`, the determinant series sums to the determinant of the matrix
`E.coreValue τ` of unshifted entry values. -/
theorem hasSum_determinantSeries (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n E.determinantSeries • qParam 1 τ ^ n)
      (Matrix.det (E.coreValue τ)) :=
  (E.determinantSeries_converges τ).2 ▸
    PowerSeries.hasSum_evalAt_of_summable_norm (R := ℂ) (A := ℂ)
      (E.summable_norm_determinantSeries τ)

/-- The power series `X ^ m * D ^ t`, where `D` is the determinant series. -/
noncomputable def shiftedDeterminantSeries (t m : ℕ) : PowerSeries ℂ :=
  PowerSeries.X ^ m * E.determinantSeries ^ t

theorem shiftedDeterminantSeries_def (t m : ℕ) :
    E.shiftedDeterminantSeries t m = PowerSeries.X ^ m * E.determinantSeries ^ t :=
  (rfl)

/-- Evaluating the shifted determinant power series gives `q^m` times the determinant
power.  No leading coefficient of the determinant series is assumed nonzero. -/
theorem hasSum_shiftedDeterminantSeries (t m : ℕ) (τ : ℍ) :
    HasSum (fun n ↦ PowerSeries.coeff n (E.shiftedDeterminantSeries t m) • qParam 1 τ ^ n)
      (qParam 1 τ ^ m * Matrix.det (E.coreValue τ) ^ t) := by
  have hX := PowerSeries.summable_norm_coeff_coe_smul_pow (Polynomial.X ^ m : Polynomial ℂ)
    (qParam 1 τ)
  have hD := E.determinantSeries_converges τ
  have hDt := PowerSeries.summable_norm_coeff_pow_smul_pow hD.1 t
  have hXm : ((Polynomial.X ^ m : Polynomial ℂ) : PowerSeries ℂ) = PowerSeries.X ^ m := by simp
  have h := PowerSeries.hasSum_evalAt_of_summable_norm (R := ℂ) (A := ℂ)
    (PowerSeries.summable_norm_coeff_mul_smul_pow hX hDt)
  rw [PowerSeries.evalAt_mul_of_summable_norm hX hDt, PowerSeries.evalAt_coe,
    PowerSeries.evalAt_pow_of_summable_norm hD.1, hD.2, hXm, map_pow, Polynomial.aeval_X] at h
  rwa [shiftedDeterminantSeries_def]

/-- The determinant of the matrix of entries. -/
noncomputable def det (τ : ℍ) : ℂ :=
  (Matrix.of fun i j ↦ E.entry i j τ).det

theorem det_apply (τ : ℍ) : E.det τ = (Matrix.of fun i j ↦ E.entry i j τ).det :=
  (rfl)

/-- The determinant has the sum of the row shifts as its exponential prefactor. Since the
remaining factor is a determinant power series, cancellation of any number of leading
coefficients is allowed. -/
theorem det_expansion (τ : ℍ) :
    E.det τ = qParam 1 ((∑ i, E.shift i) * τ) * Matrix.det (E.coreValue τ) := by
  simp only [det_apply, E.entry_eq]
  rw [Matrix.det_mul_column]
  congr 1
  simp only [Function.Periodic.qParam, ← Complex.exp_sum]
  congr 1
  rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_div]

/-- Translation by one multiplies the determinant by the exponential of the total row shift. -/
theorem det_one_vadd (τ : ℍ) :
    E.det ((1 : ℝ) +ᵥ τ) = cexp (2 * π * I * ∑ i, E.shift i) * E.det τ := by
  have hq : qParam 1 ((1 : ℝ) +ᵥ τ) = qParam 1 τ := by
    rw [UpperHalfPlane.coe_vadd, add_comm]
    exact Periodic.periodic_qParam 1 τ
  have hcore : E.coreValue ((1 : ℝ) +ᵥ τ) = E.coreValue τ := by
    ext i j
    simp only [coreValue_apply, hq]
  rw [E.det_expansion, E.det_expansion, hcore, UpperHalfPlane.coe_vadd, mul_add,
    Periodic.qParam_add, mul_assoc]
  congr 1
  simp [Function.Periodic.qParam]

/-- If `m = t ∑ rᵢ` is an integer, then `det ^ t` is `q ^ m` times the `t`-th power of the
determinant of the unshifted values. -/
theorem det_pow_eq {t : ℕ} {m : ℤ} (hm : (m : ℂ) = t * ∑ i, E.shift i) (τ : ℍ) :
    E.det τ ^ t = qParam 1 τ ^ m * Matrix.det (E.coreValue τ) ^ t := by
  rw [E.det_expansion, mul_pow, Periodic.qParam_zpow, Function.Periodic.qParam,
    ← Complex.exp_natCast_mul, hm]
  congr 2
  ring

/-- If `m = t ∑ rᵢ` is an integer and `m + N ≥ 0`, then `det ^ t * q ^ N` is bounded at `i∞`. In
particular (`N = 0`), `det ^ t` is bounded at `i∞` when `t ∑ rᵢ` is a natural number. -/
theorem isBoundedAtImInfty_det_pow_mul_qParam_pow {t N : ℕ} {m : ℤ}
    (hm : (m : ℂ) = t * ∑ i, E.shift i) (hN : 0 ≤ m + N) :
    IsBoundedAtImInfty fun τ ↦ E.det τ ^ t * qParam 1 τ ^ N := by
  have heq (τ : ℍ) : E.det τ ^ t * qParam 1 τ ^ N =
      qParam 1 τ ^ (m + N).toNat * Matrix.det (E.coreValue τ) ^ t := by
    have hq : qParam 1 (τ : ℂ) ≠ 0 := Complex.exp_ne_zero _
    rw [E.det_pow_eq hm, ← zpow_natCast (qParam 1 (τ : ℂ)) (m + N).toNat,
      Int.toNat_of_nonneg hN, zpow_add₀ hq, zpow_natCast]
    ring
  have hq : IsBoundedAtImInfty fun τ : ℍ ↦ qParam 1 τ ^ (m + N).toNat := by
    refine isBoundedAtImInfty_iff.mpr ⟨1, 0, fun τ _ ↦ ?_⟩
    rw [norm_pow]
    refine pow_le_one₀ (norm_nonneg _) ?_
    rw [Function.Periodic.norm_qParam, Real.exp_le_one_iff, UpperHalfPlane.coe_im]
    have := τ.im_pos
    have := Real.pi_pos
    have : 0 ≤ 2 * π * τ.im := by positivity
    simp only [div_one]
    linarith
  have hD : IsBoundedAtImInfty fun τ ↦ Matrix.det (E.coreValue τ) ^ t := by
    have h := Filter.BoundedAtFilter.prod (Finset.range t) fun _ _ ↦
      UpperHalfPlane.isBoundedAtImInfty_of_hasSum_qExpansion one_pos E.hasSum_determinantSeries
    simp only [Finset.prod_const, Finset.card_range, Pi.pow_def] at h
    exact h
  have h := hq.mul hD
  simp only [Pi.mul_def, ← heq] at h
  exact h

/-- The `q`-expansion of a level-one modular form agreeing with `det ^ t` is the integral shift
times the power of the ordinary determinant series. -/
theorem qExpansion_eq_shiftedDeterminantSeries {K : ℤ} {t m : ℕ}
    {𝓕 : Type*} [FunLike 𝓕 ℍ ℂ] [ModularFormClass 𝓕 𝒮ℒ K]
    (G : 𝓕) (hG : ∀ τ, G τ = E.det τ ^ t) (hm : (m : ℂ) = t * ∑ i, E.shift i) :
    qExpansion 1 G = E.shiftedDeterminantSeries t m := by
  have hseries (τ : ℍ) :
      HasSum (fun n ↦ PowerSeries.coeff n (E.shiftedDeterminantSeries t m) •
        qParam 1 τ ^ n) (G τ) := by
    rw [hG, E.det_pow_eq (m := m) (by exact_mod_cast hm) τ, zpow_natCast]
    exact E.hasSum_shiftedDeterminantSeries t m τ
  ext n
  exact (ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL hseries n).symm

/-- The `q`-order of a level-one modular form agreeing with `det ^ t` is at least the integral
total shift `m = t ∑ rᵢ`. Extra leading cancellation can only increase this order. -/
theorem le_order_qExpansion {K : ℤ} {t m : ℕ}
    {𝓕 : Type*} [FunLike 𝓕 ℍ ℂ] [ModularFormClass 𝓕 𝒮ℒ K]
    (G : 𝓕) (hG : ∀ τ, G τ = E.det τ ^ t) (hm : (m : ℂ) = t * ∑ i, E.shift i) :
    (m : ℕ∞) ≤ (qExpansion 1 G).order := by
  rw [E.qExpansion_eq_shiftedDeterminantSeries G hG hm, shiftedDeterminantSeries_def]
  simp [PowerSeries.order_mul, PowerSeries.order_X_pow]

end ShiftedCuspMatrix

/-! ### Cusp expansions of the Serre iterates -/

/-- A semisimple cusp expansion of a family `F : Fin s → ℍ → ℂ`: each component is
`exp (2πi rᵢ τ)` times a power series in `q` that converges on `ℍ`, with a complex shift `rᵢ`. -/
structure SemisimpleCuspExpansion (F : Fin s → ℍ → ℂ) where
  /-- The cusp shift of each component. -/
  shift : Fin s → ℂ
  /-- The coefficients of the unshifted power series of each component. -/
  coeff : Fin s → ℕ → ℂ
  summable : ∀ i (τ : ℍ), Summable fun n ↦ coeff i n * qParam 1 τ ^ n
  expansion : ∀ i (τ : ℍ), F i τ = qParam 1 (shift i * τ) * ∑' n, coeff i n * qParam 1 τ ^ n

namespace SemisimpleCuspExpansion

variable {F : Fin s → ℍ → ℂ} (E : SemisimpleCuspExpansion F)

/-- The coefficient series of the Serre iterate `∂_k^[j] F i`: the formal iterated Serre
operator `FormalSerre.serreIterate` with shift `rᵢ` and the `q`-series `formalE2` of `E₂`, applied
to the coefficient series of `F i`. -/
noncomputable def serreJetSeries (k : ℤ) (j : ℕ) (i : Fin s) : PowerSeries ℂ :=
  FormalSerre.serreIterate k (E.shift i) formalE2 j (PowerSeries.mk (E.coeff i))

theorem serreJetSeries_def (k : ℤ) (j : ℕ) (i : Fin s) :
    E.serreJetSeries k j i =
      FormalSerre.serreIterate k (E.shift i) formalE2 j (PowerSeries.mk (E.coeff i)) :=
  (rfl)

@[simp]
theorem serreJetSeries_zero (k : ℤ) (i : Fin s) :
    E.serreJetSeries k 0 i = PowerSeries.mk (E.coeff i) := by
  rw [serreJetSeries_def, FormalSerre.serreIterate_zero]

/-- Each Serre iterate raises the weight by `2`: the coefficient series of `∂_k^[j + 1] F i` is
the formal Serre step of weight `k + 2 j` applied to that of `∂_k^[j] F i`. -/
theorem serreJetSeries_succ (k : ℤ) (j : ℕ) (i : Fin s) :
    E.serreJetSeries k (j + 1) i =
      FormalSerre.serreStep (k + 2 * j) (E.shift i) formalE2 (E.serreJetSeries k j i) := by
  rw [serreJetSeries_def, serreJetSeries_def, FormalSerre.serreIterate_succ]

/-- **Cusp expansions of the Serre iterates.** The iterate `∂_k^[j] F i` has the same cusp shift
as `F i`, with the coefficient series `E.serreJetSeries k j i`, which converges on `ℍ`. -/
theorem serreIter_eq (k : ℤ) (j : ℕ) (i : Fin s) :
    (∀ τ : ℍ, Summable fun n ↦ PowerSeries.coeff n (E.serreJetSeries k j i) * qParam 1 τ ^ n) ∧
    serreIter k j (F i) = fun τ : ℍ ↦ qParam 1 (E.shift i * τ) *
      ∑' n, PowerSeries.coeff n (E.serreJetSeries k j i) * qParam 1 τ ^ n := by
  induction j with
  | zero =>
      refine ⟨fun τ ↦ by simpa using E.summable i τ, ?_⟩
      funext τ
      simp [E.expansion i τ]
  | succ j ih =>
      have h := UpperHalfPlane.serreDerivative_qParam_mul_tsum (E.shift i) (k + 2 * j) _ ih.1
      rw [serreJetSeries_succ]
      refine ⟨h.1, ?_⟩
      rw [serreIter_succ, ih.2, ← h.2]

include E in
/-- The components of a family with a semisimple cusp expansion are holomorphic. -/
theorem mdifferentiable (i : Fin s) : MDiff (F i) := by
  have h := (E.serreIter_eq 0 0 i).2
  rw [serreIter_zero] at h
  rw [h]
  exact UpperHalfPlane.mdifferentiable_qParam_mul_tsum _ _ (E.serreIter_eq 0 0 i).1

/-- The Serre jet matrix `(∂_k^[j] F i)ᵢⱼ` with the row-shifted expansion of
`serreIter_eq`. -/
noncomputable def serreJets (k : ℤ) : ShiftedCuspMatrix s where
  entry i j := serreIter k j (F i)
  shift := E.shift
  coeff i j := fun n ↦ PowerSeries.coeff n (E.serreJetSeries k j i)
  summable i j τ := (E.serreIter_eq k j i).1 τ
  expansion i j τ := congrFun (E.serreIter_eq k j i).2 τ

@[simp]
theorem entry_serreJets (k : ℤ) (i j : Fin s) : (E.serreJets k).entry i j = serreIter k j (F i) :=
  (rfl)

@[simp]
theorem shift_serreJets (k : ℤ) : (E.serreJets k).shift = E.shift :=
  (rfl)

@[simp]
theorem coeff_serreJets (k : ℤ) (i j : Fin s) (n : ℕ) :
    (E.serreJets k).coeff i j n = PowerSeries.coeff n (E.serreJetSeries k j i) :=
  (rfl)

/-- The determinant of the Serre jet matrix is the modular Wronskian. -/
theorem det_serreJets (k : ℤ) : (E.serreJets k).det = modularWronskian k F := by
  funext τ
  simp only [ShiftedCuspMatrix.det_apply, entry_serreJets, modularWronskian_apply]

end SemisimpleCuspExpansion

/-! ### The modular Wronskian as a level-one form -/

variable {k : ℤ}

private theorem modularWronskian_pow_slash (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hF : ∀ i, MDiff (F i))
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (γ : SL(2, ℤ)) :
    (modularWronskian k F ^ 12) ∣[12 * ((s : ℤ) * (k + s - 1))] γ =
      modularWronskian k F ^ 12 := by
  have h := _root_.ModularForm.pow_slash_SL2 12 ((s : ℤ) * (k + s - 1)) γ (modularWronskian k F)
  rw [Nat.cast_ofNat] at h
  rw [h, modularWronskian_slash hF (hρ γ)]
  funext τ
  simp [mul_pow, ModularGroup.det_apply_pow_twelve_eq_one ρ γ]

private theorem discriminant_pow_slash (N : ℕ) (γ : SL(2, ℤ)) :
    (_root_.ModularForm.discriminant ^ N) ∣[12 * (N : ℤ)] γ =
      _root_.ModularForm.discriminant ^ N := by
  rw [mul_comm, _root_.ModularForm.pow_slash_SL2,
    SlashInvariantForm.slash_action_generators_SL2Z _root_.ModularForm.discriminant_S_invariant
      _root_.ModularForm.discriminant_T_invariant γ]

private theorem isBoundedAtImInfty_modularWronskian_pow_mul {F : Fin s → ℍ → ℂ}
    (E : SemisimpleCuspExpansion F) {m : ℤ} (hm : (m : ℂ) = 12 * ∑ i, E.shift i) {N : ℕ}
    (hN : 0 ≤ m + N) :
    IsBoundedAtImInfty (modularWronskian k F ^ 12 * _root_.ModularForm.discriminant ^ N) := by
  have hdet := (E.serreJets k).isBoundedAtImInfty_det_pow_mul_qParam_pow (t := 12)
    (by rw [SemisimpleCuspExpansion.shift_serreJets]; exact_mod_cast hm) hN
  have hP := (_root_.ModularForm.tendsto_atImInfty_tprod_one_sub_eta_q_pow.pow N).isBigO_one ℝ
  have hfun : modularWronskian k F ^ 12 * _root_.ModularForm.discriminant ^ N =
      (fun τ : ℍ ↦ (E.serreJets k).det τ ^ 12 * qParam 1 τ ^ N) *
        fun τ : ℍ ↦ (∏' n : ℕ, (1 - _root_.ModularForm.eta_q n τ) ^ 24) ^ N := by
    funext τ
    simp only [Pi.mul_apply, Pi.pow_apply, E.det_serreJets k,
      _root_.ModularForm.discriminant_eq_q_prod, mul_pow]
    ring
  rw [hfun]
  exact hdet.mul hP

private theorem modularWronskian_pow_mul_slash (ρ : SL(2, ℤ) →* GL (Fin s) ℂ)
    {F : Fin s → ℍ → ℂ} (hF : ∀ i, MDiff (F i))
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (N : ℕ) (γ : SL(2, ℤ)) :
    (modularWronskian k F ^ 12 * _root_.ModularForm.discriminant ^ N) ∣[
        12 * ((s : ℤ) * (k + s - 1)) + 12 * N] γ =
      modularWronskian k F ^ 12 * _root_.ModularForm.discriminant ^ N := by
  rw [_root_.ModularForm.mul_slash_SL2, modularWronskian_pow_slash ρ hF hρ γ,
    discriminant_pow_slash N γ]

/-- For a family `F` transforming under a representation `ρ` of `SL(2, ℤ)` with a semisimple cusp
expansion whose total shift satisfies `12 ∑ rᵢ = m ∈ ℤ`, and for `N` with `m + N ≥ 0`, the function
`W ^ 12 Δ ^ N` as a level-one modular form of weight `12 s (k + s - 1) + 12 N`, where
`W = modularWronskian k F`. With `N = 0`, this is `W ^ 12` for nonnegative total shift. -/
noncomputable def modularWronskianPowForm (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) {m : ℤ} (hm : (m : ℂ) = 12 * ∑ i, E.shift i) (N : ℕ)
    (hN : 0 ≤ m + N) :
    _root_.ModularForm 𝒮ℒ (12 * ((s : ℤ) * (k + s - 1)) + 12 * N) where
  toFun := modularWronskian k F ^ 12 * _root_.ModularForm.discriminant ^ N
  slash_action_eq' := fun _ ⟨γ, hγ⟩ ↦
    hγ ▸ modularWronskian_pow_mul_slash ρ E.mdifferentiable hρ N γ
  holo' := ((mdifferentiable_modularWronskian E.mdifferentiable k).pow 12).mul
    ((by simpa using ModularFormClass.holo CuspForm.discriminant :
      MDiff _root_.ModularForm.discriminant).pow N)
  bdd_at_cusps' hc := (OnePoint.isBoundedAt_iff_forall_SL2Z hc).mpr fun γ _ ↦ by
    rw [modularWronskian_pow_mul_slash ρ E.mdifferentiable hρ N γ]
    exact isBoundedAtImInfty_modularWronskian_pow_mul E hm hN

@[simp]
theorem modularWronskianPowForm_apply (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) {m : ℤ} (hm : (m : ℂ) = 12 * ∑ i, E.shift i) (N : ℕ)
    (hN : 0 ≤ m + N) (τ : ℍ) :
    modularWronskianPowForm ρ hρ E hm N hN τ =
      modularWronskian k F τ ^ 12 * _root_.ModularForm.discriminant τ ^ N :=
  (rfl)

/-- If the modular Wronskian of `F` is not identically zero, then `det ρ(T) = exp (2πi ∑ rᵢ)`,
where the `rᵢ` are the cusp shifts. -/
theorem det_apply_T_eq_exp (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) (hW : modularWronskian k F ≠ 0) :
    (ρ ModularGroup.T : Matrix (Fin s) (Fin s) ℂ).det = cexp (2 * π * I * ∑ i, E.shift i) := by
  obtain ⟨τ, hτ⟩ : ∃ τ, modularWronskian k F τ ≠ 0 := Function.ne_iff.mp hW
  have hslash := congrFun (modularWronskian_slash E.mdifferentiable (hρ ModularGroup.T)) τ
  have hT : (modularWronskian k F ∣[(s : ℤ) * (k + s - 1)] ModularGroup.T) τ =
      modularWronskian k F ((1 : ℝ) +ᵥ τ) := by
    simpa using slash_T_zpow_apply ((s : ℤ) * (k + s - 1)) 1 (modularWronskian k F) τ
  rw [hT, ← E.det_serreJets k, (E.serreJets k).det_one_vadd, E.det_serreJets k,
    E.shift_serreJets] at hslash
  exact (mul_right_cancel₀ hτ hslash).symm

/-- If the modular Wronskian of `F` is not identically zero, then `12 ∑ rᵢ` is an integer, where
the `rᵢ` are the cusp shifts. -/
theorem exists_intCast_eq_twelve_mul_sum_shift (ρ : SL(2, ℤ) →* GL (Fin s) ℂ)
    {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) (hW : modularWronskian k F ≠ 0) :
    ∃ m : ℤ, (m : ℂ) = 12 * ∑ i, E.shift i := by
  have h := ModularGroup.det_apply_pow_twelve_eq_one ρ ModularGroup.T
  rw [det_apply_T_eq_exp ρ hρ E hW, ← Complex.exp_natCast_mul, Complex.exp_eq_one_iff] at h
  obtain ⟨m, hm⟩ := h
  refine ⟨m, mul_right_cancel₀ Complex.two_pi_I_ne_zero ?_⟩
  rw [← hm]
  push_cast
  ring

/-- **A Mason-type cusp-weight inequality.** Let `F : Fin s → ℍ → ℂ` transform in weight `k`
under a representation `ρ : SL(2, ℤ) →* GL (Fin s) ℂ`, and have a semisimple cusp expansion `E`
with complex shifts `rᵢ`. If the components are linearly independent, then
`12 ∑ Re rᵢ ≤ s (k + s - 1)`, and so `12 (∑ Re rᵢ) / s - (s - 1) ≤ k` for `s > 0`. -/
theorem mason_cusp_weight_inequality (ρ : SL(2, ℤ) →* GL (Fin s) ℂ) {F : Fin s → ℍ → ℂ}
    (hρ : ∀ (γ : SL(2, ℤ)) i, F i ∣[k] γ = ∑ l, (ρ γ : Matrix (Fin s) (Fin s) ℂ) i l • F l)
    (E : SemisimpleCuspExpansion F) (hli : LinearIndependent ℂ F) :
    12 * ∑ i, (E.shift i).re ≤ (s : ℝ) * (k + s - 1) ∧
      (0 < s → 12 * (∑ i, (E.shift i).re) / s - (s - 1) ≤ (k : ℝ)) := by
  set K : ℤ := (s : ℤ) * (k + s - 1) with hKdef
  have hW : modularWronskian k F ≠ 0 := modularWronskian_ne_zero E.mdifferentiable hli k
  obtain ⟨τ₀, hτ₀⟩ : ∃ τ, modularWronskian k F τ ≠ 0 := Function.ne_iff.mp hW
  obtain ⟨m, hm⟩ := exists_intCast_eq_twelve_mul_sum_shift ρ hρ E hW
  have hre : 12 * ∑ i, (E.shift i).re = m := by
    have h := congrArg Complex.re hm
    simp only [Complex.intCast_re, Complex.re_sum, Complex.mul_re, Complex.re_ofNat,
      Complex.im_ofNat, zero_mul, sub_zero] at h
    exact h.symm
  set N := (-m).toNat
  have hN : 0 ≤ m + N := by omega
  set G := modularWronskianPowForm ρ hρ E hm N hN
  have hGτ₀ : G τ₀ ≠ 0 := by
    rw [modularWronskianPowForm_apply]
    exact mul_ne_zero (pow_ne_zero 12 hτ₀)
      (pow_ne_zero N (_root_.ModularForm.discriminant_ne_zero τ₀))
  have hG : G ≠ 0 := fun h ↦ hGτ₀ (by simp [h])
  have hKN : 0 ≤ 12 * K + 12 * N := by
    by_contra hneg
    exact hGτ₀ (congrFun (ModularFormClass.levelOne_neg_weight_eq_zero (by omega) G) τ₀)
  have hle : m ≤ K := by
    rcases lt_or_ge m 0 with hneg | hnonneg
    · omega
    · -- For `m ≥ 0`, `G = W ^ 12` has `q`-order at least `m`; apply the level-one Sturm bound.
      have hN0 : N = 0 := by omega
      have hmN : ((m.toNat : ℕ) : ℂ) = (12 : ℕ) * ∑ i, (E.serreJets k).shift i := by
        rw [E.shift_serreJets, Nat.cast_ofNat, ← hm]
        exact_mod_cast Int.toNat_of_nonneg hnonneg
      have horder := (E.serreJets k).le_order_qExpansion G
        (fun τ ↦ by rw [modularWronskianPowForm_apply, hN0, pow_zero, mul_one, E.det_serreJets])
        hmN
      have hsturm : m.toNat ≤ (12 * K + 12 * N).toNat / 12 := by
        by_contra hnot
        exact hG (_root_.ModularForm.sturm_bound_levelOne
          ((ENat.natCast_lt_natCast.mpr (Nat.lt_of_not_ge hnot)).trans_le horder))
      omega
  have hmain : 12 * ∑ i, (E.shift i).re ≤ (s : ℝ) * (k + s - 1) := by
    rw [hre]
    have h : (m : ℝ) ≤ K := by exact_mod_cast hle
    simpa [hKdef] using h
  refine ⟨hmain, fun hs ↦ ?_⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  rw [sub_le_iff_le_add, div_le_iff₀ hsR]
  nlinarith

end ModularForm
end TauCeti

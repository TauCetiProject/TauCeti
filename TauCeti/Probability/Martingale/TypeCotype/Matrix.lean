/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Probability.Martingale.TypeCotype.CotypeTop
import TauCeti.Probability.Martingale.TypeCotype.Duality

/-!
# Martingale differences on finite spaces as scalar matrices

Let `ν` be a finite measure on a finite discrete space `K` with a filtration `F`. The `j`-th
conditional difference `TauCeti.condDiff ν F g j` of a function `g` is `E₀ g` for `j = 0` and
`E_j g - E_{j-1} g` for `j ≥ 1`, where `E_j` is the conditional expectation given `F j`. Since
conditional expectations on `K` act on functions with values in every real Banach space by one
real matrix (`TauCeti.condExp_ae_eq_sum_smul`), so do the conditional differences: their matrices
are `TauCeti.diffCoeff ν F j` (`TauCeti.ae_sum_diffCoeff_smul_eq`).

Two operators assembled from these matrices are bounded by martingale type and cotype:

* the synthesis map `(u₀, …, uₙ) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j`, from
  `L^q(ν ⊗ count; X)` to `L^q(ν; X)`, has norm at most twice the type constant of `X`
  (`TauCeti.MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le`);
* the difference map `u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)`, from `L^q(ν; X)` to
  `L^q(ν ⊗ count; X)`, has norm at most the cotype constant of `X`
  (`TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`), and from `L^∞(ν; X)` to
  `L^∞(ν ⊗ count; X)` it has norm at most `2` for every Banach space `X`, which is martingale
  cotype `∞` (`TauCeti.eLpNorm_sum_diffCoeff_smul_top_le`).

For a martingale `f`, the difference map sends the terminal value `f n` to the differences
`TauCeti.jumpDiff f j` (`MeasureTheory.Martingale.ae_condDiff_eq_jumpDiff`), each difference is its
own conditional difference (`MeasureTheory.Martingale.ae_condDiff_jumpDiff_eq`), and the `Lᵠ`
norm of the jump norm is the `L^q(ν ⊗ count)` seminorm of the differences
(`TauCeti.eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff`). Since the matrices do not depend on the target
space, these bounds pass to interpolation spaces of couples whose endpoints carry them.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section General

variable {K : Type*} {mK : MeasurableSpace K} {ν : Measure K}
  {F : Filtration ℕ mK}

/-- The `j`-th conditional difference of a function `g`: `E₀ g` for `j = 0` and
`E_j g - E_{j-1} g` for `j ≥ 1`, where `E_j` is the conditional expectation given `F j`. -/
noncomputable def condDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure K) (F : Filtration ℕ mK) (g : K → E) (j : ℕ) (x : K) : E :=
  ν[g | F j] x - if j = 0 then 0 else ν[g | F (j - 1)] x

section condDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unfolding lemma for `TauCeti.condDiff`. -/
theorem condDiff_def (g : K → E) (j : ℕ) (x : K) :
    condDiff ν F g j x = ν[g | F j] x - if j = 0 then 0 else ν[g | F (j - 1)] x :=
  (rfl)

/-- The initial conditional difference is `E₀ g`. -/
@[simp]
theorem condDiff_zero (g : K → E) (x : K) : condDiff ν F g 0 x = ν[g | F 0] x := by
  simp [condDiff_def]

/-- The conditional difference of index `j + 1` is `E_{j+1} g - E_j g`. -/
@[simp]
theorem condDiff_succ (g : K → E) (j : ℕ) (x : K) :
    condDiff ν F g (j + 1) x = ν[g | F (j + 1)] x - ν[g | F j] x := by
  simp [condDiff_def]

/-- The conditional differences of `g` are the differences of the martingale `j ↦ E_j g`. -/
theorem condDiff_eq_jumpDiff (g : K → E) (j : ℕ) (x : K) :
    condDiff ν F g j x = jumpDiff (fun i ↦ ν[g | F i]) j x := by
  cases j <;> simp

end condDiff

/-- The matrix of the `j`-th conditional difference: `diffCoeff ν F j x y` is the value at `x` of
the `j`-th conditional difference of the point mass at `y`. -/
noncomputable def diffCoeff [Fintype K] [DecidableEq K] (ν : Measure K)
    (F : Filtration ℕ mK) (j : ℕ) (x y : K) : ℝ :=
  condDiff ν F (fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ)) j x y

/-- Unfolding lemma for `TauCeti.diffCoeff`. -/
theorem diffCoeff_def [Fintype K] [DecidableEq K] (j : ℕ) (x y : K) :
    diffCoeff ν F j x y = condDiff ν F (fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ)) j x y :=
  (rfl)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **The conditional differences are scalar matrices.** On a finite discrete space, the
conditional differences act on functions with values in every Banach space by the matrices
`diffCoeff ν F j`, for all `j` simultaneously almost everywhere. -/
theorem ae_sum_diffCoeff_smul_eq [DiscreteMeasurableSpace K] [Fintype K] [DecidableEq K]
    [IsFiniteMeasure ν] (g : ℕ → K → E) :
    ∀ᵐ x ∂ν, ∀ j, ∑ y, diffCoeff ν F j x y • g j y = condDiff ν F (g j) j x := by
  rw [ae_all_iff]
  intro j
  filter_upwards [condExp_ae_eq_sum_smul ν (F j) (g j),
    condExp_ae_eq_sum_smul ν (F (j - 1)) (g j)] with x h₁ h₂
  simp only [diffCoeff_def, condDiff_def, h₁, h₂, Pi.sub_apply]
  split_ifs
  · simp
  · simp [sub_smul, Finset.sum_sub_distrib]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The `Lᵠ` seminorm of the jump norm of `f` up to time `n` is the `Lᵠ` seminorm of the
differences of `f` on `K × {0, …, n}`, with the counting measure in the time variable. -/
theorem eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff [DiscreteMeasurableSpace K] [Finite K]
    (f : ℕ → K → E) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (jumpNorm f n q) (.ofReal q) ν =
      eLpNorm (fun z : K × Fin (n + 1) ↦ jumpDiff f z.2 z.1) (.ofReal q)
        (ν.prod Measure.count) := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm .of_discrete]
  congr 1
  funext x
  rw [eLpNorm_count_fin_eq_sum_range (fun j ↦ jumpDiff f j x) (n + 1) hq, jumpNorm_eq_sum_jumpTerm]
  simp only [jumpTerm_eq_enorm_jumpDiff]

omit [CompleteSpace E] in
/-- For a martingale, the conditional differences of the terminal value are its differences. -/
theorem _root_.MeasureTheory.Martingale.ae_condDiff_eq_jumpDiff {f : ℕ → K → E}
    (hf : Martingale f F ν) {n : ℕ} :
    ∀ᵐ x ∂ν, ∀ j ≤ n, condDiff ν F (f n) j x = jumpDiff f j x := by
  have h : ∀ᵐ x ∂ν, ∀ j, j ≤ n → ν[f n | F j] x = f j x := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ≤ n
    · filter_upwards [hf.condExp_ae_eq hj] with x hx using fun _ ↦ hx
    · exact .of_forall fun _ h ↦ absurd h hj
  filter_upwards [h] with x hx j hj
  cases j with
  | zero => simp [hx 0 hj]
  | succ j => simp [hx (j + 1) hj, hx j (by omega)]

/-- For a martingale on a finite space, each difference is its own conditional difference. -/
theorem _root_.MeasureTheory.Martingale.ae_condDiff_jumpDiff_eq [DiscreteMeasurableSpace K]
    [Finite K] [IsFiniteMeasure ν]
    {f : ℕ → K → E} (hf : Martingale f F ν) :
    ∀ᵐ x ∂ν, ∀ j, condDiff ν F (jumpDiff f j) j x = jumpDiff f j x := by
  rw [ae_all_iff]
  intro j
  cases j with
  | zero =>
    have hd : jumpDiff f 0 = f 0 := funext (jumpDiff_zero f)
    have h₀ := condExp_of_stronglyMeasurable (μ := ν) (F.le 0) (hf.stronglyMeasurable 0)
      Integrable.of_finite
    exact .of_forall fun x ↦ by simp [hd, h₀]
  | succ j =>
    have hd : jumpDiff f (j + 1) = f (j + 1) - f j := funext (jumpDiff_succ f j)
    -- `E_{j+1}` fixes `f (j + 1) - f j`.
    have hj := condExp_of_stronglyMeasurable (μ := ν) (F.le (j + 1))
      ((hf.stronglyMeasurable (j + 1)).sub ((hf.stronglyMeasurable j).mono (F.mono j.le_succ)))
      Integrable.of_finite
    -- `E_j (f (j + 1) - f j) = f j - f j = 0`.
    have h₁ := hf.condExp_ae_eq (i := j) (j := j + 1) j.le_succ
    have h₂ : ν[f j | F j] = f j :=
      condExp_of_stronglyMeasurable (F.le _) (hf.stronglyMeasurable _) Integrable.of_finite
    have h₃ := condExp_sub (m := F j) (μ := ν) (Integrable.of_finite (f := f (j + 1)))
      (Integrable.of_finite (f := f j))
    filter_upwards [h₁, h₃] with x hx₁ hx₃
    simp only [condDiff_succ, hd, hj, hx₃, Pi.sub_apply, hx₁, h₂, sub_self, sub_zero]

/-- **The difference matrix at the exponent `∞`.** For every Banach space `X`, the matrix of
`u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)` maps `L^∞(ν; X)` to `L^∞(ν ⊗ count; X)` with
constant `2`: every Banach space has martingale cotype `∞`. -/
theorem eLpNorm_sum_diffCoeff_smul_top_le [DiscreteMeasurableSpace K] [Fintype K]
    [DecidableEq K] [IsFiniteMeasure ν] (n : ℕ) (u : K → E) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) ∞
      (ν.prod Measure.count) ≤ 2 * eLpNorm u ∞ ν := by
  set g : ℕ → K → E := fun j ↦ ν[u | F j]
  -- The maximal jump of the martingale `Eⱼ u` bounds every difference almost everywhere.
  have hmax : ∀ᵐ x ∂ν, ∀ j ≤ n, ‖jumpDiff g j x‖ₑ ≤ eLpNorm (jumpMax g n) ∞ ν := by
    filter_upwards [ae_le_eLpNormEssSup (f := jumpMax g n) (μ := ν)] with x hx j hj
    rw [← jumpTerm_eq_enorm_jumpDiff, eLpNorm_exponent_top .of_discrete]
    exact (jumpTerm_le_jumpMax g hj x).trans (by simpa only [eNorm_eq_self] using hx)
  calc _ ≤ eLpNorm (jumpMax g n) ∞ ν := by
        rw [eLpNorm_exponent_top (by fun_prop)]
        refine eLpNormEssSup_le_of_ae_eNorm_bound ?_
        filter_upwards [Measure.quasiMeasurePreserving_fst.ae
          (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ u),
          Measure.quasiMeasurePreserving_fst.ae hmax] with z hz hz'
        rw [hz z.2, condDiff_eq_jumpDiff]
        exact hz' z.2 (Nat.lt_succ_iff.1 z.2.isLt)
    _ ≤ 2 * eLpNorm (g n) ∞ ν := (martingale_condExp u F ν).eLpNorm_jumpMax_top_le n
    _ ≤ 2 * eLpNorm u ∞ ν := by gcongr; exact eLpNorm_condExp_le_eLpNorm u le_top

end General

/-! The type and cotype bounds quantify over martingales on spaces in `Type`, so the two matrix
bounds below are stated for `K : Type`. -/

variable {K : Type} {mK : MeasurableSpace K} {ν : Measure K} {F : Filtration ℕ mK}

/-- **The synthesis matrix under a type bound.** If `X` has martingale type `q` with outer
exponent `q` and constant `C`, the matrix of `(u₀, …, uₙ) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j`
maps `L^q(ν ⊗ count; X)` to `L^q(ν; X)` with constant `2 C`. -/
theorem MartingaleTypeBound.eLpNorm_sum_diffCoeff_smul_le [DiscreteMeasurableSpace K] [Fintype K]
    [DecidableEq K] [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (h : MartingaleTypeBound X q q C) (n : ℕ)
    (u : K × Fin (n + 1) → X) :
    eLpNorm (fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z) (.ofReal q) ν ≤
      ↑(2 * C) * eLpNorm u (.ofReal q) (ν.prod Measure.count) := by
  set v : ℕ → K → X := fun j y ↦ if hj : j < n + 1 then u (y, ⟨j, hj⟩) else 0
  have hv (j : Fin (n + 1)) (y : K) : v j y = u (y, j) := by
    simp only [v, dite_eq_left j.isLt, Fin.eta]
  have hsyn := h.eLpNorm_condExp_add_sum_condExp_sub_le hq le_rfl (ν := ν) (F := F) (v := v)
    (fun _ ↦ .of_discrete) n
  -- The synthesis is the matrix applied to `u`.
  have hL : (fun x ↦ ν[v 0 | F 0] x +
      ∑ s ∈ range n, (ν[v (s + 1) | F (s + 1)] x - ν[v (s + 1) | F s] x)) =ᵐ[ν]
        fun x ↦ ∑ z, diffCoeff ν F z.2 x z.1 • u z := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) v] with x hx
    simp_rw [Fintype.sum_prod_type_right, ← hv, hx,
      Fin.sum_univ_eq_sum_range (fun j ↦ condDiff ν F (v j) j x), Finset.sum_range_succ',
      condDiff_succ, condDiff_zero]
    simp [add_comm]
  -- The `ℓ^q` norm of the sequence `v` is the `L^q(count)` seminorm of `u` in the time variable.
  have hR : eLpNorm (fun x ↦ (∑' j, ‖v j x‖ₑ ^ q) ^ (1 / q)) (.ofReal q) ν =
      eLpNorm u (.ofReal q) (ν.prod Measure.count) := by
    rw [eLpNorm_prod_eq_eLpNorm_eLpNorm .of_discrete]
    congr 1
    funext x
    have hq0 : 0 < q := by linarith
    -- `v` vanishes after time `n`.
    have hvn (j : ℕ) (hj : j ∉ range (n + 1)) : ‖v j x‖ₑ ^ q = 0 := by
      have hj' : ¬j ≤ n := by simpa [Nat.lt_succ_iff] using hj
      simp [v, hj', hq0]
    simp only [← hv]
    rw [eLpNorm_count_fin_eq_sum_range (fun j ↦ v j x) (n + 1) hq0, tsum_eq_sum hvn]
  rw [eLpNorm_congr_ae hL.symm]
  refine hsyn.trans_eq ?_
  rw [hR, ENNReal.div_self (by simpa using hq.trans_lt' zero_lt_one) ENNReal.ofReal_ne_top,
    ENNReal.one_rpow, mul_one]
  push_cast
  ring

/-- **The difference matrix under a cotype bound.** If `X` has martingale cotype `q` with outer
exponent `q` and constant `C`, the matrix of `u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)` maps
`L^q(ν; X)` to `L^q(ν ⊗ count; X)` with constant `C`. -/
theorem MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le [DiscreteMeasurableSpace K]
    [Fintype K] [DecidableEq K]
    [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (h : MartingaleCotypeBound X q q C) (n : ℕ)
    (u : K → X) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) (.ofReal q)
      (ν.prod Measure.count) ≤ C * eLpNorm u (.ofReal q) ν := by
  have hg : Martingale (fun j ↦ ν[u | F j]) F ν := martingale_condExp u F ν
  -- The matrix applied to `u` gives the differences of the martingale `Eⱼ u`.
  have hL : eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) (.ofReal q)
      (ν.prod Measure.count) = eLpNorm (jumpNorm (fun j ↦ ν[u | F j]) n q) (.ofReal q) ν := by
    rw [eLpNorm_jumpNorm_eq_eLpNorm_jumpDiff _ n (by linarith)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ u)] with z hz
    exact (hz z.2).trans (condDiff_eq_jumpDiff _ _ _)
  rw [hL]
  exact (h.eLpNorm_jumpNorm_le hg n).trans
    (by gcongr; exact eLpNorm_condExp_le_eLpNorm u (by simpa using hq))

end TauCeti

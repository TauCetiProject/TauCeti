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
  (`TauCeti.MartingaleCotypeBound.eLpNorm_sum_diffCoeff_smul_le`).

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

variable {K : Type} {mK : MeasurableSpace K} {ν : Measure K}
  {F : Filtration ℕ mK}

/-- The `j`-th conditional difference of a function `g`: `E₀ g` for `j = 0` and
`E_j g - E_{j-1} g` for `j ≥ 1`, where `E_j` is the conditional expectation given `F j`. -/
noncomputable def condDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure K) (F : Filtration ℕ mK) (g : K → E) (j : ℕ) (x : K) : E :=
  ν[g | F j] x - if j = 0 then 0 else ν[g | F (j - 1)] x

/-- The conditional differences of `g` are the differences of the martingale `j ↦ E_j g`. -/
theorem condDiff_eq_jumpDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : K → E) (j : ℕ) (x : K) : condDiff ν F g j x = jumpDiff (fun i ↦ ν[g | F i]) j x := by
  simp only [condDiff, jumpDiff_def]

/-- The matrix of the `j`-th conditional difference: `diffCoeff ν F j x y` is the value at `x` of
the `j`-th conditional difference of the point mass at `y`. -/
noncomputable def diffCoeff [Fintype K] [DecidableEq K] (ν : Measure K)
    (F : Filtration ℕ mK) (j : ℕ) (x y : K) : ℝ :=
  condDiff ν F (fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ)) j x y

/-- The `L^q` seminorm for the counting measure of the first `n + 1` terms of a sequence. -/
private theorem eLpNorm_count_fin_eq_sum_range {G : Type*} [NormedAddCommGroup G] (g : ℕ → G)
    (n : ℕ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (fun j : Fin (n + 1) ↦ g j) (.ofReal q) Measure.count =
      (∑ j ∈ range (n + 1), ‖g j‖ₑ ^ q) ^ (1 / q) := by
  rw [eLpNorm_count_eq_tsum (by simpa using hq) ENNReal.ofReal_ne_top, tsum_fintype,
    ENNReal.toReal_ofReal hq.le, Fin.sum_univ_eq_sum_range (fun j ↦ ‖g j‖ₑ ^ q)]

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
  simp only [diffCoeff, condDiff, h₁, h₂, Pi.sub_apply]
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
  rw [eLpNorm_count_fin_eq_sum_range (fun j ↦ jumpDiff f j x) n hq, jumpNorm_eq_sum_jumpTerm]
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
  simp only [condDiff, jumpDiff_def, hx j hj]
  split_ifs
  · rfl
  · rw [hx (j - 1) (by omega)]

/-- For a martingale on a finite space, each difference is its own conditional difference. -/
theorem _root_.MeasureTheory.Martingale.ae_condDiff_jumpDiff_eq [DiscreteMeasurableSpace K]
    [Finite K] [IsFiniteMeasure ν]
    {f : ℕ → K → E} (hf : Martingale f F ν) :
    ∀ᵐ x ∂ν, ∀ j, condDiff ν F (jumpDiff f j) j x = jumpDiff f j x := by
  rw [ae_all_iff]
  intro j
  have hm : StronglyMeasurable[F j] (jumpDiff f j) := by
    rw [show jumpDiff f j = fun x ↦ f j x - if j = 0 then 0 else f (j - 1) x from
      funext (jumpDiff_def f j)]
    split_ifs
    · simpa using hf.stronglyMeasurable j
    · exact (hf.stronglyMeasurable j).sub ((hf.stronglyMeasurable (j - 1)).mono (F.mono (by omega)))
  have hj := condExp_of_stronglyMeasurable (μ := ν) (F.le j) hm Integrable.of_finite
  rcases Nat.eq_zero_or_pos j with rfl | hj0
  · exact .of_forall fun x ↦ by simp [condDiff, hj]
  -- `E_{j-1} (f j - f (j - 1)) = f (j - 1) - f (j - 1) = 0`.
  have h₁ := hf.condExp_ae_eq (i := j - 1) (j := j) (by omega)
  have h₂ : ν[f (j - 1) | F (j - 1)] = f (j - 1) :=
    condExp_of_stronglyMeasurable (F.le _) (hf.stronglyMeasurable _) Integrable.of_finite
  have h₃ := condExp_sub (m := F (j - 1)) (μ := ν) (Integrable.of_finite (f := f j))
    (Integrable.of_finite (f := f (j - 1)))
  have hd : jumpDiff f j = f j - f (j - 1) := by
    funext x
    simp [jumpDiff_def, hj0.ne']
  rw [hd] at hj
  filter_upwards [h₁, h₃] with x hx₁ hx₃
  simp only [condDiff, hd, hj, hj0.ne', ite_false, hx₃, Pi.sub_apply, hx₁, h₂, sub_self,
    sub_zero]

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
      condDiff]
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
    rw [eLpNorm_count_fin_eq_sum_range (fun j ↦ v j x) n hq0, tsum_eq_sum hvn]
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

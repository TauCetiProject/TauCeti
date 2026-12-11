/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Basic
public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Analysis.Normed.Interpolation.RealMethod.SecondMean.Matrix
import TauCeti.Data.ENNReal.InterpolatedExponent
import TauCeti.MeasureTheory.Function.ConditionalExpectation.Partition
import TauCeti.MeasureTheory.Function.Lp.Iterated
import TauCeti.MeasureTheory.Function.LpSeminorm.Count
import TauCeti.Probability.Martingale.TypeCotype.Duality
import TauCeti.Probability.Martingale.TypeCotype.OnCover

/-!
# Real interpolation of martingale type and cotype

Let `(X₀, X₁)` be a compatible couple of real Banach spaces, `0 < θ < 1`, `1 ≤ p₀, p₁ < ∞` and
`1 / p = (1 - θ) / p₀ + θ / p₁`, and let `S(X₀, X₁)` be the Lions–Peetre second mean space
`TauCeti.CompatibleCouple.MeanSpace θ p₀ p₁`, Lions and Peetre's description, up to equivalent
norms, of the real interpolation space `(X₀, X₁)_{θ,p}`. Martingale type and cotype interpolate:

* if `X₀` has martingale type `p₀` and `X₁` has martingale type `p₁`, each with equal inner and
  outer exponents and constants `C₀` and `C₁`, then `S(X₀, X₁)` has martingale type `p` with
  constant `2 C₀ ^ (1 - θ) C₁ ^ θ` (`TauCeti.martingaleTypeBound_meanSpace`);
* if `X₀` has martingale cotype `p₀` and `X₁` has martingale cotype `p₁`, then `S(X₀, X₁)` has
  martingale cotype `p` with constant `C₀ ^ (1 - θ) C₁ ^ θ`
  (`TauCeti.martingaleCotypeBound_meanSpace`).

Both bounds are tested on finite probability spaces, and it suffices to test them on `Fin N` with
its discrete σ-algebra (`TauCeti.martingaleTypeBound_iff_fin`). There the conditional expectations
act on functions with values in every Banach space by one real matrix
(`TauCeti.condExp_ae_eq_sum_smul`), and so do the maps built from them:

* for cotype, the difference map `f ↦ (E₀ f, E₁ f - E₀ f, …, E_N f - E_{N-1} f)`, from
  `Lᵖ(Ω; X)` to `Lᵖ(Ω × {0, …, N}; X)`, has norm at most the cotype constant at the diagonal
  exponent, by conditional contraction;
* for type, the synthesis map `(u₀, …, u_N) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j` has norm at
  most twice the type constant
  (`TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le`).

These matrices are bounded on `L^{p₀}` of `X₀` and on `L^{p₁}` of `X₁`, so they are bounded on `Lᵖ`
of the second mean space with the geometric mean of the two bounds
(`TauCeti.CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le`). The difference map sends the terminal
value of a martingale to its differences, and the synthesis map sends the differences back to the
terminal value.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244, and Proposition 2.4.17, p. 113.
* J.-L. Lions and J. Peetre, *Sur une classe d'espaces d'interpolation*, Publ. Math. IHÉS 19
  (1964), Chapter I.
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

section FiniteSpace

variable {K : Type} {mK : MeasurableSpace K} [DiscreteMeasurableSpace K] {ν : Measure K}
  {F : Filtration ℕ mK}

/-- The `j`-th conditional difference of a function `g`: `E₀ g` for `j = 0` and
`E_j g - E_{j-1} g` for `j ≥ 1`. -/
private noncomputable def condDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ν : Measure K) (F : Filtration ℕ mK) (g : K → E) (j : ℕ) (x : K) : E :=
  ν[g | F j] x - if j = 0 then 0 else ν[g | F (j - 1)] x

/-- The matrix of the `j`-th conditional difference: the `j`-th conditional differences of the
point masses. -/
private noncomputable def diffCoeff [Fintype K] [DecidableEq K] (ν : Measure K)
    (F : Filtration ℕ mK) (j : ℕ) (x y : K) : ℝ :=
  condDiff ν F (fun z ↦ (Pi.single z (1 : ℝ) : K → ℝ)) j x y

/-- The `j`-th difference `f j - f (j - 1)` of a sequence, with `f (-1) = 0`. -/
private def jumpDiff {E : Type*} [AddCommGroup E] (f : ℕ → K → E) (j : ℕ) (x : K) : E :=
  f j x - if j = 0 then 0 else f (j - 1) x

private theorem jumpTerm_eq_enorm_jumpDiff {E : Type*} [NormedAddCommGroup E] (f : ℕ → K → E)
    (x : K) (j : ℕ) : jumpTerm f x j = ‖jumpDiff f j x‖ₑ := by
  cases j <;> simp [jumpDiff]

/-- The differences of a sequence up to time `n` add up to its value at time `n`. -/
private theorem sum_jumpDiff {E : Type*} [AddCommGroup E] (f : ℕ → K → E) (n : ℕ) (x : K) :
    ∑ j : Fin (n + 1), jumpDiff f j x = f n x := by
  rw [Fin.sum_univ_eq_sum_range (fun j ↦ jumpDiff f j x)]
  induction n with
  | zero => simp [jumpDiff]
  | succ n ih => rw [Finset.sum_range_succ, ih]; simp [jumpDiff]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The conditional differences act on every Banach space by the matrices `diffCoeff`. -/
private theorem ae_sum_diffCoeff_smul_eq [Fintype K] [DecidableEq K] [IsFiniteMeasure ν]
    (g : ℕ → K → E) : ∀ᵐ x ∂ν, ∀ j, ∑ y, diffCoeff ν F j x y • g j y = condDiff ν F (g j) j x := by
  rw [ae_all_iff]
  intro j
  filter_upwards [condExp_ae_eq_sum_smul ν (F j) (g j),
    condExp_ae_eq_sum_smul ν (F (j - 1)) (g j)] with x h₁ h₂
  simp only [diffCoeff, condDiff, h₁, h₂, Pi.sub_apply]
  split_ifs
  · simp
  · simp [sub_smul, Finset.sum_sub_distrib]

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- The `Lᵖ` seminorm of the jump norm is the `Lᵖ` seminorm of the differences on
`K × {0, …, n}`. -/
private theorem eLpNorm_jumpNorm_eq [Finite K] (f : ℕ → K → E) (n : ℕ) {q : ℝ} (hq : 0 < q) :
    eLpNorm (jumpNorm f n q) (.ofReal q) ν =
      eLpNorm (fun z : K × Fin (n + 1) ↦ jumpDiff f z.2 z.1) (.ofReal q)
        (ν.prod Measure.count) := by
  rw [eLpNorm_prod_eq_eLpNorm_eLpNorm .of_discrete]
  congr 1
  funext x
  rw [eLpNorm_count_eq_tsum (by simpa using hq) ENNReal.ofReal_ne_top, tsum_fintype,
    jumpNorm_eq_sum_jumpTerm, ENNReal.toReal_ofReal hq.le,
    ← Fin.sum_univ_eq_sum_range (fun j ↦ jumpTerm f x j ^ q)]
  simp only [jumpTerm_eq_enorm_jumpDiff]

omit [DiscreteMeasurableSpace K] [CompleteSpace E] in
/-- For a martingale, the conditional differences of the terminal value are its differences. -/
private theorem ae_condDiff_eq_jumpDiff {f : ℕ → K → E} (hf : Martingale f F ν) {n : ℕ} :
    ∀ᵐ x ∂ν, ∀ j ≤ n, condDiff ν F (f n) j x = jumpDiff f j x := by
  have h : ∀ᵐ x ∂ν, ∀ j, j ≤ n → ν[f n | F j] x = f j x := by
    rw [ae_all_iff]
    intro j
    by_cases hj : j ≤ n
    · filter_upwards [hf.condExp_ae_eq hj] with x hx using fun _ ↦ hx
    · exact .of_forall fun _ h ↦ absurd h hj
  filter_upwards [h] with x hx j hj
  simp only [condDiff, jumpDiff, hx j hj]
  split_ifs
  · rfl
  · rw [hx (j - 1) (by omega)]

/-- For a martingale on a finite space, each difference is its own conditional difference. -/
private theorem ae_condDiff_jumpDiff_eq [Finite K] [IsFiniteMeasure ν] {f : ℕ → K → E}
    (hf : Martingale f F ν) :
    ∀ᵐ x ∂ν, ∀ j, condDiff ν F (jumpDiff f j) j x = jumpDiff f j x := by
  rw [ae_all_iff]
  intro j
  have hm : StronglyMeasurable[F j] (jumpDiff f j) := by
    unfold jumpDiff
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
    simp [jumpDiff, hj0.ne']
  rw [hd] at hj
  filter_upwards [h₁, h₃] with x hx₁ hx₃
  simp only [condDiff, hd, hj, hj0.ne', ite_false, hx₃, Pi.sub_apply, hx₁, h₂, sub_self,
    sub_zero]

/-- **The synthesis matrix under a type bound.** If `X` has martingale type `q` with outer
exponent `q` and constant `C`, the matrix of `(u₀, …, uₙ) ↦ E₀ u₀ + ∑_{j ≥ 1} (E_j - E_{j-1}) u_j`
maps `L^q(ν ⊗ count; X)` to `L^q(ν; X)` with constant `2 C`. -/
private theorem eLpNorm_sum_diffCoeff_smul_le_of_type [Fintype K] [DecidableEq K]
    [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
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
    rw [eLpNorm_count_eq_tsum (by simpa using hq0) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hq0.le, tsum_eq_sum (s := range (n + 1))
        (f := fun j ↦ ‖v j x‖ₑ ^ q) fun j hj ↦ by
          have hj' : ¬j ≤ n := by simpa [Nat.lt_succ_iff] using hj
          simp [v, hj', hq0],
      tsum_fintype, ← Fin.sum_univ_eq_sum_range (fun j ↦ ‖v j x‖ₑ ^ q)]
    simp only [hv]
  rw [eLpNorm_congr_ae hL.symm]
  refine hsyn.trans_eq ?_
  rw [hR, ENNReal.div_self (by simpa using hq.trans_lt' zero_lt_one) ENNReal.ofReal_ne_top,
    ENNReal.one_rpow, mul_one]
  push_cast
  ring

/-- **The difference matrix under a cotype bound.** If `X` has martingale cotype `q` with outer
exponent `q` and constant `C`, the matrix of `u ↦ (E₀ u, E₁ u - E₀ u, …, Eₙ u - E_{n-1} u)` maps
`L^q(ν; X)` to `L^q(ν ⊗ count; X)` with constant `C`. -/
private theorem eLpNorm_sum_diffCoeff_smul_le_of_cotype [Fintype K] [DecidableEq K]
    [IsProbabilityMeasure ν] {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [CompleteSpace X] {q : ℝ} (hq : 1 ≤ q) {C : ℝ≥0} (h : MartingaleCotypeBound X q q C) (n : ℕ)
    (u : K → X) :
    eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) (.ofReal q)
      (ν.prod Measure.count) ≤ C * eLpNorm u (.ofReal q) ν := by
  have hg : Martingale (fun j ↦ ν[u | F j]) F ν := martingale_condExp u F ν
  -- The matrix applied to `u` gives the differences of the martingale `Eⱼ u`.
  have hL : eLpNorm (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • u y) (.ofReal q)
      (ν.prod Measure.count) = eLpNorm (jumpNorm (fun j ↦ ν[u | F j]) n q) (.ofReal q) ν := by
    rw [eLpNorm_jumpNorm_eq _ n (by linarith)]
    refine eLpNorm_congr_ae ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ u)] with z hz
    rw [hz z.2]
    rfl
  rw [hL]
  exact (h.eLpNorm_jumpNorm_le hg n).trans
    (by gcongr; exact eLpNorm_condExp_le_eLpNorm u (by simpa using hq))

end FiniteSpace

section Interpolation

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {C : CompatibleCouple ℝ X₀ X₁ V} {θ : ℝ} {p₀ p₁ p : ℝ≥0∞}
  [hp₀ : Fact (1 ≤ p₀)] [hp₁ : Fact (1 ≤ p₁)] [hθ : Fact (θ ∈ Set.Ioo 0 1)]
  {K : Type} [Finite K] {mK : MeasurableSpace K} [DiscreteMeasurableSpace K]
  {ν : Measure K} [IsProbabilityMeasure ν] {F : Filtration ℕ mK}

/-- Martingale type interpolates, tested on a finite discrete probability space. -/
private theorem eLpNorm_le_jumpNorm_of_meanSpace (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) {f : ℕ → K → C.MeanSpace θ p₀ p₁}
    (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (f n) p ν ≤ ↑(2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) * eLpNorm (jumpNorm f n p.toReal) p ν := by
  have := Fintype.ofFinite K
  classical
  have hpt : p ≠ ∞ := fun h ↦ hp₀' ((eq_top_iff_of_inv_eq hθ.out hp).1 h).1
  have hJ := eLpNorm_jumpNorm_eq (ν := ν) f n (ENNReal.toReal_pos
    (zero_lt_one.trans_le (one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ.out)
      hp)).ne' hpt)
  rw [ENNReal.ofReal_toReal hpt] at hJ
  -- The synthesis matrix applied to the differences, interpolated between the endpoints.
  have h₀' (u : K × Fin (n + 1) → X₀) := eLpNorm_sum_diffCoeff_smul_le_of_type (ν := ν) (F := F)
    (by simpa using ENNReal.toReal_mono hp₀' hp₀.out) h₀ n u
  have h₁' (u : K × Fin (n + 1) → X₁) := eLpNorm_sum_diffCoeff_smul_le_of_type (ν := ν) (F := F)
    (by simpa using ENNReal.toReal_mono hp₁' hp₁.out) h₁ n u
  rw [ENNReal.ofReal_toReal hp₀'] at h₀'
  rw [ENNReal.ofReal_toReal hp₁'] at h₁'
  have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν.prod Measure.count)
    (σ := ν) hp (fun x (z : K × Fin (n + 1)) ↦ diffCoeff ν F z.2 x z.1) h₀' h₁'
    (fun z ↦ jumpDiff f z.2 z.1)
  -- It sends the differences of the martingale to its terminal value.
  have hL : (fun x ↦ ∑ z : K × Fin (n + 1), diffCoeff ν F z.2 x z.1 • jumpDiff f z.2 z.1) =ᵐ[ν]
      f n := by
    filter_upwards [ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) (jumpDiff f),
      ae_condDiff_jumpDiff_eq hf] with x h₁ h₂
    rw [Fintype.sum_prod_type_right]
    simp only [h₁, h₂, sum_jumpDiff]
  rw [eLpNorm_congr_ae hL, ← hJ] at key
  refine key.trans_eq ?_
  -- `(2 C₀) ^ (1 - θ) (2 C₁) ^ θ = 2 C₀ ^ (1 - θ) C₁ ^ θ`.
  have h1θ : 0 ≤ 1 - θ := by linarith [hθ.out.2]
  rw [← ENNReal.coe_rpow_of_nonneg _ h1θ, ← ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le,
    ← ENNReal.coe_mul, NNReal.mul_rpow, NNReal.mul_rpow, mul_mul_mul_comm,
    ← NNReal.rpow_add two_ne_zero, sub_add_cancel, NNReal.rpow_one]

/-- Martingale cotype interpolates, tested on a finite discrete probability space. -/
private theorem eLpNorm_jumpNorm_le_of_meanSpace (hp₀' : p₀ ≠ ∞) (hp₁' : p₁ ≠ ∞)
    (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹) {C₀ C₁ : ℝ≥0}
    (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) {f : ℕ → K → C.MeanSpace θ p₀ p₁}
    (hf : Martingale f F ν) (n : ℕ) :
    eLpNorm (jumpNorm f n p.toReal) p ν ≤ ↑(C₀ ^ (1 - θ) * C₁ ^ θ) * eLpNorm (f n) p ν := by
  have := Fintype.ofFinite K
  classical
  have hpt : p ≠ ∞ := fun h ↦ hp₀' ((eq_top_iff_of_inv_eq hθ.out hp).1 h).1
  have hJ := eLpNorm_jumpNorm_eq (ν := ν) f n (ENNReal.toReal_pos
    (zero_lt_one.trans_le (one_le_of_inv_eq hp₀.out hp₁.out (Set.Ioo_subset_Icc_self hθ.out)
      hp)).ne' hpt)
  rw [ENNReal.ofReal_toReal hpt] at hJ
  -- The difference matrix applied to the terminal value, interpolated between the endpoints.
  have h₀' (u : K → X₀) := eLpNorm_sum_diffCoeff_smul_le_of_cotype (ν := ν) (F := F)
    (by simpa using ENNReal.toReal_mono hp₀' hp₀.out) h₀ n u
  have h₁' (u : K → X₁) := eLpNorm_sum_diffCoeff_smul_le_of_cotype (ν := ν) (F := F)
    (by simpa using ENNReal.toReal_mono hp₁' hp₁.out) h₁ n u
  rw [ENNReal.ofReal_toReal hp₀'] at h₀'
  rw [ENNReal.ofReal_toReal hp₁'] at h₁'
  have key := CompatibleCouple.MeanSpace.eLpNorm_sum_smul_le (ρ := ν)
    (σ := ν.prod Measure.count) hp (fun (z : K × Fin (n + 1)) y ↦ diffCoeff ν F z.2 z.1 y)
    h₀' h₁' (f n)
  -- It sends the terminal value of the martingale to its differences.
  have hL : (fun z : K × Fin (n + 1) ↦ ∑ y, diffCoeff ν F z.2 z.1 y • f n y) =ᵐ[ν.prod
      Measure.count] fun z ↦ jumpDiff f z.2 z.1 := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae
      (ae_sum_diffCoeff_smul_eq (ν := ν) (F := F) fun _ ↦ f n),
      Measure.quasiMeasurePreserving_fst.ae (ae_condDiff_eq_jumpDiff hf (n := n))] with z h₁ h₂
    rw [h₁ z.2, h₂ z.2 (Nat.lt_succ_iff.1 z.2.isLt)]
  rw [eLpNorm_congr_ae hL, ← hJ] at key
  refine key.trans_eq ?_
  have h1θ : 0 ≤ 1 - θ := by linarith [hθ.out.2]
  rw [← ENNReal.coe_rpow_of_nonneg _ h1θ, ← ENNReal.coe_rpow_of_nonneg _ hθ.out.1.le,
    ← ENNReal.coe_mul]

end Interpolation

variable {X₀ X₁ V : Type*} [NormedAddCommGroup X₀] [NormedSpace ℝ X₀] [CompleteSpace X₀]
  [NormedAddCommGroup X₁] [NormedSpace ℝ X₁] [CompleteSpace X₁]
  [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [ContinuousAdd V] [T1Space V]
  {θ : ℝ} {p₀ p₁ p : ℝ≥0∞} [Fact (1 ≤ p₀)] [Fact (1 ≤ p₁)] [Fact (θ ∈ Set.Ioo 0 1)]

/-- **Martingale type interpolates under the real method.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale type `p₀` and `X₁`
has martingale type `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`, then
the Lions–Peetre second mean space `S(X₀, X₁) = C.MeanSpace θ p₀ p₁` has martingale type `p` with
constant `2 C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleTypeBound_meanSpace (C : CompatibleCouple ℝ X₀ X₁ V) (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleTypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleTypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleTypeBound (C.MeanSpace θ p₀ p₁) p.toReal p.toReal (2 * (C₀ ^ (1 - θ) * C₁ ^ θ)) :=
  martingaleTypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal fun h ↦ hp₀ ((eq_top_iff_of_inv_eq Fact.out hp).1 h).1] using
      eLpNorm_le_jumpNorm_of_meanSpace (ν := ν) hp₀ hp₁ hp h₀ h₁ hf n

/-- **Martingale cotype interpolates under the real method.** Let `0 < θ < 1`,
`1 ≤ p₀, p₁ < ∞` and `1 / p = (1 - θ) / p₀ + θ / p₁`. If `X₀` has martingale cotype `p₀` and `X₁`
has martingale cotype `p₁`, with equal inner and outer exponents and constants `C₀` and `C₁`,
then the Lions–Peetre second mean space `S(X₀, X₁) = C.MeanSpace θ p₀ p₁` has martingale cotype
`p` with constant `C₀ ^ (1 - θ) C₁ ^ θ`. -/
theorem martingaleCotypeBound_meanSpace (C : CompatibleCouple ℝ X₀ X₁ V) (hp₀ : p₀ ≠ ∞)
    (hp₁ : p₁ ≠ ∞) (hp : p⁻¹ = ENNReal.ofReal (1 - θ) * p₀⁻¹ + ENNReal.ofReal θ * p₁⁻¹)
    {C₀ C₁ : ℝ≥0} (h₀ : MartingaleCotypeBound X₀ p₀.toReal p₀.toReal C₀)
    (h₁ : MartingaleCotypeBound X₁ p₁.toReal p₁.toReal C₁) :
    MartingaleCotypeBound (C.MeanSpace θ p₀ p₁) p.toReal p.toReal (C₀ ^ (1 - θ) * C₁ ^ θ) :=
  martingaleCotypeBound_iff_fin.2 fun _ ν _ _ _ hf n ↦ by
    simpa only [ENNReal.ofReal_toReal fun h ↦ hp₀ ((eq_top_iff_of_inv_eq Fact.out hp).1 h).1] using
      eLpNorm_jumpNorm_le_of_meanSpace (ν := ν) hp₀ hp₁ hp h₀ h₁ hf n

end TauCeti

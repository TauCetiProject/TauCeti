/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Height.NumberField
public import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Basic
public import TauCeti.NumberTheory.Height.MvPolynomial
public import TauCeti.RingTheory.MvPolynomial.IndexConditions
import TauCeti.Analysis.SpecialFunctions.Log.Limits
import TauCeti.MeasureTheory.Measure.Lebesgue.SimplexVolume.Asymptotics
import TauCeti.NumberTheory.Height.Arakelov.RelativeSiegel

/-!
# The auxiliary polynomial over a number field

Let `F / K` be an extension of number fields of degree `r`, let `α k : Fin m → F` be finitely many
points and `t k > 0` thresholds with `r ∑ k, V_m(t k) < 1`, where `V_m(t)` is the volume of
`{x ∈ [0, 1]^m | ∑ j, x j ≤ t}` (`TauCeti.simplexVolume`). For every `δ > 0`, once every partial
degree `d j` is large enough, there is a nonzero `P ∈ K[X_0, …, X_(m-1)]` with `deg_{X_j} P ≤ d j`,
weighted index at least `t k` at every `α k` (with weights `d`), and

```text
h(P) ≤ r / (1 - r ∑ k, V_m(t k)) · ∑ k, ∑ j, V_m(t k) (h(α k j) / r + [K : ℚ] log 2 + δ) d j,
```

the heights being relative: `h(P)` over `K` and `h(α k j)` over `F`
(`TauCeti.exists_ne_zero_le_weightedIndex_logHeight_le`). This is the auxiliary polynomial of
Roth's theorem over a number field with targets in `F`, the analogue over `K` and at several points
of `TauCeti.exists_roth_auxiliary_polynomial`.

The coefficients of `P` are the `M = ∏ j, (d j + 1)` coordinates of a vector on the box
`∀ j, Fin (d j + 1)` (`MvPolynomial.ofBox`). The index condition at `α k` asks the Hasse
derivatives `∂^μ P` with `μ` in the box and `∑ j, μ j / d j < t k` to vanish at `α k`, a linear
condition over `F` with row `MvPolynomial.hasseDerivRow d (α k) μ`. Counting these conditions by the
simplex volume (`TauCeti.exists_bound_ncard_lt_le_simplexVolume_mul_prod_add_one` and
`TauCeti.exists_bound_sum_ncard_lt_prod`) shows that they are fewer than `M / r`, and Siegel's
lemma relative to `F / K` in logarithmic heights
(`Matrix.exists_ne_zero_mulVec_algebraMap_eq_zero_logHeight_le`) produces a nonzero solution in
`𝓞_K^M` whose height is at most `log |disc K| / 2` plus the sum of the logarithmic Arakelov
heights of the rows, divided by `M - r · #rows`. Each row has height at most
`[F : ℚ] (∑ j, d j) log 2 + ∑ j, d j h(α k j)` (`MvPolynomial.logHeight_hasseDerivRow_le`), and its
Arakelov height exceeds its height by at most `[F : ℚ] log M / 2`
(`MvPolynomial.arakelovLogHeight_hasseDerivRow_le`). The three quantities that make the bound
asymptotic, the lattice-point correction of the count, the `log M` of the Arakelov heights and the
discriminant of `K` in Siegel's constant, are absorbed by `δ` once the `d j` are large.

## Main results

* `TauCeti.exists_ne_zero_le_weightedIndex_logHeight_le`: the auxiliary polynomial.

## References

* E. Bombieri and W. Gubler, *Heights in Diophantine Geometry*, Cambridge University Press (2006),
  Lemma 6.3.4.
-/

public section

open Finset Module NumberField MvPolynomial Height

namespace TauCeti

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
  {κ : Type*} [Fintype κ] {m : ℕ}

/-- **The auxiliary polynomial for fixed partial degrees.** If `[F : K]` times the number of index
conditions is less than the number `M` of points of the box, Siegel's lemma relative to `F / K`
gives a nonzero `P` of the box with weighted index at least `t k` at every `α k`, whose height is at
most `log |disc K| / 2` plus the sum over the conditions of the logarithmic Arakelov heights of
their rows, divided by `M - [F : K] · #conditions`. -/
private theorem exists_ne_zero_le_weightedIndex_logHeight_le_of_lt (α : κ → Fin m → F)
    (t : κ → ℝ) (d : Fin m → ℕ)
    (hU : finrank K F * ∑ k, (indexConditions d (t k)).card < ∏ j, (d j + 1)) :
    ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ d j) ∧
      (∀ k, ENNReal.ofReal (t k) ≤ weightedIndex d (α k) (P.map (algebraMap K F))) ∧
      P.logHeight ≤ Real.log |(discr K : ℝ)| / 2 +
        (∑ k, ((indexConditions d (t k)).card : ℝ) *
          (finrank ℚ F * (Real.log (∏ j, (d j + 1) : ℕ) / 2 + (∑ j, d j) * Real.log 2) +
            ∑ j, d j * logHeight₁ (α k j))) /
        ((∏ j, (d j + 1) - finrank K F * ∑ k, (indexConditions d (t k)).card : ℕ) : ℝ) := by
  classical
  -- One row over `F` for each condition `∂^μ P (α k) = 0`, `μ ∈ indexConditions d (t k)`.
  let A : Matrix (Σ k, indexConditions d (t k)) (∀ j, Fin (d j + 1)) F :=
    Matrix.of fun i ↦ hasseDerivRow d (α i.1) (boxMonomial d i.2)
  have hrows : Fintype.card (Σ k, indexConditions d (t k)) =
      ∑ k, (indexConditions d (t k)).card := by simp only [Fintype.card_sigma, Fintype.card_coe]
  have hbox : Fintype.card (∀ j, Fin (d j + 1)) = ∏ j, (d j + 1) := by simp
  obtain ⟨x, hx0, hAx, hxle⟩ :=
    A.exists_ne_zero_mulVec_algebraMap_eq_zero_logHeight_le (K := K) (by rwa [hrows, hbox])
  rw [hrows, hbox] at hxle
  set y : (∀ j, Fin (d j + 1)) → K := fun I ↦ (x I : K)
  refine ⟨ofBox d y, fun hP ↦ hx0 (funext fun I ↦ ?_), degreeOf_ofBox_le y, fun k ↦ ?_, ?_⟩
  · have h := coeff_ofBox y I
    rw [hP] at h
    exact RingOfIntegers.coe_injective (by simpa [y] using h.symm)
  · -- The rows of `A` are the conditions of index `t k` at the points `α k`.
    refine (mem_ker_indexConditionMap_iff d α t y).1 (LinearMap.mem_ker.2 (funext fun k ↦
      funext fun μ ↦ ?_)) k
    rw [indexConditionMap_apply_eq_sum]
    simpa [A, Matrix.mulVec, dotProduct, y] using congrFun hAx ⟨k, μ⟩
  · rw [logHeight_ofBox]
    refine hxle.trans (add_le_add_right (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) _)
    -- The logarithmic Arakelov heights of the rows, grouped by point.
    rw [Fintype.sum_sigma]
    refine sum_le_sum fun k _ ↦ ?_
    refine (sum_le_card_nsmul _ _ _ fun μ _ ↦
      arakelovLogHeight_hasseDerivRow_le d (α k) _).trans_eq ?_
    rw [nsmul_eq_mul, card_univ, Fintype.card_coe]

/-- The contribution of the conditions at one point to the height bound: if the share `c / k'`
of the conditions at a point is at most `(1 + η) V / u`, then their rows, of logarithmic Arakelov
height at most `r D log M / 2 + r X` each, contribute at most `(r / u) V (X + (2 δ / 3) Y)`, as soon
as `D log M` and `η X` are at most `(δ / 3) Y` and `η ≤ 1`. -/
private theorem div_mul_le_of_div_le {c k' V u r D η δ M X Y : ℝ}
    (hV : 0 ≤ V) (hu : 0 < u) (hr : 0 ≤ r) (hη : η ≤ 1) (hM : 0 ≤ D * Real.log M) (hX : 0 ≤ X)
    (hck : c / k' ≤ (1 + η) * V / u) (hlog : D * Real.log M ≤ δ / 3 * Y)
    (hηX : η * X ≤ δ / 3 * Y) :
    c * (r * D * (Real.log M / 2) + r * X) / k' ≤ r / u * V * (X + 2 * δ / 3 * Y) := by
  have hB : 0 ≤ r * D * (Real.log M / 2) + r * X := by
    have := mul_nonneg hr hM
    have := mul_nonneg hr hX
    nlinarith
  rw [mul_div_right_comm]
  refine (mul_le_mul_of_nonneg_right hck hB).trans ?_
  have key : (1 + η) * (r * D * (Real.log M / 2) + r * X) ≤ r * (X + 2 * δ / 3 * Y) := by
    have h1 : (1 + η) * (D * Real.log M / 2) ≤ D * Real.log M := by nlinarith
    have := mul_le_mul_of_nonneg_left (show (1 + η) * (D * Real.log M / 2) + X + η * X ≤
      X + 2 * δ / 3 * Y by linarith) hr
    nlinarith
  calc (1 + η) * V / u * (r * D * (Real.log M / 2) + r * X)
      = V / u * ((1 + η) * (r * D * (Real.log M / 2) + r * X)) := by ring
    _ ≤ V / u * (r * (X + 2 * δ / 3 * Y)) := by gcongr
    _ = _ := by ring

/-- For every `η > 0`, once all partial degrees are large, `r` times the number of index
conditions is less than the number `M` of points of the box, and the conditions at each point
`k` number at most `(1 + η) V_m(t k) / (1 - r ∑ k, V_m(t k))` times the `M - r · #conditions`
dimensions they leave free. -/
private theorem exists_forall_card_indexConditions_div_le (r : ℕ) {t : κ → ℝ} (ht : ∀ k, 0 < t k)
    (hV : r * ∑ k, simplexVolume m (t k) < 1) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ, ∀ d : Fin m → ℕ, (∀ j, D ≤ d j) →
      r * ∑ k, (indexConditions d (t k)).card < ∏ j, (d j + 1) ∧
      ∀ k, ((indexConditions d (t k)).card : ℝ) /
          ((∏ j, (d j + 1) - r * ∑ k, (indexConditions d (t k)).card : ℕ) : ℝ) ≤
        (1 + η) * simplexVolume m (t k) / (1 - r * ∑ k, simplexVolume m (t k)) := by
  set S := ∑ k, simplexVolume m (t k)
  set u := 1 - r * S with hu_def
  have hu : 0 < u := sub_pos.2 hV
  have hS : 0 ≤ S := sum_nonneg fun k _ ↦ simplexVolume_nonneg m (t k)
  -- The lattice-point bound is applied with the loss `ε`, chosen so that
  -- `(1 + ε) u = (1 + η) (u - ε r S)`.
  set ε := η * u / (1 + η * r * S)
  have hε : 0 < ε := by positivity
  have hid : (1 + η) * (u - ε * r * S) = (1 + ε) * u := by
    simp only [ε]
    field_simp
    rw [hu_def]
    ring
  choose Dc _ hDc using fun k ↦
    exists_bound_ncard_lt_le_simplexVolume_mul_prod_add_one (m := m) (ht k) hε
  obtain ⟨Du, -, hDu⟩ := exists_bound_sum_ncard_lt_prod r t ht hV
  refine ⟨max Du (univ.sup Dc), fun d hd ↦ ?_⟩
  have hU : r * ∑ k, (indexConditions d (t k)).card < ∏ j, (d j + 1) := by
    simpa only [card_indexConditions] using hDu d fun j ↦ (le_max_left _ _).trans (hd j)
  set M : ℝ := ∏ j, ((d j : ℝ) + 1)
  have hc (k) : ((indexConditions d (t k)).card : ℝ) ≤ (1 + ε) * simplexVolume m (t k) * M := by
    rw [card_indexConditions]
    exact hDc k d fun j ↦ (le_sup (mem_univ k)).trans ((le_max_right _ _).trans (hd j))
  have hsum : (r : ℝ) * ∑ k, ((indexConditions d (t k)).card : ℝ) ≤ (1 - (u - ε * r * S)) * M := by
    calc (r : ℝ) * ∑ k, ((indexConditions d (t k)).card : ℝ)
        ≤ r * ∑ k, (1 + ε) * simplexVolume m (t k) * M := by gcongr with k; exact hc k
      _ = (1 - (u - ε * r * S)) * M := by rw [← sum_mul, ← mul_sum, hu_def]; ring
  refine ⟨hU, fun k ↦ ?_⟩
  rw [Nat.cast_sub hU.le, div_le_div_iff₀ (sub_pos.2 (Nat.cast_lt.2 hU)) hu]
  push_cast
  calc ((indexConditions d (t k)).card : ℝ) * u ≤ (1 + ε) * simplexVolume m (t k) * M * u := by
        gcongr; exact hc k
    _ = (1 + η) * simplexVolume m (t k) * ((u - ε * r * S) * M) := by
        linear_combination (-(simplexVolume m (t k) * M)) * hid
    _ ≤ _ := by
        have := simplexVolume_nonneg m (t k)
        gcongr
        linarith

omit [Fintype κ] in
/-- There is `η ∈ (0, 1]` with `η (h(α k j) / [F : K] + [K : ℚ] log 2) ≤ c` for every `k` and `j`:
the relative loss in the count of the conditions that the main term of the height bound can
absorb. -/
private theorem exists_pos_le_one_forall_mul_le [Finite κ] (α : κ → Fin m → F) {c : ℝ}
    (hc : 0 < c) : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧
      ∀ k j, η * (logHeight₁ (α k j) / finrank K F + finrank ℚ K * Real.log 2) ≤ c := by
  have := Fintype.ofFinite κ
  set a : κ → Fin m → ℝ := fun k j ↦ logHeight₁ (α k j) / finrank K F + finrank ℚ K * Real.log 2
  have ha (k j) : 0 ≤ a k j := add_nonneg (div_nonneg (zero_le_logHeight₁ _) (Nat.cast_nonneg _))
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two))
  set A := ∑ k, ∑ j, a k j
  have haA (k j) : a k j ≤ A := (single_le_sum (fun j _ ↦ ha k j) (mem_univ j)).trans
    (single_le_sum (f := fun k ↦ ∑ j, a k j) (fun k _ ↦ sum_nonneg fun j _ ↦ ha k j) (mem_univ k))
  have hA : 0 ≤ A := sum_nonneg fun k _ ↦ sum_nonneg fun j _ ↦ ha k j
  refine ⟨min 1 (c / (A + 1)), lt_min one_pos (by positivity), min_le_left _ _, fun k j ↦ ?_⟩
  calc min 1 (c / (A + 1)) * a k j ≤ c / (A + 1) * (A + 1) :=
        mul_le_mul (min_le_right _ _) (by linarith [haA k j]) (ha k j) (by positivity)
    _ = c := by field_simp

/-- The final estimate for fixed partial degrees `d`: the bound of
`exists_ne_zero_le_weightedIndex_logHeight_le_of_lt` is at most the bound of Lemma 6.3.4, as soon
as the conditions at each point `k` take at most a share `(1 + η) V_m(t k) / (1 - r ∑ V)` of the
free dimensions with `η a k j ≤ δ / 3`, `[K : ℚ] log (d j + 1) ≤ δ d j / 3`, and the discriminant
term is at most `δ / 3` of the main term. -/
private theorem logHeight_bound_le (α : κ → Fin m → F) (t : κ → ℝ) (d : Fin m → ℕ) {δ η : ℝ}
    (hu : 0 < 1 - finrank K F * ∑ k, simplexVolume m (t k)) (hη : η ≤ 1)
    (hηa : ∀ k j, η * (logHeight₁ (α k j) / finrank K F + finrank ℚ K * Real.log 2) ≤ δ / 3)
    (hck : ∀ k, ((indexConditions d (t k)).card : ℝ) /
        ((∏ j, (d j + 1) - finrank K F * ∑ k, (indexConditions d (t k)).card : ℕ) : ℝ) ≤
      (1 + η) * simplexVolume m (t k) / (1 - finrank K F * ∑ k, simplexVolume m (t k)))
    (hlog : ∀ j, finrank ℚ K * Real.log (d j + 1) ≤ δ / 3 * d j)
    (hdisc : Real.log |(discr K : ℝ)| / 2 ≤ finrank K F / (1 - finrank K F *
      ∑ k, simplexVolume m (t k)) * ∑ k, simplexVolume m (t k) * (δ / 3) * ∑ j, (d j : ℝ)) :
    Real.log |(discr K : ℝ)| / 2 +
        (∑ k, ((indexConditions d (t k)).card : ℝ) *
          (finrank ℚ F * (Real.log (∏ j, (d j + 1) : ℕ) / 2 + (∑ j, d j) * Real.log 2) +
            ∑ j, d j * logHeight₁ (α k j))) /
        ((∏ j, (d j + 1) - finrank K F * ∑ k, (indexConditions d (t k)).card : ℕ) : ℝ) ≤
      finrank K F / (1 - finrank K F * ∑ k, simplexVolume m (t k)) *
        ∑ k, ∑ j, simplexVolume m (t k) *
          (logHeight₁ (α k j) / finrank K F + finrank ℚ K * Real.log 2 + δ) * d j := by
  set r := ((finrank K F : ℕ) : ℝ)
  set u := 1 - r * ∑ k, simplexVolume m (t k)
  set D := ((finrank ℚ K : ℕ) : ℝ)
  set M : ℝ := ((∏ j, (d j + 1) : ℕ) : ℝ)
  set Y : ℝ := ∑ j, (d j : ℝ)
  set a : κ → Fin m → ℝ := fun k j ↦ logHeight₁ (α k j) / r + D * Real.log 2
  set X : κ → ℝ := fun k ↦ ∑ j, a k j * d j
  have hr : 0 < r := Nat.cast_pos.2 finrank_pos
  have ha (k j) : 0 ≤ a k j := add_nonneg (div_nonneg (zero_le_logHeight₁ _) hr.le)
    (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg one_le_two))
  have hlogM : D * Real.log M ≤ δ / 3 * Y := by
    rw [show M = ∏ j, ((d j : ℝ) + 1) by simp [M], Real.log_prod fun j _ ↦ by positivity, mul_sum,
      mul_sum]
    exact sum_le_sum fun j _ ↦ hlog j
  -- The row bound is `r D log M / 2 + r X k`, since `[F : ℚ] = D r`.
  have hB (k) : (finrank ℚ F : ℝ) * (Real.log M / 2 + ((∑ j, d j : ℕ) : ℝ) * Real.log 2) +
      ∑ j, (d j : ℝ) * logHeight₁ (α k j) = r * D * (Real.log M / 2) + r * X k := by
    have hFQ : (finrank ℚ F : ℝ) = D * r := by
      rw [← Module.finrank_mul_finrank ℚ K F]; push_cast; ring
    have hX : r * X k = ∑ j, (d j : ℝ) * logHeight₁ (α k j) + D * r * Real.log 2 * Y := by
      rw [mul_sum, mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ ↦ by simp only [a]; field_simp
    rw [hFQ, hX]
    push_cast
    ring
  have hsum : (∑ k, ((indexConditions d (t k)).card : ℝ) *
        ((finrank ℚ F : ℝ) * (Real.log M / 2 + ((∑ j, d j : ℕ) : ℝ) * Real.log 2) +
          ∑ j, (d j : ℝ) * logHeight₁ (α k j))) /
        ((∏ j, (d j + 1) - finrank K F * ∑ k, (indexConditions d (t k)).card : ℕ) : ℝ) ≤
      ∑ k, r / u * simplexVolume m (t k) * (X k + 2 * δ / 3 * Y) := by
    rw [sum_div]
    refine sum_le_sum fun k _ ↦ ?_
    rw [hB k]
    refine div_mul_le_of_div_le (simplexVolume_nonneg m (t k)) hu hr.le hη
      (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (Nat.one_le_cast.2 (Nat.one_le_iff_ne_zero.2
        (prod_ne_zero_iff.2 fun j _ ↦ by omega)))))
      (sum_nonneg fun j _ ↦ mul_nonneg (ha k j) (Nat.cast_nonneg _)) (hck k) hlogM ?_
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun j _ ↦ by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hηa k j) (Nat.cast_nonneg _)
  calc _ ≤ r / u * ∑ k, simplexVolume m (t k) * (δ / 3) * Y +
        ∑ k, r / u * simplexVolume m (t k) * (X k + 2 * δ / 3 * Y) := add_le_add hdisc hsum
    _ = r / u * ∑ k, ∑ j, simplexVolume m (t k) * (a k j + δ) * d j := by
        simp only [X, Y, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun k _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **The auxiliary polynomial over a number field** (Bombieri–Gubler, Lemma 6.3.4). Let `F / K` be
an extension of number fields of degree `r`, let `α k : Fin m → F` be finitely many points, and let
`t k > 0` with `r ∑ k, V_m(t k) < 1`, where `V_m(t)` is `TauCeti.simplexVolume m t`. For every
`δ > 0` there is `D₀` such that for all partial degrees `d` with `D₀ ≤ d j` for every `j` there is
a nonzero `P : MvPolynomial (Fin m) K` with `degreeOf j P ≤ d j`, weighted index at least `t k` at
`α k` with weights `d` (after mapping `P` to `F`), and

`h(P) ≤ r / (1 - r ∑ k, V_m(t k)) ∑ k, ∑ j, V_m(t k) (h(α k j) / r + [K : ℚ] log 2 + δ) d j`,

with `h(P)` the logarithmic height of the coefficients of `P` relative to `K` and `h(α k j)` the
logarithmic height of `α k j` relative to `F`. -/
theorem exists_ne_zero_le_weightedIndex_logHeight_le (α : κ → Fin m → F) {t : κ → ℝ}
    (ht : ∀ k, 0 < t k) (hV : finrank K F * ∑ k, simplexVolume m (t k) < 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ D₀ : ℕ, ∀ d : Fin m → ℕ, (∀ j, D₀ ≤ d j) →
      ∃ P : MvPolynomial (Fin m) K, P ≠ 0 ∧ (∀ j, P.degreeOf j ≤ d j) ∧
        (∀ k, ENNReal.ofReal (t k) ≤ weightedIndex d (α k) (P.map (algebraMap K F))) ∧
        P.logHeight ≤ finrank K F / (1 - finrank K F * ∑ k, simplexVolume m (t k)) *
          ∑ k, ∑ j, simplexVolume m (t k) *
            (logHeight₁ (α k j) / finrank K F + finrank ℚ K * Real.log 2 + δ) * d j := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨0, fun d _ ↦ ⟨1, one_ne_zero, fun j ↦ by simp, isEmptyElim, by simp⟩⟩
  have hr : (0 : ℝ) < finrank K F := Nat.cast_pos.2 finrank_pos
  have hu : 0 < 1 - finrank K F * ∑ k, simplexVolume m (t k) := sub_pos.2 hV
  -- There is at least one variable: without variables every `V_0(t k)` is `1`, and `r ≥ 1`.
  obtain ⟨j₀⟩ : Nonempty (Fin m) := by
    refine Fin.pos_iff_nonempty.1 (Nat.pos_of_ne_zero fun hm ↦ ?_)
    subst hm
    obtain ⟨k⟩ := hκ
    have h1 : 1 ≤ ∑ k, simplexVolume 0 (t k) :=
      (simplexVolume_eq_one_of_le (by simpa using (ht k).le)).symm.le.trans
        (single_le_sum (fun k _ ↦ simplexVolume_nonneg 0 (t k)) (mem_univ k))
    have hr1 : (1 : ℝ) ≤ finrank K F := Nat.one_le_cast.2 finrank_pos
    nlinarith
  obtain ⟨η, hη, hη1, hηa⟩ := exists_pos_le_one_forall_mul_le (K := K) α (by positivity : 0 < δ / 3)
  -- `D₀` makes the count of the conditions precise up to `η`, `[K : ℚ] log (d j + 1)` at most
  -- `δ d j / 3`, and the discriminant of `K` small against `δ ∑ j, d j`.
  set c : ℝ := finrank K F / (1 - finrank K F * ∑ k, simplexVolume m (t k)) *
    ∑ k, simplexVolume m (t k) * (δ / 3)
  have hc : 0 < c := mul_pos (div_pos hr hu)
    (sum_pos (fun k _ ↦ mul_pos (simplexVolume_pos m (ht k)) (by positivity)) univ_nonempty)
  obtain ⟨Dc, hDc⟩ := exists_forall_card_indexConditions_div_le (finrank K F) ht hV hη
  -- `log (n + 1) / n → 0` gives `[K : ℚ] log (n + 1) ≤ δ n / 3` for large `n`.
  have hD : (0 : ℝ) < finrank ℚ K := Nat.cast_pos.2 finrank_pos
  obtain ⟨Dl, hDl⟩ := Filter.eventually_atTop.1 ((Real.tendsto_log_add_one_div_atTop.comp
    tendsto_natCast_atTop_atTop).eventually (gt_mem_nhds (by positivity : 0 < δ / 3 / finrank ℚ K)))
  obtain ⟨Dd, hDd⟩ := exists_nat_ge (Real.log |(discr K : ℝ)| / 2 / c)
  refine ⟨max Dc (max Dl Dd), fun d hd ↦ ?_⟩
  obtain ⟨hU, hck⟩ := hDc d fun j ↦ (le_max_left _ _).trans (hd j)
  obtain ⟨P, hP0, hPdeg, hPind, hPh⟩ :=
    exists_ne_zero_le_weightedIndex_logHeight_le_of_lt (K := K) α t d hU
  refine ⟨P, hP0, hPdeg, hPind, hPh.trans (logHeight_bound_le α t d hu hη1 hηa hck
    (fun j ↦ ?_) ?_)⟩
  · have hdj : Dl ≤ d j := (le_max_left _ _).trans ((le_max_right _ _).trans (hd j))
    have hlt : Real.log ((d j : ℝ) + 1) / d j < δ / 3 / finrank ℚ K := hDl _ hdj
    rcases (d j).eq_zero_or_pos with h0 | h0
    · simp [h0]
    rw [div_lt_iff₀ (Nat.cast_pos.2 h0), div_mul_eq_mul_div, lt_div_iff₀ hD] at hlt
    linarith
  have hY : (Dd : ℝ) ≤ ∑ j, (d j : ℝ) :=
    (Nat.cast_le.2 ((le_max_right _ _).trans ((le_max_right _ _).trans (hd j₀)))).trans
      (single_le_sum (fun j _ ↦ Nat.cast_nonneg (d j)) (mem_univ j₀))
  calc Real.log |(discr K : ℝ)| / 2 ≤ Dd * c := (div_le_iff₀ hc).1 hDd
    _ ≤ (∑ j, (d j : ℝ)) * c := mul_le_mul_of_nonneg_right hY hc.le
    _ = _ := by rw [mul_comm, mul_assoc, sum_mul]

end TauCeti

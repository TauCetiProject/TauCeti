/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.Difference.Series
import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
import TauCeti.Probability.Martingale.TypeCotype.Duality

/-!
# Changing the outer exponent of martingale type and cotype

A martingale cotype bound of a Banach space `X` at one outer exponent `r ≥ 1` gives a bound at
every outer exponent `1 < p < ∞`, and so does a martingale type bound at one outer exponent
`1 < r < ∞`, with a factor that depends only on the exponents:

* `TauCeti.MartingaleCotypeBound.change_outer_exponent`: if `X` has martingale cotype `s ≥ 1`
  with outer exponent `r ≥ 1` and constant `C`, then for every `1 < p < ∞` it has martingale
  cotype `s` with outer exponent `p` and constant `113 p (1 + p / r) p' C`, where
  `p' = p / (p - 1)`.
* `TauCeti.MartingaleTypeBound.change_outer_exponent`: if `X` has martingale type `s ≥ 1` with
  outer exponent `1 < r < ∞` and constant `C`, then for every `1 < p < ∞` it has martingale type
  `s` with outer exponent `p` and constant `226 p (1 + p / r) p' max (r, r') C`.

In particular, for `s > 1` the best constants at an outer exponent `1 < r < ∞` are comparable to
those at the defining exponent `r = s`, with factors depending only on the two exponents and not
on the space.

Both proofs realize the inequality as a martingale transform with deterministic coefficients
into, or out of, the sequence space `ℓˢ(ℤ; X)`, and apply the extrapolation theorem
for maximal martingale transforms,
`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le`: for `r ≥ 1`, a
single weak-type bound with constant `K` from `H^r` to `L^{r, ∞}` for coefficients of norm at most
`L ≤ 2 ^ (1 / r) K` controls the maximal transform from `Hᵖ` to `Lᵖ` with constant
`113 p (1 + p / r) K`. Here the coefficients have norm at most `1` and `K ≥ 1`. Doob's inequality
then compares the Hardy norm with the `Lᵖ` norm of the terminal value, at the cost of `p'`
(`TauCeti.MartingaleOnCover.eLpNorm_martingaleTransform_le`).

* *Cotype.* The coordinate insertions `x ↦ eⱼ ⊗ x` send a martingale `f` to the transform
  `(f₀, f₁ - f₀, …, f_N - f_{N - 1})` in `ℓˢ(ℤ; X)`, whose norm is the jump norm
  `TauCeti.jumpNorm f N s`. A cotype bound with outer exponent `r` is the strong `Lʳ` bound for
  this transform.
* *Type.* The coordinate evaluations send an `ℓˢ(ℤ; X)`-valued martingale `u` to the transform
  `u₀(0) + ∑_{1 ≤ j ≤ N} (uⱼ - uⱼ₋₁)(j)`. For a test martingale, which starts at `0`, this is the
  sum of the diagonal differences, the synthesis of the conditional differences of the
  coordinates of the terminal value. A type bound controls this synthesis through the
  conditional difference projection on `Lʳ(ℓˢ)`
  (`TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le` and its version below the
  diagonal), with constant `2 max (r, r') C`. Conversely, the martingale with terminal value
  `e₀ ⊗ f₀ + ∑_{1 ≤ j ≤ N} eⱼ ⊗ (fⱼ - fⱼ₋₁)`, built from the initial value and the differences
  of `f`, has norm `jumpNorm f N s`, and its transform is `f₀ + ∑_{1 ≤ j ≤ N} (fⱼ - fⱼ₋₁) = f_N`.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces*, Volume I,
  Springer, 2016, Section 3.5, pp. 238–244 (martingale type and cotype), and Theorem 3.5.4
  (extrapolation of martingale transforms).
-/

public section

open MeasureTheory Finset
open scoped ENNReal NNReal

namespace TauCeti

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The exponent `s` is at least `1` when the `ℓˢ` exponent `ENNReal.ofReal s` is. -/
private theorem one_le_of_fact (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] : 1 ≤ s :=
  ENNReal.one_le_ofReal.mp Fact.out

/-- The exponent `s` is positive when the `ℓˢ` exponent `ENNReal.ofReal s` is at least `1`. -/
private theorem pos_of_fact (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] : 0 < s :=
  zero_lt_one.trans_le (one_le_of_fact s)

/-- `(ENNReal.ofReal s).toReal = s` when the `ℓˢ` exponent `ENNReal.ofReal s` is at least `1`. -/
private theorem toReal_ofReal_of_fact (s : ℝ) [Fact (1 ≤ ENNReal.ofReal s)] :
    (ENNReal.ofReal s).toReal = s :=
  ENNReal.toReal_ofReal (pos_of_fact s).le

section Auxiliary

variable {ι : Type*} {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] {s : ℝ}
  [Fact (1 ≤ ENNReal.ofReal s)]

/-- `lp.enorm_sum_single_of_injOn` for the exponent `ENNReal.ofReal s`, stated in `s`. -/
private theorem lp.enorm_sum_single_of_injOn_ofReal [DecidableEq ι] {κ : Type*} {t : Finset κ}
    {g : κ → ι} (hg : Set.InjOn g t) (v : ∀ i, E (g i)) :
    ‖∑ i ∈ t, lp.single (.ofReal s) (g i) (v i)‖ₑ ^ s = ∑ i ∈ t, ‖v i‖ₑ ^ s := by
  have h := lp.enorm_sum_single_of_injOn (toReal_ofReal_of_fact s ▸ pos_of_fact s) hg v
  rwa [toReal_ofReal_of_fact s] at h

end Auxiliary

/-- The factor `2 (x / y) ^ (1 / y)` of the conditional difference projection is at most `2 x`
for `1 ≤ y ≤ x`, by `Real.rpow_le_self_of_one_le`. -/
private theorem two_mul_ofReal_div_rpow_le {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
    2 * (ENNReal.ofReal x / ENNReal.ofReal y) ^ (1 / y) ≤ ENNReal.ofReal (2 * x) := by
  have hy₀ : 0 < y := zero_lt_one.trans_le hy
  rw [← ENNReal.ofReal_div_of_pos hy₀, ENNReal.ofReal_rpow_of_nonneg
    (div_nonneg (hy₀.le.trans hyx) hy₀.le) (by positivity), ENNReal.ofReal_mul zero_le_two,
    ENNReal.ofReal_ofNat]
  gcongr
  exact (Real.rpow_le_self_of_one_le ((one_le_div hy₀).2 hyx)
    ((div_le_one hy₀).2 hy)).trans (div_le_self (hy₀.le.trans hyx) hy)

/-- The coefficient normalization `1 ≤ 2 ^ (1 / r) K` for coefficients of norm at most `1` and
`K ≥ 1`. -/
private theorem one_le_two_rpow_inv_mul {r : ℝ} (hr : 0 ≤ r) {K : ℝ≥0} (hK : 1 ≤ K) :
    ((1 : ℝ≥0) : ℝ) ≤ 2 ^ r⁻¹ * K := by
  rw [NNReal.coe_one]
  exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (inv_nonneg.2 hr))
    (by exact_mod_cast hK)

section Bridge

variable [CompleteSpace X] {s r : ℝ} {C : ℝ≥0} {S : Type} [Finite S] {mS : MeasurableSpace S}
  {ν : Measure S} [IsProbabilityMeasure ν]

/-- **Cotype as a transform bound.** If `X` has martingale cotype `s` with outer exponent `r` and
constant `C`, then on every finite probability space the transform of a test martingale `u`
on a window `[a, b]` by the coordinate insertions into `ℓˢ(ℤ; X)` satisfies the weak-type bound
`‖∑_{a < j ≤ b} eⱼ ⊗ (uⱼ - uⱼ₋₁)‖_{r, ∞} ≤ C ‖u★‖_r`. -/
private theorem MartingaleCotypeBound.eLorentzNorm_sum_single_le [Fact (1 ≤ ENNReal.ofReal s)]
    (h : MartingaleCotypeBound X s r C) {ℱ : Filtration ℤ mS} {a b : ℤ}
    (hab : a ≤ b) {u : ℤ → S → X} (hu : MartingaleOnCover u ℱ ν) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b,
        lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω))
      (.ofReal r) ∞ ν ≤ C * eLpNorm (runningMax u b) (.ofReal r) ν := by
  have hs₀ : 0 < s := pos_of_fact s
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hum (j : ℤ) : StronglyMeasurable (u j) := (hu.stronglyAdapted j).mono (ℱ.le j)
  -- On a finite probability space every level is integrable, so `u` is a martingale.
  have hg := ((martingaleOnCover_iff fun j ↦ ⟨(hum j).aestronglyMeasurable, .of_finite⟩).1
    hu).comp (Nat.mono_cast.const_add a)
  have hF : AEStronglyMeasurable (fun ω ↦ ∑ j ∈ Ioc a (a + N),
      lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω)) ν :=
    (Finset.stronglyMeasurable_fun_sum _ fun j _ ↦
      (ContinuousLinearMap.continuous _).comp_stronglyMeasurable
        ((hum j).sub (hum (j - 1)))).aestronglyMeasurable
  -- The norm of the transform is at most the jump norm of `u` read from time `a`.
  have hnorm (ω : S) : ‖∑ j ∈ Ioc a (a + N),
      lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω)‖ₑ ≤
        jumpNorm (fun k : ℕ ↦ u (a + k)) N s ω := by
    rw [← ENNReal.rpow_le_rpow_iff hs₀, jumpNorm_rpow _ _ hs₀.ne']
    have h := lp.enorm_sum_single_of_injOn_ofReal (s := s) (E := fun _ : ℤ ↦ X) (t := Ioc a (a + N))
      (g := id) (Set.injOn_id _) fun j ↦ u j ω - u (j - 1) ω
    simp only [id] at h
    simp only [lp.singleContinuousLinearMap_apply]
    rw [h, sum_Ioc_add_eq_sum_range]
    refine le_add_left (le_of_eq (sum_congr rfl fun k _ ↦ ?_))
    push_cast
    rw [add_sub_cancel_right, add_assoc]
  calc _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ Ioc a (a + N),
          lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω))
          (.ofReal r) ν :=
        eLorentzNorm_top_le_eLpNorm
    _ ≤ eLpNorm (jumpNorm (fun k : ℕ ↦ u (a + k)) N s) (.ofReal r) ν :=
        eLpNorm_mono_eNorm hF fun ω ↦ (hnorm ω).trans_eq (eNorm_eq_self _).symm
    _ ≤ C * eLpNorm (u (a + N)) (.ofReal r) ν := h.eLpNorm_jumpNorm_le hg N
    _ ≤ C * eLpNorm (runningMax u (a + N)) (.ofReal r) ν := by
        gcongr
        exact eLpNorm_mono_eNorm (hum _).aestronglyMeasurable fun ω ↦
          (eNorm_le_runningMax le_rfl).trans_eq (eNorm_eq_self _).symm

/-- A type bound with inner exponent `s ≥ 1` and outer exponent `r > 1` controls the synthesis of
conditional differences in `Lʳ(ℓˢ)` with the constant `2 max (r, r') C`, in both ranges of the
conditional difference projection. -/
private theorem MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le_max
    (h : MartingaleTypeBound X s r C) (hs : 1 ≤ s) (hr : 1 < r) {F : Filtration ℕ mS}
    {v : ℕ → S → X} (hv : ∀ j, AEStronglyMeasurable (v j) ν) (n : ℕ) :
    eLpNorm (fun ω ↦ ν[v 0 | F 0] ω +
        ∑ k ∈ range n, (ν[v (k + 1) | F (k + 1)] ω - ν[v (k + 1) | F k] ω)) (.ofReal r) ν ≤
      C * ENNReal.ofReal (2 * max r (r / (r - 1))) *
        eLpNorm (fun ω ↦ (∑' j, ‖v j ω‖ₑ ^ s) ^ (1 / s)) (.ofReal r) ν := by
  rcases le_total s r with hsr | hrs
  · refine (h.eLpNorm_condExp_add_sum_condExp_sub_le hs hsr hv n).trans ?_
    gcongr
    exact (two_mul_ofReal_div_rpow_le hs hsr).trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
  · have hs₁ : 1 < s := hr.trans_le hrs
    refine (h.eLpNorm_condExp_add_sum_condExp_sub_le_of_le_exponent
      (Real.HolderConjugate.conjExponent hr) (Real.HolderConjugate.conjExponent hs₁) hrs hv
      n).trans ?_
    gcongr
    have hs' : 1 ≤ Real.conjExponent s := (Real.HolderConjugate.conjExponent hs₁).symm.lt.le
    have hrs' : Real.conjExponent s ≤ Real.conjExponent r := by
      simp only [Real.conjExponent]
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    exact (two_mul_ofReal_div_rpow_le hs' hrs').trans
      (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))

omit [NormedSpace ℝ X] [CompleteSpace X] [Finite S] [IsProbabilityMeasure ν] in
/-- The `ℓˢ` norm of coordinates `a + 1, a + 2, …` of `x ∈ ℓˢ(ℤ; X)`, preceded by `0`, is at most
the norm of `x`. -/
private theorem tsum_enorm_rpow_rpow_le [Fact (1 ≤ ENNReal.ofReal s)] {v : ℕ → X}
    (x : lp (fun _ : ℤ ↦ X) (.ofReal s)) (a : ℤ) (hv0 : v 0 = 0)
    (hv : ∀ k, v (k + 1) = x (a + (k + 1 : ℕ))) :
    (∑' k, ‖v k‖ₑ ^ s) ^ (1 / s) ≤ ‖x‖ₑ := by
  have hs : 0 < s := pos_of_fact s
  have h := lp.tsum_enorm_rpow_comp_le (by rwa [toReal_ofReal_of_fact s]) x
    (e := fun k : ℕ ↦ a + ((k + 1 : ℕ) : ℤ)) fun k k' hkk' ↦ by simpa using hkk'
  rw [toReal_ofReal_of_fact s] at h
  rw [← ENNReal.rpow_le_rpow_iff hs, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs.ne',
    ENNReal.rpow_one, tsum_eq_zero_add' CompleteLattice.summable, hv0, eNorm_zero,
    ENNReal.zero_rpow_of_pos hs, zero_add]
  simpa only [hv] using h

/-- **Type as a transform bound.** If `X` has martingale type `s` with outer exponent `r > 1` and
constant `C`, then on every finite probability space the transform of an `ℓˢ(ℤ; X)`-valued test
martingale `u` on a window `[a, b]` by the coordinate evaluations satisfies the weak-type bound
`‖∑_{a < j ≤ b} (uⱼ - uⱼ₋₁)(j)‖_{r, ∞} ≤ 2 max (r, r') C ‖u★‖_r`. -/
private theorem MartingaleTypeBound.eLorentzNorm_sum_evalCLM_le [Fact (1 ≤ ENNReal.ofReal s)]
    (h : MartingaleTypeBound X s r C) (hr : 1 < r) {ℱ : Filtration ℤ mS}
    {a b : ℤ} (hab : a ≤ b) {u : ℤ → S → lp (fun _ : ℤ ↦ X) (.ofReal s)}
    (hu : MartingaleOnCover u ℱ ν) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b,
        lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω)) (.ofReal r) ∞ ν ≤
      C * ENNReal.ofReal (2 * max r (r / (r - 1))) * eLpNorm (runningMax u b) (.ofReal r) ν := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  -- On a finite probability space every level is integrable, so `u` is a martingale.
  have hg := ((martingaleOnCover_iff fun j ↦ ⟨((hu.stronglyAdapted j).mono
    (ℱ.le j)).aestronglyMeasurable, .of_finite⟩).1 hu).comp (Nat.mono_cast.const_add a)
  -- The coordinates `a + k`, `0 < k`, of the terminal value, preceded by `0`.
  set v : ℕ → S → X := fun k ↦ if k = 0 then 0 else
    lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) (a + k) ∘ u (a + N) with hv_def
  have hv (k : ℕ) : StronglyMeasurable (v k) := by
    by_cases hk : k = 0
    · simp only [hv_def, hk, ↓reduceIte]
      exact stronglyMeasurable_const
    · simp only [hv_def, hk, ↓reduceIte]
      exact (lp.evalCLM ℝ (fun _ : ℤ ↦ X) _ (a + k)).continuous.comp_stronglyMeasurable
        ((hu.stronglyAdapted _).mono (ℱ.le _))
  -- The transform is the sum of the diagonal differences of `u` read from time `a`.
  have hsum (ω : S) : ∑ j ∈ Ioc a (a + N),
      lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω) =
        ∑ k ∈ range N, lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) (a + (k + 1 : ℕ))
          (u (a + (k + 1 : ℕ)) ω - u (a + k) ω) := by
    rw [sum_Ioc_add_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [add_sub_cancel_right, Nat.cast_add, Nat.cast_one, ← add_assoc]
  -- It is the synthesis of the conditional differences of the `v k`.
  have hsyn := hg.sum_map_sub_ae_eq_sum_condExp_sub
    (fun k ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) (a + k)) N
  have hv₀ : v 0 = 0 := by simp [hv_def]
  have hv₁ (k : ℕ) : v (k + 1) = lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) (a + (k + 1 : ℕ)) ∘
      u (a + N) := by
    simp only [hv_def, Nat.add_one_ne_zero, ↓reduceIte]
  calc _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ Ioc a (a + N),
          lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω)) (.ofReal r) ν :=
        eLorentzNorm_top_le_eLpNorm
    _ = eLpNorm (fun ω ↦ ν[v 0 | ℱ.comp (Nat.mono_cast.const_add a) 0] ω +
          ∑ k ∈ range N, (ν[v (k + 1) | ℱ.comp (Nat.mono_cast.const_add a) (k + 1)] ω -
            ν[v (k + 1) | ℱ.comp (Nat.mono_cast.const_add a) k] ω)) (.ofReal r) ν := by
        refine eLpNorm_congr_ae ((Filter.EventuallyEq.of_eq (funext hsum)).trans
          (hsyn.trans (.of_eq (funext fun ω ↦ ?_))))
        simp only [hv₀, hv₁, condExp_zero, Pi.zero_apply, zero_add]
    _ ≤ C * ENNReal.ofReal (2 * max r (r / (r - 1))) *
          eLpNorm (fun ω ↦ (∑' j, ‖v j ω‖ₑ ^ s) ^ (1 / s)) (.ofReal r) ν :=
        h.eLpNorm_condExp_add_sum_condExp_sub_le_max (one_le_of_fact s) hr
          (fun k ↦ (hv k).aestronglyMeasurable) N
    _ ≤ C * ENNReal.ofReal (2 * max r (r / (r - 1))) *
          eLpNorm (runningMax u (a + N)) (.ofReal r) ν := by
        gcongr
        refine eLpNorm_mono_eNorm ((Measurable.tsum fun k ↦
          (hv k).eNorm.pow_const s).pow_const _).aestronglyMeasurable fun ω ↦ ?_
        simp only [eNorm_eq_self]
        exact (tsum_enorm_rpow_rpow_le (u (a + N) ω) a (by simp [hv₀])
          fun k ↦ by rw [hv₁, Function.comp_apply, lp.evalCLM_apply]).trans
          (eNorm_le_runningMax le_rfl)

end Bridge

section Window

variable {S : Type} {mS : MeasurableSpace S} {ν : Measure S}

omit [NormedSpace ℝ X] in
/-- The jump norm of `f` up to time `n` is the norm in `ℓˢ(ℤ; X)` of the sequence
`(f₀, f₁ - f₀, …, f_n - f_{n - 1})` placed at the coordinates `0, 1, …, n`. -/
private theorem jumpNorm_eq_enorm_single_add_sum {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)]
    (f : ℕ → S → X) (n : ℕ) (ω : S) :
    jumpNorm f n s ω = ‖lp.single (.ofReal s) 0 (f 0 ω) + ∑ k ∈ range n,
      lp.single (E := fun _ : ℤ ↦ X) (.ofReal s) ((k : ℤ) + 1) (f (k + 1) ω - f k ω)‖ₑ := by
  have hs : 0 < s := pos_of_fact s
  refine ENNReal.rpow_left_injective hs.ne' ?_
  dsimp only
  have h := lp.enorm_sum_single_of_injOn_ofReal (s := s) (E := fun _ : ℤ ↦ X) (t := range (n + 1))
    (g := Nat.cast) Nat.cast_injective.injOn fun k ↦ jumpDiff f k ω
  rw [sum_range_succ', sum_range_succ'] at h
  simp only [jumpDiff_zero, jumpDiff_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h
  rw [jumpNorm_rpow _ _ hs.ne', add_comm (lp.single _ _ _), h, add_comm]

end Window

/-- The `ℓˢ(ℤ; X)`-valued process whose coordinate `0` is `f₀` from the start and whose coordinate
`k + 1` is `f_{k + 1} - f_k` from time `k + 1` on, for `k < n`. -/
private noncomputable def diffProcess {S : Type} (f : ℕ → S → X) (s : ℝ) (n : ℕ) (i : ℤ)
    (ω : S) : lp (fun _ : ℤ ↦ X) (.ofReal s) :=
  lp.single _ 0 (f 0 ω) + ∑ k ∈ range n,
    if (k : ℤ) + 1 ≤ i then lp.single _ ((k : ℤ) + 1) (f (k + 1) ω - f k ω) else 0

section Construction

variable {S : Type} {mS : MeasurableSpace S} {ν : Measure S} {F : Filtration ℕ mS}
  {f : ℕ → S → X} {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)]

/-- The transform of the stopped martingale by the coordinate insertions into `ℓˢ(ℤ; X)` has at
time `n` the jump norm of `f` as its norm. -/
private theorem enorm_martingaleTransform_single (n : ℕ) (ω : S) :
    ‖martingaleTransform (fun _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) 0)
      (fun j _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) 0
      (fun j ↦ f (min j.toNat n)) n ω‖ₑ = jumpNorm f n s ω := by
  rw [jumpNorm_eq_enorm_single_add_sum, martingaleTransform_apply, sum_Ioc_zero_eq_sum_range]
  refine congrArg (‖·‖ₑ) (congrArg₂ (· + ·) (by simp) (sum_congr rfl fun k hk ↦ ?_))
  -- Before time `n` the stopped martingale is not yet stopped.
  have hk₁ : min ((k : ℤ) + 1).toNat n = k + 1 := by
    rw [Int.toNat_natCast_add_one, min_eq_left (mem_range.1 hk)]
  have hk₀ : min ((k : ℤ) + 1 - 1).toNat n = k := by
    rw [add_sub_cancel_right, Int.toNat_natCast, min_eq_left (mem_range.1 hk).le]
  rw [hk₁, hk₀]
  simp

omit [NormedSpace ℝ X] [Fact (1 ≤ ENNReal.ofReal s)] in
private theorem diffProcess_of_le {n : ℕ} {i : ℤ} (hi : i ≤ 0) (ω : S) :
    diffProcess f s n i ω = lp.single _ 0 (f 0 ω) := by
  rw [diffProcess, sum_eq_zero fun k _ ↦ ite_eq_right (by omega), add_zero]

omit [NormedSpace ℝ X] [Fact (1 ≤ ENNReal.ofReal s)] in
private theorem diffProcess_of_ge {n : ℕ} {i : ℤ} (hi : n ≤ i) (ω : S) :
    diffProcess f s n i ω = lp.single _ 0 (f 0 ω) +
      ∑ k ∈ range n, lp.single (E := fun _ : ℤ ↦ X) _ ((k : ℤ) + 1) (f (k + 1) ω - f k ω) :=
  congrArg _ (sum_congr rfl fun k hk ↦ ite_eq_left (by have := mem_range.1 hk; omega))

omit [NormedSpace ℝ X] [Fact (1 ≤ ENNReal.ofReal s)] in
private theorem diffProcess_add_one_sub {n m : ℕ} (hm : m < n) (ω : S) :
    diffProcess f s n ((m : ℤ) + 1) ω - diffProcess f s n m ω =
      lp.single _ ((m : ℤ) + 1) (f (m + 1) ω - f m ω) := by
  simp only [diffProcess, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [sum_eq_single m (fun k _ hkm ↦ ?_) (fun hm' ↦ absurd (mem_range.2 hm) hm'),
    ite_eq_left le_rfl, ite_eq_right (by omega), sub_zero]
  rcases lt_or_gt_of_ne hkm with hk | hk
  · rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self]
  · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]

/-- The process `TauCeti.diffProcess` of a martingale is a martingale on a cover for the
filtration `j ↦ F j.toNat`. -/
private theorem martingaleOnCover_diffProcess [CompleteSpace X] [SigmaFiniteFiltration ν F]
    (hf : Martingale f F ν) (n : ℕ) :
    MartingaleOnCover (diffProcess f s n) F.compToNat ν := by
  set ι := lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) with hι
  have hc : MartingaleOnCover (fun _ : ℤ ↦ ι 0 ∘ f 0) F.compToNat ν := by
    have hm : StronglyMeasurable[⨅ j, F.compToNat j] (ι 0 ∘ f 0) :=
      (ι 0).continuous.comp_stronglyMeasurable
        ((hf.stronglyMeasurable 0).mono (by simp))
    exact .const hm fun _ ↦ ((ι 0).integrable_comp (hf.integrable 0)).sigmaIntegrable
  have hP (k : ℕ) : MartingaleOnCover (fun i ↦ if (k : ℤ) + 1 ≤ i then
      ι ((k : ℤ) + 1) ∘ (f (k + 1) - f k) else 0) F.compToNat ν := by
    have hm : StronglyMeasurable[F (k + 1)] (ι ((k : ℤ) + 1) ∘ (f (k + 1) - f k)) :=
      (ι _).continuous.comp_stronglyMeasurable ((hf.stronglyMeasurable (k + 1)).sub
        ((hf.stronglyMeasurable k).mono (F.mono k.le_succ)))
    refine martingaleOnCover_ite ?_
      ((ι _).integrable_comp ((hf.integrable (k + 1)).sub (hf.integrable k))) ?_
    · rwa [Filtration.compToNat_apply, Int.toNat_natCast_add_one]
    · rw [add_sub_cancel_right, Filtration.compToNat_apply, Int.toNat_natCast]
      filter_upwards [(ContinuousLinearMap.comp_condExp_comm
          ((hf.integrable (k + 1)).sub (hf.integrable k)) (ι ((k : ℤ) + 1))).symm,
        hf.condExp_sub_ae_eq le_rfl k.le_succ] with ω h₁ h₂
      rw [h₁, Function.comp_apply, h₂, Pi.sub_apply, sub_self, map_zero, Pi.zero_apply]
  -- `TauCeti.diffProcess` is the sum of these martingales.
  have hsum : diffProcess f s n = (fun _ ↦ ι 0 ∘ f 0) + fun i ω ↦ ∑ k ∈ range n,
      (if (k : ℤ) + 1 ≤ i then ι ((k : ℤ) + 1) ∘ (f (k + 1) - f k) else 0) ω := by
    funext i ω
    simp only [diffProcess, Pi.add_apply, Function.comp_apply, ite_apply, Pi.sub_apply,
      Pi.zero_apply, hι, lp.singleContinuousLinearMap_apply]
  rw [hsum]
  exact hc.add (MartingaleOnCover.finset_sum _ fun k _ ↦ hP k)

/-- The transform of `TauCeti.diffProcess` by the coordinate evaluations recovers `f n` at
time `n`. -/
private theorem martingaleTransform_evalCLM_diffProcess (n : ℕ) (ω : S) :
    martingaleTransform (fun _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) 0)
      (fun j _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) 0 (diffProcess f s n) n ω =
      f n ω := by
  rw [martingaleTransform_apply]
  rw [sum_Ioc_zero_eq_sum_range, diffProcess_of_le le_rfl, ← add_sub_cancel (f 0 ω) (f n ω),
    ← sum_range_sub (fun k ↦ f k ω) n]
  refine congrArg₂ (· + ·) (by simp) (sum_congr rfl fun k hk ↦ ?_)
  rw [add_sub_cancel_right, diffProcess_add_one_sub (mem_range.1 hk)]
  simp

end Construction

/-- **Changing the outer exponent of martingale cotype.** If a Banach space `X` has martingale
cotype `s ≥ 1` with outer exponent `r ≥ 1` and constant `C`, then for every `1 < p < ∞` it has
martingale cotype `s` with outer exponent `p` and constant `113 p (1 + p / r) p' C`, where
`p' = p / (p - 1)`. -/
theorem MartingaleCotypeBound.change_outer_exponent [CompleteSpace X] {s r : ℝ} {C : ℝ≥0}
    (h : MartingaleCotypeBound X s r C) (hs : 1 ≤ s) (hr : 1 ≤ r) {p : ℝ} (hp : 1 < p) :
    MartingaleCotypeBound X s p ((113 * p * (1 + p / r) * (p / (p - 1))).toNNReal * C) := by
  rw [martingaleCotypeBound_iff]
  intro S _ mS ν _ F f hf n
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  rcases subsingleton_or_nontrivial X with hX | hX
  · -- In the zero space every jump norm vanishes.
    have h0 : jumpNorm f n s = 0 := funext fun ω ↦ by
      have hz (x : X) : ‖x‖ₑ = 0 := by rw [Subsingleton.elim x 0, eNorm_zero]
      simp [jumpNorm_def, hz, ENNReal.zero_rpow_of_pos hs₀, hs₀]
    simp [h0]
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hs⟩
  have hT (j : ℤ) (x : X) : ‖lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j x‖ ≤
      ((1 : ℝ≥0) : ℝ) * ‖x‖ := by
    simp [lp.norm_single (ENNReal.ofReal_pos.2 hs₀)]
  have h' := (hf.martingaleOnCover_min_toNat n).eLpNorm_martingaleTransform_le
    (z := fun _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) 0)
    (v := fun j _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) (L := 1)
    (a := 0) (b := n) hr (one_le_two_rpow_inv_mul (by linarith) (h.one_le hs₀ (by linarith)))
    (fun a b hab u hu _ _ _ ↦ h.eLorentzNorm_sum_single_le hab hu)
    (fun _ ↦ aestronglyMeasurable_const) (fun x ↦ .of_forall fun _ ↦ hT 0 x)
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun j _ x ↦ .of_forall fun _ ↦ hT j x)
    (Int.natCast_nonneg n) (fun j hj ↦ .of_eq (congrArg f (by simp [Int.toNat_eq_zero.2 hj])))
    (fun j hj ↦ .of_eq (congrArg f (by rw [Int.toNat_natCast, min_self]; omega))) hp
  calc eLpNorm (jumpNorm f n s) (.ofReal p) ν
      ≤ eLpNorm (martingaleTransform (fun _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X)
          (.ofReal s) 0) (fun j _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) 0
          (fun j ↦ f (min j.toNat n)) n) (.ofReal p) ν :=
        eLpNorm_mono_eNorm (aemeasurable_jumpNorm (fun k _ ↦
          ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable) s).aestronglyMeasurable
          fun ω ↦ by rw [eNorm_eq_self, enorm_martingaleTransform_single]
    _ ≤ _ := h'
    _ = ((113 * p * (1 + p / r) * (p / (p - 1))).toNNReal * C : ℝ≥0) *
          eLpNorm (f n) (.ofReal p) ν := by
        simp only [Int.toNat_natCast, min_self, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]

/-- **Changing the outer exponent of martingale type.** If a Banach space `X` has martingale type
`s ≥ 1` with outer exponent `1 < r < ∞` and constant `C`, then for every `1 < p < ∞` it has
martingale type `s` with outer exponent `p` and constant `226 p (1 + p / r) p' max (r, r') C`,
where `p' = p / (p - 1)` and `r' = r / (r - 1)`. -/
theorem MartingaleTypeBound.change_outer_exponent [CompleteSpace X] {s r : ℝ} {C : ℝ≥0}
    (h : MartingaleTypeBound X s r C) (hs : 1 ≤ s) (hr : 1 < r) {p : ℝ} (hp : 1 < p) :
    MartingaleTypeBound X s p
      ((226 * p * (1 + p / r) * (p / (p - 1)) * max r (r / (r - 1))).toNNReal * C) := by
  rw [martingaleTypeBound_iff]
  intro S _ mS ν _ F f hf n
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  rcases subsingleton_or_nontrivial X with hX | hX
  · rw [Subsingleton.elim (f n) 0, eLpNorm_zero]
    exact zero_le
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨ENNReal.one_le_ofReal.2 hs⟩
  have hK : 1 ≤ 2 * max r (r / (r - 1)) := by linarith [le_max_left r (r / (r - 1))]
  have hT (j : ℤ) (x : lp (fun _ : ℤ ↦ X) (.ofReal s)) :
      ‖lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖x‖ := by
    simpa only [lp.evalCLM_apply, NNReal.coe_one, one_mul] using
      lp.norm_apply_le_norm (ENNReal.ofReal_pos.2 hs₀).ne' x j
  have h' := (martingaleOnCover_diffProcess (s := s) hf n).eLpNorm_martingaleTransform_le
    (z := fun _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) 0)
    (v := fun j _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) (L := 1) (a := 0) (b := n) hr.le
    (K := C * (2 * max r (r / (r - 1))).toNNReal)
    (one_le_two_rpow_inv_mul (by linarith)
      (one_le_mul_of_one_le_of_one_le (h.one_le hs₀ (by linarith)) (by simpa using hK)))
    (fun a b hab u hu _ _ _ ↦ (h.eLorentzNorm_sum_evalCLM_le hr hab hu).trans_eq
      (by rw [ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal]))
    (fun _ ↦ aestronglyMeasurable_const) (fun x ↦ .of_forall fun _ ↦ hT 0 x)
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun j _ x ↦ .of_forall fun _ ↦ hT j x)
    (Int.natCast_nonneg n)
    (fun j hj ↦ .of_eq (funext fun ω ↦ by rw [diffProcess_of_le hj, diffProcess_of_le le_rfl]))
    (fun j hj ↦ .of_eq (funext fun ω ↦ by rw [diffProcess_of_ge hj, diffProcess_of_ge le_rfl])) hp
  have hU : eLpNorm (diffProcess f s n n) (.ofReal p) ν ≤ eLpNorm (jumpNorm f n s) (.ofReal p) ν :=
    eLpNorm_mono_eNorm ((((martingaleOnCover_diffProcess hf n).stronglyAdapted n).mono
      (F.compToNat.le n)).aestronglyMeasurable) fun ω ↦ by
        rw [eNorm_eq_self, jumpNorm_eq_enorm_single_add_sum, diffProcess_of_ge le_rfl]
  -- Split the constant into the extrapolation factor and the factor of the type bridge.
  have hconst : 226 * p * (1 + p / r) * (p / (p - 1)) * max r (r / (r - 1)) =
      113 * p * (1 + p / r) * (p / (p - 1)) * (2 * max r (r / (r - 1))) := by ring
  calc eLpNorm (f n) (.ofReal p) ν
      = eLpNorm (martingaleTransform (fun _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) 0)
          (fun j _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) 0 (diffProcess f s n) n)
          (.ofReal p) ν :=
        congrArg (eLpNorm · _ ν) (funext fun ω ↦ (martingaleTransform_evalCLM_diffProcess n ω).symm)
    _ ≤ _ := h'
    _ ≤ ENNReal.ofReal (113 * p * (1 + p / r) * (p / (p - 1))) *
          ↑(C * (2 * max r (r / (r - 1))).toNNReal) * eLpNorm (jumpNorm f n s) (.ofReal p) ν := by
        gcongr
    _ = _ := by
        rw [hconst, ENNReal.coe_mul, ENNReal.coe_mul, ENNReal.ofNNReal_toNNReal,
          ENNReal.ofNNReal_toNNReal,
          ENNReal.ofReal_mul (p := 113 * p * (1 + p / r) * (p / (p - 1))) (by positivity)]
        ring

end TauCeti

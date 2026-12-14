/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.TypeCotype
import TauCeti.Algebra.BigOperators.Intervals
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.MeasureTheory.Function.Lorentz
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.Weighted
import TauCeti.Probability.Martingale.OnCover.Stopping
import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
import TauCeti.Probability.Martingale.TypeCotype.Duality

/-!
# Changing the outer exponent of martingale type and cotype

A martingale type or cotype bound of a Banach space `X` at one outer exponent gives a bound at
every other outer exponent, with a factor that depends only on the exponents:

* `TauCeti.MartingaleCotypeBound.change_outer_exponent`: if `X` has martingale cotype `s ≥ 1`
  with outer exponent `r ≥ 1` and constant `C`, then for every `1 < p < ∞` it has martingale
  cotype `s` with outer exponent `p` and constant `113 p (1 + p / r) p' C`, where
  `p' = p / (p - 1)`.
* `TauCeti.MartingaleTypeBound.change_outer_exponent`: if `X` has martingale type `s ≥ 1` with
  outer exponent `1 < r < ∞` and constant `C`, then for every `1 < p < ∞` it has martingale type
  `s` with outer exponent `p` and constant `226 p (1 + p / r) p' max (r, r') C`.

In particular the best constants at outer exponent `r` are comparable to those at the defining
exponent `r = s`, with factors depending only on the two exponents and not on the space.

Both proofs realize the inequality as a martingale transform with deterministic coefficients
into, or out of, the sequence space `ℓˢ(ℤ; X)`, and apply the extrapolation theorem
for maximal martingale transforms,
`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le`: a single weak-type
bound from `H^r` to `L^{r, ∞}` controls the maximal transform from `Hᵖ` to `Lᵖ` with constant
`113 p (1 + p / r)`. Doob's inequality then compares the Hardy norm with the `Lᵖ` norm of the
terminal value, at the cost of `p'`.

* *Cotype.* The coordinate insertions `x ↦ eⱼ ⊗ x` send a martingale `f` to the transform
  `(f₀, f₁ - f₀, …, f_N - f_{N - 1})` in `ℓˢ(ℤ; X)`, whose norm is the jump norm
  `TauCeti.jumpNorm f N s`. A cotype bound with outer exponent `r` is the strong `Lʳ` bound for
  this transform.
* *Type.* The coordinate evaluations send an `ℓˢ(ℤ; X)`-valued martingale `u` to the sum of the
  diagonal differences `∑ⱼ (uⱼ - uⱼ₋₁)(j)`, the synthesis of the conditional differences of the
  coordinates of the terminal value. A type bound controls this synthesis through the
  conditional difference projection on `Lʳ(ℓˢ)`
  (`TauCeti.MartingaleTypeBound.eLpNorm_condExp_add_sum_condExp_sub_le` and its version below the
  diagonal), with constant `2 max (r, r') C`. Conversely, the martingale `∑ⱼ eⱼ ⊗ (fⱼ - fⱼ₋₁)`
  built from the differences of `f` has norm `jumpNorm f N s`, and its transform is `f_N`.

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

/-- On a finite measure, a martingale on a cover indexed by `ℤ` that is constant from time `b`
on, with value at `b` in `L^q` for some `1 ≤ q`, is an ordinary martingale from any time `a` on. -/
private theorem MartingaleOnCover.martingale_natCast_add {Ω E : Type*} {m : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {ℱ : Filtration ℤ m} {u : ℤ → Ω → E} (hu : MartingaleOnCover u ℱ μ) {b : ℤ}
    (hb : ∀ j, b ≤ j → u j = u b) {q : ℝ≥0∞} (hq : 1 ≤ q) (hub : MemLp (u b) q μ) (a : ℤ) :
    Martingale (fun k : ℕ ↦ u (a + k)) (ℱ.comp (Nat.mono_cast.const_add a)) μ := by
  convert hu.martingale_min_add_natCast (hub.integrable hq) a using 2 with k
  rcases le_total (a + k) b with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h, hb _ h]

section Bridge

variable [CompleteSpace X] {s r : ℝ} {C : ℝ≥0} {S : Type} [Finite S] {mS : MeasurableSpace S}
  {ν : Measure S} [IsProbabilityMeasure ν]

/-- **Cotype as a transform bound.** If `X` has martingale cotype `s` with outer exponent `r` and
constant `C`, then on every finite probability space the transform of a test martingale `u`
on a window `[a, b]` by the coordinate insertions into `ℓˢ(ℤ; X)` satisfies the weak-type bound
`‖∑_{a < j ≤ b} eⱼ ⊗ (uⱼ - uⱼ₋₁)‖_{r, ∞} ≤ C ‖u★‖_r`. -/
private theorem MartingaleCotypeBound.eLorentzNorm_sum_single_le [Fact (1 ≤ ENNReal.ofReal s)]
    (h : MartingaleCotypeBound X s r C) (hs : 1 ≤ s) (hr : 1 ≤ r) {ℱ : Filtration ℤ mS}
    {a b : ℤ} (hab : a ≤ b) {u : ℤ → S → X} (hu : MartingaleOnCover u ℱ ν)
    (hb : ∀ j, b ≤ j → u j = u b) (hub : MemLp (u b) (.ofReal r) ν) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b,
        lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω))
      (.ofReal r) ∞ ν ≤ C * eLpNorm (runningMax u b) (.ofReal r) ν := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  have hsr : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs₀.le
  have hr₁ : 1 ≤ ENNReal.ofReal r := by simpa using ENNReal.ofReal_le_ofReal hr
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hg := hu.martingale_natCast_add hb hr₁ hub a
  have hum (j : ℤ) : StronglyMeasurable (u j) := (hu.stronglyAdapted j).mono (ℱ.le j)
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
    have h := lp.enorm_sum_single_of_injOn (E := fun _ : ℤ ↦ X) (p := .ofReal s)
      (s := Ioc a (a + N)) (g := id) (by rw [hsr]; exact hs₀) (Set.injOn_id _)
      fun j ↦ u j ω - u (j - 1) ω
    simp only [id, hsr] at h
    simp only [lp.singleContinuousLinearMap_apply]
    rw [h, sum_Ioc_add_eq_sum_range]
    refine le_add_left (le_of_eq (sum_congr rfl fun k _ ↦ ?_))
    push_cast
    rw [add_sub_cancel_right, add_assoc]
  calc _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ Ioc a (a + N),
          lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω))
          (.ofReal r) ν :=
        eLorentzNorm_top_le_eLpNorm (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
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
  -- `(x / y) ^ (1 / y) ≤ x` for `1 ≤ y ≤ x`.
  have key {x y : ℝ} (hy : 1 ≤ y) (hyx : y ≤ x) :
      2 * (ENNReal.ofReal x / ENNReal.ofReal y) ^ (1 / y) ≤ ENNReal.ofReal (2 * x) := by
    have hy₀ : 0 < y := zero_lt_one.trans_le hy
    rw [← ENNReal.ofReal_div_of_pos hy₀, ENNReal.ofReal_rpow_of_nonneg
      (div_nonneg (hy₀.le.trans hyx) hy₀.le) (by positivity), ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_ofNat]
    gcongr
    calc (x / y) ^ (1 / y) ≤ (x / y) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ((one_le_div hy₀).2 hyx)
            ((div_le_one hy₀).2 hy)
      _ = x / y := Real.rpow_one _
      _ ≤ x := div_le_self (hy₀.le.trans hyx) hy
  rcases le_total s r with hsr | hrs
  · refine (h.eLpNorm_condExp_add_sum_condExp_sub_le hs hsr hv n).trans ?_
    gcongr
    exact (key hs hsr).trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_left _ _))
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
    exact (key hs' hrs').trans (ENNReal.ofReal_le_ofReal (by gcongr; exact le_max_right _ _))

omit [NormedSpace ℝ X] [CompleteSpace X] [Finite S] [IsProbabilityMeasure ν] in
/-- The `ℓˢ` norm of coordinates `a + 1, a + 2, …` of `x ∈ ℓˢ(ℤ; X)`, preceded by `0`, is at most
the norm of `x`. -/
private theorem tsum_enorm_rpow_rpow_le [Fact (1 ≤ ENNReal.ofReal s)] (hs : 0 < s) {v : ℕ → X}
    (x : lp (fun _ : ℤ ↦ X) (.ofReal s)) (a : ℤ) (hv0 : v 0 = 0)
    (hv : ∀ k, v (k + 1) = x (a + (k + 1 : ℕ))) :
    (∑' k, ‖v k‖ₑ ^ s) ^ (1 / s) ≤ ‖x‖ₑ := by
  have hsr : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs.le
  rw [← ENNReal.rpow_le_rpow_iff hs, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀ hs.ne',
    ENNReal.rpow_one]
  have h := lp.enorm_rpow_eq_tsum (by rw [hsr]; exact hs) x
  rw [hsr] at h
  rw [h, tsum_eq_zero_add' CompleteLattice.summable, hv0, eNorm_zero, ENNReal.zero_rpow_of_pos hs,
    zero_add]
  simp only [hv]
  exact tsum_comp_le_tsum_of_injective (f := fun k : ℕ ↦ a + ((k + 1 : ℕ) : ℤ))
    (fun k k' hkk' ↦ by simpa using hkk') fun j ↦ ‖x j‖ₑ ^ s

omit [Finite S] [IsProbabilityMeasure ν] in
/-- For a martingale `g` with values in `ℓˢ(ℤ; X)` and `a : ℤ`, the sum of the diagonal
differences `(g_{k + 1} - g_k)(a + k + 1)`, `k < N`, is almost everywhere the synthesis of the
conditional differences of the coordinates `v_{k + 1} = g_N(a + k + 1)` of the terminal value. -/
private theorem sum_sub_apply_ae_eq_synthesis [Fact (1 ≤ ENNReal.ofReal s)] {G : Filtration ℕ mS}
    {g : ℕ → S → lp (fun _ : ℤ ↦ X) (.ofReal s)} (hg : Martingale g G ν) (a : ℤ) (N : ℕ)
    {v : ℕ → S → X} (hv0 : v 0 = 0) (hv : ∀ k, v (k + 1) = fun ω ↦ g N ω (a + (k + 1 : ℕ))) :
    (fun ω ↦ ∑ k ∈ range N, (g (k + 1) ω - g k ω) (a + (k + 1 : ℕ))) =ᵐ[ν]
      fun ω ↦ ν[v 0 | G 0] ω +
        ∑ k ∈ range N, (ν[v (k + 1) | G (k + 1)] ω - ν[v (k + 1) | G k] ω) := by
  have hcond (k : ℕ) (hk : k ≤ N) (i : ℕ) :
      ν[v (i + 1) | G k] =ᵐ[ν] fun ω ↦ g k ω (a + (i + 1 : ℕ)) := by
    rw [show v (i + 1) = lp.evalCLM ℝ (fun _ : ℤ ↦ X) _ (a + (i + 1 : ℕ)) ∘ g N from hv i]
    filter_upwards [(ContinuousLinearMap.comp_condExp_comm (hg.integrable N)
      (lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) (a + (i + 1 : ℕ)))).symm,
      hg.condExp_ae_eq hk] with ω h₁ h₂
    rw [h₁, Function.comp_apply, h₂, lp.evalCLM_apply]
  have hall : ∀ᵐ ω ∂ν, ∀ i, i < N →
      ν[v (i + 1) | G (i + 1)] ω = g (i + 1) ω (a + (i + 1 : ℕ)) ∧
        ν[v (i + 1) | G i] ω = g i ω (a + (i + 1 : ℕ)) := by
    refine ae_all_iff.2 fun i ↦ ?_
    by_cases hi : i < N
    · filter_upwards [hcond (i + 1) hi i, hcond i hi.le i] with ω h₁ h₂ _ using ⟨h₁, h₂⟩
    · exact .of_forall fun _ h ↦ absurd h hi
  filter_upwards [hall] with ω hω
  rw [hv0, condExp_zero, Pi.zero_apply, zero_add]
  exact sum_congr rfl fun k hk ↦ by
    rw [(hω k (mem_range.1 hk)).1, (hω k (mem_range.1 hk)).2]
    rfl

/-- **Type as a transform bound.** If `X` has martingale type `s` with outer exponent `r > 1` and
constant `C`, then on every finite probability space the transform of an `ℓˢ(ℤ; X)`-valued test
martingale `u` on a window `[a, b]` by the coordinate evaluations satisfies the weak-type bound
`‖∑_{a < j ≤ b} (uⱼ - uⱼ₋₁)(j)‖_{r, ∞} ≤ 2 max (r, r') C ‖u★‖_r`. -/
private theorem MartingaleTypeBound.eLorentzNorm_sum_evalCLM_le [Fact (1 ≤ ENNReal.ofReal s)]
    (h : MartingaleTypeBound X s r C) (hs : 1 ≤ s) (hr : 1 < r) {ℱ : Filtration ℤ mS}
    {a b : ℤ} (hab : a ≤ b) {u : ℤ → S → lp (fun _ : ℤ ↦ X) (.ofReal s)}
    (hu : MartingaleOnCover u ℱ ν) (hb : ∀ j, b ≤ j → u j = u b)
    (hub : MemLp (u b) (.ofReal r) ν) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b,
        lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω)) (.ofReal r) ∞ ν ≤
      C * ENNReal.ofReal (2 * max r (r / (r - 1))) * eLpNorm (runningMax u b) (.ofReal r) ν := by
  have hs₀ : 0 < s := zero_lt_one.trans_le hs
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, b = a + N := ⟨(b - a).toNat, by omega⟩
  have hg := hu.martingale_natCast_add hb (by simpa using ENNReal.ofReal_le_ofReal hr.le) hub a
  -- The coordinates `a + k`, `0 < k`, of the terminal value, preceded by `0`.
  set v : ℕ → S → X := fun k ω ↦ if k = 0 then 0 else u (a + N) ω (a + k) with hv_def
  have hv (k : ℕ) : StronglyMeasurable (v k) := by
    by_cases hk : k = 0
    · simp only [hv_def, hk, ↓reduceIte]
      exact stronglyMeasurable_const
    · simp only [hv_def, hk, ↓reduceIte]
      exact (lp.evalCLM ℝ (fun _ : ℤ ↦ X) _ (a + k)).continuous.comp_stronglyMeasurable
        ((hu.stronglyAdapted _).mono (ℱ.le _))
  have hsyn := sum_sub_apply_ae_eq_synthesis hg a N (v := v) (funext fun ω ↦ by simp [hv_def])
    fun k ↦ funext fun ω ↦ by simp [hv_def]
  have hsum (ω : S) : ∑ j ∈ Ioc a (a + N),
      lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω) =
        ∑ k ∈ range N, (u (a + (k + 1 : ℕ)) ω - u (a + k) ω) (a + (k + 1 : ℕ)) := by
    rw [sum_Ioc_add_eq_sum_range]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [lp.evalCLM_apply, add_sub_cancel_right, Nat.cast_add, Nat.cast_one, ← add_assoc]
  calc _ ≤ eLpNorm (fun ω ↦ ∑ j ∈ Ioc a (a + N),
          lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j (u j ω - u (j - 1) ω)) (.ofReal r) ν :=
        eLorentzNorm_top_le_eLpNorm (ENNReal.ofReal_pos.2 (by linarith)).ne' ENNReal.ofReal_ne_top
    _ = eLpNorm (fun ω ↦ ν[v 0 | ℱ.comp (Nat.mono_cast.const_add a) 0] ω +
          ∑ k ∈ range N, (ν[v (k + 1) | ℱ.comp (Nat.mono_cast.const_add a) (k + 1)] ω -
            ν[v (k + 1) | ℱ.comp (Nat.mono_cast.const_add a) k] ω)) (.ofReal r) ν := by
        simp_rw [hsum]
        exact eLpNorm_congr_ae hsyn
    _ ≤ C * ENNReal.ofReal (2 * max r (r / (r - 1))) *
          eLpNorm (fun ω ↦ (∑' j, ‖v j ω‖ₑ ^ s) ^ (1 / s)) (.ofReal r) ν :=
        h.eLpNorm_condExp_add_sum_condExp_sub_le_max hs hr
          (fun k ↦ (hv k).aestronglyMeasurable) N
    _ ≤ C * ENNReal.ofReal (2 * max r (r / (r - 1))) *
          eLpNorm (runningMax u (a + N)) (.ofReal r) ν := by
        gcongr
        refine eLpNorm_mono_eNorm ((Measurable.tsum fun k ↦
          (hv k).eNorm.pow_const s).pow_const _).aestronglyMeasurable fun ω ↦ ?_
        simp only [eNorm_eq_self]
        exact (tsum_enorm_rpow_rpow_le hs₀ (u (a + N) ω) a (by simp [hv_def])
          fun k ↦ by simp [hv_def]).trans (eNorm_le_runningMax le_rfl)

end Bridge

section Window

variable {S : Type} {mS : MeasurableSpace S} {ν : Measure S}

omit [NormedSpace ℝ X] in
/-- The jump norm of `f` up to time `n` is the norm in `ℓˢ(ℤ; X)` of the sequence
`(f₀, f₁ - f₀, …, f_n - f_{n - 1})` placed at the coordinates `0, 1, …, n`. -/
private theorem jumpNorm_eq_enorm_single_add_sum {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)]
    (hs : 0 < s) (f : ℕ → S → X) (n : ℕ) (ω : S) :
    jumpNorm f n s ω = ‖lp.single (.ofReal s) 0 (f 0 ω) + ∑ k ∈ range n,
      lp.single (E := fun _ : ℤ ↦ X) (.ofReal s) ((k : ℤ) + 1) (f (k + 1) ω - f k ω)‖ₑ := by
  have hsr : (ENNReal.ofReal s).toReal = s := ENNReal.toReal_ofReal hs.le
  refine ENNReal.rpow_left_injective hs.ne' ?_
  dsimp only
  have h := lp.enorm_sum_single_of_injOn (E := fun _ : ℤ ↦ X) (p := .ofReal s)
    (s := range (n + 1)) (g := Nat.cast) (by rw [hsr]; exact hs) Nat.cast_injective.injOn
    fun k ↦ jumpDiff f k ω
  rw [hsr, sum_range_succ', sum_range_succ'] at h
  simp only [jumpDiff_zero, jumpDiff_succ, Nat.cast_zero, Nat.cast_add, Nat.cast_one] at h
  rw [jumpNorm_rpow _ _ hs.ne', add_comm (lp.single _ _ _), h, add_comm]

/-- **Extrapolation on a window.** Let `g` be a martingale on a cover of a σ-finite filtration
indexed by `ℤ` that is constant up to time `0` and from time `n` on, and let `T j` be
deterministic operators of norm at most `1`. If the transforms by `T` of test martingales satisfy
the weak-type bound from `H^r` to `L^{r, ∞}` with a constant `K ≥ 1`, `r ≥ 1`, then for
`1 < p < ∞` the transform at time `n` satisfies `‖T_n g‖_p ≤ 113 p (1 + p / r) p' K ‖g_n‖_p`. -/
private theorem MartingaleOnCover.eLpNorm_martingaleTransform_le {E Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {ℱ : Filtration ℤ mS} [SigmaFiniteFiltration ν ℱ] {g : ℤ → S → E}
    (hg : MartingaleOnCover g ℱ ν) {T : ℤ → E →L[ℝ] Y} (hT : ∀ j x, ‖T j x‖ ≤ ‖x‖) {r : ℝ}
    (hr : 1 ≤ r) {K : ℝ≥0} (hK₁ : 1 ≤ K)
    (hK : ∀ ⦃a b : ℤ⦄, a ≤ b → ∀ ⦃u : ℤ → S → E⦄, MartingaleOnCover u ℱ ν →
      (∀ j ≤ a, u j = 0) → (∀ j, b ≤ j → u j = u b) → MemLp (u b) (.ofReal r) ν →
      eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, T j (u j ω - u (j - 1) ω)) (.ofReal r) ∞ ν ≤
        K * eLpNorm (runningMax u b) (.ofReal r) ν)
    {n : ℕ} (ha : ∀ j ≤ 0, g j = g 0) (hb : ∀ j, (n : ℤ) ≤ j → g j = g n) {p : ℝ} (hp : 1 < p) :
    eLpNorm (martingaleTransform (fun _ ↦ T 0) (fun j _ ↦ T j) 0 g n) (.ofReal p) ν ≤
      ENNReal.ofReal (113 * p * (1 + p / r) * (p / (p - 1))) * K * eLpNorm (g n) (.ofReal p) ν := by
  have hTL (j : ℤ) (x : E) : ‖T j x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖x‖ := by simpa using hT j x
  have hext := hg.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le (z := fun _ ↦ T 0)
    (v := fun j _ ↦ T j) (L := 1) (q := .ofReal r) (p := .ofReal p) (a := 0) (b := n)
    (by simpa using ENNReal.ofReal_le_ofReal hr) ENNReal.ofReal_ne_top
    (by simpa using ENNReal.ofReal_le_ofReal hp.le) ENNReal.ofReal_ne_top hK
    (by
      rw [NNReal.coe_one]
      exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow one_le_two (by positivity))
        (by exact_mod_cast hK₁))
    (fun _ ↦ aestronglyMeasurable_const) (fun x ↦ .of_forall fun _ ↦ hTL 0 x)
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun j _ x ↦ .of_forall fun _ ↦ hTL j x)
    (Int.natCast_nonneg n) (fun j hj ↦ .of_eq (ha j hj)) (fun j hj ↦ .of_eq (hb j hj))
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal (by linarith)] at hext
  have hm : AEStronglyMeasurable (martingaleTransform (fun _ ↦ T 0) (fun j _ ↦ T j) 0 g n) ν :=
    ((stronglyMeasurable_martingaleTransform (z := fun _ ↦ T 0) (v := fun j _ ↦ T j)
      (fun j _ ↦ hg.stronglyAdapted j)
      (Int.natCast_nonneg n) (fun _ ↦ stronglyMeasurable_const)
      fun _ _ _ ↦ stronglyMeasurable_const).mono (ℱ.le n)).aestronglyMeasurable
  calc _ ≤ eLpNorm (fun ω ↦ ⨆ m ∈ Icc (0 : ℤ) n,
          ‖martingaleTransform (fun _ ↦ T 0) (fun j _ ↦ T j) 0 g m ω‖ₑ) (.ofReal p) ν :=
        eLpNorm_mono_eNorm hm fun ω ↦ by
          rw [eNorm_eq_self]
          exact le_iSup₂_of_le (n : ℤ) (by simp) le_rfl
    _ ≤ ENNReal.ofReal (113 * p * (1 + p / r)) * K *
          eLpNorm (fun ω ↦ ⨆ j ∈ Icc (0 : ℤ) n, ‖g j ω‖ₑ) (.ofReal p) ν := hext
    _ ≤ ENNReal.ofReal (113 * p * (1 + p / r)) * K *
          (ENNReal.ofReal (p / (p - 1)) * eLpNorm (g n) (.ofReal p) ν) := by
        gcongr
        refine le_trans (eLpNorm_mono_eNorm ?_ fun ω ↦ ?_) (hg.eLpNorm_biSup_eNorm_le hp)
        · exact (Measurable.biSup _ (Icc (0 : ℤ) n).countable_toSet fun j _ ↦
            ((hg.stronglyAdapted j).mono (ℱ.le j)).eNorm).aestronglyMeasurable
        · simp only [eNorm_eq_self]
          exact biSup_mono fun j hj ↦ (mem_Icc.1 hj).2
    _ = _ := by
        rw [ENNReal.ofReal_mul (p := 113 * p * (1 + p / r)) (q := p / (p - 1)) (by positivity)]
        ring

end Window

/-- The `ℓˢ(ℤ; X)`-valued process whose coordinate `0` is `f₀` from the start and whose coordinate
`k + 1` is `f_{k + 1} - f_k` from time `k + 1` on, for `k < n`. -/
private noncomputable def diffProcess {S : Type} (f : ℕ → S → X) (s : ℝ)
    [Fact (1 ≤ ENNReal.ofReal s)] (n : ℕ) (i : ℤ) (ω : S) : lp (fun _ : ℤ ↦ X) (.ofReal s) :=
  lp.single _ 0 (f 0 ω) + ∑ k ∈ range n, (if (k : ℤ) + 1 ≤ i then
    lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) ((k : ℤ) + 1) ∘ (f (k + 1) - f k)
    else 0) ω

section Construction

variable {S : Type} [Finite S] {mS : MeasurableSpace S} {ν : Measure S} [IsProbabilityMeasure ν]
  {F : Filtration ℕ mS} {f : ℕ → S → X} {s : ℝ} [Fact (1 ≤ ENNReal.ofReal s)]

/-- The filtration `j ↦ F j.toNat` indexed by `ℤ`, constant up to time `0`. -/
private abbrev toIntFiltration (F : Filtration ℕ mS) : Filtration ℤ mS :=
  F.comp fun _ _ h ↦ Int.toNat_le_toNat h

omit [Finite S] in
@[simp]
private theorem toIntFiltration_apply (F : Filtration ℕ mS) (j : ℤ) :
    toIntFiltration F j = F j.toNat :=
  Filtration.comp_apply _ _ _

omit [Finite S] in
/-- A martingale indexed by `ℕ` on a finite probability space, stopped at time `n` and read along
`Int.toNat`, is a martingale on a cover for the filtration `j ↦ F j.toNat`. -/
private theorem martingaleOnCover_min_toNat [CompleteSpace X] (hf : Martingale f F ν) (n : ℕ) :
    MartingaleOnCover (fun j ↦ f (min j.toNat n)) (toIntFiltration F) ν := by
  have hF : (toIntFiltration F).comp (Nat.mono_cast.const_add 0) = F :=
    Filtration.ext <| funext fun k ↦ by simp
  have h0 : StronglyMeasurable[⨅ j, toIntFiltration F j] (f 0) :=
    (hf.stronglyAdapted 0).mono (le_iInf fun j ↦ by simpa using F.mono (Nat.zero_le _))
  simpa using martingaleOnCover_extend (a := 0) n (by rw [hF]; exact hf) h0

omit [Finite S] [IsProbabilityMeasure ν] in
/-- The transform of the stopped martingale by the coordinate insertions into `ℓˢ(ℤ; X)` has at
time `n` the jump norm of `f` as its norm. -/
private theorem enorm_martingaleTransform_single (hs : 0 < s) (n : ℕ) (ω : S) :
    ‖martingaleTransform (fun _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) 0)
      (fun j _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) 0
      (fun j ↦ f (min j.toNat n)) n ω‖ₑ = jumpNorm f n s ω := by
  rw [jumpNorm_eq_enorm_single_add_sum hs, martingaleTransform_apply]
  have hsum := sum_Ioc_add_eq_sum_range (fun j ↦ lp.singleContinuousLinearMap ℝ
    (fun _ : ℤ ↦ X) (.ofReal s) j (f (min j.toNat n) ω - f (min (j - 1).toNat n) ω)) 0 n
  rw [zero_add] at hsum
  rw [hsum]
  refine congrArg (‖·‖ₑ) (congrArg₂ (· + ·) (by simp) (sum_congr rfl fun k hk ↦ ?_))
  have hk' := mem_range.1 hk
  rw [show min ((0 : ℤ) + k + 1).toNat n = k + 1 by omega,
    show min ((0 : ℤ) + k + 1 - 1).toNat n = k by omega, zero_add]
  simp

omit [Finite S] in
private theorem diffProcess_of_le {n : ℕ} {i : ℤ} (hi : i ≤ 0) (ω : S) :
    diffProcess f s n i ω = lp.single _ 0 (f 0 ω) := by
  rw [diffProcess, sum_eq_zero fun k _ ↦ by rw [ite_eq_right (by omega), Pi.zero_apply], add_zero]

omit [Finite S] in
private theorem diffProcess_of_ge {n : ℕ} {i : ℤ} (hi : n ≤ i) (ω : S) :
    diffProcess f s n i ω = lp.single _ 0 (f 0 ω) +
      ∑ k ∈ range n, lp.single (E := fun _ : ℤ ↦ X) _ ((k : ℤ) + 1) (f (k + 1) ω - f k ω) := by
  refine congrArg _ (sum_congr rfl fun k hk ↦ ?_)
  rw [ite_eq_left (by have := mem_range.1 hk; omega)]
  rfl

omit [Finite S] in
private theorem diffProcess_add_one_sub {n m : ℕ} (hm : m < n) (ω : S) :
    diffProcess f s n ((m : ℤ) + 1) ω - diffProcess f s n m ω =
      lp.single _ ((m : ℤ) + 1) (f (m + 1) ω - f m ω) := by
  simp only [diffProcess, add_sub_add_left_eq_sub, ← sum_sub_distrib]
  rw [sum_eq_single m (fun k _ hkm ↦ ?_) (fun hm' ↦ absurd (mem_range.2 hm) hm'),
    ite_eq_left le_rfl, ite_eq_right (by omega), Pi.zero_apply, sub_zero]
  · rfl
  · rcases lt_or_gt_of_ne hkm with hk | hk
    · rw [ite_eq_left (by omega), ite_eq_left (by omega), sub_self]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), sub_self]

/-- The process `TauCeti.diffProcess` of a martingale is a martingale on a cover for the
filtration `j ↦ F j.toNat`. -/
private theorem martingaleOnCover_diffProcess [CompleteSpace X] (hf : Martingale f F ν) (n : ℕ) :
    MartingaleOnCover (diffProcess f s n) (toIntFiltration F) ν := by
  set ι := lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s)
  have hc : MartingaleOnCover (fun _ : ℤ ↦ ι 0 ∘ f 0) (toIntFiltration F) ν := by
    have hm : StronglyMeasurable[⨅ j, toIntFiltration F j] (ι 0 ∘ f 0) :=
      (ι 0).continuous.comp_stronglyMeasurable ((hf.stronglyMeasurable 0).mono
        (le_iInf fun j ↦ by simpa using F.mono (Nat.zero_le _)))
    exact .const hm fun _ ↦ Integrable.sigmaIntegrable
      ⟨((hm.mono (iInf_le _ 0)).mono ((toIntFiltration F).le 0)).aestronglyMeasurable, .of_finite⟩
  have hP (k : ℕ) : MartingaleOnCover (fun i ↦ if (k : ℤ) + 1 ≤ i then
      ι ((k : ℤ) + 1) ∘ (f (k + 1) - f k) else 0) (toIntFiltration F) ν := by
    have hm : StronglyMeasurable[F (k + 1)] (ι ((k : ℤ) + 1) ∘ (f (k + 1) - f k)) :=
      (ι _).continuous.comp_stronglyMeasurable ((hf.stronglyMeasurable (k + 1)).sub
        ((hf.stronglyMeasurable k).mono (F.mono k.le_succ)))
    refine martingaleOnCover_ite ?_ ⟨(hm.mono (F.le _)).aestronglyMeasurable, .of_finite⟩ ?_
    · rw [toIntFiltration_apply, show ((k : ℤ) + 1).toNat = k + 1 by omega]
      exact hm
    · rw [show toIntFiltration F ((k : ℤ) + 1 - 1) = F k by simp]
      filter_upwards [(ContinuousLinearMap.comp_condExp_comm
          ((hf.integrable (k + 1)).sub (hf.integrable k)) (ι ((k : ℤ) + 1))).symm,
        hf.condExp_sub_ae_eq le_rfl k.le_succ] with ω h₁ h₂
      rw [h₁, Function.comp_apply, h₂]
      simp
  exact hc.add (MartingaleOnCover.finset_sum _ fun k _ ↦ hP k)

omit [Finite S] in
/-- The transform of `TauCeti.diffProcess` by the coordinate evaluations recovers `f n` at
time `n`. -/
private theorem martingaleTransform_evalCLM_diffProcess (n : ℕ) (ω : S) :
    martingaleTransform (fun _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) 0)
      (fun j _ ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) 0 (diffProcess f s n) n ω =
      f n ω := by
  rw [martingaleTransform_apply]
  have hsum := sum_Ioc_add_eq_sum_range (fun j ↦ lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s) j
    (diffProcess f s n j ω - diffProcess f s n (j - 1) ω)) 0 n
  rw [zero_add] at hsum
  rw [hsum, diffProcess_of_le le_rfl, ← add_sub_cancel (f 0 ω) (f n ω),
    ← sum_range_sub (fun k ↦ f k ω) n]
  refine congrArg₂ (· + ·) (by simp) (sum_congr rfl fun k hk ↦ ?_)
  rw [zero_add, add_sub_cancel_right, diffProcess_add_one_sub (mem_range.1 hk)]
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
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by simpa using ENNReal.ofReal_le_ofReal hs⟩
  have h' := (martingaleOnCover_min_toNat hf n).eLpNorm_martingaleTransform_le
    (T := lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s))
    (fun j x ↦ by simp [lp.norm_single (ENNReal.ofReal_pos.2 hs₀)]) hr
    (h.one_le hs₀ (by linarith))
    (fun a b hab u hu _ hb hub ↦ h.eLorentzNorm_sum_single_le hs hr hab hu hb hub)
    (fun j hj ↦ congrArg f (by simp [Int.toNat_eq_zero.2 hj]))
    (fun j hj ↦ congrArg f (by rw [Int.toNat_natCast, min_self]; omega)) hp
  calc eLpNorm (jumpNorm f n s) (.ofReal p) ν
      ≤ eLpNorm (martingaleTransform (fun _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X)
          (.ofReal s) 0) (fun j _ ↦ lp.singleContinuousLinearMap ℝ (fun _ : ℤ ↦ X) (.ofReal s) j) 0
          (fun j ↦ f (min j.toNat n)) n) (.ofReal p) ν :=
        eLpNorm_mono_eNorm (aemeasurable_jumpNorm (fun k _ ↦
          ((hf.stronglyMeasurable k).mono (F.le k)).aestronglyMeasurable) s).aestronglyMeasurable
          fun ω ↦ by rw [eNorm_eq_self, enorm_martingaleTransform_single hs₀]
    _ ≤ _ := h'
    _ = ((113 * p * (1 + p / r) * (p / (p - 1))).toNNReal * C : ℝ≥0) *
          eLpNorm (f n) (.ofReal p) ν := by
        simp only [Int.toNat_natCast, min_self, ENNReal.coe_mul]
        rfl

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
  have : Fact (1 ≤ ENNReal.ofReal s) := ⟨by simpa using ENNReal.ofReal_le_ofReal hs⟩
  have hK : 1 ≤ 2 * max r (r / (r - 1)) := by linarith [le_max_left r (r / (r - 1))]
  have h' := (martingaleOnCover_diffProcess (s := s) hf n).eLpNorm_martingaleTransform_le
    (T := lp.evalCLM ℝ (fun _ : ℤ ↦ X) (.ofReal s))
    (fun j x ↦ lp.norm_apply_le_norm (ENNReal.ofReal_pos.2 hs₀).ne' x j) hr.le
    (K := C * (2 * max r (r / (r - 1))).toNNReal)
    (one_le_mul_of_one_le_of_one_le (h.one_le hs₀ (by linarith)) (by simpa using hK))
    (fun a b hab u hu _ hb hub ↦ (h.eLorentzNorm_sum_evalCLM_le hs hr hab hu hb hub).trans_eq
      (by rw [ENNReal.coe_mul]; rfl))
    (fun j hj ↦ funext fun ω ↦ by rw [diffProcess_of_le hj, diffProcess_of_le le_rfl])
    (fun j hj ↦ funext fun ω ↦ by rw [diffProcess_of_ge hj, diffProcess_of_ge le_rfl]) hp
  have hU : eLpNorm (diffProcess f s n n) (.ofReal p) ν ≤ eLpNorm (jumpNorm f n s) (.ofReal p) ν :=
    eLpNorm_mono_eNorm ((((martingaleOnCover_diffProcess hf n).stronglyAdapted n).mono
      ((toIntFiltration F).le n)).aestronglyMeasurable) fun ω ↦ by
        rw [eNorm_eq_self, jumpNorm_eq_enorm_single_add_sum hs₀, diffProcess_of_ge le_rfl]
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
        rw [show 226 * p * (1 + p / r) * (p / (p - 1)) * max r (r / (r - 1)) =
          113 * p * (1 + p / r) * (p / (p - 1)) * (2 * max r (r / (r - 1))) by ring,
          ENNReal.coe_mul, ENNReal.coe_mul]
        rw [show (((2 * max r (r / (r - 1))).toNNReal : ℝ≥0) : ℝ≥0∞) =
            ENNReal.ofReal (2 * max r (r / (r - 1))) from rfl,
          show (((113 * p * (1 + p / r) * (p / (p - 1)) * (2 * max r (r / (r - 1)))).toNNReal :
            ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal
              (113 * p * (1 + p / r) * (p / (p - 1)) * (2 * max r (r / (r - 1)))) from rfl,
          ENNReal.ofReal_mul (p := 113 * p * (1 + p / r) * (p / (p - 1))) (by positivity)]
        ring

end TauCeti

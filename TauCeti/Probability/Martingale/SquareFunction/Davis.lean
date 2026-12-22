/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareFunction.Basic
import TauCeti.Probability.Martingale.Basic
import TauCeti.Probability.Martingale.MaximalInequality.DualDoob
import TauCeti.Probability.Martingale.OnCover.OperatorField
import TauCeti.Probability.Martingale.Subordination.L2
import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation
import TauCeti.Probability.Process.Adapted

/-!
# The Davis inequality for Hilbert-valued martingales

For a martingale `f` with values in a real Hilbert space, the maximal function
`max_{j ≤ n} ‖f j‖` is controlled by the square function `jumpNorm f n 2`, which includes the
initial value, in every `Lᵖ` with `1 ≤ p < ∞`:

`‖max_{j ≤ n} ‖f j‖‖_p ≤ 113 p (1 + p / 2) ‖(‖f 0‖² + ∑_{j < n} ‖f (j + 1) - f j‖²) ^ (1 / 2)‖_p`.

The constant is uniform in the horizon and in the Hilbert space, and the estimate includes the
endpoint `p = 1`, which the square-function estimates for `p > 1`
(`TauCeti.MartingaleOnCover.eLpNorm_le_jumpNorm_two`) and Doob's inequality do not reach. At
`p = 1` both sides are integrals, so the estimates for a sequence of scalar martingales may be
summed over the sequence. Complex Hilbert spaces are covered through their underlying real inner
product.

For a countable family of martingales `f k` on a common filtration, the sum over `k` of the
maximal functions is bounded in `Lᵖ`, `1 ≤ p < ∞`, by `339 p / 2` times the sum of the square
functions. For real martingales this is the Davis inequality for `ℓ¹`-valued martingales read
coordinatewise, which gives the lower randomized martingale estimate for `ℓ¹`.

## Main results

* `MeasureTheory.Martingale.eLpNorm_iSup_eNorm_le_jumpNorm_two`: the Davis inequality.
* `MeasureTheory.Martingale.setLIntegral_iSup_eNorm_sub_le_jumpNorm_two`: the conditional Davis
  inequality at `p = 1`, for the path restarted at a time `j` and observed on an event known at
  time `j`.
* `TauCeti.eLpNorm_tsum_iSup_eNorm_le_tsum_jumpNorm_two`: the Davis inequality for countable
  families of martingales.

## Implementation notes

The proof realizes `f` as a transform of its square-function lift. The lift
`TauCeti.hilbertSquareFunctionLift f n` places the initial value and the successive differences of
`f` in separate coordinates of a finite `ℓ²` sum, so its norm at time `t ≤ n` is the square
function at time `t`, and its maximal function is the square function at the horizon. The
coordinate projections, applied to the increments of the lift in turn, rebuild `f`. Transforms by
deterministic contractions between Hilbert spaces are bounded in `L²`, by differential
subordination, and therefore of weak type `(2, 2)` from the Hardy space `H²`. The extrapolation
theorem for maximal martingale transforms
(`TauCeti.MartingaleOnCover.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le`), which rests on the
Davis decomposition, turns this single bound into the strong bound from `Hᵖ` to `Lᵖ` at every
finite `p ≥ 1`.

For a family, the sum over `k` of the running maxima strictly before each time is an increasing
predictable process. On an event known at time `j`, its increase after `j` is bounded by the
maximal functions of the paths restarted at time `j` from their previous values, so the conditional
Davis inequality at `p = 1`, summed over the family, dominates the conditional tails by `339 / 2`
times the sum of the square functions. Garsia's lemma
(`TauCeti.eLpNorm_le_mul_eLpNorm_of_forall_setLIntegral_tsub_le`) turns this into the `Lᵖ` bound.

## References

* B. Davis, *On the integrability of the martingale square function*, Israel J. Math. 8 (1970),
  187–190.
* D. L. Burkholder, *Distribution function inequalities for martingales*, Ann. Probab. 1 (1973),
  19–42.
* A. M. Garsia, *Martingale Inequalities: Seminar Notes on Recent Progress*, W. A. Benjamin, 1973.
* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I: Martingales
  and Littlewood–Paley Theory*, Springer, 2016, §3.4 and Theorem 3.5.4, pp. 218–234.
-/

public section

open MeasureTheory Finset TauCeti
open scoped ENNReal NNReal

variable {Ω H : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

section Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The coordinate read at time `j` from the square-function lift with horizon `n`: the
coordinate of the initial value at nonpositive times, that of the `j`-th difference for
`0 < j ≤ n`, and the last one afterwards. -/
private def liftCoord (n : ℕ) (j : ℤ) : Fin (n + 1) :=
  ⟨min j.toNat n, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- Applying the coordinate projections in turn to the increments of the square-function lift,
stopped at its horizon and read along `Int.toNat`, rebuilds the original path up to the
horizon. -/
private theorem martingaleTransform_proj_hilbertSquareFunctionLift (f : ℕ → Ω → E) {n k : ℕ}
    (hk : k ≤ n) (ω : Ω) :
    martingaleTransform (fun _ ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ E) 0)
      (fun j _ ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ E) (liftCoord n j)) 0
      (fun j ↦ hilbertSquareFunctionLift f n (min j.toNat n)) k ω = f k ω := by
  induction k with
  | zero => simp [martingaleTransform_of_le]
  | succ k ih =>
    have hkn : k < n := hk
    have hc : liftCoord n ((k : ℤ) + 1) = Fin.succ ⟨k, hkn⟩ :=
      Fin.ext (by simp [liftCoord]; omega)
    push_cast
    rw [martingaleTransform_add_one _ _ 0 (Int.natCast_nonneg k), ih hkn.le,
      show ((k : ℤ) + 1).toNat = k + 1 by omega, Int.toNat_natCast, min_eq_left hkn,
      min_eq_left hkn.le, hilbertSquareFunctionLift_succ_sub f hkn ω, hc]
    simp

end Coordinates

/-- **`L²` bound for transforms by deterministic contractions.** Let `u` be a martingale on a
cover of a σ-finite filtration indexed by `ℤ`, with values in a real Hilbert space, that vanishes
up to time `a`, with `u b ∈ L²`. Applying contractions `T j`
into another real Hilbert space to its increments gives a sum whose weak `L²` norm is at most the
`L²` norm of the running maximum of `u`. -/
private theorem eLorentzNorm_sum_Ioc_clm_apply_sub_le {G : Type*} [NormedAddCommGroup G]
    [InnerProductSpace ℝ G] [CompleteSpace G] {ℱ : Filtration ℤ m} [SigmaFiniteFiltration μ ℱ]
    {T : ℤ → G →L[ℝ] H} (hT : ∀ j x, ‖T j x‖ ≤ ‖x‖) {a b : ℤ} {u : ℤ → Ω → G}
    (hu : MartingaleOnCover u ℱ μ) (hua : ∀ j ≤ a, u j = 0) (hmem : MemLp (u b) 2 μ) :
    eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, T j (u j ω - u (j - 1) ω)) 2 ∞ μ ≤
      eLpNorm (runningMax u b) 2 μ := by
  set g : ℤ → Ω → H := fun n ω ↦ ∑ j ∈ Ioc a n, T j (u j ω - u (j - 1) ω) with hg_def
  have hg : MartingaleOnCover g ℱ μ := hu.sum_Ioc_clm_apply_sub a (v := fun j _ ↦ T j)
    (fun _ _ _ ↦ stronglyMeasurable_const) (L := 1)
    fun j _ x ↦ .of_forall fun _ ↦ by simpa using hT j x
  have hga (j : ℤ) (hj : j ≤ a) : g j = 0 := by
    ext ω
    simp [hg_def, Ioc_eq_empty_of_le hj]
  have hsub (j : ℤ) (_ : j ≤ b) :
      ∀ᵐ ω ∂μ, ‖g j ω - g (j - 1) ω‖ ≤ ‖u j ω - u (j - 1) ω‖ := by
    refine .of_forall fun ω ↦ ?_
    rcases le_or_gt j a with hja | haj
    · simp [hga j hja, hga (j - 1) (by omega)]
    · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      simp only [hg_def, ← insert_Ioc_right_eq_Ioc_add_one (show a ≤ i by omega),
        sum_insert (show i + 1 ∉ Ioc a i by simp), add_sub_cancel_right]
      exact hT (i + 1) _
  calc eLorentzNorm (fun ω ↦ ∑ j ∈ Ioc a b, T j (u j ω - u (j - 1) ω)) 2 ∞ μ
      ≤ eLpNorm (g b) 2 μ := eLorentzNorm_top_le_eLpNorm
    _ ≤ eLpNorm (u b) 2 μ := hu.eLpNorm_two_le_of_differential_subordination_int hg hmem
        (l := 0) (k := 0)
        -- Both paths vanish up to time `a`, so their backward limits vanish.
        (tendsto_const_nhds.congr' <| (Filter.eventually_le_atBot a).mono fun j hj ↦ by
          simp [hua j hj])
        (tendsto_const_nhds.congr' <| (Filter.eventually_le_atBot a).mono fun j hj ↦ by
          simp [hga j hj])
        (by simp) hsub
    _ ≤ eLpNorm (runningMax u b) 2 μ := by
        refine eLpNorm_mono_eNorm ((hu.stronglyAdapted b).mono (ℱ.le b)).aestronglyMeasurable
          fun ω ↦ ?_
        rw [eNorm_eq_self]
        exact eNorm_le_runningMax le_rfl

variable {F : Filtration ℕ m} [SigmaFiniteFiltration μ F] {f : ℕ → Ω → H}

/-- **The Davis inequality.** For a martingale `f` with values in a real Hilbert space, on a
σ-finite filtration, and every `1 ≤ p < ∞`, the maximal function `max_{j ≤ n} ‖f j‖` is bounded
in `Lᵖ` by `113 p (1 + p / 2)` times the square function `jumpNorm f n 2`, which includes the
initial value. -/
theorem MeasureTheory.Martingale.eLpNorm_iSup_eNorm_le_jumpNorm_two (hf : Martingale f F μ)
    {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (.ofReal p) μ ≤
      .ofReal (113 * p * (1 + p / 2)) * eLpNorm (jumpNorm f n 2) (.ofReal p) μ := by
  -- The square-function lift, stopped at the horizon and read along `Int.toNat`, transformed
  -- by the coordinate projections.
  set u : ℤ → Ω → PiLp 2 (fun _ : Fin (n + 1) ↦ H) :=
    fun j ↦ TauCeti.hilbertSquareFunctionLift f n (min j.toNat n) with hu_def
  have hu : MartingaleOnCover u F.compToNat μ :=
    (hf.hilbertSquareFunctionLift n).martingaleOnCover_min_toNat n
  set v : ℤ → Ω → PiLp 2 (fun _ : Fin (n + 1) ↦ H) →L[ℝ] H :=
    fun j _ ↦ PiLp.proj 2 (fun _ : Fin (n + 1) ↦ H) (liftCoord n j) with hv_def
  set z : Ω → PiLp 2 (fun _ : Fin (n + 1) ↦ H) →L[ℝ] H :=
    fun _ ↦ PiLp.proj 2 (fun _ : Fin (n + 1) ↦ H) 0
  have hext := hu.eLpNorm_iSup_eNorm_martingaleTransform_le_of_le (z := z) (v := v) (L := 1)
    (K := 1) (q := 2) (p := .ofReal p) (a := 0) (b := n) one_le_two ENNReal.ofNat_ne_top
    (ENNReal.one_le_ofReal.2 hp) ENNReal.ofReal_ne_top
    (fun _ _ _ _ hu' hua _ hmem ↦ by
      simpa [hv_def] using eLorentzNorm_sum_Ioc_clm_apply_sub_le
        (T := fun j ↦ PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ H) (liftCoord n j))
        (fun j x ↦ by simpa using PiLp.norm_apply_le x (liftCoord n j)) hu' hua hmem)
    (by norm_num; exact Real.one_le_rpow one_le_two (by norm_num))
    (fun _ ↦ aestronglyMeasurable_const)
    (fun x ↦ .of_forall fun _ ↦ by simpa [z] using PiLp.norm_apply_le x 0)
    (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun j _ x ↦ .of_forall fun _ ↦ by simpa [v] using PiLp.norm_apply_le x (liftCoord n j))
    (Int.natCast_nonneg n) (fun j hj ↦ .of_eq (by simp [hu_def, Int.toNat_eq_zero.2 hj]))
    (fun j hj ↦ .of_eq (by
      simp only [hu_def]
      rw [Int.toNat_natCast, min_self, min_eq_right (by omega : n ≤ j.toNat)]))
  rw [ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofNat, ENNReal.coe_one,
    mul_one] at hext
  calc eLpNorm (fun ω ↦ ⨆ j ≤ n, ‖f j ω‖ₑ) (.ofReal p) μ
      ≤ eLpNorm (fun ω ↦ ⨆ k ∈ Icc (0 : ℤ) n, ‖martingaleTransform z v 0 u k ω‖ₑ)
          (.ofReal p) μ := by
        refine eLpNorm_mono_eNorm (Measurable.iSup fun j ↦ Measurable.iSup fun _ ↦
          ((hf.stronglyMeasurable j).mono (F.le j)).eNorm).aestronglyMeasurable fun ω ↦ ?_
        simp only [eNorm_eq_self]
        refine iSup₂_le fun j hj ↦ le_iSup₂_of_le (j : ℤ) (by simp [hj]) ?_
        rw [martingaleTransform_proj_hilbertSquareFunctionLift f hj ω]
    _ ≤ .ofReal (113 * p * (1 + p / 2)) *
          eLpNorm (fun ω ↦ ⨆ j ∈ Icc (0 : ℤ) n, ‖u j ω‖ₑ) (.ofReal p) μ := hext
    _ ≤ .ofReal (113 * p * (1 + p / 2)) * eLpNorm (jumpNorm f n 2) (.ofReal p) μ := by
        gcongr
        refine eLpNorm_mono_eNorm
          (measurable_iSup_enorm fun j _ ↦ hu.stronglyAdapted j).aestronglyMeasurable fun ω ↦ ?_
        simp only [eNorm_eq_self]
        exact iSup₂_le fun j _ ↦ TauCeti.eNorm_hilbertSquareFunctionLift_le f n _ ω

/-! ### Sequences of martingales -/

namespace TauCeti

variable {F : Filtration ℕ m} [SigmaFiniteFiltration μ F] {f : ℕ → Ω → H}

/-- **The conditional Davis inequality.** A martingale `f`, restarted at time `j` from an
`F j`-measurable integrable value `c` and observed on an `F j`-measurable set `s`, has maximal
function bounded in `L¹(s)` by `339 / 2` times the jump norm of the restarted path, which
includes the initial jump `f j - c`. -/
theorem _root_.MeasureTheory.Martingale.setLIntegral_iSup_eNorm_sub_le_jumpNorm_two
    (hf : Martingale f F μ) (j N : ℕ) {c : Ω → H} (hc : StronglyMeasurable[F j] c)
    (hci : Integrable c μ) {s : Set Ω} (hs : MeasurableSet[F j] s) :
    ∫⁻ ω in s, ⨆ t ≤ N, ‖f (j + t) ω - c ω‖ₑ ∂μ ≤
      .ofReal (339 / 2) * ∫⁻ ω in s, jumpNorm (fun t ω ↦ f (j + t) ω - c ω) N 2 ω ∂μ := by
  have hτ : Monotone (j + ·) := fun _ _ h ↦ Nat.add_le_add_left h j
  -- The restarted path is a martingale for the shifted filtration, and so is its restriction
  -- to `s`, which is known at every shifted time.
  have hg : Martingale (fun t ω ↦ f (j + t) ω - c ω) (F.comp hτ) μ :=
    (hf.comp hτ).sub (martingale_const_fun (F.comp hτ) μ
      (by rw [Filtration.comp_apply, Nat.bot_eq_zero, add_zero]; exact hc) hci)
  have hgs : Martingale (fun t ↦ s.indicator fun ω ↦ f (j + t) ω - c ω) (F.comp hτ) μ :=
    hg.indicator fun t ↦ by
      rw [Filtration.comp_apply]
      exact F.mono (Nat.le_add_right j t) _ hs
  have hD := hgs.eLpNorm_iSup_eNorm_le_jumpNorm_two le_rfl N
  have hsm : MeasurableSet s := F.le j _ hs
  have hmax : (fun ω ↦ ⨆ t ≤ N, ‖s.indicator (fun ω ↦ f (j + t) ω - c ω) ω‖ₑ) =
      s.indicator fun ω ↦ ⨆ t ≤ N, ‖f (j + t) ω - c ω‖ₑ := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω]
  have hjump : jumpNorm (fun t ↦ s.indicator fun ω ↦ f (j + t) ω - c ω) N 2 =
      s.indicator (jumpNorm (fun t ω ↦ f (j + t) ω - c ω) N 2) := by
    ext ω
    by_cases hω : ω ∈ s <;> simp [hω, jumpNorm_def]
  have hgm (t : ℕ) : AEStronglyMeasurable (fun ω ↦ f (j + t) ω - c ω) μ :=
    ((hg.stronglyMeasurable t).mono ((F.comp hτ).le t)).aestronglyMeasurable
  have hmaxm : AEStronglyMeasurable (fun ω ↦ ⨆ t ≤ N, ‖f (j + t) ω - c ω‖ₑ) μ :=
    (AEMeasurable.iSup fun t ↦ AEMeasurable.iSup fun _ ↦ (hgm t).eNorm).aestronglyMeasurable
  rw [hmax, hjump, ENNReal.ofReal_one,
    eLpNorm_one_eq_lintegral_eNorm (hmaxm.indicator hsm),
    eLpNorm_one_eq_lintegral_eNorm ((aemeasurable_jumpNorm (fun t _ ↦ hgm t) 2).indicator
      hsm).aestronglyMeasurable] at hD
  simp only [eNorm_eq_self, lintegral_indicator hsm] at hD
  rwa [show (113 : ℝ) * 1 * (1 + 1 / 2) = 339 / 2 by norm_num] at hD

/-- The increase of the running maximum of `‖f‖` from the times before `j` to the times up to
`n` is at most the running maximum of the path restarted at time `j` from a value `c` whose norm
does not exceed the earlier maximum. -/
private theorem iSup_lt_tsub_iSup_lt_le {G : Type*} [SeminormedAddCommGroup G] (f : ℕ → Ω → G)
    {j n : ℕ} {c : Ω → G} (ω : Ω)
    (hc : ‖c ω‖ₑ ≤ ⨆ i < j, ‖f i ω‖ₑ) :
    (⨆ i < n + 1, ‖f i ω‖ₑ) - ⨆ i < j, ‖f i ω‖ₑ ≤ ⨆ t ≤ n - j, ‖f (j + t) ω - c ω‖ₑ := by
  rw [tsub_le_iff_right]
  refine iSup₂_le fun i hi ↦ ?_
  rcases lt_or_ge i j with hij | hji
  · exact le_add_left (le_iSup₂_of_le i hij le_rfl)
  · calc ‖f i ω‖ₑ ≤ ‖f i ω - c ω‖ₑ + ‖c ω‖ₑ := by
          simpa using eNorm_add_le (f i ω - c ω) (c ω)
      _ ≤ _ := by
          gcongr
          exact le_iSup₂_of_le (i - j) (by omega) (by rw [Nat.add_sub_cancel' hji])

/-- The jump norm of the path restarted at time `m + 1` from its value at time `m` is at most
the jump norm of the whole path. -/
private theorem jumpNorm_restart_le {G : Type*} [SeminormedAddCommGroup G] (f : ℕ → Ω → G)
    {m n : ℕ} (hmn : m + 1 ≤ n) (ω : Ω) :
    jumpNorm (fun t ω ↦ f (m + 1 + t) ω - f m ω) (n - (m + 1)) 2 ω ≤ jumpNorm f n 2 ω := by
  rw [jumpNorm_eq_sum_jumpTerm, jumpNorm_eq_sum_jumpTerm]
  refine ENNReal.rpow_le_rpow ?_ (by norm_num)
  have hterm (t : ℕ) : jumpTerm (fun t ω ↦ f (m + 1 + t) ω - f m ω) ω t =
      jumpTerm f ω (m + 1 + t) := by
    cases t with
    | zero => simp only [jumpTerm_zero, add_zero, jumpTerm_succ]
    | succ t =>
      rw [jumpTerm_succ, sub_sub_sub_cancel_right, show m + 1 + (t + 1) = m + 1 + t + 1 by omega,
        jumpTerm_succ]
  simp_rw [hterm]
  have hIco := Finset.sum_Ico_eq_sum_range (fun i ↦ jumpTerm f ω i ^ (2 : ℝ)) (m + 1) (n + 1)
  rw [show n + 1 - (m + 1) = n - (m + 1) + 1 by omega] at hIco
  rw [← hIco]
  exact Finset.sum_le_sum_of_subset (fun i hi ↦ by simp at hi ⊢; omega)

/-- The conditional tail inequality behind Garsia's lemma: on an `F j`-measurable set, the increase
of the running maximum of `‖f‖` from the times before `j` to the times up to `n` is bounded in
`L¹` by `339 / 2` times the jump norm of `f` up to `n`. -/
private theorem setLIntegral_iSup_lt_tsub_le (hf : Martingale f F μ) {j n : ℕ} (hjn : j ≤ n)
    {s : Set Ω} (hs : MeasurableSet[F j] s) :
    ∫⁻ ω in s, ((⨆ i < n + 1, ‖f i ω‖ₑ) - ⨆ i < j, ‖f i ω‖ₑ) ∂μ ≤
      .ofReal (339 / 2) * ∫⁻ ω in s, jumpNorm f n 2 ω ∂μ := by
  -- Restart from `0` at time `0` and from the previous value otherwise.
  cases j with
  | zero =>
    have h := hf.setLIntegral_iSup_eNorm_sub_le_jumpNorm_two 0 n stronglyMeasurable_zero
      (integrable_zero _ _ _) hs
    simp only [zero_add, Pi.zero_apply, sub_zero] at h
    refine le_trans (lintegral_mono fun ω ↦ ?_) h
    simp
  | succ m =>
    refine le_trans (lintegral_mono fun ω ↦ iSup_lt_tsub_iSup_lt_le f (n := n) ω
      (le_iSup₂_of_le m m.lt_succ_self le_rfl)) ?_
    refine (hf.setLIntegral_iSup_eNorm_sub_le_jumpNorm_two (m + 1) (n - (m + 1))
      ((hf.stronglyMeasurable m).mono (F.mono m.le_succ)) (hf.integrable m) hs).trans ?_
    gcongr with ω
    exact jumpNorm_restart_le f hjn ω

variable {κ : Type*} [Countable κ]

/-- **The Davis inequality for sequences of martingales.** For a countable family of martingales
`f k` with values in a real Hilbert space, on a common σ-finite filtration, and every `1 ≤ p < ∞`,
the sum over `k` of the maximal functions `max_{j ≤ n} ‖f k j‖` is bounded in `Lᵖ` by
`339 p / 2` times the sum over `k` of the square functions `jumpNorm (f k) n 2`, which include
the initial values. Both sums are taken in `ℝ≥0∞`.

For a single martingale this is the Davis inequality at `p = 1`; summing the conditional form of
that estimate over the family and applying Garsia's lemma
(`TauCeti.eLpNorm_le_mul_eLpNorm_of_forall_setLIntegral_tsub_le`) gives every `p`. For real
martingales the left side is the maximal function of `ℓ¹`-valued paths taken coordinatewise. -/
theorem eLpNorm_tsum_iSup_eNorm_le_tsum_jumpNorm_two {f : κ → ℕ → Ω → H}
    (hf : ∀ k, Martingale (f k) F μ) {p : ℝ} (hp : 1 ≤ p) (n : ℕ) :
    eLpNorm (fun ω ↦ ∑' k, ⨆ j ≤ n, ‖f k j ω‖ₑ) (.ofReal p) μ ≤
      .ofReal (339 / 2 * p) * eLpNorm (fun ω ↦ ∑' k, jumpNorm (f k) n 2 ω) (.ofReal p) μ := by
  -- The predictable process of the sums of the running maxima strictly before each time.
  set A : ℕ → Ω → ℝ≥0∞ := fun j ω ↦ ∑' k, ⨆ i < j, ‖f k i ω‖ₑ with hA
  have hsucc (j : ℕ) : A (j + 1) = fun ω ↦ ∑' k, ⨆ i ≤ j, ‖f k i ω‖ₑ := by
    simp only [hA, Nat.lt_succ_iff]
  have hjm (k : κ) : AEMeasurable (jumpNorm (f k) n 2) μ :=
    aemeasurable_jumpNorm (fun i _ ↦ ((hf k).stronglyMeasurable i).mono (F.le i)
      |>.aestronglyMeasurable) 2
  have hmax (k : κ) (j : ℕ) : AEMeasurable (fun ω ↦ (⨆ i < n + 1, ‖f k i ω‖ₑ) -
      ⨆ i < j, ‖f k i ω‖ₑ) μ := by
    refine (AEMeasurable.iSup fun i ↦ AEMeasurable.iSup fun _ ↦ ?_).sub
      (AEMeasurable.iSup fun i ↦ AEMeasurable.iSup fun _ ↦ ?_) <;>
    exact (((hf k).stronglyMeasurable i).mono (F.le i)).aestronglyMeasurable.eNorm
  have key := eLpNorm_le_mul_eLpNorm_of_forall_setLIntegral_tsub_le (𝒢 := F) (A := A)
    (n := n + 1) (ξ := fun ω ↦ .ofReal (339 / 2) * ∑' k, jumpNorm (f k) n 2 ω)
    (by ext ω; simp [hA]) (fun ω i j hij ↦ tsum_le_tsum fun k ↦
      biSup_mono fun _ h ↦ h.trans_le hij)
    (fun j ↦ by
      rw [hsucc j]
      -- `Measurable.tsum` takes the σ-algebra as an instance.
      let : MeasurableSpace Ω := F j
      exact Measurable.tsum fun k ↦ StronglyAdapted.measurable_biSup_eNorm (hf k).stronglyAdapted j)
    (aemeasurable_const.mul (AEMeasurable.tsum hjm)) (fun j hj s hs ↦ ?_)
    (ENNReal.one_le_ofReal.2 hp)
  · rw [hsucc n, eLpNorm_const_mul_ennreal (AEMeasurable.tsum hjm).aestronglyMeasurable,
      ← mul_assoc, ← ENNReal.ofReal_mul (by linarith), mul_comm p] at key
    exact key
  -- Sum the conditional tail inequalities over the family.
  calc ∫⁻ ω in s, (A (n + 1) ω - A j ω) ∂μ
      ≤ ∫⁻ ω in s, ∑' k, ((⨆ i < n + 1, ‖f k i ω‖ₑ) - ⨆ i < j, ‖f k i ω‖ₑ) ∂μ := by
        refine lintegral_mono fun ω ↦ tsub_le_iff_right.2 ?_
        rw [← tsum_add]
        exact tsum_le_tsum fun k ↦ le_tsub_add
    _ = ∑' k, ∫⁻ ω in s, ((⨆ i < n + 1, ‖f k i ω‖ₑ) - ⨆ i < j, ‖f k i ω‖ₑ) ∂μ :=
        lintegral_tsum fun k ↦ (hmax k j).restrict
    _ ≤ ∑' k, .ofReal (339 / 2) * ∫⁻ ω in s, jumpNorm (f k) n 2 ω ∂μ :=
        tsum_le_tsum fun k ↦ setLIntegral_iSup_lt_tsub_le (hf k) (by omega) hs
    _ = ∫⁻ ω in s, .ofReal (339 / 2) * ∑' k, jumpNorm (f k) n 2 ω ∂μ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_tsum fun k ↦ (hjm k).restrict, ENNReal.tsum_mul_left]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.SquareFunction.Basic
import TauCeti.Probability.Martingale.OnCover.OperatorField
import TauCeti.Probability.Martingale.Subordination.L2
import TauCeti.Probability.Martingale.Transform.Maximal.Extrapolation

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

## Main results

* `MeasureTheory.Martingale.eLpNorm_iSup_eNorm_le_jumpNorm_two`: the Davis inequality.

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

## References

* B. Davis, *On the integrability of the martingale square function*, Israel J. Math. 8 (1970),
  187–190.
* D. L. Burkholder, *Distribution function inequalities for martingales*, Ann. Probab. 1 (1973),
  19–42.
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

/-- The coordinate projections of a finite `ℓ²` sum are contractions. -/
private theorem norm_proj_apply_le {n : ℕ} (i : Fin (n + 1))
    (x : PiLp 2 (fun _ : Fin (n + 1) ↦ E)) :
    ‖PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin (n + 1) ↦ E) i x‖ ≤ ((1 : ℝ≥0) : ℝ) * ‖x‖ := by
  simpa using PiLp.norm_apply_le x i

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
        (fun j x ↦ by simpa using norm_proj_apply_le (liftCoord n j) x) hu' hua hmem)
    (by norm_num; exact Real.one_le_rpow one_le_two (by norm_num))
    (fun _ ↦ aestronglyMeasurable_const) (fun x ↦ .of_forall fun _ ↦ norm_proj_apply_le 0 x)
    (fun _ _ _ ↦ stronglyMeasurable_const)
    (fun j _ x ↦ .of_forall fun _ ↦ norm_proj_apply_le (liftCoord n j) x)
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
        refine eLpNorm_mono_eNorm (Measurable.iSup fun j ↦ Measurable.iSup fun _ ↦
          ((hu.stronglyAdapted j).mono (F.compToNat.le j)).eNorm).aestronglyMeasurable
          fun ω ↦ ?_
        simp only [eNorm_eq_self]
        exact iSup₂_le fun j _ ↦ TauCeti.eNorm_hilbertSquareFunctionLift_le f n _ ω

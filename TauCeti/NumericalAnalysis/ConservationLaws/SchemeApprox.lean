/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.ConservationLaws.ConservativeScheme
public import TauCeti.NumericalAnalysis.ConservationLaws.Grid.CellAverage

/-!
# The approximate solution of a conservative scheme

A conservative scheme with mesh width `Δx > 0` and mesh ratio `μ = Δt / Δx > 0`, started from the
cell averages of a datum `u₀`, produces the grid functions
`(conservativeUpdate p q F μ)^[n] (cellAverage Δx u₀)`, one for each time level `n Δt`. The
associated approximate solution is the function on space-time that is constant on each cell
`[n Δt, (n + 1) Δt) × [j Δx, (j + 1) Δx)`, with the `j`-th value of level `n` there. At negative
times it is the approximation at time `0`.

The definition makes sense for all real `μ` and `Δx`, and the description above is for positive
ones. A result that needs a restriction on them has it as a hypothesis: `0 ≤ μ * Δx`, that is, a
nonnegative time step, or `Δx ≠ 0`. The others hold for all real `μ` and `Δx`.

## Main definitions

* `TauCeti.schemeApprox p q F μ Δx u₀ t x`: the approximate solution at time `t` and point `x`.

## Main results

* `TauCeti.schemeApprox_eq_finiteVolumeReconstruction`: each time slice is the piecewise constant
  reconstruction of a time level.
* `TauCeti.schemeApprox_of_nonpos`: if `0 ≤ μ * Δx`, then up to time `0` the approximation is the
  reconstruction of the cell averages of the datum.
* `TauCeti.schemeApprox_natCast_mul_intCast_mul`: the value at the grid point `(n Δt, j Δx)`.
* `TauCeti.schemeApprox_add_intCast_mul`: translation in space by a whole number of cells.
* `TauCeti.forall_schemeApprox_mem_iff`: if `0 ≤ μ * Δx`, then the approximation has its values in a
  set for all nonnegative times exactly when all computed values lie in it.
* `TauCeti.schemeApprox_const`: if `Δx ≠ 0`, then a constant datum gives the constant approximation.
* `TauCeti.measurable_uncurry_schemeApprox`, `TauCeti.locallyIntegrable_uncurry_schemeApprox`: the
  approximation is jointly measurable, and locally integrable in time and space.

## References

* R. J. LeVeque, *Finite Volume Methods for Hyperbolic Problems*, Cambridge University Press,
  2002, §4.1 and Chapter 12.
-/

public section

open MeasureTheory

namespace TauCeti

variable {p q : ℕ} {F : (Fin (p + q + 1) → ℝ) → ℝ} {μ Δx : ℝ}

/-- The approximate solution of the conservative scheme with numerical flux `F`, mesh width `Δx` and
mesh ratio `μ = Δt / Δx`, started from the cell averages of `u₀`: at `(t, x)` it is the value after
`⌊t / (μ Δx)⌋₊` steps in the cell `⌊x / Δx⌋`. -/
noncomputable def schemeApprox (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ Δx : ℝ) (u₀ : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  (conservativeUpdate p q F μ)^[⌊t / (μ * Δx)⌋₊] (cellAverage Δx u₀) ⌊x / Δx⌋

/-- The defining formula of `schemeApprox`. -/
theorem schemeApprox_def (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ Δx : ℝ) (u₀ : ℝ → ℝ)
    (t x : ℝ) :
    schemeApprox p q F μ Δx u₀ t x =
      (conservativeUpdate p q F μ)^[⌊t / (μ * Δx)⌋₊] (cellAverage Δx u₀) ⌊x / Δx⌋ :=
  (rfl)

/-- Each time slice of the approximate solution is the piecewise constant reconstruction of the
grid function computed at that time level. -/
theorem schemeApprox_eq_finiteVolumeReconstruction (u₀ : ℝ → ℝ) (t : ℝ) :
    schemeApprox p q F μ Δx u₀ t = finiteVolumeReconstruction Δx
      ((conservativeUpdate p q F μ)^[⌊t / (μ * Δx)⌋₊] (cellAverage Δx u₀)) :=
  funext fun x ↦ by rw [schemeApprox_def, finiteVolumeReconstruction_def]

/-- For a nonnegative time step `μ * Δx`, up to time `0` the approximate solution is the
reconstruction of the cell averages of the datum. -/
theorem schemeApprox_of_nonpos (h : 0 ≤ μ * Δx) (u₀ : ℝ → ℝ) {t : ℝ} (ht : t ≤ 0) :
    schemeApprox p q F μ Δx u₀ t = finiteVolumeReconstruction Δx (cellAverage Δx u₀) := by
  rw [schemeApprox_eq_finiteVolumeReconstruction,
    Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg ht h),
    Function.iterate_zero_apply]

/-- At time `0` the approximate solution is the reconstruction of the cell averages of the
datum. -/
@[simp]
theorem schemeApprox_zero (u₀ : ℝ → ℝ) :
    schemeApprox p q F μ Δx u₀ 0 = finiteVolumeReconstruction Δx (cellAverage Δx u₀) := by
  simp [schemeApprox_eq_finiteVolumeReconstruction]

/-- For the mesh width `0` every value computed by the scheme is `0`. -/
private theorem iterate_conservativeUpdate_cellAverage_zero (u₀ : ℝ → ℝ) (n : ℕ) (j : ℤ) :
    (conservativeUpdate p q F μ)^[n] (cellAverage 0 u₀) j = 0 := by
  have havg : cellAverage 0 u₀ = fun _ ↦ 0 := funext fun j ↦ by simp [cellAverage_def]
  have hfix : Function.IsFixedPt (conservativeUpdate p q F μ) fun _ ↦ 0 :=
    funext (conservativeUpdate_const p q F μ 0)
  rw [havg, (hfix.iterate n).eq]

/-- At the grid point `(n Δt, j Δx)`, where `Δt = μ Δx`, the approximate solution is the `j`-th
value after `n` steps. This holds for all real `μ` and `Δx`. As a `simp` lemma it has low priority,
so that `schemeApprox_const` applies first to a constant datum. -/
@[simp low]
theorem schemeApprox_natCast_mul_intCast_mul (u₀ : ℝ → ℝ) (n : ℕ) (j : ℤ) :
    schemeApprox p q F μ Δx u₀ (n * (μ * Δx)) (j * Δx) =
      (conservativeUpdate p q F μ)^[n] (cellAverage Δx u₀) j := by
  rcases eq_or_ne Δx 0 with rfl | hΔx
  · simp only [schemeApprox_def, iterate_conservativeUpdate_cellAverage_zero]
  rw [schemeApprox_def, mul_div_cancel_right₀ _ hΔx, Int.floor_intCast]
  rcases eq_or_ne μ 0 with rfl | hμ
  · have hid : conservativeUpdate p q F 0 = id := funext₂ (conservativeUpdate_zero p q F)
    simp [hid]
  · rw [mul_div_cancel_right₀ _ (mul_ne_zero hμ hΔx), Nat.floor_natCast]

/-- Moving by `j` cells in space moves the grid index by `j`. -/
theorem schemeApprox_add_intCast_mul (u₀ : ℝ → ℝ) (t x : ℝ) (j : ℤ) :
    schemeApprox p q F μ Δx u₀ t (x + j * Δx) =
      (conservativeUpdate p q F μ)^[⌊t / (μ * Δx)⌋₊] (cellAverage Δx u₀) (⌊x / Δx⌋ + j) := by
  rcases eq_or_ne Δx 0 with rfl | hΔx
  · simp only [schemeApprox_def, iterate_conservativeUpdate_cellAverage_zero]
  rw [schemeApprox_def, add_div, mul_div_cancel_right₀ _ hΔx, Int.floor_add_intCast]

/-- For a nonnegative time step `μ * Δx`, the approximate solution has its values in `s` for all
nonnegative times exactly when all values computed by the scheme lie in `s`. -/
theorem forall_schemeApprox_mem_iff (hτ : 0 ≤ μ * Δx) {u₀ : ℝ → ℝ} {s : Set ℝ} :
    (∀ t x, 0 ≤ t → schemeApprox p q F μ Δx u₀ t x ∈ s) ↔
      ∀ n j, (conservativeUpdate p q F μ)^[n] (cellAverage Δx u₀) j ∈ s := by
  refine ⟨fun h n j ↦ ?_, fun h t x _ ↦ ?_⟩
  · rw [← schemeApprox_natCast_mul_intCast_mul]
    exact h _ _ (mul_nonneg n.cast_nonneg hτ)
  · rw [schemeApprox_def]
    exact h _ _

/-- For a mesh width `Δx ≠ 0`, a constant datum gives the constant approximate solution, for every
numerical flux and every `μ`. -/
@[simp]
theorem schemeApprox_const (hΔx : Δx ≠ 0) (c t x : ℝ) :
    schemeApprox p q F μ Δx (fun _ ↦ c) t x = c := by
  have havg : cellAverage Δx (fun _ ↦ c) = fun _ ↦ c := funext (cellAverage_const hΔx c)
  have hfix : Function.IsFixedPt (conservativeUpdate p q F μ) fun _ ↦ c :=
    funext (conservativeUpdate_const p q F μ c)
  rw [schemeApprox_def, havg, (hfix.iterate _).eq]

/-- The approximate solution is jointly measurable in time and space. -/
@[fun_prop]
theorem measurable_uncurry_schemeApprox (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ) (μ Δx : ℝ)
    (u₀ : ℝ → ℝ) : Measurable (Function.uncurry (schemeApprox p q F μ Δx u₀)) :=
  measurable_gridCell_apply (fun n ↦ (conservativeUpdate p q F μ)^[n] (cellAverage Δx u₀)) _ _

/-- The approximate solution is locally integrable in time and space, since it takes finitely many
values on each bounded set. The parameters `μ` and `Δx` may be any real numbers. -/
theorem locallyIntegrable_uncurry_schemeApprox (p q : ℕ) (F : (Fin (p + q + 1) → ℝ) → ℝ)
    (μ Δx : ℝ) (u₀ : ℝ → ℝ) {ν : Measure (ℝ × ℝ)} [IsLocallyFiniteMeasure ν] :
    LocallyIntegrable (Function.uncurry (schemeApprox p q F μ Δx u₀)) ν := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall 0
  set v : ℕ × ℤ → ℝ := fun z ↦ (conservativeUpdate p q F μ)^[z.1] (cellAverage Δx u₀) z.2
  set S := Finset.Iic ⌊R / |μ * Δx|⌋₊ ×ˢ Finset.Icc ⌊-(R / |Δx|)⌋ ⌊R / |Δx|⌋
  refine Measure.integrableOn_of_bounded (M := ∑ z ∈ S, ‖v z‖) hK.measure_lt_top.ne
    (measurable_uncurry_schemeApprox p q F μ Δx u₀).aestronglyMeasurable
    (ae_restrict_of_forall_mem hK.measurableSet fun z hz ↦ ?_)
  have hzR := hR hz
  rw [mem_closedBall_zero_iff, Prod.norm_def, max_le_iff] at hzR
  have hdiv {a c : ℝ} (ha : ‖a‖ ≤ R) : |a / c| ≤ R / |c| := by
    rw [abs_div]
    exact div_le_div_of_nonneg_right ha (abs_nonneg c)
  simp only [Function.uncurry_def, schemeApprox_def]
  refine Finset.single_le_sum (f := fun z ↦ ‖v z‖) (fun _ _ ↦ norm_nonneg _)
    (a := (⌊z.1 / (μ * Δx)⌋₊, ⌊z.2 / Δx⌋)) ?_
  have h2 := abs_le.1 (hdiv (c := Δx) hzR.2)
  exact Finset.mem_product.2 ⟨Finset.mem_Iic.2 (Nat.floor_mono ((le_abs_self _).trans
    (hdiv hzR.1))), Finset.mem_Icc.2 ⟨Int.floor_mono h2.1, Int.floor_mono h2.2⟩⟩

end TauCeti

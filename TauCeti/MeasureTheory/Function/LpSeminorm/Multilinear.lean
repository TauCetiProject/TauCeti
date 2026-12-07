/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.Monotonicity
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Function.LpSeminorm.TriangleInequality
import TauCeti.Analysis.Normed.Module.Multilinear.Basic
import TauCeti.Analysis.Normed.Module.Multilinear.Basis

/-!
# `Lᵖ` seminorms and continuous multilinear maps

For a continuous multilinear map `B` and functions `w l : α → F l`,
`ContinuousMultilinearMap.eLpNorm_apply_le_mul_prod_erase` bounds the `Lᵖ` seminorm of
`x ↦ B (w₀ x, …, w_{r-1} x)` by `‖B‖ ‖w_{l₀}‖_{L^p} ∏_{l ≠ l₀} ‖w_l‖_{L^∞}`: one argument is taken
in `Lᵖ` and the others in `L^∞`.

For a field `H : α → ContinuousMultilinearMap 𝕜 E G` on finite-dimensional spaces `E j` with bases
`b j`, `ContinuousMultilinearMap.eLpNorm_le_prod_mul_sum_eLpNorm_apply_basis` bounds the `Lᵖ`
seminorm of `H` by the `Lᵖ` seminorms of its values `x ↦ H x (b j (r j))_j` on tuples of basis
vectors. For the field of `n`-th derivatives of a function, this controls the full derivative by
the partial derivatives along the basis directions.
-/

public section

open MeasureTheory
open scoped ENNReal

namespace ContinuousMultilinearMap

variable {α 𝕜 ι : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [Fintype ι] [DecidableEq ι] {F : ι → Type*} [∀ l, SeminormedAddCommGroup (F l)]
  [∀ l, NormedSpace 𝕜 (F l)] {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Hölder's inequality for a continuous multilinear map**, with the argument `w l₀` in `Lᵖ`
and the others in `L^∞`:
`‖B (w₀, …, w_{r-1})‖_{L^p} ≤ ‖B‖ ‖w_{l₀}‖_{L^p} ∏_{l ≠ l₀} ‖w_l‖_{L^∞}`. -/
theorem eLpNorm_apply_le_mul_prod_erase (B : ContinuousMultilinearMap 𝕜 F G)
    {w : ∀ l, α → F l} (hw : AEStronglyMeasurable (fun x l ↦ w l x) μ) (p : ℝ≥0∞) (l₀ : ι) :
    eLpNorm (fun x ↦ B fun l ↦ w l x) p μ ≤
      ‖B‖ₑ * (eLpNorm (w l₀) p μ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) := by
  have hae : ∀ᵐ x ∂μ, ∀ l, ‖w l x‖ₑ ≤ eLpNorm (w l) ∞ μ :=
    ae_all_iff.2 fun l ↦ ae_le_eLpNormEssSup.mono fun _ hx ↦ hx.trans eLpNormEssSup_le_eLpNorm_top
  refine (eLpNorm_le_mul_eLpNorm_of_ae_le_mul'' p (B.cont.comp_aestronglyMeasurable hw)
    (g := w l₀) (c := ‖B‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) ?_).trans_eq
    (by ring)
  filter_upwards [hae] with x hx
  calc ‖B fun l ↦ w l x‖ₑ ≤ ‖B‖ₑ * (‖w l₀ x‖ₑ * ∏ l ∈ Finset.univ.erase l₀, ‖w l x‖ₑ) := by
        rw [Finset.mul_prod_erase _ (fun l ↦ ‖w l x‖ₑ) (Finset.mem_univ l₀)]
        exact B.le_opENorm _
    _ ≤ ‖B‖ₑ * (‖w l₀ x‖ₑ * ∏ l ∈ Finset.univ.erase l₀, eLpNorm (w l) ∞ μ) := by
        gcongr with l
        exact hx l
    _ = _ := by ring

end ContinuousMultilinearMap

namespace ContinuousMultilinearMap

variable {α 𝕜 κ G : Type*} [MeasurableSpace α] {μ : Measure α} [NontriviallyNormedField 𝕜]
  [CompleteSpace 𝕜] [Fintype κ] [DecidableEq κ] {E ι : κ → Type*} [∀ j, Fintype (ι j)]
  [∀ j, NormedAddCommGroup (E j)] [∀ j, NormedSpace 𝕜 (E j)] [NormedAddCommGroup G]
  [NormedSpace 𝕜 G]

/-- The `Lᵖ` seminorm, `1 ≤ p`, of a field `H` of continuous multilinear maps on finite-dimensional
spaces `E j` with bases `b j` is at most the product of the norms of the coordinate isomorphisms
`(b j).equivFunL` times the sum of the `Lᵖ` seminorms of the values of `H` on all tuples of basis
vectors. This is the `Lᵖ` form of
`ContinuousMultilinearMap.opNorm_le_prod_mul_sum_norm_apply_basis`. -/
theorem eLpNorm_le_prod_mul_sum_eLpNorm_apply_basis {H : α → ContinuousMultilinearMap 𝕜 E G}
    (hH : AEStronglyMeasurable H μ) (b : ∀ j, Module.Basis (ι j) 𝕜 (E j)) {p : ℝ≥0∞}
    (hp : 1 ≤ p) :
    eLpNorm H p μ ≤ (∏ j, ‖((b j).equivFunL : E j →L[𝕜] ι j → 𝕜)‖ₑ) *
      ∑ r : ∀ j, ι j, eLpNorm (fun x ↦ H x fun j ↦ b j (r j)) p μ := by
  -- Each value on a tuple of basis vectors is a continuous image of `H`.
  have hmeas (r : ∀ j, ι j) : AEStronglyMeasurable (fun x ↦ H x fun j ↦ b j (r j)) μ :=
    (continuous_eval_const _).comp_aestronglyMeasurable hH
  set c : ℝ := ∏ j, ‖((b j).equivFunL : E j →L[𝕜] ι j → 𝕜)‖
  calc eLpNorm H p μ ≤ eLpNorm (c • fun x ↦ ∑ r : ∀ j, ι j, ‖H x fun j ↦ b j (r j)‖) p μ :=
        eLpNorm_mono_real hH fun x ↦ (H x).opNorm_le_prod_mul_sum_norm_apply_basis b
    _ ≤ ‖c‖ₑ * ∑ r : ∀ j, ι j, eLpNorm (fun x ↦ ‖H x fun j ↦ b j (r j)‖) p μ := by
        rw [eLpNorm_const_smul]
        gcongr
        exact (eLpNorm_sum_le hp).trans_eq' (by congr 1; ext x; simp)
    _ = _ := by
        congr 1
        · simp [c, eNorm_eq_nnNorm]
        · exact Finset.sum_congr rfl fun r _ ↦ eLpNorm_norm _ (hmeas r)

end ContinuousMultilinearMap

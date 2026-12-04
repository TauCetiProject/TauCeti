/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.IteratedFDeriv.Basis.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-!
# `Lᵖ` norms of the iterated derivatives of a map and of its coordinates

These are the `Lᵖ` forms of the pointwise bounds of
`TauCeti.Analysis.Calculus.IteratedFDeriv.Basis.Basic`, against any measure.

* A coordinate of a `C^N` map `g : E → PiLp q β` has `Lᵖ` derivatives of order `n ≤ N` when `g`
  does, with `Lᵖ` norms at most those of `g` (`PiLp.memLp_iteratedFDeriv_apply`,
  `PiLp.lpNorm_iteratedFDeriv_apply_le`).
* Conversely, if the coordinates of a `Cⁱ` map `f` into a finite-dimensional space in a basis `b`
  have `Lᵖ` derivatives of order `i`, so does `f`
  (`Module.Basis.memLp_iteratedFDeriv_of_memLp_coord`), and for `1 ≤ p` its `Lᵖ` norm is at most
  `∑ₗ ‖b l‖ ‖D^i (b.coord l ∘ f)‖_p` (`Module.Basis.lpNorm_iteratedFDeriv_le_sum`).
-/

public section

open MeasureTheory

namespace PiLp

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] {E : Type*} [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [MeasurableSpace E] {ι : Type*} [Fintype ι] {β : ι → Type*}
  [∀ j, NormedAddCommGroup (β j)] [∀ j, NormedSpace 𝕜 (β j)] {q : ENNReal} [Fact (1 ≤ q)]
  {g : E → PiLp q β} {N : WithTop ℕ∞} {n : ℕ} {p : ENNReal} {μ : Measure E}

/-- If the `n`-th derivative of a `C^N` map into `PiLp q β`, `n ≤ N`, is in `Lᵖ`, so is the
`n`-th derivative of each of its coordinates. -/
theorem memLp_iteratedFDeriv_apply (hg : ContDiff 𝕜 N g) (hn : n ≤ N)
    (hmem : MemLp (iteratedFDeriv 𝕜 n g) p μ) (j : ι) :
    MemLp (iteratedFDeriv 𝕜 n fun y ↦ g y j) p μ := by
  set P : PiLp q β →L[𝕜] β j := PiLp.proj q β j
  have hfun : (fun y ↦ g y j) = P ∘ g := funext fun y ↦ by simp [P]
  set Φ := ContinuousLinearMap.compContinuousMultilinearMapL 𝕜 (fun _ : Fin n ↦ E) _ _ P
  rw [hfun, show iteratedFDeriv 𝕜 n (P ∘ g) = Φ ∘ iteratedFDeriv 𝕜 n g from
    funext fun x ↦ P.iteratedFDeriv_comp_left hg.contDiffAt hn]
  exact Φ.comp_memLp' hmem

/-- The `Lᵖ` norm of the `n`-th derivative of a coordinate of a `C^N` map into `PiLp q β`,
`n ≤ N`, is at most that of the map, when the latter is finite. -/
theorem lpNorm_iteratedFDeriv_apply_le (hg : ContDiff 𝕜 N g) (hn : n ≤ N)
    (hmem : MemLp (iteratedFDeriv 𝕜 n g) p μ) (j : ι) :
    lpNorm (iteratedFDeriv 𝕜 n fun y ↦ g y j) p μ ≤ lpNorm (iteratedFDeriv 𝕜 n g) p μ :=
  ENNReal.toReal_mono hmem.eLpNorm_ne_top <|
    eLpNorm_mono (memLp_iteratedFDeriv_apply hg hn hmem j).aestronglyMeasurable fun _ ↦
      norm_iteratedFDeriv_apply_le hg.contDiffAt hn j

end PiLp

namespace Module.Basis

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G] [NormedSpace ℝ G]
  [IsScalarTower ℝ 𝕜 G] [FiniteDimensional 𝕜 G] {ι : Type*} {p : ENNReal} {μ : Measure E}

/-- If the `i`-th derivatives of the coordinates in a basis `b` of a `Cⁱ` map into a
finite-dimensional space are in `Lᵖ`, so is the `i`-th derivative of the map. -/
theorem memLp_iteratedFDeriv_of_memLp_coord [Finite ι] (b : Basis ι 𝕜 G) {f : E → G} {i : ℕ}
    (hf : ContDiff ℝ i f) (hmem : ∀ l, MemLp (iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)) p μ) :
    MemLp (iteratedFDeriv ℝ i f) p μ := by
  have := Fintype.ofFinite ι
  set A : ι → 𝕜 →L[ℝ] G := fun l ↦ (ContinuousLinearMap.id ℝ 𝕜).smulRight (b l)
  set c : ι → E → 𝕜 := fun l y ↦ b.coord l (f y)
  have hc (l : ι) : ContDiff ℝ i (c l) :=
    ((LinearMap.toContinuousLinearMap (b.coord l)).restrictScalars ℝ).contDiff.comp hf
  have hf' : f = fun y ↦ ∑ l, (A l ∘ c l) y :=
    funext fun y ↦ by simp [A, c, b.sum_repr (f y)]
  set Φ : ι → (ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) 𝕜 →L[ℝ]
      ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) G) := fun l ↦
    ContinuousLinearMap.compContinuousMultilinearMapL ℝ (fun _ : Fin i ↦ E) 𝕜 G (A l)
  -- The `i`-th derivative of `f` is the sum of those of the terms `A l ∘ c l`.
  have hD : iteratedFDeriv ℝ i f = fun x ↦ ∑ l, Φ l (iteratedFDeriv ℝ i (c l) x) := by
    funext x
    rw [hf', iteratedFDeriv_fun_sum_apply fun l _ ↦ ((A l).contDiff.comp (hc l)).contDiffAt]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [ContinuousLinearMap.compContinuousMultilinearMapL_apply]
    exact (A l).iteratedFDeriv_comp_left (hc l).contDiffAt le_rfl
  have hl (l : ι) : MemLp (fun x ↦ Φ l (iteratedFDeriv ℝ i (c l) x)) p μ :=
    (Φ l).comp_memLp' (hmem l)
  rw [hD]
  exact memLp_finsetSum (ε' := ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) G) Finset.univ
    (f := fun l x ↦ Φ l (iteratedFDeriv ℝ i (c l) x)) fun l _ ↦ hl l

/-- For `1 ≤ p`, the `Lᵖ` norm of the `i`-th derivative of a `Cⁱ` map into a finite-dimensional
space whose coordinates in a basis `b` have `Lᵖ` derivatives of order `i` is at most the sum of
the `Lᵖ` norms of the `i`-th derivatives of its coordinates, weighted by the norms of the basis
vectors. -/
theorem lpNorm_iteratedFDeriv_le_sum [Fintype ι] (b : Basis ι 𝕜 G) {f : E → G} {i : ℕ}
    (hf : ContDiff ℝ i f) (hmem : ∀ l, MemLp (iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)) p μ)
    (hp : 1 ≤ p) :
    lpNorm (iteratedFDeriv ℝ i f) p μ ≤
      ∑ l, ‖b l‖ * lpNorm (iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)) p μ := by
  set D : ι → E → ContinuousMultilinearMap ℝ (fun _ : Fin i ↦ E) 𝕜 :=
    fun l ↦ iteratedFDeriv ℝ i fun y ↦ b.coord l (f y)
  set h : ι → E → ℝ := fun l x ↦ ‖b l‖ * ‖D l x‖
  have hterm (l : ι) : MemLp (h l) p μ := (hmem l).norm.const_mul _
  refine (lpNorm_mono_real (memLp_finsetSum' Finset.univ fun l _ ↦ hterm l)
    fun x ↦ ?_).trans ((lpNorm_sum_le (s := Finset.univ) (fun l _ ↦ hterm l) hp).trans_eq ?_)
  · simpa [Finset.sum_apply, h, D] using b.norm_iteratedFDeriv_le_sum (hf.contDiffAt (x := x))
  · refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [show h l = ‖b l‖ • fun x ↦ ‖D l x‖ from rfl, lpNorm_const_smul,
      lpNorm_norm (hmem l).aestronglyMeasurable]
    simp

end Module.Basis

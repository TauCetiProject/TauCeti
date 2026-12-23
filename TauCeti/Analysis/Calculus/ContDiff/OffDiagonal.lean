/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.MeasureTheory.Measure.Prod.Diagonal

/-!
# Slices of a function of class `C^N` off the diagonal

A function `M` on `X × X` of class `C^N` off the diagonal `{q | q.1 = q.2}` is, almost everywhere
for a product measure whose second factor gives no mass to points, of class `C^N` in each variable
separately (`ContDiffOn.ae_contDiffAt_slices_prod`). For Lebesgue measure on a finite-dimensional
real inner product space this holds in every dimension, including dimension zero where the
diagonal is the whole space (`ContDiffOn.ae_contDiffAt_slices`).
-/

public section

open MeasureTheory

/-- **A function of class `C^N` off the diagonal is `C^N` in each variable almost everywhere**,
for a product measure whose second factor gives no mass to points. -/
theorem ContDiffOn.ae_contDiffAt_slices_prod {𝕜 X Y : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup X] [NormedSpace 𝕜 X] [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [MeasurableSpace X] [MeasurableEq X] {N : WithTop ℕ∞} {M : X × X → Y}
    (hM : ContDiffOn 𝕜 N M {q | q.1 ≠ q.2}) (μ ν : Measure X) [NullSingletonClass ν] :
    ∀ᵐ q : X × X ∂μ.prod ν,
      ContDiffAt 𝕜 N (fun x ↦ M (x, q.2)) q.1 ∧ ContDiffAt 𝕜 N (fun y ↦ M (q.1, y)) q.2 := by
  filter_upwards [Measure.ae_fst_ne_snd_prod μ ν] with q hq
  have h := hM.contDiffAt ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hq)
  exact ⟨h.comp q.1 (contDiffAt_id.prodMk contDiffAt_const),
    h.comp q.2 (contDiffAt_const.prodMk contDiffAt_id)⟩

/-- **A function of class `C^N` off the diagonal is `C^N` in each variable almost everywhere**
for Lebesgue measure on a finite-dimensional real inner product space. -/
theorem ContDiffOn.ae_contDiffAt_slices {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {N : WithTop ℕ∞} {M : E × E → F}
    (hM : ContDiffOn ℝ N M {q | q.1 ≠ q.2}) :
    ∀ᵐ q : E × E ∂(volume : Measure E).prod volume,
      ContDiffAt ℝ N (fun x ↦ M (x, q.2)) q.1 ∧ ContDiffAt ℝ N (fun y ↦ M (q.1, y)) q.2 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h (f : E → F) (x : E) : ContDiffAt ℝ N f x :=
      (contDiff_const (c := f 0)).contDiffAt.congr_of_eventuallyEq
        (.of_forall fun y ↦ congrArg f (Subsingleton.elim y 0))
    exact .of_forall fun q ↦ ⟨h _ _, h _ _⟩
  exact hM.ae_contDiffAt_slices_prod _ _

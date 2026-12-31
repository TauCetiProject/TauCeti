/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Determinantal.TracyWidom
public import TauCeti.Probability.Pfaffian.AiryKernel
public import TauCeti.Probability.Pfaffian.Ensemble
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.LargestEigenvalue.Orthogonal.EvenSize
import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Orthogonal.EdgeLimit

/-!
# The Tracy–Widom distribution at `β = 1` as a Fredholm Pfaffian

The Tracy–Widom distribution function `F₁` (`TauCeti.tracyWidomOne`) is defined through the
Hastings–McLeod function, and it is the limit law of the largest eigenvalue of the Gaussian
orthogonal ensemble at the soft edge. The gap probabilities of the same ensemble in bounded sets
converge to the Fredholm Pfaffians of the matrix Airy kernel `TauCeti.goeAiryKernel`. This file
compares the two limits and identifies `F₁(s)` with the Fredholm Pfaffian of the matrix Airy kernel
on `(s, ∞)`, understood as the limit of the Fredholm Pfaffians on `(s, b]` as `b → ∞`.

If no eigenvalue exceeds `s`, then none lies in `(s, b]`; and if none lies in `(s, b]`, then either
none exceeds `s`, or the largest one exceeds `b`. In the limit of large size this gives

`F₁(s) ≤ Pf(s, b] ≤ F₁(s) + (1 - F₁(b))`

for the Fredholm Pfaffian `Pf(s, b]` of the matrix Airy kernel, and `F₁(b) → 1` as `b → ∞`.

## Main results

* `TauCeti.Probability.fredholmPfaffian_goeAiryKernel_Ioc_mem_Icc`: the bounds for `Pf(s, b]`.
* `TauCeti.Probability.tendsto_fredholmPfaffian_goeAiryKernel_Ioc`: `Pf(s, b] → F₁(s)` as `b → ∞`.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), Theorem 3.1.7 and §3.9.
* C. A. Tracy, H. Widom, *Matrix kernels for the Gaussian orthogonal and symplectic ensembles*,
  Ann. Inst. Fourier 55 (2005), 2197–2207.
-/

public section

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace TauCeti.Probability

/-- For independent standard Gaussian coordinates, the probability that no rescaled eigenvalue of
the GOE lies in `(s, b]` is at least the probability that the largest one is at most `s`, and
exceeds it by at most the probability that the largest one is larger than `b`. -/
private theorem measureReal_forall_eigenvalues_notMem_Ioc_mem_Icc {n : ℕ} [NeZero n] {c : ℝ}
    (hc : 0 ≤ c) (a s b : ℝ) :
    let P : Measure (Fin n × Fin n → ℝ) := Measure.pi fun _ ↦ gaussianReal 0 1
    let F (t : ℝ) : ℝ :=
      P.real {G | c * ((⨆ i, (isHermitian_gaussianEnsemble 1 n G).eigenvalues i) - a) ≤ t}
    P.real {G | ∀ i, c * ((isHermitian_gaussianEnsemble 1 n G).eigenvalues i - a) ∉ Ioc s b} ∈
      Icc (F s) (F s + (1 - F b)) := by
  intro P F
  set M : (Fin n × Fin n → ℝ) → ℝ := fun G ↦
    ⨆ i, (isHermitian_gaussianEnsemble 1 n G).eigenvalues i
  have hle (G : Fin n × Fin n → ℝ) (i : Fin n) :
      c * ((isHermitian_gaussianEnsemble 1 n G).eigenvalues i - a) ≤ c * (M G - a) :=
    mul_le_mul_of_nonneg_left (sub_le_sub_right (le_ciSup (Finite.bddAbove_range _) i) a) hc
  have hMm : AEMeasurable M P :=
    (hasLaw_iSup_eigenvalues_gaussianEnsemble (.inl rfl) HasLaw.id).aemeasurable
  have hb : NullMeasurableSet {G | c * (M G - a) ≤ b} P :=
    nullMeasurableSet_le ((hMm.sub_const a).const_mul c) aemeasurable_const
  refine ⟨measureReal_mono fun G hG i hi ↦ absurd hi.1 (not_lt.2 ((hle G i).trans hG)), ?_⟩
  rw [← probReal_compl_eq_one_sub₀ hb]
  refine (measureReal_mono fun G hG ↦ ?_).trans (measureReal_union_le _ _)
  obtain ⟨i, hi⟩ := exists_eq_ciSup_of_finite
    (f := fun i ↦ (isHermitian_gaussianEnsemble 1 n G).eigenvalues i)
  have h := hG i
  rw [hi, mem_Ioc, not_and, not_le] at h
  exact (le_or_gt (c * (M G - a)) s).imp id fun hs ↦ not_le.2 (h hs)

/-- **The Fredholm Pfaffian of the matrix Airy kernel on `(s, b]`** lies between `F₁(s)` and
`F₁(s) + (1 - F₁(b))`, for the Tracy–Widom distribution function `F₁`. -/
theorem fredholmPfaffian_goeAiryKernel_Ioc_mem_Icc (s b : ℝ) :
    fredholmPfaffian goeAiryKernel (volume.restrict (Ioc s b)) ∈
      Icc (tracyWidomOne s) (tracyWidomOne s + (1 - tracyWidomOne b)) := by
  have hF (t : ℝ) :=
    tendsto_measureReal_mul_iSup_eigenvalues_gaussianEnsemble_even_sub_le_tracyWidomOne
      (fun k : ℕ ↦ HasLaw.id (μ := Measure.pi fun _ : Fin (2 * (k + 1)) × Fin (2 * (k + 1)) ↦
        gaussianReal 0 1)) t
  have hgap := (tendsto_measureReal_forall_eigenvalues_gaussianEnsemble_one_edge_notMem_of_goeMatrix
    (fun m : ℕ ↦ (HasLaw.id (μ := Measure.pi fun _ : Fin (2 * m) × Fin (2 * m) ↦
      gaussianReal 0 1)).goeMatrix_goeMeasure) (measurableSet_Ioc (a := s) (b := b))
    (Metric.isBounded_Ioc s b)).comp (tendsto_add_atTop_nat 1)
  have h (k : ℕ) := measureReal_forall_eigenvalues_notMem_Ioc_mem_Icc (n := 2 * (k + 1))
    (c := ((2 * (k + 1) : ℕ) : ℝ) ^ (2 / 3 : ℝ)) (by positivity) 2 s b
  exact ⟨le_of_tendsto_of_tendsto' (hF s) hgap fun k ↦ (h k).1,
    le_of_tendsto_of_tendsto' hgap ((hF s).add ((hF b).const_sub 1)) fun k ↦ (h k).2⟩

/-- **The Tracy–Widom distribution function `F₁` is the Fredholm Pfaffian of the matrix Airy kernel
on `(s, ∞)`** (Tracy–Widom), as the limit of the Fredholm Pfaffians
`∑ₖ (-1)ᵏ / k! ∫_{(s, b]ᵏ} pf [K(xᵢ, xⱼ)] dx` as `b → ∞`. -/
theorem tendsto_fredholmPfaffian_goeAiryKernel_Ioc (s : ℝ) :
    Tendsto (fun b ↦ fredholmPfaffian goeAiryKernel (volume.restrict (Ioc s b))) atTop
      (𝓝 (tracyWidomOne s)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (h := fun b ↦ tracyWidomOne s + (1 - tracyWidomOne b)) ?_
    (fun b ↦ (fredholmPfaffian_goeAiryKernel_Ioc_mem_Icc s b).1)
    fun b ↦ (fredholmPfaffian_goeAiryKernel_Ioc_mem_Icc s b).2
  simpa using (tendsto_tracyWidomOne_atTop.const_sub 1).const_add (tracyWidomOne s)

end TauCeti.Probability

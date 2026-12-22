/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fourier.LittlewoodPaley.SharpReconstruction
public import TauCeti.Analysis.Fourier.Multiplier.TorusRestriction
import TauCeti.MeasureTheory.Measure.Lebesgue.DyadicCube.Displacement
import TauCeti.MeasureTheory.Integral.Average.Tendsto

/-!
# Transferring sharp dyadic step multipliers to the torus

Finite linear combinations of sharp dyadic shell projections, with an optional low-frequency
cube, transfer from Euclidean space to torus polynomials with the same multiplier bound.
The half-open conventions are preserved at every occupied lattice point, even when that point
lies on the original boundary. A common frequency translation moves all the sampled points to
regions where the symbols are locally constant. The existing theorem
`TauCeti.FourierMultiplierBound.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le`
then transfers the bound.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §5.7, Theorems 5.7.10 and 5.7.12.
-/

noncomputable section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal Topology

public section

namespace TauCeti

variable {d X : Type*} [Fintype d]
  [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
  {p : ℝ≥0∞} {C : ℝ≥0}

omit [CompleteSpace X] [Fintype d] in
private theorem exists_dyadic_step_displacement [Finite d]
    (K : Finset ℤ) (a : ℤ → ℂ) (k₀ : ℤ) (a₀ : ℂ) (s : Finset (d → ℤ)) :
    ∃ b : EuclideanSpace ℝ d, ∀ n ∈ s,
      (fun ξ ↦ a₀ • dyadicFrequencyCubeProjectionSymbol X k₀ ξ +
        ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j ξ)
        =ᶠ[𝓝 (latticePoint n + b)] fun _ ↦
          a₀ • dyadicFrequencyCubeProjectionSymbol X k₀ (latticePoint n) +
            ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j (latticePoint n) := by
  classical
  let := Fintype.ofFinite d
  obtain ⟨b, -, hb⟩ := exists_dyadicFrequencyCube_boundary_displacement
    (s.image latticePoint) (insert k₀ (K ∪ K.image (· + 1))) zero_lt_one
  have hcube (n : d → ℤ) (hn : n ∈ s) (j : ℤ)
      (hj : j ∈ insert k₀ (K ∪ K.image (· + 1))) :
      (fun ξ ↦ dyadicFrequencyCubeProjectionSymbol X j ξ)
        =ᶠ[𝓝 (latticePoint n + b)] fun _ ↦
          dyadicFrequencyCubeProjectionSymbol X j (latticePoint n) := by
    filter_upwards [hb _ (Finset.mem_image_of_mem _ hn) j hj] with ξ hξ
    simp only [dyadicFrequencyCubeProjectionSymbol_apply]
    rw [hξ]
  refine ⟨b, fun n hn ↦ ?_⟩
  have hj := K.eventually_all.mpr fun j hj ↦
    (hcube n hn (j + 1) (Finset.mem_insert_of_mem
      (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hj)))).and
    (hcube n hn j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj)))
  filter_upwards [hcube n hn k₀ (Finset.mem_insert_self _ _), hj] with ξ h₀ hξ
  rw [h₀]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  simp only [dyadicFrequencyShellProjectionSymbol_eq_sub, Pi.sub_apply, (hξ j hj).1,
    (hξ j hj).2]

/-- A Euclidean multiplier bound for any finite linear combination of sharp dyadic shells
and one low-frequency cube holds with the same constant on torus polynomials. Boundary lattice
points keep their half-open memberships. Taking the low coefficient to be zero gives the
homogeneous finite-shell statement. -/
theorem FourierMultiplierBound.eLpNorm_sum_mFourier_smul_dyadicFrequencyShell_le
    {K : Finset ℤ} {a : ℤ → ℂ} {k₀ : ℤ} {a₀ : ℂ}
    (h : FourierMultiplierBound p (fun ξ : EuclideanSpace ℝ d ↦
      a₀ • dyadicFrequencyCubeProjectionSymbol X k₀ ξ +
        ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j ξ) C)
    (hp : 1 ≤ p) (hp_top : p ≠ ∞) (s : Finset (d → ℤ)) (c : (d → ℤ) → X) :
    eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t •
      (a₀ • dyadicFrequencyCubeProjectionSymbol X k₀ (latticePoint n) (c n) +
        ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j (latticePoint n) (c n)))
      p volume ≤ C * eLpNorm (fun t ↦ ∑ n ∈ s, mFourier n t • c n) p volume := by
  obtain ⟨b, hstep⟩ := exists_dyadic_step_displacement (X := X) K a k₀ a₀ s
  have hcont (n : d → ℤ) (hn : n ∈ s) : ContinuousAt (fun ξ ↦
      (a₀ • dyadicFrequencyCubeProjectionSymbol X k₀ ξ +
        ∑ j ∈ K, a j • dyadicFrequencyShellProjectionSymbol X j ξ) (c n))
      (latticePoint n + b) :=
    continuousAt_const.congr
      ((hstep n hn).fun_comp (fun T : X →L[ℂ] X ↦ T (c n))).symm
  have hbound := h.eLpNorm_sum_mFourier_smul_symbol_affine_latticePoint_le hp hp_top
    (ContinuousLinearEquiv.refl ℝ _) b s c
    (fun n hn ↦ (hcont n hn).tendsto_setAverage_ball_norm_sub volume)
  refine le_of_eq_of_le ?_ hbound
  congr 1
  funext t
  apply Finset.sum_congr rfl
  intro n hn
  rw [ContinuousLinearEquiv.refl_apply, (hstep n hn).eq_of_nhds]
  simp only [add_apply, sum_apply, smul_apply]

end TauCeti

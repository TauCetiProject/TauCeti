/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.RandomMatrices.BetaEnsemble.Hermite.Pfaffian
public import TauCeti.Probability.RandomMatrices.GaussianEnsemble.Eigenvalues

/-!
# The eigenvalues of the Gaussian orthogonal ensemble of even size

The eigenvalues of a matrix of the Gaussian orthogonal ensemble of even size `2m` have the Pfaffian
correlation functions `pf [K(yᵢ, yⱼ)]` of the kernel `K = TauCeti.Probability.goeKernel m`. In
particular the expected number of eigenvalues in a window `B` is `∫_B K(x, x)₀₁ dx`, the probability
that no eigenvalue lies in `B` is the Fredholm Pfaffian of `K` on `B`, and the distribution
function of the largest eigenvalue at `t` is the Fredholm Pfaffian of `K` on `(t, ∞)`.

## Main results

* `TauCeti.Probability.lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure`: the correlation
  functions of the GOE eigenvalues.
* `TauCeti.Probability.lintegral_particleCount_orderedEigenvalues_goeMeasure`: the density of the
  GOE eigenvalues.
* `TauCeti.Probability.measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero`: gap
  probabilities.
* `TauCeti.Probability.measureReal_goeMeasure_forall_orderedEigenvalues_le` and
  `ProbabilityTheory.HasLaw.measureReal_iSup_eigenvalues_gaussianEnsemble_one_le`: the
  distribution function of the largest eigenvalue.

## References

* G. W. Anderson, A. Guionnet, O. Zeitouni, *An Introduction to Random Matrices*,
  Cambridge University Press (2010), §3.9.
* C. A. Tracy and H. Widom, *On orthogonal and symplectic matrix ensembles*,
  Comm. Math. Phys. 177 (1996), 727–754.
-/

public section

noncomputable section

open MeasureTheory Matrix ProbabilityTheory Set selfAdjoint
open scoped ENNReal

namespace TauCeti.Probability

variable {m k : ℕ}

/-- **The correlation functions of the GOE eigenvalues are Pfaffians.** For the GOE of size `2m`
with eigenvalues `λ` and every measurable `f ≥ 0`, the expected sum of `f (λ ∘ a)` over the
injective choices `a` of `k` indices is `∫ f(y) pf [K(yᵢ, yⱼ)] dy` for the GOE kernel `K`. -/
theorem lintegral_sum_embedding_comp_orderedEigenvalues_goeMeasure
    {f : (Fin k → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ H, ∑ a : Fin k ↪ Fin (2 * m), f (orderedEigenvalues H ∘ a) ∂goeMeasure (2 * m) =
      ∫⁻ y, f y * ENNReal.ofReal (kernelPfaffian (goeKernel m) y) := by
  let F : (Fin (2 * m) → ℝ) → ℝ≥0∞ := fun x ↦ ∑ a : Fin k ↪ Fin (2 * m), f (x ∘ a)
  have hF : Measurable F := Finset.measurable_fun_sum _ fun a _ ↦ hf.comp (by fun_prop)
  have hFσ (σ : Equiv.Perm (Fin (2 * m))) (x : Fin (2 * m) → ℝ) : F (x ∘ σ) = F x :=
    -- Reindexing by `a ↦ σ ∘ a`: `(x ∘ σ) ∘ a = x ∘ (σ ∘ a)`.
    Fintype.sum_equiv ((Equiv.refl _).embeddingCongr σ) _ _ fun a ↦ congrArg f <| by
      ext i
      simp
  have h := congrArg (fun ν : Measure ℝ≥0∞ ↦ ∫⁻ t, t ∂ν)
    (map_comp_orderedEigenvalues_goeMeasure (n := 2 * m) hF hFσ)
  simp only [lintegral_map measurable_id' hF,
    lintegral_map measurable_id' (hF.comp continuous_orderedEigenvalues.measurable)] at h
  refine h.trans ?_
  rw [(isConsistentDensity_hermiteBetaEnsemble_one m).lintegral_sum_embedding_comp hf, volume_pi]

/-- The number of GOE eigenvalues in a measurable window has the law of the number of particles of
the Hermite ensemble at `β = 1` in it. -/
private theorem map_particleCount_orderedEigenvalues_goeMeasure_eq {n : ℕ} {B : Set ℝ}
    (hB : MeasurableSet B) :
    (goeMeasure n).map (fun H ↦ particleCount (orderedEigenvalues H) B) =
      (hermiteBetaEnsemble 1 n).map fun x ↦ particleCount x B :=
  map_comp_orderedEigenvalues_goeMeasure (measurable_particleCount hB)
    fun σ x ↦ particleCount_comp_equiv σ x B

/-- **The density of the GOE eigenvalues.** For the GOE of size `2m`, the expected number of
eigenvalues in a measurable window `B` is the integral over `B` of the diagonal `K(x, x)₀₁` of the
GOE kernel `K`. -/
theorem lintegral_particleCount_orderedEigenvalues_goeMeasure {B : Set ℝ} (hB : MeasurableSet B) :
    ∫⁻ H, particleCount (orderedEigenvalues H) B ∂goeMeasure (2 * m) =
      ∫⁻ y in B, ENNReal.ofReal (goeKernel m y y 0 1) := by
  have hF : Measurable fun H : selfAdjoint.submodule ℝ (Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) ↦
      particleCount (orderedEigenvalues H) B :=
    (measurable_particleCount hB).comp continuous_orderedEigenvalues.measurable
  have hc : Measurable fun k : ℕ ↦ (k : ℝ≥0∞) := measurable_of_countable _
  rw [← lintegral_particleCount_hermiteBetaEnsemble_one m hB, ← lintegral_map hc hF,
    map_particleCount_orderedEigenvalues_goeMeasure_eq hB,
    lintegral_map hc (measurable_particleCount hB)]

/-- **Gap probabilities of the GOE.** For the GOE of size `2m`, no eigenvalue lies in the measurable
window `B` with probability the Fredholm Pfaffian of the GOE kernel on `B`. -/
theorem measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero {B : Set ℝ}
    (hB : MeasurableSet B) :
    (goeMeasure (2 * m)).real {H | particleCount (orderedEigenvalues H) B = 0} =
      fredholmPfaffian (goeKernel m) (volume.restrict B) := by
  have hF : Measurable fun H : selfAdjoint.submodule ℝ (Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) ↦
      particleCount (orderedEigenvalues H) B :=
    (measurable_particleCount hB).comp continuous_orderedEigenvalues.measurable
  have h := congrArg (fun ν : Measure ℕ ↦ ν.real {0})
    (map_particleCount_orderedEigenvalues_goeMeasure_eq (n := 2 * m) hB)
  simp only [map_measureReal_apply hF (measurableSet_singleton 0),
    map_measureReal_apply (measurable_particleCount hB) (measurableSet_singleton 0)] at h
  rw [← measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero m hB]
  exact h

/-- **The distribution function of the largest GOE eigenvalue.** For the GOE of size `2m`, all
eigenvalues are at most `t` with probability the Fredholm Pfaffian of the GOE kernel on `(t, ∞)`. -/
theorem measureReal_goeMeasure_forall_orderedEigenvalues_le (m : ℕ) (t : ℝ) :
    (goeMeasure (2 * m)).real {H | ∀ i, orderedEigenvalues H i ≤ t} =
      fredholmPfaffian (goeKernel m) (volume.restrict (Ioi t)) := by
  rw [← measureReal_goeMeasure_particleCount_orderedEigenvalues_eq_zero measurableSet_Ioi]
  simp only [particleCount_eq_zero_iff, mem_Ioi, not_lt]

end TauCeti.Probability

namespace ProbabilityTheory.HasLaw

open TauCeti TauCeti.Probability

/-- **The distribution function of the largest GOE eigenvalue, in Gaussian coordinates.** Let `G`
have independent standard Gaussian coordinates, so that `gaussianEnsemble 1 (2 * m) G` is a GOE
matrix of size `2m`, `m ≠ 0`. Its largest eigenvalue is at most `t` with probability the Fredholm
Pfaffian of the GOE kernel on `(t, ∞)`. -/
theorem measureReal_iSup_eigenvalues_gaussianEnsemble_one_le {m : ℕ} [NeZero m] {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} {G : Ω → Fin (2 * m) × Fin (2 * m) → ℝ}
    (hG : HasLaw G (Measure.pi fun _ ↦ gaussianReal 0 1) P) (t : ℝ) :
    P.real {ω | ⨆ i, (isHermitian_gaussianEnsemble 1 (2 * m) (G ω)).eigenvalues i ≤ t} =
      fredholmPfaffian (goeKernel m) (volume.restrict (Ioi t)) := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by have := NeZero.pos m; omega⟩⟩
  have hS : Measurable fun x : Fin (2 * m) → ℝ ↦ ⨆ i, x i := .iSup measurable_pi_apply
  have h := (hasLaw_iSup_eigenvalues_gaussianEnsemble (.inl rfl) hG).measureReal_eq
    (p := fun x ↦ x ≤ t) measurableSet_Iic
  have ht : MeasurableSet {x : ℝ | x ≤ t} := measurableSet_Iic
  rw [betaGasMeasure_quadratic_eq_hermite, Nat.cast_one, map_measureReal_apply hS ht] at h
  rw [h, ← measureReal_hermiteBetaEnsemble_one_particleCount_eq_zero m measurableSet_Ioi]
  congr 1
  ext x
  simp only [mem_preimage, mem_ofPred_eq, particleCount_eq_zero_iff, mem_Ioi, not_lt]
  exact ciSup_le_iff (Finite.bddAbove_range _)

end ProbabilityTheory.HasLaw

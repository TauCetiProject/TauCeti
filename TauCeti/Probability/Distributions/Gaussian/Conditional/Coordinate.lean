/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Distributions.Gaussian.Conditional.Basic
public import TauCeti.Probability.Distributions.Gaussian.Coordinate.Basic

import Mathlib.Probability.HasCondDistrib
import TauCeti.Analysis.InnerProductSpace.PiL2

/-!
# Conditioning a Gaussian law on coordinate space

For a Gaussian vector `x ~ N(μ, S)` on `ι ⊕ ι' → ℝ`, this file reads Tau Ceti's conditioning
of `multivariateGaussian` on `EuclideanSpace ℝ (ι ⊕ ι')` in coordinates: the conditional law of
the `ι`-block given the `ι'`-block is `TauCeti.Probability.gaussianLaw` with the regression mean
`EuclideanSpace.gaussianCondMean` and the Schur complement `Matrix.gaussianCondCov`.

## Main results

* `TauCeti.Probability.condDistrib_gaussianLaw` — the conditional law of a block of a Gaussian
  vector on `ι ⊕ ι' → ℝ` given the complementary block.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory

namespace TauCeti.Probability

variable {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

/-- **Conditioning a Gaussian vector on a block.** For `x ~ N(μ, S)` on the split index set
`ι ⊕ ι'` with `S` positive semidefinite, the conditional law of the `ι`-block given the
`ι'`-block `y` is Gaussian with the regression mean `EuclideanSpace.gaussianCondMean` and the
Schur complement `Matrix.gaussianCondCov`, almost everywhere for the law of the `ι'`-block. -/
theorem condDistrib_gaussianLaw (μ : ι ⊕ ι' → ℝ) {S : Matrix (ι ⊕ ι') (ι ⊕ ι') ℝ}
    (hS : S.PosSemidef) :
    ∀ᵐ y ∂(gaussianLaw μ S).map (fun x ↦ x ∘ Sum.inr),
      condDistrib (fun x ↦ x ∘ Sum.inl) (fun x ↦ x ∘ Sum.inr) (gaussianLaw μ S) y =
        gaussianLaw
          (WithLp.ofLp (EuclideanSpace.gaussianCondMean (WithLp.toLp 2 μ) S (WithLp.toLp 2 y)))
          S.gaussianCondCov := by
  -- Tau Ceti's conditioning of `multivariateGaussian` on `EuclideanSpace ℝ (ι ⊕ ι')`, as a
  -- `HasCondDistrib` statement, is transported to coordinates on both sides.
  have hX : HasLaw (WithLp.toLp 2) (multivariateGaussian (WithLp.toLp 2 μ) S) (gaussianLaw μ S) :=
    ⟨by fun_prop, map_toLp_gaussianLaw _ _⟩
  have hC : HasCondDistrib (fun x ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).1)
      (fun x ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).2)
      (EuclideanSpace.gaussianCondKernel (WithLp.toLp 2 μ) S) (gaussianLaw μ S) :=
    ⟨by fun_prop, (condDistrib_ae_eq_iff_measure_eq_compProd (by fun_prop) (by fun_prop) _).mp
      (condDistrib_multivariateGaussian _ _ hX hS)⟩
  have hC' := (hC.comp_left (WithLp.measurable_ofLp 2 (ι → ℝ))).measurableEquiv_comp_right
    (MeasurableEquiv.toLp 2 (ι' → ℝ)).symm
  have hfst : (WithLp.ofLp ∘ fun x : ι ⊕ ι' → ℝ ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).1)
      = fun x ↦ x ∘ Sum.inl := by
    funext x i
    simp only [Function.comp_apply, EuclideanSpace.sumEquivProd_apply_fst]
  have hsnd : ((MeasurableEquiv.toLp 2 (ι' → ℝ)).symm ∘
      fun x : ι ⊕ ι' → ℝ ↦ (EuclideanSpace.sumEquivProd (WithLp.toLp 2 x)).2)
      = fun x ↦ x ∘ Sum.inr := by
    funext x k
    simp only [Function.comp_apply, MeasurableEquiv.toLp_symm_apply,
      EuclideanSpace.sumEquivProd_apply_snd]
  rw [hfst, hsnd] at hC'
  have hinl : Measurable fun x : ι ⊕ ι' → ℝ ↦ x ∘ Sum.inl :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  have hinr : Measurable fun x : ι ⊕ ι' → ℝ ↦ x ∘ Sum.inr :=
    Measurable.of_eval fun _ ↦ measurable_pi_apply _
  filter_upwards [condDistrib_ae_eq_of_measure_eq_compProd hinr.aemeasurable hinl.aemeasurable
    hC'.map_eq] with y hy
  rw [hy]
  simp [Kernel.map_apply _ (WithLp.measurable_ofLp 2 (ι → ℝ)),
    EuclideanSpace.gaussianCondKernel_apply, gaussianLaw_def]

end TauCeti.Probability

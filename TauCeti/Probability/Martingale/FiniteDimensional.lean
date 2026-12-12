/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Finite-dimensional realizations of finite martingales

A martingale with finitely many times on a finite sample space takes its values in a
finite-dimensional subspace. It remains a martingale when viewed in that subspace.
This allows finite representability to transport finite martingale inequalities, including
randomized inequalities on probability spaces with arbitrary atom masses.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.3, pp. 307–309.
-/

public section

open MeasureTheory

namespace MeasureTheory.Martingale

variable {𝕜 E Ω ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedSpace ℝ E] [IsScalarTower ℝ 𝕜 E] [CompleteSpace E]
  [Finite ι] [Preorder ι] [Finite Ω] [MeasurableSpace Ω]
  {μ : Measure Ω} {ℱ : Filtration ι ‹MeasurableSpace Ω›} {f : ι → Ω → E}

/-- A finite martingale on a finite sample space is a martingale in some finite-dimensional
subspace, with exactly the same values after inclusion. No restriction on atom masses is
needed. -/
theorem exists_finiteDimensional (hf : Martingale f ℱ μ) :
    ∃ (S : Submodule 𝕜 E) (_ : FiniteDimensional 𝕜 S) (g : ι → Ω → S),
      Martingale g ℱ μ ∧ ∀ i ω, (g i ω : E) = f i ω := by
  let S := Submodule.span 𝕜 (Set.range fun z : ι × Ω ↦ f z.1 z.2)
  have hmem (i : ι) (ω : Ω) : f i ω ∈ S := Submodule.subset_span ⟨(i, ω), rfl⟩
  let : FiniteDimensional 𝕜 S :=
    FiniteDimensional.span_of_finite 𝕜 (Set.finite_range _)
  let g : ι → Ω → S := fun i ω ↦ ⟨f i ω, hmem i ω⟩
  have hgm (i : ι) : StronglyMeasurable[ℱ i] (g i) :=
    (Embedding.comp_stronglyMeasurable_iff Topology.IsEmbedding.subtypeVal).1 (hf.stronglyAdapted i)
  have hgi (i : ι) : Integrable (g i) μ :=
    (hf.integrable i).congr' ((hgm i).mono (ℱ.le i)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  refine ⟨S, inferInstance, g, ⟨hgm, ?_⟩, fun _ _ ↦ rfl⟩
  intro i j hij
  have hc := (S.subtypeL.restrictScalars ℝ).comp_condExp_comm (m := ℱ i) (hgi j)
  filter_upwards [hc, hf.condExp_ae_eq hij] with ω hω hω'
  exact Subtype.val_injective (hω.trans hω')

end MeasureTheory.Martingale

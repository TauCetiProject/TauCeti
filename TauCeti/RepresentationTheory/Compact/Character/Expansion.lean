/-
Copyright (c) 2026 Bastiaan J Braams. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bastiaan J Braams
-/
module

public import TauCeti.RepresentationTheory.Compact.Character.Basis

import TauCeti.MeasureTheory.Function.L2Space
import TauCeti.MeasureTheory.Function.Lp.Integral.Basic
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Expansion of class functions in irreducible characters

For a skeleton `models` of the unitary dual of a compact group `G`, the irreducible characters
`χ_i` are a Hilbert basis of the class functions in `L²(G)` (`TauCeti.characterBasis`). This file
states the resulting expansion

`f = Σ_i (∫ f conj χ_i) χ_i`

with the characters as functions on the group, first in `L²(G)` and then for a square-integrable
function `f` that is invariant under each conjugation almost everywhere, with the sum converging
to `f` in the mean. Parseval's formula is `∫ ‖f‖² = Σ_i ‖∫ f conj χ_i‖²`.

## Main results

* `TauCeti.characterBasis_repr_apply`: the coordinates in the basis of characters are the
  integrals `∫ f conj χ_i`.
* `TauCeti.hasSum_integral_mul_conj_character_smul`: the expansion in `L²(G)`.
* `TauCeti.tendsto_eLpNorm_sub_sum_character`: the expansion of a square-integrable function that
  is invariant under each conjugation almost everywhere, as convergence in the mean.
* `TauCeti.hasSum_norm_sq_integral_mul_conj_character`: Parseval's formula.

## References

* G. B. Folland, *A Course in Abstract Harmonic Analysis*, 2nd ed., CRC (2016), §5.2.
-/

public section

open Filter MeasureTheory
open scoped ComplexConjugate InnerProductSpace Topology

namespace TauCeti

variable {𝕜 G ι : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  {models : ι → IrrepModel 𝕜 G}

/-- The coordinate at `i` of a class function `f ∈ L²(G)` in the basis of characters is
`∫ f conj χ_i`. -/
@[simp]
theorem characterBasis_repr_apply (h : IsIrrepSkeleton models)
    (f : classFunctionLp 𝕜 𝕜 2 (haarProb G)) (i : ι) :
    (characterBasis h).repr f i =
      ∫ g, (f : Lp 𝕜 2 (haarProb G)) g *
        conj (ContRepresentation.character (models i).rep (models i).continuous_rep g)
          ∂haarProb G := by
  rw [HilbertBasis.repr_apply_apply, coe_characterBasis, Submodule.coe_inner, coe_characterFamily,
    ContRepresentation.characterLp_def]
  -- `ContinuousMap.toLp` is the class of the continuous function, as `MemLp.toLp` is
  rw [show ContinuousMap.toLp 2 (haarProb G) 𝕜
      (ContRepresentation.character (models i).rep (models i).continuous_rep) =
        ((ContRepresentation.character _ _).memLp (p := 2) (μ := haarProb G) 𝕜).toLp _ from rfl,
    L2.toLp_inner_of_ae_eq _ Filter.EventuallyEq.rfl]
  simp only [RCLike.inner_apply]

/-- The coordinate of a class function in the standard character basis is the integral
against the conjugate character of the chosen representative of `i`. -/
@[simp]
theorem stdCharacterBasis_repr_apply (f : classFunctionLp 𝕜 𝕜 2 (haarProb G))
    (i : IrrepClass 𝕜 G) :
    (stdCharacterBasis 𝕜 G).repr f i =
      ∫ g, (f : Lp 𝕜 2 (haarProb G)) g *
        conj (ContRepresentation.character (IrrepClass.model i).rep
          (IrrepClass.model i).continuous_rep g) ∂haarProb G := by
  rw [HilbertBasis.repr_apply_apply, coe_stdCharacterBasis,
    ← coe_characterBasis (isIrrepSkeleton_model 𝕜 G), ← HilbertBasis.repr_apply_apply,
    characterBasis_repr_apply]

/-- **The expansion of a class function in characters**, in `L²(G)`:
`f = Σ_i (∫ f conj χ_i) χ_i`. -/
theorem hasSum_integral_mul_conj_character_smul (h : IsIrrepSkeleton models)
    {f : Lp 𝕜 2 (haarProb G)} (hf : f ∈ classFunctionLp 𝕜 𝕜 2 (haarProb G)) :
    HasSum (fun i ↦ (∫ g, f g *
      conj (ContRepresentation.character (models i).rep (models i).continuous_rep g)
        ∂haarProb G) • ContRepresentation.characterLp (models i).rep (models i).continuous_rep)
      f := by
  have hs := ((characterBasis h).hasSum_repr ⟨f, hf⟩).mapL
    (classFunctionLp 𝕜 𝕜 2 (haarProb G)).subtypeL
  simpa only [map_smul, characterBasis_repr_apply, coe_characterBasis,
    Submodule.subtypeL_apply, coe_characterFamily] using hs

/-- **The expansion of a class function in characters**, as convergence in the mean. If `f` is
square-integrable on `G` and, for each `u`, `f(u g u⁻¹) = f(g)` for almost every `g`, then the
finite sums of `Σ_i (∫ f conj χ_i) χ_i` converge to `f` in `L²`. -/
theorem tendsto_eLpNorm_sub_sum_character (h : IsIrrepSkeleton models) {f : G → 𝕜}
    (hf : MemLp f 2 (haarProb G))
    (hconj : ∀ u : G, (fun g ↦ f (u * g * u⁻¹)) =ᵐ[haarProb G] f) :
    Tendsto (fun s : Finset ι ↦ eLpNorm (fun g ↦ f g - ∑ i ∈ s,
      (∫ x, f x * conj (ContRepresentation.character (models i).rep (models i).continuous_rep x)
        ∂haarProb G) * ContRepresentation.character (models i).rep (models i).continuous_rep g)
        2 (haarProb G)) atTop (𝓝 0) := by
  have hs := hasSum_integral_mul_conj_character_smul h
    (mem_classFunctionLp_of_ae_eq_of_conj_invariant 𝕜 hf.coeFn_toLp hconj)
  simp only [hf.integral_toLp_mul, ContRepresentation.characterLp_def, ← map_smul] at hs
  refine ((Lp.tendsto_Lp_iff_tendsto_eLpNorm _ f hf).1 hs).congr fun s ↦ ?_
  rw [← map_sum, eLpNorm_sub_comm]
  refine eLpNorm_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := 𝕜) (haarProb G) (∑ i ∈ s,
    (∫ x, f x * conj (ContRepresentation.character (models i).rep (models i).continuous_rep x)
      ∂haarProb G) • ContRepresentation.character (models i).rep (models i).continuous_rep)]
    with g hg
  rw [Pi.sub_apply, hg]
  simp

/-- **Parseval's formula for class functions**: `∫ ‖f‖² = Σ_i ‖∫ f conj χ_i‖²` for a
square-integrable `f` on `G` that is invariant under each conjugation almost everywhere. -/
theorem hasSum_norm_sq_integral_mul_conj_character (h : IsIrrepSkeleton models) {f : G → 𝕜}
    (hf : MemLp f 2 (haarProb G))
    (hconj : ∀ u : G, (fun g ↦ f (u * g * u⁻¹)) =ᵐ[haarProb G] f) :
    HasSum (fun i ↦ ‖∫ g, f g *
      conj (ContRepresentation.character (models i).rep (models i).continuous_rep g)
        ∂haarProb G‖ ^ 2) (∫ g, ‖f g‖ ^ 2 ∂haarProb G) := by
  have hs := (characterBasis h).hasSum_norm_inner_sq
    ⟨_, mem_classFunctionLp_of_ae_eq_of_conj_invariant 𝕜 hf.coeFn_toLp hconj⟩
  simpa only [← HilbertBasis.repr_apply_apply, characterBasis_repr_apply, hf.integral_toLp_mul,
    ← Submodule.norm_coe, hf.norm_toLp_sq] using hs

end TauCeti

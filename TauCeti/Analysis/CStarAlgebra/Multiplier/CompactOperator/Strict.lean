/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Multiplier.CompactOperator.Basic
public import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Topology
public import TauCeti.Analysis.InnerProductSpace.StrongStarTopology
import TauCeti.Analysis.CStarAlgebra.Multiplier.Strict.Extension
import TauCeti.Analysis.Normed.Operator.Compact.HilbertAdjoint
import TauCeti.Analysis.Normed.Operator.Compact.StrongConvergence

/-!
# The strict topology on the multiplier algebra of the compact operators

Let `H` be a complex Hilbert space. Through
`TauCeti.compactOperatorIdeal.multiplierStarAlgEquiv H :
𝓜(ℂ, compactOperatorIdeal ℂ H) ≃⋆ₐ[ℂ] (H →L[ℂ] H)`, every multiplier of the compact operators is a
bounded operator on `H`. On norm-bounded sets the strict topology of
`𝓜ₛ(ℂ, compactOperatorIdeal ℂ H)` is the strong-star topology:

* the strict topology is finer than the strong-star topology
  (`continuous_ofCLM_multiplierStarAlgEquiv`);
* an eventually norm-bounded net of multipliers converges strictly exactly when its operators
  converge strong-star (`tendsto_strict_iff_tendsto_ofCLM`);
* on a norm-bounded set of multipliers the two topologies agree
  (`isEmbedding_domRestrict_ofCLM_multiplierStarAlgEquiv`).

## References

* Bruce Blackadar, *Operator Algebras: Theory of C\*-Algebras and von Neumann Algebras*,
  II.7.3.12.
-/

public section

open Filter Topology
open scoped MultiplierAlgebra

namespace TauCeti.compactOperatorIdeal

open ContinuousLinearMapStrongStar (ofCLM)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **The strict topology is finer than the strong-star topology.** The operator of a multiplier of
`K(H)` depends continuously on the multiplier, from the strict to the strong-star topology. -/
@[fun_prop]
theorem continuous_ofCLM_multiplierStarAlgEquiv :
    Continuous fun m : 𝓜ₛ(ℂ, compactOperatorIdeal ℂ H) =>
      ofCLM (multiplierStarAlgEquiv H m.toDoubleCentralizer) := by
  simp only [multiplierStarAlgEquiv_apply]
  refine ContinuousLinearMapStrongStar.continuous_of_continuous_apply
    (NonUnitalStarAlgHom.continuous_strict_multiplierExtension_apply isNondegenerate_starAlgHom) ?_
  simpa only [ContinuousLinearMap.star_eq_adjoint] using
    NonUnitalStarAlgHom.continuous_strict_star_multiplierExtension_apply
      (isNondegenerate_starAlgHom (H := H))

variable {ι : Type*} {l : Filter ι} {m : ι → 𝓜ₛ(ℂ, compactOperatorIdeal ℂ H)}
  {m₀ : 𝓜ₛ(ℂ, compactOperatorIdeal ℂ H)}

/-- **The strict topology on bounded sets of `B(H)`.** An eventually norm-bounded net of multipliers
of `K(H)` converges strictly exactly when its operators converge in the strong-star topology. -/
theorem tendsto_strict_iff_tendsto_ofCLM
    (hb : ∃ C, ∀ᶠ i in l, ‖(m i).toDoubleCentralizer‖ ≤ C) :
    Tendsto m l (𝓝 m₀) ↔
      Tendsto (fun i => ofCLM (multiplierStarAlgEquiv H (m i).toDoubleCentralizer)) l
        (𝓝 (ofCLM (multiplierStarAlgEquiv H m₀.toDoubleCentralizer))) := by
  refine ⟨fun h => (continuous_ofCLM_multiplierStarAlgEquiv.tendsto m₀).comp h, fun h => ?_⟩
  obtain ⟨h₁, h₂⟩ := ContinuousLinearMapStrongStar.tendsto_iff_forall_tendsto.1 h
  obtain ⟨C, hC⟩ := hb
  have hC' : ∀ᶠ i in l, ‖multiplierStarAlgEquiv H (m i).toDoubleCentralizer‖ ≤ C :=
    hC.mono fun i hi => (StarAlgEquiv.norm_map _ _).trans_le hi
  refine DoubleCentralizerStrict.tendsto_iff_forall_tendsto.2 ⟨fun K => ?_, fun K => ?_⟩
  · rw [tendsto_subtype_rng]
    simp only [← multiplierStarAlgEquiv_mul_coe]
    exact ContinuousLinearMap.tendsto_comp_of_isCompactOperator hC' h₁
      (mem_compactOperatorIdeal.1 K.property)
  · -- Take adjoints: `K * T` is the adjoint of `star T * star K`.
    rw [tendsto_subtype_rng]
    simp only [← coe_mul_multiplierStarAlgEquiv]
    have hstar := (ContinuousLinearMap.tendsto_comp_of_isCompactOperator
      (hC'.mono fun i hi => (ContinuousLinearMap.adjoint.norm_map _).trans_le hi) h₂
      (mem_compactOperatorIdeal.1 K.property).star).star
    simpa only [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, star_mul,
      star_star] using hstar

/-- **The strict topology on bounded sets is the strong-star topology.** On a norm-bounded set of
multipliers of `K(H)`, the strict topology is the subspace topology of the strong-star topology on
`B(H)`. -/
theorem isEmbedding_domRestrict_ofCLM_multiplierStarAlgEquiv
    {s : Set 𝓜ₛ(ℂ, compactOperatorIdeal ℂ H)}
    (hs : Bornology.IsBounded (DoubleCentralizerStrict.toDoubleCentralizer '' s)) :
    IsEmbedding (s.domRestrict fun m : 𝓜ₛ(ℂ, compactOperatorIdeal ℂ H) =>
      ofCLM (multiplierStarAlgEquiv H m.toDoubleCentralizer)) := by
  obtain ⟨C, hC⟩ := hs.exists_norm_le
  have hinj : Function.Injective fun m : 𝓜ₛ(ℂ, compactOperatorIdeal ℂ H) =>
      ofCLM (multiplierStarAlgEquiv H m.toDoubleCentralizer) :=
    ContinuousLinearMapStrongStar.ofCLM_injective.comp <|
      (multiplierStarAlgEquiv H).injective.comp
        DoubleCentralizerStrict.toDoubleCentralizer_injective
  refine ⟨isInducing_iff_nhds.2 fun m => le_antisymm ?_ ?_, hinj.comp Subtype.val_injective⟩
  · exact ((continuous_ofCLM_multiplierStarAlgEquiv.comp
      (continuous_subtypeVal (p := (· ∈ s)))).tendsto m).le_comap
  · rw [nhds_subtype (s := s), ← tendsto_iff_comap]
    exact (tendsto_strict_iff_tendsto_ofCLM
      ⟨C, .of_forall fun n : s => hC _ (Set.mem_image_of_mem _ n.property)⟩).2 tendsto_comap

end TauCeti.compactOperatorIdeal

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.HermitianBundle.Degree.Det.Basic
public import TauCeti.NumberTheory.NumberField.HermitianBundle.Submodule

import TauCeti.NumberTheory.NumberField.HermitianBundle.ExteriorPower.Map
import TauCeti.RingTheory.PicardGroup.Contraction

/-!
# The degree along an injective map

Let `f : Ē → F` be an injective `𝓞 K`-linear map of hermitian vector bundles of the same rank `r`
over `Spec 𝓞 K`, and let `C σ` be a bound of the operator norm of `f` at each complex embedding `σ`.
Then `deg^(Ē) ≤ deg^(F) + r · Σ_σ log C σ`. In particular the degree does not decrease along an
injective map of norm at most one between bundles of the same rank, for example along the inclusion
of a submodule in a larger submodule of the same rank. This is the step from which the
supermodularity of the degree on submodules follows.

For the proof, `⋀ʳ f` maps a nonzero section `x₁ ∧ ⋯ ∧ x_r` of `det Ē` to the nonzero section
`f x₁ ∧ ⋯ ∧ f x_r` of `det F`, whose norm at `σ` is at most `(C σ)ʳ` times the norm of
`x₁ ∧ ⋯ ∧ x_r`, and the index of the first section is at most the index of the second.

## Main results

* `TauCeti.HermitianBundle.degree_le_degree_add_of_injective`:
  `deg^(Ē) ≤ deg^(F) + r · Σ_σ log C σ`.
* `TauCeti.HermitianBundle.degree_le_degree_of_injective`: `deg^(Ē) ≤ deg^(F)` when `f` has norm at
  most one at every `σ`.
* `TauCeti.HermitianBundle.degree_ofSubmodule_le_of_le`: `deg^(F) ≤ deg^(G)` for submodules `F ≤ G`
  of `Ē` of the same rank.
* `TauCeti.HermitianBundle.degree_ofSubmodule_submoduleOf`: the degree of `G ⊓ F` as a sub-bundle of
  the sub-bundle on `F`.

## References

* J.-B. Bost, *Périodes et isogénies des variétés abéliennes sur les corps de nombres*,
  Séminaire Bourbaki 795, Appendice A.3.
* É. Gaudron, *Pentes des fibrés vectoriels adéliques sur un corps global*, Rend. Sem. Mat. Univ.
  Padova 119 (2008), Lemme 6.3, p. 78.
-/

public section

open scoped TensorProduct
open NumberField NumberField.ComplexEmbedding

namespace TauCeti

namespace HermitianBundle

universe u v w

variable {K : Type u} [Field K] [NumberField K]

/-- **The degree along an injective map**: if `f : Ē → F` is an injective map of hermitian vector
bundles of the same rank, and `‖f_σ u‖_σ ≤ C σ * ‖u‖_σ` on the complex fibre at every `σ`, then
`deg^(Ē) ≤ deg^(F) + rank Ē · Σ_σ log C σ`. -/
theorem degree_le_degree_add_of_injective (Ē : HermitianBundle.{u, v} K)
    {F : HermitianBundle.{u, w} K} (f : Ē →ₗ[𝓞 K] F) (hf : Function.Injective f)
    (hr : Ē.rank = F.rank) {C : (K →+* ℂ) → ℝ}
    (hC : ∀ σ u, F.metric.norm σ (f.baseChange (Codomain σ) u) ≤ C σ * Ē.metric.norm σ u) :
    Ē.degree ≤ F.degree + Ē.rank * ∑ σ, Real.log (C σ) := by
  have hE : Module.Invertible (𝓞 K) (⋀[𝓞 K]^Ē.rank Ē) := Ē.instInvertibleDet
  have hF : Module.Invertible (𝓞 K) (⋀[𝓞 K]^Ē.rank F) := hr ▸ F.instInvertibleDet
  -- A nonzero decomposable vector of the determinant line.
  obtain ⟨x, hx⟩ : ∃ x : Fin Ē.rank → Ē, exteriorPower.ιMulti (𝓞 K) Ē.rank x ≠ 0 := by
    by_contra! h
    have := Module.Invertible.nontrivial (𝓞 K) (⋀[𝓞 K]^Ē.rank Ē)
    refine bot_ne_top ((Submodule.span_eq_bot.2 ?_).symm.trans
      (exteriorPower.ιMulti_span (𝓞 K) Ē.rank Ē))
    rintro _ ⟨x, rfl⟩
    exact h x
  have hinj : Function.Injective (exteriorPower.map Ē.rank f) :=
    TauCeti.exteriorPower.map_injective_of_isDomain hf _
  have hfx := (map_ne_zero_iff _ hinj).2 hx
  have : Finite (⋀[𝓞 K]^Ē.rank F ⧸ LinearMap.range (exteriorPower.map Ē.rank f)) := by
    have := Module.finite_quotient_span_singleton_of_finrank_eq_one (F := K)
      (Module.Invertible.finrank_eq_one K (K ⊗[𝓞 K] ⋀[𝓞 K]^Ē.rank F)) hfx
    have hle : Submodule.span (𝓞 K)
        {exteriorPower.map Ē.rank f (exteriorPower.ιMulti (𝓞 K) Ē.rank x)} ≤
          LinearMap.range (exteriorPower.map Ē.rank f) :=
      (Submodule.span_singleton_le_iff_mem _ _).2 (LinearMap.mem_range_self _ _)
    exact Finite.of_surjective _ (Submodule.factor_surjective hle)
  have hdegE : Ē.degree = (Ē.metric.exteriorPower Ē.rank).lineDegree :=
    Ē.degree_eq_lineDegree_of_isometryEquiv (.refl _)
  have hdegF : F.degree = (F.metric.exteriorPower Ē.rank).lineDegree :=
    F.degree_eq_lineDegree_of_isometryEquiv (F.metric.isometryEquivExteriorPowerOfEq hr.symm)
  rw [hdegE, hdegF,
    HermitianMetric.lineDegree_eq_sectionDegree_of_invertible _ hx,
    HermitianMetric.lineDegree_eq_sectionDegree_of_invertible _ hfx, Finset.mul_sum]
  simp only [← Real.log_pow]
  refine HermitianMetric.sectionDegree_le_sectionDegree_map_add _ _ hinj hx fun σ ↦ ?_
  rw [exteriorPower.map_apply_ιMulti]
  exact Ē.metric.norm_exteriorPower_tmul_ιMulti_comp_le f (hC σ) x

/-- The degree does not decrease along an injective map, of norm at most one at every complex
embedding, between hermitian vector bundles of the same rank. -/
theorem degree_le_degree_of_injective (Ē : HermitianBundle.{u, v} K)
    {F : HermitianBundle.{u, w} K} (f : Ē →ₗ[𝓞 K] F) (hf : Function.Injective f)
    (hr : Ē.rank = F.rank)
    (hC : ∀ σ u, F.metric.norm σ (f.baseChange (Codomain σ) u) ≤ Ē.metric.norm σ u) :
    Ē.degree ≤ F.degree := by
  simpa using degree_le_degree_add_of_injective Ē f hf hr (C := 1) (by simpa using hC)

variable (Ē : HermitianBundle.{u, v} K)

/-- For submodules `F ≤ G` of the same rank of a hermitian vector bundle, `deg^(F) ≤ deg^(G)`. -/
theorem degree_ofSubmodule_le_of_le {F G : Submodule (𝓞 K) Ē} (hFG : F ≤ G)
    (hr : (Ē.ofSubmodule F).rank = (Ē.ofSubmodule G).rank) :
    (Ē.ofSubmodule F).degree ≤ (Ē.ofSubmodule G).degree :=
  degree_le_degree_of_injective (Ē.ofSubmodule F) (F := Ē.ofSubmodule G)
    (Submodule.inclusion hFG) (Submodule.inclusion_injective hFG) hr
    fun σ u ↦ (Ē.norm_ofSubmodule_baseChange_inclusion hFG σ u).le

/-- For submodules `F` and `G` of `Ē`, the submodule `G ⊓ F` has the same degree as a sub-bundle of
the sub-bundle on `F` and as a sub-bundle of `Ē`. -/
@[simp]
theorem degree_ofSubmodule_submoduleOf (F G : Submodule (𝓞 K) Ē) :
    ((Ē.ofSubmodule F).ofSubmodule (G.submoduleOf F)).degree =
      (Ē.ofSubmodule (G ⊓ F)).degree := by
  rw [(Ē.isometryEquivOfSubmoduleMap F (G.submoduleOf F)).degree_eq,
    Submodule.map_subtype_submoduleOf]

end HermitianBundle

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Group.Constructions
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Convex.Mul
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Projection
import TauCeti.LinearAlgebra.Prod

/-!
# Round balls and linear maps on a product of normed spaces

The norm of a product `E × F` of seminormed groups is the maximum of the coordinate norms, whose
balls are boxes. Coordinates `z = (q, p)` of `ℂⁿ = ℝⁿ × ℝⁿ`, as in symplectic normal forms, call
instead for the round balls `‖q‖² + ‖p‖² < r²`. This file records that these sets are convex, so
in particular preconnected. That they form a basis of neighbourhoods of the origin is
`TauCeti.exists_setOf_norm_fst_sq_add_norm_snd_sq_lt_subset` in
`TauCeti.Analysis.Normed.Group.Prod`, as it needs no module structure.

A continuous linear map `A : 𝕜 × E → C` onto a finite-dimensional space, injective on `𝕜 × W₀`,
does not vanish on the direction `(1, 0)`. A continuous linear form `ℓ` normalizing `A (1, 0)`
eliminates the first coordinate, and a continuous projection `Q` onto a complement of the line of
`A (1, 0)` then leaves an onto map `E → C'` whose kernel meets `W₀` only in `0`. This is the linear
algebra of solving `ℓ ∘ H = 0` for a scalar parameter and cutting the solutions by `Q ∘ H = 0`.

## Main results

* `TauCeti.convex_setOf_norm_fst_sq_add_norm_snd_sq_lt`: the set `‖z.1‖² + ‖z.2‖² < c` is
  convex.
* `ContinuousLinearMap.exists_range_comp_prod_eq_top_and_disjoint_ker`: the normalizing form and
  the projection eliminating the first coordinate of an onto map `𝕜 × E → C`.
-/

public section

namespace TauCeti

open Set

/-- The round ball `‖z.1‖² + ‖z.2‖² < c` of a product of real normed spaces is convex. -/
theorem convex_setOf_norm_fst_sq_add_norm_snd_sq_lt {E F : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] [SeminormedAddCommGroup F] [NormedSpace ℝ F] (c : ℝ) :
    Convex ℝ {z : E × F | ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2 < c} := by
  have hE : ConvexOn ℝ univ fun x : E ↦ ‖x‖ ^ 2 :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  have hF : ConvexOn ℝ univ fun x : F ↦ ‖x‖ ^ 2 :=
    (convexOn_norm convex_univ).pow (fun _ _ ↦ norm_nonneg _) 2
  simpa using ((hE.comp_linearMap (LinearMap.fst ℝ E F)).add
    (hF.comp_linearMap (LinearMap.snd ℝ E F))).convex_lt c

end TauCeti

namespace ContinuousLinearMap

/-- **Projecting away the first coordinate.** Let `A : 𝕜 × E → C` be onto, and injective on
`𝕜 × W₀`. Normalize the direction `A (1, 0)` by a linear form `ℓ`, project it away by a map `Q`
onto a complement `C'` of its line, and let `D v = -ℓ (A (0, v))`, the derivative of the first
coordinate along the zero set of `ℓ ∘ A`. Then `v ↦ Q (A (D v, v))` is onto `C'`, so its kernel
has dimension `dim E + 1 - dim C`, and its kernel meets `W₀` only in `0`; moreover `Q` and `ℓ`
vanish together only at `0`. -/
theorem exists_range_comp_prod_eq_top_and_disjoint_ker {𝕜 E C : Type*}
    [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    [FiniteDimensional 𝕜 E] [NormedAddCommGroup C] [NormedSpace 𝕜 C] [FiniteDimensional 𝕜 C]
    (A : 𝕜 × E →L[𝕜] C) (hA : Function.Surjective A)
    {W₀ : Submodule 𝕜 E} (hinj : ∀ v ∈ (⊤ : Submodule 𝕜 𝕜).prod W₀, A v = 0 → v = 0) :
    ∃ (ℓ : C →L[𝕜] 𝕜) (C' : Submodule 𝕜 C) (Q : C →L[𝕜] C'), ℓ (A (1, 0)) = 1 ∧
      (∀ c, Q c = 0 → ℓ c = 0 → c = 0) ∧
      (Q ∘L A ∘L (-(ℓ ∘L A ∘L .inr 𝕜 𝕜 E)).prod (.id 𝕜 E)).range = ⊤ ∧
      Disjoint (Q ∘L A ∘L (-(ℓ ∘L A ∘L .inr 𝕜 𝕜 E)).prod (.id 𝕜 E)).ker W₀ ∧
      Module.finrank 𝕜 (Q ∘L A ∘L (-(ℓ ∘L A ∘L .inr 𝕜 𝕜 E)).prod (.id 𝕜 E)).ker +
        Module.finrank 𝕜 C = Module.finrank 𝕜 E + 1 := by
  have hv₀ : A (1, 0) ≠ 0 := fun h0 ↦ by
    simpa using hinj (1, 0) (Submodule.mem_prod.2 ⟨trivial, zero_mem _⟩) h0
  -- On the finite-dimensional `C` every linear form is continuous.
  obtain ⟨ℓ₀, hℓ₀⟩ := Module.Projective.exists_dual_eq_one 𝕜 hv₀
  set ℓ : C →L[𝕜] 𝕜 := LinearMap.toContinuousLinearMap ℓ₀
  have hℓ : ℓ (A (1, 0)) = 1 := hℓ₀
  obtain ⟨C', hC'⟩ := (𝕜 ∙ A (1, 0)).exists_isCompl
  set Q : C →ₗ[𝕜] C' := C'.projectionOnto (𝕜 ∙ A (1, 0)) hC'.symm
  have hQker : LinearMap.ker Q = 𝕜 ∙ A (1, 0) := Submodule.ker_projectionOnto hC'.symm
  set B : E →L[𝕜] C := A ∘L (-(ℓ ∘L A ∘L .inr 𝕜 𝕜 E)).prod (.id 𝕜 E)
  obtain ⟨hrange, hdisj⟩ := LinearMap.range_comp_eq_top_and_disjoint_ker (A : 𝕜 × E →ₗ[𝕜] C) hA
    hinj (ℓ : C →ₗ[𝕜] 𝕜) hℓ Q (Submodule.projectionOnto_surjective hC'.symm) hQker
    (B : E →ₗ[𝕜] C) fun v ↦ by simp [B]
  -- The composite of the statement, bundled as a continuous linear map, has the range and kernel
  -- of the linear map `Q ∘ₗ B`.
  have hrange' :
      (Q.toContinuousLinearMap ∘L B).range = LinearMap.range (Q ∘ₗ (B : E →ₗ[𝕜] C)) := by
    ext; simp
  have hker : (Q.toContinuousLinearMap ∘L B).ker = LinearMap.ker (Q ∘ₗ (B : E →ₗ[𝕜] C)) := by
    ext; simp
  refine ⟨ℓ, C', Q.toContinuousLinearMap, hℓ, fun c hQc hℓc ↦ ?_, hrange' ▸ hrange,
    hker ▸ hdisj, ?_⟩
  · obtain ⟨t, rfl⟩ := Submodule.mem_span_singleton.1 (hQker ▸ LinearMap.mem_ker.2 hQc)
    simp_all
  · have h := Submodule.finrank_add_eq_of_isCompl hC'
    rw [finrank_span_singleton hv₀] at h
    have h₁ := LinearMap.finrank_range_add_finrank_ker (Q ∘ₗ (B : E →ₗ[𝕜] C))
    rw [hrange, finrank_top] at h₁
    rw [hker]
    omega

end ContinuousLinearMap

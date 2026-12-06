/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.ComplexPairing
import Mathlib.Analysis.LocallyConvex.Barrelled
import TauCeti.Analysis.Distribution.TestFunction.Frechet

/-!
# Pointwise bounded sets of distributions

The space `𝓓^{n}_{K}(E, ℂ)` of complex `C^n` functions supported in a compact set `K` is a Fréchet
space, hence barrelled (`ContDiffMapSupportedIn.instBaireSpace`), so the Banach–Steinhaus theorem
applies to the restrictions of distributions to it. For a set `B` of complex distributions which
is bounded at every real test function, the complex-linear extensions `T.complexPairing`,
`T ∈ B`, are therefore dominated on the complex test functions supported in `K` by a single
continuous seminorm
(`Distribution.exists_continuous_seminorm_forall_norm_complexPairing_le_of_bddAbove`). The
corresponding uniform finite order of `B` on real test functions is
`Distribution.exists_forall_norm_apply_le_of_bddAbove`, in `TauCeti.Analysis.Distribution.Order`.

A set of distributions which is bounded for a topology finer than pointwise convergence, such as
the topology of `𝓓'(Ω)` or Hörmander's normal topology on distributions with a prescribed wave
front set, is bounded at every test function. These estimates make the continuity estimates of
operations on distributions uniform over such bounded sets.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 2.1.8.
* F. Trèves, *Topological Vector Spaces, Distributions and Kernels*, Academic Press, 1967,
  Chapter 33 (the Banach–Steinhaus theorem in barrelled spaces).
-/

public section

open Set TopologicalSpace TestFunction
open scoped Distributions ContDiff

namespace Distribution

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E} {n : ℕ∞}

/-- **The complex-linear extensions of a pointwise bounded set of distributions are
equicontinuous** (Banach–Steinhaus). Let `B` be a set of complex distributions whose values at
every real test function are bounded. For a compact `K ⊆ Ω` there is one continuous seminorm `q`
on the complex test functions supported in `K` with `‖T φ‖ ≤ q φ` for every `T ∈ B`, where `T`
acts on complex test functions through `Distribution.complexPairing`. -/
theorem exists_continuous_seminorm_forall_norm_complexPairing_le_of_bddAbove
    {B : Set 𝓓'^{n}(Ω, ℂ)}
    (hB : ∀ φ : 𝓓^{n}(Ω, ℝ), BddAbove ((fun T : 𝓓'^{n}(Ω, ℂ) ↦ ‖T φ‖) '' B))
    {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ q : Seminorm ℂ 𝓓^{n}_{K}(E, ℂ), Continuous q ∧
      ∀ T ∈ B, ∀ φ : 𝓓^{n}_{K}(E, ℂ), ‖T.complexPairing (ofSupportedIn hK φ)‖ ≤ q φ := by
  let Λ (T : B) : 𝓓^{n}_{K}(E, ℂ) →L[ℂ] ℂ :=
    (T : 𝓓'^{n}(Ω, ℂ)).complexPairing ∘L ofSupportedInCLM ℂ hK
  -- Banach–Steinhaus on the Fréchet space of complex test functions supported in `K`.
  have hΛ : UniformEquicontinuous ((↑) ∘ Λ) :=
    (norm_withSeminorms ℂ ℂ).banach_steinhaus fun _ φ ↦ by
      -- The complex-linear extension is `T (Re φ) + i T (Im φ)`.
      obtain ⟨R₁, hR₁⟩ := hB (postcompCLM (𝕜 := ℝ) Complex.reCLM (ofSupportedIn hK φ))
      obtain ⟨R₂, hR₂⟩ := hB (postcompCLM (𝕜 := ℝ) Complex.imCLM (ofSupportedIn hK φ))
      refine ⟨R₁ + R₂, ?_⟩
      rintro _ ⟨T, rfl⟩
      have h₁ := hR₁ ⟨T, T.property, rfl⟩
      have h₂ := hR₂ ⟨T, T.property, rfl⟩
      calc normSeminorm ℂ ℂ (Λ T φ) =
          ‖(T : 𝓓'^{n}(Ω, ℂ)) (postcompCLM (𝕜 := ℝ) Complex.reCLM (ofSupportedIn hK φ)) +
            Complex.I *
              (T : 𝓓'^{n}(Ω, ℂ)) (postcompCLM (𝕜 := ℝ) Complex.imCLM (ofSupportedIn hK φ))‖ := by
            simp [Λ, complexPairing_apply]
        _ ≤ R₁ + R₂ := by
          refine (norm_add_le _ _).trans (add_le_add h₁ ?_)
          simpa using h₂
  obtain ⟨q, hq, hΛq⟩ :=
    ((norm_withSeminorms ℂ ℂ).uniformEquicontinuous_iff_exists_continuous_seminorm
      fun T ↦ (Λ T).toLinearMap).1 hΛ 0
  exact ⟨q, hq, fun T hT φ ↦ by simpa [Λ] using hΛq ⟨T, hT⟩ φ⟩

end Distribution

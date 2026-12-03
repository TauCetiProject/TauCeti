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

The space `𝓓^{n}_{K}(E, ℝ)` of `C^n` functions supported in a compact set `K` is a Fréchet space,
hence barrelled (`ContDiffMapSupportedIn.instBaireSpace`), so the Banach–Steinhaus theorem applies
to the restrictions of distributions to it. A set `B` of distributions which is bounded at every
test function is therefore equicontinuous on each `𝓓^{n}_{K}(E, ℝ)`:

* it has a *uniform* finite order on each compact set `K ⊆ Ω`: one order `N` and one constant `C`
  such that `‖T φ‖ ≤ C * M` for every `T ∈ B` and every test function `φ` supported in `K` whose
  derivatives of order at most `N` are bounded by `M`
  (`Distribution.exists_forall_norm_apply_le_of_bddAbove`);
* for complex-valued distributions, the complex-linear extensions `T.complexPairing`, `T ∈ B`, are
  dominated on the complex test functions supported in `K` by a single continuous seminorm
  (`Distribution.exists_continuous_seminorm_forall_norm_complexPairing_le_of_bddAbove`).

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

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- **Uniform finite order of a pointwise bounded set of distributions** (Banach–Steinhaus). Let
`B` be a set of distributions of order at most `n` whose values at every test function are
bounded. For a compact `K ⊆ Ω` there are an order `N ≤ n` and a constant `C` such that
`‖T φ‖ ≤ C * M` for every `T ∈ B` and every test function `φ` supported in `K` whose derivatives
of order at most `N` are all bounded by `M`. -/
theorem exists_forall_norm_apply_le_of_bddAbove {B : Set 𝓓'^{n}(Ω, F)}
    (hB : ∀ φ : 𝓓^{n}(Ω, ℝ), BddAbove ((fun T : 𝓓'^{n}(Ω, F) ↦ ‖T φ‖) '' B))
    {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ (N : ℕ) (C : ℝ), (N : ℕ∞) ≤ n ∧ 0 ≤ C ∧ ∀ T ∈ B, ∀ φ : 𝓓^{n}(Ω, ℝ), tsupport φ ⊆ K →
      ∀ M, 0 ≤ M → (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) → ‖T φ‖ ≤ C * M := by
  let T' (T : B) : 𝓓^{n}_{K}(E, ℝ) →L[ℝ] F :=
    ((T : 𝓓'^{n}(Ω, F)) : 𝓓^{n}(Ω, ℝ) →L[ℝ] F).comp (ofSupportedInCLM ℝ hK)
  -- Banach–Steinhaus: the distributions in `B` are equicontinuous on `𝓓^{n}_{K}(E, ℝ)`.
  have hT : UniformEquicontinuous ((↑) ∘ T') :=
    (norm_withSeminorms ℝ F).banach_steinhaus fun _ φ ↦ by
      obtain ⟨R, hR⟩ := hB (ofSupportedIn hK φ)
      exact ⟨R, by rintro _ ⟨T, rfl⟩; exact hR ⟨T, T.property, rfl⟩⟩
  obtain ⟨q, hq, hTq⟩ :=
    ((norm_withSeminorms ℝ F).uniformEquicontinuous_iff_exists_continuous_seminorm
      fun T ↦ (T' T).toLinearMap).1 hT 0
  obtain ⟨s, C, -, hC⟩ :=
    Seminorm.bound_of_continuous (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ n K) q hq
  -- Only the seminorms of order at most `n` are nonzero, so the orders above `n` can be dropped.
  let s' := s.filter fun i : ℕ ↦ (i : ℕ∞) ≤ n
  refine ⟨s'.sup id, C, ?_, C.property, fun T hT φ hφ M hM hφM ↦ ?_⟩
  · exact Finset.sup_induction (p := fun k : ℕ ↦ (k : ℕ∞) ≤ n) (by simp)
      (fun a ha b hb ↦ by rw [Nat.mono_cast.map_max]; exact max_le ha hb)
      fun i hi ↦ (Finset.mem_filter.1 hi).2
  let ψ : 𝓓^{n}_{K}(E, ℝ) := .of_support_subset φ.contDiff ((subset_tsupport _).trans hφ)
  have hψ : ofSupportedInCLM ℝ hK ψ = φ := by
    ext y
    simp [ψ]
  -- `T' T ψ` is `T (ofSupportedInCLM ℝ hK ψ)` by the definitions of `T'` and of composition; the
  -- distribution `T` is used as a continuous linear map through the type synonym `→L_c[ℝ]`, so
  -- `ContinuousLinearMap.comp_apply` does not fire syntactically and the step is closed by `rfl`.
  calc ‖T φ‖ = ‖T' ⟨T, hT⟩ ψ‖ := by rw [← hψ]; rfl
    _ ≤ q ψ := by simpa using hTq ⟨T, hT⟩ ψ
    _ ≤ (C • s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ n K)) ψ := hC ψ
    _ ≤ C * M := by
      rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      gcongr
      refine Seminorm.finset_sup_apply_le hM fun i hi ↦ ?_
      rw [ContDiffMapSupportedIn.seminorm_le_iff ℝ hM]
      exact fun hin x _ ↦ hφM i (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hi, hin⟩)) x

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

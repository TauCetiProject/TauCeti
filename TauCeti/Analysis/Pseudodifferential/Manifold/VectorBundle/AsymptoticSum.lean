/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.Analysis.Pseudodifferential.Manifold.VectorBundle.PatchedQuantization

/-!
# Asymptotic summation of pseudodifferential operators between vector bundles

Let `M` be a σ-compact manifold modelled on `ℝⁿ`, for instance a compact one, and let `E`, `F` be
smooth complex vector bundles over `M` with finite-dimensional model fibres. If
`Pₖ : Γ(E) → Γ(F)` are classical pseudodifferential operators of orders `m - k`
(`TauCeti.sectionClassicalPseudodifferentialOperators`), they have an **asymptotic sum**: a
classical pseudodifferential operator `Q` of order `m` such that for every `N` the remainder
`Q - ∑_{k < N} Pₖ` has order `m - N`
(`TauCeti.exists_forall_sub_sum_mem_sectionClassicalPseudodifferentialOperators`). It is unique
modulo operators of order `-∞`, that is, of every order `m - N`
(`TauCeti.forall_sub_sum_mem_sectionClassicalPseudodifferentialOperators_iff`).

The main application is the **Neumann series** on a bundle: if `R : Γ(E) → Γ(E)` has order `-1`,
then `1 - R` is invertible modulo operators of order `-∞` on both sides
(`exists_forall_one_sub_mul_sub_one_mem_sectionClassicalPseudodifferentialOperators`),
with the asymptotic sum of the powers `Rᵏ` as inverse. This turns a parametrix modulo order `-1`
of an elliptic operator between bundles, obtained by quantizing the inverse of its principal
symbol, into a parametrix modulo operators of order `-∞`.

## The argument

Fix once and for all a locally finite family of charts `eᵢ`, over which `E` and `F` are trivial,
and cutoffs in them, such that every classical pseudodifferential operator `P : Γ(E) → Γ(F)` of
every order is the patched quantization `∑ᵢ Op_{eᵢ}(aᵢ)` of classical symbols `aᵢ` of the same
order (`TauCeti.sectionPatchedQuantization`), modulo an operator of order `-∞`
(`TauCeti.exists_sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators`).
Read each `Pₖ` in this way, as `∑ᵢ Op_{eᵢ}(aₖᵢ)` modulo order `-∞`. In each chart the symbols
`aₖᵢ` of orders `m - k` have a classical asymptotic sum `bᵢ`, whose remainder after `N` terms is a
classical symbol of order `m - N` (`TauCeti.ClassicalSymbol.exists_asymptoticSum`), and
`Q = ∑ᵢ Op_{eᵢ}(bᵢ)`. The patched quantization is additive in the full symbols
(`TauCeti.sectionPatchedQuantization_eq_add`), so `Q - ∑_{k < N} Pₖ` is the patched quantization of
the remainders, of order `m - N`, up to operators of order `-∞`. This is the bundle version of the
scalar `TauCeti.exists_forall_sub_sum_mem_classicalPseudodifferentialOperators`, and the proof
follows it.

## Main results

* `TauCeti.exists_forall_sub_sum_mem_sectionClassicalPseudodifferentialOperators`: on a σ-compact
  manifold, classical pseudodifferential operators between bundles of orders `m - k` have an
  asymptotic sum of order `m`.
* `TauCeti.forall_sub_sum_mem_sectionClassicalPseudodifferentialOperators_iff`: asymptotic sums
  are unique modulo operators of order `-∞`.
* `exists_forall_one_sub_mul_sub_one_mem_sectionClassicalPseudodifferentialOperators`: on a
  σ-compact manifold, `1 - R` is invertible modulo operators of order `-∞` for every operator `R`
  of order `-1` on the sections of a bundle.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators III*, Proposition 18.1.3
  (asymptotic summation) and §18.1 (operators between vector bundles on manifolds, built from local
  pieces by a locally finite partition of unity).
* M. Taylor, *Pseudodifferential Operators: Four Lectures at MSRI* (2008), Lecture I, §§4 and 8.
-/

public section

noncomputable section

open Bundle Finset
open scoped ContDiff Manifold

universe u

namespace TauCeti

variable {n : ℕ} {M : Type u} [TopologicalSpace M] [ChartedSpace (CoordinateSpace n) M]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {E : M → Type*} [TopologicalSpace (TotalSpace V E)] [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [∀ x, Module ℂ (E x)] [∀ x, TopologicalSpace (E x)] [FiberBundle V E]
  [VectorBundle ℝ V E] [VectorBundle ℂ V E]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  {F : M → Type*} [TopologicalSpace (TotalSpace W F)] [∀ x, AddCommGroup (F x)]
  [∀ x, Module ℝ (F x)] [∀ x, Module ℂ (F x)] [∀ x, TopologicalSpace (F x)] [FiberBundle W F]
  [VectorBundle ℝ W F] [VectorBundle ℂ W F] {m : ℝ}

variable [T2Space M] [ContMDiffVectorBundle ∞ V E 𝓘(ℝ, CoordinateSpace n)]
  [ContMDiffVectorBundle ∞ W F 𝓘(ℝ, CoordinateSpace n)]

/-! ### Asymptotic summation -/

variable {P : ℕ → Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}
  {Q Q' : Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯ →ₗ[ℂ] Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); W, F⟯}

/-- **Uniqueness of asymptotic sums.** If `Q - ∑_{k < N} Pₖ` has order `m - N` for every `N`, then
the same holds for `Q'` exactly when `Q' - Q` has order `-∞`, that is, order `m - N` for every
`N`. -/
theorem forall_sub_sum_mem_sectionClassicalPseudodifferentialOperators_iff
    (hQ : ∀ N : ℕ, Q - ∑ k ∈ range N, P k ∈ sectionClassicalPseudodifferentialOperators (m - N)) :
    (∀ N : ℕ, Q' - ∑ k ∈ range N, P k ∈ sectionClassicalPseudodifferentialOperators (m - N)) ↔
      ∀ N : ℕ, Q' - Q ∈ sectionClassicalPseudodifferentialOperators (m - N) := by
  refine forall_congr' fun N ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← sub_sub_sub_cancel_right Q' Q (∑ k ∈ range N, P k)]
    exact sub_mem h (hQ N)
  · rw [← sub_add_sub_cancel Q' Q (∑ k ∈ range N, P k)]
    exact add_mem h (hQ N)

variable [IsManifold 𝓘(ℝ, CoordinateSpace n) ∞ M]

/-- **Asymptotic summation between bundles** (Borel). On a σ-compact manifold, for instance a
compact one, let `Pₖ : Γ(E) → Γ(F)` be classical pseudodifferential operators of orders `m - k`
between bundles with finite-dimensional fibres. Then there is a classical pseudodifferential
operator `Q` of order `m` such that for every `N` the remainder `Q - ∑_{k < N} Pₖ` is a classical
pseudodifferential operator of order `m - N`. -/
theorem exists_forall_sub_sum_mem_sectionClassicalPseudodifferentialOperators
    [SigmaCompactSpace M] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    (hP : ∀ k : ℕ, P k ∈ sectionClassicalPseudodifferentialOperators (m - k)) :
    ∃ Q ∈ sectionClassicalPseudodifferentialOperators m, ∀ N : ℕ,
      Q - ∑ k ∈ range N, P k ∈ sectionClassicalPseudodifferentialOperators (m - N) := by
  -- Fixed locally finite charts, in which every `Pₖ` is `∑ᵢ Op_{eᵢ}(aₖᵢ)` modulo order `-∞`.
  obtain ⟨ι, c, e, he, hE, hF, φ, ψ, hS, hs⟩ :=
    exists_sub_sectionPatchedQuantization_mem_sectionSmoothingPseudodifferentialOperators
      (n := n) (M := M) (V := V) (E := E) (W := W) (F := F)
  set he' := fun i ↦ he (c i)
  set tE := fun i ↦ trivializationAt V E (c i)
  set tF := fun i ↦ trivializationAt W F (c i)
  set hE' := fun i ↦ hE (c i)
  set hF' := fun i ↦ hF (c i)
  choose a ha using fun k ↦ hs _ _ (hP k)
  -- In each chart, the asymptotic sum `bᵢ ∼ ∑ₖ aₖᵢ` with classical remainders `rᵢ N`.
  choose b r hr using fun i ↦ ClassicalSymbol.exists_asymptoticSum fun k ↦ a k i
  have key (N : ℕ) :
      sectionPatchedQuantization he' tE tF hE' hF' φ ψ b hS =
        sectionPatchedQuantization he' tE tF hE' hF' φ ψ (fun i ↦ r i N) hS +
          ∑ k ∈ range N, sectionPatchedQuantization he' tE tF hE' hF' φ ψ (a k) hS := by
    induction N with
    | zero =>
      rw [sum_range_zero, add_zero]
      exact sectionPatchedQuantization_congr he' tE tF hE' hF' φ ψ b hS fun i ↦ by simp [hr]
    | succ N ih =>
      rw [ih, sectionPatchedQuantization_eq_add he' tE tF hE' hF' φ ψ _ hS
        (b := fun i ↦ r i (N + 1)) (c := a N) fun i ↦ by rw [hr, hr, sum_range_succ]; abel,
        sum_range_succ]
      abel
  refine ⟨sectionPatchedQuantization he' tE tF hE' hF' φ ψ b hS,
    sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he' tE tF hE' hF' φ
      ψ b hS, fun N ↦ ?_⟩
  -- The remainder is the patched quantization of the `rᵢ N`, minus operators of order `-∞`.
  rw [key N, add_sub_assoc, ← sum_sub_distrib]
  refine add_mem (sectionPatchedQuantization_mem_sectionClassicalPseudodifferentialOperators he' tE
    tF hE' hF' φ ψ _ hS) (Submodule.sum_mem _ fun k _ ↦ ?_)
  have hk := neg_mem
    (sectionSmoothingPseudodifferentialOperators_le_sectionClassicalPseudodifferentialOperators
      (m - N) (ha k))
  rwa [neg_sub] at hk

/-- **The Neumann series modulo order `-∞` on a bundle.** On a σ-compact manifold, for instance a
compact one, let `R : Γ(E) → Γ(E)` be a classical pseudodifferential operator of order `-1` on the
sections of a bundle with finite-dimensional fibre. Then `1 - R` is invertible modulo operators of
order `-∞`: there is a classical pseudodifferential operator `S` of order `0` such that
`(1 - R) S - 1` and `S (1 - R) - 1` have every order `-N`. -/
theorem exists_forall_one_sub_mul_sub_one_mem_sectionClassicalPseudodifferentialOperators
    [SigmaCompactSpace M] [FiniteDimensional ℂ V]
    {R : Module.End ℂ Cₛ^∞⟮𝓘(ℝ, CoordinateSpace n); V, E⟯}
    (hR : R ∈ sectionClassicalPseudodifferentialOperators (-1)) :
    ∃ S ∈ sectionClassicalPseudodifferentialOperators 0, ∀ N : ℕ,
      (1 - R) * S - 1 ∈ sectionClassicalPseudodifferentialOperators (-N) ∧
        S * (1 - R) - 1 ∈ sectionClassicalPseudodifferentialOperators (-N) := by
  have hpow (k : ℕ) : R ^ k ∈ sectionClassicalPseudodifferentialOperators (0 - k) := by
    simpa using pow_mem_sectionClassicalPseudodifferentialOperators hR k
  obtain ⟨S, hS, hSN⟩ := exists_forall_sub_sum_mem_sectionClassicalPseudodifferentialOperators hpow
  have h1R : 1 - R ∈ sectionClassicalPseudodifferentialOperators 0 :=
    sub_mem
      (by simpa [Module.End.one_eq_id] using id_mem_sectionClassicalPseudodifferentialOperators)
      (sectionClassicalPseudodifferentialOperators_le 1 (by norm_num) hR)
  -- With `S_N = ∑_{k < N} Rᵏ`, `(1 - R) S_N = S_N (1 - R) = 1 - R^N`, so `(1 - R) S - 1` is
  -- `(1 - R) (S - S_N) - R^N` and `S (1 - R) - 1` is `(S - S_N) (1 - R) - R^N`, both of order
  -- `-N`.
  refine ⟨S, hS, fun N ↦ ⟨?_, ?_⟩⟩
  · rw [show (1 - R) * S - 1 = (1 - R) * (S - ∑ k ∈ range N, R ^ k) - R ^ N by
      rw [mul_sub, mul_neg_geom_sum]; abel]
    refine sub_mem ?_ (by simpa using hpow N)
    simpa [Module.End.mul_eq_comp] using
      comp_mem_sectionClassicalPseudodifferentialOperators h1R (hSN N)
  · rw [show S * (1 - R) - 1 = (S - ∑ k ∈ range N, R ^ k) * (1 - R) - R ^ N by
      rw [sub_mul, geom_sum_mul_neg]; abel]
    refine sub_mem ?_ (by simpa using hpow N)
    simpa [Module.End.mul_eq_comp] using
      comp_mem_sectionClassicalPseudodifferentialOperators (hSN N) h1R

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Distribution.Distribution
import TauCeti.Analysis.Distribution.TestFunction.Basic

/-!
# Local finite order of distributions

A distribution has finite order on each compact set: for a compact `K ⊆ Ω` its value on a test
function supported in `K` is bounded by a constant times a bound on the derivatives of the test
function up to some fixed order `N`, which is at most the order of the distribution.

## Main declarations

* `Distribution.exists_norm_apply_le`: a distribution of order at most `n` has finite order
  `N ≤ n` on each compact set.
* `Distribution.isLittleO_apply_of_norm_iteratedFDeriv_le`: a map with such a finite-order bound
  sends a family of test functions whose derivatives up to that order are `o(‖g‖)` along a filter
  to an `o(‖g‖)` family.

## References

* [L. Hörmander, *The Analysis of Linear Partial Differential Operators I*][hormander2003], §2.1.
-/

public section

open Filter TopologicalSpace TestFunction
open scoped Distributions ContDiff Topology

namespace Distribution

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [SeminormedAddCommGroup F] [NormedSpace ℝ F] {Ω : Opens E} {n : ℕ∞}

/-- **A distribution has finite order on each compact set.** For a distribution `T` of order at
most `n` and a compact `K ⊆ Ω`, there are an order `N ≤ n` and a constant `C` such that
`‖T φ‖ ≤ C * M` for every test function `φ` supported in `K` whose derivatives of order at most
`N` are all bounded by `M`. -/
theorem exists_norm_apply_le (T : 𝓓'^{n}(Ω, F)) {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ (N : ℕ) (C : ℝ), (N : ℕ∞) ≤ n ∧ 0 ≤ C ∧ ∀ φ : 𝓓^{n}(Ω, ℝ), tsupport φ ⊆ K → ∀ M, 0 ≤ M →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) → ‖T φ‖ ≤ C * M := by
  let T' : 𝓓^{n}_{K}(E, ℝ) →L[ℝ] F := (T : 𝓓^{n}(Ω, ℝ) →L[ℝ] F).comp (ofSupportedInCLM ℝ hK)
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℝ n K) ((normSeminorm ℝ F).comp T'.toLinearMap)
    (continuous_norm.comp T'.continuous)
  -- Only the seminorms of order at most `n` are nonzero, so the orders above `n` can be dropped.
  let s' := s.filter fun i : ℕ ↦ (i : ℕ∞) ≤ n
  refine ⟨s'.sup id, C, ?_, C.property, fun φ hφ M hM hφM => ?_⟩
  · exact Finset.sup_induction (p := fun k : ℕ ↦ (k : ℕ∞) ≤ n) (by simp)
      (fun a ha b hb ↦ by rw [Nat.mono_cast.map_max]; exact max_le ha hb)
      fun i hi ↦ (Finset.mem_filter.1 hi).2
  let ψ : 𝓓^{n}_{K}(E, ℝ) := .of_support_subset φ.contDiff ((subset_tsupport _).trans hφ)
  have hψ : ofSupportedInCLM ℝ hK ψ = φ :=
    ofSupportedInCLM_of_support_subset ℝ hK φ _
  calc ‖T φ‖ = ‖T (ofSupportedInCLM ℝ hK ψ)‖ := by rw [hψ]
    -- `T'` is by definition `T` precomposed with the inclusion `ofSupportedInCLM ℝ hK`.
    _ = (normSeminorm ℝ F).comp T'.toLinearMap ψ := rfl
    _ ≤ (C • s.sup (ContDiffMapSupportedIn.seminorm ℝ E ℝ n K)) ψ := hC ψ
    _ ≤ C * M := by
      rw [smul_apply, NNReal.smul_def, smul_eq_mul]
      gcongr
      refine Seminorm.finset_sup_apply_le hM fun i hi => ?_
      rw [ContDiffMapSupportedIn.seminorm_le_iff ℝ hM]
      exact fun hin x _ => hφM i (Finset.le_sup (f := id) (Finset.mem_filter.2 ⟨hi, hin⟩)) x

/-- **Finite order turns `o(‖g‖)` derivative bounds into `o(‖g‖)` values.** Let `P` satisfy a
finite-order bound of order `N` on `K`, as in `Distribution.exists_norm_apply_le`. If along a
filter `l` the test functions `R h` are eventually supported in `K` and, for every `ε > 0`, their
derivatives of order at most `N` are eventually bounded by `ε * ‖g h‖`, then
`P (R h) = o(‖g h‖)` along `l`. This is the step that differentiates a pairing of a distribution
with a smooth family of test functions (with `l = 𝓝 0` and `g = id`). -/
theorem isLittleO_apply_of_norm_iteratedFDeriv_le {X Y F' G : Type*} [Norm Y]
    [NormedAddCommGroup F'] [NormedSpace ℝ F'] [Norm G] {K : Set E} {N : ℕ} {C : ℝ}
    {P : 𝓓^{n}(Ω, F') → G}
    (hP : ∀ φ : 𝓓^{n}(Ω, F'), tsupport φ ⊆ K → ∀ M, 0 ≤ M →
      (∀ i ≤ N, ∀ x, ‖iteratedFDeriv ℝ i φ x‖ ≤ M) → ‖P φ‖ ≤ C * M)
    {l : Filter X} {g : X → Y} {R : X → 𝓓^{n}(Ω, F')} (hRK : ∀ᶠ h in l, tsupport (R h) ⊆ K)
    (hR : ∀ i ≤ N, ∀ ε > 0, ∀ᶠ h in l, ∀ x, ‖iteratedFDeriv ℝ i (R h) x‖ ≤ ε * ‖g h‖) :
    (fun h ↦ P (R h)) =o[l] g := by
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hε : 0 < c / (|C| + 1) := by positivity
  have hRN := (Set.finite_Iic N).eventually_all.2 fun i hi ↦ hR i hi _ hε
  filter_upwards [hRK, hRN] with h hhK hhR
  -- The bound on the values of `R h` forces `‖g h‖` to be nonnegative.
  have hM : 0 ≤ c / (|C| + 1) * ‖g h‖ := (norm_nonneg _).trans (hhR 0 N.zero_le 0)
  have hg : 0 ≤ ‖g h‖ := (mul_nonneg_iff_of_pos_left hε).1 hM
  calc ‖P (R h)‖ ≤ C * (c / (|C| + 1) * ‖g h‖) := hP _ hhK _ hM hhR
    _ ≤ |C| * (c / (|C| + 1) * ‖g h‖) := by gcongr; exact le_abs_self C
    _ = |C| / (|C| + 1) * (c * ‖g h‖) := by ring
    _ ≤ c * ‖g h‖ :=
      mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))

end Distribution

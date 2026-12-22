/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.State.VectorState
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import TauCeti.Analysis.Convex.StdSimplex.Dense
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.InnerProductSpace.Spectral.FiniteRange
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Density of finite-rank density states

A state of `B(H)` need not be of the form `T ↦ Tr (h T)`, but it is a weak-* limit of such states
with `h` positive of finite rank and trace one. The route is:

* the weak-* closed convex hull of the vector states is the state space
  (`TauCeti.closedConvexHull_vectorStates`);
* by the spectral theorem in finite dimensions, the finite-rank density states are exactly the
  convex combinations of vector states;
* the eigenvalues of `h` can be approximated by rational numbers with the eigenvectors fixed.

## Main declarations

* `TauCeti.finiteRankDensityStates H`: the functionals `T ↦ Tr (h T)` with `h` positive of finite
  rank and trace one, equal to `convexHull ℝ (vectorStates H)`
  (`TauCeti.finiteRankDensityStates_eq_convexHull`).
* `TauCeti.closure_finiteRankDensityStates`: they are weak-* dense in the state space.
* `TauCeti.rationalDensityStates H` and `TauCeti.closure_rationalDensityStates`: the same for
  density operators with rational eigenvalues.

## References

* N. P. Brown, *Invariant means and finite representation theory of C⋆-algebras*,
  Mem. Amer. Math. Soc. 184 (2006), no. 865, Lemma 2.8 and the proof of Theorem 3.1.6.
-/

public section

noncomputable section

open Set WeakDual InnerProductSpace
open scoped ComplexOrder InnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Finite-rank density operators -/

/-- The trace of `∑ᵢ cᵢ ⟪eᵢ, ·⟫ eᵢ` for unit vectors `eᵢ` is `∑ᵢ cᵢ`. -/
private theorem trace_sum_smul_rankOne_self {ι : Type*} [Fintype ι] (c : ι → ℝ) {e : ι → H}
    (he : ∀ i, ‖e i‖ = 1) :
    (∑ i, (c i : ℂ) • rankOne ℂ (e i) (e i)).trace = ((∑ i, c i : ℝ) : ℂ) := by
  rw [← ContinuousLinearMap.comp_id (∑ i, (c i : ℂ) • rankOne ℂ (e i) (e i)),
    ContinuousLinearMap.trace_sum_smul_rankOne_comp]
  simp [inner_self_eq_norm_sq_to_K, he]

variable (H) in
/-- The **finite-rank density states** of `B(H)`: the functionals `T ↦ Tr (h T)` with `h` a
positive operator of finite rank and trace one. -/
def finiteRankDensityStates : Set (WeakDual ℂ (H →L[ℂ] H)) :=
  {φ | ∃ h : H →L[ℂ] H, h.IsPositive ∧ (h : H →ₗ[ℂ] H).HasFiniteRange ∧ h.trace = 1 ∧
    ∀ T : H →L[ℂ] H, φ T = (h ∘L T).trace}

/-- Membership in the finite-rank density states unfolds to a density operator `h` of finite
rank. -/
theorem mem_finiteRankDensityStates_iff {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ finiteRankDensityStates H ↔ ∃ h : H →L[ℂ] H, h.IsPositive ∧
      (h : H →ₗ[ℂ] H).HasFiniteRange ∧ h.trace = 1 ∧ ∀ T : H →L[ℂ] H, φ T = (h ∘L T).trace :=
  Iff.rfl

/-- A convex combination `T ↦ ∑ᵢ cᵢ ⟪eᵢ, T eᵢ⟫` of vector states is the finite-rank density state
of `∑ᵢ cᵢ ⟪eᵢ, ·⟫ eᵢ`. -/
theorem mem_finiteRankDensityStates_of_forall_apply_eq_sum {ι : Type*} [Fintype ι] {c : ι → ℝ}
    {e : ι → H} (hc : ∀ i, 0 ≤ c i) (hsum : ∑ i, c i = 1) (he : ∀ i, ‖e i‖ = 1)
    {φ : WeakDual ℂ (H →L[ℂ] H)} (hφ : ∀ T : H →L[ℂ] H, φ T = ∑ i, (c i : ℂ) * ⟪e i, T (e i)⟫_ℂ) :
    φ ∈ finiteRankDensityStates H := by
  refine ⟨∑ i, (c i : ℂ) • rankOne ℂ (e i) (e i), ?_, ?_, ?_, fun T ↦ ?_⟩
  · exact ContinuousLinearMap.isPositive_sum _ fun i _ ↦
      (isPositive_rankOne_self (e i)).smul_of_nonneg (Complex.zero_le_real.2 (hc i))
  · simpa using hasFiniteRange_sum_rankOne (𝕜 := ℂ) (fun i ↦ (c i : ℂ) • e i) e
  · rw [trace_sum_smul_rankOne_self c he, hsum, Complex.ofReal_one]
  · rw [hφ, ContinuousLinearMap.trace_sum_smul_rankOne_comp]

/-- **Diagonalizing a finite-rank density state.** It is a convex combination
`T ↦ ∑ᵢ cᵢ ⟪eᵢ, T eᵢ⟫` of the vector states of an orthonormal family. -/
theorem exists_orthonormal_of_mem_finiteRankDensityStates {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ finiteRankDensityStates H) :
    ∃ (n : ℕ) (e : Fin n → H) (c : Fin n → ℝ), Orthonormal ℂ e ∧ (∀ i, 0 ≤ c i) ∧
      ∑ i, c i = 1 ∧ ∀ T : H →L[ℂ] H, φ T = ∑ i, (c i : ℂ) * ⟪e i, T (e i)⟫_ℂ := by
  obtain ⟨h, hpos, hfin, htr, hφ⟩ := hφ
  obtain ⟨n, e, c, he, rfl⟩ := hpos.isSymmetric.exists_orthonormal_eq_sum_smul_rankOne hfin
  refine ⟨n, e, c, he, fun i ↦ ?_, ?_, fun T ↦ by
    rw [hφ, ContinuousLinearMap.trace_sum_smul_rankOne_comp]; rfl⟩
  · -- `e i` is an eigenvector with eigenvalue `c i`
    have hei : (∑ j, (c j : ℂ) • rankOne ℂ (e j) (e j)) (e i) = (c i : ℂ) • e i := by
      simp [orthonormal_iff_ite.1 he]
    have : 0 ≤ ⟪e i, (∑ j, (c j : ℂ) • rankOne ℂ (e j) (e j)) (e i)⟫_ℂ :=
      hpos.inner_nonneg_right (e i)
    rw [hei, inner_smul_right, inner_self_eq_norm_sq_to_K, he.norm_eq_one i, RCLike.ofReal_one,
      one_pow, mul_one] at this
    exact Complex.zero_le_real.1 this
  · exact_mod_cast (trace_sum_smul_rankOne_self c he.norm_eq_one).symm.trans htr

variable (H) in
/-- The finite-rank density states are the convex combinations of vector states. -/
theorem finiteRankDensityStates_eq_convexHull :
    finiteRankDensityStates H = convexHull ℝ (vectorStates H) := by
  ext φ
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · intro hφ
    obtain ⟨n, e, c, he, hc, hsum, h⟩ := exists_orthonormal_of_mem_finiteRankDensityStates hφ
    exact ⟨Fin n, inferInstance, c, fun i ↦ StrongDual.toWeakDual (vectorFunctional (e i) (e i)),
      hc, hsum, fun i ↦ toWeakDual_vectorFunctional_mem_vectorStates (he.norm_eq_one i),
      DFunLike.ext _ _ fun T ↦ by simp [h, _root_.sum_apply]⟩
  · rintro ⟨ι, _, c, σ, hc, hsum, hσ, rfl⟩
    choose e he hσe using fun i ↦ mem_vectorStates_iff.1 (hσ i)
    exact mem_finiteRankDensityStates_of_forall_apply_eq_sum hc hsum he fun T ↦ by
      simp [_root_.sum_apply, hσe]

/-- Finite-rank density states are states. -/
theorem finiteRankDensityStates_subset_stateSpace :
    finiteRankDensityStates H ⊆ stateSpace (H →L[ℂ] H) :=
  finiteRankDensityStates_eq_convexHull H ▸
    convexHull_min vectorStates_subset_stateSpace convex_stateSpace

variable (H) in
/-- **Finite-rank density states are weak-* dense** in the state space of `B(H)`: every state is a
weak-* limit of functionals `T ↦ Tr (h T)` with `h` positive of finite rank and trace one. -/
theorem closure_finiteRankDensityStates :
    closure (finiteRankDensityStates H) = stateSpace (H →L[ℂ] H) := by
  rw [finiteRankDensityStates_eq_convexHull, ← closedConvexHull_eq_closure_convexHull,
    closedConvexHull_vectorStates]

variable (H) in
/-- The **rational density states** of `B(H)`: the functionals
`T ↦ ∑ᵢ (kᵢ / ∑ⱼ kⱼ) ⟪eᵢ, T eᵢ⟫` for a nonempty finite orthonormal family `e` and positive integers
`kᵢ`. These are the states `T ↦ Tr (h T)` whose density operator `h` has rational nonzero
eigenvalues, written with the common denominator `∑ⱼ kⱼ`. -/
def rationalDensityStates : Set (WeakDual ℂ (H →L[ℂ] H)) :=
  {φ | ∃ (n : ℕ) (e : Fin (n + 1) → H) (k : Fin (n + 1) → ℕ), Orthonormal ℂ e ∧ (∀ i, 0 < k i) ∧
    ∀ T : H →L[ℂ] H, φ T = ∑ i, ((k i : ℂ) / (∑ j, k j : ℕ)) * ⟪e i, T (e i)⟫_ℂ}

omit [CompleteSpace H] in
/-- Membership in the rational density states unfolds to an orthonormal family and positive integer
multiplicities. -/
theorem mem_rationalDensityStates_iff {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ rationalDensityStates H ↔
      ∃ (n : ℕ) (e : Fin (n + 1) → H) (k : Fin (n + 1) → ℕ), Orthonormal ℂ e ∧ (∀ i, 0 < k i) ∧
        ∀ T : H →L[ℂ] H, φ T = ∑ i, ((k i : ℂ) / (∑ j, k j : ℕ)) * ⟪e i, T (e i)⟫_ℂ :=
  Iff.rfl

/-- Rational density states are finite-rank density states. -/
theorem rationalDensityStates_subset_finiteRankDensityStates :
    rationalDensityStates H ⊆ finiteRankDensityStates H := by
  rintro φ ⟨n, e, k, he, hk, hφ⟩
  have hN : (0 : ℝ) < (∑ j, k j : ℕ) :=
    Nat.cast_pos.2 (Finset.sum_pos (fun i _ ↦ hk i) Finset.univ_nonempty)
  refine mem_finiteRankDensityStates_of_forall_apply_eq_sum
    (c := fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) (fun i ↦ by positivity) ?_ he.norm_eq_one
    fun T ↦ by simp [hφ]
  rw [← Finset.sum_div, ← Nat.cast_sum, div_self hN.ne']

variable (H) in
/-- **Rational density states are weak-* dense** in the state space of `B(H)`: the finite-rank
density operators may be taken with rational eigenvalues. -/
theorem closure_rationalDensityStates :
    closure (rationalDensityStates H) = stateSpace (H →L[ℂ] H) := by
  rw [← closure_finiteRankDensityStates]
  refine (closure_mono rationalDensityStates_subset_finiteRankDensityStates).antisymm
    (closure_minimal (fun φ hφ ↦ ?_) isClosed_closure)
  obtain ⟨n, e, c, he, hc, hsum, h⟩ := exists_orthonormal_of_mem_finiteRankDensityStates hφ
  -- there is at least one eigenvector, as the eigenvalues add up to `1`
  obtain _ | n := n
  · simp at hsum
  -- the states with the same eigenvectors depend continuously on the eigenvalues
  let F (p : Fin (n + 1) → ℝ) : WeakDual ℂ (H →L[ℂ] H) :=
    ∑ i, p i • StrongDual.toWeakDual (vectorFunctional (e i) (e i))
  have hF : Continuous F := by fun_prop
  have hFc : F c = φ := DFunLike.ext _ _ fun T ↦ by simp [F, h, _root_.sum_apply]
  rw [← hFc]
  refine map_mem_closure hF (stdSimplex_subset_closure_natCast_div_sum _ <|
    Convexity.StdSimplex.mem_range_toFun_comp_weights_iff.2 ⟨hc, hsum⟩) ?_
  rintro _ ⟨k, hk, rfl⟩
  exact ⟨n, e, k, he, hk, fun T ↦ by simp [F, _root_.sum_apply]⟩

end TauCeti

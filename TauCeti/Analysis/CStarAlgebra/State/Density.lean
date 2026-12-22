/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
public import TauCeti.Analysis.CStarAlgebra.State.Space
public import TauCeti.Analysis.InnerProductSpace.Operator.VectorFunctional
public import TauCeti.Analysis.OperatorIdeal.Family.TraceClass.Trace
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import TauCeti.Analysis.CStarAlgebra.State.Norming
import TauCeti.Analysis.Convex.StdSimplex.Dense
import TauCeti.Analysis.InnerProductSpace.RankOne
import TauCeti.Analysis.InnerProductSpace.Spectral.FiniteRange
import TauCeti.Topology.Algebra.Module.Spaces.WeakDual

/-!
# Density of finite-rank density states

A state of `B(H)` need not be of the form `T ↦ Tr (h T)`, but it is a weak-* limit of such states
with `h` positive of finite rank and trace one. The route is:

* the vector states `T ↦ ⟪ξ, T ξ⟫` of unit vectors `ξ` norm the self-adjoint operators, by the
  Rayleigh quotient formula for the norm, so by `TauCeti.closedConvexHull_eq_stateSpace_iff` their
  weak-* closed convex hull is the state space;
* by the spectral theorem in finite dimensions, the finite-rank density states are exactly the
  convex combinations of vector states;
* the eigenvalues of `h` can be approximated by rational numbers with the eigenvectors fixed.

The first step holds for the vector states of any faithful unital representation of a unital
C⋆-algebra.

## Main declarations

* `TauCeti.vectorStates H`: the vector states of `B(H)`.
* `TauCeti.closedConvexHull_image_pullbackFunctional_vectorStates`: the vector states of a faithful
  representation of `A` have weak-* closed convex hull the state space of `A`; the case of `B(H)`
  is `TauCeti.closedConvexHull_vectorStates`.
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

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

variable (H) in
/-- The **vector states** of `B(H)`: the functionals `T ↦ ⟪ξ, T ξ⟫` for unit vectors `ξ`. -/
def vectorStates : Set (WeakDual ℂ (H →L[ℂ] H)) :=
  (fun ξ ↦ StrongDual.toWeakDual (vectorFunctional ξ ξ)) '' Metric.sphere (0 : H) 1

/-- A functional is a vector state exactly when it is `T ↦ ⟪ξ, T ξ⟫` for some unit vector `ξ`. -/
theorem mem_vectorStates_iff {φ : WeakDual ℂ (H →L[ℂ] H)} :
    φ ∈ vectorStates H ↔ ∃ ξ : H, ‖ξ‖ = 1 ∧ ∀ T : H →L[ℂ] H, φ T = ⟪ξ, T ξ⟫_ℂ := by
  refine ⟨?_, fun ⟨ξ, hξ, h⟩ ↦ ⟨ξ, by simpa using hξ, DFunLike.ext _ _ fun T ↦ by simp [h]⟩⟩
  rintro ⟨ξ, hξ, rfl⟩
  exact ⟨ξ, by simpa using hξ, fun T ↦ by simp⟩

/-- The functional `T ↦ ⟪ξ, T ξ⟫` of a unit vector `ξ` is a vector state. -/
theorem toWeakDual_vectorFunctional_mem_vectorStates {ξ : H} (hξ : ‖ξ‖ = 1) :
    StrongDual.toWeakDual (vectorFunctional ξ ξ) ∈ vectorStates H :=
  mem_image_of_mem _ (by simpa using hξ)

variable [CompleteSpace H]

/-- Vector states are states. -/
theorem vectorStates_subset_stateSpace : vectorStates H ⊆ stateSpace (H →L[ℂ] H) := by
  intro φ hφ
  obtain ⟨ξ, hξ, h⟩ := mem_vectorStates_iff.1 hφ
  refine mem_stateSpace_iff_map_one.2 ⟨fun T hT ↦ ?_, by simp [h, hξ]⟩
  rw [h]
  exact (ContinuousLinearMap.nonneg_iff_isPositive.1 hT).inner_nonneg_right ξ

/-- **The vector states norm the self-adjoint operators**: `‖T‖ = ⨆ σ, ‖σ T‖` over the vector
states `σ`, for `T` self-adjoint. -/
theorem norm_eq_iSup_vectorStates {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) :
    ‖T‖ = ⨆ σ : vectorStates H, ‖(σ : WeakDual ℂ (H →L[ℂ] H)) T‖ := by
  have hle (σ : vectorStates H) : ‖(σ : WeakDual ℂ (H →L[ℂ] H)) T‖ ≤ ‖T‖ :=
    norm_apply_le_of_mem_stateSpace (vectorStates_subset_stateSpace σ.property) T
  refine le_antisymm ?_ (Real.iSup_le hle (norm_nonneg T))
  rw [T.norm_eq_iSup_rayleighQuotient hT.isSymmetric]
  refine Real.iSup_le (fun x ↦ ?_) (Real.iSup_nonneg fun _ ↦ norm_nonneg _)
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using Real.iSup_nonneg fun σ : vectorStates H ↦
      norm_nonneg ((σ : WeakDual ℂ (H →L[ℂ] H)) T)
  -- the Rayleigh quotient at `x` is the real part of the value at the normalized vector
  set c : ℂ := ((‖x‖⁻¹ : ℝ) : ℂ)
  have hx' : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have hc : c ≠ 0 := by simpa [c] using hx
  have hnorm : ‖c • x‖ = 1 := by simp [c, norm_smul, hx']
  refine le_trans ?_ (le_ciSup (f := fun σ : vectorStates H ↦ ‖(σ : WeakDual ℂ (H →L[ℂ] H)) T‖)
    ⟨‖T‖, forall_mem_range.2 hle⟩ ⟨_, toWeakDual_vectorFunctional_mem_vectorStates hnorm⟩)
  rw [← T.rayleigh_smul x hc, ContinuousLinearMap.rayleighQuotient,
    ContinuousLinearMap.reApplyInnerSelf_apply, hnorm, one_pow, div_one]
  simpa [inner_re_symm] using RCLike.abs_re_le_norm ⟪c • x, T (c • x)⟫_ℂ

/-- **Vector states of a faithful representation.** For an injective unital star homomorphism
`π : A → B(H)`, the weak-* closed convex hull of the states `a ↦ ⟪ξ, π a ξ⟫`, with `ξ` a unit
vector, is the whole state space of `A`. -/
theorem closedConvexHull_image_pullbackFunctional_vectorStates {A F : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [FunLike F A (H →L[ℂ] H)] [AlgHomClass F ℂ A (H →L[ℂ] H)]
    [StarHomClass F A (H →L[ℂ] H)] (π : F) (hπ : Function.Injective π) :
    closedConvexHull ℝ (pullbackFunctional A π '' vectorStates H) = stateSpace A := by
  refine (closedConvexHull_eq_stateSpace_iff <| image_subset_iff.2 fun σ hσ ↦
    mapsTo_pullbackFunctional_stateSpace π (vectorStates_subset_stateSpace hσ)).2 fun a ha ↦ ?_
  rw [← NonUnitalStarAlgHom.norm_map π hπ a, norm_eq_iSup_vectorStates (ha.map π),
    ← (imageFactorization_surjective (f := pullbackFunctional A π)).iSup_comp]
  simp [imageFactorization]

variable (H) in
/-- **The vector states generate the state space of `B(H)`**: their weak-* closed convex hull is
the whole state space. -/
theorem closedConvexHull_vectorStates :
    closedConvexHull ℝ (vectorStates H) = stateSpace (H →L[ℂ] H) :=
  (closedConvexHull_eq_stateSpace_iff vectorStates_subset_stateSpace).2 fun _ ↦
    norm_eq_iSup_vectorStates

/-! ### Finite-rank density operators -/

/-- For `h = ∑ᵢ cᵢ ⟪eᵢ, ·⟫ eᵢ`, the functional `T ↦ Tr (h T)` is `T ↦ ∑ᵢ cᵢ ⟪eᵢ, T eᵢ⟫`. -/
theorem trace_sum_smul_rankOne_comp {ι : Type*} [Fintype ι] (c : ι → ℂ) (e : ι → H)
    (T : H →L[ℂ] H) :
    ((∑ i, c i • rankOne ℂ (e i) (e i)) ∘L T).trace = ∑ i, c i * ⟪e i, T (e i)⟫_ℂ := by
  rw [ContinuousLinearMap.trace_eq_tsum_of_hasSum_rankOne
    (u := fun i ↦ ContinuousLinearMap.adjoint T (e i)) (v := fun i ↦ c i • e i) .of_finite ?_]
  · simp [tsum_fintype, inner_smul_right, ContinuousLinearMap.adjoint_inner_left]
  · convert hasSum_fintype _ using 1
    · ext x
      simp [ContinuousLinearMap.adjoint_inner_left, smul_smul]
    infer_instance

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
  · have h := trace_sum_smul_rankOne_comp (fun i ↦ (c i : ℂ)) e (.id ℂ H)
    rw [ContinuousLinearMap.comp_id] at h
    rw [h]
    simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, he]
    simpa using congrArg Complex.ofReal hsum
  · rw [hφ, trace_sum_smul_rankOne_comp]

/-- **Diagonalizing a finite-rank density state.** It is a convex combination
`T ↦ ∑ᵢ cᵢ ⟪eᵢ, T eᵢ⟫` of the vector states of an orthonormal family. -/
theorem exists_orthonormal_of_mem_finiteRankDensityStates {φ : WeakDual ℂ (H →L[ℂ] H)}
    (hφ : φ ∈ finiteRankDensityStates H) :
    ∃ (n : ℕ) (e : Fin n → H) (c : Fin n → ℝ), Orthonormal ℂ e ∧ (∀ i, 0 ≤ c i) ∧
      ∑ i, c i = 1 ∧ ∀ T : H →L[ℂ] H, φ T = ∑ i, (c i : ℂ) * ⟪e i, T (e i)⟫_ℂ := by
  obtain ⟨h, hpos, hfin, htr, hφ⟩ := hφ
  obtain ⟨n, e, c, he, rfl⟩ :=
    ContinuousLinearMap.exists_orthonormal_eq_sum_smul_rankOne hpos.isSymmetric hfin
  refine ⟨n, e, c, he, fun i ↦ ?_, ?_, fun T ↦ by rw [hφ, trace_sum_smul_rankOne_comp]; rfl⟩
  · have := hpos.inner_nonneg_right (e i)
    simpa [orthonormal_iff_ite.1 he, ← Complex.coe_smul, inner_smul_right, he.norm_eq_one]
      using this
  · have h := trace_sum_smul_rankOne_comp (fun i ↦ (c i : ℂ)) e (.id ℂ H)
    rw [ContinuousLinearMap.comp_id] at h
    have h1 := h.symm.trans htr
    simp only [ContinuousLinearMap.id_apply, inner_self_eq_norm_sq_to_K, he.norm_eq_one] at h1
    exact_mod_cast (by simpa using h1 : ∑ i, (c i : ℂ) = 1)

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

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Analysis.Normed.Operator.RangeClosure
import TauCeti.Analysis.Normed.Operator.Compact.OrthogonalProjection

/-!
# Compact operators between Hilbert spaces as limits of prescribed rank-one operators

Let `H` be a Hilbert space and `Y` an inner product space. Compact operators `H → Y` are
operator-norm limits of finite-rank operators, that is of sums of rank-one operators `ℓ(·) y`. In
applications the functionals `ℓ` and the vectors `y` have to come from restricted classes, for
instance the pairings with test functions and the smooth sections. This file shows that this is
possible as soon as the functionals separate the points of `H` and the vectors are dense in `Y`:

* `Submodule.eq_top_of_isClosed_of_forall_apply_eq_zero`: a closed subspace of the dual of a
  Hilbert space that separates points is the whole dual.
* `IsCompactOperator.mem_topologicalClosure_of_smulRight_mem`: if a subspace `S` of the bounded
  operators `H → Y` contains `ℓ(·) y` for all `ℓ` in a set separating the points of `H` and all `y`
  in a dense subset of `Y`, then every compact operator `H → Y` lies in the norm closure of `S`.
* `IsCompactOperator.mem_closure_rangeClosureExtension`: the same for spaces completed in the norms
  `‖R u‖` and `‖R' w‖` of linear maps `R` and `R'` (`LinearMap.rangeClosure`), where the rank-one
  operators come from a subspace of the linear maps between the spaces before completion.

## References

* J. B. Conway, *A Course in Functional Analysis*, 2nd ed., Springer, 1990, Chapter II, §4 (compact
  operators on Hilbert spaces as norm limits of finite-rank operators).
-/

public section

open scoped InnerProductSpace

variable {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]

/-- **Closed separating subspaces of the dual of a Hilbert space.** A closed subspace `N` of the
dual of a Hilbert space `H` that separates the points of `H` is the whole dual: read in `H` through
the Fréchet–Riesz isomorphism, `N` is a closed subspace with trivial orthogonal complement. -/
theorem Submodule.eq_top_of_isClosed_of_forall_apply_eq_zero {N : Submodule 𝕜 (StrongDual 𝕜 H)}
    (hN : IsClosed (N : Set (StrongDual 𝕜 H))) (h : ∀ x, (∀ ℓ ∈ N, ℓ x = 0) → x = 0) : N = ⊤ := by
  set K : Submodule 𝕜 H := N.comap (InnerProductSpace.toDual 𝕜 H).toLinearEquiv.toLinearMap
  have hK : IsClosed (K : Set H) := hN.preimage (InnerProductSpace.toDual 𝕜 H).continuous
  have hKtop : K = ⊤ := by
    rw [← hK.submodule_topologicalClosure_eq, Submodule.topologicalClosure_eq_top_iff,
      Submodule.eq_bot_iff]
    refine fun x hx ↦ h x fun ℓ hℓ ↦ ?_
    simpa using hx ((InnerProductSpace.toDual 𝕜 H).symm ℓ) (by simpa [K] using hℓ)
  refine Submodule.eq_top_iff'.2 fun ℓ ↦ ?_
  have hℓ : (InnerProductSpace.toDual 𝕜 H).symm ℓ ∈ K := hKtop ▸ Submodule.mem_top
  simpa [K] using hℓ

/-- **Compact operators are limits of prescribed rank-one operators.** Let `H` be a Hilbert space,
`Y` an inner product space, `A` a set of bounded functionals separating the points of `H`, and `D` a
dense subset of `Y`. If a subspace `S` of the bounded operators `H → Y` contains the rank-one
operators `x ↦ ℓ x • y` for `ℓ ∈ A` and `y ∈ D`, then every compact operator `H → Y` lies in the
operator-norm closure of `S`. -/
theorem IsCompactOperator.mem_topologicalClosure_of_smulRight_mem {Y : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] {K : H →L[𝕜] Y} (hK : IsCompactOperator K)
    {A : Set (StrongDual 𝕜 H)} (hA : ∀ x, (∀ ℓ ∈ A, ℓ x = 0) → x = 0) {D : Set Y} (hD : Dense D)
    {S : Submodule 𝕜 (H →L[𝕜] Y)} (hS : ∀ ℓ ∈ A, ∀ y ∈ D, ℓ.smulRight y ∈ S) :
    K ∈ S.topologicalClosure := by
  -- The closure of `S` contains `ℓ(·) y` for `ℓ ∈ A` and every `y`, by density of `D`, and then
  -- for every bounded functional `ℓ`, since `A` separates points.
  have hA' (ℓ : StrongDual 𝕜 H) (hℓ : ℓ ∈ A) (y : Y) : ℓ.smulRight y ∈ S.topologicalClosure :=
    hD.induction (P := fun y ↦ ℓ.smulRight y ∈ S.topologicalClosure)
      (fun y hy ↦ S.le_topologicalClosure (hS ℓ hℓ y hy))
      (S.isClosed_topologicalClosure.preimage (StrongDual.smulRightL 𝕜 H Y ℓ).continuous) y
  have hrank (ℓ : StrongDual 𝕜 H) (y : Y) : ℓ.smulRight y ∈ S.topologicalClosure := by
    set L : StrongDual 𝕜 H →L[𝕜] H →L[𝕜] Y := (StrongDual.smulRightL 𝕜 H Y).flip y
    have htop : S.topologicalClosure.comap L.toLinearMap = ⊤ :=
      Submodule.eq_top_of_isClosed_of_forall_apply_eq_zero
        (S.isClosed_topologicalClosure.preimage L.continuous) fun x hx ↦
          hA x fun ℓ hℓ ↦ hx ℓ (hA' ℓ hℓ y)
    exact (Submodule.eq_top_iff'.1 htop ℓ :)
  -- `K` is within `ε` of `x ↦ ∑ᵢ ⟪eᵢ, K x⟫ eᵢ` for some `eᵢ`.
  refine S.isClosed_topologicalClosure.closure_subset (Metric.mem_closure_iff.2 fun ε hε ↦ ?_)
  obtain ⟨k, e, -, -, hKe⟩ :=
    hK.exists_orthonormal_norm_sub_sum_inner_smul_le (D := ⊤) dense_univ (half_pos hε)
  refine ⟨∑ i, (innerSL 𝕜 (e i) ∘L K).smulRight (e i), sum_mem fun i _ ↦ hrank _ _, ?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ (half_pos hε).le fun x ↦ ?_)
    (half_lt_self hε)
  simpa using hKe x

/-- **Compact operators between completions are limits of extensions.** Let `R : D → H` and
`R' : D' → Y` be linear maps into Hilbert spaces, let `A` be a set of bounded functionals
separating the points of the closure `X` of the range of `R`, and let `𝒬` be a subspace of the
linear maps `D → D'`. Suppose that for `ℓ ∈ A` and `w ∈ D'` the rank-one map `u ↦ ℓ (R u) • w` lies
in `𝒬`. Then every compact operator from `X` to the closure of the range of `R'` is an operator-norm
limit of extensions of maps in `𝒬` (`LinearMap.rangeClosureExtension`). -/
theorem IsCompactOperator.mem_closure_rangeClosureExtension {Y D D' : Type*}
    [NormedAddCommGroup Y] [InnerProductSpace 𝕜 Y] [CompleteSpace Y] [AddCommGroup D] [Module 𝕜 D]
    [AddCommGroup D'] [Module 𝕜 D'] {R : D →ₗ[𝕜] H} {R' : D' →ₗ[𝕜] Y}
    {K : R.rangeClosure →L[𝕜] R'.rangeClosure} (hK : IsCompactOperator K)
    {A : Set (StrongDual 𝕜 R.rangeClosure)} (hA : ∀ x, (∀ ℓ ∈ A, ℓ x = 0) → x = 0)
    {𝒬 : Submodule 𝕜 (D →ₗ[𝕜] D')}
    (h𝒬 : ∀ ℓ ∈ A, ∀ w, ∃ Q ∈ 𝒬, ∀ u, Q u = ℓ (R.toRangeClosure u) • w) :
    K ∈ closure ((fun Q ↦ R.rangeClosureExtension R' Q) '' (𝒬 : Set (D →ₗ[𝕜] D'))) := by
  -- The subspace `S` of the bounded operators given on the range of `R` by maps in `𝒬`.
  let S : Submodule 𝕜 (R.rangeClosure →L[𝕜] R'.rangeClosure) :=
    { carrier := {T | ∃ Q ∈ 𝒬, ∀ u, T (R.toRangeClosure u) = R'.toRangeClosure (Q u)}
      add_mem' := fun ⟨Q, hQ, h⟩ ⟨P, hP, h'⟩ ↦
        ⟨Q + P, add_mem hQ hP, fun u ↦ by simp [h, h']⟩
      zero_mem' := ⟨0, zero_mem _, fun u ↦ by simp⟩
      smul_mem' := fun a _ ⟨Q, hQ, h⟩ ↦ ⟨a • Q, 𝒬.smul_mem a hQ, fun u ↦ by simp [h]⟩ }
  have hKS : K ∈ S.topologicalClosure :=
    hK.mem_topologicalClosure_of_smulRight_mem hA R'.denseRange_toRangeClosure (by
      rintro ℓ hℓ _ ⟨w, rfl⟩
      obtain ⟨Q, hQ, h⟩ := h𝒬 ℓ hℓ w
      exact ⟨Q, hQ, fun u ↦ by simp [h]⟩)
  refine closure_mono ?_ hKS
  rintro T ⟨Q, hQ, h⟩
  exact ⟨Q, hQ, LinearMap.rangeClosureExtension_eq _ h⟩

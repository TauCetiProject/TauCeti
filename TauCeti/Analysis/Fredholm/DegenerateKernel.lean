/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Operator.Fredholm.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.L2
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Index
import TauCeti.Analysis.Fredholm.Compatibility
import TauCeti.Analysis.Fredholm.FiniteRank

/-!
# Integral equations with degenerate kernels

A **degenerate** (or separable) kernel is a finite sum `k(x, y) = ∑ⱼ fⱼ(x) conj (gⱼ(y))`. Its
integral operator on `L²` is `K u = ∑ⱼ ⟪gⱼ, u⟫ fⱼ`, a finite sum of the rank-one operators
`InnerProductSpace.rankOne 𝕜 (f j) (g j)`, with the inner product conjugate-linear in its first
argument. This file treats the equation of the second kind

`u + K u = h`

on an arbitrary inner product space `E` over `𝕜 = ℝ` or `ℂ`, for vectors `f, g : ι → E` indexed by a
finite type, and identifies `K` with the integral operator of the kernel when `E = L²`.

The equation reduces to a linear system of size `#ι`. Writing `cᵢ = ⟪gᵢ, u⟫`, a vector `u` solves
it exactly when `c` solves

`cᵢ + ∑ⱼ ⟪gᵢ, fⱼ⟫ cⱼ = ⟪gᵢ, h⟫`,

and then `u = h - ∑ⱼ cⱼ fⱼ`; conversely every solution `c` of the system arises this way
(`TauCeti.one_add_sum_rankOne_apply_eq_and_iff`). The matrix of the system is `1 + G` with
`Gᵢⱼ = ⟪gᵢ, fⱼ⟫`. Hence `u + K u = h` is solvable exactly when the system is
(`TauCeti.mem_range_one_add_sum_rankOne_iff`), the homogeneous equation has as many independent
solutions as the homogeneous system (`TauCeti.finrank_ker_one_add_sum_rankOne`), and `1 + K` is
bijective exactly when `det (1 + G) ≠ 0` (`TauCeti.bijective_one_add_sum_rankOne_iff`).

The operator `1 + K` is Fredholm of index zero (`TauCeti.index_one_add_sum_rankOne`), since `K` has
finite rank; no completeness is needed. On a Hilbert space the adjoint of `1 + K` is
`1 + ∑ⱼ rankOne (g j) (f j)`, an operator of the same form, and the compatibility conditions read:
`u + K u = h` is solvable exactly when `⟪z, h⟫ = 0` for every solution `z` of the adjoint
homogeneous equation `z + ∑ⱼ ⟪fⱼ, z⟫ gⱼ = 0`
(`TauCeti.mem_range_one_add_sum_rankOne_iff_forall_inner_eq_zero`). This holds on every inner
product space, by passing to the finite-dimensional span of `h`, the `fⱼ` and the `gⱼ`.

For `f : ι → L²(μ)` and `g : ι → L²(ν)`, the operator `∑ⱼ rankOne (f j) (g j)` is the integral
operator `TauCeti.integralOperatorL2` of the kernel `∑ⱼ fⱼ ⊗ conj gⱼ`
(`TauCeti.integralOperatorL2_sum_prodMul_star`), so it computes
`x ↦ ∫ y, (∑ⱼ fⱼ(x) conj (gⱼ(y))) u(y) dν` almost everywhere
(`TauCeti.sum_rankOne_apply_ae_eq_integral`). No continuity is assumed of the functions `fⱼ`,
`gⱼ` or of the kernel, and its norm is at most `∑ⱼ ‖fⱼ‖₂ ‖gⱼ‖₂` (`TauCeti.norm_sum_rankOne_le`).

## Main results

* `TauCeti.one_add_sum_rankOne_apply_eq_and_iff`: the reduction of `u + K u = h` to the linear
  system `(1 + G) c = (⟪gᵢ, h⟫)ᵢ`.
* `TauCeti.mem_range_one_add_sum_rankOne_iff`, `TauCeti.finrank_ker_one_add_sum_rankOne`,
  `TauCeti.bijective_one_add_sum_rankOne_iff`: solvability, the homogeneous solutions and unique
  solvability, read from the system.
* `TauCeti.isFredholm_one_add_sum_rankOne`, `TauCeti.index_one_add_sum_rankOne`: `1 + K` is
  Fredholm of index zero.
* `TauCeti.mem_range_one_add_sum_rankOne_iff_forall_inner_eq_zero`: the compatibility conditions.
* `TauCeti.sum_rankOne_apply_ae_eq_integral`: on `L²`, `K` is integration against the degenerate
  kernel.

## References

* R. Kress, *Linear Integral Equations*, 3rd ed., Springer, 2014, §11.1 (degenerate kernels).
* R. Courant and D. Hilbert, *Methods of Mathematical Physics*, vol. I, Interscience, 1953,
  Chapter III, §2.
-/

public section

open Module Filter MeasureTheory InnerProductSpace
open scoped InnerProductSpace ComplexConjugate Matrix

namespace TauCeti

variable {𝕜 E F ι : Type*} [RCLike 𝕜] [Fintype ι]

section Seminormed

variable [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E]
variable [SeminormedAddCommGroup F] [InnerProductSpace 𝕜 F]

/-- The degenerate operator `u ↦ ∑ⱼ ⟪gⱼ, u⟫ fⱼ` has norm at most `∑ⱼ ‖fⱼ‖ ‖gⱼ‖`. -/
theorem norm_sum_rankOne_le (f : ι → E) (g : ι → F) :
    ‖∑ j, rankOne 𝕜 (f j) (g j)‖ ≤ ∑ j, ‖f j‖ * ‖g j‖ :=
  (norm_sum_le _ _).trans_eq (by simp)

/-- The degenerate operator `u ↦ ∑ⱼ ⟪gⱼ, u⟫ fⱼ` takes values in the span of the `fⱼ`. -/
theorem range_sum_rankOne_le (f : ι → E) (g : ι → F) :
    LinearMap.range ((∑ j, rankOne 𝕜 (f j) (g j) : F →L[𝕜] E) : F →ₗ[𝕜] E) ≤
      Submodule.span 𝕜 (Set.range f) := by
  rintro _ ⟨u, rfl⟩
  simpa using Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ (⟪g j, u⟫_𝕜) (Submodule.subset_span (Set.mem_range_self j))

/-- The degenerate operator `u ↦ ∑ⱼ ⟪gⱼ, u⟫ fⱼ` has finite rank. -/
theorem hasFiniteRange_sum_rankOne (f : ι → E) (g : ι → F) :
    LinearMap.HasFiniteRange ((∑ j, rankOne 𝕜 (f j) (g j) : F →L[𝕜] E) : F →ₗ[𝕜] E) :=
  (Submodule.fg_span (Set.finite_range f)).of_le (range_sum_rankOne_le f g)

variable [DecidableEq ι]

/-- **Reduction of a degenerate-kernel equation to a linear system.** Let
`K u = ∑ⱼ ⟪gⱼ, u⟫ fⱼ`. A vector `u` solves `u + K u = h` with coefficients `cᵢ = ⟪gᵢ, u⟫` exactly
when `c` solves the linear system `cᵢ + ∑ⱼ ⟪gᵢ, fⱼ⟫ cⱼ = ⟪gᵢ, h⟫` and `u = h - ∑ⱼ cⱼ fⱼ`. So
`u ↦ (⟪gᵢ, u⟫)ᵢ` and `c ↦ h - ∑ⱼ cⱼ fⱼ` are inverse bijections between the solutions of the
equation and those of the system. -/
theorem one_add_sum_rankOne_apply_eq_and_iff (f g : ι → E) {u h : E} {c : ι → 𝕜} :
    ((1 + ∑ j, rankOne 𝕜 (f j) (g j)) u = h ∧ (fun i ↦ ⟪g i, u⟫_𝕜) = c) ↔
      (1 + Matrix.of fun i j ↦ ⟪g i, f j⟫_𝕜) *ᵥ c = (fun i ↦ ⟪g i, h⟫_𝕜) ∧
        u = h - ∑ j, c j • f j := by
  have hK : ∀ v : E, (1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) v =
      v + ∑ j, ⟪g j, v⟫_𝕜 • f j := fun v ↦ by simp
  have hM : ∀ d : ι → 𝕜, ∀ i, ((1 + Matrix.of fun i j ↦ ⟪g i, f j⟫_𝕜) *ᵥ d) i =
      d i + ∑ j, ⟪g i, f j⟫_𝕜 * d j := fun d i ↦ by
    rw [Matrix.add_mulVec, Matrix.one_mulVec]
    simp [Matrix.mulVec, dotProduct]
  rw [hK]
  constructor
  · -- Pairing `u + ∑ⱼ cⱼ fⱼ = h` with `gᵢ` gives the `i`-th equation of the system.
    rintro ⟨hu, rfl⟩
    refine ⟨funext fun i ↦ ?_, eq_sub_of_add_eq hu⟩
    rw [hM, ← hu]
    simp [inner_add_right, inner_sum, inner_smul_right, mul_comm]
  · -- The `i`-th equation of the system says that `h - ∑ⱼ cⱼ fⱼ` has coefficient `cᵢ`.
    rintro ⟨hc, rfl⟩
    have hu : ∀ i, ⟪g i, h - ∑ j, c j • f j⟫_𝕜 = c i := fun i ↦ by
      rw [inner_sub_right, inner_sum, ← congrFun hc i, hM]
      simp [inner_smul_right, mul_comm]
    simp [hu]

/-- **Solvability of a degenerate-kernel equation.** `u + K u = h`, with
`K u = ∑ⱼ ⟪gⱼ, u⟫ fⱼ`, has a solution exactly when the linear system
`cᵢ + ∑ⱼ ⟪gᵢ, fⱼ⟫ cⱼ = ⟪gᵢ, h⟫` has one. -/
theorem mem_range_one_add_sum_rankOne_iff (f g : ι → E) {h : E} :
    h ∈ LinearMap.range ((1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) : E →ₗ[𝕜] E) ↔
      ∃ c, (1 + Matrix.of fun i j ↦ ⟪g i, f j⟫_𝕜) *ᵥ c = fun i ↦ ⟪g i, h⟫_𝕜 := by
  constructor
  · rintro ⟨u, hu⟩
    exact ⟨_, ((one_add_sum_rankOne_apply_eq_and_iff f g).1 ⟨hu, rfl⟩).1⟩
  · rintro ⟨c, hc⟩
    exact ⟨_, ((one_add_sum_rankOne_apply_eq_and_iff f g).2 ⟨hc, rfl⟩).1⟩

/-- The homogeneous equation `u + ∑ⱼ ⟪gⱼ, u⟫ fⱼ = 0` has as many linearly independent solutions as
the homogeneous system `cᵢ + ∑ⱼ ⟪gᵢ, fⱼ⟫ cⱼ = 0`: `u ↦ (⟪gᵢ, u⟫)ᵢ` is a linear isomorphism
between the two solution spaces, with inverse `c ↦ -∑ⱼ cⱼ fⱼ`. -/
theorem finrank_ker_one_add_sum_rankOne (f g : ι → E) :
    finrank 𝕜 (LinearMap.ker ((1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) : E →ₗ[𝕜] E)) =
      finrank 𝕜 (LinearMap.ker (1 + Matrix.of fun i j ↦ ⟪g i, f j⟫_𝕜).mulVecLin) := by
  set M := 1 + Matrix.of fun i j ↦ ⟪g i, f j⟫_𝕜
  -- The coefficient map `u ↦ (⟪gᵢ, u⟫)ᵢ` and the reconstruction `c ↦ -∑ⱼ cⱼ fⱼ`.
  let B : E →ₗ[𝕜] ι → 𝕜 := LinearMap.pi fun i ↦ innerₛₗ 𝕜 (g i)
  let A : (ι → 𝕜) →ₗ[𝕜] E := -Fintype.linearCombination 𝕜 f
  -- The homogeneous case of `one_add_sum_rankOne_apply_eq_and_iff`, in terms of `B` and `A`.
  have hmem : ∀ u c, ((1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) u = 0 ∧ B u = c) ↔
      (M.mulVecLin c = 0 ∧ u = A c) := fun u c ↦ by
    have hb : (fun i ↦ ⟪g i, (0 : E)⟫_𝕜) = 0 := funext fun _ ↦ inner_zero_right _
    have hA : A c = 0 - ∑ j, c j • f j := by simp [A, Fintype.linearCombination_apply]
    rw [Matrix.mulVecLin_apply, hA, ← hb]
    exact one_add_sum_rankOne_apply_eq_and_iff f g
  have hB : ∀ u ∈ LinearMap.ker ((1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) : E →ₗ[𝕜] E),
      B u ∈ LinearMap.ker M.mulVecLin := fun u hu ↦ ((hmem u _).1 ⟨hu, rfl⟩).1
  have hA : ∀ c ∈ LinearMap.ker M.mulVecLin,
      A c ∈ LinearMap.ker ((1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) : E →ₗ[𝕜] E) :=
    fun c hc ↦ ((hmem _ c).2 ⟨hc, rfl⟩).1
  refine LinearEquiv.finrank_eq (LinearEquiv.ofLinearMap (B.restrict hB) (A.restrict hA) ?_ ?_)
  · ext c : 2
    exact ((hmem _ c).2 ⟨c.property, rfl⟩).2
  · ext u : 2
    exact ((hmem u _).1 ⟨u.property, rfl⟩).2.symm

/-- **Fredholm's criterion for degenerate kernels.** `u ↦ u + ∑ⱼ ⟪gⱼ, u⟫ fⱼ` is bijective exactly
when the matrix `1 + G`, `Gᵢⱼ = ⟪gᵢ, fⱼ⟫`, has nonzero determinant. -/
theorem bijective_one_add_sum_rankOne_iff (f g : ι → E) :
    Function.Bijective (1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) ↔
      (1 + Matrix.of fun i j ↦ ⟪g i, f j⟫_𝕜).det ≠ 0 := by
  set M := 1 + Matrix.of fun i j ↦ ⟪g i, f j⟫_𝕜
  rw [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det]
  constructor
  · -- A null vector `c` of `1 + G` gives the solution `-∑ⱼ cⱼ fⱼ` of the homogeneous equation,
    -- whose coefficients are `c`.
    refine fun hT ↦ Matrix.mulVec_injective_iff_isUnit.1 fun c c' hcc' ↦ ?_
    rw [← sub_eq_zero, ← Matrix.mulVec_sub] at hcc'
    have hc : M *ᵥ (c - c') = fun i ↦ ⟪g i, (0 : E)⟫_𝕜 := by simpa [Pi.zero_def] using hcc'
    obtain ⟨hu, hcu⟩ := (one_add_sum_rankOne_apply_eq_and_iff f g).2 ⟨hc, rfl⟩
    rw [← sub_eq_zero, ← hcu, hT.1 (hu.trans (map_zero _).symm)]
    simp [Pi.zero_def]
  · intro hM
    refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun h ↦ ?_⟩
    · obtain ⟨hc, hu'⟩ := (one_add_sum_rankOne_apply_eq_and_iff f g).1 ⟨hu, rfl⟩
      have h0 := Matrix.mulVec_injective_iff_isUnit.2 hM
        (hc.trans ((funext fun _ ↦ inner_zero_right _).trans (Matrix.mulVec_zero M).symm))
      rw [hu']
      simp [congrFun h0]
    · obtain ⟨c, hc⟩ := Matrix.mulVec_surjective_iff_isUnit.2 hM fun i ↦ ⟪g i, h⟫_𝕜
      exact ⟨_, ((one_add_sum_rankOne_apply_eq_and_iff f g).2 ⟨hc, rfl⟩).1⟩

end Seminormed

section Normed

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- `u ↦ u + ∑ⱼ ⟪gⱼ, u⟫ fⱼ` is a Fredholm operator, as a finite-rank perturbation of the
identity. -/
theorem isFredholm_one_add_sum_rankOne (f g : ι → E) :
    (1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E).IsFredholm :=
  ContinuousLinearMap.IsFredholm.id.add_hasFiniteRange (hasFiniteRange_sum_rankOne f g)

/-- `u ↦ u + ∑ⱼ ⟪gⱼ, u⟫ fⱼ` has Fredholm index zero: the homogeneous equation and the
compatibility conditions are equal in number. -/
@[simp]
theorem index_one_add_sum_rankOne (f g : ι → E) :
    (1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E).index = 0 := by
  rw [ContinuousLinearMap.one_def, ContinuousLinearMap.index_add_of_hasFiniteRange
    ContinuousLinearMap.IsFredholm.id (hasFiniteRange_sum_rankOne f g),
    ContinuousLinearMap.index_id]

/-- The compatibility conditions on a Hilbert space, where they are those of
`ContinuousLinearMap.mem_range_iff_forall_mem_ker_adjoint_inner_eq_zero`, the adjoint of
`1 + ∑ⱼ rankOne (f j) (g j)` being `1 + ∑ⱼ rankOne (g j) (f j)`. -/
private theorem mem_range_one_add_sum_rankOne_iff_of_completeSpace [CompleteSpace E]
    (f g : ι → E) {h : E} :
    h ∈ LinearMap.range ((1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) : E →ₗ[𝕜] E) ↔
      ∀ z : E, z + ∑ j, ⟪f j, z⟫_𝕜 • g j = 0 → ⟪z, h⟫_𝕜 = 0 := by
  rw [ContinuousLinearMap.mem_range_iff_forall_mem_ker_adjoint_inner_eq_zero _
    (isFredholm_one_add_sum_rankOne f g).isClosed_range]
  simp [map_sum, ContinuousLinearMap.adjoint_one, adjoint_rankOne]

/-- **Compatibility conditions for a degenerate-kernel equation.** `u + ∑ⱼ ⟪gⱼ, u⟫ fⱼ = h` is
solvable exactly when `⟪z, h⟫ = 0` for every solution `z` of the adjoint homogeneous equation
`z + ∑ⱼ ⟪fⱼ, z⟫ gⱼ = 0`. The space need not be complete. -/
theorem mem_range_one_add_sum_rankOne_iff_forall_inner_eq_zero (f g : ι → E) {h : E} :
    h ∈ LinearMap.range ((1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) : E →ₗ[𝕜] E) ↔
      ∀ z : E, z + ∑ j, ⟪f j, z⟫_𝕜 • g j = 0 → ⟪z, h⟫_𝕜 = 0 := by
  constructor
  · -- `⟪z, u + K u⟫ = ⟪z + K† z, u⟫`.
    rintro ⟨u, rfl⟩ z hz
    calc ⟪z, (1 + ∑ j, rankOne 𝕜 (f j) (g j) : E →L[𝕜] E) u⟫_𝕜
        = ⟪z + ∑ j, ⟪f j, z⟫_𝕜 • g j, u⟫_𝕜 := by
          simp [inner_add_left, inner_add_right, sum_inner, inner_sum, inner_smul_left,
            inner_smul_right, mul_comm]
      _ = 0 := by rw [hz, inner_zero_left]
  · -- Pass to the finite-dimensional, hence complete, span `W` of `h`, the `fⱼ` and the `gⱼ`,
    -- which is invariant under `1 + K` and contains every solution of the adjoint equation.
    intro H
    let W : Submodule 𝕜 E := Submodule.span 𝕜 (insert h (Set.range f ∪ Set.range g))
    have : FiniteDimensional 𝕜 W := FiniteDimensional.span_of_finite 𝕜
      (((Set.finite_range f).union (Set.finite_range g)).insert h)
    have hh : h ∈ W := Submodule.subset_span (Set.mem_insert _ _)
    have hf : ∀ j, f j ∈ W := fun j ↦
      Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inl (Set.mem_range_self j)))
    have hg : ∀ j, g j ∈ W := fun j ↦
      Submodule.subset_span (Set.mem_insert_of_mem _ (Or.inr (Set.mem_range_self j)))
    obtain ⟨u, hu⟩ := (mem_range_one_add_sum_rankOne_iff_of_completeSpace
      (fun j ↦ (⟨f j, hf j⟩ : W)) (fun j ↦ ⟨g j, hg j⟩) (h := ⟨h, hh⟩)).2 fun z hz ↦ by
        rw [Submodule.coe_inner]
        exact H z (by simpa using congrArg ((↑) : W → E) hz)
    exact ⟨u, by simpa using congrArg ((↑) : W → E) hu⟩

end Normed

/-! ### Degenerate kernels on `L²` -/

section L2

variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  {μ : Measure α} {ν : Measure β} [SFinite ν]

/-- The integral operator of the degenerate kernel `∑ⱼ fⱼ ⊗ conj gⱼ` is the finite-rank operator
`u ↦ ∑ⱼ ⟪gⱼ, u⟫ fⱼ`. -/
theorem integralOperatorL2_sum_prodMul_star (f : ι → Lp 𝕜 2 μ) (g : ι → Lp 𝕜 2 ν) :
    integralOperatorL2 μ ν (∑ j, Lp.prodMul (f j) (star (g j))) = ∑ j, rankOne 𝕜 (f j) (g j) := by
  simp [integralOperatorL2_prodMul_star]

/-- The operator `u ↦ ∑ⱼ ⟪gⱼ, u⟫ fⱼ` on `L²` is integration against the degenerate kernel
`∑ⱼ fⱼ(x) conj (gⱼ(y))`, almost everywhere. -/
theorem sum_rankOne_apply_ae_eq_integral (f : ι → Lp 𝕜 2 μ) (g : ι → Lp 𝕜 2 ν)
    (u : Lp 𝕜 2 ν) :
    (∑ j, rankOne 𝕜 (f j) (g j)) u =ᵐ[μ]
      fun x ↦ ∫ y, (∑ j, f j x * conj (g j y)) * u y ∂ν := by
  rw [← integralOperatorL2_sum_prodMul_star]
  -- The kernel is the pointwise sum of the products `fⱼ(x) conj (gⱼ(y))` for almost every `x`,
  -- for almost every `y`.
  have hK : ∀ᵐ z ∂μ.prod ν, (∑ j, Lp.prodMul (f j) (star (g j))) z =
      ∑ j, f j z.1 * conj (g j z.2) := by
    filter_upwards [Lp.coeFn_finsetSum Finset.univ fun j ↦ Lp.prodMul (f j) (star (g j)),
      ae_all_iff.2 fun j ↦ Lp.coeFn_prodMul (f j) (star (g j)),
      ae_all_iff.2 fun j ↦ (Measure.quasiMeasurePreserving_snd (μ := μ) (ν := ν)).ae
        (Lp.coeFn_star (g j))] with z hz hprod hstar
    rw [hz, Finset.sum_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hprod j, hstar j, Pi.star_apply, RCLike.star_def]
  filter_upwards [coeFn_integralOperatorL2 (∑ j, Lp.prodMul (f j) (star (g j))) u,
    Measure.ae_ae_of_ae_prod hK] with x hx hKx
  rw [hx]
  refine integral_congr_ae ?_
  filter_upwards [hKx] with y hy
  rw [hy]

end L2

end TauCeti

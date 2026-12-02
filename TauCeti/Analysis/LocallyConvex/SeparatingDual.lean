/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# Spaces with separating dual

On any topological vector space `E` over a topological field `𝕜` with separating dual
(`SeparatingDual 𝕜 E`), Mathlib's `Algebra.IsCentral.instContinuousLinearMap` establishes that
`E →L[𝕜] E` is a central `𝕜`-algebra. Equivalently, an operator `T : E →L[𝕜] E` commutes with every
continuous linear operator on `E` if and only if it is a scalar multiple of the identity
(`ContinuousLinearMap.commute_forall_iff`). In particular this applies to every normed space over
`ℝ` or `ℂ`.

Moreover, any evaluation-like map recovering continuous linear functionals is injective
(`TauCeti.injective_of_forall_apply_eq`). When `2` is invertible in `𝕜`, a vector that a
continuous linear involution negates is normalized by a continuous functional that the involution
also negates (`SeparatingDual.exists_eq_one_and_apply_eq_neg_of_involutive`).

A basis `B` of the continuous dual whose covectors are dual to vectors `vᵢ` expands every covector
`y` as `∑ⱼ y(vⱼ) Bⱼ` (`Module.Basis.sum_apply_smul_self_eq_of_dual`) and, when the dual separates
points, every vector `ξ` as `∑ᵢ Bᵢ(ξ) vᵢ` (`Module.Basis.sum_apply_smul_eq_of_dual`).
-/

public section

namespace ContinuousLinearMap

section

variable {𝕜 E : Type*} [Field 𝕜] [AddCommGroup E] [TopologicalSpace 𝕜] [TopologicalSpace E]
  [IsTopologicalRing 𝕜] [Module 𝕜 E] [SeparatingDual 𝕜 E] [IsTopologicalAddGroup E]
  [ContinuousSMul 𝕜 E]

/-- An operator on a topological vector space with separating dual commutes with every continuous
linear operator if and only if it is a scalar multiple of the identity. -/
theorem commute_forall_iff {T : E →L[𝕜] E} :
    (∀ a : E →L[𝕜] E, Commute T a) ↔ ∃ c : 𝕜, T = c • 1 := by
  have hmem : (∀ a : E →L[𝕜] E, Commute T a) ↔ T ∈ Subalgebra.center 𝕜 (E →L[𝕜] E) := by
    rw [Subalgebra.mem_center_iff]
    exact forall_congr' fun _ => by simp [Commute, SemiconjBy, eq_comm]
  rw [hmem, Algebra.IsCentral.mem_center_iff (K := 𝕜)]
  exact exists_congr fun _ => by simp [Algebra.algebraMap_eq_smul_one]

end

end ContinuousLinearMap

namespace SeparatingDual

variable {𝕜 E : Type*} [Field 𝕜] [Invertible (2 : 𝕜)] [AddCommGroup E] [TopologicalSpace 𝕜]
  [TopologicalSpace E] [IsTopologicalRing 𝕜] [Module 𝕜 E] [SeparatingDual 𝕜 E]

/-- When `2` is invertible in `𝕜`, a vector `v ≠ 0` that a continuous linear involution `σ`
negates is normalized by a continuous functional `ℓ` that `σ` also negates: `ℓ v = 1` and
`ℓ ∘ σ = -ℓ`. The functional is the average `½ (ℓ₀ - ℓ₀ ∘ σ)` of any `ℓ₀` with `ℓ₀ v = 1`. -/
theorem exists_eq_one_and_apply_eq_neg_of_involutive {σ : E →L[𝕜] E}
    (hσ : Function.Involutive σ) {v : E} (hv0 : v ≠ 0) (hσv : σ v = -v) :
    ∃ ℓ : StrongDual 𝕜 E, ℓ v = 1 ∧ ∀ x, ℓ (σ x) = -ℓ x := by
  obtain ⟨ℓ₀, hℓ₀⟩ := exists_eq_one (R := 𝕜) hv0
  refine ⟨(⅟2 : 𝕜) • (ℓ₀ - ℓ₀.comp σ), ?_, fun x ↦ ?_⟩
  · simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hσv, map_neg, hℓ₀,
      sub_neg_eq_add, one_add_one_eq_two, smul_eq_mul, invOf_mul_self]
  · simp only [smul_apply, sub_apply, ContinuousLinearMap.comp_apply, hσ x, smul_eq_mul, ← mul_neg,
      neg_sub]

end SeparatingDual

namespace Module.Basis

variable {R E ι : Type*} [CommRing R] [TopologicalSpace R] [IsTopologicalRing R]
  [AddCommGroup E] [TopologicalSpace E] [Module R E] [Fintype ι] [DecidableEq ι]

/-- **A basis of the continuous dual expands covectors.** If the covectors of a basis `B` of the
continuous dual are dual to the vectors `vᵢ`, then `∑ⱼ y(vⱼ) Bⱼ = y`. -/
theorem sum_apply_smul_self_eq_of_dual (B : Basis ι R (StrongDual R E)) {v : ι → E}
    (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) (y : StrongDual R E) :
    ∑ j, y (v j) • B j = y := by
  -- The values of a covector on the `vⱼ` are its coordinates in `B`.
  have hcoord (j : ι) : y (v j) = B.repr y j := by
    conv_lhs => rw [← B.sum_repr y]
    simp [-Module.Basis.sum_repr, hB]
  simp only [hcoord, B.sum_repr]

/-- **A basis of the continuous dual expands vectors.** If continuous functionals separate points
and the covectors of a basis `B` of the continuous dual are dual to the vectors `vᵢ`, then
`∑ᵢ Bᵢ(ξ) vᵢ = ξ`. -/
theorem sum_apply_smul_eq_of_dual [SeparatingDual R E] (B : Basis ι R (StrongDual R E))
    {v : ι → E} (hB : ∀ i j, B j (v i) = if i = j then 1 else 0) (ξ : E) :
    ∑ i, B i ξ • v i = ξ := by
  -- Both sides take the same value on every covector `y = ∑ⱼ y(vⱼ) Bⱼ`.
  rw [← sub_eq_zero]
  refine SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := R) fun y ↦ ?_
  have hy := congrArg (fun z : StrongDual R E ↦ z ξ) (B.sum_apply_smul_self_eq_of_dual hB y)
  simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul] at hy
  simp [map_sum, mul_comm, hy]

end Module.Basis

namespace TauCeti

/-- Any map `ev : E → H` into a family of `𝕜`-valued functions on `G` that recovers every
`φ : StrongDual 𝕜 E` along some map `p : StrongDual 𝕜 E → G` is injective when continuous
functionals separate points of `E`. -/
theorem injective_of_forall_apply_eq {𝕜 E G H : Type*} [Ring 𝕜] [TopologicalSpace 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E] [SeparatingDual 𝕜 E] [FunLike H G 𝕜]
    {ev : E → H} {p : StrongDual 𝕜 E → G}
    (hev : ∀ x (φ : StrongDual 𝕜 E), ev x (p φ) = φ x) :
    Function.Injective ev := fun x y hxy ↦
  (SeparatingDual.eq_iff_forall_dual_eq (R := 𝕜)).2 fun φ ↦ by
    rw [← hev x φ, ← hev y φ, hxy]

end TauCeti

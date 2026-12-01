/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Algebra.Module.Submodule.Union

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

Over an infinite field, a single continuous functional is nonzero at each of finitely many
nonzero vectors (`SeparatingDual.exists_forall_apply_ne_zero`) and separates a point from each
point of a finite set avoiding it (`SeparatingDual.exists_separating_of_notMem`), and a finite
linearly independent family has continuous coordinate functionals
(`LinearIndependent.exists_strongDual_apply_sum_smul_eq`). These are the continuous counterparts
of `Module.exists_dual_forall_apply_ne_zero` and of the coordinate functionals of a basis.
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

section Field

variable {𝕜 E : Type*} [Field 𝕜] [TopologicalSpace 𝕜] [IsTopologicalRing 𝕜] [AddCommGroup E]
  [TopologicalSpace E] [Module 𝕜 E] [SeparatingDual 𝕜 E]

/-- Over an infinite field, some continuous linear functional is nonzero at each of finitely many
nonzero vectors. This is the continuous counterpart of `Module.exists_dual_forall_apply_ne_zero`.
-/
theorem SeparatingDual.exists_forall_apply_ne_zero [Infinite 𝕜] {ι : Type*} [Finite ι]
    (v : ι → E) (hv : ∀ i, v i ≠ 0) : ∃ f : StrongDual 𝕜 E, ∀ i, f (v i) ≠ 0 := by
  simpa using Module.Dual.exists_forall_ne_zero_of_forall_exists (K := 𝕜) (M := StrongDual 𝕜 E)
    (fun i ↦ (ContinuousLinearMap.coeLM 𝕜).flip (v i))
    fun i ↦ by simpa using exists_ne_zero (R := 𝕜) (hv i)

/-- Over an infinite field, a single continuous linear functional separates a point `p` from each
point of a finite set `s` not containing it. This is the finite-set form of
`SeparatingDual.exists_separating_of_ne`. -/
theorem SeparatingDual.exists_separating_of_notMem [Infinite 𝕜] {s : Set E} (hs : s.Finite)
    {p : E} (hp : p ∉ s) : ∃ f : StrongDual 𝕜 E, ∀ x ∈ s, f x ≠ f p := by
  have := hs.to_subtype
  obtain ⟨f, hf⟩ := SeparatingDual.exists_forall_apply_ne_zero (𝕜 := 𝕜)
    (fun x : s ↦ (x : E) - p) fun x ↦ sub_ne_zero.2 fun h ↦ hp (h ▸ x.property)
  exact ⟨f, fun x hx ↦ sub_ne_zero.1 (by simpa using hf ⟨x, hx⟩)⟩

/-- A finite linearly independent family in a space with separating dual has continuous
coordinate functionals: `ℓ i (∑ j, c j • b j) = c i` for all coefficients `c`. -/
theorem LinearIndependent.exists_strongDual_apply_sum_smul_eq {ι : Type*} [Fintype ι]
    {b : ι → E} (hb : LinearIndependent 𝕜 b) :
    ∃ ℓ : ι → StrongDual 𝕜 E, ∀ i (c : ι → 𝕜), ℓ i (∑ j, c j • b j) = c i := by
  have hsurj := SeparatingDual.dualMap_surjective_iff.2
    (linearIndependent_iff_injective_fintypeLinearCombination.1 hb)
  choose ℓ hℓ using fun i ↦ hsurj (LinearMap.proj i)
  refine ⟨ℓ, fun i c ↦ ?_⟩
  simpa [Fintype.linearCombination_apply] using LinearMap.congr_fun (hℓ i) c

end Field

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

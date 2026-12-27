/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.PerfectPairing.Basic

/-!
# The pairing of a commutative algebra of operators with its space

Let `A` be a commutative algebra of operators on a finite-dimensional vector space `V` over a field
`K`, and let `ℓ : V → K` be a linear functional whose kernel contains no nonzero `A`-stable
subspace: the only `v` with `ℓ (T v) = 0` for all `T ∈ A` is `0`. Then the pairing
`(T, v) ↦ ℓ (T v)` between `A` and `V` is perfect. So `A ≅ V*` and `V ≅ A*`, and
`dim A = dim V`. Neither semisimplicity nor a basis of common eigenvectors is needed.

Commutativity is what makes the radical in `A` vanish: if `ℓ (T v) = 0` for all `v`, then
`ℓ (S (T v)) = ℓ (T (S v)) = 0` for all `S ∈ A`, so `T v = 0` for all `v`.

## Main results

* `Subalgebra.isPerfPair_val_compr₂`: the pairing `(T, v) ↦ ℓ (T v)` is perfect.
* `Subalgebra.span_eq_toSubmodule_of_forall_eq_zero`: a subset `s` of `A` spans `A` linearly as soon
  as the only `v` with `ℓ (T v) = 0` for all `T ∈ s` is `0`.
-/

public section

/-- **A commutative algebra of operators is dual to its space.** If `A` is a commutative algebra of
operators on a finite-dimensional space `V` over a field `K`, and `ℓ : V → K` is a linear functional
such that `ℓ (T v) = 0` for all `T ∈ A` only when `v = 0`, then the pairing `(T, v) ↦ ℓ (T v)` is
perfect. -/
theorem Subalgebra.isPerfPair_val_compr₂ {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (A : Subalgebra K (Module.End K V)) [IsMulCommutative A]
    {ℓ : V →ₗ[K] K} (hℓ : ∀ v : V, (∀ T : A, ℓ (T.val v) = 0) → v = 0) :
    (A.val.toLinearMap.compr₂ ℓ).IsPerfPair := by
  refine .of_injective' ((injective_iff_map_eq_zero _).2 fun T hT ↦ ?_)
    ((injective_iff_map_eq_zero _).2 fun v hv ↦ hℓ v fun T ↦ congr($hv T))
  refine Subtype.ext (LinearMap.ext fun v ↦ hℓ _ fun S ↦ ?_)
  -- `S (T v) = T (S v)`, on which `ℓ` vanishes by assumption
  rw [← mul_apply_eq_comp, setLike_mul_comm S.property T.property]
  exact congr($hT (S.val v))

/-- **Operators that separate vectors span.** Let `A` be a commutative algebra of operators on a
finite-dimensional space `V` over a field `K`, and `ℓ : V → K` a linear functional. If `s ⊆ A` is
such that `ℓ (T v) = 0` for all `T ∈ s` only when `v = 0`, then `s` spans `A` as a vector space,
with no need for products of its elements. -/
theorem Subalgebra.span_eq_toSubmodule_of_forall_eq_zero {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (A : Subalgebra K (Module.End K V)) [IsMulCommutative A]
    {ℓ : V →ₗ[K] K} {s : Set (Module.End K V)} (hs : s ⊆ A)
    (hℓ : ∀ v : V, (∀ T ∈ s, ℓ (T v) = 0) → v = 0) :
    Submodule.span K s = A.toSubmodule := by
  have := A.isPerfPair_val_compr₂ fun v hv ↦ hℓ v fun T hT ↦ hv ⟨T, hs hT⟩
  refine le_antisymm (Submodule.span_le.mpr hs) fun T hT ↦ ?_
  by_contra hTs
  -- a functional on `A` vanishing on `s` but not at `T` is `ℓ (· v)` for some `v`, and `v = 0`
  obtain ⟨f, hfT, hf⟩ := Submodule.exists_le_ker_of_notMem
    (p := (Submodule.span K s).comap A.val.toLinearMap) (v := ⟨T, hT⟩) hTs
  obtain ⟨v, rfl⟩ := (LinearMap.IsPerfPair.bijective_right (A.val.toLinearMap.compr₂ ℓ)).2 f
  obtain rfl := hℓ v fun S hS ↦ hf (x := ⟨S, hs hS⟩) (Submodule.subset_span hS)
  exact hfT (by simp)

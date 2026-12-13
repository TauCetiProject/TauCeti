/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Prod

/-!
# Invariants and coinvariants of the swap of two coordinates

Let `T` be a linear endomorphism of a module `M` that exchanges the two coordinates of `M`
read through a linear equivalence `e : R × R ≃ M`, that is `T (e (a, b)) = e (b, a)`. The
vectors fixed by `T` are the diagonal `e (a, a)`, and the range of `T - 1` is the set of vectors
whose two coordinates sum to zero. So the module of invariants `ker (T - 1)` and the module of
coinvariants `M ⧸ range (T - 1)` are both `R`. This is the computation behind the homology of the
circle with coefficients in the local system of its double cover, on which the generator of the
fundamental group exchanges the two sheets.

## Main results

* `TauCeti.LinearMap.apply_eq_self_iff_of_swap`: a vector is fixed by the swap exactly when its
  two coordinates agree.
* `TauCeti.LinearMap.ker_sub_one_eq_range_of_swap`: the invariants of the swap are the diagonal.
* `TauCeti.LinearMap.range_sub_one_eq_ker_of_swap`: the range of `T - 1` is the kernel of the sum
  of the two coordinates.
* `LinearEquiv.injective_comp_id_prod_id`, `LinearEquiv.surjective_fst_add_snd_comp_symm`: the
  diagonal is injective and the sum of the coordinates is surjective, so both modules above are
  `R`.
-/

public section

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

namespace LinearEquiv

/-- The diagonal of `R × R`, read through `e`, sends `a` to `e (a, a)`. -/
theorem comp_id_prod_id_apply (e : (R × R) ≃ₗ[R] M) (a : R) :
    (e.toLinearMap ∘ₗ (LinearMap.id : R →ₗ[R] R).prod LinearMap.id) a = e (a, a) :=
  by simp

/-- The diagonal of `R × R`, read through `e`, is injective. -/
theorem injective_comp_id_prod_id (e : (R × R) ≃ₗ[R] M) :
    Function.Injective (e.toLinearMap ∘ₗ (LinearMap.id : R →ₗ[R] R).prod LinearMap.id) :=
  fun a b hab ↦ by
    rw [comp_id_prod_id_apply, comp_id_prod_id_apply, e.injective.eq_iff, Prod.mk.injEq] at hab
    exact hab.1

/-- The sum of the two coordinates of `R × R`, read through `e`, is surjective. -/
theorem surjective_fst_add_snd_comp_symm (e : (R × R) ≃ₗ[R] M) :
    Function.Surjective ((LinearMap.fst R R R + LinearMap.snd R R R) ∘ₗ e.symm.toLinearMap) :=
  fun r ↦ ⟨e (r, 0), by simp⟩

end LinearEquiv

namespace TauCeti.LinearMap

variable {e : (R × R) ≃ₗ[R] M} {T : M →ₗ[R] M}

/-- **A vector is fixed by the swap of two coordinates exactly when they agree.** If `T`
exchanges the two coordinates of `M ≃ R × R`, then `T (e (a, b)) = e (a, b)` exactly when
`a = b`. -/
theorem apply_eq_self_iff_of_swap (hT : ∀ a b, T (e (a, b)) = e (b, a)) {a b : R} :
    T (e (a, b)) = e (a, b) ↔ a = b := by
  rw [hT, e.injective.eq_iff, Prod.mk.injEq]
  exact and_iff_right_of_imp Eq.symm

/-- **The invariants of the swap of two coordinates are the diagonal.** If `T` exchanges the two
coordinates of `M ≃ R × R`, the vectors fixed by `T` are the vectors `e (a, a)`. -/
theorem ker_sub_one_eq_range_of_swap (hT : ∀ a b, T (e (a, b)) = e (b, a)) :
    LinearMap.ker (T - 1) =
      LinearMap.range (e.toLinearMap ∘ₗ (LinearMap.id : R →ₗ[R] R).prod LinearMap.id) := by
  ext α
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective α
  rw [LinearMap.mem_ker, LinearMap.sub_apply, one_apply_eq_self, sub_eq_zero,
    apply_eq_self_iff_of_swap hT, LinearMap.mem_range]
  constructor
  · rintro rfl
    exact ⟨a, e.comp_id_prod_id_apply a⟩
  · rintro ⟨c, hc⟩
    rw [e.comp_id_prod_id_apply, e.injective.eq_iff, Prod.mk.injEq] at hc
    exact hc.1.symm.trans hc.2

/-- **The range of `T - 1` for the swap of two coordinates is the kernel of their sum.** If `T`
exchanges the two coordinates of `M ≃ R × R`, a vector is of the form `T z - z` exactly when its
two coordinates sum to zero. -/
theorem range_sub_one_eq_ker_of_swap (hT : ∀ a b, T (e (a, b)) = e (b, a)) :
    LinearMap.range (T - 1) =
      LinearMap.ker ((LinearMap.fst R R R + LinearMap.snd R R R) ∘ₗ e.symm.toLinearMap) := by
  ext α
  obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective α
  simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, e.symm_apply_apply, LinearMap.add_apply, LinearMap.fst_apply,
    LinearMap.snd_apply]
  constructor
  · rintro ⟨z, hz⟩
    obtain ⟨⟨c, d⟩, rfl⟩ := e.surjective z
    rw [LinearMap.sub_apply, hT, one_apply_eq_self, ← map_sub, e.injective.eq_iff,
      Prod.mk_sub_mk, Prod.mk.injEq] at hz
    rw [← hz.1, ← hz.2, sub_add_sub_cancel, sub_self]
  · intro h
    refine ⟨e (0, a), ?_⟩
    rw [LinearMap.sub_apply, hT, one_apply_eq_self, ← map_sub, Prod.mk_sub_mk, sub_zero,
      zero_sub, eq_neg_of_add_eq_zero_right h]

end TauCeti.LinearMap

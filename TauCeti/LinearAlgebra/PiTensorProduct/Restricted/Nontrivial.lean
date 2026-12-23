/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Filter.Cofinite
public import TauCeti.LinearAlgebra.PiTensorProduct.Restricted
import TauCeti.LinearAlgebra.PiTensorProduct.Dual

/-!
# Nonzero pure tensors in the restricted tensor product

Over a field a pure tensor is nonzero exactly when all entries are nonzero.
The reference vectors need only be nonzero almost everywhere. The statement
about varying one component also allows zero references at exceptional places.

## References

* D. Flath, *Decomposition of representations into tensor products*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §2, pp. 180–181,
  for restricted tensor products in the factorization of admissible representations.
-/

public section

noncomputable section

open Filter

namespace TauCeti.RestrictedTensor

variable {ι : Type*} [DecidableEq ι] {W : ι → Type*} {w : ∀ i, W i}

theorem finite_setOf_update_ne {f : ∀ i, W i} (hf : {i | f i ≠ w i}.Finite)
    (j : ι) (x : W j) : {i | Function.update f j x i ≠ w i}.Finite := by
  refine (hf.insert j).subset fun i hi ↦ ?_
  by_cases e : i = j
  · exact Set.mem_insert_iff.mpr (Or.inl e)
  · exact Set.mem_insert_of_mem j (show f i ≠ w i by
      simpa only [Set.mem_ofPred_eq, Function.update_of_ne e] using hi)

section Semiring

variable {R : Type*} [CommSemiring R] [∀ i, AddCommMonoid (W i)] [∀ i, Module R (W i)]

/-- In a nonzero restricted tensor product some pure tensor is nonzero, so
there is an almost equal family whose entries are all nonzero. -/
theorem exists_forall_ne_zero [Nontrivial (RestrictedTensor R W w)] :
    ∃ f : ∀ i, W i, {i | f i ≠ w i}.Finite ∧ ∀ i, f i ≠ 0 := by
  by_contra! h
  have he : (LinearMap.id : RestrictedTensor R W w →ₗ[R] _) = 0 := by
    refine hom_ext_tprod fun f hf ↦ ?_
    obtain ⟨i, hi⟩ := h f hf
    exact tprod_coord_zero f hf i hi
  obtain ⟨x, hx⟩ := exists_ne (0 : RestrictedTensor R W w)
  exact hx (LinearMap.congr_fun he x)

/-- The references of a nonzero restricted product are nonzero almost everywhere. -/
theorem eventually_ne_zero [Nontrivial (RestrictedTensor R W w)] :
    ∀ᶠ i in cofinite, w i ≠ 0 := by
  by_contra h
  apply not_subsingleton (RestrictedTensor R W w)
  apply subsingleton_of_infinite_setOf_ref_eq_zero
  exact fun he ↦ h (eventually_cofinite.mpr (by simpa only [ne_eq, not_not] using he))

variable (R) in
/-- Vary a single entry of a pure tensor linearly. -/
def updateLinear (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) :
    W j →ₗ[R] RestrictedTensor R W w where
  toFun x := tprod R w (Function.update f j x) (finite_setOf_update_ne hf j x)
  map_add' x y := tprod_update_add f j x y _ _ _
  map_smul' c x := tprod_update_smul f j c x _ _

@[simp]
theorem updateLinear_apply (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) (j : ι) (x : W j) :
    updateLinear R f hf j x = tprod R w (Function.update f j x)
      (finite_setOf_update_ne hf j x) :=
  (rfl)

end Semiring

variable {k : Type*} [Field k] [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]

theorem tprod_ne_zero_iff (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite) :
    tprod k w f hf ≠ 0 ↔ ∀ i, f i ≠ 0 := by
  refine ⟨fun h i hi ↦ h (tprod_coord_zero f hf i hi), fun hn h ↦ ?_⟩
  have hw (i : ι) (hi : i ∉ hf.toFinset) : w i ≠ 0 := by
    rw [← show f i = w i from by simpa using hi]
    exact hn i
  rw [tprod_eq_ofFinite f hf hf.toFinset (fun i hi ↦ by simpa using hi)] at h
  exact PiTensorProduct.tprod_ne_zero (R := k) (fun i : hf.toFinset ↦ hn i)
    (ofFinite_injective hf.toFinset hw (h.trans (map_zero _).symm))

theorem updateLinear_injective (f : ∀ i, W i) (hf : {i | f i ≠ w i}.Finite)
    (j : ι) (hn : ∀ i ≠ j, f i ≠ 0) : Function.Injective (updateLinear k f hf j) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [updateLinear_apply] at hx
  by_contra h
  apply (tprod_ne_zero_iff _ _).mpr _ hx
  intro i
  by_cases e : i = j
  · subst i
    simpa using h
  · rw [Function.update_of_ne e]
    exact hn i e

end TauCeti.RestrictedTensor

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.TensorProduct.Finiteness

/-!
# Separating tensors with a flat factor by linear maps

If a family of linear maps `fᵢ : M → Pᵢ` detects zero in `M`, then the maps `fᵢ ⊗ 1` detect zero in
`M ⊗ N` for projective `N` (`TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero`). For flat `N` this
holds if the family is locally finite, that is, if for every `m` only finitely many `fᵢ m` are not
zero, for instance if the family is finite.

## Main results

* `TauCeti.tensor_eq_zero_of_forall_rTensor_eq_zero_of_flat`: separation for flat `N` and a locally
  finite family.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- Tensoring a family of linear maps detecting zero with a flat module preserves zero detection, if
only finitely many of the maps are nonzero on any given element. The maps may take values in any
modules, one for each index. -/
theorem tensor_eq_zero_of_forall_rTensor_eq_zero_of_flat
    {R M N ι : Type*} {P : ι → Type*} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommMonoid N] [Module R N] [Module.Flat R N]
    [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    (f : ∀ i, M →ₗ[R] P i) (hf : ∀ m, (∀ i, f i m = 0) → m = 0)
    (hfin : ∀ m, {i | f i m ≠ 0}.Finite)
    (x : M ⊗[R] N) (hx : ∀ i, (f i).rTensor N x = 0) :
    x = 0 := by
  classical
  obtain ⟨L, hL, hmem⟩ := TensorProduct.exists_finite_submodule_left_of_setFinite {x}
    (Set.finite_singleton x)
  obtain ⟨y, rfl⟩ := hmem (Set.mem_singleton x)
  -- Only finitely many of the maps are nonzero on `L`, and these already detect zero in `L`.
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 hL
  let t : Finset ι := S.biUnion fun m => (hfin m).toFinset
  have ht {i : ι} (hi : i ∉ t) : L ≤ LinearMap.ker (f i) := by
    rw [← hS, Submodule.span_le]
    intro m hm
    by_contra h
    exact hi (Finset.mem_biUnion.2 ⟨m, hm, (hfin m).mem_toFinset.2 h⟩)
  let g : L →ₗ[R] ∀ i : t, P i := LinearMap.pi fun i => f i ∘ₗ L.subtype
  have hg : Function.Injective g := (injective_iff_map_eq_zero g).2 fun m hm =>
    Subtype.ext <| hf m fun i => by
      by_cases hi : i ∈ t
      · exact congrFun hm ⟨i, hi⟩
      · exact ht hi m.property
  have hy : y = 0 := by
    refine Module.Flat.rTensor_preserves_injective_linearMap (M := N) g hg ?_
    have hsum : g = ∑ i : t, LinearMap.single R (fun i : t => P i) i ∘ₗ f i ∘ₗ L.subtype := by
      ext m i
      simp [g, LinearMap.sum_apply, Finset.sum_apply]
    rw [map_zero, hsum, ← LinearMap.coe_rTensorHom, map_sum, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [LinearMap.coe_rTensorHom, LinearMap.rTensor_comp_apply, LinearMap.rTensor_comp_apply, hx i,
      map_zero]
  rw [hy, map_zero]

end TauCeti

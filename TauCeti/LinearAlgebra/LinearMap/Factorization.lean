/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Logic.Function.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Factoring linear maps

A linear map `g` on a semimodule factors through a surjective linear map `f` exactly when `g x`
depends only on `f x`.

Over a division ring, a nonzero linear map sends some line isomorphically onto its
image. Splitting the inclusion of that image factors the identity of the regular
module through the given map, even in infinite dimension.
-/

public section

namespace LinearMap

/-- The identity on a line factors through every nonzero linear map of vector spaces. -/
theorem exists_comp_eq_id_of_ne_zero {D Y Z : Type*} [DivisionRing D]
    [AddCommMonoid Y] [Module D Y] [AddCommMonoid Z] [Module D Z]
    (g : Y →ₗ[D] Z) (hg : g ≠ 0) :
    ∃ (i : D →ₗ[D] Y) (p : Z →ₗ[D] D), p ∘ₗ g ∘ₗ i = id := by
  obtain ⟨y, hy⟩ : ∃ y, g y ≠ 0 := DFunLike.ne_iff.mp hg
  refine ⟨toSpanSingleton D Y y, ?_⟩
  rw [comp_toSpanSingleton]
  let : AddCommGroup Z := Module.addCommMonoidToAddCommGroup D
  exact exists_leftInverse_of_injective _ (ker_toSpanSingleton D hy)

/-- **Factorization through a surjective linear map.** Let `f : M → N` be a surjective linear map of
semimodules. A linear map `g : M → P` has the form `g = r ∘ f` for a linear map `r : N → P` exactly
when `g x` depends only on `f x`. For modules over a ring the condition is `ker f ≤ ker g`; compare
`LinearMap.liftOfSurjective`. -/
theorem exists_comp_eq_iff_factorsThrough {R M N P : Type*} [Semiring R] [AddCommMonoid M]
    [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P] {f : M →ₗ[R] N}
    (hf : Function.Surjective f) {g : M →ₗ[R] P} :
    (∃ r : N →ₗ[R] P, r ∘ₗ f = g) ↔ Function.FactorsThrough g f := by
  refine ⟨fun ⟨r, hr⟩ x y h => by rw [← hr, comp_apply, comp_apply, h], fun h => ?_⟩
  have hs (x : M) : g (Function.surjInv hf (f x)) = g x := h (Function.surjInv_eq hf _)
  refine ⟨{ toFun := fun y => g (Function.surjInv hf y), map_add' := ?_, map_smul' := ?_ },
    ext hs⟩
  · exact hf.forall₂.2 fun x y => by rw [← map_add, hs, hs, hs, map_add]
  · exact fun a => hf.forall.2 fun x => by rw [← map_smul, hs, hs, map_smul, RingHom.id_apply]

end LinearMap

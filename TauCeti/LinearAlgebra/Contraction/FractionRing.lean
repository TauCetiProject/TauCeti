/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Contraction
public import Mathlib.RingTheory.Localization.FractionRing
import TauCeti.LinearAlgebra.Dual.BaseChange

/-!
# `dualTensorHom` into a total fraction ring

Let `K` be the total fraction ring of a commutative ring `R`. For an arbitrary `R`-module `M`, a
linear map `M → K` in the range of `dualTensorHom : Dual R M ⊗ K → (M →ₗ[R] K)` comes from only
one tensor.

## Main results

* `TauCeti.dualTensorHom_injective_of_isFractionRing`: `dualTensorHom : Dual R M ⊗ K → (M →ₗ[R] K)`
  is injective.
-/

public section

open scoped TensorProduct

namespace TauCeti

/-- **`dualTensorHom` into a total fraction ring is injective**: for an arbitrary module `M` over
`R` and the total fraction ring `K` of `R`, the map `Dual R M ⊗[R] K → (M →ₗ[R] K)` is injective.
For instance `Hom(A, ℤ) ⊗ ℚ` embeds in `Hom(A, ℚ)` for every abelian group `A`. When `R` is a
principal ideal domain and `M` is finitely generated the map is bijective
(`TauCeti.dualTensorHom_bijective_of_isTorsionFree`). -/
theorem dualTensorHom_injective_of_isFractionRing (R M K : Type*) [CommRing R] [AddCommMonoid M]
    [Module R M] [CommRing K] [Algebra R K] [IsFractionRing R K] :
    Function.Injective (dualTensorHom R M K) := by
  have heval (m : M) (x : Module.Dual R M ⊗[R] K) :
      Module.Dual.baseChange K (Module.Dual.eval R M m)
        (TensorProduct.comm R (Module.Dual R M) K x) = dualTensorHom R M K x m := by
    induction x using TensorProduct.inductionOn with
    | tmul f a => simp [Algebra.smul_def, mul_comm]
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
  refine (injective_iff_map_eq_zero _).mpr fun x hx ↦
    (TensorProduct.comm R (Module.Dual R M) K).map_eq_zero_iff.mp ?_
  -- Evaluations at the elements of `M` separate the points of `Dual R M`.
  refine Module.Dual.eq_zero_of_forall_baseChange_eq_zero
    (Φ := Set.range (Module.Dual.eval R M))
    (fun f hf ↦ LinearMap.ext fun m ↦ hf _ ⟨m, rfl⟩) ?_
  rintro _ ⟨m, rfl⟩
  rw [heval, hx, LinearMap.zero_apply]

end TauCeti

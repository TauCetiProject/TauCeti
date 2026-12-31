/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Cocommutative coalgebras

Cocommutativity descends along surjective coalgebra homomorphisms. In particular, it
transfers across coalgebra equivalences without requiring compatible algebra structures.

In a cocommutative coalgebra both contractions of the comultiplication with a functional agree.

## Main declarations

* `TauCeti.Coalgebra.IsCocomm.of_surjective`: a surjective image of a cocommutative coalgebra is
  cocommutative.
* `LinearMap.lid_rTensor_comp_comul_of_isCocomm`: the equality of the two contractions.
-/

public section

namespace TauCeti.Coalgebra.IsCocomm

variable {R A B F : Type*} [CommSemiring R] [AddCommMonoid A] [AddCommMonoid B]
  [Module R A] [Module R B] [Coalgebra R A] [Coalgebra R B] [FunLike F A B]
  [CoalgHomClass F R A B]

/-- A surjective image of a cocommutative coalgebra is cocommutative. -/
theorem of_surjective [hA : _root_.Coalgebra.IsCocomm R A] (f : F)
    (hf : Function.Surjective f) : _root_.Coalgebra.IsCocomm R B := by
  refine ⟨LinearMap.ext fun b ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hf b
  simp [← CoalgHomClass.map_comp_comul_apply, ← TensorProduct.map_comm]

end TauCeti.Coalgebra.IsCocomm

/-- In a cocommutative coalgebra, both contractions of the comultiplication with a functional `q`
agree. This is the hypothesis of `LinearMap.coactComponentEndOfCentral`. -/
theorem LinearMap.lid_rTensor_comp_comul_of_isCocomm {R C : Type*} [CommSemiring R]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] [Coalgebra.IsCocomm R C] (q : C →ₗ[R] R) :
    (TensorProduct.lid R C).toLinearMap ∘ₗ q.rTensor C ∘ₗ Coalgebra.comul =
      tensorComponent (M := C) q ∘ₗ Coalgebra.comul := by
  refine LinearMap.ext fun x ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearMap.tensorComponent_def]
  nth_rw 1 [← Coalgebra.comm_comul R x]
  rw [LinearMap.rTensor_comm, TensorProduct.lid_comm]

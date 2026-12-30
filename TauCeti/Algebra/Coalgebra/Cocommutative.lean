/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.Flat.Basic
public import TauCeti.Algebra.Coalgebra.BaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Basic

/-!
# Cocommutative coalgebras

Cocommutativity descends along surjective coalgebra homomorphisms. In particular, it
transfers across coalgebra equivalences without requiring compatible algebra structures.

Cocommutativity of a flat coalgebra can be checked after extension of scalars along an injective map
of rings, for instance from a domain to its fraction field. This complements the descent along
faithfully flat maps, `TauCeti.Coalgebra.IsCocomm.of_baseChange`, where the coalgebra is arbitrary.

In a cocommutative coalgebra both contractions of the comultiplication with a functional agree.

## Main declarations

* `TauCeti.Coalgebra.IsCocomm.of_surjective`: a surjective image of a cocommutative coalgebra is
  cocommutative.
* `TauCeti.Coalgebra.IsCocomm.of_baseChange_of_flat`: descent of cocommutativity for a flat
  coalgebra along an injective map of rings.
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

open scoped TensorProduct in
/-- A flat coalgebra is cocommutative if it is so after extension of scalars along an injective map
of rings. -/
theorem of_baseChange_of_flat {k H : Type*} (K : Type*) [CommRing k] [CommRing K] [Algebra k K]
    [FaithfulSMul k K] [AddCommGroup H] [Module k H] [_root_.Coalgebra k H] [Module.Flat k H]
    [_root_.Coalgebra.IsCocomm K (K ⊗[k] H)] : _root_.Coalgebra.IsCocomm k H := by
  refine ⟨LinearMap.ext fun x ↦ ?_⟩
  apply Module.Flat.tensorProduct_mk_injective (R := k) (S := K) (H ⊗[k] H)
  apply (TensorProduct.AlgebraTensorModule.distribBaseChange k K H H).injective
  rw [TensorProduct.mk_apply, TensorProduct.mk_apply, LinearMap.comp_apply,
    LinearEquiv.coe_toLinearMap, ← TensorProduct.AlgebraTensorModule.comm_distribBaseChange,
    ← TauCeti.Coalgebra.baseChange_comul_tmul, _root_.Coalgebra.comm_comul]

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

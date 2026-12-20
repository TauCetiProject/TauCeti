/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.ExternalTensor
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
public import Mathlib.Algebra.Field.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Invariants of an external tensor product

Let `G` and `H` be affine monoid schemes over a field `k`, and let `M` and `N` be representations of
`G` and of `H`. The product `G × H` acts on `M ⊗ N`. This file proves that the invariants are the
tensor product of the invariants: `(M ⊗ N)^(G × H) = M^G ⊗ N^H`.

In the language of comodules, `G` and `H` are given by bialgebras `B` and `C`, and `G × H` by the
tensor product `B ⊗ C`. No finiteness, commutativity or reductivity is necessary.

For algebras `M` and `N` this says that the affine quotient of `X × Y` by `G × H` is the product of
the quotients of `X` by `G` and of `Y` by `H`.

## Main results

* `TauCeti.Comodule.toSubmodule_fixedSubcomodule_externalTensor`: the invariants of an external
  tensor product.
* `TauCeti.Comodule.fixedExternalTensorEquiv`: the same statement as a linear equivalence.
* `TauCeti.Comodule.finrank_fixedSubcomodule_externalTensor`: the dimension of the invariants is
  multiplicative.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.3.
-/

public section

open scoped TensorProduct
open TensorProduct

namespace TauCeti.Comodule

variable {k B C M N : Type*} [Field k] [Ring B] [Bialgebra k B] [Ring C] [Bialgebra k C]
variable [AddCommGroup M] [Module k M] [Comodule k B M]
variable [AddCommGroup N] [Module k N] [Comodule k C N]

attribute [local instance] externalTensor

/-- The difference of the coaction and the trivial coaction. Its kernel is the fixed subspace. -/
private noncomputable def defect (k B M : Type*) [Field k] [Ring B] [Bialgebra k B]
    [AddCommGroup M] [Module k M] [Comodule k B M] : M →ₗ[k] M ⊗[k] B :=
  coact (R := k) (C := B) (M := M) - (TensorProduct.mk k M B).flip 1

private theorem ker_defect :
    LinearMap.ker (defect k B M) = (fixedSubcomodule k B M).toSubmodule := by
  ext m
  simp [defect, sub_eq_zero]

/-- The counit of the second factor takes the external coaction to the coaction of the first. -/
private theorem rTensor_coact_eq (v : M ⊗[k] N) :
    (coact (R := k) (C := B) (M := M)).rTensor N v =
      TensorProduct.rightComm k M N B ((TensorProduct.rid k B ∘ₗ
        (Coalgebra.counit (R := k) (A := C)).lTensor B).lTensor (M ⊗[k] N)
          (externalCoact (R := k) (B := B) (C := C) v)) := by
  have key (a : M ⊗[k] B) (b : N ⊗[k] C) :
      TensorProduct.rightComm k M N B ((TensorProduct.rid k B ∘ₗ
        (Coalgebra.counit (R := k) (A := C)).lTensor B).lTensor (M ⊗[k] N)
          (tensorTensorTensorComm k M B N C (a ⊗ₜ b))) =
        a ⊗ₜ TensorProduct.rid k N ((Coalgebra.counit (R := k) (A := C)).lTensor N b) := by
    induction a with
    | add a a' h h' => simp only [add_tmul, map_add, h, h']
    | tmul m x =>
      induction b with
      | add b b' h h' => simp only [tmul_add, map_add, h, h']
      | tmul n y => simp [tmul_smul, smul_tmul']
  induction v with
  | add v v' h h' => simp only [map_add, h, h']
  | tmul m n => simp [key]

/-- The counit of the first factor takes the external coaction to the coaction of the second. -/
private theorem lTensor_coact_eq (v : M ⊗[k] N) :
    (coact (R := k) (C := C) (M := N)).lTensor M v =
      TensorProduct.assoc k M N C ((TensorProduct.lid k C ∘ₗ
        (Coalgebra.counit (R := k) (A := B)).rTensor C).lTensor (M ⊗[k] N)
          (externalCoact (R := k) (B := B) (C := C) v)) := by
  have key (a : M ⊗[k] B) (b : N ⊗[k] C) :
      TensorProduct.assoc k M N C ((TensorProduct.lid k C ∘ₗ
        (Coalgebra.counit (R := k) (A := B)).rTensor C).lTensor (M ⊗[k] N)
          (tensorTensorTensorComm k M B N C (a ⊗ₜ b))) =
        TensorProduct.rid k M ((Coalgebra.counit (R := k) (A := B)).lTensor M a) ⊗ₜ b := by
    induction a with
    | add a a' h h' => simp only [add_tmul, map_add, h, h']
    | tmul m x =>
      induction b with
      | add b b' h h' => simp only [tmul_add, map_add, h, h']
      | tmul n y => simp [tmul_smul, smul_tmul']
  induction v with
  | add v v' h h' => simp only [map_add, h, h']
  | tmul m n => simp [key]

private theorem rTensor_defect_eq_zero {v : M ⊗[k] N}
    (hv : externalCoact (R := k) (B := B) (C := C) v = v ⊗ₜ 1) :
    (defect k B M).rTensor N v = 0 := by
  rw [defect, LinearMap.rTensor_sub, LinearMap.sub_apply, rTensor_coact_eq (C := C), hv,
    sub_eq_zero]
  clear hv
  induction v with
  | add v v' h h' => simp only [add_tmul, map_add, h, h']
  | tmul m n => simp [Algebra.TensorProduct.one_def]

private theorem lTensor_defect_eq_zero {v : M ⊗[k] N}
    (hv : externalCoact (R := k) (B := B) (C := C) v = v ⊗ₜ 1) :
    (defect k C N).lTensor M v = 0 := by
  rw [defect, LinearMap.lTensor_sub, LinearMap.sub_apply, lTensor_coact_eq (B := B), hv,
    sub_eq_zero]
  clear hv
  induction v with
  | add v v' h h' => simp only [add_tmul, map_add, h, h']
  | tmul m n => simp [Algebra.TensorProduct.one_def]

/-- **Invariants of an external tensor product.** A vector of `M ⊗ N` is invariant under a product
of two affine monoids if and only if it lies in the tensor product of the two spaces of
invariants. -/
theorem toSubmodule_fixedSubcomodule_externalTensor :
    (fixedSubcomodule k (B ⊗[k] C) (M ⊗[k] N)).toSubmodule =
      LinearMap.range (TensorProduct.mapIncl (fixedSubcomodule k B M).toSubmodule
        (fixedSubcomodule k C N).toSubmodule) := by
  apply le_antisymm
  · intro v hv
    have hv' : externalCoact (R := k) (B := B) (C := C) v = v ⊗ₜ 1 := by simpa using hv
    obtain ⟨w, rfl⟩ := (Module.Flat.rTensor_exact N
      (LinearMap.exact_subtype_ker_map (defect k B M)) v).mp (rTensor_defect_eq_zero hv')
    have hw : (defect k C N).lTensor _ w = 0 := by
      apply Module.Flat.rTensor_preserves_injective_linearMap (M := N ⊗[k] C)
        (LinearMap.ker (defect k B M)).subtype (Submodule.subtype_injective _)
      rw [map_zero, ← lTensor_defect_eq_zero hv', ← LinearMap.comp_apply, ← LinearMap.comp_apply,
        LinearMap.rTensor_comp_lTensor, LinearMap.lTensor_comp_rTensor]
    obtain ⟨u, rfl⟩ := (Module.Flat.lTensor_exact _
      (LinearMap.exact_subtype_ker_map (defect k C N)) w).mp hw
    rw [← ker_defect, ← ker_defect]
    exact ⟨u, by rw [← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor, mapIncl]⟩
  · rintro _ ⟨w, rfl⟩
    induction w with
    | add w w' h h' => simpa only [map_add] using add_mem h h'
    | tmul m n =>
      have hm := mem_fixedSubcomodule.mp m.property
      have hn := mem_fixedSubcomodule.mp n.property
      simp_all [Algebra.TensorProduct.one_def]

/-- The tensor product of the two spaces of invariants is the space of invariants of the external
tensor product. -/
noncomputable def fixedExternalTensorEquiv :
    (fixedSubcomodule k B M).toSubmodule ⊗[k] (fixedSubcomodule k C N).toSubmodule ≃ₗ[k]
      (fixedSubcomodule k (B ⊗[k] C) (M ⊗[k] N)).toSubmodule :=
  (LinearEquiv.ofInjective _ (TensorProduct.map_injective_of_flat_flat _ _
    (Submodule.subtype_injective _) (Submodule.subtype_injective _))).trans
      (LinearEquiv.ofEq _ _ toSubmodule_fixedSubcomodule_externalTensor.symm)

@[simp]
theorem coe_fixedExternalTensorEquiv_tmul (m : (fixedSubcomodule k B M).toSubmodule)
    (n : (fixedSubcomodule k C N).toSubmodule) :
    (fixedExternalTensorEquiv (m ⊗ₜ n) : M ⊗[k] N) = (m : M) ⊗ₜ (n : N) :=
  (rfl)

/-- The dimension of the space of invariants is multiplicative for external tensor products. -/
theorem finrank_fixedSubcomodule_externalTensor :
    Module.finrank k (fixedSubcomodule k (B ⊗[k] C) (M ⊗[k] N)).toSubmodule =
      Module.finrank k (fixedSubcomodule k B M).toSubmodule *
        Module.finrank k (fixedSubcomodule k C N).toSubmodule := by
  rw [← fixedExternalTensorEquiv.finrank_eq, Module.finrank_tensorProduct]

end TauCeti.Comodule

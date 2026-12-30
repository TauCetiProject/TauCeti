/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.EquivariantPoint
public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Homogeneous.Basic
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Functor
import TauCeti.Algebra.Coalgebra.Comodule.Induced.Fixed
import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Corestrict

/-!
# Invariants of equivariant modules on a closed orbit

Let the affine group scheme `G = Spec H` act on `X = Spec A` over a commutative ring, let `q` be a
point of `X` over the base with stabilizer `S`, and let `M` be a `G`-equivariant module on `X`
which is supported on the orbit of `q`, where the orbit is closed. Let `V` be the fibre of `M` at
`q`, and suppose that `H` is flat over the base. The file
`TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.Homogeneous.Basic` shows that `M` is induced
from `V`. This file takes invariants: for each representation `W` of `G`, evaluation at `q` is an
isomorphism `(M ⊗ W)^G ≃ (V ⊗ W)^S`. The invariants on the right are those of the whole
scheme-theoretic stabilizer.

An equivariant function `x` on `X` with values in a group that acts on `W` acts on the left side,
and the isomorphism takes this action to the action of the value `x(q)` on `W`.

This is the algebra behind the formula of Lafforgue and Zhu for the part of the cohomology of the
stacks of shtukas over an elliptic Langlands parameter `σ`. There `X` is a space of parameters, `q`
is `σ`, `S` is the centralizer of `σ`, and the equivariant functions are the evaluations at elements
of the Weil group, whose values at `σ` are the `σ(γ)`.

## Main definitions

* `TauCeti.IsRelativeHopfModule.fixedEquivFiber`: the isomorphism `M^G ≃ V^S`.
* `TauCeti.IsRelativeHopfModule.fixedTensorEquivFiber`: the isomorphism `(M ⊗ W)^G ≃ (V ⊗ W)^S`.

## Main results

* `TauCeti.IsRelativeHopfModule.coe_fixedTensorEquivFiber_pointAction`: an equivariant point `x`
  acts on `(V ⊗ W)^S` through its value at `q`.

## References

* [V. Lafforgue, X. Zhu, *Décomposition au-dessus des paramètres de Langlands
  elliptiques*](https://arxiv.org/abs/1811.07976), §1.
-/

public section

open WithConv
open scoped TensorProduct

namespace TauCeti.IsRelativeHopfModule

open Comodule (coact fixedSubcomodule basePointsRepresentation)
open ComoduleAlgebra (orbitAlgHom stabilizerHopfIdeal)

variable {k H A B M V : Type*} [CommRing k] [CommRing H] [HopfAlgebra k H]
  [CommRing A] [Algebra k A] [ComoduleAlgebra k H A]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M] [Comodule k H M]
  [IsRelativeHopfModule k H A M] [Ring B] [Bialgebra k B]
  [AddCommGroup V] [Module k V] [Comodule k B V] [Module.Flat k H]
  {q : A →ₐ[k] k} {f : H →ₐc[k] B}
  [Module.FaithfullyFlat (orbitAlgHom H q).range H]
  (hfs : Function.Surjective f) (hf : RingHom.ker (f : H →+* B) = (stabilizerHopfIdeal H q).toIdeal)
  (hM : ∀ a, orbitAlgHom H q a = 0 → ∀ m : M, a • m = 0)

section Fixed

variable (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
  (hπ : letI := Comodule.Corestrict (M := M) f.toCoalgHom; IsFiberMap q π.toLinearMap)

/-- **Invariants of an equivariant module on a closed orbit**: evaluation at `q` is an isomorphism
from the invariants of `M` to the invariants of the stabilizer of `q` in the fibre `V` of `M` at
`q`. The hypotheses are those of
`TauCeti.IsRelativeHopfModule.inducedLift_bijective_of_isFiberMap`. -/
noncomputable def fixedEquivFiber : fixedSubcomodule k H M ≃ₗ[k] fixedSubcomodule k B V :=
  letI φ := Comodule.inducedLift f.toCoalgHom π
  (LinearEquiv.ofBijective φ.fixedMap
    (φ.fixedMap_bijective (inducedLift_bijective_of_isFiberMap hfs hf hM π hπ))).trans
      (f.fixedInducedEquiv V)

/-- The isomorphism `fixedEquivFiber` is the projection to the fibre. -/
@[simp]
theorem coe_fixedEquivFiber_apply (m : fixedSubcomodule k H M) :
    (fixedEquivFiber hfs hf hM π hπ m : V) = π m := by
  let := Comodule.Corestrict (M := M) f.toCoalgHom
  let := Comodule.Corestrict (M := Comodule.induced f.toCoalgHom V) f.toCoalgHom
  have h := DFunLike.congr_fun ((Comodule.inducedEquiv f.toCoalgHom).apply_symm_apply π) m.val
  rw [Comodule.inducedEquiv_symm_apply, Comodule.inducedEquiv_apply, Comodule.Hom.comp_apply,
    Comodule.corestrictHom_apply, Comodule.inducedEval_apply] at h
  rw [fixedEquivFiber, LinearEquiv.trans_apply, BialgHom.coe_fixedInducedEquiv_apply,
    LinearEquiv.ofBijective_apply, Comodule.Hom.fixedMap_apply]
  exact h

end Fixed

section Tensor

variable (W : Type*) [AddCommGroup W] [Module k W] [Comodule k H W]

attribute [local instance] Comodule.tensor

variable (π : letI := Comodule.Corestrict (M := M) f.toCoalgHom; Comodule.Hom k B M V)
  (hπ : letI := Comodule.Corestrict (M := M) f.toCoalgHom; IsFiberMap q π.toLinearMap)

/-- **Invariants of `M ⊗ W` for an equivariant module `M` on a closed orbit**: for a representation
`W` of `Spec H`, evaluation at `q` is an isomorphism from the invariants of `M ⊗[k] W` to the
invariants of the stabilizer of `q` in `V ⊗[k] W`, where `V` is the fibre of `M` at `q`. -/
noncomputable def fixedTensorEquivFiber :
    letI := Comodule.Corestrict (M := W) f.toCoalgHom
    fixedSubcomodule k H (M ⊗[k] W) ≃ₗ[k] fixedSubcomodule k B (V ⊗[k] W) :=
  letI := Comodule.Corestrict (M := W) f.toCoalgHom
  haveI : IsRelativeHopfModule k H A (M ⊗[k] W) := .tensor k H A M W
  fixedEquivFiber hfs hf
    (fun a ha z ↦ by
      induction z with
      | add z z' hz hz' => rw [smul_add, hz, hz', add_zero]
      | tmul m w => rw [TensorProduct.smul_tmul', hM a ha, TensorProduct.zero_tmul])
    (π.rTensorCorestrict W) (by
      rw [Comodule.Hom.rTensorCorestrict_toLinearMap]
      exact hπ.rTensor W)

/-- The isomorphism `fixedTensorEquivFiber` is the projection to the fibre. -/
@[simp]
theorem coe_fixedTensorEquivFiber_apply (z : fixedSubcomodule k H (M ⊗[k] W)) :
    letI := Comodule.Corestrict (M := M) f.toCoalgHom
    (fixedTensorEquivFiber hfs hf hM W π hπ z : V ⊗[k] W) = π.toLinearMap.rTensor W z := by
  let := Comodule.Corestrict (M := W) f.toCoalgHom
  have : IsRelativeHopfModule k H A (M ⊗[k] W) := .tensor k H A M W
  exact (coe_fixedEquivFiber_apply hfs hf _ (π.rTensorCorestrict W) _ z).trans
    (LinearMap.congr_fun (π.rTensorCorestrict_toLinearMap W) z.val)

/-- **Equivariant points act through their value at `q`.** Let `Spec H` act on `W` through
`p : H' → H`, and let `x : H' → A` be an equivariant point of `Spec H'`. Under the isomorphism
`fixedTensorEquivFiber`, the action of `x` on the invariants of `M ⊗[k] W` becomes the action of the
value `q ∘ x` of `x` at `q` on the factor `W` of `V ⊗[k] W`. -/
theorem coe_fixedTensorEquivFiber_pointAction {W : Type*} [AddCommGroup W] [Module k W]
    [Comodule k H W] {H' : Type*} [Semiring H'] [HopfAlgebra k H'] [Comodule k H' W]
    {p : H' →ₐ[k] H}
    (hW : ∀ w : W, coact (R := k) (C := H) w =
      p.toLinearMap.lTensor W (coact (R := k) (C := H') w))
    {x : WithConv (H' →ₐ[k] A)} (hx : x ∈ ComoduleAlgebra.equivariantPoints p)
    (z : fixedSubcomodule k H (M ⊗[k] W)) :
    (fixedTensorEquivFiber hfs hf hM W π hπ
        ⟨pointAction M W x z, pointAction_mem_fixedSubcomodule hW hx z.property⟩ : V ⊗[k] W) =
      (basePointsRepresentation W (AlgHom.mapValue q x)).lTensor V
        (fixedTensorEquivFiber hfs hf hM W π hπ z : V ⊗[k] W) := by
  rw [coe_fixedTensorEquivFiber_apply, coe_fixedTensorEquivFiber_apply, hπ.rTensor_pointAction]

end Tensor

end TauCeti.IsRelativeHopfModule

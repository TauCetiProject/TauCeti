/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.GroupFunctor
public import TauCeti.Algebra.AlgebraicGroup.Representation.Tannaka.TensorDerivation
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Basic

/-!
# The tangent space at the identity from the fiber functor

Let `H` be a commutative Hopf algebra over a noetherian ring `k`, flat as a `k`-module, so that
`G = Spec H` is a flat affine group scheme, and let `B` be a commutative `k`-algebra. The tangent
space of `G` at the identity `B`-point is the module of derivations
`Derivation k H (Bialgebra.CounitAlgebra k H B)`, that is, of `k`-linear maps `x : H → B` with
`x (a b) = ε(a) x(b) + x(a) ε(b)`. This file reads it off the fiber functor, that is, off scalar
extension `ω_B : M ↦ B ⊗[k] M` on the finitely generated `H`-comodules.

* The kernel of the reduction `Aut^⊗(ω_{B[ε]}) → Aut^⊗(ω_B)` along `B[ε] → B` is isomorphic to
  the additive group of derivations at the identity
  (`TauCeti.Tannaka.tensorAutDualNumberKerMulEquivDerivation`): a derivation `x` corresponds to
  the action of the point `h ↦ ε(h) + ε x(h)` of `G(B[ε])`. This is Tannakian reconstruction
  (`TauCeti.Tannaka.fgPointTensorIsoEquiv`) restricted to the kernels of reduction, composed with
  the description of the points of `G(B[ε])` over the identity
  (`TauCeti.derivationMulEquivKerMapValueFstHom`).
* Combined with the description of that kernel by tensor derivations
  (`TauCeti.Tannaka.tensorDerivationsMulEquivKer`), the tensor derivations of `ω_B` form a
  `B`-module isomorphic to the module of derivations at the identity
  (`TauCeti.Tannaka.tensorDerivationsLinearEquivDerivation`). The tensor derivation of a
  derivation `x` acts on `1 ⊗ m` by `∑ x(m₁) ⊗ m₀`, where `m ↦ ∑ m₀ ⊗ m₁` is the coaction
  (`TauCeti.Tannaka.tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul`).
* The commutator of tensor derivations corresponds to the Lie bracket of derivations at the
  identity, the convolution commutator `x ⋆ y - y ⋆ x`, so the isomorphism is one of Lie algebras
  over `B` (`TauCeti.Tannaka.tensorDerivationsLieEquivDerivation`). The tensor derivation of `x`
  composed with that of `y` sends `1 ⊗ m` to `∑ (x ⋆ y)(m₁) ⊗ m₀`, by coassociativity of the
  coaction.

So the Lie algebra of `G`, with its bracket, is recovered from its finitely generated
representations over a noetherian base. Over a field this recovers the classical description of
`Lie G` by tensor derivations of the forgetful functor.

## Main declarations

* `TauCeti.Tannaka.tensorAutDualNumberKerMulEquivDerivation`: the first-order tensor
  automorphisms are the derivations at the identity.
* `TauCeti.Tannaka.tensorDerivationsLinearEquivDerivation`: the tensor derivations are the
  derivations at the identity, as `B`-modules.
* `TauCeti.Tannaka.tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul`: the tensor
  derivation of a derivation, on `1 ⊗ m`.
* `TauCeti.Tannaka.lid_comp_tensorDerivationsLinearEquivDerivation_symm`: for `B = k`, the tensor
  derivation of a derivation acts on `M` by the differential of the representation.
* `TauCeti.Tannaka.dualNumberPoint_tensorDerivationsLinearEquivDerivation_apply`: the derivation
  of a tensor derivation `D`, through the point reconstructed from `1 + ε D`.
* `TauCeti.Tannaka.tensorDerivationsLinearEquivDerivation_lie` and
  `TauCeti.Tannaka.tensorDerivationsLinearEquivDerivation_symm_lie`: this isomorphism and its
  inverse preserve brackets.
* `TauCeti.Tannaka.tensorDerivationsLieEquivDerivation`: the tensor derivations are the Lie
  algebra of derivations at the identity.

## References

* J.-P. Serre, *Groupe de Grothendieck des schémas en groupes réductifs déployés*, Publ. Math.
  IHÉS 34 (1968), §1.5, for comodules over a flat Hopf algebra over a noetherian ring.
* J. S. Milne, *Algebraic Groups* (2017), §9.4 and Chapter 10, for reconstruction and the Lie
  algebra as the kernel of reduction from the dual numbers.
-/

public section

open CategoryTheory
open scoped TensorProduct DualNumber
open TrivSqZeroExt TensorProduct

namespace TauCeti.Tannaka

universe u

variable (k H B : Type u) [CommRing k] [IsNoetherianRing k] [CommRing H] [HopfAlgebra k H]
  [Module.Flat k H] [CommRing B] [Algebra k B]

/-- **The tangent space at the identity from the fiber functor.** For a flat commutative Hopf
algebra `H` over a noetherian ring `k` and a commutative `k`-algebra `B`, the tensor automorphisms
of scalar extension to `B[ε]` on the finitely generated `H`-comodules that reduce to the identity
modulo `ε` form a group isomorphic to the additive group of derivations of `H` at the identity
`B`-point. The inverse sends a derivation `x` to the action of the point `1 + ε x` of
`G(B[ε])`. -/
noncomputable def tensorAutDualNumberKerMulEquivDerivation :
    (tensorAutMapValueHom k H B[ε] B (fstHom k B B)).ker ≃*
      Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H B)) :=
  (fgPointTensorIsoKerEquiv k H (fstHom k B B)).symm.trans
    (derivationMulEquivKerMapValueFstHom k H B).symm

variable {k H B}

/-- The inverse of `tensorAutDualNumberKerMulEquivDerivation` sends a derivation `x` to the
action of the point `1 + ε x`. -/
@[simp]
theorem coe_tensorAutDualNumberKerMulEquivDerivation_symm_apply
    (x : Multiplicative (Derivation k H (Bialgebra.CounitAlgebra k H B))) :
    ((tensorAutDualNumberKerMulEquivDerivation k H B).symm x :
        Aut (FGComoduleCat.scalarExtensionMonoidalFunctor k H B[ε])) =
      fgPointTensorIso k H B[ε] x.toAdd.dualNumberPoint := by
  rw [tensorAutDualNumberKerMulEquivDerivation, MulEquiv.symm_trans_apply, MulEquiv.symm_symm,
    MulEquiv.symm_symm, coe_fgPointTensorIsoKerEquiv_apply,
    coe_derivationMulEquivKerMapValueFstHom_apply]

/-- The point `1 + ε x` of the derivation `x` attached to a first-order tensor automorphism is the
point reconstructed from that automorphism. -/
@[simp]
theorem dualNumberPoint_tensorAutDualNumberKerMulEquivDerivation_apply
    (η : (tensorAutMapValueHom k H B[ε] B (fstHom k B B)).ker) :
    (tensorAutDualNumberKerMulEquivDerivation k H B η).toAdd.dualNumberPoint =
      reconstructedPoint k H B[ε] η := by
  rw [tensorAutDualNumberKerMulEquivDerivation, MulEquiv.trans_apply,
    dualNumberPoint_derivationMulEquivKerMapValueFstHom_symm_apply,
    coe_fgPointTensorIsoKerEquiv_symm_apply]

variable (k H B)

/-- The tensor derivations of scalar extension to `B` are, additively, the derivations of `H` at
the identity `B`-point: `D` corresponds to `x` when `1 + ε D` is the action of the point
`1 + ε x`. -/
private noncomputable def tensorDerivationsAddEquivDerivation :
    tensorDerivations k H B ≃+ Derivation k H (Bialgebra.CounitAlgebra k H B) :=
  AddEquiv.toMultiplicative.symm
    ((tensorDerivationsMulEquivKer k H B).trans (tensorAutDualNumberKerMulEquivDerivation k H B))

variable {k H B}

/-- `tensorDerivationsAddEquivDerivation` is, by construction, the composite of the two group
isomorphisms, up to the type tags of `AddEquiv.toMultiplicative`. -/
private theorem tensorDerivationsAddEquivDerivation_apply (D : tensorDerivations k H B) :
    tensorDerivationsAddEquivDerivation k H B D =
      (tensorAutDualNumberKerMulEquivDerivation k H B
        (tensorDerivationsMulEquivKer k H B (.ofAdd D))).toAdd :=
  rfl

/-- The inverse of `tensorDerivationsAddEquivDerivation` is, by construction, the composite of the
inverses of the two group isomorphisms, up to the type tags of `AddEquiv.toMultiplicative`. -/
private theorem tensorDerivationsAddEquivDerivation_symm_apply
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    (tensorDerivationsAddEquivDerivation k H B).symm x =
      ((tensorDerivationsMulEquivKer k H B).symm
        ((tensorAutDualNumberKerMulEquivDerivation k H B).symm (.ofAdd x))).toAdd :=
  rfl

/-- The tensor derivation of a derivation `x` acts on `1 ⊗ m` by `∑ x(m₁) ⊗ m₀`. -/
private theorem tensorDerivationsAddEquivDerivation_symm_apply_one_tmul
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) (M : FGComoduleCat.{u, u, u} k H)
    (m : M) :
    ((tensorDerivationsAddEquivDerivation k H B).symm x).val M (1 ⊗ₜ m) =
      TensorProduct.comm k M B
        (LinearMap.lTensor M
          ((Bialgebra.CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ x.toLinearMap)
          (Comodule.coact (R := k) (C := H) m)) := by
  -- Reduce to the `ε`-coefficient of the action of `1 + ε x` on `1 ⊗ m`.
  rw [tensorDerivationsAddEquivDerivation_symm_apply, tensorDerivationsMulEquivKer_symm_apply_apply,
    coe_tensorAutDualNumberKerMulEquivDerivation_symm_apply, toAdd_ofAdd,
    scalarExtensionComponent_fgPointTensorIso, Comodule.pointsAction_toLinearMap,
    Module.End.firstOrderCoeff_one_tmul, Comodule.endOfPoint_tmul, one_smul]
  induction Comodule.coact (R := k) (C := H) m using TensorProduct.inductionOn with
  | tmul n a =>
    simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]
  | add y z hy hz => simp only [map_add, hy, hz]

/-- `tensorDerivationsAddEquivDerivation` is `B`-linear. -/
private theorem tensorDerivationsAddEquivDerivation_symm_smul (b : B)
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    (tensorDerivationsAddEquivDerivation k H B).symm (b • x) =
      b • (tensorDerivationsAddEquivDerivation k H B).symm x := by
  refine Subtype.ext <| funext fun M ↦ LinearMap.ext_one_tmul fun m ↦ ?_
  rw [Submodule.coe_smul, Pi.smul_apply, LinearMap.smul_apply,
    tensorDerivationsAddEquivDerivation_symm_apply_one_tmul,
    tensorDerivationsAddEquivDerivation_symm_apply_one_tmul]
  induction Comodule.coact (R := k) (C := H) m using TensorProduct.inductionOn with
  | tmul n a =>
    simp only [LinearMap.lTensor_tmul, LinearMap.coe_comp, Function.comp_apply,
      Derivation.coeFn_coe, AlgEquiv.toLinearMap_apply, comm_tmul, smul_tmul',
      smul_eq_mul]
    rw [algEquivSelf_derivation_smul_apply]
  | add y z hy hz => simp only [map_add, hy, hz, smul_add]

variable (k H B)

/-- **Tensor derivations are the tangent space at the identity.** For a flat commutative Hopf
algebra `H` over a noetherian ring `k` and a commutative `k`-algebra `B`, the tensor derivations
of scalar extension to `B` on the finitely generated `H`-comodules form a `B`-module isomorphic to
the module of derivations of `H` at the identity `B`-point. A tensor derivation `D` corresponds to
the derivation `x` for which `1 + ε D` is the action of the point `1 + ε x` of `G(B[ε])`. -/
noncomputable def tensorDerivationsLinearEquivDerivation :
    tensorDerivations k H B ≃ₗ[B] Derivation k H (Bialgebra.CounitAlgebra k H B) :=
  ((tensorDerivationsAddEquivDerivation k H B).symm.toLinearEquiv
    tensorDerivationsAddEquivDerivation_symm_smul).symm

variable {k H B}

/-- `tensorDerivationsLinearEquivDerivation` has the underlying map of
`tensorDerivationsAddEquivDerivation`. -/
private theorem tensorDerivationsLinearEquivDerivation_apply (D : tensorDerivations k H B) :
    tensorDerivationsLinearEquivDerivation k H B D = tensorDerivationsAddEquivDerivation k H B D :=
  rfl

/-- The inverse of `tensorDerivationsLinearEquivDerivation` has the underlying map of the inverse
of `tensorDerivationsAddEquivDerivation`. -/
private theorem tensorDerivationsLinearEquivDerivation_symm_apply
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    (tensorDerivationsLinearEquivDerivation k H B).symm x =
      (tensorDerivationsAddEquivDerivation k H B).symm x :=
  rfl

/-- The tensor derivation of a derivation `x` acts on `1 ⊗ m` by `∑ x(m₁) ⊗ m₀`, where
`m ↦ ∑ m₀ ⊗ m₁` is the coaction. -/
@[simp]
theorem tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) (M : FGComoduleCat.{u, u, u} k H)
    (m : M) :
    ((tensorDerivationsLinearEquivDerivation k H B).symm x).val M (1 ⊗ₜ m) =
      TensorProduct.comm k M B
        (LinearMap.lTensor M
          ((Bialgebra.CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ x.toLinearMap)
          (Comodule.coact (R := k) (C := H) m)) := by
  rw [tensorDerivationsLinearEquivDerivation_symm_apply,
    tensorDerivationsAddEquivDerivation_symm_apply_one_tmul]

/-- The first-order tensor automorphism `1 + ε D` of the tensor derivation `D` of a derivation `x`
is the action of the point `1 + ε x`. -/
@[simp]
theorem firstOrderTensorAut_tensorDerivationsLinearEquivDerivation_symm_apply
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    firstOrderTensorAut k H B ((tensorDerivationsLinearEquivDerivation k H B).symm x) =
      fgPointTensorIso k H B[ε] x.dualNumberPoint := by
  rw [tensorDerivationsLinearEquivDerivation_symm_apply,
    tensorDerivationsAddEquivDerivation_symm_apply, ← coe_tensorDerivationsMulEquivKer_apply,
    MulEquiv.apply_symm_apply, coe_tensorAutDualNumberKerMulEquivDerivation_symm_apply,
    toAdd_ofAdd]

/-- The point `1 + ε x` of the derivation `x` of a tensor derivation `D` is the point
reconstructed from the first-order tensor automorphism `1 + ε D`. -/
@[simp]
theorem dualNumberPoint_tensorDerivationsLinearEquivDerivation_apply
    (D : tensorDerivations k H B) :
    (tensorDerivationsLinearEquivDerivation k H B D).dualNumberPoint =
      reconstructedPoint k H B[ε] (firstOrderTensorAut k H B D) := by
  rw [tensorDerivationsLinearEquivDerivation_apply, tensorDerivationsAddEquivDerivation_apply,
    dualNumberPoint_tensorAutDualNumberKerMulEquivDerivation_apply,
    coe_tensorDerivationsMulEquivKer_apply, toAdd_ofAdd]

/-- The tensor derivation of a derivation `x` sends `∑ ψ(m₁) ⊗ m₀` to `∑ (x ⋆ ψ)(m₁) ⊗ m₀`, where
`x ⋆ ψ` is the convolution product of `x`, read in `B`, with the linear map `ψ : H → B`. This is
coassociativity of the coaction. -/
private theorem tensorDerivationsLinearEquivDerivation_symm_apply_comm_lTensor_coact
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) (ψ : H →ₗ[k] B)
    (M : FGComoduleCat.{u, u, u} k H) (m : M) :
    ((tensorDerivationsLinearEquivDerivation k H B).symm x).val M
        (TensorProduct.comm k M B (LinearMap.lTensor M ψ (Comodule.coact (R := k) (C := H) m))) =
      TensorProduct.comm k M B (LinearMap.lTensor M
        (WithConv.toConv ((Bialgebra.CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ
          x.toLinearMap) * WithConv.toConv ψ).ofConv
        (Comodule.coact (R := k) (C := H) m)) := by
  have hx : ((tensorDerivationsLinearEquivDerivation k H B).symm x).val M =
      LinearMap.liftBaseChange B ((TensorProduct.comm k M B).toLinearMap ∘ₗ
        ((Bialgebra.CounitAlgebra.algEquivSelf k H B).toLinearMap ∘ₗ x.toLinearMap).lTensor M ∘ₗ
          Comodule.coact (R := k) (C := H)) :=
    LinearMap.ext_one_tmul fun m ↦ by
      rw [tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul,
        LinearMap.liftBaseChange_tmul, one_smul, LinearMap.comp_apply, LinearMap.comp_apply,
        LinearEquiv.coe_toLinearMap]
  rw [hx, Comodule.liftBaseChange_lTensor_coact_comm_lTensor_coact, LinearMap.convMul_def]

/-- The tensor derivation of the bracket `⁅x, y⁆` of two derivations at the identity is the
commutator of the tensor derivations of `x` and `y`. -/
@[simp]
theorem tensorDerivationsLinearEquivDerivation_symm_lie
    (x y : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    (tensorDerivationsLinearEquivDerivation k H B).symm ⁅x, y⁆ =
      ⁅(tensorDerivationsLinearEquivDerivation k H B).symm x,
        (tensorDerivationsLinearEquivDerivation k H B).symm y⁆ := by
  refine Subtype.ext <| funext fun M ↦ LinearMap.ext_one_tmul fun m ↦ ?_
  have hlie := congrArg WithConv.ofConv (Derivation.toConv_algEquivSelf_comp_lie x y)
  rw [WithConv.ofConv_toConv, WithConv.ofConv_sub] at hlie
  rw [tensorDerivations_bracket_apply, LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul,
    tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul,
    tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul,
    tensorDerivationsLinearEquivDerivation_symm_apply_comm_lTensor_coact,
    tensorDerivationsLinearEquivDerivation_symm_apply_comm_lTensor_coact]
  rw [hlie]
  induction Comodule.coact (R := k) (C := H) m using TensorProduct.inductionOn with
  | add y z hy hz => simp only [map_add, hy, hz]; abel
  | tmul n h => simp

/-- The derivation of the commutator `⁅D, D'⁆` of two tensor derivations is the bracket of the
derivations of `D` and `D'`. -/
@[simp]
theorem tensorDerivationsLinearEquivDerivation_lie (D D' : tensorDerivations k H B) :
    tensorDerivationsLinearEquivDerivation k H B ⁅D, D'⁆ =
      ⁅tensorDerivationsLinearEquivDerivation k H B D,
        tensorDerivationsLinearEquivDerivation k H B D'⁆ :=
  (tensorDerivationsLinearEquivDerivation k H B).symm.injective <| by
    simp only [LinearEquiv.symm_apply_apply, tensorDerivationsLinearEquivDerivation_symm_lie]

variable (k H B)

/-- **Tensor derivations are the Lie algebra of the group.** For a flat commutative Hopf algebra
`H` over a noetherian ring `k` and a commutative `k`-algebra `B`, the tensor derivations of scalar
extension to `B` on the finitely generated `H`-comodules, with the commutator bracket, form a Lie
algebra over `B` isomorphic to the Lie algebra of derivations of `H` at the identity `B`-point,
whose bracket is the convolution commutator. The underlying linear isomorphism is
`tensorDerivationsLinearEquivDerivation`: the commutator of the tensor derivations of `x` and `y`
is the tensor derivation of `⁅x, y⁆`. -/
noncomputable def tensorDerivationsLieEquivDerivation :
    tensorDerivations k H B ≃ₗ⁅B⁆ Derivation k H (Bialgebra.CounitAlgebra k H B) where
  __ := tensorDerivationsLinearEquivDerivation k H B
  map_lie' {D D'} := tensorDerivationsLinearEquivDerivation_lie D D'

variable {k H B}

/-- `tensorDerivationsLieEquivDerivation` has the underlying map of
`tensorDerivationsLinearEquivDerivation`. -/
@[simp]
theorem tensorDerivationsLieEquivDerivation_apply (D : tensorDerivations k H B) :
    tensorDerivationsLieEquivDerivation k H B D = tensorDerivationsLinearEquivDerivation k H B D :=
  (rfl)

/-- The inverse of `tensorDerivationsLieEquivDerivation` has the underlying map of the inverse of
`tensorDerivationsLinearEquivDerivation`. -/
@[simp]
theorem tensorDerivationsLieEquivDerivation_symm_apply
    (x : Derivation k H (Bialgebra.CounitAlgebra k H B)) :
    (tensorDerivationsLieEquivDerivation k H B).symm x =
      (tensorDerivationsLinearEquivDerivation k H B).symm x :=
  (rfl)

/-- **Tensor derivations over the base ring are differentials of representations.** Under the
isomorphism `k ⊗ M ≃ M`, the tensor derivation of a tangent vector `x` at the identity acts on a
finitely generated comodule `M` by the differential of `M` at `x`. -/
theorem lid_comp_tensorDerivationsLinearEquivDerivation_symm
    (x : Derivation k H (Bialgebra.CounitAlgebra k H k)) (M : Type u) [AddCommGroup M] [Module k M]
    [Module.Finite k M] [Comodule k H M] :
    (TensorProduct.lid k M).toLinearMap ∘ₗ
        ((tensorDerivationsLinearEquivDerivation k H k).symm x).val (.of (R := k) (C := H) M) =
      Comodule.differential (R := k) (H := H) (M := M) x ∘ₗ
        (TensorProduct.lid k M).toLinearMap := by
  refine LinearMap.ext_one_tmul fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, TensorProduct.lid_tmul, one_smul]
  refine (congrArg (TensorProduct.lid k M)
    (tensorDerivationsLinearEquivDerivation_symm_apply_one_tmul x (.of (R := k) (C := H) M)
      m)).trans ?_
  rw [Comodule.differential_apply]
  induction Comodule.coact (R := k) (C := H) m using TensorProduct.inductionOn with
  | tmul n a => simp [-Bialgebra.CounitAlgebra.algEquivSelf_apply]
  | add y z hy hz => simp only [map_add, hy, hz]

end TauCeti.Tannaka

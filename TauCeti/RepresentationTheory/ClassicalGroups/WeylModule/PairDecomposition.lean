/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.RepresentationTheory.Tensor.External
import Mathlib.LinearAlgebra.DirectSum.TensorProduct

/-!
# The paired Schur–Weyl decomposition

Tensor the Schur–Weyl decompositions of two tensor powers of the same degree. The symmetric group
acts diagonally on the two Specht factors of a block, and the two general linear groups act on the
two Schur functors. This separates the action whose invariants give the homogeneous matrix
polynomials from the action of the general linear groups on those polynomials.

## References

* R. Howe, *Perspectives on invariant theory*, Israel Math. Conf. Proc. 8 (1995), §2.1.
-/

public section

open Matrix Representation
open scoped TensorProduct DirectSum

namespace TauCeti

variable (n m d : ℕ)

/-- On a pair of tensor powers, the symmetric group acts diagonally by permuting factors,
and the two general linear groups act on their respective tensor powers. -/
noncomputable def permTensorPowerPairRep :
    Representation ℂ (Equiv.Perm (Fin d) × (GL (Fin n) ℂ × GL (Fin m) ℂ))
      ((⨂[ℂ]^d (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ]^d (Fin m → ℂ))) :=
  ((permTensorPowerRep ℂ n d).externalTensor (permTensorPowerRep ℂ m d)).comp
    (((MonoidHom.fst _ _).prod ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))).prod
      ((MonoidHom.fst _ _).prod ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))))

/-- The action on a pair of tensor powers is the tensor of the two actions at the same
permutation. -/
@[simp] theorem permTensorPowerPairRep_apply
    (σ : Equiv.Perm (Fin d)) (g : GL (Fin n) ℂ) (h : GL (Fin m) ℂ) :
    permTensorPowerPairRep n m d (σ, g, h) =
      TensorProduct.map (permTensorPowerRep ℂ n d (σ, g)) (permTensorPowerRep ℂ m d (σ, h)) := by
  simp [permTensorPowerPairRep]

/-- The block for `μ, ν`: the symmetric group acts on the tensor product of the Specht modules
and the two general linear groups act on the external tensor product of the Schur functors. -/
noncomputable def schurWeylPairBlock (μ ν : d.Partition) :
    Representation ℂ (Equiv.Perm (Fin d) × (GL (Fin n) ℂ × GL (Fin m) ℂ))
      (((spechtModuleℂ μ).V ⊗[ℂ] (spechtModuleℂ ν).V) ⊗[ℂ]
        ((schurFunctor n (YoungDiagram.ofPartition μ)).V ⊗[ℂ]
          (schurFunctor m (YoungDiagram.ofPartition ν)).V)) :=
  Representation.externalTensor (Representation.tprod (spechtModuleℂ μ).ρ (spechtModuleℂ ν).ρ)
    (Representation.externalTensor (schurFunctor n (YoungDiagram.ofPartition μ)).ρ
      (schurFunctor m (YoungDiagram.ofPartition ν)).ρ)

/-- The block action separates into the diagonal Specht action and the external Schur action. -/
@[simp] theorem schurWeylPairBlock_apply (μ ν : d.Partition)
    (σ : Equiv.Perm (Fin d)) (g : GL (Fin n) ℂ) (h : GL (Fin m) ℂ) :
    schurWeylPairBlock n m d μ ν (σ, g, h) = TensorProduct.map
      (TensorProduct.map ((spechtModuleℂ μ).ρ σ) ((spechtModuleℂ ν).ρ σ))
      (TensorProduct.map ((schurFunctor n (YoungDiagram.ofPartition μ)).ρ g)
        ((schurFunctor m (YoungDiagram.ofPartition ν)).ρ h)) := by
  simp [schurWeylPairBlock]

private noncomputable def schurWeylPairLinearEquiv :
    (⨁ p : {μ : d.Partition // μ.parts.card ≤ n} × {ν : d.Partition // ν.parts.card ≤ m},
      ((spechtModuleℂ p.1.val).V ⊗[ℂ] (spechtModuleℂ p.2.val).V) ⊗[ℂ]
        ((schurFunctor n (YoungDiagram.ofPartition p.1.val)).V ⊗[ℂ]
          (schurFunctor m (YoungDiagram.ofPartition p.2.val)).V)) ≃ₗ[ℂ]
      ((⨂[ℂ]^d (Fin n → ℂ)) ⊗[ℂ] (⨂[ℂ]^d (Fin m → ℂ))) :=
  (DirectSum.congrLinearEquiv fun _ ↦ TensorProduct.tensorTensorTensorComm ℂ _ _ _ _).trans
    ((TensorProduct.directSum ℂ ℂ _ _).symm.trans
      (TensorProduct.congr (schurWeylDecomposition n d).symm.toLinearEquiv
        (schurWeylDecomposition m d).symm.toLinearEquiv))

private theorem schurWeylPairLinearEquiv_lof_tmul
    (μ : {μ : d.Partition // μ.parts.card ≤ n}) (ν : {ν : d.Partition // ν.parts.card ≤ m})
    (a : spechtModuleℂ μ.val) (b : spechtModuleℂ ν.val)
    (x : schurFunctor n (YoungDiagram.ofPartition μ.val))
    (y : schurFunctor m (YoungDiagram.ofPartition ν.val)) :
    schurWeylPairLinearEquiv n m d
        (DirectSum.lof ℂ _ _ (μ, ν) ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y))) =
      (schurWeylDecomposition n d).symm (DirectSum.lof ℂ _ _ μ (a ⊗ₜ[ℂ] x)) ⊗ₜ[ℂ]
        (schurWeylDecomposition m d).symm (DirectSum.lof ℂ _ _ ν (b ⊗ₜ[ℂ] y)) := by
  simp only [schurWeylPairLinearEquiv, LinearEquiv.trans_apply, DirectSum.coe_congrLinearEquiv,
    DirectSum.lmap_lof, LinearEquiv.coe_coe, TensorProduct.tensorTensorTensorComm_tmul,
    TensorProduct.directSum_symm_lof_tmul, TensorProduct.congr_tmul,
    Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap]

private theorem schurWeylDecomposition_symm_lof_tmul_intertwines
    (μ : {μ : d.Partition // μ.parts.card ≤ n})
    (σ : Equiv.Perm (Fin d)) (g : GL (Fin n) ℂ)
    (a : spechtModuleℂ μ.val) (x : schurFunctor n (YoungDiagram.ofPartition μ.val)) :
    (schurWeylDecomposition n d).symm (DirectSum.lof ℂ _ _ μ
      (((spechtModuleℂ μ.val).ρ σ a) ⊗ₜ[ℂ]
        ((schurFunctor n (YoungDiagram.ofPartition μ.val)).ρ g x))) =
      permTensorPowerRep ℂ n d (σ, g)
        ((schurWeylDecomposition n d).symm (DirectSum.lof ℂ _ _ μ (a ⊗ₜ[ℂ] x))) := by
  have hw := Representation.IntertwiningMap.isIntertwining _ _
    (schurWeylDecomposition n d).symm.toIntertwiningMap (σ, g)
    (DirectSum.lof ℂ _ _ μ (a ⊗ₜ[ℂ] x))
  rw [Representation.Equiv.coe_toIntertwiningMap] at hw
  simpa only [Representation.directSum_apply, DirectSum.lmap_lof, Representation.tprod_apply,
    MonoidHom.comp_apply, MonoidHom.coe_fst, MonoidHom.coe_snd, TensorProduct.map_tmul] using hw

/-- The tensor product of the two Schur–Weyl decompositions, with the Specht factors collected
on the left in each block. The shapes range independently up to the two rank bounds. -/
noncomputable def schurWeylPairDecomposition :
    (permTensorPowerPairRep n m d).Equiv
      (Representation.directSum fun p :
        {μ : d.Partition // μ.parts.card ≤ n} × {ν : d.Partition // ν.parts.card ≤ m} ↦
          schurWeylPairBlock n m d p.1.val p.2.val) :=
  (Representation.Equiv.mk (schurWeylPairLinearEquiv n m d) fun ⟨σ, g, h⟩ ↦ by
    refine DirectSum.linearMap_ext ℂ fun ⟨μ, ν⟩ ↦ TensorProduct.ext_fourfold' fun a b x y ↦ ?_
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, Representation.directSum_apply,
      DirectSum.lmap_lof]
    rw [schurWeylPairBlock_apply n m d μ.val ν.val σ g h]
    simp only [TensorProduct.map_tmul]
    rw [schurWeylPairLinearEquiv_lof_tmul, schurWeylPairLinearEquiv_lof_tmul,
      permTensorPowerPairRep_apply, TensorProduct.map_tmul]
    exact congrArg₂ (TensorProduct.tmul ℂ)
      (schurWeylDecomposition_symm_lof_tmul_intertwines n d μ σ g a x)
      (schurWeylDecomposition_symm_lof_tmul_intertwines m d ν σ h b y)).symm

/-- The inverse sends a block tensor to the tensor of its two Schur–Weyl summand inclusions. -/
@[simp] theorem schurWeylPairDecomposition_symm_lof_tmul
    (μ : {μ : d.Partition // μ.parts.card ≤ n}) (ν : {ν : d.Partition // ν.parts.card ≤ m})
    (a : spechtModuleℂ μ.val) (b : spechtModuleℂ ν.val)
    (x : schurFunctor n (YoungDiagram.ofPartition μ.val))
    (y : schurFunctor m (YoungDiagram.ofPartition ν.val)) :
    (schurWeylPairDecomposition n m d).symm
        (DirectSum.lof ℂ _ _ (μ, ν) ((a ⊗ₜ[ℂ] b) ⊗ₜ[ℂ] (x ⊗ₜ[ℂ] y))) =
      (schurWeylDecomposition n d).symm (DirectSum.lof ℂ _ _ μ (a ⊗ₜ[ℂ] x)) ⊗ₜ[ℂ]
        (schurWeylDecomposition m d).symm (DirectSum.lof ℂ _ _ ν (b ⊗ₜ[ℂ] y)) := by
  rw [schurWeylPairDecomposition, Representation.Equiv.mk_symm, Representation.Equiv.mk_symm,
    Representation.Equiv.mk_apply, LinearEquiv.symm_symm, schurWeylPairLinearEquiv_lof_tmul]

end TauCeti

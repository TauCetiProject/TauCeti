/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.ClassicalGroups.WeylModule.Decomposition
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
public import TauCeti.RepresentationTheory.Tensor.External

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

variable (k : Type*) [CommRing k] (n m d : ℕ)

/-- On a pair of tensor powers, the symmetric group acts diagonally by permuting factors,
and the two general linear groups act on their respective tensor powers. -/
noncomputable def permTensorPowerPairRep :
    Representation k (Equiv.Perm (Fin d) × (GL (Fin n) k × GL (Fin m) k))
      ((⨂[k]^d (Fin n → k)) ⊗[k] (⨂[k]^d (Fin m → k))) :=
  ((permTensorPowerRep k n d).externalTensor (permTensorPowerRep k m d)).comp
    (((MonoidHom.fst _ _).prod ((MonoidHom.fst _ _).comp (MonoidHom.snd _ _))).prod
      ((MonoidHom.fst _ _).prod ((MonoidHom.snd _ _).comp (MonoidHom.snd _ _))))

/-- The action on a pair of tensor powers is the tensor of the two actions at the same
permutation. -/
@[simp] theorem permTensorPowerPairRep_apply
    (σ : Equiv.Perm (Fin d)) (g : GL (Fin n) k) (h : GL (Fin m) k) :
    permTensorPowerPairRep k n m d (σ, g, h) =
      TensorProduct.map (permTensorPowerRep k n d (σ, g)) (permTensorPowerRep k m d (σ, h)) := by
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

/-- The tensor product of the two Schur–Weyl decompositions, with the Specht factors collected
on the left in each block. The shapes range independently up to the two rank bounds. -/
noncomputable def schurWeylPairDecomposition :
    (permTensorPowerPairRep ℂ n m d).Equiv
      (Representation.directSum fun p :
        {μ : d.Partition // μ.parts.card ≤ n} × {ν : d.Partition // ν.parts.card ≤ m} ↦
          schurWeylPairBlock n m d p.1.val p.2.val) :=
  ((((schurWeylDecomposition n d).externalTensor (schurWeylDecomposition m d)).trans
      (externalTensorDirectSum _ _)).res _).trans <| (directSumCompEquiv _).trans <|
    directSumEquivCongr fun _ ↦ .mk (TensorProduct.tensorTensorTensorComm ℂ _ _ _ _)
      fun _ ↦ TensorProduct.ext_fourfold' fun _ _ _ _ ↦ by simp [schurWeylPairBlock]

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
  refine (congrArg _ ?_).trans ((schurWeylPairDecomposition n m d).symm_apply_apply _)
  rw [schurWeylPairDecomposition]
  -- `Representation.Equiv.res` gives the first factor the domain
  -- `((permTensorPowerRep ℂ n d).externalTensor (permTensorPowerRep ℂ m d)).comp _`, which is the
  -- unfolding of `permTensorPowerPairRep ℂ n m d` used in the statement; `erw` matches the two
  -- spellings for this one step, after which every rewrite is syntactic.
  erw [Representation.Equiv.trans_apply]
  simp only [Representation.Equiv.trans_apply, directSumCompEquiv_apply,
    Representation.Equiv.res_apply, Representation.Equiv.externalTensor_tmul,
    Representation.Equiv.apply_symm_apply, externalTensorDirectSum_lof_tmul_lof,
    directSumEquivCongr_lof, Representation.Equiv.mk_apply,
    TensorProduct.tensorTensorTensorComm_tmul]

end TauCeti

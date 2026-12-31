/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Contraction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Hopf
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Kashiwara.Embedding

/-!
# Contraction on tensor products of quantum modules

Contracting the second factor commutes with the half-algebra action when the functional
annihilates the images of the normalized lowering generators. For a torus eigenfunctional,
contraction scales the torus action by the corresponding eigenvalue.
-/

public section

noncomputable section

open TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K}

local notation "U" => QuantizedEnvelopingAlgebra D q

variable {M : Type*} [AddCommMonoid M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

variable (hq : q ≠ 0)

variable {N : Type*} [AddCommMonoid N] [Module K N] [Module (QuantizedEnvelopingAlgebra D q) N]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) N]
  {η : Module.Dual K N}

/-- Contraction intertwines the half algebra if the functional kills all lowering images. -/
theorem contractSnd_kashiwaraEmbedding_smul (hη : ∀ i v, η (normalizedF D q i • v) = 0)
    (P : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)) (z : Tensor K U M N) :
    contractSnd U η (kashiwaraEmbedding D hq P • z) =
      kashiwaraEmbedding D hq P • contractSnd U η z := by
  induction P using half_induction generalizing z with
  | algebraMap c => simp [algebraMap_smul]
  | add a b ha hb => rw [map_add, add_smul, map_add, ha, hb, add_smul]
  | mul a b ha hb => rw [map_mul, mul_smul, ha, hb, mul_smul]
  | generator i =>
    rw [kashiwaraEmbedding_generator]
    induction z using Tensor.inductionOn with
    | hadd x y hx hy => rw [smul_add, map_add, hx, hy, map_add, smul_add]
    | htmul m v =>
      simp [contractSnd_apply, tensorEquiv_smul, tensorAction_apply, hη,
        smul_comm (normalizedF D q i) (_ : K)]

/-- Contracting with a torus eigenfunctional contributes its eigenvalue. -/
theorem contractSnd_k_smul (y : Y) {c : K} (hη : ∀ v, η (k D q y • v) = c • η v)
    (z : Tensor K U M N) :
    contractSnd U η (k D q y • z) = c • k D q y • contractSnd U η z := by
  rw [contractSnd_apply, contractSnd_apply,
    tensorEquiv_smul_of_comul_eq_tmul (isGroupLikeElem_k D q y).comul_eq_tmul_self]
  exact LinearMap.tensorComponent_map_of_eq_mul (σ := RingHom.id K) (phi := η) (psi := η)
    (g := Algebra.lsmul K K N (k D q y)) (u := c) hη (Algebra.lsmul K K M (k D q y)) _

end TauCeti.QuantizedEnvelopingAlgebra

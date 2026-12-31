/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.Module.TensorProduct.Contraction
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.ContravariantForm
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.KashiwaraEmbedding
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.TensorProduct
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Transport
import TauCeti.LinearAlgebra.Eigenspace.Smul
import TauCeti.LinearAlgebra.TensorProduct.Separation
import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Module.IrreducibleIntegrable.Simple

/-!
# Comparing highest-weight modules by tensoring

For nonzero parameter and dominant weights λ and μ the Cartan component map sends
the highest vector of `V(λ + μ)` to `u_λ ⊗ u_μ`. Contracting the second factor against `u_μ`
gives a surjection to `V(λ)` that commutes with the normalized lowering generators.
Thus the maps from the half algebra to these modules agree after projection.
This is the comparison diagram in M. Kashiwara, *On crystal bases*, §8.1,
used to compare crystal lattices as the highest weight grows.

The construction of the Cartan component map is extracted from the proof of
the Verma identities in `TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.VermaIdentity`.
-/

public section

noncomputable section

open TauCeti.BialgebraModule

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K] [DecidableEq ι]
  {D : CartanDatum ι X Y} {q : K} {lam mu : X}

local notation "U" => QuantizedEnvelopingAlgebra D q
local notation "V" => IrreducibleIntegrable D q

namespace IrreducibleIntegrable

/-- The Cartan component map from the module of highest weight λ + μ. -/
def toTensor (q : K) (hlam : D.IsDominant lam) (hmu : D.IsDominant mu) :
    IrreducibleIntegrable D q (lam + mu) →ₗ[QuantizedEnvelopingAlgebra D q]
      Tensor K (QuantizedEnvelopingAlgebra D q) (IrreducibleIntegrable D q lam)
        (IrreducibleIntegrable D q mu) :=
  lift (tmul K _ (highestVector D q lam) (highestVector D q mu))
    (mem_weightSpace.mp (tmul_mem_weightSpace highestVector_mem_weightSpace
      highestVector_mem_weightSpace)) (fun i => by simp) fun i =>
    f_pow_smul_tmul_eq_zero (f_pow_toNat_succ_smul_highestVector_eq_zero i)
      (f_pow_toNat_succ_smul_highestVector_eq_zero i) (by
        rw [D.coweight_add, Int.toNat_add (D.isDominant_iff.mp hlam i)
          (D.isDominant_iff.mp hmu i)]
        omega)

@[simp] theorem toTensor_highestVector (hlam : D.IsDominant lam) (hmu : D.IsDominant mu) :
    toTensor q hlam hmu (highestVector D q (lam + mu)) =
      tmul K U (highestVector D q lam) (highestVector D q mu) := by
  simp [toTensor]

/-- For generic parameter the Cartan component map embeds `V(λ + μ)`. -/
theorem toTensor_injective (hq : IsGenericQuantumParameter q)
    (hlam : D.IsDominant lam) (hmu : D.IsDominant mu) :
    Function.Injective (toTensor q hlam hmu) := by
  have := isSimpleModule_irreducibleIntegrable hq (hlam.add hmu)
  apply LinearMap.injective_of_ne_zero
  intro h
  have hn := tmul_ne_zero (R := K) (highestVector_ne_zero hq.ne_zero hlam)
    (highestVector_ne_zero hq.ne_zero hmu)
  apply hn
  rw [← tensorEquiv_tmul K U, ← toTensor_highestVector hlam hmu, h]
  simp

end IrreducibleIntegrable

variable {M : Type*} [AddCommMonoid M] [Module K M] [Module (QuantizedEnvelopingAlgebra D q) M]
  [IsScalarTower K (QuantizedEnvelopingAlgebra D q) M]

variable (hq : q ≠ 0) (hlam : D.IsDominant lam) (hmu : D.IsDominant mu)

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

namespace IrreducibleIntegrable

/-- The transition from `V(λ + μ)` to `V(λ)` obtained by contracting the Cartan component
against the highest vector of `V(μ)`. It is linear over the ground field. -/
def highestTransition : V (lam + mu) →ₗ[K] V lam :=
  (contractSnd U (contravariantForm hq hmu (highestVector D q mu))).comp
    ((toTensor q hlam hmu).restrictScalars K)

theorem highestTransition_apply (v : V (lam + mu)) :
    highestTransition hq hlam hmu v =
      contractSnd U (contravariantForm hq hmu (highestVector D q mu)) (toTensor q hlam hmu v) := by
  simp [highestTransition]

/-- The transition intertwines the action of the half algebra on arbitrary vectors. -/
theorem highestTransition_kashiwaraEmbedding_smul
    (P : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)) (v : V (lam + mu)) :
    highestTransition hq hlam hmu (kashiwaraEmbedding D hq P • v) =
      kashiwaraEmbedding D hq P • highestTransition hq hlam hmu v := by
  rw [highestTransition_apply, map_smul, highestTransition_apply]
  apply contractSnd_kashiwaraEmbedding_smul
  intro i w
  rw [← (isContravariant_contravariantForm hq hmu).apply_normalizedE_smul]
  simp [normalizedE_def, mul_smul]

@[simp] theorem highestTransition_normalizedF_smul (i : ι) (v : V (lam + mu)) :
    highestTransition hq hlam hmu (normalizedF D q i • v) =
      normalizedF D q i • highestTransition hq hlam hmu v := by
  rw [← kashiwaraEmbedding_generator D hq, highestTransition_kashiwaraEmbedding_smul]

/-- The transition carries the highest vector to the highest vector. -/
@[simp] theorem highestTransition_highestVector :
    highestTransition hq hlam hmu (highestVector D q (lam + mu)) = highestVector D q lam := by
  simp [highestTransition_apply]

/-- Kashiwara's comparison diagram commutes on the entire half algebra. -/
@[simp] theorem highestTransition_kashiwaraEmbedding_smul_highestVector
    (P : Half (cartanBraiding D q⁻¹) (cartanBraiding_symm D q⁻¹)) :
    highestTransition hq hlam hmu (kashiwaraEmbedding D hq P • highestVector D q (lam + mu)) =
      kashiwaraEmbedding D hq P • highestVector D q lam := by
  rw [highestTransition_kashiwaraEmbedding_smul, highestTransition_highestVector]

/-- Increasing the highest weight gives a surjection back to the original module. -/
theorem highestTransition_surjective : Function.Surjective (highestTransition hq hlam hmu) := by
  intro v
  obtain ⟨P, rfl⟩ := exists_kashiwaraEmbedding_smul_highestVector_eq D hq v
  exact ⟨_, highestTransition_kashiwaraEmbedding_smul_highestVector hq hlam hmu P⟩

/-- The transition removes the torus character of μ. -/
theorem highestTransition_k_smul (y : Y) (v : V (lam + mu)) :
    highestTransition hq hlam hmu (k D q y • v) =
      q ^ D.pairing mu y • k D q y • highestTransition hq hlam hmu v := by
  rw [highestTransition_apply, map_smul, highestTransition_apply]
  apply contractSnd_k_smul
  intro n
  rw [← (isContravariant_contravariantForm hq hmu).apply_k_smul, k_smul_highestVector,
    map_smul, LinearMap.smul_apply]

/-- The transition maps the weight space of weight ξ + μ onto that of weight ξ,
even when distinct weights give the same torus character. -/
theorem map_highestTransition_weightSpace (ξ : X) :
    (weightSpace D q (V (lam + mu)) (ξ + mu)).map (highestTransition hq hlam hmu) =
      weightSpace D q (V lam) ξ := by
  rw [weightSpace_eq_iInf_eigenspace]
  let g : Y → Module.End K (V lam) := fun y =>
    q ^ D.pairing mu y • DistribSMul.toLinearMap K (V lam) (k D q y)
  have htop := isTypeOneWeightModule_irreducibleIntegrable (D := D) (q := q) (lam := lam + mu)
  rw [map_iInf_eigenspace_eq_of_intertwine (highestTransition_surjective hq hlam hmu)
    (g := g) (fun y v => highestTransition_k_smul hq hlam hmu y v)
    htop.iSup_iInf_eigenspace_eq_top, weightSpace_eq_iInf_eigenspace]
  refine iInf_congr fun y => ?_
  rw [map_add, LinearMap.add_apply, add_comm, zpow_add₀ hq]
  exact Module.End.eigenspace_smul _ (smul_right_injective _ (zpow_ne_zero _ hq)) _

variable (hgen : IsGenericQuantumParameter q)

/-- In the stable range the transition is also injective on the corresponding weight space. -/
theorem injOn_highestTransition_weightSpace {ν : ι →₀ ℕ}
    (hν : ∀ i, (ν i : ℤ) ≤ D.coweight lam i) :
    Set.InjOn (highestTransition hgen.ne_zero hlam hmu)
      (weightSpace D q (V (lam + mu)) (lam + mu - D.degreeWeight ν) : Set _) := by
  rw [← map_kashiwaraEmbeddingSMul_halfGradedPiece D hgen highestVector_mem_weightSpace
    e_smul_highestVector span_highestVector, Submodule.map_coe]
  apply Set.InjOn.image_of_comp
  simp only [Function.comp_def, kashiwaraEmbeddingSMul_apply,
    highestTransition_kashiwaraEmbedding_smul_highestVector]
  intro x hx y hy h
  apply injOn_kashiwaraEmbeddingSMul_highestVector_halfGradedPiece D hgen.ne_zero hν hx hy
  simpa only [kashiwaraEmbeddingSMul_apply] using h

end IrreducibleIntegrable

end TauCeti.QuantizedEnvelopingAlgebra

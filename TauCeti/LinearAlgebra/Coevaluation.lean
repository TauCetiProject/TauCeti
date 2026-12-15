/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Coevaluation
public import TauCeti.LinearAlgebra.Contraction

/-!
# Dinaturality of coevaluation

For a finite projective module `M` over a commutative semiring `R`, the identity endomorphism
determines a canonical element `TauCeti.coevaluationTensor R M` of `M ⊗ M*`. For a finite
basis `b`, `b.coevaluationTensor_eq_sum` expresses it as `∑ i, b i ⊗ b^i`. Over a field,
`TauCeti.coevaluation_apply_one_eq_coevaluationTensor` identifies Mathlib's `coevaluation K V 1`
with this basis-independent tensor.

For a linear map `f : M → N` between such modules, applying `f` on the vector factor at `M`
equals applying its transpose on the dual factor at `N` (`LinearMap.rTensor_coevaluationTensor`).
After `TensorProduct.comm` swaps the factors to `M* ⊗ N`, `dualTensorHomEquiv` sends both
tensors to `f`. This dinaturality proves invariance under the contragredient action of a
Hopf algebra.

A solution of the zigzag equation is a finite dual basis
(`LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag`), so by Mathlib's dual-basis criterion
its module is finitely generated (`Module.Finite.of_zigzag`) and projective
(`Module.Projective.of_zigzag`).
-/

public section

open TensorProduct

section Zigzag

variable {R M N : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid N]
  [Module R N] {t : M ⊗[R] N} {e : N ⊗[R] M →ₗ[R] R}

/-- A solution `(t, e)` of the zigzag equation `(M ◁ e) ∘ α ∘ (t ⊗ -) = ρ⁻¹` is a finite dual
basis: after each `yᵢ` in `t = ∑ xᵢ ⊗ yᵢ` is sent to the functional `e (yᵢ ⊗ -)`, the tensor
is the identity under `dualTensorHom`. -/
theorem LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    dualTensorHom R M M (TensorProduct.comm R M (Module.Dual R M)
      (((TensorProduct.mk R N M).compr₂ e).lTensor M t)) = LinearMap.id :=
  LinearMap.ext fun x ↦ (LinearMap.dualTensorHom_comm_lTensor_apply e t x).trans (h x)

/-- A module with a solution of the zigzag equation is finitely generated: the tensor and
pairing express the identity as a finite sum of rank-one endomorphisms. -/
theorem Module.Finite.of_zigzag
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    Module.Finite R M :=
  Module.Finite.of_one_mem_range_dualTensorHom
    ⟨_, LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag h⟩

/-- A module with a solution of the zigzag equation is projective: the tensor and pairing are a
finite dual basis. -/
theorem Module.Projective.of_zigzag
    (h : ∀ x, TensorProduct.rid R M (e.lTensor M (TensorProduct.assoc R M N M (t ⊗ₜ x))) = x) :
    Module.Projective R M :=
  Module.Projective.of_one_mem_range_dualTensorHom
    ⟨_, LinearMap.dualTensorHom_comm_lTensor_eq_id_of_zigzag h⟩

end Zigzag

section FiniteProjective

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
  [Module.Finite R M] [Module.Projective R M]

/-- The tensor corresponding to the identity endomorphism, with the vector factor first. -/
noncomputable def TauCeti.coevaluationTensor : M ⊗[R] Module.Dual R M :=
  TensorProduct.comm R _ _ ((dualTensorHomEquiv R M M).symm LinearMap.id)

open TauCeti

/-- Contracting the dual factor of the coevaluation tensor recovers the identity. -/
@[simp]
theorem TauCeti.dualTensorHom_comm_coevaluationTensor :
    dualTensorHom R M M (TensorProduct.comm R _ _ (coevaluationTensor R M)) = LinearMap.id := by
  simp [coevaluationTensor]

variable {R M}

/-- In any finite basis, the coevaluation tensor pairs each vector with its coordinate map. -/
theorem Module.Basis.coevaluationTensor_eq_sum {ι : Type*} [Fintype ι] (b : Module.Basis ι R M) :
    coevaluationTensor R M = ∑ i, b i ⊗ₜ[R] b.coord i := by
  apply (TensorProduct.comm R M (Module.Dual R M)).injective
  apply dualTensorHom_bijective.1
  ext m
  simp [b.sum_repr m]

/-- Applying a map to the vector factor of the source coevaluation tensor agrees with
applying its transpose to the dual factor of the target coevaluation tensor. -/
theorem LinearMap.rTensor_coevaluationTensor {N : Type*} [AddCommMonoid N] [Module R N]
    [Module.Finite R N] [Module.Projective R N] (f : M →ₗ[R] N) :
    f.rTensor (Module.Dual R M) (coevaluationTensor R M) =
      f.dualMap.lTensor N (coevaluationTensor R N) := by
  -- Under contraction the two tensors give f ∘ id and id ∘ f.
  apply (TensorProduct.comm R N (Module.Dual R M)).injective
  rw [← LinearMap.lTensor_comm, ← LinearMap.rTensor_comm]
  apply dualTensorHom_bijective.1
  simp only [← LinearMap.comp_apply, dualTensorHom_comp_lTensor,
    dualTensorHom_comp_rTensor_dualMap]
  ext m
  simp

end FiniteProjective

/-- Mathlib's coevaluation sends `1` to the tensor corresponding to the identity on `V`. -/
theorem TauCeti.coevaluation_apply_one_eq_coevaluationTensor (K V : Type*) [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] :
    coevaluation K V 1 = TauCeti.coevaluationTensor K V :=
  (coevaluation_apply_one K V).trans
    (Module.Basis.ofVectorSpace K V).coevaluationTensor_eq_sum.symm

variable {K : Type*} [Field K] {V : Type*} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  {W : Type*} [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- **Coevaluation is dinatural.** A linear map applied to the vector factor of the
coevaluation tensor of its source equals its transpose applied to the dual factor of the
coevaluation tensor of its target. -/
theorem LinearMap.rTensor_comp_coevaluation (f : V →ₗ[K] W) :
    f.rTensor (Module.Dual K V) ∘ₗ coevaluation K V =
      f.dualMap.lTensor W ∘ₗ coevaluation K W := by
  apply LinearMap.ext_ring
  simp only [LinearMap.comp_apply, TauCeti.coevaluation_apply_one_eq_coevaluationTensor]
  exact f.rTensor_coevaluationTensor

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Equivalence

/-!
# Scalar multiples of continuation cocycles

For a continuation cocycle `ν` between twisting cocycles on finite generator sets, over a
differential graded algebra `A` over a commutative ring `R`, and a scalar `r : R`, the matrix
`r • ν` is again a continuation cocycle, since the differential and the products are `R`-linear
(`TauCeti.ContinuationCocycle.instSMul`). Its continuation map is `r` times that of `ν`
(`TauCeti.ContinuationCocycle.continuationHom_smul`). This is the form of the comparison of a
continuation cocycle with `r` times the Kronecker cocycle, whose continuation map is `r` times the
identity; the row-finite counterpart is `TauCeti.RowFiniteContinuationCocycle.instSMul`.

## Main definitions

* `TauCeti.ContinuationCocycle.instSMul`: the continuation cocycle `r • ν`.
* `TauCeti.ContinuationCocycle.instMulAction`: this scalar action is a multiplicative action.

## Main results

* `TauCeti.ContinuationCocycle.continuationHom_smul`: its continuation map is `r` times that of
  `ν`.
-/

public section

open CategoryTheory

namespace TauCeti

universe uR uA uM uP uQ

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} {d : A →ₗ[R] A}

namespace ContinuationCocycle

section SMul

variable {P : Type uP} {Q : Type uQ} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}

/-- The continuation cocycle `r • ν` multiplies every entry of `ν` by the scalar `r`. -/
instance instSMul : SMul R (ContinuationCocycle mP mQ) where
  smul r ν :=
    { ν := r • ν.ν
      mem_graded x y := Submodule.smul_mem _ r (ν.mem_graded x y)
      continuation x y := by
        simp only [Pi.smul_apply, map_smul, ν.continuation, smul_add, Finset.smul_sum,
          mul_smul_comm, smul_mul_assoc]
        exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ smul_comm _ _ _) }

@[simp]
theorem smul_ν (r : R) (ν : ContinuationCocycle mP mQ) : (r • ν).ν = r • ν.ν :=
  (rfl)

/-- The scalar action on continuation cocycles is a multiplicative action, read on the entries. -/
instance instMulAction : MulAction R (ContinuationCocycle mP mQ) :=
  Function.Injective.mulAction ContinuationCocycle.ν
    (fun _ _ h ↦ ContinuationCocycle.ext fun x y ↦ by rw [h]) smul_ν

end SMul

variable {P Q : Type uP} {ind : P → ℤ} {indQ : Q → ℤ} [Fintype P] [Fintype Q]
  {mP : TwistingCocycle 𝒜 d P ind} {mQ : TwistingCocycle 𝒜 d Q indQ}
  {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] [GradedAlgebra 𝒜] {h : IsDGAlgebra 𝒜 d}
  {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}

/-- The continuation cocycle `r • ν` induces `r` times the morphism of twisted complexes of `ν`. -/
@[simp]
theorem continuationHom_smul (r : R) (ν : ContinuationCocycle mP mQ)
    (hM : IsDGRightModule h ℳ dM) :
    (r • ν).continuationHom hM = r • ν.continuationHom hM := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ termHom_ext fun x ↦ ?_
  rw [continuationHom_f_apply, smul_ν]
  simp only [HomologicalComplex.smul_f_apply, ModuleCat.hom_smul, LinearMap.smul_apply, map_smul,
    Submodule.coe_smul, continuationHom_f_apply]
  ext y
  simp only [continuationMap_apply, Pi.smul_apply, Finset.smul_sum, MulOpposite.op_smul,
    smul_assoc]

end ContinuationCocycle

end TauCeti

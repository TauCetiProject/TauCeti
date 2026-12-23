/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.RowFinite.Equivalence

/-!
# Scalar multiples of row-finite continuation cocycles

Let `R` be a commutative ring and `(𝒜, d)` a differential graded `R`-algebra. The continuation
equation of a row-finite continuation cocycle `ν` between row-finite twisting cocycles is
`R`-linear in its rows, so multiplying every row by a scalar `r ∈ R` gives a continuation cocycle
`r • ν` (`TauCeti.RowFiniteContinuationCocycle.smul_ν`). Its continuation map, with coefficients in
any DG right module, is `r` times that of `ν`
(`TauCeti.RowFiniteContinuationCocycle.coefficientMap_smul`,
`TauCeti.RowFiniteContinuationCocycle.continuationHom_smul`).

In particular, by these and `TauCeti.RowFiniteContinuationCocycle.continuationHom_refl`, the scalar
multiple `r • refl` of the identity cocycle has continuation map `r • 𝟙`. For Brown models,
continuation cocycles multiplying augmentations by `r` are compared with such scalar multiples in
`TauCeti.BrownModel.homologyMap_directMap_eq_smul_of_augmentation_eq` and
`TauCeti.BrownModel.exists_rowFiniteParametrizedCocycle_smul_refl_of_augmentation_eq`, in the module
`TauCeti.AlgebraicTopology.DGLocalSystem.Path.BrownModel.DirectMap.Augmentation`.

## Main definitions

* `TauCeti.RowFiniteContinuationCocycle.instSMul`: the continuation cocycle `r • ν` with rows
  `r • ν x`.
* `TauCeti.RowFiniteContinuationCocycle.instMulAction`: this is an action of the multiplicative
  monoid of `R`.

## Main results

* `TauCeti.RowFiniteContinuationCocycle.coefficientMap_smul`: `(r • ν)_* = r • ν_*` on coefficient
  vectors.
* `TauCeti.RowFiniteContinuationCocycle.continuationHom_smul`: the same for the morphisms of
  coefficient complexes.
-/

public noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uP uQ

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

namespace RowFiniteContinuationCocycle

section SMul

variable {P : Type uP} {Q : Type uQ} {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}

/-- The continuation cocycle `r • ν` multiplies every row of `ν` by the scalar `r`. -/
instance instSMul : SMul R (RowFiniteContinuationCocycle mP mQ) where
  smul r ν :=
    { ν := r • ν.ν
      mem_graded x y := Submodule.smul_mem _ r (ν.mem_graded x y)
      continuation x := by
        rw [Pi.smul_apply, map_smul, ν.continuation, Finsupp.linearCombination_apply,
          Finsupp.linearCombination_apply, Finsupp.smul_sum]
        exact Finsupp.sum_congr fun _ _ ↦ by rw [Pi.smul_apply, smul_comm] }

@[simp]
theorem smul_ν (r : R) (ν : RowFiniteContinuationCocycle mP mQ) : (r • ν).ν = r • ν.ν :=
  (rfl)

/-- The scalar action on continuation cocycles is a multiplicative action, read on the rows. -/
instance instMulAction : MulAction R (RowFiniteContinuationCocycle mP mQ) :=
  Function.Injective.mulAction RowFiniteContinuationCocycle.ν
    (fun _ _ h ↦ RowFiniteContinuationCocycle.ext fun x y ↦ by rw [h]) smul_ν

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]

/-- The continuation map of `r • ν` on coefficient vectors is `r` times that of `ν`. -/
@[simp]
theorem coefficientMap_smul (r : R) (ν : RowFiniteContinuationCocycle mP mQ) :
    (r • ν).coefficientMap (M := M) = r • ν.coefficientMap :=
  Finsupp.lhom_ext fun x α ↦ Finsupp.ext fun y ↦ by
    rw [coefficientMap_single_apply, LinearMap.smul_apply, smul_apply,
      coefficientMap_single_apply, smul_ν, Pi.smul_apply, smul_apply, op_smul, smul_assoc]

end SMul

section Hom

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  {hA : IsDGAlgebra 𝒜 d} {ℳ : ℤ → Submodule R M} [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {P Q : Type uP} {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : RowFiniteTwistingCocycle 𝒜 d P indP} {mQ : RowFiniteTwistingCocycle 𝒜 d Q indQ}

/-- The morphism of coefficient complexes of `r • ν` is `r` times that of `ν`. -/
@[simp]
theorem continuationHom_smul (r : R) (ν : RowFiniteContinuationCocycle mP mQ)
    (hM : IsDGRightModule hA ℳ dM) :
    (r • ν).continuationHom hM = r • ν.continuationHom hM :=
  RowFiniteTwistingCocycle.coefficientCochainComplex_hom_ext hM fun n x ↦ by
    simp only [continuationHom_f_apply, coefficientMap_smul, HomologicalComplex.smul_f_apply,
      ModuleCat.hom_smul, LinearMap.smul_apply, map_smul, Submodule.coe_smul]

end Hom

end RowFiniteContinuationCocycle

end TauCeti

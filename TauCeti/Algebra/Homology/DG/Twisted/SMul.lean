/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Twisted.Equivalence

/-!
# Scalar multiples of continuation cocycles

Let `R` be a commutative ring and `(𝒜, d)` a differential graded `R`-algebra. The continuation
equation of a continuation cocycle `ν` between twisting cocycles on finite generator sets is
`R`-linear in its entries, so multiplying every entry by a scalar `r ∈ R` gives a continuation
cocycle `r • ν` (`TauCeti.ContinuationCocycle.smul_ν`). Its continuation map, with coefficients in
any DG right module, is `r` times that of `ν`
(`TauCeti.ContinuationCocycle.continuationHom_smul`). In particular the scalar multiple `r • refl`
of the identity cocycle has continuation map `r • 𝟙`
(`TauCeti.ContinuationCocycle.continuationHom_smul_refl`).

This is the finite form of `TauCeti.RowFiniteContinuationCocycle.instSMul`: a continuation cocycle
joined by a parametrized cocycle to `r • refl` induces multiplication by `r` up to homotopy.

## Main definitions

* `TauCeti.ContinuationCocycle.instSMul`: the continuation cocycle `r • ν` with entries `r • ν x y`.
* `TauCeti.ContinuationCocycle.instMulAction`: this is an action of the multiplicative monoid of
  `R`.

## Main results

* `TauCeti.ContinuationCocycle.continuationHom_smul`: `(r • ν)_* = r • ν_*` on twisted complexes.
* `TauCeti.ContinuationCocycle.continuationHom_smul_refl`: `(r • refl)_* = r • 𝟙`.
-/

public noncomputable section

open CategoryTheory MulOpposite

namespace TauCeti

universe uR uA uM uP uQ

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

namespace ContinuationCocycle

section SMul

variable {P : Type uP} {Q : Type uQ} [Fintype P] [Fintype Q] {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : TwistingCocycle 𝒜 d P indP} {mQ : TwistingCocycle 𝒜 d Q indQ}

/-- The continuation cocycle `r • ν` multiplies every entry of `ν` by the scalar `r`. -/
instance instSMul : SMul R (ContinuationCocycle mP mQ) where
  smul r ν :=
    { ν := r • ν.ν
      mem_graded x y := Submodule.smul_mem _ r (ν.mem_graded x y)
      continuation x y := by
        simp only [Pi.smul_apply, map_smul, ν.continuation, smul_add, Finset.smul_sum,
          smul_mul_assoc, mul_smul_comm, smul_comm r] }

omit [GradedAlgebra 𝒜] in
@[simp]
theorem smul_ν (r : R) (ν : ContinuationCocycle mP mQ) : (r • ν).ν = r • ν.ν :=
  (rfl)

/-- The scalar action on continuation cocycles is a multiplicative action, read on the entries. -/
instance instMulAction : MulAction R (ContinuationCocycle mP mQ) :=
  Function.Injective.mulAction ContinuationCocycle.ν
    (fun _ _ h ↦ ContinuationCocycle.ext fun x y ↦ by rw [h]) smul_ν

end SMul

section Hom

variable {M : Type uM} [AddCommGroup M] [Module R M] [Module Aᵐᵒᵖ M] [IsScalarTower R Aᵐᵒᵖ M]
  [SMulCommClass R Aᵐᵒᵖ M] {h : IsDGAlgebra 𝒜 d} {ℳ : ℤ → Submodule R M}
  [DirectSum.Decomposition ℳ]
  [SetLike.GradedSMul (InternalGrading.ofDecomposition 𝒜).opposite.piece ℳ] {dM : M →ₗ[R] M}
  {P Q : Type uP} [Fintype P] [Fintype Q] {indP : P → ℤ} {indQ : Q → ℤ}
  {mP : TwistingCocycle 𝒜 d P indP} {mQ : TwistingCocycle 𝒜 d Q indQ}

/-- The morphism of twisted complexes of `r • ν` is `r` times that of `ν`. -/
@[simp]
theorem continuationHom_smul (r : R) (ν : ContinuationCocycle mP mQ)
    (hM : IsDGRightModule h ℳ dM) :
    (r • ν).continuationHom hM = r • ν.continuationHom hM := by
  refine HomologicalComplex.hom_ext _ _ fun n ↦ termHom_ext fun x ↦ ?_
  simp only [continuationHom_f_apply, smul_ν, HomologicalComplex.smul_f_apply,
    ModuleCat.hom_smul, LinearMap.smul_apply, map_smul, Submodule.coe_smul]
  -- `smul_ν` gives the scalar action on functions and `continuationMap_smul` the one on
  -- matrices; they agree definitionally, so `exact` matches where `rw` cannot.
  exact LinearMap.congr_fun (continuationMap_smul r ν.ν) _

/-- The scalar multiple `r • refl` of the Kronecker continuation cocycle induces `r • 𝟙`. -/
theorem continuationHom_smul_refl [DecidableEq P] (r : R) (hM : IsDGRightModule h ℳ dM) :
    (r • refl h.map_one_eq_zero mP).continuationHom hM =
      r • 𝟙 (mP.twistedCochainComplex dM hM) := by
  rw [continuationHom_smul, continuationHom_refl]

end Hom

end ContinuationCocycle

end TauCeti

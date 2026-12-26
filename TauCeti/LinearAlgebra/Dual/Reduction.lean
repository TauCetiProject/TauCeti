/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dual.Transfer
public import TauCeti.LinearAlgebra.Dual.BaseChange
public import TauCeti.RingTheory.TensorProduct.IsBaseChange
public import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.Algebra.Algebra.Frobenius.Coalgebra.Transport
import TauCeti.RingTheory.TensorProduct.AlgEquiv

/-!
# Reduction of duals along a perfect trace

Let `A` be a finite projective commutative algebra over `R` with a linear functional `t`
whose multiplication pairing is perfect. For an `A`-module `M` finite projective over `R`,
the `A`-linear dual commutes with reduction modulo every ideal of `R`. This applies to
lattices over Gorenstein orders even when the lattice is not projective over the order.

The comparison uses `LinearMap.dualTransferEquiv` on both sides of a base change.
The trace on the new algebra is the extension of the chosen functional, which need
not be the algebra trace. The pairing remains perfect by
`LinearMap.isPerfPair_mul_compr₂_dualBaseChange`.

## References

* D. Burns, R. Sakamoto and T. Sano, *On the theory of higher rank Euler, Kolyvagin
  and Stark systems, II*, §4.3, for Gorenstein orders and their reductions.
-/

public section

open LinearMap
open scoped TensorProduct

namespace IsBaseChange

section Trace

variable {R S A B : Type*} [CommSemiring R] [CommSemiring S] [CommSemiring A] [CommSemiring B]
  [Algebra R S] [Algebra R A] [Algebra R B] [Algebra S B] [IsScalarTower R S B]

/-- A perfect trace on a finite projective algebra remains perfect in any realization
of its scalar extension. -/
theorem isPerfPair_mul_compr₂_toDual {j : A →ₐ[R] B} (hj : IsBaseChange S j.toLinearMap)
    (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair] [Module.Finite R A]
    [Module.Projective R A] : ((mul S B).compr₂ (hj.toDual t)).IsPerfPair := by
  let e := hj.algEquiv
  apply IsPerfPair.congr ((mul S (S ⊗[R] A)).compr₂ (Module.Dual.baseChange S t))
    e.symm.toLinearEquiv e.symm.toLinearEquiv
  rw [hj.toDual_apply, ← hj.toLinearEquiv_algEquiv]
  refine LinearMap.ext fun x ↦ LinearMap.ext fun y ↦ ?_
  simp only [e, compl₁₂_apply, compr₂_apply, mul_apply_apply, Module.Dual.congr_apply_apply,
    AlgEquiv.symm_symm, LinearEquiv.coe_toLinearMap, AlgEquiv.toLinearEquiv_apply,
    ← AlgEquiv.toLinearEquiv_symm, AlgEquiv.symm_apply_apply, ← map_mul]

end Trace

section Transfer

variable {R S A B M N : Type*} [CommSemiring R] [CommSemiring S] [CommRing A] [CommRing B]
  [Algebra R A] [Algebra R S] [Algebra R B] [Algebra A B] [Algebra S B]
  [IsScalarTower R A B] [IsScalarTower R S B] [H : Algebra.IsPushout R A S B]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  [AddCommMonoid N] [Module R N] [Module S N] [Module A N] [Module B N]
  [IsScalarTower A B N] [IsScalarTower S B N] [IsScalarTower R A N] [IsScalarTower R S N]
  {i : M →ₗ[A] N}

/-- Extending an algebra-valued functional and then composing with the extended trace
gives the scalar extension of its transfer. This square commutes for every trace. -/
theorem dualTransfer_toDual (hi : IsBaseChange B i) (t : A →ₗ[R] R) (f : M →ₗ[A] A) :
    (H.symm.out.toDual t).dualTransfer (hi.toDual f) =
      (hi.restrictScalars_of_isPushout (R := R) (R' := S)).toDual (t.dualTransfer f) := by
  apply (hi.restrictScalars_of_isPushout (R := R) (R' := S)).algHom_ext
  intro m
  rw [toDual_comp_apply, dualTransfer_apply, restrictScalars_apply, hi.toDual_comp_apply,
    dualTransfer_apply]
  exact H.symm.out.toDual_comp_apply t (f m)

variable (S) in
include H in
/-- Scalar extension of duals over an algebra with perfect trace. The finiteness and
projectivity conditions on the module are over the base ring alone. -/
theorem dual_of_perfectTrace (hi : IsBaseChange B i) (t : A →ₗ[R] R)
    [((mul R A).compr₂ t).IsPerfPair] [Module.Finite R A] [Module.Projective R A]
    [Module.Finite R M] [Module.Projective R M] : IsBaseChange B hi.toDual := by
  have := H.symm.out.isPerfPair_mul_compr₂_toDual t
  let h := hi.restrictScalars_of_isPushout (R := R) (R' := S)
  -- Transfer both duals to the base rings, where projectivity is available.
  have h' : IsBaseChange S (hi.toDual.restrictScalars R) := by
    refine (iff_of_equiv_comm (f' := h.toDual) (t.dualTransferEquiv (M := M))
      ((H.symm.out.toDual t).dualTransferEquiv (M := N)) ?_).mpr ?_
    · refine LinearMap.ext fun f ↦ ?_
      have he : t.dualTransferEquiv f = t.dualTransfer f := by ext; simp
      rw [comp_apply, LinearEquiv.coe_toLinearMap, he]
      exact (hi.dualTransfer_toDual (S := S) t f).symm.trans (LinearMap.ext fun x ↦ by simp)
    · refine .of_equiv (TauCeti.Module.Dual.baseChangeEvaluationEquiv ≪≫ₗ
        Module.Dual.congr h.equiv) fun φ ↦ ?_
      rw [LinearEquiv.trans_apply, TauCeti.Module.Dual.baseChangeEvaluationEquiv_apply,
        TauCeti.Module.Dual.baseChangeEvaluation_one_tmul, h.toDual_apply]
  -- Test the B-linear comparison for bijectivity after restriction to S.
  rw [iff_liftBaseChange_bijective]
  have hbc := (TensorProduct.isBaseChange A (Module.Dual A M) B).restrictScalars_of_isPushout
    (R := R) (R' := S)
  exact (hbc.bijective_iff_of_comp_eq ((hi.toDual.liftBaseChange B).restrictScalars S)
    (g := hi.toDual.restrictScalars R) fun f ↦ by simp).mpr h'

end Transfer

end IsBaseChange

namespace Ideal

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A]
  [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M]
  (I : Ideal R)

/-- Reduction of a trace to the algebra modulo the extended ideal. -/
noncomputable def quotientTrace (t : A →ₗ[R] R) :
    (A ⧸ I.map (algebraMap R A)) →ₗ[R ⧸ I] R ⧸ I :=
  (TauCeti.quotient_map_isPushout A I).symm.out.toDual t

/-- The reduced trace is the scalar extension of the original functional along the
quotient pushout. -/
theorem quotientTrace_def (t : A →ₗ[R] R) :
    I.quotientTrace t = (TauCeti.quotient_map_isPushout A I).symm.out.toDual t := (rfl)

/-- The reduced trace is computed on representatives. -/
@[simp]
theorem quotientTrace_mk (t : A →ₗ[R] R) (a : A) :
    I.quotientTrace t (Ideal.Quotient.mk (I.map (algebraMap R A)) a) = Ideal.Quotient.mk I (t a) :=
  (TauCeti.quotient_map_isPushout A I).symm.out.toDual_comp_apply t a

variable (t : A →ₗ[R] R) [((mul R A).compr₂ t).IsPerfPair]
  [Module.Finite R A] [Module.Projective R A]

/-- The reduced trace generates the dual of the quotient algebra. -/
instance isPerfPair_mul_compr₂_quotientTrace :
    ((mul (R ⧸ I) (A ⧸ I.map (algebraMap R A))).compr₂ (I.quotientTrace t)).IsPerfPair :=
  (TauCeti.quotient_map_isPushout A I).symm.out.isPerfPair_mul_compr₂_toDual t

variable [Module.Finite R M] [Module.Projective R M]

include t in
/-- Reduction of order-valued functionals is a base change for any lattice that is finite
projective over the base ring. -/
theorem isBaseChange_toDual_mkQ_of_perfectTrace :
    IsBaseChange (A ⧸ I.map (algebraMap R A))
      ((I.map (algebraMap R A)).isBaseChange_mkQ_smul_top M).toDual := by
  let := TauCeti.quotient_map_isPushout A I
  let Q := M ⧸ I.map (algebraMap R A) • (⊤ : Submodule A M)
  let := Module.compHom Q (algebraMap (R ⧸ I) (A ⧸ I.map (algebraMap R A)))
  have := IsScalarTower.of_compHom (R ⧸ I) (A ⧸ I.map (algebraMap R A)) Q
  have := IsScalarTower.to₁₂₄ R (R ⧸ I) (A ⧸ I.map (algebraMap R A)) Q
  exact ((I.map (algebraMap R A)).isBaseChange_mkQ_smul_top M).dual_of_perfectTrace (R ⧸ I) t

variable (M) in
/-- The dual of a lattice modulo an extended ideal is the reduction of its order-valued
dual. The equivalence is linear over the quotient order. -/
noncomputable def quotientDualEquivOfPerfectTrace (u : A →ₗ[R] R)
    [((mul R A).compr₂ u).IsPerfPair] :
    (Module.Dual A M ⧸ I.map (algebraMap R A) • (⊤ : Submodule A (Module.Dual A M)))
      ≃ₗ[A ⧸ I.map (algebraMap R A)]
        Module.Dual (A ⧸ I.map (algebraMap R A))
          (M ⧸ I.map (algebraMap R A) • (⊤ : Submodule A M)) :=
  ((I.map (algebraMap R A)).isBaseChange_mkQ_smul_top _).equiv.symm ≪≫ₗ
    (I.isBaseChange_toDual_mkQ_of_perfectTrace (M := M) u).equiv

/-- A reduced functional takes the class of `m` to the class of its value at `m`. -/
@[simp]
theorem quotientDualEquivOfPerfectTrace_mk_apply_mk (f : Module.Dual A M) (m : M) :
    I.quotientDualEquivOfPerfectTrace M t (Submodule.Quotient.mk f) (Submodule.Quotient.mk m) =
      Ideal.Quotient.mk (I.map (algebraMap R A)) (f m) := by
  have h :=
    ((I.map (algebraMap R A)).isBaseChange_mkQ_smul_top (Module.Dual A M)).equiv_symm_apply f
  rw [Submodule.mkQ_apply] at h
  rw [quotientDualEquivOfPerfectTrace, LinearEquiv.trans_apply, h,
    IsBaseChange.equiv_tmul, one_smul]
  exact ((I.map (algebraMap R A)).isBaseChange_mkQ_smul_top M).toDual_comp_apply f m

/-- The inverse comparison picks out the unique class of lifts of a functional
on the reduction. The criterion only tests values on representatives. -/
theorem quotientDualEquivOfPerfectTrace_symm_apply_eq_mk_iff
    (g : Module.Dual (A ⧸ I.map (algebraMap R A))
      (M ⧸ I.map (algebraMap R A) • (⊤ : Submodule A M)))
    (f : Module.Dual A M) :
    (I.quotientDualEquivOfPerfectTrace M t).symm g = Submodule.Quotient.mk f ↔
      ∀ m : M, g (Submodule.Quotient.mk m) = Ideal.Quotient.mk (I.map (algebraMap R A)) (f m) := by
  rw [LinearEquiv.symm_apply_eq]
  constructor
  · rintro rfl m
    exact I.quotientDualEquivOfPerfectTrace_mk_apply_mk t f m
  · intro h
    ext m
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    rw [h, quotientDualEquivOfPerfectTrace_mk_apply_mk]

end Ideal

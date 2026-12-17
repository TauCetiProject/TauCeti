/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Distribution.Basic
public import TauCeti.LinearAlgebra.Dual.BaseChange
import Mathlib.RingTheory.Bialgebra.TensorProduct
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Base change of jets and distributions

For a commutative bialgebra `A` over a commutative ring `R`, the jets at the identity are
`A ⧸ I ^ (n + 1)`, where `I` is the augmentation ideal. Their formation commutes with every
scalar extension `R → S`, without a flatness hypothesis on either algebra. This follows from
right exactness of tensor products and the fact that the counit is split by the unit.

When the jets are finite projective over `R`, their duals commute with scalar extension too.
Thus distributions of each order commute with arbitrary base change under this hypothesis.
The comparison sends `s ⊗ μ` to the distribution whose value at `t ⊗ a` is
`s * t * algebraMap R S (μ a)`. No smoothness or finite type is needed for the jet comparison;
finite projectivity is an explicit hypothesis only for the comparison of duals.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, second edition, Part I, §7.1–7.4.
-/

public section

open scoped TensorProduct

namespace TauCeti.Bialgebra

variable (R S A : Type*) [CommRing R] [CommRing S] [CommRing A]
  [Algebra R S] [Bialgebra R A]

/-- The augmentation ideal after arbitrary scalar extension is the extension of the original
augmentation ideal. The counit is split, so scalar flatness is unnecessary. -/
theorem augmentationIdeal_baseChange :
    AugmentationIdeal S (S ⊗[R] A) =
      (AugmentationIdeal R A).map
        (Algebra.TensorProduct.includeRightRingHom : A →+* S ⊗[R] A) := by
  rw [AugmentationIdeal, AugmentationIdeal, ← Algebra.TensorProduct.lTensor_ker
    (_root_.Bialgebra.counitAlgHom R A) _root_.Bialgebra.counit_surjective]
  ext x
  simp [_root_.Bialgebra.TensorProduct.counitAlgHom_def, RingHom.mem_ker]
  -- The tensor maps differ only in the scalar ring used to bundle the identity of `S`.
  rfl

/-- Jets at the identity commute with arbitrary base change, as algebras. -/
noncomputable def jetBaseChangeEquiv (n : ℕ) :
    S ⊗[R] (A ⧸ AugmentationIdeal R A ^ (n + 1)) ≃ₐ[S]
      (S ⊗[R] A) ⧸ AugmentationIdeal S (S ⊗[R] A) ^ (n + 1) :=
  (Algebra.TensorProduct.tensorQuotientEquiv S A S
    (AugmentationIdeal R A ^ (n + 1))).trans
      (Ideal.quotientEquivAlgOfEq S (by
        rw [Ideal.map_pow, augmentationIdeal_baseChange]))

variable {R S A}

/-- The jet comparison sends the tensor of a scalar and the class of `a` to the class of
their tensor. -/
@[simp]
theorem jetBaseChangeEquiv_tmul_mk (n : ℕ) (s : S) (a : A) :
    jetBaseChangeEquiv R S A n (s ⊗ₜ[R] Ideal.Quotient.mk _ a) =
      Ideal.Quotient.mk _ (s ⊗ₜ[R] a) := by
  simp [jetBaseChangeEquiv, Ideal.quotientEquivAlgOfEq_mk]

/-- The inverse jet comparison on the class of a pure tensor. -/
@[simp]
theorem jetBaseChangeEquiv_symm_mk_tmul (n : ℕ) (s : S) (a : A) :
    (jetBaseChangeEquiv R S A n).symm (Ideal.Quotient.mk _ (s ⊗ₜ[R] a)) =
      s ⊗ₜ[R] Ideal.Quotient.mk _ a :=
  (jetBaseChangeEquiv R S A n).symm_apply_eq.mpr (jetBaseChangeEquiv_tmul_mk n s a).symm

variable (R S A)

/-- Scalar extension of distributions of order at most `n`. It is an equivalence when the
order-`n` jet module is finite projective. -/
noncomputable def distributionsBaseChange (n : ℕ) :
    S ⊗[R] distributions R A n →ₗ[S] distributions S (S ⊗[R] A) n :=
  (distributionsEquivDual S (S ⊗[R] A) n).symm.toLinearMap ∘ₗ
    (jetBaseChangeEquiv R S A n).symm.toLinearEquiv.dualMap.toLinearMap ∘ₗ
    Module.Dual.baseChangeEvaluation ∘ₗ
    (distributionsEquivDual R A n).toLinearMap.baseChange S

variable {R S A}

/-- Scalar extension of a distribution evaluates on pure tensors by scalar extension of its
values. This formula characterizes the base-change map. -/
@[simp]
theorem ofConv_distributionsBaseChange_tmul (n : ℕ) (s t : S) (μ : distributions R A n)
    (a : A) :
    (distributionsBaseChange R S A n (s ⊗ₜ[R] μ) : ConvolutionDual S (S ⊗[R] A)).ofConv
        (t ⊗ₜ[R] a) = s * t * algebraMap R S ((μ : ConvolutionDual R A).ofConv a) := by
  simp [distributionsBaseChange, LinearEquiv.dualMap_apply]

/-- The base-change comparisons commute with the inclusions of the order filtration. -/
theorem distributionsBaseChange_inclusion {n m : ℕ} (h : n ≤ m)
    (z : S ⊗[R] distributions R A n) :
    Submodule.inclusion (distributions_mono S (S ⊗[R] A) h)
        (distributionsBaseChange R S A n z) =
      distributionsBaseChange R S A m
        ((Submodule.inclusion (distributions_mono R A h)).baseChange S z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s μ =>
    apply Subtype.ext
    apply WithConv.ext
    refine TensorProduct.AlgebraTensorModule.ext fun t a ↦ ?_
    simp
  | add z w hz hw => simp only [map_add, hz, hw]

/-- Scalar extension of a multiple of the counit is the same multiple of the new counit. -/
@[simp]
theorem coe_distributionsBaseChange_tmul_one (n : ℕ) (s : S) :
    (distributionsBaseChange R S A n
      (s ⊗ₜ[R] (⟨1, one_mem_distributions R A n⟩ : distributions R A n)) :
        ConvolutionDual S (S ⊗[R] A)) = s • 1 := by
  apply WithConv.ext
  refine TensorProduct.AlgebraTensorModule.ext fun t a ↦ ?_
  simp [Algebra.smul_def, mul_comm, mul_assoc]

variable (R S A)

/-- Distributions of order at most `n` commute with every scalar extension when the jets of
order `n` are finite projective. -/
noncomputable def distributionsBaseChangeEquiv (n : ℕ)
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    S ⊗[R] distributions R A n ≃ₗ[S] distributions S (S ⊗[R] A) n :=
  ((distributionsEquivDual R A n).baseChange R S _ _).trans
    (Module.Dual.baseChangeEvaluationEquiv.trans
      ((jetBaseChangeEquiv R S A n).symm.toLinearEquiv.dualMap.trans
        (distributionsEquivDual S (S ⊗[R] A) n).symm))

variable {R S A}

/-- The finite-projective equivalence is the canonical base-change map. -/
@[simp]
theorem distributionsBaseChangeEquiv_toLinearMap (n : ℕ)
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))] :
    (distributionsBaseChangeEquiv R S A n).toLinearMap = distributionsBaseChange R S A n := by
  ext z
  simp [distributionsBaseChangeEquiv, distributionsBaseChange]
  -- The linear map underlying the base change of a linear equivalence is its base-changed map.
  rfl

/-- The equivalence acts by the canonical scalar-extension map. -/
@[simp]
theorem distributionsBaseChangeEquiv_apply (n : ℕ)
    [Module.Finite R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    [Module.Projective R (A ⧸ AugmentationIdeal R A ^ (n + 1))]
    (z : S ⊗[R] distributions R A n) :
    distributionsBaseChangeEquiv R S A n z = distributionsBaseChange R S A n z :=
  LinearMap.congr_fun (distributionsBaseChangeEquiv_toLinearMap n) z

end TauCeti.Bialgebra

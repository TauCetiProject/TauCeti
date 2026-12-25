/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Flat
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Fixed vectors of a comodule and base change

Let `M` be a comodule over a coalgebra `C` over a commutative ring `R`, with a distinguished
element `1` of `C`, and let `A` be a commutative `R`-algebra. The scalar extension of the fixed
vectors of `M` consists of fixed vectors of `A ⊗[R] M`. If `A` is flat over `R`, these are all the
fixed vectors. In general there are more of them.

Over a domain `R`, the rank of the fixed vectors of `M` is the dimension of the fixed vectors of
`K ⊗[R] M` for a field `K` which is flat over `R`. If `M` is finite and its fixed vectors form a
free module with flat quotient, this rank is at most the dimension of the fixed vectors of
`K ⊗[R] M`, for every field `K` over `R`. So over `R = ℤ` the dimension of the invariants is
smallest in characteristic zero.

## Main results

* `TauCeti.Comodule.baseChange_fixedSubcomodule`: fixed vectors commute with flat base change.
* `TauCeti.Comodule.finrank_fixedSubcomodule_baseChange`: the rank of the fixed vectors does not
  change under a flat extension of a domain to a field.
* `TauCeti.Comodule.finrank_fixedSubcomodule_le_baseChange`: the dimension of the fixed
  vectors can only go up under specialization to a field.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

open scoped TensorProduct

namespace TauCeti.Comodule

variable (R C M : Type*) [CommRing R] [Ring C] [Algebra R C] [Coalgebra R C]
  [AddCommGroup M] [Module R M] [Comodule R C M]

section

variable (A : Type*) [CommRing A] [Algebra R A]

attribute [local instance] Comodule.baseChange

/-- The difference of the coaction and `m ↦ m ⊗ 1` commutes with base change. -/
theorem coactSubTmulOne_baseChange :
    coactSubTmulOne A (A ⊗[R] C) (A ⊗[R] M) =
      (TensorProduct.AlgebraTensorModule.distribBaseChange R A M C).toLinearMap ∘ₗ
        (coactSubTmulOne R C M).baseChange A := by
  ext m
  simp [coactSubTmulOne_apply, TensorProduct.tmul_sub, baseChange_coact,
    Algebra.TensorProduct.one_def]

/-- The fixed vectors of a base change are the kernel of the base change of the difference of the
coaction and `m ↦ m ⊗ 1`. -/
theorem fixedSubcomodule_baseChange_eq_ker :
    (fixedSubcomodule A (A ⊗[R] C) (A ⊗[R] M)).toSubmodule =
      LinearMap.ker ((coactSubTmulOne R C M).baseChange A) := by
  rw [← ker_coactSubTmulOne, coactSubTmulOne_baseChange, LinearEquiv.ker_comp]

/-- The scalar extension of the fixed vectors consists of fixed vectors. -/
theorem baseChange_fixedSubcomodule_le :
    (fixedSubcomodule R C M).toSubmodule.baseChange A ≤
      (fixedSubcomodule A (A ⊗[R] C) (A ⊗[R] M)).toSubmodule := by
  rw [fixedSubcomodule_baseChange_eq_ker, ← ker_coactSubTmulOne, Submodule.baseChange_eq_span,
    Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  simpa using congrArg (1 ⊗ₜ[R] · : _ → A ⊗[R] _) (LinearMap.mem_ker.mp hm)

/-- **Fixed vectors commute with flat base change.** -/
theorem baseChange_fixedSubcomodule [Module.Flat R A] :
    (fixedSubcomodule R C M).toSubmodule.baseChange A =
      (fixedSubcomodule A (A ⊗[R] C) (A ⊗[R] M)).toSubmodule := by
  rw [fixedSubcomodule_baseChange_eq_ker, LinearMap.ker_baseChange, ker_coactSubTmulOne]

end

section Finrank

variable (K : Type*) [Field K] [Algebra R K]

attribute [local instance] Comodule.baseChange

/-- The rank of the fixed vectors of a comodule over a domain is the dimension of the fixed vectors
over a field which is flat over the domain, for example over its field of fractions. -/
theorem finrank_fixedSubcomodule_baseChange [IsDomain R] [Module.Flat R K] :
    Module.finrank K (fixedSubcomodule K (K ⊗[R] C) (K ⊗[R] M)).toSubmodule =
      Module.finrank R (fixedSubcomodule R C M).toSubmodule := by
  have h : Function.Injective ((fixedSubcomodule R C M).toSubmodule.toBaseChange K) := fun x y hxy ↦
    Module.Flat.lTensor_preserves_injective_linearMap (M := K) _
      (fixedSubcomodule R C M).toSubmodule.injective_subtype congr($hxy)
  rw [← baseChange_fixedSubcomodule, ← (LinearEquiv.ofBijective _
    ⟨h, (fixedSubcomodule R C M).toSubmodule.toBaseChange_surjective K⟩).finrank_eq]
  exact (TensorProduct.isBaseChange R _ K).finrank_eq

/-- **The dimension of the fixed vectors can only go up under specialization.** Let `M` be a finite
comodule whose fixed vectors form a free module with flat quotient. Then the rank of the fixed
vectors is at most the dimension of the fixed vectors of the base change of `M` to a field. The
hypotheses hold for a finite free comodule over a flat coalgebra over a principal ideal domain. -/
theorem finrank_fixedSubcomodule_le_baseChange [Module.Finite R M]
    [Module.Flat R (M ⧸ (fixedSubcomodule R C M).toSubmodule)]
    [Module.Free R (fixedSubcomodule R C M).toSubmodule] :
    Module.finrank R (fixedSubcomodule R C M).toSubmodule ≤
      Module.finrank K (fixedSubcomodule K (K ⊗[R] C) (K ⊗[R] M)).toSubmodule := by
  have : Nontrivial R := (algebraMap R K).domain_nontrivial
  have h : Function.Injective ((fixedSubcomodule R C M).toSubmodule.toBaseChange K) := fun x y hxy ↦
    lTensor_subtype_fixedSubcomodule_injective R C M K congr($hxy)
  rw [← Module.finrank_baseChange (R := K), (LinearEquiv.ofBijective _
    ⟨h, (fixedSubcomodule R C M).toSubmodule.toBaseChange_surjective K⟩).finrank_eq]
  exact Submodule.finrank_mono (baseChange_fixedSubcomodule_le R C M K)

end Finrank

end TauCeti.Comodule

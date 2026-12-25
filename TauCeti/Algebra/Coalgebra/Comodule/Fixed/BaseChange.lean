/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.Algebra.Coalgebra.Comodule.BaseChange
public import TauCeti.Algebra.Coalgebra.Comodule.Fixed.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.RingTheory.Flat.NonZeroDivisors
import TauCeti.RingTheory.Spectrum.Prime.FiberDimension

/-!
# Fixed vectors of a comodule and base change

Let `M` be a comodule over a coalgebra `C` over a commutative ring `R`, with a distinguished
element `1` of `C`, and let `A` be a commutative `R`-algebra. The scalar extension of the fixed
vectors of `M` consists of fixed vectors of `A ⊗[R] M`. If `A` is flat over `R`, these are all the
fixed vectors. In general there can be more.

Over a domain `R`, the rank of the fixed vectors of `M` is the rank of the fixed vectors of
`A ⊗[R] M` if `A` is nontrivial and flat over `R`, for example the field of fractions. If `M` is
finite and its quotient by the fixed vectors is flat, this rank is at most the rank of the fixed
vectors of `K ⊗[R] M`, for every `R`-algebra `K` which is a domain. So for a finite free comodule
over a flat coalgebra over `ℤ` the dimension of the invariants is smallest in characteristic zero.

## Main results

* `TauCeti.Comodule.baseChange_fixedSubcomodule`: fixed vectors commute with flat base change.
* `TauCeti.Comodule.finrank_fixedSubcomodule_baseChange`: the rank of the fixed vectors does not
  change under a flat extension of a domain.
* `TauCeti.Comodule.finrank_fixedSubcomodule_le_baseChange`: the rank of the fixed vectors
  can only go up under specialization to a domain.

## References

* J. C. Jantzen, *Representations of Algebraic Groups*, I.2.10 and I.4.18
-/

public section

open scoped TensorProduct nonZeroDivisors

namespace TauCeti.Comodule

section Semiring

variable (R C M : Type*) [CommSemiring R] [Semiring C] [Algebra R C] [Coalgebra R C]
  [AddCommMonoid M] [Module R M] [Comodule R C M] (A : Type*) [CommSemiring A] [Algebra R A]

attribute [local instance] Comodule.baseChange

/-- The scalar extension of the fixed vectors consists of fixed vectors. -/
theorem baseChange_fixedSubcomodule_le :
    (fixedSubcomodule R C M).toSubmodule.baseChange A ≤
      (fixedSubcomodule A (A ⊗[R] C) (A ⊗[R] M)).toSubmodule := by
  rw [Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨m, hm, rfl⟩
  simp [baseChange_coact, mem_fixedSubcomodule.mp hm, Algebra.TensorProduct.one_def]

end Semiring

variable (R C M : Type*) [CommRing R] [Semiring C] [Algebra R C] [Coalgebra R C]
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

/-- **Fixed vectors commute with flat base change.** -/
theorem baseChange_fixedSubcomodule [Module.Flat R A] :
    (fixedSubcomodule R C M).toSubmodule.baseChange A =
      (fixedSubcomodule A (A ⊗[R] C) (A ⊗[R] M)).toSubmodule := by
  rw [fixedSubcomodule_baseChange_eq_ker, LinearMap.ker_baseChange, ker_coactSubTmulOne]

end

section Finrank

attribute [local instance] Comodule.baseChange

/-- The rank of the fixed vectors of a comodule over a domain is the rank of the fixed vectors over
a nontrivial flat algebra, for example over the field of fractions of the domain. -/
theorem finrank_fixedSubcomodule_baseChange (A : Type*) [CommRing A] [Nontrivial A] [Algebra R A]
    [IsDomain R] [Module.Flat R A] :
    Module.finrank A (fixedSubcomodule A (A ⊗[R] C) (A ⊗[R] M)).toSubmodule =
      Module.finrank R (fixedSubcomodule R C M).toSubmodule := by
  rw [← baseChange_fixedSubcomodule,
    ← (Submodule.toBaseChange.toLinearEquiv A (fixedSubcomodule R C M).toSubmodule).finrank_eq]
  have hA : Algebra.algebraMapSubmonoid A R⁰ ≤ A⁰ := by
    rintro _ ⟨r, hr, rfl⟩
    exact Module.Flat.algebraMap_mem_nonZeroDivisors hr
  have : Nontrivial (FractionRing R ⊗[R] A) := (Algebra.TensorProduct.includeRight_injective
    (IsFractionRing.injective R (FractionRing R))).nontrivial
  exact IsBaseChange.finrank_eq_of_le_nonZeroDivisors (FractionRing R)
    (LocalizedModule.mkLinearMap R⁰ _) le_rfl hA (TensorProduct.isBaseChange R _ A)

/-- **The rank of the fixed vectors can only go up under specialization.** Let `M` be a finite
comodule whose quotient by the fixed vectors is flat. Then the rank of the fixed vectors is at most
the rank of the fixed vectors of the base change of `M` to a domain, for example to a field. The
hypotheses hold for a finite free comodule over a flat coalgebra over a Dedekind domain
(`TauCeti.Comodule.flat_quotient_fixedSubcomodule`). -/
theorem finrank_fixedSubcomodule_le_baseChange (K : Type*) [CommRing K] [IsDomain K] [Algebra R K]
    [Module.Finite R M]
    [Module.Flat R (M ⧸ (fixedSubcomodule R C M).toSubmodule)] :
    Module.finrank R (fixedSubcomodule R C M).toSubmodule ≤
      Module.finrank K (fixedSubcomodule K (K ⊗[R] C) (K ⊗[R] M)).toSubmodule :=
  (fixedSubcomodule R C M).toSubmodule.finrank_le_finrank_baseChange_of_flat_quotient K |>.trans <|
    Cardinal.toNat_le_toNat (Submodule.rank_mono (baseChange_fixedSubcomodule_le R C M K))
      ((Submodule.rank_le _).trans_lt (Module.rank_lt_aleph0 K _))

end Finrank

end TauCeti.Comodule

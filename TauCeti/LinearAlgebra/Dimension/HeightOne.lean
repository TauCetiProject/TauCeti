/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.LinearAlgebra.Dimension.Localization
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.TensorProduct.Finite
import TauCeti.RingTheory.DiscreteValuationRing.IntegrallyClosed

/-!
# Torsion-free modules at primes of height at most one

Let `R` be a Noetherian integrally closed domain and `M` a finitely generated torsion-free
`R`-module. At a prime `p` of height at most one the localization `R_p` is a field or a discrete
valuation ring, so `M_p` is free, of the same rank as `M` (`IsBaseChange.finrank_eq`). Hence the
fibre of `M` at any field `k` over `R` whose kernel `ker (R → k)` has height at most one has
dimension `rank_R M`.

The dimension of the fibre can jump at primes of height two: the maximal ideal `(X, Y)` of
`F[X, Y]` has rank one and a two-dimensional fibre at the origin.

## Main results

* `Module.free_tensorProduct_of_height_le_one`: `M_p` is free when `p` has height at most one.
* `Module.finrank_tensorProduct_of_height_ker_le_one`: `dim_k (k ⊗[R] M) = rank_R M` when
  `ker (R → k)` has height at most one.
-/

public section

open scoped TensorProduct

namespace Module

variable {R : Type*} (M : Type*) [CommRing R] [IsDomain R] [AddCommGroup M] [Module R M]

variable [IsNoetherianRing R] [IsIntegrallyClosed R] [Module.Finite R M] [IsTorsionFree R M]

/-- The localization of a finitely generated torsion-free module over a Noetherian integrally
closed domain at a prime of height at most one is free. -/
theorem free_tensorProduct_of_height_le_one (S : Type*) [CommRing S] [Algebra R S] (p : Ideal R)
    [p.IsPrime] [IsLocalization.AtPrime S p] (hp : p.height ≤ 1) : Module.Free S (S ⊗[R] M) := by
  have := IsLocalization.isDomain_of_le_nonZeroDivisors S p.primeCompl_le_nonZeroDivisors
  have := IsLocalization.AtPrime.isPrincipalIdealRing_of_height_le_one hp S
  have : IsTorsionFree S (S ⊗[R] M) :=
    IsLocalizedModule.isTorsionFree (TensorProduct.mk R S M 1) p.primeCompl
  exact Module.free_of_finite_type_torsion_free'

/-- The fibre of a finitely generated torsion-free module over a Noetherian integrally closed
domain `R` at a field `k` has dimension the rank of the module, when the kernel of `R → k` has
height at most one. -/
theorem finrank_tensorProduct_of_height_ker_le_one (k : Type*) [Field k] [Algebra R k]
    (hk : (RingHom.ker (algebraMap R k)).height ≤ 1) : finrank k (k ⊗[R] M) = finrank R M := by
  set p := RingHom.ker (algebraMap R k)
  have : p.IsPrime := RingHom.ker_isPrime _
  let S := Localization.AtPrime p
  have := free_tensorProduct_of_height_le_one M S p hk
  have := IsLocalization.isDomain_of_le_nonZeroDivisors S p.primeCompl_le_nonZeroDivisors
  have : FaithfulSMul R S := (faithfulSMul_iff_algebraMap_injective R S).mpr
    (IsLocalization.injective S p.primeCompl_le_nonZeroDivisors)
  let _ : Algebra S k := (IsLocalization.lift (M := p.primeCompl) (S := S) (g := algebraMap R k)
    fun y ↦ IsUnit.mk0 _ y.property).toAlgebra
  have : IsScalarTower R S k := .of_algebraMap_eq fun x ↦ (IsLocalization.lift_eq _ x).symm
  rw [← (TensorProduct.AlgebraTensorModule.cancelBaseChange R S k k M).finrank_eq,
    finrank_baseChange, (TensorProduct.isBaseChange R M S).finrank_eq]

end Module

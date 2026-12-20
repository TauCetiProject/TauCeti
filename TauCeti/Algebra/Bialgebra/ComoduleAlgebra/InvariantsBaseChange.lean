/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.ScalarExtension
public import TauCeti.Algebra.Coalgebra.Comodule.Cohomology.TorsionFree

import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.TorsionFree
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.LinearAlgebra.Exact
import TauCeti.Algebra.Algebra.Subalgebra.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Invariants that commute with every change of coefficients

Let `A` be a comodule algebra over a bialgebra `H` over a commutative ring `R`. Neither `A` nor `H`
has to be commutative. The algebra of invariants is the kernel of the first Hochschild differential
`a ↦ coact a - a ⊗ 1`. This file compares the invariants of `S ⊗ A` with `S ⊗ A^{co H}` for every
coefficient algebra `S`. If the cokernel of this differential is flat, then the canonical map from
`S ⊗ A^{co H}` to the invariants of `S ⊗ A` is surjective.

Over a Dedekind domain, and for flat `H` and `A`, the canonical map is injective. If moreover the
first Hochschild cohomology `H¹(H, A)` is torsion-free, then the cokernel is flat, and the canonical
map is an isomorphism. In particular, this holds if `H¹(H, A) = 0`. When `H` is the
coordinate algebra of a reductive group over `ℤ_ℓ`, this is the base change of rings of invariants
from `ℤ_ℓ` to `𝔽_ℓ`, for which the change of coefficients is not flat.

The kernel and flat-cokernel comparisons allow independent universes for `A` and `H`.
The results involving Hochschild cohomology inherit its bound `A : Type (max v w)`
for `H : Type v`.

## Main results

* `TauCeti.ComoduleAlgebra.mem_coinvariants_scalarExtension_iff`: the invariants of a scalar
  extension as a kernel.
* `TauCeti.ComoduleAlgebra.range_map_val_coinvariants_eq`: the canonical map is surjective onto the
  invariants if the cokernel is flat.
* `TauCeti.ComoduleAlgebra.map_val_coinvariants_injective`: the canonical map is injective over a
  Dedekind domain, for flat `H` and `A`.
* `TauCeti.ComoduleAlgebra.coinvariantsScalarExtensionEquivOfIsTorsionFree`: over a Dedekind domain
  the invariants commute with every change of coefficients, for flat `H` and `A` with torsion-free
  `H¹`.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Theorem VIII.5.1 and Theorem VIII.5.2](https://arxiv.org/abs/2102.13459)
* J. C. Jantzen, *Representations of Algebraic Groups*, 2nd ed., Part I, §4.18.
-/

public section

open scoped TensorProduct

universe u v w x

namespace TauCeti

namespace ComoduleAlgebra

open Comodule

section Difference

variable (R : Type u) (H : Type v) (A : Type w) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A]

/-- The linear map `a ↦ coact a - a ⊗ 1`. -/
noncomputable def coactSubInclude : A →ₗ[R] A ⊗[R] H :=
  (coactAlgHom R H A).toLinearMap -
    (Algebra.TensorProduct.includeLeft : A →ₐ[R] A ⊗[R] H).toLinearMap

@[simp]
theorem coactSubInclude_apply (a : A) :
    coactSubInclude R H A a = coact (R := R) (C := H) a - a ⊗ₜ[R] 1 := by
  simp [coactSubInclude]

/-- The invariants are the kernel of `a ↦ coact a - a ⊗ 1`. -/
theorem ker_coactSubInclude :
    LinearMap.ker (coactSubInclude R H A) = Subalgebra.toSubmodule (coinvariants R H A) := by
  ext a
  simp [mem_coinvariants, sub_eq_zero]

/-- **Injectivity of the change of coefficients.** If `H` and `A` are flat over a Dedekind domain,
then for every coefficient algebra `S` the canonical map `S ⊗ A^{co H} → S ⊗ A` is injective. -/
theorem map_val_coinvariants_injective (S : Type x) [CommRing S] [Algebra R S]
    [IsDedekindDomain R] [Module.Flat R H] [Module.Flat R A] : Function.Injective
    (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val) := by
  let d := coactSubInclude R H A
  -- The image of `d` is flat, because it is a submodule of a flat module over a Dedekind domain.
  rw [Subalgebra.coe_lTensor_val_eq_lTensor_subtype]
  have hinj := LinearMap.lTensor_injective_of_exact_of_flat d.rangeRestrict
    d.surjective_rangeRestrict _ (LinearMap.ker d).subtype_injective
    d.exact_subtype_rangeRestrict S
  rw [show LinearMap.ker d = _ from ker_coactSubInclude R H A] at hinj
  exact hinj

variable (S : Type x) [CommRing S] [Algebra R S]

/-- An element of `S ⊗ A` is invariant if and only if the scalar extension of the first Hochschild
differential `a ↦ coact a - a ⊗ 1` kills it. -/
theorem mem_coinvariants_scalarExtension_iff (z : S ⊗[R] A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    z ∈ coinvariants S (S ⊗[R] H) (S ⊗[R] A) ↔
      (coactSubInclude R H A).baseChange S z = 0 := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  rw [scalarExtension_coinvariants_eq_equalizer, AlgHom.mem_equalizer, coactSubInclude,
    LinearMap.baseChange_sub, LinearMap.sub_apply, sub_eq_zero]
  simp only [AlgHom.coe_tensorProduct_map_id]

/-- **Surjectivity onto the invariants of a scalar extension.** If the cokernel of
`a ↦ coact a - a ⊗ 1` is flat, then for every coefficient algebra `S` the invariants of `S ⊗ A` are
the image of `S ⊗ A^{co H}`. -/
theorem range_map_val_coinvariants_eq
    [Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (coactSubInclude R H A))] :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val).range =
      coinvariants S (S ⊗[R] H) (S ⊗[R] A) := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  ext z
  rw [mem_coinvariants_scalarExtension_iff, ← LinearMap.mem_ker,
    LinearMap.ker_baseChange_of_flat_quotient_range,
    ker_coactSubInclude, ← Subalgebra.toSubmodule_baseChange,
    Subalgebra.mem_toSubmodule, Subalgebra.baseChange]

end Difference

variable (R : Type u) (H : Type v) (A : Type (max v w)) [CommRing R] [Semiring H] [Bialgebra R H]
  [Ring A] [Algebra R A] [ComoduleAlgebra R H A] (S : Type x) [CommRing S] [Algebra R S]

/-- The first Hochschild differential is `a ↦ coact a - a ⊗ 1`. -/
theorem hochschildDifferential_zero_eq_coactSubInclude :
    hochschildDifferential.{u, v, max v w} R H A 0 = coactSubInclude R H A :=
  LinearMap.ext fun a ↦
    (hochschildDifferential_zero_apply.{u, v, max v w} R H A a).trans (by simp)

section Dedekind

variable [IsDedekindDomain R] [Module.Flat R H] [Module.Flat R A]

variable [Module.IsTorsionFree R (Cohomology.cohomology.{u, v, w} R H A 1)]

/-- If `H` and `A` are flat over a Dedekind domain and `H¹(H, A)` is torsion-free, then for every
coefficient algebra `S` the invariants of `S ⊗ A` are the image of `S ⊗ A^{co H}`. -/
theorem range_map_val_coinvariants_eq_of_isTorsionFree :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val).range =
      coinvariants S (S ⊗[R] H) (S ⊗[R] A) :=
  have h := Cohomology.flat_quotient_range_hochschildDifferential_zero.{u, v, w} R H A
  haveI : Module.Flat R ((A ⊗[R] H) ⧸ LinearMap.range (coactSubInclude R H A)) := by
    rw [← hochschildDifferential_zero_eq_coactSubInclude]
    exact h
  range_map_val_coinvariants_eq R H A S

/-- **Invariants commute with every change of coefficients over a Dedekind domain.** If `H` and `A`
are flat and `H¹(H, A)` is torsion-free, then for every coefficient algebra `S` the canonical map
from `S ⊗ A^{co H}` to the invariants of `S ⊗ A` is an isomorphism of `S`-algebras. -/
noncomputable def coinvariantsScalarExtensionEquivOfIsTorsionFree :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    S ⊗[R] coinvariants R H A ≃ₐ[S] coinvariants S (S ⊗[R] H) (S ⊗[R] A) :=
  letI := scalarExtension (R := R) (H := H) (A := A) S
  AlgHom.equivOfRangeEq _ (map_val_coinvariants_injective R H A S)
    (range_map_val_coinvariants_eq_of_isTorsionFree.{u, v, w} R H A S)

/-- The isomorphism is the canonical map induced by the inclusion of the invariants. -/
@[simp]
theorem coe_coinvariantsScalarExtensionEquivOfIsTorsionFree (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    (coinvariantsScalarExtensionEquivOfIsTorsionFree.{u, v, w} R H A S z : S ⊗[R] A) =
      Algebra.TensorProduct.map (AlgHom.id S S) (coinvariants R H A).val z :=
  AlgHom.coe_equivOfRangeEq_apply _ _ _ z

/-- The isomorphism for torsion-free first cohomology agrees with the canonical map. -/
theorem coinvariantsScalarExtensionEquivOfIsTorsionFree_apply
    (z : S ⊗[R] coinvariants R H A) :
    letI := scalarExtension (R := R) (H := H) (A := A) S
    coinvariantsScalarExtensionEquivOfIsTorsionFree.{u, v, w} R H A S z =
      coinvariantsScalarExtension R H A S z := by
  let := scalarExtension (R := R) (H := H) (A := A) S
  exact Subtype.ext (by
    rw [coe_coinvariantsScalarExtensionEquivOfIsTorsionFree, coe_coinvariantsScalarExtension])

end Dedekind

end ComoduleAlgebra

end TauCeti

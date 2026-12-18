/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Pi
public import TauCeti.Algebra.WeakBialgebra.Basic

/-!
# Finite products of weak bialgebras

A finite product `Π i, A i` of weak bialgebras, with the pointwise algebra structure and Mathlib's
product coalgebra structure `Δ(single i a) = (single i ⊗ single i) (Δ a)`, is a weak bialgebra.
Its counital maps are computed componentwise.

Taking every factor to be the bialgebra `R` gives the algebra `n → R` of functions on a finite
type. It is the algebra of the discrete groupoid with object set `n`, whose only morphisms are
identities: its unit is the sum of the identities and `Δ(1) = ∑ i, eᵢ ⊗ eᵢ`, which differs from
`1 ⊗ 1` as soon as `n` has two elements and `R` is nontrivial (`Pi.comul_one_ne_one`). So for
such `n` and `R` this comultiplication does not make `n → R` a bialgebra. Both counital maps of
`n → R` are the identity.

## Main results

* `TauCeti.WeakBialgebra.instPi`: the weak bialgebra structure on a finite product.
* `TauCeti.WeakBialgebra.targetCounit_pi_apply`, `TauCeti.WeakBialgebra.sourceCounit_pi_apply`:
  the counital maps of a finite product are computed componentwise.
* `TauCeti.WeakBialgebra.targetCounit_fun`, `TauCeti.WeakBialgebra.sourceCounit_fun`: both
  counital maps of `n → R` are the identity.

## References

* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2]
-/

public section

open Coalgebra TensorProduct

namespace TauCeti

namespace WeakBialgebra

variable {R ι : Type*} [CommSemiring R] [DecidableEq ι] {A : ι → Type*}
  [Π i, Semiring (A i)]

section Pi

variable [Fintype ι] [Π i, WeakBialgebra R (A i)]

/-- A finite product of weak bialgebras is a weak bialgebra. -/
instance instPi : WeakBialgebra R (Π i, A i) where
  toAlgebra := Pi.algebra _ _
  toCoalgebra := Pi.instCoalgebra
  comul_mul f g := by
    rw [Pi.comul_eq_sum (f * g), Pi.comul_eq_sum g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Algebra.TensorProduct.mul_map_single_single, ← Pi.comul_apply_eq_map_proj, Pi.mul_apply,
      comul_mul]
  counit_mul_mul a b c := by
    simp only [Pi.counit_eq_sum, Pi.comul_eq_sum b, map_sum, map_map,
      Pi.counit_comp_mulLeft_comp_single, Pi.counit_comp_mulRight_comp_single, Pi.mul_apply,
      counit_mul_mul]
  counit_mul_mul_swap a b c := by
    simp only [Pi.counit_eq_sum, Pi.comul_eq_sum b, map_sum, map_map,
      Pi.counit_comp_mulLeft_comp_single, Pi.counit_comp_mulRight_comp_single, Pi.mul_apply,
      counit_mul_mul_swap]
  lTensor_comul_comul_one := by
    simp only [Pi.lTensor_comul_comul_eq_sum, Pi.assoc_comul_tmul_one_mul, Pi.one_apply,
      lTensor_comul_comul_one]
  lTensor_comul_comul_one_swap := by
    simp only [Pi.lTensor_comul_comul_eq_sum, Pi.one_tmul_comul_mul_assoc, Pi.one_apply,
      lTensor_comul_comul_one_swap]

/-- The target counital map of a finite product of weak bialgebras is computed componentwise. -/
@[simp]
theorem targetCounit_pi_apply (f : Π i, A i) (j : ι) :
    targetCounit R f j = targetCounit R (f j) := by
  have : targetCounit R f = ∑ i, Pi.single i (targetCounit R (f i)) := by
    simp only [targetCounit_apply, Pi.comul_eq_sum (1 : Π i, A i), Finset.sum_mul, map_sum,
      Algebra.TensorProduct.map_single_single_mul, TensorProduct.map_tmul, LinearMap.proj_apply,
      Pi.one_apply, Pi.lift_lsmul_counit_map_single]
  rw [this, Finset.univ_sum_single]

/-- The source counital map of a finite product of weak bialgebras is computed componentwise. -/
@[simp]
theorem sourceCounit_pi_apply (f : Π i, A i) (j : ι) :
    sourceCounit R f j = sourceCounit R (f j) := by
  have : sourceCounit R f = ∑ i, Pi.single i (sourceCounit R (f i)) := by
    simp only [sourceCounit_apply, Pi.comul_eq_sum (1 : Π i, A i), Finset.mul_sum, map_sum,
      Algebra.TensorProduct.mul_map_single_single, TensorProduct.map_tmul, LinearMap.proj_apply,
      Pi.one_apply, Pi.rid_lTensor_counit_map_single]
  rw [this, Finset.univ_sum_single]

end Pi

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- On the functions `n → R` on a finite type, the target counital map is the identity. -/
@[simp]
theorem targetCounit_fun (f : n → R) : targetCounit R f = f := by
  ext k
  simp

/-- On the functions `n → R` on a finite type, the source counital map is the identity. -/
@[simp]
theorem sourceCounit_fun (f : n → R) : sourceCounit R f = f := by
  ext k
  simp

end WeakBialgebra

end TauCeti

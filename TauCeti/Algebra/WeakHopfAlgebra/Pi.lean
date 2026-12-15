/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import TauCeti.Algebra.Coalgebra.Pi
public import TauCeti.Algebra.WeakHopfAlgebra.Basic

/-!
# The weak Hopf algebra of functions on a finite set

For a finite type `n`, the algebra `n → R` of `R`-valued functions with pointwise multiplication,
together with Mathlib's product coalgebra structure `Δ(eᵢ) = eᵢ ⊗ eᵢ`, `ε(eᵢ) = 1` on the
indicator functions `eᵢ`, is a weak Hopf algebra with antipode the identity. It is the algebra of
the discrete groupoid with object set `n`, whose only morphisms are identities: its unit is the
sum of the identities and `Δ(1) = ∑ i, eᵢ ⊗ eᵢ`, which differs from `1 ⊗ 1` as soon as `n` has
two elements. So for such `n` this comultiplication does not make `n → R` a bialgebra. Both
counital maps are the identity, so the target and source counital images are all of `n → R`.

## Main results

* `TauCeti.WeakBialgebra.instFun`, `TauCeti.WeakHopfAlgebra.instFun`: the weak bialgebra and
  weak Hopf algebra structures on `n → R`.
* `TauCeti.WeakBialgebra.targetCounit_fun`, `TauCeti.WeakBialgebra.sourceCounit_fun`: both
  counital maps of `n → R` are the identity.
* `TauCeti.WeakBialgebra.comul_one_fun_ne_one`: `Δ(1) ≠ 1 ⊗ 1` on `n → R` when `n` has two
  distinct elements and `R` is nontrivial.

## References

* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2]
-/

public section

open Coalgebra TensorProduct

variable {R n : Type*} [CommSemiring R] [Fintype n] [DecidableEq n]

namespace TauCeti

namespace WeakBialgebra

/-- The comultiplication of `n → R` is `Δ f = ∑ i, eᵢ ⊗ f i eᵢ`. -/
private theorem comul_eq_sum_single (f : n → R) :
    comul (R := R) f = ∑ i, Pi.single i 1 ⊗ₜ Pi.single i (f i) := by
  simp [Pi.comul_eq_sum]

/-- The algebra of functions on a finite set is a weak bialgebra. -/
instance instFun : WeakBialgebra R (n → R) where
  toAlgebra := inferInstance
  toCoalgebra := inferInstance
  comul_mul f g := by
    simp only [comul_eq_sum_single, Finset.sum_mul_sum, Algebra.TensorProduct.tmul_mul_tmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp [← Pi.single_mul]
    · intro j _ hj
      simp [← Pi.single_mul_left, Ne.symm hj]
    · simp
  counit_mul_mul a b c := by
    simp [comul_eq_sum_single, Pi.counit_eq_sum, map_sum, ← Pi.single_mul_left,
      ← Pi.single_mul_right, Pi.single_apply, mul_assoc]
  counit_mul_mul_swap a b c := by
    simp [comul_eq_sum_single, Pi.counit_eq_sum, map_sum, ← Pi.single_mul_right,
      Pi.single_apply, mul_comm, mul_left_comm]
  lTensor_comul_comul_one := by
    simp only [comul_eq_sum_single (1 : n → R), Pi.one_apply, map_sum, LinearMap.lTensor_tmul,
      Pi.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.coe_single,
      sum_tmul, tmul_sum, TensorProduct.assoc_tmul, Finset.sum_mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eq_comm, Finset.sum_eq_single i]
    · simp [← Pi.single_mul]
    · intro j _ hj
      simp [← Pi.single_mul_left, Ne.symm hj]
    · simp
  lTensor_comul_comul_one_swap := by
    simp only [comul_eq_sum_single (1 : n → R), Pi.one_apply, map_sum, LinearMap.lTensor_tmul,
      Pi.comul_single, CommSemiring.comul_apply, TensorProduct.map_tmul, LinearMap.coe_single,
      sum_tmul, tmul_sum, TensorProduct.assoc_tmul, Finset.sum_mul_sum,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [eq_comm, Finset.sum_eq_single i]
    · simp [← Pi.single_mul]
    · intro j _ hj
      simp [← Pi.single_mul_left, hj]
    · simp

/-- On functions on a finite set, multiplication after comultiplication is the identity. -/
theorem mul'_comp_comul_fun : LinearMap.mul' R (n → R) ∘ₗ comul = LinearMap.id :=
  LinearMap.ext fun f ↦ by simp [comul_eq_sum_single, ← Pi.single_mul, Finset.univ_sum_single]

/-- On functions on a finite set, the target counital map is the identity. -/
@[simp]
theorem targetCounit_fun (f : n → R) : targetCounit R f = f := by
  ext k
  simp [targetCounit_apply, comul_eq_sum_single (1 : n → R), Finset.sum_mul,
    Algebra.TensorProduct.tmul_mul_tmul, Pi.counit_eq_sum, ← Pi.single_mul_left, Pi.single_apply]

/-- On functions on a finite set, the source counital map is the identity. -/
@[simp]
theorem sourceCounit_fun (f : n → R) : sourceCounit R f = f := by
  ext k
  simp [sourceCounit_apply, comul_eq_sum_single (1 : n → R), Finset.mul_sum,
    Algebra.TensorProduct.tmul_mul_tmul, Pi.counit_eq_sum, ← Pi.single_mul_right, Pi.single_apply]

/-- The comultiplication of the algebra of functions on a finite set with two distinct elements is
not unital, so this weak bialgebra structure is not a bialgebra structure. -/
theorem comul_one_fun_ne_one [Nontrivial R] {i j : n} (hij : i ≠ j) :
    comul (R := R) (1 : n → R) ≠ 1 := by
  intro h
  have := congr(LinearMap.mul' R R (map (LinearMap.proj i) (LinearMap.proj j) $h))
  simp [comul_eq_sum_single, Algebra.TensorProduct.one_def, Pi.single_apply, hij] at this

end WeakBialgebra

namespace WeakHopfAlgebra

open WeakBialgebra

/-- The algebra of functions on a finite set is a weak Hopf algebra, with antipode the
identity. -/
instance instFun : WeakHopfAlgebra R (n → R) where
  antipode := LinearMap.id
  mul_antipode_lTensor_comul := by
    rw [LinearMap.lTensor_id, LinearMap.id_comp, mul'_comp_comul_fun]
    exact (LinearMap.ext targetCounit_fun).symm
  mul_antipode_rTensor_comul := by
    rw [LinearMap.rTensor_id, LinearMap.id_comp, mul'_comp_comul_fun]
    exact (LinearMap.ext sourceCounit_fun).symm
  antipode_mul_mul_antipode := by
    rw [LinearMap.rTensor_id, LinearMap.id_comp, mul'_comp_comul_fun, TensorProduct.map_id,
      LinearMap.id_comp, mul'_comp_comul_fun]

/-- The antipode of the algebra of functions on a finite set is the identity. -/
@[simp]
theorem antipode_fun_apply (f : n → R) : antipode R f = f :=
  rfl

end WeakHopfAlgebra

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.WeakBialgebra.Pi
public import TauCeti.Algebra.WeakHopfAlgebra.Basic

/-!
# Finite products of weak Hopf algebras

If every `A i` is a weak Hopf algebra, then the finite product weak bialgebra `Π i, A i` is a weak
Hopf algebra, with the antipode applied componentwise. In particular the algebra `n → R` of
functions on a finite type, the algebra of the discrete groupoid with object set `n`, is a weak
Hopf algebra whose antipode is the identity.

## Main results

* `TauCeti.WeakHopfAlgebra.instPi`: the weak Hopf algebra structure on a finite product.
* `TauCeti.WeakHopfAlgebra.antipode_pi_apply`: the antipode of a finite product is computed
  componentwise.
* `TauCeti.WeakHopfAlgebra.antipode_fun_apply`: the antipode of `n → R` is the identity.

## References

* [G. Böhm, F. Nill and K. Szlachányi, *Weak Hopf algebras I: Integral theory and
  C*-structure*, J. Algebra 221 (1999), §2]
-/

public section

open Coalgebra TensorProduct

namespace TauCeti

variable {R ι : Type*} [CommSemiring R] [DecidableEq ι] {A : ι → Type*}
  [Π i, Semiring (A i)]

namespace WeakHopfAlgebra

open WeakBialgebra

section Pi

variable [Fintype ι] [Π i, WeakHopfAlgebra R (A i)]

/-- A finite product of weak Hopf algebras is a weak Hopf algebra, with the antipode applied
componentwise. -/
instance instPi : WeakHopfAlgebra R (Π i, A i) where
  antipode := LinearMap.piMap fun i ↦ antipode R
  mul_antipode_lTensor_comul := LinearMap.ext fun f ↦ funext fun j ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.mul'_lTensor_piMap_comul_apply,
      mul_antipode_lTensor_comul_apply, targetCounit_pi_apply]
  mul_antipode_rTensor_comul := LinearMap.ext fun f ↦ funext fun j ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, Pi.mul'_rTensor_piMap_comul_apply,
      mul_antipode_rTensor_comul_apply, sourceCounit_pi_apply]
  antipode_mul_mul_antipode := LinearMap.ext fun f ↦ funext fun j ↦ by
    rw [LinearMap.comp_apply, LinearMap.comp_apply,
      Pi.mul'_map_comul_apply (F' := LinearMap.mul' R (A j) ∘ₗ (antipode R).rTensor _ ∘ₗ comul)
        (G' := antipode R) (fun g ↦ Pi.mul'_rTensor_piMap_comul_apply _ g j) (by simp) f]
    simpa using antipode_mul_mul_antipode_apply (f j)

/-- The antipode of a finite product of weak Hopf algebras is computed componentwise. -/
@[simp]
theorem antipode_pi_apply (f : Π i, A i) (j : ι) : antipode R f j = antipode R (f j) :=
  rfl

end Pi

/-- The antipode of the functions `n → R` on a finite type is the identity. -/
@[simp]
theorem antipode_fun_apply {n : Type*} [Fintype n] [DecidableEq n] (f : n → R) :
    antipode R f = f := by
  ext j
  simp

end WeakHopfAlgebra

end TauCeti

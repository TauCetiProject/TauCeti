/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Bialgebra.GeometricallyReductive
public import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Algebra.Module.LinearMap.DivisionRing
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.Integral

/-!
# Finite group schemes are geometrically reductive

A finite group scheme `G` over a field `k`, that is, a finite-dimensional commutative Hopf algebra
`H`, is geometrically reductive. The group scheme can be nonreduced, and its order can be divisible
by the characteristic; then it need not be linearly reductive.

For a finite group of points, the product of the translates of a linear form `v` is an invariant
polynomial function, and at a fixed vector `φ` its value is a power of `φ v`. For a group scheme the
product is replaced by the norm of the orbit function `coact v ∈ Sym V ⊗ H` over `Sym V`. Up to sign
it is the coefficient of degree `dim H` of the reversed characteristic polynomial of multiplication
by `coact v`, and these coefficients are invariant by
`TauCeti.ComoduleAlgebra.coeff_projectiveCharpolyRev_lmul_coact_mem_coinvariants`.

## Main results

* `TauCeti.Bialgebra.IsGeometricallyReductive.of_moduleFinite`: a finite-dimensional commutative
  Hopf algebra is geometrically reductive.

## References

* M. Demazure and A. Grothendieck, *Schémas en groupes (SGA 3)*, Exposé V, §4, for the norm
  construction of invariants.
* H. Borsari, W. Ferrer Santos, *Geometrically reductive Hopf algebras*, J. Algebra **152** (1992),
  65–77.
-/

public section

open scoped TensorProduct
open TauCeti.ComoduleAlgebra

namespace TauCeti.Bialgebra

universe u v

attribute [local instance] ComoduleAlgebra.symmetricAlgebra

variable {k : Type u} [Field k] {H : Type v}

/-- If `ψ` sends the coaction of `v` to `a ⊗ 1`, then the norm of `coact v` has the value
`a ^ dim H` at `ψ`, up to a sign. -/
private theorem lift_coeff_projectiveCharpolyRev [CommRing H] [HopfAlgebra k H] [Module.Finite k H]
    {V : Type u} [AddCommGroup V] [Module k V] [Comodule k H V] {ψ : Module.Dual k V} {v : V}
    {a : k}
    (h : ψ.rTensor H (Comodule.coact (R := k) (C := H) v) = a ⊗ₜ[k] 1) :
    SymmetricAlgebra.lift ψ ((LinearMap.projectiveCharpolyRev (Algebra.lmul (SymmetricAlgebra k V)
      (SymmetricAlgebra k V ⊗[k] H) (Comodule.coact (SymmetricAlgebra.ι k V v)))).coeff
        (Module.finrank k H)) = (-1) ^ Module.finrank k H * a ^ Module.finrank k H := by
  have hp := AlgHom.projectiveCharpolyRev_lmul_rTensor (SymmetricAlgebra.lift ψ)
    (Comodule.coact (R := k) (C := H) (SymmetricAlgebra.ι k V v))
  have ha : LinearMap.mul k (k ⊗[k] H) (a ⊗ₜ[k] 1) = a • LinearMap.id := by
    ext x
    simp [TensorProduct.smul_tmul']
  rw [LinearMap.rTensor_lift_coact_ι, h, ha] at hp
  have hc := congr(($hp).coeff (Module.finrank k (k ⊗[k] H)))
  rw [LinearMap.coeff_projectiveCharpolyRev_finrank, Polynomial.coeff_map,
    Module.finrank_baseChange, LinearMap.det_smul, LinearMap.det_id, mul_one,
    Module.finrank_baseChange] at hc
  rw [Algebra.coe_lmul_eq_mul]
  exact hc.symm

variable (k H) in
/-- **A finite group scheme over a field is geometrically reductive**: a finite-dimensional
commutative Hopf algebra is geometrically reductive. -/
theorem IsGeometricallyReductive.of_moduleFinite [CommSemiring H] [HopfAlgebra k H]
    [Module.Finite k H] : IsGeometricallyReductive k H := by
  let : CommRing H := (algebraMap k H).commSemiringToCommRing
  refine isGeometricallyReductive_iff_exists_lift_ne_algebraMapInv.2 fun V _ _ _ _ φ h0 hφ ↦ ?_
  let : AddCommGroup V := Module.addCommMonoidToAddCommGroup k
  obtain ⟨v, hv⟩ := LinearMap.surjective h0 1
  refine ⟨_, coeff_projectiveCharpolyRev_lmul_coact_mem_coinvariants (R := k) (H := H)
    (SymmetricAlgebra.ι k V v) (Module.finrank k H), ?_⟩
  have h1 := lift_coeff_projectiveCharpolyRev ((hφ v).trans (by rw [hv]))
  have h2 := lift_coeff_projectiveCharpolyRev (H := H) (ψ := (0 : Module.Dual k V)) (v := v)
    (a := 0) (by rw [LinearMap.rTensor_zero, LinearMap.zero_apply, TensorProduct.zero_tmul])
  have : Nontrivial H := (Bialgebra.counitAlgHom k H).toRingHom.domain_nontrivial
  rw [zero_pow Module.finrank_pos.ne', mul_zero] at h2
  rw [h1, SymmetricAlgebra.algebraMapInv, h2]
  simp

end TauCeti.Bialgebra

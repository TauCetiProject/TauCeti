/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
public import TauCeti.Algebra.Bialgebra.Tensor.Product
public import TauCeti.Algebra.HopfAlgebra.HopfIdeal.Augmentation
import TauCeti.RingTheory.KrullDimension.Zero

/-!
# Finite connected affine groups are infinitesimal

Let `H` be a finite commutative Hopf algebra over a field whose prime spectrum is connected. Then
every element of its augmentation ideal is nilpotent. In particular, if `H` is also reduced, then
its augmentation ideal is zero, so the affine group it represents is trivial.

A finite algebra over a field has Krull dimension zero, so its non-units are nilpotent when its
prime spectrum is connected (`RingHom.ker_le_nilradical_of_krullDimLE_zero`). The elements of the
augmentation ideal are non-units.

These arguments do not need finiteness over a field, and are stated for bialgebras which are
integral over a ring of Krull dimension at most zero.

It follows that the identity component of a finite reduced affine group is trivial.

Neither smoothness nor an algebraically closed or perfect base field is needed. Reducedness is
essential for triviality: the Frobenius kernel `αₚ` is finite and connected but not trivial.

## Main results

* `TauCeti.Bialgebra.isNilpotent_of_counit_eq_zero`: the augmentation ideal of a connected
  bialgebra which is integral over a zero-dimensional ring consists of nilpotent elements.
* `AlgHom.nilradical_eq_ker_projectRight_comp`: in a product of such a connected bialgebra with a
  reduced one, and in every subalgebra of it, the nilradical is the kernel of the projection to the
  reduced factor.
* `TauCeti.HopfIdeal.augmentation_eq_bot_of_isIntegral`: a connected reduced affine group which is
  integral over a zero-dimensional ring, for instance finite over a field, is trivial.
* `TauCeti.HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced`: the identity
  component of a finite reduced affine group is trivial.

## References

* J. S. Milne, *Algebraic Groups* (2017), §§1.d and 2.a.
-/

public section

open scoped TensorProduct

universe u v

/-- **A finite connected affine monoid is infinitesimal**: in a commutative bialgebra with connected
prime spectrum which is integral over a ring of Krull dimension at most zero, for instance finite
over a field, every element of the augmentation ideal is nilpotent. -/
theorem TauCeti.Bialgebra.isNilpotent_of_counit_eq_zero {k : Type u} {H : Type v} [CommRing k]
    [Ring.KrullDimLE 0 k] [CommRing H] [Bialgebra k H] [Algebra.IsIntegral k H]
    [ConnectedSpace (PrimeSpectrum H)] {x : H} (hx : Coalgebra.counit (R := k) x = 0) :
    IsNilpotent x := by
  have : Ring.KrullDimLE 0 H :=
    .mk₀ fun I _ ↦ Ideal.isMaximal_of_isIntegral_of_isMaximal_under (R := k) I inferInstance
  have : Nontrivial H := PrimeSpectrum.nonempty_iff_nontrivial.mp inferInstance
  have : Nontrivial k := Module.nontrivial k H
  refine mem_nilradical.mp <|
    (Bialgebra.counitAlgHom k H).toRingHom.ker_le_nilradical_of_krullDimLE_zero ?_
  rwa [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Bialgebra.counitAlgHom_apply]

/-- **The reduced factor of a product is its reduction.** Over a ring of Krull dimension at most
zero, for instance a field, let `N` be an integral commutative bialgebra with connected prime
spectrum, and let `E` be a reduced commutative bialgebra. If an algebra `H` embeds into `N ⊗ E`, for
instance if it is isomorphic to it, then the nilradical of `H` is the kernel of the projection to
`E`. -/
theorem AlgHom.nilradical_eq_ker_projectRight_comp {k H N E : Type*} [CommRing k]
    [Ring.KrullDimLE 0 k] [CommRing H] [Algebra k H] [CommRing N] [Bialgebra k N]
    [Algebra.IsIntegral k N] [ConnectedSpace (PrimeSpectrum N)] [CommRing E] [Bialgebra k E]
    [IsReduced E] (e : H →ₐ[k] N ⊗[k] E) (he : Function.Injective e) :
    nilradical H =
      RingHom.ker ((TauCeti.Bialgebra.TensorProduct.projectRight
        (R := k) (H₁ := N) (H₂ := E)).toAlgHom.comp e).toRingHom := by
  refine le_antisymm
    (fun _ hx ↦ RingHom.mem_ker.mpr ((mem_nilradical.mp hx).map _).eq_zero) fun x hx ↦ ?_
  -- Modulo the nilradical, `n ⊗ y` is `1 ⊗ ε(n) y`, since `n - ε(n)` is nilpotent.
  have key (z : N ⊗[k] E) :
      z - 1 ⊗ₜ TauCeti.Bialgebra.TensorProduct.projectRight (R := k) z ∈ nilradical (N ⊗[k] E) := by
    induction z with
    | add z w hz hw =>
      rw [map_add, TensorProduct.tmul_add, add_sub_add_comm]
      exact add_mem hz hw
    | tmul n y =>
      have hn : IsNilpotent (n - algebraMap k N (Coalgebra.counit n)) :=
        TauCeti.Bialgebra.isNilpotent_of_counit_eq_zero (k := k) (by simp)
      have h := (Commute.all _ (1 ⊗ₜ[k] y)).isNilpotent_mul_right
        (hn.map (Algebra.TensorProduct.includeLeft : N →ₐ[k] N ⊗[k] E))
      simpa [mem_nilradical, TensorProduct.sub_tmul, sub_mul, Algebra.algebraMap_eq_smul_one,
        ← TensorProduct.smul_tmul'] using h
  rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply,
    BialgHom.coe_toAlgHom] at hx
  have h := key (e x)
  rw [hx, TensorProduct.tmul_zero, sub_zero, mem_nilradical] at h
  exact (IsNilpotent.map_iff he).mp h

namespace TauCeti

/-- **A finite connected reduced affine group is trivial**: a reduced commutative Hopf algebra with
connected prime spectrum which is integral over a ring of Krull dimension at most zero, for instance
finite over a field, has zero augmentation ideal. -/
theorem HopfIdeal.augmentation_eq_bot_of_isIntegral {k : Type u} {H : Type v} [CommRing k]
    [Ring.KrullDimLE 0 k] [CommRing H] [HopfAlgebra k H] [Algebra.IsIntegral k H] [IsReduced H]
    [ConnectedSpace (PrimeSpectrum H)] : augmentation k H = ⊥ :=
  eq_bot_iff.mpr fun _ hx ↦ mem_bot.mpr
    (Bialgebra.isNilpotent_of_counit_eq_zero ((mem_augmentation k H).mp hx)).eq_zero

/-- The identity component of a finite reduced affine group over a field is trivial. -/
theorem HopfAlgebra.identityComponentHopfIdeal_eq_augmentation_of_isReduced {k : Type u} [Field k]
    {H : Type v} [CommRing H] [HopfAlgebra k H] [Module.Finite k H] [IsReduced H] :
    HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H) = HopfIdeal.augmentation k H := by
  let I := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)
  have := HopfAlgebra.connectedSpace_quotient_identityComponentHopfIdeal (k := k) (H := H)
  -- A finite reduced algebra is semisimple, so its quotient is semisimple and hence reduced.
  have : IsArtinianRing H := IsArtinianRing.of_finite k H
  have : IsSemisimpleRing H := IsArtinianRing.isSemisimpleRing_of_isReduced H
  have : IsSemisimpleRing (H ⧸ I.toIdeal) :=
    (Ideal.Quotient.mk I.toIdeal).isSemisimpleRing_of_surjective Ideal.Quotient.mk_surjective
  exact (HopfIdeal.augmentation_quotient_eq_bot_iff I).mp
    HopfIdeal.augmentation_eq_bot_of_isIntegral

end TauCeti

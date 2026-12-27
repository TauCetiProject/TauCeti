/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Points
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.Comultiplication
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import TauCeti.RingTheory.Idempotents.Connected.Spectrum

/-!
# The identity component of a finite semidirect product

A finite group acts on an affine group over a commutative ring. After scalar extension to
a field, the identity component of the semidirect product is the normal factor if and only
if that factor is connected over the field. This is an equality of closed subgroup schemes.

A homomorphism from a connected affine monoid scheme to the base-changed semidirect
product factors through the normal factor. For this kernel inclusion it suffices that the
only idempotent of the source coordinate ring killed by the counit is zero. Right exactness
allows us to change scalars even when the coefficient algebra is not flat.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.ConstantGroup

universe u

variable {k : Type u} [CommRing k] {Γ : Type u} [Group Γ] [Finite Γ]
  {H : _root_.CommHopfAlgCat.{u} k} (a : Γ →* Aut H)

open TauCeti.CommHopfAlgCat

section Ring

variable (K : Type*) [CommRing K] [Algebra k K]

/-- A homomorphism of affine monoid schemes into the base-changed semidirect product
factors through the normal factor if the counit of the source coordinate ring kills
no nonzero idempotents. This holds in particular when the source is connected. -/
theorem ker_baseChangeMap_coordinateInl_le_ker
    {B : Type*} [CommSemiring B] [Bialgebra K B]
    (hB : ∀ e : B, IsIdempotentElem e → Coalgebra.counit (R := K) e = 0 → e = 0)
    (q : baseChange (K := K) (action a).coordinateHopfAlgebra →ₐc[K] B) :
    RingHom.ker (baseChangeMap (K := K) (action a).coordinateInl).hom.toAlgHom.toRingHom ≤
      RingHom.ker q.toAlgHom.toRingHom := by
  -- Restricting the tensor map with first factor id over K to k gives the same ring map.
  refine le_of_eq_of_le (Algebra.TensorProduct.lTensor_ker (A := K)
    (action a).coordinateInl.hom.toAlgHom (action a).coordinateInl_surjective) ?_
  rw [Ideal.map_le_iff_le_comap]
  -- Use a quotient to obtain a point in the universe of the original group even for large B.
  let I : Ideal (action a).coordinateHopfAlgebra :=
    Ideal.comap Algebra.TensorProduct.includeRightRingHom (RingHom.ker q.toAlgHom.toRingHom)
  let p := toConv (Ideal.Quotient.mkₐ k I)
  obtain ⟨n, hn⟩ := exists_mapDomain_coordinateInl_eq a (p := p) fun e he h0 ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    rw [Ideal.mem_comap, BialgHom.mem_ker_toAlgHom_toRingHom]
    have hi := he.map (Algebra.TensorProduct.includeRightRingHom
      (R := k) (A := K) (B := (action a).coordinateHopfAlgebra))
    apply hB _ (hi.map q)
    rw [CoalgHomClass.counit_comp_apply, ← CoalgHomClass.counit_comp_apply
      (baseChangeMap (K := K) (action a).coordinateInl).hom]
    have ht : Algebra.TensorProduct.includeRightRingHom (R := k) (A := K) e = 1 ⊗ₜ[k] e := rfl
    rw [ht, baseChangeMap_apply_tmul, h0, TensorProduct.tmul_zero, map_zero]
  intro x hx
  rw [RingHom.mem_ker, RingHom.coe_coe, BialgHom.coe_toAlgHom] at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  -- The point p is the quotient map equipped with the convolution multiplication.
  change p.ofConv x = 0
  rw [← hn, BialgHom.mapDomain_apply_apply, hx, map_zero]

end Ring

variable (K : Type*) [Field K] [Algebra k K]

/-- The identity component after base change to a field is the copy of the
normal factor precisely when that factor is connected over the field. One can start with an
integral model and pass to the fibre over any field of characteristic zero or positive
characteristic. The equality holds for the defining ideals, even for nonreduced fibres. -/
theorem identityComponentHopfIdeal_toIdeal_eq_ker_baseChangeMap_coordinateInl_iff
    [Algebra.FiniteType K (baseChange (K := K) (action a).coordinateHopfAlgebra)] :
    (HopfAlgebra.identityComponentHopfIdeal (k := K)
      (H := baseChange (K := K) (action a).coordinateHopfAlgebra)).toIdeal =
      RingHom.ker (baseChangeMap (K := K) (action a).coordinateInl).hom.toAlgHom.toRingHom ↔
      ConnectedSpace (PrimeSpectrum (baseChange (K := K) H)) := by
  let S := baseChange (K := K) (action a).coordinateHopfAlgebra
  let I := HopfAlgebra.identityComponentHopfIdeal (k := K) (H := S)
  have hI : ConnectedSpace (PrimeSpectrum (S ⧸ I.toIdeal)) :=
    HopfAlgebra.connectedSpace_quotient_identityComponentHopfIdeal (k := K) (H := S)
  constructor
  · intro h
    rw [show I.toIdeal = _ from h] at hI
    let e := RingHom.quotientKerEquivOfSurjective
      (f := (baseChangeMap (K := K) (action a).coordinateInl).hom.toAlgHom.toRingHom)
      (baseChangeMap_surjective (action a).coordinateInl (action a).coordinateInl_surjective)
    exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mp hI
  intro h
  refine le_antisymm (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker
    (baseChangeMap (K := K) (action a).coordinateInl).hom) ?_
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  refine ker_baseChangeMap_coordinateInl_le_ker a K ?_
    (Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal) hx
  intro e he h0
  rcases he.eq_zero_or_eq_one_of_preconnectedSpace with h | h
  · exact h
  · rw [h, _root_.Bialgebra.counit_one] at h0
    exact (one_ne_zero h0).elim

end TauCeti.ConstantGroup

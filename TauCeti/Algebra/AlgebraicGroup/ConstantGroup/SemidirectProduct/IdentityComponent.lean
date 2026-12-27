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

For the algebraic group used to test a Galois section, projection onto the finite
splitting group has connected kernel. The equality below is an equality of closed
subgroup schemes. It applies to a possibly nonreduced normal factor over any field.

The proof uses the idempotents of the finite factor after scalar extension. This lets
us start with a group over ℤ and compare its field fibres without assuming flatness
of the coefficient field over ℤ.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti.ConstantGroup

universe u

variable {k : Type u} [CommRing k] {Γ : Type u} [Group Γ] [Finite Γ]
  {H : _root_.CommHopfAlgCat.{u} k} (a : Γ →* Aut H)

local notation "D" => action a

open TauCeti.CommHopfAlgCat

section Ring

variable (K : Type*) [CommRing K] [Algebra k K]

/-- Even after changing the base, a map from a connected affine monoid lands
in the normal factor. The normal factor itself can be disconnected. -/
theorem ker_baseChangeMap_coordinateInl_le_ker
    {B : Type*} [CommSemiring B] [Bialgebra K B] [PreconnectedSpace (PrimeSpectrum B)]
    (q : baseChange (K := K) (D).coordinateHopfAlgebra →ₐc[K] B) :
    RingHom.ker (baseChangeMap (K := K) (D).coordinateInl).hom.toAlgHom.toRingHom ≤
      RingHom.ker q.toAlgHom.toRingHom := by
  let : CommRing B := (algebraMap K B).commSemiringToCommRing
  change RingHom.ker (Algebra.TensorProduct.map (AlgHom.id k K) (D).coordinateInl.hom.toAlgHom :
    K ⊗[k] (D).coordinateHopfAlgebra →+* K ⊗[k] H) ≤ _
  rw [Algebra.TensorProduct.lTensor_ker _ (D).coordinateInl_surjective,
    Ideal.map_le_iff_le_comap]
  -- Factor the quotient point over the original base. Right exactness then suffices,
  -- even when the change of scalars is not flat.
  let I : Ideal (D).coordinateHopfAlgebra :=
    Ideal.comap Algebra.TensorProduct.includeRightRingHom (RingHom.ker q.toAlgHom.toRingHom)
  let p := toConv (Ideal.Quotient.mkₐ k I)
  obtain ⟨n, hn⟩ := exists_mapDomain_coordinateInl_eq a (p := p) fun e he h0 ↦ by
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    change q (1 ⊗ₜ[k] e) = 0
    have hi := he.map (Algebra.TensorProduct.includeRightRingHom
      (R := k) (A := K) (B := (D).coordinateHopfAlgebra))
    rcases (hi.map q).eq_zero_or_eq_one_of_preconnectedSpace with h | h
    · exact h
    change q (1 ⊗ₜ[k] e) = 1 at h
    have hq := CoalgHomClass.counit_comp_apply q (1 ⊗ₜ[k] e)
    rw [h, _root_.Bialgebra.counit_one, ← CoalgHomClass.counit_comp_apply
      (baseChangeMap (K := K) (D).coordinateInl).hom, baseChangeMap_apply_tmul, h0,
      TensorProduct.tmul_zero, map_zero] at hq
    rw [h, ← map_one (algebraMap K B), hq, map_zero]
  intro x hx
  change (D).coordinateInl.hom x = 0 at hx
  change x ∈ I
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change p.ofConv x = 0
  rw [← hn, BialgHom.mapDomain_apply_apply, hx, map_zero]

end Ring

variable (K : Type*) [Field K] [Algebra k K]

/-- The identity component after base change to a field is the copy of the
normal factor precisely when that factor is connected over the field. In particular one
may start with an integral model and take geometric points in characteristic
zero or in positive characteristic. -/
theorem identityComponentHopfIdeal_toIdeal_eq_ker_baseChangeMap_coordinateInl_iff
    [Algebra.FiniteType K (baseChange (K := K) (D).coordinateHopfAlgebra)] :
    (HopfAlgebra.identityComponentHopfIdeal (k := K)
      (H := baseChange (K := K) (D).coordinateHopfAlgebra)).toIdeal =
      RingHom.ker (baseChangeMap (K := K) (D).coordinateInl).hom.toAlgHom.toRingHom ↔
      ConnectedSpace (PrimeSpectrum (baseChange (K := K) H)) := by
  let S := baseChange (K := K) (D).coordinateHopfAlgebra
  let I := HopfAlgebra.identityComponentHopfIdeal (k := K) (H := S)
  have hI : ConnectedSpace (PrimeSpectrum (S ⧸ I.toIdeal)) := by
    let _ : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing K _
    unfold I
    rw [HopfAlgebra.identityComponentHopfIdeal_toIdeal]
    exact PrimeSpectrum.connectedSpace_quotient_connectedComponentIdeal
      (Bialgebra.augmentationPoint K S)
  constructor
  · intro h
    rw [show I.toIdeal = _ from h] at hI
    let e := RingHom.quotientKerEquivOfSurjective
      (f := (baseChangeMap (K := K) (D).coordinateInl).hom.toAlgHom.toRingHom)
      (baseChangeMap_surjective (D).coordinateInl (D).coordinateInl_surjective)
    exact (PrimeSpectrum.homeomorphOfRingEquiv e).connectedSpace_iff.mp hI
  intro h
  refine le_antisymm (HopfAlgebra.identityComponentHopfIdeal_toIdeal_le_ker
    (baseChangeMap (K := K) (D).coordinateInl).hom) ?_
  intro x hx
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact ker_baseChangeMap_coordinateInl_le_ker a K
    (Bialgebra.Quotient.mkBialgHom (R := K) I.toIdeal) hx

end TauCeti.ConstantGroup

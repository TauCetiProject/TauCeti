/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Comodule
public import TauCeti.Algebra.Coalgebra.Subcoalgebra.GroupLike
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.FiniteType
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Takeuchi.Kernel
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.FiniteEtale
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Normal.Image
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Kernel.Basic
import TauCeti.Algebra.AlgebraicGroup.Unipotent.Morphism

/-!
# Homomorphisms from diagonalizable groups modulo a normal unipotent subgroup

Let `N` be a reduced unipotent normal subgroup of a reduced connected affine group `G` of finite
type over an algebraically closed field, and let `u` and `s` be homomorphisms from a diagonalizable
group `D` to `G` that agree modulo `N`. This file proves that `u` and `s` agree modulo the identity
component `N°` of `N`. The finite group `N ⧸ N°` is normal in the connected group `G ⧸ N°`, hence
central, so the ratio `u s⁻¹` induces a homomorphism from `D` to this unipotent group, which is
trivial.

## Main declarations

* `TauCeti.mul_inv_mem_quotientPointsSubgroup_identityComponent`: two homomorphisms from a
  diagonalizable group that agree modulo a normal unipotent subgroup agree modulo its identity
  component.

## References

* J. S. Milne, *Algebraic Groups* (2017), Corollary 14.18, p. 284.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u

variable {k : Type u} [Field k]

/-- The assertion of `mul_inv_mem_quotientPointsSubgroup_identityComponent`, for a given quotient
map by the identity component. -/
private theorem mapDomain_eq_of_mul_inv_mem_quotientPointsSubgroup
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [ConnectedSpace (PrimeSpectrum G)]
    {K : HopfIdeal k G} (hK : K.IsNormal) [IsReduced (FiniteTypeCommHopfAlgCat.quotient G K)]
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj K))
    {Q : _root_.CommHopfAlgCat.{u} k} (π : Q ⟶ G.obj) (hπ : Function.Injective π.hom)
    (hker : CommHopfAlgCat.kernelHopfIdeal π = K.identityComponent)
    {B : Type u} [CommRing B] [Bialgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj K (CommAlgCat.of k B)) :
    BialgHom.mapDomain π.hom (toConv u.toAlgHom) =
      BialgHom.mapDomain π.hom (toConv s.toAlgHom) := by
  let F : HopfIdeal k Q := K.comap π.hom
  have hF : F.IsNormal := hK.comap_of_injective π.hom hπ
  have hle : F.map π.hom ≤ K := HopfIdeal.map_le_iff.mpr fun x hx ↦ HopfIdeal.mem_comap.mp hx
  have hj := CommHopfAlgCat.quotientMap_injective_of_comap_le F K π hle
    (HopfIdeal.comap_toIdeal K π.hom).ge
  have : IsReduced (CommHopfAlgCat.quotient Q F) := isReduced_of_injective _ hj
  have : Module.Finite k (CommHopfAlgCat.quotient Q F) :=
    FiniteTypeCommHopfAlgCat.moduleFinite_quotient_comap_of_kernelHopfIdeal_le_identityComponent π
      hker.le
  have hFU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient Q F) := hU.of_injective _ hj
  have : ConnectedSpace (PrimeSpectrum Q) :=
    RingHom.connectedSpace_primeSpectrum_of_injective (π.hom : Q →+* G) hπ
  -- A finite reduced normal subgroup of a connected group is central.
  have hcent : F.IsCentral := hF.isCentral_of_finite_of_isReduced_of_connectedSpace
  have hcomp := BialgHom.mapDomain_toConv_toAlgHom (H₃ := B) π.hom
  rw [hcomp, hcomp, hFU.eq_of_mul_inv_mem_quotientPointsSubgroup_of_isCentral hcent hB
    (u.comp π.hom) (s.comp π.hom) ?_]
  rw [← hcomp, ← hcomp, ← map_inv, ← map_mul, CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  intro x hx
  rw [BialgHom.mapDomain_apply_apply]
  exact (CommHopfAlgCat.mem_quotientPointsSubgroup_iff G.obj K _ _).mp h _
    (HopfIdeal.mem_comap.mp hx)

/-- **Homomorphisms from a diagonalizable group that agree modulo a normal unipotent subgroup agree
modulo its identity component.** Let `K` cut out a reduced unipotent normal subgroup `N` of a
reduced connected affine group `G` of finite type over an algebraically closed field, and let `u`
and `s` be homomorphisms from a diagonalizable group to `G`. If `u s⁻¹` takes values in `N`, then it
takes values in the identity component of `N`. -/
theorem mul_inv_mem_quotientPointsSubgroup_identityComponent [IsAlgClosed k]
    {G : FiniteTypeCommHopfAlgCat.{u, u} k} [IsReduced G] [ConnectedSpace (PrimeSpectrum G)]
    {K : HopfIdeal k G} (hK : K.IsNormal) [IsReduced (FiniteTypeCommHopfAlgCat.quotient G K)]
    (hU : unipotentCommHopfAlgProperty k (CommHopfAlgCat.quotient G.obj K))
    {B : Type u} [CommRing B] [Bialgebra k B]
    (hB : Subcoalgebra.groupLikeSetSpan (R := k) (C := B) Set.univ = ⊤) (u s : G →ₐc[k] B)
    (h : toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj K (CommAlgCat.of k B)) :
    toConv u.toAlgHom * (toConv s.toAlgHom)⁻¹ ∈
      CommHopfAlgCat.quotientPointsSubgroup G.obj K.identityComponent (CommAlgCat.of k B) := by
  have hM := hK.identityComponent
  have hker := CommHopfAlgCat.kernelHopfIdeal_coinvariantsι hM
  have h1 := mapDomain_eq_of_mul_inv_mem_quotientPointsSubgroup hK hU _
    (CommHopfAlgCat.faithfullyFlat_coinvariantsι hM).injective hker hB u s h
  rw [← hker]
  exact (CommHopfAlgCat.mul_inv_mem_quotientPointsSubgroup_kernelHopfIdeal_iff _).mpr h1

end TauCeti

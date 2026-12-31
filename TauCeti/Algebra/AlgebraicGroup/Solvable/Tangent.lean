/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Tangent
public import TauCeti.Algebra.AlgebraicGroup.Representation.Differential
public import TauCeti.Algebra.AlgebraicGroup.Solvable.Lie
public import TauCeti.Algebra.AlgebraicGroup.Solvable.LieKolchin
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Tangent
import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
import TauCeti.Algebra.Coalgebra.Subcomodule.Finite
import TauCeti.Algebra.Lie.Solvable.Derived
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Lie algebras of solvable affine groups

A geometrically reduced finite-type affine group with solvable geometric points has solvable
Lie algebra, in every characteristic. Over an algebraically closed field, the identity component
has the same Lie algebra, and Lie--Kolchin embeds it into an upper triangular general linear
group. The differential is injective and the upper triangular tangent Lie algebra is solvable.
Scalar extension and faithful-flat descent of Lie solvability give the general field case.

In characteristic zero this completes the equivalence between geometric solvability of a
geometrically connected group and solvability of its Lie algebra. The reverse implication
is `geometricallySolvablePointsCommHopfAlgProperty.of_geometricallyConnected_of_isSolvable_lie`.
This comparison is used when relating solvable group radicals to Lie-algebra radicals.

Lie's theorem then applies to representations: over a field of characteristic zero, a nonzero
subspace of a representation that is stable under a solvable subalgebra `L` of the Lie algebra of
the group contains a nonzero vector killed by all brackets of elements of `L`
(`Comodule.exists_ne_zero_forall_differential_lie_eq_zero`). In particular, this holds for the Lie
algebra of a geometrically solvable subgroup
(`geometricallySolvablePointsCommHopfAlgProperty.exists_ne_zero_forall_differential_lie_eq_zero`).

Reducedness is essential in positive characteristic: geometric points alone do not detect
infinitesimal groups. Connectedness is essential for the characteristic-zero converse,
since a finite group has zero Lie algebra.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapters 10 and 16.
* J. E. Humphreys, *Linear Algebraic Groups*, §13.
-/

public section

open CategoryTheory WithConv
open scoped TensorProduct

namespace TauCeti

universe u

noncomputable section

/-- Over an algebraically closed field, a reduced affine group of finite type with solvable
rational points has solvable Lie algebra, in every characteristic. -/
theorem isSolvable_lieAlgebra_of_isSolvable_points
    {k : Type u} [Field k] [IsAlgClosed k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    [IsReduced H] [Group.IsSolvable (WithConv (H →ₐ[k] k))] :
    LieAlgebra.IsSolvable (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  -- The identity component is reduced (`isReduced_identityComponent`) and connected with
  -- solvable points, and has the same Lie algebra.
  let Q := FiniteTypeCommHopfAlgCat.identityComponent H
  have : Group.IsSolvable (WithConv (Q →ₐ[k] k)) :=
    Group.isSolvable_of_isSolvable_injective
      (f := GrpCat.Hom.hom (CommHopfAlgCat.quotientPointsHom H.obj
        (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) (CommAlgCat.of k k)))
      (CommHopfAlgCat.quotientPointsHom_injective _ _ _)
  have hQ : LieAlgebra.IsSolvable (Derivation k Q (Bialgebra.CounitAlgebra k Q k)) := by
    obtain ⟨n, f, hf⟩ := exists_upperTriangular_surjective_of_weight_vectors
      (k := k) (H := Q) fun _ _ _ _ _ _ ↦
        Comodule.hasNonzeroWeightVector_of_isSolvable (k := k) (H := Q)
    exact Function.Injective.lieAlgebra_isSolvable (R := k)
      (f := derivationCompLieHom (B := k) f.hom)
      (derivationCompLieHom_injective_of_surjective (B := k) f.hom hf)
  let I := HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)
  have hI : I.lieSubalgebra (B := k) = ⊤ :=
    HopfIdeal.lieSubalgebra_identityComponentHopfIdeal_eq_top
  have hsub : LieAlgebra.IsSolvable (I.lieSubalgebra (B := k)) :=
    (LieAlgebra.solvable_iff_equiv_solvable (HopfIdeal.quotientLieEquiv (B := k) I)).mp hQ
  exact (LieAlgebra.solvable_iff_equiv_solvable
    ((LieEquiv.ofEq _ _ (by rw [hI])).trans LieSubalgebra.topEquiv)).mp hsub

/-- The Lie algebra of a geometrically reduced solvable affine group of finite type is solvable,
over every field. -/
theorem geometricallySolvablePointsCommHopfAlgProperty.isSolvable_lieAlgebra
    {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    [Algebra.IsGeometricallyReduced k H]
    (hsolv : geometricallySolvablePointsCommHopfAlgProperty k H.obj) :
    LieAlgebra.IsSolvable (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  let K := AlgebraicClosure k
  let HK := FiniteTypeCommHopfAlgCat.baseChange (K := K) H
  let _ : IsReduced HK := inferInstance
  let _ : Group.IsSolvable (WithConv (H →ₐ[k] K)) :=
    (geometricallySolvablePointsCommHopfAlgProperty_iff k H.obj).mp hsolv
  let e := (AlgHom.baseChangePointsMulEquiv (k := k) (K := K) (A := H) (R := K)).symm
  let _ : Group.IsSolvable (WithConv (HK →ₐ[K] K)) :=
    Group.isSolvable_of_isSolvable_injective (f := e.toMonoidHom) e.injective
  have hHK := isSolvable_lieAlgebra_of_isSolvable_points (H := HK)
  let eLie := Derivation.tangentScalarExtensionLieEquiv.trans
    (tangentBaseChangeLieEquiv (R := k) (K := K) (H := H))
  have htensor := (LieAlgebra.solvable_iff_equiv_solvable eLie).mpr hHK
  have hdual := (LieAlgebra.isSolvable_tensorProduct_iff
    (R := k) (A := K) (L := Module.Dual k (Bialgebra.CotangentSpace k H))).mp htensor
  exact (LieAlgebra.solvable_iff_equiv_solvable Derivation.cotangentDualLieEquiv).mp hdual

/-- A geometrically connected finite-type affine group in characteristic zero is geometrically
solvable exactly when its Lie algebra is solvable. Smoothness follows from Cartier's theorem. -/
theorem geometricallySolvablePointsCommHopfAlgProperty_iff_isSolvable_lieAlgebra
    {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hconn : geometricallyConnectedCommHopfAlgProperty k H.obj) :
    geometricallySolvablePointsCommHopfAlgProperty k H.obj ↔
      LieAlgebra.IsSolvable (Derivation k H (Bialgebra.CounitAlgebra k H k)) := by
  let _ : Algebra.Smooth k H :=
    (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k H.obj)
  constructor
  · exact fun hsolv ↦ hsolv.isSolvable_lieAlgebra
  · intro hlie
    let _ := hlie
    exact geometricallySolvablePointsCommHopfAlgProperty.of_geometricallyConnected_of_isSolvable_lie
      hconn

attribute [local instance 100] LieRing.ofAssociativeRing in
/-- **Lie's theorem for a solvable algebra of tangent vectors.** Let `L` be a solvable subalgebra of
the Lie algebra of tangent vectors of a commutative bialgebra over a field of characteristic zero,
for example of the coordinate ring of an affine group. Then a nonzero subspace of a comodule that is
stable under `L` contains a nonzero vector that all brackets of elements of `L` kill. The subspace
need not be finite-dimensional, because comodules are locally finite. -/
theorem Comodule.exists_ne_zero_forall_differential_lie_eq_zero {k : Type*} [Field k] [CharZero k]
    {H : Type*} [CommRing H] [Bialgebra k H]
    (L : LieSubalgebra k (Derivation k H (Bialgebra.CounitAlgebra k H k))) [LieAlgebra.IsSolvable L]
    {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M] {V : Submodule k M} (hV0 : V ≠ ⊥)
    (hV : ∀ z ∈ L, ∀ v ∈ V, Comodule.differential (R := k) (H := H) z v ∈ V) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ x ∈ L, ∀ y ∈ L,
      Comodule.differential (R := k) (H := H) ⁅x, y⁆ v = 0 := by
  let ρ := (Comodule.differential (R := k) (H := H) (M := M)).comp L.incl
  let _ : LieRingModule L M := LieRingModule.compLieHom M ρ
  have : LieModule k L M := LieModule.compLieHom M ρ
  have hρ (z : L) (v : M) : ⁅z, v⁆ = Comodule.differential (R := k) (H := H) z v := by
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, LieHom.comp_apply,
      LieSubalgebra.coe_incl]
  -- Replace `V` by its intersection with a finite-dimensional subrepresentation that meets it.
  obtain ⟨w, hwV, hw0⟩ := (Submodule.ne_bot_iff V).mp hV0
  obtain ⟨N, hN, hwN⟩ := Subcomodule.exists_finite_subcomodule_mem (R := k) (C := H) w
  let V' : LieSubmodule k L M :=
    { V ⊓ N.toSubmodule with
      lie_mem := fun {z v} hv ↦ by
        rw [hρ]
        exact ⟨hV z z.property v hv.1, N.differential_mem _ hv.2⟩ }
  have : Module.Finite k V' := Submodule.finiteDimensional_inf_right V N.toSubmodule
  have : Nontrivial V' := ⟨⟨w, hwV, hwN⟩, 0, fun h ↦ hw0 (congrArg Subtype.val h)⟩
  obtain ⟨v, hv0, hv⟩ := exists_ne_zero_forall_lie_lie_eq_zero k L V'
  refine ⟨v, v.property.1, fun h ↦ hv0 (Subtype.ext h), fun x hx y hy ↦ ?_⟩
  have h := congrArg Subtype.val (hv ⟨x, hx⟩ ⟨y, hy⟩)
  rwa [LieSubmodule.coe_bracket, hρ, LieSubalgebra.coe_bracket, LieSubmodule.coe_zero] at h

/-- **Lie's theorem for a solvable subgroup.** Let `I` cut out a geometrically solvable subgroup `B`
of an affine group of finite type over a field of characteristic zero. Then a nonzero subspace of a
representation that is stable under `Lie B` contains a nonzero vector that all brackets of elements
of `Lie B` kill. The subgroup `B` need not be connected. -/
theorem
    geometricallySolvablePointsCommHopfAlgProperty.exists_ne_zero_forall_differential_lie_eq_zero
    {k : Type u} [Field k] [CharZero k] {H : FiniteTypeCommHopfAlgCat.{u, u} k} {I : HopfIdeal k H}
    (hI : geometricallySolvablePointsCommHopfAlgProperty k
      (FiniteTypeCommHopfAlgCat.quotient H I).obj)
    {M : Type*} [AddCommGroup M] [Module k M] [Comodule k H M]
    {V : Submodule k M} (hV0 : V ≠ ⊥)
    (hV : ∀ z ∈ I.lieSubalgebra (B := k), ∀ v ∈ V,
      Comodule.differential (R := k) (H := H) z v ∈ V) :
    ∃ v ∈ V, v ≠ 0 ∧ ∀ x ∈ I.lieSubalgebra (B := k), ∀ y ∈ I.lieSubalgebra (B := k),
      Comodule.differential (R := k) (H := H) ⁅x, y⁆ v = 0 := by
  have : LieAlgebra.IsSolvable (I.lieSubalgebra (B := k)) := by
    have : Algebra.Smooth k (FiniteTypeCommHopfAlgCat.quotient H I) :=
      (smoothCommHopfAlgProperty_iff _).mp (smoothCommHopfAlgProperty_of_charZero k _)
    have := hI.isSolvable_lieAlgebra
    exact (I.quotientLieEquiv (B := k)).surjective.lieAlgebra_isSolvable
  exact Comodule.exists_ne_zero_forall_differential_lie_eq_zero _ hV0 hV

end

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.ComponentGroup.Coordinate
public import TauCeti.Algebra.AlgebraicGroup.GeometricallyReduced.FaithfullyFlat
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Kernel.Coinvariants
public import TauCeti.RingTheory.Etale.Reduced
import Mathlib.RingTheory.Etale.Descent
import TauCeti.Algebra.AlgebraicGroup.Connected.Descent
import TauCeti.Algebra.AlgebraicGroup.FiniteType.BaseChange
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.BaseChange
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Finite étale quotients by subgroups containing the identity component

Over a field, the coinvariants of a closed subgroup containing the identity component of an affine
group of finite type form a finite étale algebra. For a normal subgroup of a geometrically
reduced group this is the coordinate algebra of the affine group representing the fppf quotient
(`TauCeti.CommHopfAlgCat.coinvariantsFppfQuotientIso`); without reducedness of the ambient group
that representability is not proved here. Neither the ambient group nor the subgroup needs to be
reduced, the field need not be perfect, and neither finiteness nor étaleness of the invariant
algebra requires normality.

Over an algebraically closed field, the identity-component coinvariants are the functions on the
finite constant group of connected components. Over a general field, the invariant algebra and
the identity component both commute with extension to an algebraic closure, and étaleness
descends along the extension.

For a normal subgroup containing the identity component, the invariant Hopf algebra is therefore
a finite étale Hopf subalgebra of the identity-component invariants.

## Main declarations

* `TauCeti.FiniteTypeCommHopfAlgCat.coinvariants_identityComponentHopfIdeal_eq_range` and
  `TauCeti.FiniteTypeCommHopfAlgCat.componentCoinvariantsIso`: over an algebraically closed
  field, the identity-component coinvariants are the functions on the constant component group.
* `TauCeti.FiniteTypeCommHopfAlgCat.algebraEtale_coinvariants_of_le_identityComponentHopfIdeal`
  and `TauCeti.FiniteTypeCommHopfAlgCat.moduleFinite_coinvariants_of_le_identityComponentHopfIdeal`:
  over any field, the invariant algebra of a subgroup containing the identity component is
  finite étale.

## References

* J. S. Milne, *Algebraic Groups* (2017), §5, quotients and component groups.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §§6.7 and 16.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/- The component coordinate map and its scheme-theoretic kernel come from
`Connected.ComponentGroup.Coordinate`. Faithfully flat descent identifies its range
with the identity-component coinvariants. -/
/-- The functions invariant under the identity component are exactly the pullbacks of
functions on the finite component group, including for nonreduced affine groups. -/
@[simp]
theorem coinvariants_identityComponentHopfIdeal_eq_range [IsAlgClosed k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)).coinvariants =
      (componentCoordinateMap H).range := by
  have hmap : (componentCoordinateHom H).hom.toAlgHom = componentCoordinateMap H :=
    AlgHom.ext (componentCoordinateHom_apply H)
  rw [← hmap, ← kernelHopfIdeal_componentCoordinateHom H]
  apply CommHopfAlgCat.coinvariants_kernelHopfIdeal_eq_range
  apply (CommHopfAlgCat.faithfullyFlat_iff_injective_of_isGeometricallyReduced
    (componentCoordinateHom H)).mpr
  exact componentCoordinateHom_injective H

/-- The constant component coordinate algebra is canonically isomorphic to the
identity-component coinvariants, including for nonreduced affine groups. -/
noncomputable def componentCoinvariantsIso [IsAlgClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    CommHopfAlgCat.of k
        (ConstantGroup.coordinateRing k (ConnectedComponents (PrimeSpectrum H))) ≅
      CommHopfAlgCat.coinvariants (isNormal_identityComponentHopfIdeal H) := by
  let f := CommHopfAlgCat.liftCoinvariants (isNormal_identityComponentHopfIdeal H)
    (componentCoordinateHom H) (kernelHopfIdeal_componentCoordinateHom H).le
  have hff := (CommHopfAlgCat.faithfullyFlat_iff_injective_of_isGeometricallyReduced
    (componentCoordinateHom H)).mpr (componentCoordinateHom_injective H)
  have hbij := CommHopfAlgCat.bijective_liftCoinvariants_of_faithfullyFlat
    (isNormal_identityComponentHopfIdeal H) (componentCoordinateHom H) hff
    (kernelHopfIdeal_componentCoordinateHom H)
  let _ : IsIso f := (ConcreteCategory.isIso_iff_bijective f).mpr hbij
  exact asIso f

/-- The comparison with coinvariants recovers the component coordinate morphism after
composition with the coinvariant inclusion. -/
@[reassoc (attr := simp)]
theorem componentCoinvariantsIso_hom_comp [IsAlgClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    (componentCoinvariantsIso H).hom ≫
        CommHopfAlgCat.coinvariantsι (isNormal_identityComponentHopfIdeal H) =
      componentCoordinateHom H := by
  ext x
  exact CommHopfAlgCat.coe_liftCoinvariants_apply
    (isNormal_identityComponentHopfIdeal H) (componentCoordinateHom H)
    (kernelHopfIdeal_componentCoordinateHom H).le x

/-- Over an algebraically closed field, the invariant algebra of a subgroup containing the
identity component embeds in the functions on the finite component group, so it is finite and
reduced, hence étale. -/
private theorem algebraEtale_coinvariants_of_le_identityComponentHopfIdeal_of_isAlgClosed
    [IsAlgClosed k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) (I : HopfIdeal k H)
    (hI : I ≤ HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) :
    Algebra.Etale k I.coinvariants := by
  let f := componentCoordinateMap H
  let C := ConstantGroup.coordinateRing k (ConnectedComponents (PrimeSpectrum H))
  let _ : IsReduced C := Algebra.FormallyUnramified.isReduced_of_field k C
  let e := AlgEquiv.ofInjective f (componentCoordinateMap_injective H)
  let _ : IsReduced f.range := isReduced_of_injective e.symm.toRingHom e.symm.injective
  let _ : Module.Finite k f.range := Module.Finite.of_surjective
    f.rangeRestrict.toLinearMap f.rangeRestrict_surjective
  have hsub : I.coinvariants ≤ f.range := (HopfIdeal.coinvariants_mono hI).trans_eq
    (coinvariants_identityComponentHopfIdeal_eq_range H)
  let j := Subalgebra.inclusion hsub
  exact algebraEtale_iff_finite_and_isReduced.2
    ⟨Module.Finite.of_injective j.toLinearMap (Subalgebra.inclusion_injective hsub),
      isReduced_of_injective j (Subalgebra.inclusion_injective hsub)⟩

/-- **The invariant algebra of a subgroup containing the identity component is étale.** For a
closed subgroup `N ⊇ G°` of an affine group `G` of finite type over a field, the algebra of
`N`-invariant functions on `G` is étale. Neither `G` nor `N` needs to be reduced, `N` need not
be normal, and the field need not be perfect. -/
theorem algebraEtale_coinvariants_of_le_identityComponentHopfIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (I : HopfIdeal k H)
    (hI : I ≤ HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) :
    Algebra.Etale k I.coinvariants := by
  -- Invariants and the identity component both commute with extension to the algebraic closure,
  -- where the invariants are functions on a finite constant group; étaleness then descends.
  let K := AlgebraicClosure k
  have hle : CommHopfAlgCat.baseChangeHopfIdeal (K := K) I ≤
      HopfAlgebra.identityComponentHopfIdeal (k := K)
        (H := FiniteTypeCommHopfAlgCat.baseChange (K := K) H) := by
    rw [← CommHopfAlgCat.baseChangeHopfIdeal_identityComponentHopfIdeal]
    exact (CommHopfAlgCat.baseChangeHopfIdeal_le_iff (algebraMap k K).injective).mpr hI
  have : Algebra.Etale K (CommHopfAlgCat.baseChangeHopfIdeal (K := K) I).coinvariants :=
    algebraEtale_coinvariants_of_le_identityComponentHopfIdeal_of_isAlgClosed
      (FiniteTypeCommHopfAlgCat.baseChange (K := K) H) _ hle
  have : Algebra.Etale K (K ⊗[k] I.coinvariants) :=
    .of_equiv (CommHopfAlgCat.coinvariantsBaseChangeEquiv (S := K) I).symm
  exact .of_etale_tensorProduct_of_faithfullyFlat K

/-- The invariant functions of a subgroup containing the identity component of an affine group of
finite type over a field are finite-dimensional. Normality and reducedness are not required. -/
theorem moduleFinite_coinvariants_of_le_identityComponentHopfIdeal
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) (I : HopfIdeal k H)
    (hI : I ≤ HopfAlgebra.identityComponentHopfIdeal (k := k) (H := H)) :
    Module.Finite k I.coinvariants :=
  have := algebraEtale_coinvariants_of_le_identityComponentHopfIdeal H I hI
  Algebra.FormallyUnramified.finite_of_free k I.coinvariants

end TauCeti.FiniteTypeCommHopfAlgCat

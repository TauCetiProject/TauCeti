/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.GeometricallyReduced
public import TauCeti.AlgebraicGeometry.AffineGroupScheme.Smooth
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Geometrically.Integral
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.Algebra.AlgebraicGroup.Smooth.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Smooth.PerfectField
import TauCeti.AlgebraicGeometry.Geometrically.Irreducible

/-!
# Geometric irreducibility and integrality of affine group schemes

For an affine group scheme of finite type over a field, geometric connectedness already forces
geometric irreducibility: after any extension of the base field the group stays connected, and a
connected algebraic group is irreducible. This file states the consequence for Mathlib's
scheme-theoretic predicates on the Hopf spectrum of a finite-type commutative Hopf algebra `H`.
Its structural morphism is

* geometrically irreducible exactly when `H` is geometrically connected, and
* geometrically integral exactly when `H` is geometrically connected and geometrically reduced.

Consequently the identity component of every affine group of finite type over a field is
geometrically irreducible, and it is geometrically integral when the group is smooth. Over a
perfect field, a reduced affine group of finite type is smooth, so its identity component is
geometrically integral. Geometric integrality is the hypothesis on the
acting group in rigidity arguments for algebraic actions, for instance the rigidity of pointed
maps to group schemes in `TauCeti.AlgebraicGeometry.smul_comp_eq_mul_of_isProper`, applied to
the reduced identity component of the stabilizer of a projective curve.

## Main declarations

* `TauCeti.geometricallyConnectedCommHopfAlg_iff_geometricallyIrreducible_hopfSpec`: a finite-type
  Hopf spectrum is geometrically irreducible exactly when its coordinate algebra is geometrically
  connected.
* `TauCeti.geometricallyIntegral_hopfSpec_iff`: it is geometrically integral exactly when its
  coordinate algebra is geometrically connected and geometrically reduced.
* `TauCeti.geometricallyIntegral_hopfSpec_of_perfectField`: over a perfect field, a reduced
  finite-type Hopf algebra with connected spectrum has geometrically integral Hopf spectrum.
* `TauCeti.FiniteTypeCommHopfAlgCat.geometricallyIrreducible_identityComponentSpec`: the identity
  component of a finite-type affine group over any field is geometrically irreducible.
* `TauCeti.FiniteTypeCommHopfAlgCat.smooth_identityComponentSpec`: the identity component of a
  smooth finite-type affine group over any field is smooth, hence geometrically integral by
  `TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral`.
* `TauCeti.FiniteTypeCommHopfAlgCat.geometricallyIntegral_identityComponentSpec_of_perfectField`:
  over a perfect field, the identity component of a reduced finite-type affine group is
  geometrically integral.

## References

* M. Brion, *Some structure theorems for algebraic groups*, Proc. Sympos. Pure Math. 94 (2017),
  Theorem 2.4.1(3) and Proposition 2.1.12.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

open _root_.AlgebraicGeometry

universe u

/-- **A finite-type affine group scheme over a field is geometrically irreducible exactly when it
is geometrically connected.** The structural morphism of the Hopf spectrum of a finite-type
commutative Hopf algebra `H` is geometrically irreducible if and only if `H` is geometrically
connected. -/
theorem geometricallyConnectedCommHopfAlg_iff_geometricallyIrreducible_hopfSpec
    (k : Type u) [Field k] (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H] :
    geometricallyConnectedCommHopfAlgProperty k H ↔
      GeometricallyIrreducible
        (((hopfSpec (CommRingCat.of k)).obj (Opposite.op H)).X.hom) := by
  refine ⟨fun hH ↦ ?_, fun _ ↦
    (geometricallyConnectedCommHopfAlg_iff_geometricallyConnected_hopfSpec k H).mpr inferInstance⟩
  -- This witness is not a global instance, but `cancel_left_of_respectsIso` needs it below.
  let : MorphismProperty.RespectsIso @GeometricallyIrreducible :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  rw [hopfSpec_obj_X_hom, MorphismProperty.cancel_left_of_respectsIso
    (P := @GeometricallyIrreducible) (eqToHom (hopfSpec_obj_X_left k H)),
    GeometricallyIrreducible.eq_geometrically,
    geometrically_iff_of_commRing_of_isClosedUnderIsomorphisms]
  intro K _ _
  exact (pullbackSpecIso k H K).hom.homeomorph.irreducibleSpace_iff.mpr
    (hH.irreducibleSpace_tensorProduct k K H)

/-- **A finite-type affine group scheme over a field is geometrically integral exactly when it is
geometrically connected and geometrically reduced**, in terms of its coordinate algebra. -/
theorem geometricallyIntegral_hopfSpec_iff
    (k : Type u) [Field k] (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H] :
    GeometricallyIntegral
        (((hopfSpec (CommRingCat.of k)).obj (Opposite.op H)).X.hom) ↔
      geometricallyConnectedCommHopfAlgProperty k H ∧
        geometricallyReducedCommHopfAlgProperty k H := by
  rw [geometricallyConnectedCommHopfAlg_iff_geometricallyIrreducible_hopfSpec,
    geometricallyReducedCommHopfAlg_iff_geometricallyReduced_hopfSpec,
    GeometricallyIntegral.eq_geometricallyReduced_inf_geometricallyIrreducible]
  exact and_comm

/-- **Over a perfect field, a connected reduced affine group of finite type is geometrically
integral**: if `H` is a reduced finite-type commutative Hopf algebra with connected prime
spectrum, the structural morphism of its Hopf spectrum is geometrically integral. -/
theorem geometricallyIntegral_hopfSpec_of_perfectField
    (k : Type u) [Field k] [PerfectField k] (H : CommHopfAlgCat.{u} k) [Algebra.FiniteType k H]
    [IsReduced H] [ConnectedSpace (PrimeSpectrum H)] :
    GeometricallyIntegral
      (((hopfSpec (CommRingCat.of k)).obj (Opposite.op H)).X.hom) :=
  (geometricallyIntegral_hopfSpec_iff k H).mpr
    ⟨geometricallyConnectedCommHopfAlgProperty.of_connectedSpace k H,
      (geometricallyReducedCommHopfAlgProperty_iff_isReduced_of_perfectField k H).mpr ‹_›⟩

namespace FiniteTypeCommHopfAlgCat

/-- **The identity component of an affine group of finite type over a field is geometrically
irreducible.** No reducedness or perfectness is needed: the identity component is geometrically
connected, and a geometrically connected affine group of finite type is geometrically
irreducible. -/
instance geometricallyIrreducible_identityComponentSpec {k : Type u} [Field k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    GeometricallyIrreducible (identityComponentSpec H).X.hom := by
  rw [identityComponentSpec_eq_hopfSpec]
  exact (geometricallyConnectedCommHopfAlg_iff_geometricallyIrreducible_hopfSpec k
    (identityComponent H).obj).mp (geometricallyConnected_identityComponent H)

/-- **The identity component of a smooth affine group of finite type over a field is smooth.**
Together with `geometricallyConnected_identityComponentSpec`, the instance
`TauCeti.AlgebraicGeometry.Smooth.geometricallyIntegral` then makes the identity component of a
smooth affine group geometrically integral. -/
instance smooth_identityComponentSpec {k : Type u} [Field k]
    (H : FiniteTypeCommHopfAlgCat.{u, u} k) [Algebra.Smooth k H] :
    Smooth (identityComponentSpec H).X.hom := by
  rw [identityComponentSpec_eq_hopfSpec]
  exact (smoothAffineGroupSchemeProperty_iff _ _).mp
    ((algebraSmooth_iff_smooth_hopfSpec k (identityComponent H).obj).mp
      ((smoothCommHopfAlgProperty_iff _).mpr inferInstance))

/-- **The identity component of a reduced affine group of finite type over a perfect field is
geometrically integral**, since such a group is smooth. Applied to the reduction of an arbitrary
finite-type affine group, this is the reduced identity component. -/
instance geometricallyIntegral_identityComponentSpec_of_perfectField {k : Type u} [Field k]
    [PerfectField k] (H : FiniteTypeCommHopfAlgCat.{u, u} k) [IsReduced H] :
    GeometricallyIntegral (identityComponentSpec H).X.hom :=
  have : Algebra.Smooth k H := (smoothCommHopfAlgProperty_iff _).mp
    (smoothCommHopfAlgProperty_of_perfectField_of_isReduced k H.obj)
  inferInstance

end FiniteTypeCommHopfAlgCat

end TauCeti

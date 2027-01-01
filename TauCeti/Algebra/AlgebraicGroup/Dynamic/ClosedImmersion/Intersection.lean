/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.IdentityComponent
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Intersection

/-!
# Smooth connected intersections with dynamic parabolics and Levis

Let `Z` be a smooth connected closed subgroup of an affine group `G` over a field.
If a cocharacter `λ` factors through `Z`, the scheme-theoretic intersections
`Z ∩ P_G(λ)` and `Z ∩ Z_G(λ)` are smooth and geometrically connected. Indeed they are
the dynamic parabolic and Levi of the restricted cocharacter in `Z`, so the big cell
theorem applies inside `Z`. The ambient group need not be smooth. Smoothness of the intersections
alone holds over any commutative ring, without connectedness of `Z`.

For two commuting cocharacters of a smooth connected group this gives connectedness
of the intersection of their parabolics, of either Levi with the other parabolic,
and of the common Levi factor in the four-factor decomposition of Dudas–Michel,
*Lectures on finite reductive groups and their representations*, Proposition 8.9.

Over a field, a smooth closed subgroup containing the cocharacter contains the identity component
of the Levi exactly when its Lie algebra contains that of the Levi
(`BialgHom.le_identityComponent_leviDefiningHopfIdeal_iff`), since its intersection with the Levi is
smooth.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v

section

variable {R : Type u} [CommRing R] {H : CommHopfAlgCat.{v} R}
  {I : HopfIdeal R H} {l : H →ₐc[R] LaurentPolynomial R}

/-- A smooth closed subgroup containing the cocharacter meets the ambient dynamic parabolic
in a smooth subgroup over any commutative ring. -/
theorem smoothCommHopfAlgProperty_quotient_sup_parabolicDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) [Algebra.Smooth R (H ⧸ I.toIdeal)] :
    smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient H (I ⊔ parabolicDefiningHopfIdeal l)) := by
  rw [(smoothCommHopfAlgProperty R).prop_quotient_sup_iff,
    ← parabolicDefiningHopfIdeal_liftBialgHom hI]
  exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance

/-- A smooth closed subgroup containing the cocharacter meets the ambient dynamic Levi
in a smooth subgroup over any commutative ring. -/
theorem smoothCommHopfAlgProperty_quotient_sup_leviDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) [Algebra.Smooth R (H ⧸ I.toIdeal)] :
    smoothCommHopfAlgProperty R
      (CommHopfAlgCat.quotient H (I ⊔ leviDefiningHopfIdeal l)) := by
  rw [(smoothCommHopfAlgProperty R).prop_quotient_sup_iff,
    ← leviDefiningHopfIdeal_liftBialgHom hI]
  exact (smoothCommHopfAlgProperty_iff _).mpr inferInstance

end

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
  {I : HopfIdeal k H} {l : H →ₐc[k] LaurentPolynomial k}

/-- **The Lie algebra decides whether a smooth closed subgroup contains the identity component of a
dynamic Levi.** Let `I` cut out a smooth closed subgroup through which the cocharacter `l` factors.
It contains the identity component of the Levi `Z(l)` exactly when its Lie algebra contains that of
`Z(l)`. In the order on Hopf ideals, `I ≤ J` says that the subgroup cut out by `I` contains the one
cut out by `J`. -/
theorem le_identityComponent_leviDefiningHopfIdeal_iff [Algebra.FiniteType k H]
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) [Algebra.Smooth k (H ⧸ I.toIdeal)] :
    I ≤ HopfIdeal.identityComponent (H := FiniteTypeCommHopfAlgCat.of k H)
        (leviDefiningHopfIdeal l) ↔
      (leviDefiningHopfIdeal l).lieSubalgebra (B := k) ≤ I.lieSubalgebra (B := k) := by
  rw [← HopfIdeal.lieSubalgebra_identityComponent (H := FiniteTypeCommHopfAlgCat.of k H)
    (leviDefiningHopfIdeal l)]
  refine ⟨fun h ↦ HopfIdeal.lieSubalgebra_antitone h, fun h ↦ ?_⟩
  rw [HopfIdeal.lieSubalgebra_identityComponent] at h
  have : Algebra.Smooth k (H ⧸ (I ⊔ leviDefiningHopfIdeal l).toIdeal) :=
    (smoothCommHopfAlgProperty_iff _).mp
      (smoothCommHopfAlgProperty_quotient_sup_leviDefiningHopfIdeal hI)
  exact le_sup_left.trans (HopfIdeal.le_identityComponent_of_lieSubalgebra_le
    (H := FiniteTypeCommHopfAlgCat.of k H) le_sup_right fun x hx ↦
      (HopfIdeal.mem_lieSubalgebra_sup_iff _ _ _).mpr ⟨h hx, hx⟩)

/-- For a smooth connected closed subgroup containing the cocharacter,
its intersection with the dynamic parabolic is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_sup_parabolicDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))] :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (I ⊔ parabolicDefiningHopfIdeal l)) := by
  refine ⟨smoothCommHopfAlgProperty_quotient_sup_parabolicDefiningHopfIdeal hI, ?_⟩
  rw [(geometricallyConnectedCommHopfAlgProperty k).prop_quotient_sup_iff,
    ← parabolicDefiningHopfIdeal_liftBialgHom hI]
  exact geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal _

/-- For a smooth connected closed subgroup containing the cocharacter,
its intersection with the dynamic Levi is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_sup_leviDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))] :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (I ⊔ leviDefiningHopfIdeal l)) := by
  refine ⟨smoothCommHopfAlgProperty_quotient_sup_leviDefiningHopfIdeal hI, ?_⟩
  rw [(geometricallyConnectedCommHopfAlgProperty k).prop_quotient_sup_iff,
    ← leviDefiningHopfIdeal_liftBialgHom hI]
  exact geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _

variable [Algebra.Smooth k H] [ConnectedSpace (PrimeSpectrum H)]
  {m : H →ₐc[k] LaurentPolynomial k}

/-- The intersection of two dynamic parabolics is smooth and geometrically connected
if the second cocharacter factors through the first parabolic. In particular the
cocharacters need not commute. -/
theorem smooth_geometricallyConnected_quotient_parabolicDefiningHopfIdeal_sup
    (h : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H
        (parabolicDefiningHopfIdeal l ⊔ parabolicDefiningHopfIdeal m)) := by
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
  exact smooth_geometricallyConnected_quotient_sup_parabolicDefiningHopfIdeal h

/-- The intersection of a dynamic parabolic with the Levi of any cocharacter
of that parabolic is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_parabolicDefiningHopfIdeal_sup_levi
    (h : (parabolicDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (parabolicDefiningHopfIdeal l ⊔ leviDefiningHopfIdeal m)) := by
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
    l.geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal
  exact smooth_geometricallyConnected_quotient_sup_leviDefiningHopfIdeal h

/-- The common Levi factor for two commuting cocharacters is smooth and
geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_leviDefiningHopfIdeal_sup
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (leviDefiningHopfIdeal l ⊔ leviDefiningHopfIdeal m)) := by
  have := geometricallyConnectedCommHopfAlgProperty.connectedSpace
    l.geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal
  exact smooth_geometricallyConnected_quotient_sup_leviDefiningHopfIdeal h

end BialgHom

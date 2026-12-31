/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell
import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Ideals
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Intersection

/-!
# Smooth connected intersections with dynamic parabolics and Levis

Let `Z` be a smooth connected closed subgroup of an affine group `G` over a field.
If a cocharacter `λ` factors through `Z`, the scheme-theoretic intersections
`Z ∩ P_G(λ)` and `Z ∩ Z_G(λ)` are smooth and geometrically connected. Indeed they are
the dynamic parabolic and Levi of the restricted cocharacter in `Z`, so the big cell
theorem applies inside `Z`. The ambient group need not be smooth.

For two commuting cocharacters of a smooth connected group this gives connectedness
of the intersection of their parabolics, of either Levi with the other parabolic,
and of the common Levi factor in the four-factor decomposition of Dudas–Michel,
*Lectures on finite reductive groups and their representations*, Proposition 8.9.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u

variable {k : Type u} [Field k] {H : CommHopfAlgCat.{u} k}
  {I : HopfIdeal k H} {l : H →ₐc[k] LaurentPolynomial k}

/-- For a smooth connected closed subgroup containing the cocharacter,
its intersection with the dynamic parabolic is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_sup_parabolicDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))] :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (I ⊔ parabolicDefiningHopfIdeal l)) := by
  have e := parabolicDefiningHopfIdeal_eq_map_of_surjective _
    (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)
    (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI)
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at e
  apply (HopfIdeal.prop_quotient_sup_iff _ I _).mpr
  rw [← e]
  exact ⟨(smoothCommHopfAlgProperty_iff _).mpr inferInstance,
    geometricallyConnectedCommHopfAlgProperty_quotient_parabolicDefiningHopfIdeal _⟩

/-- For a smooth connected closed subgroup containing the cocharacter,
its intersection with the dynamic Levi is smooth and geometrically connected. -/
theorem smooth_geometricallyConnected_quotient_sup_leviDefiningHopfIdeal
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom)
    [Algebra.Smooth k (H ⧸ I.toIdeal)] [ConnectedSpace (PrimeSpectrum (H ⧸ I.toIdeal))] :
    (smoothCommHopfAlgProperty k ⊓ geometricallyConnectedCommHopfAlgProperty k)
      (CommHopfAlgCat.quotient H (I ⊔ leviDefiningHopfIdeal l)) := by
  have e := leviDefiningHopfIdeal_eq_map_of_surjective _
    (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)
    (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI)
  rw [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] at e
  apply (HopfIdeal.prop_quotient_sup_iff _ I _).mpr
  rw [← e]
  exact ⟨(smoothCommHopfAlgProperty_iff _).mpr inferInstance,
    geometricallyConnectedCommHopfAlgProperty_quotient_leviDefiningHopfIdeal _⟩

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

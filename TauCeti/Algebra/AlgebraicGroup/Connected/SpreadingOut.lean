/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Connected.CommHopfAlgCat
import TauCeti.Algebra.AlgebraicGroup.Connected.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Connected.Irreducible
import TauCeti.RingTheory.Localization.TensorBaseChange
import TauCeti.RingTheory.Smooth.Generic
import TauCeti.RingTheory.Smooth.GeometricallyIntegral
import TauCeti.RingTheory.Smooth.GeometricallyReduced

/-!
# Connectedness of fibres spreads out from the generic fibre

Let `A` be a domain with fraction field `K`, and let `G` be an affine group scheme of finite type
over `A` whose generic fibre is smooth and connected. Then the fibres of `G` are connected at all
points of a nonempty principal open subset of `Spec A`. An affine group over a field has a rational
point, so its connectedness is geometric connectedness, and no distinction is made between the
fibres and the geometric fibres. The base need not be noetherian.

A smooth connected group over a field is geometrically integral, `G` is smooth over a nonempty
principal open subset of `Spec A`, and geometric integrality of the fibres of a smooth algebra
spreads out (`TauCeti.exists_ne_zero_forall_isDomain_tensorProduct`).

## Main results

* `TauCeti.geometricallyConnectedCommHopfAlgProperty.exists_ne_zero_forall_baseChange`: an affine
  group scheme with smooth connected generic fibre has connected fibres outside a hypersurface of
  the base.

## References

* A. Grothendieck, J. Dieudonné, *EGA IV₃*, Théorème 9.7.7.
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u v w

/-- **Connectedness of the fibres spreads out from the generic fibre.** Let `A` be a domain with
fraction field `K`, and let `H` be a commutative Hopf algebra of finite type over `A` whose generic
fibre `K ⊗[A] H` is smooth and geometrically connected. For some nonzero `a : A`, the fibre
`k ⊗[A] H` is geometrically connected for every field `k` over `A` in which `a` is nonzero. -/
theorem geometricallyConnectedCommHopfAlgProperty.exists_ne_zero_forall_baseChange {A : Type u}
    [CommRing A] {K : Type v} [Field K] [Algebra A K] [IsFractionRing A K]
    {H : CommHopfAlgCat.{v} A} [Algebra.FiniteType A H] [Algebra.Smooth K (K ⊗[A] H)]
    (hH : geometricallyConnectedCommHopfAlgProperty K (CommHopfAlgCat.baseChange (K := K) H)) :
    ∃ a : A, a ≠ 0 ∧ ∀ (k : Type w) [Field k] [Algebra A k], algebraMap A k a ≠ 0 →
      geometricallyConnectedCommHopfAlgProperty k (CommHopfAlgCat.baseChange (K := k) H) := by
  have : IsDomain A := (IsFractionRing.injective A K).isDomain
  let L := AlgebraicClosure K
  have : FaithfulSMul A L := .trans A K L
  have hL : geometricallyConnectedCommHopfAlgProperty L (CommHopfAlgCat.baseChange (K := L) H) :=
    (geometricallyConnectedCommHopfAlgProperty L).prop_of_iso
      (CommHopfAlgCat.baseChangeTowerIso (E := K) A L H) (hH.baseChange K L)
  have : Algebra.Smooth L (L ⊗[A] H) :=
    .of_equiv (Algebra.TensorProduct.cancelBaseChange A K L L H)
  have : IsReduced (CommHopfAlgCat.baseChange (K := L) H) := isReduced_of_smooth L (L ⊗[A] H)
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := L) H)) :=
    hL.connectedSpace
  have : Algebra.FiniteType L (CommHopfAlgCat.baseChange (K := L) H) :=
    inferInstanceAs (Algebra.FiniteType L (L ⊗[A] H))
  have : IsDomain (L ⊗[A] H) :=
    CommHopfAlgCat.isDomain_of_isReduced_of_connectedSpace L (CommHopfAlgCat.baseChange (K := L) H)
  -- `H[1/r]` is smooth over `A` for some `r ≠ 0`, and has the same fibres where `r` is invertible.
  obtain ⟨r, hr, _⟩ := exists_ne_zero_smooth_localizationAway_algebraMap A H K
  let H' := Localization.Away (algebraMap A H r)
  have : IsDomain (L ⊗[A] H') := (IsLocalization.Away.tensorProductEquivOfIsUnit L H
    (r := r) (by simpa using hr) H').toMulEquiv.isDomain _
  obtain ⟨a, ha, h⟩ := exists_ne_zero_forall_isDomain_tensorProduct.{w} (A := A) (B := H') L
  refine ⟨r * a, mul_ne_zero hr ha, fun k _ _ hk ↦ ?_⟩
  rw [map_mul, mul_ne_zero_iff] at hk
  have := h k hk.2
  have : IsDomain (k ⊗[A] H) := (IsLocalization.Away.tensorProductEquivOfIsUnit k H hk.1.isUnit
    H').symm.toMulEquiv.isDomain _
  have : ConnectedSpace (PrimeSpectrum (CommHopfAlgCat.baseChange (K := k) H)) :=
    inferInstanceAs (ConnectedSpace (PrimeSpectrum (k ⊗[A] H)))
  exact .of_connectedSpace k _

end TauCeti

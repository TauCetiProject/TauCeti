/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Connected.GroupScheme
public import Mathlib.RingTheory.Smooth.Basic
import TauCeti.Algebra.AlgebraicGroup.Connected.Normal
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.Components
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Coinvariants.ShortExact

/-!
# Smoothness of the identity component

The identity component of a smooth affine group of finite type over a field is smooth. Its
coordinate algebra is the localization at the idempotent selecting the identity component. This
supplies smooth connected subgroups to which radical and
semisimplicity criteria apply.

Conversely, an affine group of finite type with smooth identity component is smooth, because the
group of connected components is étale
(`TauCeti.FiniteTypeCommHopfAlgCat.smooth_identityComponent_iff`).
-/

public section

namespace TauCeti.FiniteTypeCommHopfAlgCat

universe u

variable {k : Type u} [Field k]

/-- The identity component of a smooth finite-type affine group is smooth. -/
instance smooth_identityComponent (H : FiniteTypeCommHopfAlgCat.{u, u} k)
    [Algebra.Smooth k H] : Algebra.Smooth k (identityComponent H) := by
  have := isLocalization_away_identityComponent H
  let _ : Algebra.Smooth H (identityComponent H) := Algebra.Smooth.of_isLocalization_Away
    (PrimeSpectrum.connectedComponentIdempotent (R := H) (Bialgebra.augmentationPoint k H))
  exact Algebra.Smooth.comp k H (identityComponent H)

/-- **An affine group of finite type over a field is smooth exactly when its identity component
is**, since the group of connected components is étale. -/
theorem smooth_identityComponent_iff (H : FiniteTypeCommHopfAlgCat.{u, u} k) :
    Algebra.Smooth k (identityComponent H) ↔ Algebra.Smooth k H := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hH := HopfAlgebra.isNormal_identityComponentHopfIdeal (k := k) (H := H)
  have : Algebra.Etale k (CommHopfAlgCat.coinvariants hH) :=
    algebraEtale_coinvariants_of_le_identityComponentHopfIdeal H _ le_rfl
  exact hH.smooth_of_coinvariants

end TauCeti.FiniteTypeCommHopfAlgCat

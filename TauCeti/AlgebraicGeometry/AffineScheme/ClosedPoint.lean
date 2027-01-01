/-
Copyright (c) 2027 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme

/-!
# Closed points of affine opens

An ambient closed point in an affine open corresponds to a maximal ideal.
-/

public section

open CategoryTheory

namespace AlgebraicGeometry.IsAffineOpen

universe u

variable {X : Scheme.{u}} {U : X.Opens}

/-- A point of an affine open that is closed in the ambient scheme has a maximal
corresponding prime ideal. -/
theorem isMaximal_primeIdealOf_of_isClosed_singleton (hV : IsAffineOpen U)
    (x : U) (hx : IsClosed (Set.singleton x.val : Set X)) :
    (hV.primeIdealOf x).asIdeal.IsMaximal := by
  let V := U
  let e := hV.isoSpec
  have hc : IsClosed (Set.singleton x : Set V) := by
    have hset : (Subtype.val : V → X) ⁻¹' Set.singleton x.val = Set.singleton x := by
      apply Set.ext
      intro y
      constructor
      · intro hy
        exact Set.mem_singleton_iff.mpr (Subtype.ext (Set.mem_singleton_iff.mp hy))
      · intro hy
        exact Set.mem_singleton_iff.mpr (congrArg Subtype.val (Set.mem_singleton_iff.mp hy))
    exact Eq.mp (congrArg IsClosed hset) (hx.preimage continuous_subtypeVal)
  have hpre : (fun y : PrimeSpectrum Γ(X, V) ↦ e.inv y) ⁻¹' Set.singleton x =
      Set.singleton (e.hom x) := by
    apply Set.ext
    intro y
    constructor
    · intro hy
      have hy' : e.inv y = x := Set.mem_singleton_iff.mp hy
      have hy'' : e.hom (e.inv y) = y := congrArg (fun g ↦ g y) e.inv_hom_id
      exact Set.mem_singleton_iff.mpr (hy''.symm.trans (congrArg (fun x : V ↦ e.hom x) hy'))
    · intro hy
      have hy' : y = e.hom x := Set.mem_singleton_iff.mp hy
      have hx' : e.inv (e.hom x) = x := congrArg (fun g ↦ g x) e.hom_inv_id
      have hh := congrArg (fun y : PrimeSpectrum Γ(X, V) ↦ e.inv y) hy'
      exact Set.mem_singleton_iff.mpr (hh.trans hx')
  have hy : IsClosed (Set.singleton (e.hom x) : Set (PrimeSpectrum Γ(X, V))) :=
    Eq.mp (congrArg IsClosed hpre) (hc.preimage e.inv.continuous)
  have he : hV.primeIdealOf x = e.hom x :=
    (hV.primeIdealOf_eq_map_closedPoint x).trans (hV.isoSpec_hom_apply x).symm
  exact he.symm ▸ (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mp hy

end AlgebraicGeometry.IsAffineOpen

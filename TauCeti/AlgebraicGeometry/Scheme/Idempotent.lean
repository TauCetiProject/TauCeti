/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Ring.Idempotent
import TauCeti.AlgebraicGeometry.Scheme.Opens

/-!
# Idempotent global functions and open and closed subsets of a scheme

Let `e` be an idempotent global function on a scheme `X`. Its germ at each point is an idempotent
of a local ring, hence `0` or `1`, so `X` is the disjoint union of the open subsets `X_e`, where
`e` is `1`, and `X_{1 - e}`, where it is `0`. Conversely, every open and closed subset of `X` is
`X_e` for the idempotent `e` obtained by gluing the function `1` on it with the function `0` on its
complement (`AlgebraicGeometry.Scheme.exists_basicOpen_eq_of_isCompl`). For affine schemes this is
Mathlib's `PrimeSpectrum.isClopen_iff`.

## Main results

* `AlgebraicGeometry.Scheme.mem_basicOpen_one_sub_iff_of_isIdempotentElem`: `X_{1 - e}` is the
  complement of `X_e`.
* `AlgebraicGeometry.Scheme.isClopen_iff_exists_isIdempotentElem`: a subset of `X` is open and
  closed if and only if it is `X_e` for an idempotent global function `e`.
-/

public section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.Scheme

variable {X : Scheme.{u}}

/-- For an idempotent function `e` on an open subset `U` of a scheme `X`, the basic open set of
`1 - e` is the complement in `U` of the basic open set of `e`. -/
theorem mem_basicOpen_one_sub_iff_of_isIdempotentElem {U : X.Opens} {e : Γ(X, U)}
    (he : IsIdempotentElem e) {x : X} (hx : x ∈ U) :
    x ∈ X.basicOpen (1 - e) ↔ x ∉ X.basicOpen e := by
  rw [X.mem_basicOpen _ _ hx, X.mem_basicOpen _ _ hx, map_sub, map_one]
  refine ⟨fun h h' ↦ ?_, fun h ↦ (IsLocalRing.isUnit_or_isUnit_one_sub_self _).resolve_left h⟩
  rw [(IsIdempotentElem.iff_eq_one_of_isUnit h').mp (he.map (X.presheaf.germ U x hx).hom),
    sub_self] at h
  exact not_isUnit_zero h

/-- The set of points where an idempotent global function is invertible is open and closed. -/
theorem isClopen_basicOpen_of_isIdempotentElem {e : Γ(X, ⊤)} (he : IsIdempotentElem e) :
    IsClopen (X.basicOpen e : Set X) := by
  refine ⟨isOpen_compl_iff.mp ?_, (X.basicOpen e).isOpen⟩
  convert (X.basicOpen (1 - e)).isOpen using 1
  ext x
  exact (mem_basicOpen_one_sub_iff_of_isIdempotentElem he (Set.mem_univ x)).symm

/-- **Open and closed subsets are cut out by idempotents.** A subset of a scheme `X` is open and
closed if and only if it is the set of points where some idempotent global function is
invertible. -/
theorem isClopen_iff_exists_isIdempotentElem {C : Set X} :
    IsClopen C ↔ ∃ e : Γ(X, ⊤), IsIdempotentElem e ∧ (X.basicOpen e : Set X) = C := by
  refine ⟨fun hC ↦ ?_, fun ⟨e, he, heC⟩ ↦ heC ▸ isClopen_basicOpen_of_isIdempotentElem he⟩
  obtain ⟨e, he, heC⟩ := X.exists_basicOpen_eq_of_isCompl
    (V := ⟨C, hC.isOpen⟩) (W := ⟨Cᶜ, hC.compl.isOpen⟩)
    ⟨Opens.coe_disjoint.mp disjoint_compl_right,
      codisjoint_iff.mpr (Opens.ext (Set.union_compl_self C))⟩
  exact ⟨e, he, congrArg SetLike.coe heC⟩

end AlgebraicGeometry.Scheme

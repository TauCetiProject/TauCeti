/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Divisible
public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Action
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Functoriality
public import TauCeti.GroupTheory.FixedSubgroup
import TauCeti.GroupTheory.TwistedConjClasses.MonoidHom

/-!
# Actions on a diagonalizable group through its characters

Let a monoid `W` act on an affine group `G = Spec H`, and let `D(X) → G` be a homomorphism from the
diagonalizable group with character group `X`. Let `w` be an element of `W` which acts on `D(X)`
through an endomorphism `f` of `X`. This file computes the action of `w` on the points of `D(X)` in
`G(K)`, which are the homomorphisms `X →* Kˣ`. If `Kˣ` is divisible and `D(X) → G` is injective on
points with values in `K`, it also determines when two points of `D(X)` are twisted conjugate by a
point of `D(X)`: this happens exactly when they agree on the elements of `X` fixed by `f`.

## Main results

* `TauCeti.DiagonalizableGroup.pointsAction_mapDomain_pointsMulEquiv_symm`: the element `w` sends
  the point `χ` to `χ ∘ f`.
* `TauCeti.DiagonalizableGroup.exists_mapDomain_conj_eq_iff`: two points of `D(X)` are twisted
  conjugate by a point of `D(X)` exactly when they agree on the elements of `X` fixed by `f`.

## References

* A. Borel, *Automorphic L-functions*, §6.
-/

public section

open CategoryTheory TauCeti.CommHopfAlgCat
open MonoidHom (TwistedConjClasses)

namespace TauCeti.DiagonalizableGroup

universe u v

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{v} k} {W : Type*} [Monoid W]
  {σ : W →* Aut H} {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {w : W} {f : X →* X}
  (hf : π.comp ((σ w)⁻¹).asIso.hom.hom = (MonoidAlgebra.mapDomainBialgHom k f).comp π)
  {K : Type*} [CommRing K] [Algebra k K]

include hf in
/-- If `w` acts on `D(X)` through the endomorphism `f` of the character group, then it sends the
point `χ : X →* Kˣ` of `D(X)` to `χ ∘ f`. -/
theorem pointsAction_mapDomain_pointsMulEquiv_symm (χ : X →* Kˣ) :
    pointsAction σ K w (π.mapDomain (pointsMulEquiv.symm χ)) =
      π.mapDomain (pointsMulEquiv.symm (χ.comp f)) := by
  rw [pointsAction_apply, ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, hf,
    BialgHom.mapDomain_comp, MonoidHom.comp_apply, ← pointsMap_pointsMulEquiv_symm_apply, pointsMap]

variable [IsRootableBy Kˣ ℕ]

include hf in
/-- **The ambiguity in a lift from the relative torus.** Let `D(X) → G` be injective on points with
values in `K`, for instance a closed immersion. Two points `χ` and `χ'` of `D(X)` agree on the
elements of `X` fixed by `f` exactly when `χ = y * χ' * w(y)⁻¹` in `G(K)` for some point `y` of
`D(X)`. -/
theorem exists_mapDomain_conj_eq_iff (hπ : Function.Injective (π.mapDomain (A := K)))
    {χ χ' : X →* Kˣ} :
    (∃ y : X →* Kˣ, π.mapDomain (pointsMulEquiv.symm y) * π.mapDomain (pointsMulEquiv.symm χ') *
        (pointsAction σ K w (π.mapDomain (pointsMulEquiv.symm y)))⁻¹ =
          π.mapDomain (pointsMulEquiv.symm χ)) ↔
      χ.domRestrict (fixedSubgroup f) = χ'.domRestrict (fixedSubgroup f) := by
  simp only [pointsAction_mapDomain_pointsMulEquiv_symm hf, ← map_inv, ← map_mul,
    hπ.eq_iff, EmbeddingLike.apply_eq_iff_eq]
  refine (TwistedConjClasses.mk_eq_mk_iff
    (σ := (MonoidHom.compHom' f : (X →* Kˣ) →* (X →* Kˣ)))).symm.trans ?_
  rw [MonoidHom.mk_compHom'_eq_mk_iff, MonoidHom.ext_iff]
  simp

end TauCeti.DiagonalizableGroup

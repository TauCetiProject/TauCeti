/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction

/-!
# Conjugation by torus points in a root model

Let `p` be a pinning of a reductive group `G = Spec H` over `k` whose torus and Borel subgroup
realize a based root datum with weight lattice `X`. A homomorphism `t : X → kˣ` gives a `k`-point of
the torus. This file states the results on conjugation by a torus point
(`TauCeti.Pinning.comapOfIso_innerConjugationIso`) in terms of the root datum: conjugation by `t`
preserves the Borel subgroup and multiplies the simple root vector `X_i` by `t(α_i)`.

## Main results

* `SplitMaximalTorus.RootModel.dualCotangentMap_innerConjugationIso_torusPoints_simpleRootVector`:
  conjugation by `t` multiplies the simple root vector `X_i` by `t(α_i)`.
* `TauCeti.SplitMaximalTorus.RootModel.comapOfIso_innerConjugationIso_torusPoints_eq_self_iff`:
  conjugation by `t` fixes the pinning exactly when `t(α_i) = 1` for every simple root `α_i`.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and §7.1.
-/

public section

noncomputable section

open CategoryTheory WithConv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

-- The two `simp↓` lemmas are used before `simp` rewrites the differential of a conjugation as the
-- adjoint representation. The argument `(R := k)` keeps `CommAlgCat.of k k`, which `simp` would
-- reduce to `k`, out of their left-hand sides.
/-- **Conjugation by a point `t` of the torus multiplies the simple root vector `X_i` by
`t(α_i)`.** -/
@[simp↓]
theorem dualCotangentMap_innerConjugationIso_torusPoints_simpleRootVector
    (t : Multiplicative X →* kˣ) (i : b.support) :
    Derivation.dualCotangentMap (H.innerConjugationIso (M.torusPoints (R := k) t)).hom.hom
        (M.simpleRootVector i) = t (.ofAdd (P.root i)) • M.simpleRootVector i := by
  have hi := (M.isSimpleRoot_root_iff i).mpr i.property
  have h := Pinning.rootVector_congr
    (p.comapOfIso_innerConjugationIso (M.torusPointsMulEquiv t))
    (M.characterEquiv (P.root i)) ((p.isSimpleRoot_comapOfIso_iff _ _).mpr hi)
    ((p.isSimpleRoot_rescale_iff _ _).mpr hi)
  rw [Pinning.comapOfIso_rootVector, Pinning.rescale_rootVector] at h
  rw [torusPoints_eq_mapDomain, simpleRootVector_eq_rootVector, h,
    charOfPoint_torusPointsMulEquiv_characterEquiv]

/-- Conjugation by the point `y(u)` of a cocharacter `y` multiplies the simple root vector `X_i` by
`u ^ ⟨α_i, y⟩`. -/
@[simp↓]
theorem dualCotangentMap_innerConjugationIso_cocharacterPoints_simpleRootVector (y : Y) (u : kˣ)
    (i : b.support) :
    Derivation.dualCotangentMap (H.innerConjugationIso (M.cocharacterPoints (R := k) y u)).hom.hom
        (M.simpleRootVector i) = (u ^ P.toLinearMap (P.root i) y) • M.simpleRootVector i := by
  rw [cocharacterPoints_apply, dualCotangentMap_innerConjugationIso_torusPoints_simpleRootVector,
    RootPairing.cocharacterHom_apply, toAdd_ofAdd]

/-- Conjugation by a point `t` of the torus fixes the pinning exactly when `t(α_i) = 1` for every
simple root `α_i`. -/
theorem comapOfIso_innerConjugationIso_torusPoints_eq_self_iff (t : Multiplicative X →* kˣ) :
    p.comapOfIso (H.innerConjugationIso (M.torusPoints t)) = p ↔
      ∀ i ∈ b.support, t (.ofAdd (P.root i)) = 1 := by
  rw [torusPoints_eq_mapDomain, p.comapOfIso_innerConjugationIso_eq_self_iff]
  simp only [M.isSimpleRoot_iff]
  constructor
  · intro ht i hi
    rw [← M.charOfPoint_torusPointsMulEquiv_characterEquiv, ht _ ⟨i, hi, rfl⟩]
  · rintro ht _ ⟨i, hi, rfl⟩
    rw [charOfPoint_torusPointsMulEquiv_characterEquiv, ht i hi]

/-- Conjugation by a point of the torus preserves the Borel subgroup. -/
@[simp]
theorem innerConjugationIso_torusPoints_mem_borel_iff (t : Multiplicative X →* kˣ) (f : H) :
    (H.innerConjugationIso (M.torusPoints (R := k) t)).hom.hom f ∈ p.borel ↔ f ∈ p.borel := by
  have h := p.comapOfIso_innerConjugationIso_mapDomain_borel (M.torusPointsMulEquiv t)
  rw [Pinning.comapOfIso_borel, ← torusPoints_eq_mapDomain] at h
  rw [← HopfIdeal.mem_comapOfSurjective
    (hf := (ConcreteCategory.bijective_of_isIso (H.innerConjugationIso (M.torusPoints t)).hom).2),
    h]

end TauCeti.SplitMaximalTorus.RootModel

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.RootModel.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness

/-!
# Conjugation by torus points in a root model

Let `p` be a pinning of a reductive group `G = Spec H` over `k` whose torus and Borel subgroup
realize a based root datum with weight lattice `X`. A homomorphism `t : X → kˣ` gives a `k`-point of
the torus. This file states the results on conjugation by a torus point
(`TauCeti.Pinning.comapOfIso_innerConjugationIso`) in terms of the root datum: conjugation by `t`
preserves the Borel subgroup and multiplies the simple root vector `X_i` by `t(α_i)`.

Over a domain of characteristic zero, homomorphisms out of `G` are determined by their restrictions
to the torus and by the images of the simple root vectors. Two consequences are stated here. A torus
point is central in `G` exactly when all simple roots are trivial at it, and an action on `G` by
pinned automorphisms is determined by the action on the based root datum.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.dualCotangentMap_innerConjugationIso_simpleRootVector`:
  conjugation by `t` multiplies the simple root vector `X_i` by `t(α_i)`.
* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_torusPoints_iff`: the point `t` of the torus
  is central exactly when `t(α_i) = 1` for every simple root `α_i`.
* `TauCeti.SplitMaximalTorus.RootModel.hom_ext` and
  `TauCeti.SplitMaximalTorus.RootModel.action_ext`: homomorphisms and actions are determined on the
  universal point of the torus and on the simple root vectors.
* `TauCeti.SplitMaximalTorus.RootModel.instSubsingletonPinnedAction`: a based action has at most
  one lift to an action by pinned automorphisms.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Definition 6.1.1 and §7.1.
-/

public section

noncomputable section

open CategoryTheory WithConv

namespace TauCeti.SplitMaximalTorus.RootModel

universe u

section Connected

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [ConnectedSpace (PrimeSpectrum k)] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-- Distinct scalars give distinct multiples of a simple root vector. -/
theorem smul_simpleRootVector_injective (i : b.support) :
    Function.Injective fun c : k ↦ c • M.simpleRootVector i := by
  rw [simpleRootVector_eq_rootVector]
  exact p.smul_rootVector_injective _

/-- The inclusion of the torus on points is the map induced by the restriction of coordinate
functions to the torus. -/
theorem torusPoints_eq_mapDomain {R : Type*} [CommRing R] [Algebra k R]
    (t : Multiplicative X →* Rˣ) :
    M.torusPoints t = BialgHom.mapDomain p.torus.coordinateMap.hom (M.torusPointsMulEquiv t) := by
  ext f
  rw [torusPoints_apply, BialgHom.mapDomain_apply_apply]

/-- **Conjugation by a point `t` of the torus multiplies the simple root vector `X_i` by
`t(α_i)`.** -/
theorem dualCotangentMap_innerConjugationIso_simpleRootVector (t : Multiplicative X →* kˣ)
    (i : b.support) :
    Derivation.dualCotangentMap (H.innerConjugationIso (M.torusPoints t)).hom.hom
        (M.simpleRootVector i) = t (.ofAdd (P.root i)) • M.simpleRootVector i := by
  have hi := (M.isSimpleRoot_root_iff i).mpr i.property
  have h := Pinning.rootVector_congr
    (p.comapOfIso_innerConjugationIso (M.torusPointsMulEquiv t))
    (M.characterEquiv (P.root i)) ((p.isSimpleRoot_comapOfIso_iff _ _).mpr hi)
    ((p.isSimpleRoot_rescale_iff _ _).mpr hi)
  rw [Pinning.comapOfIso_rootVector, Pinning.rescale_rootVector] at h
  rw [torusPoints_eq_mapDomain, simpleRootVector_eq_rootVector, h]
  have h' := M.pointsMulEquiv_torusPointsMulEquiv t (M.characterEquiv (P.root i))
  rw [LinearEquiv.symm_apply_apply, DiagonalizableGroup.pointsMulEquiv_apply] at h'
  rw [h']

/-- Conjugation by a point `t` of the torus fixes the pinning exactly when `t(α_i) = 1` for every
simple root `α_i`. -/
theorem comapOfIso_innerConjugationIso_torusPoints_eq_self_iff (t : Multiplicative X →* kˣ) :
    p.comapOfIso (H.innerConjugationIso (M.torusPoints t)) = p ↔
      ∀ i ∈ b.support, t (.ofAdd (P.root i)) = 1 := by
  rw [torusPoints_eq_mapDomain, p.comapOfIso_innerConjugationIso_eq_self_iff]
  have h (x : X) : DiagonalizableGroup.charOfPoint (M.torusPointsMulEquiv t).ofConv
      (.ofAdd (M.characterEquiv x)) = t (.ofAdd x) := by
    rw [← DiagonalizableGroup.pointsMulEquiv_apply, M.pointsMulEquiv_torusPointsMulEquiv,
      LinearEquiv.symm_apply_apply]
  simp only [M.isSimpleRoot_iff]
  constructor
  · intro ht i hi
    rw [← h, ht _ ⟨i, hi, rfl⟩]
  · rintro ht _ ⟨i, hi, rfl⟩
    rw [h, ht i hi]

/-- Conjugation by a point of the torus preserves the Borel subgroup. -/
theorem innerConjugationIso_torusPoints_mem_borel_iff (t : Multiplicative X →* kˣ) (f : H) :
    (H.innerConjugationIso (M.torusPoints t)).hom.hom f ∈ p.borel ↔ f ∈ p.borel := by
  have h := p.comapOfIso_innerConjugationIso_borel (M.torusPointsMulEquiv t)
  rw [Pinning.comapOfIso_borel, ← torusPoints_eq_mapDomain] at h
  rw [← HopfIdeal.mem_comapOfSurjective
    (hf := (ConcreteCategory.bijective_of_isIso (H.innerConjugationIso (M.torusPoints t)).hom).2),
    h]

/-- The simple roots are trivial at a point of the torus that is central. -/
theorem apply_root_eq_one_of_isCentralPoint {t : Multiplicative X →* kˣ}
    (ht : HopfAlgebra.IsCentralPoint (M.torusPoints t)) {i : ι} (hi : i ∈ b.support) :
    t (.ofAdd (P.root i)) = 1 :=
  (M.comapOfIso_innerConjugationIso_torusPoints_eq_self_iff t).mp
    (by rw [(H.innerConjugationIso_eq_refl_iff _).mpr ht, Pinning.comapOfIso_refl]) i hi

end Connected

section CharZero

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [IsDomain k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-- **A point `t` of the torus is central exactly when `t(α_i) = 1` for every simple root
`α_i`.** -/
theorem isCentralPoint_torusPoints_iff (t : Multiplicative X →* kˣ) :
    HopfAlgebra.IsCentralPoint (M.torusPoints t) ↔ ∀ i ∈ b.support, t (.ofAdd (P.root i)) = 1 := by
  rw [← _root_.CommHopfAlgCat.innerConjugationIso_eq_refl_iff, ← p.comapOfIso_eq_self_iff,
    comapOfIso_innerConjugationIso_torusPoints_eq_self_iff]

/-- A homomorphism from the pinned group is determined by the image of the universal point of the
torus and by the images of the simple root vectors. No condition is needed on the target. -/
theorem hom_ext {L : _root_.CommHopfAlgCat.{u} k} {f g : L ⟶ H}
    (htorus : BialgHom.mapDomain f.hom
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits) =
      BialgHom.mapDomain g.hom
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits))
    (hroot : ∀ i, Derivation.dualCotangentMap f.hom (M.simpleRootVector i) =
      Derivation.dualCotangentMap g.hom (M.simpleRootVector i)) : f = g := by
  refine p.hom_ext ?_ ?_
  · let t := M.torusPointsMulEquiv.symm (toConv (AlgHom.id k
      (MonoidAlgebra k (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)))))
    have h := congrArg (DiagonalizableGroup.point (R := k) t).mapValue htorus
    -- Evaluating the universal character at the point of `t` reads off its character.
    have hz : (Units.map (DiagonalizableGroup.point (R := k) t).toMonoidHom).comp
        (MonoidAlgebra.of k (Multiplicative X)).toHomUnits = t :=
      DiagonalizableGroup.charOfPoint_point (R := k) t
    rw [← BialgHom.mapDomain_mapValue_apply, ← BialgHom.mapDomain_mapValue_apply,
      M.mapValue_torusPoints, hz] at h
    refine _root_.CommHopfAlgCat.hom_ext (BialgHom.ext fun x ↦ ?_)
    have hx := congrArg (fun y ↦ y.ofConv x) h
    simp only [BialgHom.mapDomain_apply_apply, torusPoints_apply, t, MulEquiv.apply_symm_apply,
      ofConv_toConv, AlgHom.id_apply] at hx
    rw [_root_.CommHopfAlgCat.hom_comp, _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply,
      BialgHom.comp_apply]
    exact hx
  · rintro ⟨α, hα⟩
    obtain ⟨i, hi, rfl⟩ := (M.isSimpleRoot_iff α).mp hα
    simpa only [simpleRootVector_eq_rootVector] using hroot ⟨i, hi⟩

/-- An action on the pinned group is determined by the action on the universal point of the torus
and on the simple root vectors. -/
theorem action_ext {Q : Type*} [Monoid Q] {ρ ρ' : Q →* Aut H}
    (htorus : ∀ q, CommHopfAlgCat.pointsAction ρ _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits) =
      CommHopfAlgCat.pointsAction ρ' _ q
        (M.torusPoints (MonoidAlgebra.of k (Multiplicative X)).toHomUnits))
    (hroot : ∀ q i, Derivation.dualCotangentMap (ρ q).asIso.inv.hom (M.simpleRootVector i) =
      Derivation.dualCotangentMap (ρ' q).asIso.inv.hom (M.simpleRootVector i)) : ρ = ρ' := by
  refine MonoidHom.ext fun q ↦ Aut.ext (Iso.ext_inv (M.hom_ext ?_ (hroot q)))
  have h := htorus q
  rwa [CommHopfAlgCat.pointsAction_apply, CommHopfAlgCat.pointsAction_apply, Aut.inv_asIso,
    Aut.inv_asIso, Iso.symm_hom, Iso.symm_hom] at h

/-- **A based action has at most one lift to an action by pinned automorphisms.** -/
instance instSubsingletonPinnedAction {Q : Type*} [Monoid Q] {a : Q →* b.basedAut} :
    Subsingleton (M.PinnedAction a) where
  allEq L L' := PinnedAction.ext <| M.action_ext
    (fun q ↦ (L.pointsAction_torusPoints_universal q).trans
      (L'.pointsAction_torusPoints_universal q).symm)
    fun q i ↦ by rw [L.dualCotangentMap_simpleRootVector, L'.dualCotangentMap_simpleRootVector]

end CharZero

end TauCeti.SplitMaximalTorus.RootModel

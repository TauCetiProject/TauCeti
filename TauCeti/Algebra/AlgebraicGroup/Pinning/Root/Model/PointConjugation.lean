/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.PointConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.PinnedAction
import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.FiniteType
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Centralizer.AdjointWeight

/-!
# Conjugation by torus points in a root model

Let `p` be a pinning of a reductive group `G = Spec H` over `k` whose torus and Borel subgroup
realize a based root datum with weight lattice `X`. A homomorphism `t : X → kˣ` gives a `k`-point of
the torus. This file states the results on conjugation by a torus point
(`TauCeti.Pinning.comapOfIso_innerConjugationIso`) in terms of the root datum: conjugation by `t`
preserves the Borel subgroup and multiplies the simple root vector `X_i` by `t(α_i)`.

Over a domain, a torus point is central in `G` exactly when all simple roots are trivial at it.

## Main results

* `TauCeti.SplitMaximalTorus.RootModel.dualCotangentMap_innerConjugationIso_simpleRootVector`:
  conjugation by `t` multiplies the simple root vector `X_i` by `t(α_i)`.
* `TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_torusPoints_iff_forall_mem_support`: the
  point `t` of the torus is central exactly when `t(α_i) = 1` for every simple root `α_i`.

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
  rw [torusPoints_eq_mapDomain, simpleRootVector_eq_rootVector, h,
    charOfPoint_torusPointsMulEquiv_characterEquiv]

/-- Conjugation by the point `y(u)` of a cocharacter `y` multiplies the simple root vector `X_i` by
`u ^ ⟨α_i, y⟩`. -/
theorem dualCotangentMap_innerConjugationIso_cocharacterPoints_simpleRootVector (y : Y) (u : kˣ)
    (i : b.support) :
    Derivation.dualCotangentMap (H.innerConjugationIso (M.cocharacterPoints y u)).hom.hom
        (M.simpleRootVector i) = (u ^ P.toLinearMap (P.root i) y) • M.simpleRootVector i := by
  rw [cocharacterPoints_apply, dualCotangentMap_innerConjugationIso_simpleRootVector,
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
theorem innerConjugationIso_torusPoints_mem_borel_iff (t : Multiplicative X →* kˣ) (f : H) :
    (H.innerConjugationIso (M.torusPoints t)).hom.hom f ∈ p.borel ↔ f ∈ p.borel := by
  have h := p.comapOfIso_innerConjugationIso_mapDomain_borel (M.torusPointsMulEquiv t)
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

section IsDomain

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
  {k : Type u} [CommRing k] [IsDomain k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] [Algebra.Smooth k H] {r : ℕ}
  {P : RootDatum ι X Y} {b : P.Base} {p : Pinning k H r} (M : p.torus.RootModel p.borel b)

/-- **A point `t` of the torus is central exactly when `t(α_i) = 1` for every simple root
`α_i`.** For points over an algebra over a field, and with all roots, this is
`TauCeti.SplitMaximalTorus.RootModel.isCentralPoint_torusPoints_iff`. -/
theorem isCentralPoint_torusPoints_iff_forall_mem_support (t : Multiplicative X →* kˣ) :
    HopfAlgebra.IsCentralPoint (M.torusPoints t) ↔ ∀ i ∈ b.support, t (.ofAdd (P.root i)) = 1 := by
  refine ⟨fun ht _ hi ↦ M.apply_root_eq_one_of_isCentralPoint ht hi, fun ht ↦ ?_⟩
  -- Centrality can be tested over the fraction field, where it is a condition on the roots.
  let K := FractionRing k
  have := Algebra.Smooth.flat k H
  have := (p.reductive.baseChange K).reductiveCommHopfAlgProperty.geometricallyConnected
    |>.connectedSpace
  let s : WithConv (MonoidAlgebra K (Multiplicative (ULift.{u} (Fin r) →₀ ℤ)) →ₐ[K] K) :=
    DiagonalizableGroup.pointsMulEquiv.symm ((Units.map (algebraMap k K).toMonoidHom).comp
      (DiagonalizableGroup.pointsMulEquiv (M.torusPointsMulEquiv t)))
  have hs : AlgHom.pointsBaseChange K (M.torusPoints t) =
      BialgHom.mapDomain (p.torus.baseChange K).coordinateMap.hom s := by
    rw [torusPoints_eq_mapDomain, ← BialgHom.mapDomain_pointsBaseChange,
      SplitMaximalTorus.baseChange_coordinateMap, _root_.CommHopfAlgCat.hom_comp,
      BialgHom.mapDomain_comp, MonoidHom.comp_apply]
    refine congrArg _ (DiagonalizableGroup.baseChangePointsMulEquiv.injective ?_)
    rw [DiagonalizableGroup.baseChangePointsMulEquiv_pointsBaseChange]
    exact ((DiagonalizableGroup.baseChangePointsMulEquiv_mapDomain_scalarTensorBialgEquiv s).trans
      (MulEquiv.apply_symm_apply _ _)).symm
  rw [← HopfAlgebra.isCentralPoint_pointsBaseChange_iff (K := K), hs]
  refine (BialgHom.isCentralPoint_mapDomain_iff _).mpr fun x hx ↦ ?_
  rw [nontrivialAdjointWeights_baseChange, M.mem_nontrivialAdjointWeights_iff] at hx
  obtain ⟨i, rfl⟩ := hx
  -- The value of `t` at a root is determined by its values at the simple roots.
  have hi : t (.ofAdd (P.root i)) = 1 := by
    have h := b.apply_root_eq_height_zsmul (MonoidHom.toAdditiveRight t) (c := 0)
      (fun j hj ↦ congrArg Additive.ofMul (ht j hj)) i
    rw [zsmul_zero] at h
    exact Additive.ofMul.injective h
  simp [s, M.charOfPoint_torusPointsMulEquiv_characterEquiv, hi]

end IsDomain

end TauCeti.SplitMaximalTorus.RootModel

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.DedekindDomain.Basic
public import Mathlib.RingTheory.Length
public import TauCeti.AlgebraicGeometry.Scheme.BaseAlgebra
public import TauCeti.RingTheory.LocalRing.ResidueField.Ideal

import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Localization.LocalizationLocalization
import TauCeti.Algebra.Module.Equiv.Length
import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum

/-!
# Stalks at a generization

Let `X` be a scheme and `x ⤳ y` a specialization, so that `x` is a generization of `y`. The
specialization map `𝒪_{X,y} ⟶ 𝒪_{X,x}` identifies `𝒪_{X,x}` with the localization of `𝒪_{X,y}`
at the prime `𝔮` lying under the maximal ideal of `𝒪_{X,x}`, and `𝔮` is the maximal ideal of
`𝒪_{X,y}` only when `x = y`. On an affine open `Spec R` containing `y` these are the facts that
`R_q` is the localization of `R_p` at `q R_p` for primes `q ⊆ p`, and that `q R_p` determines `q`.

When every nonzero prime of `𝒪_{X,y}` is maximal (`Ring.DimensionLEOne`) and `x ≠ y`, the prime
`𝔮` is therefore zero: the residue field `κ(x)` is the fraction field of `𝒪_{X,y}`. Without a
domain assumption this is stronger than Krull dimension at most one. For a point `y` of
codimension one with `𝒪_{X,y}` a discrete valuation ring this identifies the field `K_y` of
Stacks, Section 58.31, with the residue field at the generic point of `Spec 𝒪_{X,y}`, which is
how ramification along `y` of a cover defined over a neighbourhood of that generic point is read
off.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.isLocalization_stalkSpecializes`: `𝒪_{X,x}` is the
  localization of `𝒪_{X,y}` at the prime under its maximal ideal.
* `TauCeti.AlgebraicGeometry.Scheme.length_localization_eq_length_stalk_of_specializes`: so the
  localization of `𝒪_{X,y}` at that prime has the length of `𝒪_{X,x}`.
* `TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_eq_iff`: that prime is
  the maximal ideal of `𝒪_{X,y}` iff `x = y`.
* `TauCeti.AlgebraicGeometry.Scheme.comap_germ_comap_stalkSpecializes_maximalIdeal`: on an affine
  open containing `y`, that prime pulls back to the prime ideal of `x`.
* `TauCeti.AlgebraicGeometry.Scheme.specializes_of_comap_stalkSpecializes_maximalIdeal_le`: the
  primes of `𝒪_{X,y}` of two generizations of `y` are ordered as the generizations are.
* `TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_fromSpecStalk`: the prime
  of the image in `X` of a point `q` of `Spec 𝒪_{X,x}` is `q` itself.
* `TauCeti.AlgebraicGeometry.Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq`:
  every prime ideal `P` of `𝒪_{X,x}` arises from a generization `η ⤳ x` of codimension `P.height`.
* `TauCeti.AlgebraicGeometry.Scheme.residueFieldAlgEquivOfSpecializes`: over a base ring `k`,
  the residue field of that prime is `κ(x)` as a `k`-algebra, restricting the general
  `Ideal.residueFieldAlgEquivOfIsLocalization` along `isLocalization_stalkSpecializes`.
* `TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_algebraMap`: over a base ring `k`, the
  specialization map is a map of `k`-algebras.
* `AlgebraicGeometry.Scheme.Hom.stalkAlgHom`: for a morphism `f` over `Spec k` with `f x = y`, the
  pullback of germs `𝒪_{Y,y} → 𝒪_{X,x}` as a map of `k`-algebras, respecting identity and
  composition.
* `TauCeti.AlgebraicGeometry.Scheme.exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton`:
  on a locally Noetherian integral scheme, every prime element of `𝒪_{X,y}` generates the prime of
  a codimension-one generization of `y`, by Krull's principal ideal theorem.
* `TauCeti.AlgebraicGeometry.Scheme.isFractionRing_residueField_of_specializes`: if every
  nonzero prime of `𝒪_{X,y}` is maximal and `x ≠ y`, then `κ(x)` is a fraction field of
  `𝒪_{X,y}`.
* `TauCeti.AlgebraicGeometry.Scheme.Spec.Γevaluation_eq_toStalk_stalkSpecializes`: affine
  coordinate evaluation at a generization factors through specialization from the stalk.
* `AlgebraicGeometry.Scheme.Hom.stalkSpecializes_residue_residueFieldCongr_residueFieldMap`: for
  a morphism `g`, the stalk map and the residue field map are compatible with the specializations
  `x ⤳ g ξ'` and `x' ⤳ ξ'`, after identifying the residue fields at `x = g x'`.
* `TauCeti.AlgebraicGeometry.Scheme.algebraMap_stalkSpecializes` and
  `TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_injective`: on an irreducible scheme the
  specialization map is compatible with the maps to the function field, and on an integral scheme
  it is injective.

## References

* [Stacks Project, Section 58.31](https://stacks.math.columbia.edu/tag/0BSE), the field `K_ξ`
  attached to a codimension-one point `ξ` with discrete valuation ring stalk.
-/

public section

open AlgebraicGeometry IsLocalRing CategoryTheory TopologicalSpace

namespace TauCeti

namespace AlgebraicGeometry

namespace Scheme

universe u

variable {X : Scheme.{u}} {x y : X}

/-- Affine coordinates evaluated at a generization `x` of `y` are obtained by taking their
germs at `y`, specializing to the stalk at `x`, and passing to its residue field. -/
theorem Spec.Γevaluation_eq_toStalk_stalkSpecializes (R : CommRingCat.{u})
    {x y : Spec R} (h : x ⤳ y) :
    (Scheme.ΓSpecIso R).inv ≫ (Spec R).Γevaluation x =
      StructureSheaf.toStalk R y ≫ (Spec R).presheaf.stalkSpecializes h ≫
        (Spec R).residue x := by
  have heval : (Spec R).Γevaluation x =
      (Spec R).presheaf.germ ⊤ x trivial ≫ (Spec R).residue x :=
    ((Spec R).germ_residue (U := ⊤) x trivial).symm
  have hgerm : ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.germ ⊤ x trivial) ≫
      (Spec R).residue x = StructureSheaf.toStalk R x ≫ (Spec R).residue x :=
    (Scheme.ΓSpecIso_inv R).symm ▸
      StructureSheaf.algebraMap_germ_assoc ⊤ x trivial ((Spec R).residue x)
  rw [heval, ← Category.assoc, hgerm]
  exact (StructureSheaf.toStalk_stalkSpecializes_assoc h ((Spec R).residue x)).symm.trans
    (Category.assoc _ _ _)

/-- For a specialization `x ⤳ y`, the stalk `𝒪_{X,x}` is the localization of `𝒪_{X,y}` at the
prime lying under the maximal ideal of `𝒪_{X,x}`, via the specialization map. -/
theorem isLocalization_stalkSpecializes (h : x ⤳ y) :
    letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
    IsLocalization.AtPrime (X.presheaf.stalk x)
      ((maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  -- Both stalks are localizations of the sections `R` over an affine open containing `y`.
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hxU : x ∈ U := h.mem_open U.isOpen hyU
  let := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  set p := (hU.primeIdealOf ⟨y, hyU⟩).asIdeal
  set q := (hU.primeIdealOf ⟨x, hxU⟩).asIdeal
  have : IsLocalization.AtPrime (X.presheaf.stalk y) p := hU.isLocalization_stalk ⟨y, hyU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) q := hU.isLocalization_stalk ⟨x, hxU⟩
  have : IsScalarTower Γ(X, U) (X.presheaf.stalk y) (X.presheaf.stalk x) :=
    .of_algebraMap_eq fun r ↦ by
      simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.comp_apply,
        TopCat.Presheaf.germ_stalkSpecializes]
  have hle : p.primeCompl ≤ q.primeCompl := fun r hr ↦
    (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) q r).mp <| by
      rw [IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y)]
      exact ((IsLocalization.AtPrime.isUnit_to_map_iff _ p r).mpr hr).map _
  -- `R_q` is the localization of `R_p` at the image of `R ∖ q`, which generates the prime.
  have := IsLocalization.isLocalization_of_submonoid_le (X.presheaf.stalk y)
    (X.presheaf.stalk x) p.primeCompl q.primeCompl hle
  refine IsLocalization.isLocalization_of_is_exists_mul_mem (X.presheaf.stalk x)
    (q.primeCompl.map (algebraMap Γ(X, U) (X.presheaf.stalk y))) _ ?_ ?_
  · rintro _ ⟨r, hr, rfl⟩
    simp only [Ideal.primeCompl, Submonoid.mem_mk, Subsemigroup.mem_mk, Set.mem_compl_iff,
      SetLike.mem_coe, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff, not_not]
    rw [← RingHom.algebraMap_toAlgebra (X.presheaf.stalkSpecializes h).hom,
      ← IsScalarTower.algebraMap_apply]
    exact (IsLocalization.AtPrime.isUnit_to_map_iff _ q r).mpr hr
  · rintro ⟨s, hs⟩
    obtain ⟨⟨r, m⟩, hrm⟩ := IsLocalization.surj p.primeCompl s
    refine ⟨algebraMap _ _ (m : Γ(X, U)), r, ?_, by rw [← hrm, mul_comm]⟩
    refine (IsLocalization.AtPrime.isUnit_to_map_iff (X.presheaf.stalk x) q r).mp ?_
    rw [IsScalarTower.algebraMap_apply Γ(X, U) (X.presheaf.stalk y), ← hrm, map_mul]
    refine IsUnit.mul ?_ (((IsLocalization.AtPrime.isUnit_to_map_iff _ p m).mpr m.property).map _)
    simpa [Ideal.primeCompl, mem_maximalIdeal, mem_nonunits_iff, RingHom.algebraMap_toAlgebra]
      using hs

/-- For a specialization `x ⤳ y`, the localization of `𝒪_{X,y}` at a prime `P` equal to the prime
lying under the maximal ideal of `𝒪_{X,x}` is `𝒪_{X,x}` (`isLocalization_stalkSpecializes`), so the
two rings have the same length. -/
theorem length_localization_eq_length_stalk_of_specializes (h : x ⤳ y)
    (P : Ideal (X.presheaf.stalk y)) [P.IsPrime]
    (hP : P = (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom) :
    Module.length (Localization.AtPrime P) (Localization.AtPrime P) =
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have : IsLocalization.AtPrime (X.presheaf.stalk x) P := hP ▸ isLocalization_stalkSpecializes h
  exact (IsLocalization.algEquiv P.primeCompl _ (X.presheaf.stalk x)).toRingEquiv.length_self_eq

/-- For a specialization `x ⤳ y`, the prime of `𝒪_{X,y}` lying under the maximal ideal of
`𝒪_{X,x}` is the maximal ideal of `𝒪_{X,y}` exactly when `x = y`. -/
@[simp]
theorem comap_stalkSpecializes_maximalIdeal_eq_iff (h : x ⤳ y) :
    (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom =
      maximalIdeal (X.presheaf.stalk y) ↔ x = y := by
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ by subst hxy; simp⟩
  -- On an affine open `Spec R` containing `y`, both ideals lie over the primes of `x` and `y`.
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hxU : x ∈ U := h.mem_open U.isOpen hyU
  let := X.presheaf.algebra_section_stalk ⟨y, hyU⟩
  let := X.presheaf.algebra_section_stalk ⟨x, hxU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk y) (hU.primeIdealOf ⟨y, hyU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨y, hyU⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk x) (hU.primeIdealOf ⟨x, hxU⟩).asIdeal :=
    hU.isLocalization_stalk ⟨x, hxU⟩
  have hcomp : (X.presheaf.stalkSpecializes h).hom.comp (algebraMap Γ(X, U) (X.presheaf.stalk y)) =
      algebraMap Γ(X, U) (X.presheaf.stalk x) := by
    simp only [RingHom.algebraMap_toAlgebra, ← CommRingCat.hom_comp,
      TopCat.Presheaf.germ_stalkSpecializes]
  have hprime : hU.primeIdealOf ⟨x, hxU⟩ = hU.primeIdealOf ⟨y, hyU⟩ := by
    ext1
    rw [← IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk x)
        (hU.primeIdealOf ⟨x, hxU⟩).asIdeal,
      ← IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk y)
        (hU.primeIdealOf ⟨y, hyU⟩).asIdeal, Ideal.under, Ideal.under,
      ← hxy, ← hcomp, Ideal.comap_comap]
  simpa using (hU.fromSpec_primeIdealOf ⟨x, hxU⟩).symm.trans
    (hprime ▸ hU.fromSpec_primeIdealOf ⟨y, hyU⟩)

/-- For a specialization `x ⤳ y` and an affine open `U` containing `y`, the prime of `𝒪_{X,y}`
lying under the maximal ideal of `𝒪_{X,x}` pulls back along the germ map to the prime ideal of
`Γ(X, U)` corresponding to `x`. -/
theorem comap_germ_comap_stalkSpecializes_maximalIdeal {U : X.Opens} (hU : IsAffineOpen U)
    (hyU : y ∈ U) (h : x ⤳ y) :
    ((maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom).comap
        (X.presheaf.germ U y hyU).hom =
      (hU.primeIdealOf ⟨x, h.mem_open U.isOpen hyU⟩).asIdeal := by
  let := X.presheaf.algebra_section_stalk ⟨x, h.mem_open U.isOpen hyU⟩
  have := hU.isLocalization_stalk ⟨x, h.mem_open U.isOpen hyU⟩
  rw [Ideal.comap_comap, ← CommRingCat.hom_comp, TopCat.Presheaf.germ_stalkSpecializes]
  exact IsLocalization.AtPrime.under_maximalIdeal (X.presheaf.stalk x) _

/-- For generizations `x` and `x'` of `y`, if the prime of `𝒪_{X,y}` corresponding to `x` is
contained in the one corresponding to `x'`, then `x` is a generization of `x'`. -/
theorem specializes_of_comap_stalkSpecializes_maximalIdeal_le {x' : X} (h : x ⤳ y)
    (h' : x' ⤳ y)
    (hle : (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom ≤
      (maximalIdeal (X.presheaf.stalk x')).comap (X.presheaf.stalkSpecializes h').hom) :
    x ⤳ x' := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hyU, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hle' := Ideal.comap_mono (f := (X.presheaf.germ U y hyU).hom) hle
  rw [comap_germ_comap_stalkSpecializes_maximalIdeal hU hyU h,
    comap_germ_comap_stalkSpecializes_maximalIdeal hU hyU h'] at hle'
  have hsp := ((PrimeSpectrum.le_iff_specializes _ _).mp hle').map hU.fromSpec.continuous
  rwa [hU.fromSpec_primeIdealOf, hU.fromSpec_primeIdealOf] at hsp

/-- For a point `q` of `Spec 𝒪_{X,x}`, whose image in `X` generizes `x`
(`Scheme.range_fromSpecStalk`), the prime of `𝒪_{X,x}` lying under the maximal ideal of the local
ring at that image is `q` itself. -/
theorem comap_stalkSpecializes_maximalIdeal_fromSpecStalk {x : X} (q : Spec (X.presheaf.stalk x))
    (h : X.fromSpecStalk x q ⤳ x) :
    (maximalIdeal (X.presheaf.stalk (X.fromSpecStalk x q))).comap
      (X.presheaf.stalkSpecializes h).hom = q.asIdeal := by
  let c : Spec (X.presheaf.stalk (X.fromSpecStalk x q)) :=
    closedPoint (X.presheaf.stalk (X.fromSpecStalk x q))
  have hq : Spec.map (X.presheaf.stalkSpecializes h) c = q :=
    (X.fromSpecStalk x).isEmbedding.injective <| by
      rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply,
        _root_.AlgebraicGeometry.Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
        _root_.AlgebraicGeometry.Scheme.fromSpecStalk_closedPoint]
  exact congrArg PrimeSpectrum.asIdeal hq

/-- Every prime ideal `P` of `𝒪_{X,x}` arises from a generization `η ⤳ x` of codimension
`P.height`. -/
theorem exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq {x : X}
    (P : Ideal (X.presheaf.stalk x)) [P.IsPrime] :
    ∃ η : X, Order.coheight η = P.height ∧ ∃ h : η ⤳ x,
      (maximalIdeal (X.presheaf.stalk η)).comap (X.presheaf.stalkSpecializes h).hom = P := by
  let q : Spec (X.presheaf.stalk x) := ⟨P, ‹_›⟩
  let η : X := X.fromSpecStalk x q
  have hηx : η ⤳ x := _root_.AlgebraicGeometry.Scheme.range_fromSpecStalk.subset ⟨q, rfl⟩
  have hcoh : Order.coheight η = P.height := by
    have h := X.height_eq_ringKrullDim_fromSpecStalk x q
    rw [ringKrullDim_stalk_eq_coheight] at h; exact_mod_cast h.symm
  exact ⟨η, hcoh, hηx, comap_stalkSpecializes_maximalIdeal_fromSpecStalk q hηx⟩

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))] in
/-- **Residue fields at a generization.** For a specialization `x ⤳ y` of a scheme over `Spec k`,
the residue field of the prime of `𝒪_{X,y}` lying under the maximal ideal of `𝒪_{X,x}` is `κ(x)`
as a `k`-algebra, since `𝒪_{X,x}` is the localization of `𝒪_{X,y}` at that prime. -/
noncomputable def residueFieldAlgEquivOfSpecializes (h : x ⤳ y) :
    ((maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom).ResidueField
      ≃ₐ[k] X.residueField x :=
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI := isLocalization_stalkSpecializes h
  let P := (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom
  AlgEquiv.ofCommutes (e := (P.residueFieldAlgEquivOfIsLocalization
    (X.presheaf.stalk x)).toRingEquiv) fun c ↦ by
    rw [IsScalarTower.algebraMap_apply k (X.presheaf.stalk y)]
    -- The codomain `X.residueField x` is `ResidueField (stalk x)` only after unfolding
    -- `Scheme.residueField`, so rewriting with `AlgEquiv.coe_toRingEquiv` produces an ill-typed
    -- motive; `change` performs that unfolding and also exposes the `toAlgebra` instance.
    change P.residueFieldAlgEquivOfIsLocalization _ (algebraMap _ _ _) = _
    -- Both sides are residues in `𝒪_{X,x}` of the germ of the global function `c`.
    simp only [Ideal.residueFieldAlgEquivOfIsLocalization_algebraMap, RingHom.algebraMap_toAlgebra,
      RingHom.comp_apply, _root_.AlgebraicGeometry.Scheme.baseRingToStalk_apply]
    exact congr_arg (residue _) congr($(X.presheaf.germ_stalkSpecializes trivial h) _)

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))] in
/-- `residueFieldAlgEquivOfSpecializes` sends the image of a germ `a ∈ 𝒪_{X,y}` to the residue in
`κ(x)` of its specialization in `𝒪_{X,x}`. -/
@[simp]
theorem residueFieldAlgEquivOfSpecializes_algebraMap (h : x ⤳ y) (a : X.presheaf.stalk y) :
    residueFieldAlgEquivOfSpecializes k h (algebraMap (X.presheaf.stalk y) _ a) =
      X.residue x (X.presheaf.stalkSpecializes h a) :=
  letI := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  haveI := isLocalization_stalkSpecializes h
  Ideal.residueFieldAlgEquivOfIsLocalization_algebraMap (X.presheaf.stalk x) _ a

variable (k : Type u) [CommRing k] [X.Over (Spec (.of k))] in
/-- For a specialization `x ⤳ y` of a scheme over `Spec k`, the specialization map
`𝒪_{X,y} ⟶ 𝒪_{X,x}` is compatible with the `k`-algebra structures of the stalks. -/
theorem stalkSpecializes_algebraMap (h : x ⤳ y) (c : k) :
    X.presheaf.stalkSpecializes h (algebraMap k (X.presheaf.stalk y) c) =
      algebraMap k (X.presheaf.stalk x) c := by
  simp only [_root_.AlgebraicGeometry.Scheme.algebraMap_stalk_eq_baseRingToStalk,
    _root_.AlgebraicGeometry.Scheme.baseRingToStalk_apply]
  exact congr($(X.presheaf.germ_stalkSpecializes trivial h) _)

/-- **Prime elements of a local ring and codimension-one generizations.** On a locally Noetherian
integral scheme, every prime element `p` of the local ring `𝒪_{X,y}` generates the prime of
`𝒪_{X,y}` lying under the maximal ideal of `𝒪_{X,x}` for some codimension-one generization `x`
of `y`. The point `x` has codimension one by Krull's principal ideal theorem. -/
theorem exists_comap_stalkSpecializes_maximalIdeal_eq_span_singleton [IsIntegral X]
    [IsLocallyNoetherian X] {p : X.presheaf.stalk y} (hp : Prime p) :
    ∃ x : X, Order.coheight x = 1 ∧ ∃ h : x ⤳ y,
      (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom =
        Ideal.span {p} := by
  have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  obtain ⟨x, hx, hxy, hcomap⟩ :=
    exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq (Ideal.span {p})
  refine ⟨x, hx.trans ?_, hxy, hcomap⟩
  exact Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero hp.ne_zero) hp.not_isUnit

/-- On an irreducible scheme, the image in the function field of a germ at `y` is the image of its
germ at a generization `x` of `y`. -/
@[simp]
theorem algebraMap_stalkSpecializes [IrreducibleSpace X] (h : x ⤳ y) (b : X.presheaf.stalk y) :
    algebraMap (X.presheaf.stalk x) X.functionField ((X.presheaf.stalkSpecializes h).hom b) =
      algebraMap (X.presheaf.stalk y) X.functionField b := by
  simp [RingHom.algebraMap_toAlgebra, ← ConcreteCategory.comp_apply]

/-- On an integral scheme the specialization map `𝒪_{X,y} ⟶ 𝒪_{X,x}` is injective, both local
rings being subrings of the function field. -/
theorem stalkSpecializes_injective [IsIntegral X] (h : x ⤳ y) :
    Function.Injective (X.presheaf.stalkSpecializes h).hom := fun a b hab ↦
  IsFractionRing.injective (X.presheaf.stalk y) X.functionField <| by
    rw [← algebraMap_stalkSpecializes h, hab, algebraMap_stalkSpecializes h]

/-- If `x` is a proper generization of `y` and every nonzero prime of `𝒪_{X,y}` is maximal
(`Ring.DimensionLEOne`, which without a domain assumption is stronger than Krull dimension at
most one), then the residue field `κ(x)` is a fraction field of `𝒪_{X,y}`, via the
specialization map. In particular `𝒪_{X,y}` is a domain. -/
theorem isFractionRing_residueField_of_specializes [Ring.DimensionLEOne (X.presheaf.stalk y)]
    (h : x ⤳ y) (hxy : x ≠ y) :
    letI := (X.presheaf.stalkSpecializes h ≫ X.residue x).hom.toAlgebra
    IsFractionRing (X.presheaf.stalk y) (X.residueField x) := by
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  set 𝔮 := (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom
  have hloc : IsLocalization.AtPrime (X.presheaf.stalk x) 𝔮 := isLocalization_stalkSpecializes h
  -- The prime `𝔮` is not maximal, so it is zero.
  have h𝔮 : 𝔮 = ⊥ := by
    by_contra hne
    have : 𝔮.IsMaximal := Ring.DimensionLEOne.maximalOfPrime hne inferInstance
    exact hxy ((comap_stalkSpecializes_maximalIdeal_eq_iff h).mp (eq_maximalIdeal this))
  have : (⊥ : Ideal (X.presheaf.stalk y)).IsPrime := h𝔮 ▸ inferInstance
  have : IsDomain (X.presheaf.stalk y) := .of_bot_isPrime _
  have hfrac : IsFractionRing (X.presheaf.stalk y) (X.presheaf.stalk x) := by
    have : 𝔮.primeCompl = nonZeroDivisors (X.presheaf.stalk y) := by
      ext; simp [h𝔮, Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
    unfold IsLocalization.AtPrime at hloc
    rwa [this] at hloc
  -- Nonzero elements of `𝒪_{X,y}` become units in `𝒪_{X,x}`, hence nonzero in `κ(x)`.
  have hres (a : X.presheaf.stalk y) (ha : a ≠ 0) :
      X.residue x (X.presheaf.stalkSpecializes h a) ≠ 0 :=
    ((IsLocalization.map_units (M := nonZeroDivisors (X.presheaf.stalk y))
      (X.presheaf.stalk x) ⟨a, mem_nonZeroDivisors_of_ne_zero ha⟩).map (X.residue x).hom).ne_zero
  let := (X.presheaf.stalkSpecializes h ≫ X.residue x).hom.toAlgebra
  have : FaithfulSMul (X.presheaf.stalk y) (X.residueField x) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr <| (injective_iff_map_eq_zero _).mpr
      fun a ha ↦ not_not.mp fun ha' ↦ hres a ha' ha
  refine IsFractionRing.of_field _ _ fun z ↦ ?_
  obtain ⟨s, rfl⟩ := X.residue_surjective x z
  obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (X.presheaf.stalk y)) s
  refine ⟨a, b, eq_div_of_mul_eq (hres b (nonZeroDivisors.ne_zero b.property)) ?_⟩
  rw [RingHom.algebraMap_toAlgebra, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
    ← map_mul]
  exact congrArg _ (IsLocalization.mk'_spec _ a b)

end Scheme

end AlgebraicGeometry

end TauCeti

namespace AlgebraicGeometry.Scheme.Hom

/-- The residue field map of `g` and the stalk maps are compatible with the specializations
`x ⤳ g ξ'` and `x' ⤳ ξ'`, after identifying the residue fields at `x = g x'`. -/
theorem stalkSpecializes_residue_residueFieldCongr_residueFieldMap {X X' : Scheme.{u}}
    (g : X' ⟶ X) {x : X} {x' ξ' : X'} (hx : x = g x') (h : x ⤳ g ξ') (h' : x' ⤳ ξ') :
    X.presheaf.stalkSpecializes h ≫ X.residue x ≫ (X.residueFieldCongr hx).hom ≫
        g.residueFieldMap x' =
      g.stalkMap ξ' ≫ X'.presheaf.stalkSpecializes h' ≫ X'.residue x' := by
  subst hx
  simp [Scheme.residue_residueFieldMap, ← Scheme.Hom.stalkSpecializes_stalkMap_assoc]

section StalkAlgHom

variable (k : Type u) [CommRing k] {X Y Z : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [Z.Over (Spec (.of k))]

/-- For a morphism `f : X ⟶ Y` over `Spec k` and points with `f x = y`, the pullback of germs
`𝒪_{Y,y} → 𝒪_{X,x}`, as a `k`-algebra homomorphism. The image point `y` is specified separately,
so that no transport is needed when `f x = y` only holds propositionally. -/
noncomputable def stalkAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) : Y.presheaf.stalk y →ₐ[k] X.presheaf.stalk x where
  __ := (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom
  commutes' c := by
    -- The underlying function of the composite ring homomorphism is the composite of the two maps.
    change f.stalkMap x (Y.presheaf.stalkSpecializes _ (algebraMap k _ c)) = _
    rw [TauCeti.AlgebraicGeometry.Scheme.stalkSpecializes_algebraMap, stalkMap_algebraMap]

/-- The ring homomorphism underlying `stalkAlgHom` is the specialization map along `f x = y`
followed by the stalk map. -/
theorem toRingHom_stalkAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) :
    (f.stalkAlgHom k h : Y.presheaf.stalk y →+* X.presheaf.stalk x) =
      (Y.presheaf.stalkSpecializes (specializes_of_eq h) ≫ f.stalkMap x).hom :=
  (rfl)

/-- At the image point itself, `stalkAlgHom` is the stalk map. -/
@[simp]
theorem stalkAlgHom_rfl_apply (f : X ⟶ Y) [f.IsOver (Spec (.of k))] (x : X)
    (a : Y.presheaf.stalk (f x)) : f.stalkAlgHom k rfl a = f.stalkMap x a := by
  simpa using congr($(f.toRingHom_stalkAlgHom k (rfl : f x = f x)) a)

/-- The pullback of germs is a local homomorphism. -/
instance isLocalHom_stalkAlgHom (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) : IsLocalHom (f.stalkAlgHom k h) := by
  subst h
  exact ⟨fun a ha ↦ isUnit_of_map_unit (f.stalkMap x).hom a (by simpa using ha)⟩

/-- Pulling back germs along the identity does nothing. -/
@[simp]
theorem stalkAlgHom_id {x : X} (h : (𝟙 X : X ⟶ X) x = x) :
    stalkAlgHom k (𝟙 X) h = AlgHom.id k (X.presheaf.stalk x) := by
  ext a
  rw [AlgHom.id_apply]
  -- `𝟙 X x` is `x` by definition, so the statement is about the stalk map at `x`.
  exact ((𝟙 X : X ⟶ X).stalkAlgHom_rfl_apply k x a).trans
    (congr($(stalkMap_id X x) a).trans (CommRingCat.id_apply _ a))

/-- Pulling back germs along a composite is the composite of the pullbacks. -/
theorem stalkAlgHom_comp (f : X ⟶ Y) (g : Y ⟶ Z) [f.IsOver (Spec (.of k))]
    [g.IsOver (Spec (.of k))] {x : X} {y : Y} {z : Z} (hf : f x = y) (hg : g y = z)
    (h : (f ≫ g) x = z) :
    (f ≫ g).stalkAlgHom k h = (f.stalkAlgHom k hf).comp (g.stalkAlgHom k hg) := by
  subst hf hg
  ext a
  -- `(f ≫ g) x` is `g (f x)` by definition, so the left side is the stalk map of `f ≫ g` at `x`.
  refine ((f ≫ g).stalkAlgHom_rfl_apply k x a).trans
    (congr($(stalkMap_comp f g x) a).trans ((CommRingCat.comp_apply _ _ a).trans ?_))
  simp

/-- The pullback of germs is bijective when the stalk map is an isomorphism, for instance for an
open immersion. -/
theorem stalkAlgHom_bijective (f : X ⟶ Y) [f.IsOver (Spec (.of k))] {x : X} {y : Y}
    (h : f x = y) [IsIso (f.stalkMap x)] : Function.Bijective (f.stalkAlgHom k h) := by
  subst h
  rw [show ⇑(f.stalkAlgHom k rfl) = f.stalkMap x from funext (f.stalkAlgHom_rfl_apply k x)]
  exact ConcreteCategory.bijective_of_isIso (f.stalkMap x)

end StalkAlgHom

end AlgebraicGeometry.Scheme.Hom

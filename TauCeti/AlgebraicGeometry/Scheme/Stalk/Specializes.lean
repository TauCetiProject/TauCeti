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
  primes of `𝒪_{X,y}` of two generizations of `y` are ordered as the generizations are, with
  converse `TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_le`.
* `AlgebraicGeometry.Scheme.Hom.comap_stalkMap_comap_stalkSpecializes_maximalIdeal`: under the
  stalk map of a morphism `f`, the prime of a generization `x` pulls back to that of `f x`.
* `AlgebraicGeometry.Scheme.Hom.ker_stalkMap_eq_comap_maximalIdeal`: for a morphism `f` from an
  integral scheme `X`, the kernel of the stalk map at `x` is the prime of the image of the generic
  point of `X`.
* `TauCeti.AlgebraicGeometry.Scheme.comap_stalkSpecializes_maximalIdeal_fromSpecStalk`: the prime
  of the image in `X` of a point `q` of `Spec 𝒪_{X,x}` is `q` itself.
* `TauCeti.AlgebraicGeometry.Scheme.exists_specializes_and_comap_stalkSpecializes_maximalIdeal_eq`:
  every prime ideal `P` of `𝒪_{X,x}` arises from a generization `η ⤳ x` of codimension `P.height`.
* `TauCeti.AlgebraicGeometry.Scheme.residueFieldAlgEquivOfSpecializes`: over a base ring `k`,
  the residue field of that prime is `κ(x)` as a `k`-algebra, restricting the general
  `Ideal.residueFieldAlgEquivOfIsLocalization` along `isLocalization_stalkSpecializes`.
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
* `TauCeti.AlgebraicGeometry.Scheme.exists_eq_div_of_isUnit`: on an integral scheme, a rational
  function which is a unit of the local ring at `x` is, at a specialization `y` of `x`, a fraction
  of germs which are units at `x`.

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

/-- If `x` specializes to `x'` and `x'` to `y`, then the prime of `𝒪_{X,y}` of `x` lies in that of
`x'`. The converse is `specializes_of_comap_stalkSpecializes_maximalIdeal_le`. -/
theorem comap_stalkSpecializes_maximalIdeal_le {x' : X} (h : x ⤳ x') (h' : x' ⤳ y) :
    (maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes (h.trans h')).hom ≤
      (maximalIdeal (X.presheaf.stalk x')).comap (X.presheaf.stalkSpecializes h').hom := by
  rw [← TopCat.Presheaf.stalkSpecializes_comp X.presheaf h h', CommRingCat.hom_comp,
    ← Ideal.comap_comap]
  exact Ideal.comap_mono (le_maximalIdeal (Ideal.comap_ne_top _ (maximalIdeal.isMaximal _).ne_top))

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
  have hqx : X.fromSpecStalk x q ⤳ x :=
    _root_.AlgebraicGeometry.Scheme.range_fromSpecStalk.subset ⟨q, rfl⟩
  exact ⟨_, X.coheight_fromSpecStalk x q, hqx,
    comap_stalkSpecializes_maximalIdeal_fromSpecStalk q hqx⟩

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

/-- A rational function which is a unit `u` of the local ring at a generization `x` of `y` is a
fraction of germs at `y` which are units at `x`. -/
theorem exists_eq_div_of_isUnit [IsIntegral X] (h : x ⤳ y) {P : Ideal (X.presheaf.stalk y)}
    (hP : (IsLocalRing.maximalIdeal (X.presheaf.stalk x)).comap
      (X.presheaf.stalkSpecializes h).hom = P)
    {f : X.functionField} {u : X.presheaf.stalk x} (hu : IsUnit u)
    (huf : algebraMap _ X.functionField u = f) :
    ∃ a b : X.presheaf.stalk y, a ∉ P ∧ b ∉ P ∧
      f = algebraMap _ X.functionField a / algebraMap _ _ b := by
  subst hP
  let := (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := isLocalization_stalkSpecializes h
  obtain ⟨a, b, hab⟩ := IsLocalization.exists_mk'_eq ((IsLocalRing.maximalIdeal
    (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom).primeCompl u
  have hbP := Ideal.mem_primeCompl_iff.mp b.property
  have hb := IsLocalRing.notMem_maximalIdeal.mp hbP
  have hmul : u * (X.presheaf.stalkSpecializes h).hom b = (X.presheaf.stalkSpecializes h).hom a :=
    (congrArg (· * _) hab.symm).trans (IsLocalization.mk'_spec _ a b)
  refine ⟨a, b, IsLocalRing.notMem_maximalIdeal.mpr (hmul ▸ hu.mul hb), hbP, ?_⟩
  have hb0 : algebraMap (X.presheaf.stalk y) X.functionField b ≠ 0 := by
    rw [← algebraMap_stalkSpecializes h]
    exact (hb.map (algebraMap _ X.functionField)).ne_zero
  rw [eq_div_iff hb0, ← huf, ← algebraMap_stalkSpecializes h, ← map_mul, hmul,
    algebraMap_stalkSpecializes]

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

/-- For a morphism `f : X ⟶ Y` and a specialization `x ⤳ x'`, the prime of `𝒪_{Y,f x'}` of `f x` is
the preimage of the prime of `𝒪_{X,x'}` of `x`. -/
theorem comap_stalkMap_comap_stalkSpecializes_maximalIdeal {X Y : Scheme.{u}} (f : X ⟶ Y)
    {x x' : X} (h : x ⤳ x') :
    ((maximalIdeal (X.presheaf.stalk x)).comap (X.presheaf.stalkSpecializes h).hom).comap
        (f.stalkMap x').hom =
      (maximalIdeal (Y.presheaf.stalk (f x))).comap
        (Y.presheaf.stalkSpecializes (h.map f.continuous)).hom := by
  rw [Ideal.comap_comap, ← CommRingCat.hom_comp, ← f.stalkSpecializes_stalkMap x x' h,
    CommRingCat.hom_comp, ← Ideal.comap_comap, maximalIdeal_comap]

/-- For a morphism `f : X ⟶ Y` from an irreducible scheme, the image in the function field of `X` of
the pullback of a germ `a` at `f x` is the pullback of the specialization of `a` to the image of the
generic point of `X`. -/
theorem algebraMap_stalkMap {X Y : Scheme.{u}} [IrreducibleSpace X] (f : X ⟶ Y) (x : X)
    (a : Y.presheaf.stalk (f x)) :
    algebraMap _ X.functionField (f.stalkMap x a) = f.stalkMap (genericPoint X)
      (Y.presheaf.stalkSpecializes ((genericPoint_specializes x).map f.continuous) a) := by
  rw [RingHom.algebraMap_toAlgebra]
  exact (f.stalkSpecializes_stalkMap_apply _ _ (genericPoint_specializes x) a).symm

/-- For a morphism `f : X ⟶ Y` from an integral scheme, a germ at `f x` pulls back to zero exactly
when it is not a unit at the image of the generic point of `X`. -/
theorem ker_stalkMap_eq_comap_maximalIdeal {X Y : Scheme.{u}} [IsIntegral X] (f : X ⟶ Y) (x : X) :
    RingHom.ker (f.stalkMap x).hom =
      (maximalIdeal (Y.presheaf.stalk (f (genericPoint X)))).comap
        (Y.presheaf.stalkSpecializes ((genericPoint_specializes x).map f.continuous)).hom := by
  ext a
  rw [RingHom.mem_ker, Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff,
    ← isUnit_map_iff (f.stalkMap (genericPoint X)).hom, ← f.algebraMap_stalkMap x a,
    isUnit_iff_ne_zero (G₀ := X.functionField), not_not,
    map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective _ X.functionField)]

end AlgebraicGeometry.Scheme.Hom

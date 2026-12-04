/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.LocalRing.Basic
public import Mathlib.RingTheory.Valuation.ValuationSubring
public import TauCeti.Algebra.Category.Ring.PlaceSpace

import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Localization.Pi
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.RingTheory.LocalRing.Localization
import TauCeti.RingTheory.TestRing
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Local-ring points of the space of residue places

For a ring homomorphism `α : D →+* P`, a functor `Z : CommRingCat.{u} ⥤ Type v`, and a lift
`z : Z.obj (prodValuationRing α)` agreeing with `ξ : Z.obj (CommRingCat.of P)` over the product
of residue fields `∏ κ(q)`, every point of the space of places `placeSpace Z α z` with values in
a local ring `R` factors through a single residue place `(q, O')` via a local ring homomorphism
`φ : O' →+* R` (assuming all residue fields of `P` are algebraically closed and `Z(U) → Z(L)` is
injective for every valuation subring `U` of an algebraically closed field `L`). Moreover, the same
factorization holds
after restricting `φ` to any valuation subring `O ≤ O'` of `κ(q)` containing the image of `D`.

## Main results

* `TauCeti.ResiduePlace.exists_isLocalHom_eq_projHom_comp`: a local-ring point of
  `placeSpace Z α z` factors through a single residue place `(q, O')` via a local homomorphism
  `φ : O' →+* R`, simultaneously for every valuation subring `O ≤ O'` over `D`.

## Provenance

Mathematically follows the local-ring factorization of points of the space of places in proper
base change: P. Scholze, *Étale cohomology of diamonds*, Lemma 19.4, after R. Huber (1993).

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean` (`placeSpace_mk_eq_projHom_comp`,
`exists_isLocalHom_eq_projHom_comp`). Generalized to arbitrary universes `u, v` and unbundled
from `IsProperOver`/`ValuativeLift` to the exact injectivity and compatibility hypotheses.
-/

public section

noncomputable section

open CategoryTheory

universe u v

namespace TauCeti.ResiduePlace

private lemma coe_inclusion {K : Type u} [Field K] {R S : ValuationSubring K} (h : R ≤ S) (a : R) :
    ((R.inclusion S h a : S) : K) = (a : K) :=
  Subring.coe_inclusion h a

private lemma restrict_eq_comp_inclusion {K L : Type u} [Field K] [Field L]
    (l : K →+* L) (U : ValuationSubring L) (O : ValuationSubring K) (h_le : O ≤ U.comap l) :
    l.restrict O U h_le =
      (l.restrict (U.comap l) U (fun _ h ↦ h)).comp (O.inclusion (U.comap l) h_le) := by
  ext a
  rw [RingHom.comp_apply, RingHom.coe_restrict_apply l O U h_le,
    RingHom.coe_restrict_apply l (U.comap l) U (fun _ h ↦ h), coe_inclusion]

variable {D P : Type u} [CommRing D] [CommRing P]

private lemma piAlgebraMap_apply {α : D →+* P} (t : P) :
    (RingHom.pi fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField) t =
      fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField t :=
  funext fun j ↦ RingHom.pi_apply _ t j

private theorem compat_of_valuationSubring {Z : CommRingCat.{u} ⥤ Type v} {α : D →+* P}
    {z : Z.obj (prodValuationRing α)} {ξ : Z.obj (CommRingCat.of P)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {L : Type u} [Field L] (U : ValuationSubring L)
    {q : PrimeSpectrum P} {l : CommRingCat.of q.asIdeal.ResidueField ⟶ CommRingCat.of L}
    {g : prodValuationRing α ⟶ CommRingCat.of U}
    {H : CommRingCat.of (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) ⟶ CommRingCat.of L}
    (hg : g ≫ CommRingCat.ofHom U.subtype = toFieldProd α ≫ H)
    (hH : CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField) ≫ H =
      CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l) :
    Z.map (CommRingCat.ofHom U.subtype) (Z.map g z) =
        Z.map (CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l) ξ ∧
      ∀ t : P, (g.hom (numerator α t) : L) =
        l.hom (algebraMap P q.asIdeal.ResidueField t) * (g.hom (denominator α t) : L) := by
  refine ⟨?_, fun t ↦ ?_⟩
  · calc
      Z.map (CommRingCat.ofHom U.subtype) (Z.map g z)
        = Z.map (g ≫ CommRingCat.ofHom U.subtype) z := by simp only [Functor.map_comp_apply]
      _ = Z.map (toFieldProd α ≫ H) z := by rw [hg]
      _ = Z.map H (Z.map (toFieldProd α) z) := by simp only [Functor.map_comp_apply]
      _ = Z.map H (Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
            algebraMap P j.prime.asIdeal.ResidueField)) ξ) := by rw [hmap]
      _ = Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
            algebraMap P j.prime.asIdeal.ResidueField) ≫ H) ξ := by
            simp only [Functor.map_comp_apply]
      _ = Z.map (CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l) ξ := by rw [hH]
  · have h_eq (r : prodValuationRing α) : (g.hom r : L) = H.hom ((toFieldProd α).hom r) := by
      have h := ConcreteCategory.congr_hom hg r
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply] at h
      exact h
    have h_l : H.hom (fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField t) =
        l.hom (algebraMap P q.asIdeal.ResidueField t) := by
      have h := ConcreteCategory.congr_hom hH t
      rw [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply,
        CommRingCat.ofHom_apply, piAlgebraMap_apply] at h
      exact h
    have h_num : (toFieldProd α).hom (numerator α t) =
        (fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField t) *
          (toFieldProd α).hom (denominator α t) := by
      ext j
      rw [Pi.mul_apply, toFieldProd_apply, toFieldProd_apply]
      exact j.valuationSubring.coe_numerator _
    calc
      (g.hom (numerator α t) : L)
        = H.hom ((toFieldProd α).hom (numerator α t)) := h_eq (numerator α t)
      _ = H.hom ((fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField t) *
            (toFieldProd α).hom (denominator α t)) := by rw [h_num]
      _ = l.hom (algebraMap P q.asIdeal.ResidueField t) * (g.hom (denominator α t) : L) := by
            rw [map_mul, h_l, ← h_eq (denominator α t)]

private theorem mk_eq_projHom_comp_of_valuationSubring {Z : CommRingCat.{u} ⥤ Type v} {α : D →+* P}
    {z : Z.obj (prodValuationRing α)} {ξ : Z.obj (CommRingCat.of P)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {L : Type u} [Field L] (U : ValuationSubring L)
    (hZ : Function.Injective (Z.map (CommRingCat.ofHom U.subtype)))
    (f₀ : prodValuationRing α ⟶ CommRingCat.of U)
    {G : CommRingCat.of (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) ⟶ CommRingCat.of L}
    (hG : toFieldProd α ≫ G = f₀ ≫ CommRingCat.ofHom U.subtype)
    {q : PrimeSpectrum P} {l : CommRingCat.of q.asIdeal.ResidueField ⟶ CommRingCat.of L}
    (hl : CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l =
      CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField) ≫ G)
    (O : ValuationSubring q.asIdeal.ResidueField)
    (hO : ∀ d : D, algebraMap P q.asIdeal.ResidueField (α d) ∈ O)
    (h_le : O ≤ U.comap l.hom) :
    Quotient.mk (placeSpaceSetoid Z α z (CommRingCat.of U)) f₀ =
      Quotient.mk (placeSpaceSetoid Z α z (CommRingCat.of U))
        (projHom ⟨q, O, hO⟩ ≫ CommRingCat.ofHom (l.hom.restrict O U h_le)) := by
  let f' : prodValuationRing α ⟶ CommRingCat.of U :=
    projHom ⟨q, O, hO⟩ ≫ CommRingCat.ofHom (l.hom.restrict O U h_le)
  obtain ⟨h_pt₀, h_val₀⟩ := compat_of_valuationSubring hmap U hG.symm hl.symm
  obtain ⟨h_pt', h_val'⟩ := compat_of_valuationSubring hmap U (q := q) (l := l) (g := f')
    (H := CommRingCat.ofHom (Pi.evalRingHom
      (fun j : ResiduePlace α ↦ j.prime.asIdeal.ResidueField) ⟨q, O, hO⟩) ≫ l)
    (by
      ext r
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_comp,
        CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
        RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply,
        ValuationSubring.subtype_apply, RingHom.coe_restrict_apply l.hom O U h_le,
        Pi.evalRingHom_apply, Pi.evalRingHom_apply, toFieldProd_apply])
    (by
      ext t
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
        CommRingCat.hom_ofHom, CommRingCat.hom_ofHom, RingHom.comp_apply, RingHom.comp_apply,
        RingHom.comp_apply, piAlgebraMap_apply, Pi.evalRingHom_apply])
  apply Quotient.sound
  refine (placeSpaceSetoid_r Z α z f₀ f').mpr ⟨hZ (h_pt₀.trans h_pt'.symm), fun t ↦ ?_⟩
  apply Subtype.ext
  have h0 := h_val₀ t
  have h1 := h_val' t
  push_cast
  linear_combination
    (f'.hom (denominator α t) : L) * h0 - (f₀.hom (denominator α t) : L) * h1

private theorem exists_valuationSubring_factor {α : D →+* P}
    [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField]
    {R : Type u} [CommRing R] [IsLocalRing R] (f : prodValuationRing α ⟶ CommRingCat.of R) :
    ∃ (L : Type u) (_ : Field L) (_ : IsAlgClosed L) (U : ValuationSubring L)
      (f₀ : prodValuationRing α ⟶ CommRingCat.of U) (ψ : CommRingCat.of U ⟶ CommRingCat.of R)
      (G : CommRingCat.of (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) ⟶ CommRingCat.of L),
      f₀ ≫ ψ = f ∧ IsLocalHom ψ.hom ∧ toFieldProd α ≫ G = f₀ ≫ CommRingCat.ofHom U.subtype := by
  let _ (j : ResiduePlace α) : IsTestRing j.valuationSubring := ValuationSubring.isTestRing _
  let _ : IsTestRing (∀ j : ResiduePlace α, j.valuationSubring) := IsTestRing.pi
  let 𝔭 := (IsLocalRing.maximalIdeal R).comap f.hom
  let B := Localization.AtPrime 𝔭
  let L := FractionRing B
  let U : ValuationSubring L := (ValuationRing.valuation B L).valuationSubring
  let e : B ≃+* U := ValuationRing.equivInteger B L
  let f₀ : prodValuationRing α ⟶ CommRingCat.of U :=
    CommRingCat.ofHom (e.toRingHom.comp (algebraMap (∀ j : ResiduePlace α, j.valuationSubring) B))
  let ψB : B →+* R :=
    IsLocalization.lift (M := 𝔭.primeCompl) fun s ↦ IsLocalRing.notMem_maximalIdeal.mp s.property
  let ψ : CommRingCat.of U ⟶ CommRingCat.of R := CommRingCat.ofHom (ψB.comp e.symm.toRingHom)
  have : IsLocalHom ψB := IsLocalization.AtPrime.isLocalHom_lift (S := B) 𝔭 _ le_rfl
  let M : Submonoid (∀ j : ResiduePlace α, j.valuationSubring) :=
    Submonoid.pi Set.univ fun j ↦ nonZeroDivisors j.valuationSubring
  have hM : ∀ m : M, IsUnit ((U.subtype.comp f₀.hom) m) := fun m ↦ by
    have hm_nzd : m.val ∈ nonZeroDivisors (∀ j : ResiduePlace α, j.valuationSubring) :=
      Pi.mem_nonZeroDivisors_iff.mpr fun j ↦ m.property j trivial
    have hm_B : algebraMap (∀ j : ResiduePlace α, j.valuationSubring) B m.val ∈ nonZeroDivisors B :=
      IsLocalization.nonZeroDivisors_le_comap (M := 𝔭.primeCompl) (S := B) hm_nzd
    have h_eq : (U.subtype.comp f₀.hom) m =
        algebraMap B L (algebraMap (∀ j : ResiduePlace α, j.valuationSubring) B m.val) := by
      simp only [RingHom.comp_apply, ValuationSubring.coe_subtype, f₀, e,
        CommRingCat.hom_ofHom, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
      exact ValuationRing.coe_equivInteger_apply B L _
    rw [h_eq]
    exact IsLocalization.map_units L (⟨_, hm_B⟩ : nonZeroDivisors B)
  refine ⟨L, inferInstance, inferInstance, U, f₀, ψ,
    CommRingCat.ofHom (IsLocalization.lift (S := ∀ j :
      ResiduePlace α, j.prime.asIdeal.ResidueField) (M := M) (g := U.subtype.comp f₀.hom) hM),
    by ext r; simp [f₀, ψ, ψB],
    by
      have : IsLocalHom e.symm.toRingHom := isLocalHom_toRingHom e.symm
      exact RingHom.isLocalHom_comp ψB e.symm.toRingHom, by
      ext r
      have h_alg : (toFieldProd α).hom r =
          algebraMap (∀ j : ResiduePlace α, j.valuationSubring)
            (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) r := by
        ext j
        rw [toFieldProd_apply]
        exact (ValuationSubring.algebraMap_apply j.valuationSubring (r j)).symm
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, h_alg,
        IsLocalization.lift_eq]⟩

/-- A point of `placeSpace Z α z` with values in a local ring `R` factors through a single residue
place `j = (q, O')` via a local ring homomorphism `φ : O' →+* R`, simultaneously for every
valuation subring `O ≤ O'` of `κ(q)` containing `α(D)`. -/
theorem exists_isLocalHom_eq_projHom_comp {Z : CommRingCat.{u} ⥤ Type v} {α : D →+* P}
    {z : Z.obj (prodValuationRing α)} {ξ : Z.obj (CommRingCat.of P)}
    [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField]
    (hZ : ∀ {L : Type u} [Field L] [IsAlgClosed L] (U : ValuationSubring L),
      Function.Injective (Z.map (CommRingCat.ofHom U.subtype)))
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {R : Type u} [CommRing R] [IsLocalRing R]
    (x : (placeSpace Z α z).obj (CommRingCat.of R)) :
    ∃ (j : ResiduePlace α) (φ : j.valuationSubring →+* R),
      IsLocalHom φ ∧
      ∀ (O : ValuationSubring j.prime.asIdeal.ResidueField)
        (hO : ∀ d : D, algebraMap P j.prime.asIdeal.ResidueField (α d) ∈ O)
        (h_le : O ≤ j.valuationSubring),
        x = Quotient.mk (placeSpaceSetoid Z α z (CommRingCat.of R))
          (projHom ⟨j.prime, O, hO⟩ ≫
            CommRingCat.ofHom (φ.comp (O.inclusion j.valuationSubring h_le))) := by
  induction x using Quotient.inductionOn with
  | h f =>
    obtain ⟨L, _, _, U, f₀, ψ, G, hψ_comp, hψ_local, hG⟩ := exists_valuationSubring_factor f
    let φP : P →+* L :=
      G.hom.comp (RingHom.pi fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField)
    let q : PrimeSpectrum P := ⟨RingHom.ker φP, RingHom.ker_isPrime φP⟩
    let _ : q.asIdeal.IsPrime := q.isPrime
    have hq_unit : q.asIdeal.primeCompl ≤ Submonoid.comap φP (IsUnit.submonoid L) := fun t ht ↦
      isUnit_iff_ne_zero.mpr (RingHom.mem_ker.not.mp (Ideal.mem_primeCompl_iff.mp ht))
    let l : CommRingCat.of q.asIdeal.ResidueField ⟶ CommRingCat.of L :=
      CommRingCat.ofHom (Ideal.ResidueField.lift q.asIdeal φP (fun _ h ↦ h) hq_unit)
    have hl : CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l =
        CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
          algebraMap P j.prime.asIdeal.ResidueField) ≫ G := by
      ext t
      rw [CommRingCat.hom_comp, CommRingCat.hom_comp, CommRingCat.hom_ofHom, CommRingCat.hom_ofHom,
        CommRingCat.hom_ofHom, RingHom.comp_apply, RingHom.comp_apply,
        Ideal.ResidueField.lift_algebraMap q.asIdeal φP (fun _ h ↦ h) hq_unit t,
        RingHom.comp_apply]
    have h_finite (d : D) : algebraMap P q.asIdeal.ResidueField (α d) ∈ U.comap l.hom := by
      let r : prodValuationRing α := fun j ↦ ⟨algebraMap P j.prime.asIdeal.ResidueField (α d),
        j.base_mem d⟩
      have h1 : l.hom (algebraMap P q.asIdeal.ResidueField (α d)) =
          G.hom ((toFieldProd α).hom r) := by
        have hl_d := ConcreteCategory.congr_hom hl (α d)
        rw [CommRingCat.comp_apply, CommRingCat.comp_apply,
          CommRingCat.ofHom_apply (algebraMap P q.asIdeal.ResidueField),
          CommRingCat.ofHom_apply (RingHom.pi fun j : ResiduePlace α ↦
            algebraMap P j.prime.asIdeal.ResidueField), piAlgebraMap_apply] at hl_d
        exact hl_d.trans (congrArg G.hom (funext fun j ↦ (toFieldProd_apply α r j).symm))
      have h2 : G.hom ((toFieldProd α).hom r) = (f₀.hom r : L) := by
        have h := ConcreteCategory.congr_hom hG r
        rwa [CommRingCat.comp_apply, CommRingCat.comp_apply, CommRingCat.ofHom_apply] at h
      rw [ValuationSubring.mem_comap, h1, h2]; exact (f₀.hom r).property
    have : IsLocalHom ψ.hom := hψ_local
    have : IsLocalHom (l.hom.restrict (U.comap l.hom) U (fun _ h ↦ h)) :=
      ValuationSubring.isLocalHom_restrict U l.hom rfl
    refine ⟨⟨q, U.comap l.hom, h_finite⟩,
      ψ.hom.comp (l.hom.restrict (U.comap l.hom) U (fun _ h ↦ h)),
      RingHom.isLocalHom_comp _ _, fun O hO h_le ↦ ?_⟩
    have hpush := congrArg ((placeSpace Z α z).map ψ)
      (mk_eq_projHom_comp_of_valuationSubring hmap U (hZ U) f₀ hG hl O hO h_le)
    have hcomp : CommRingCat.ofHom (l.hom.restrict O U h_le) ≫ ψ =
        CommRingCat.ofHom ((ψ.hom.comp (l.hom.restrict (U.comap l.hom) U (fun _ h ↦ h))).comp
          (O.inclusion (U.comap l.hom) h_le)) := by
      rw [restrict_eq_comp_inclusion l.hom U O h_le]; ext a
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
    simpa [hψ_comp, Category.assoc, hcomp] using hpush

end TauCeti.ResiduePlace

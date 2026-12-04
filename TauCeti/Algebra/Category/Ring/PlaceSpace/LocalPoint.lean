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
import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Tactic.LinearCombination
import TauCeti.RingTheory.TestRing

/-!
# Local-ring points of the space of residue places

For a ring homomorphism `α : D →+* P`, a functor `Z : CommRingCat.{u} ⥤ Type v`, and a lift
`z : Z.obj (prodValuationRing α)` agreeing with `ξ : Z.obj (CommRingCat.of P)` over the product
of residue fields `∏ κ(q)`, every point of the space of places `placeSpace Z α z` with values in
a local ring `R` factors through a single residue place `(q, O')` via a local ring homomorphism
`φ : O' →+* R` (assuming all residue fields of `P` are algebraically closed and `Z(U) → Z(L)` is
injective for every valuation subring `U` of a field `L`). Moreover, the same factorization holds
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

variable {D P : Type u} [CommRing D] [CommRing P]

private theorem isLocalHom_localization_atPrime_lift {A R : Type u} [CommRing A] [CommRing R]
    [IsLocalRing R] (f : A →+* R) :
    IsLocalHom (IsLocalization.lift
      (S := Localization.AtPrime ((IsLocalRing.maximalIdeal R).comap f))
      (M := ((IsLocalRing.maximalIdeal R).comap f).primeCompl) (g := f)
      fun s ↦ IsLocalRing.notMem_maximalIdeal.mp s.property) := by
  let 𝔭 := (IsLocalRing.maximalIdeal R).comap f
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq 𝔭.primeCompl a
  have hnr : r ∈ 𝔭.primeCompl := IsLocalRing.notMem_maximalIdeal.mpr
    (isUnit_of_mul_isUnit_left (by rwa [IsLocalization.lift_mk'] at ha))
  refine isUnit_iff_exists_inv.mpr ⟨IsLocalization.mk' (Localization.AtPrime 𝔭) s.val ⟨r, hnr⟩, ?_⟩
  rw [← IsLocalization.mk'_mul, mul_comm]
  exact IsLocalization.mk'_self' (Localization.AtPrime 𝔭)

private theorem isLocalHom_comp_restrict_comap {K L R : Type u} [Field K] [Field L] [CommRing R]
    (l : K →+* L) (U : ValuationSubring L) {ψ : U →+* R} (hψ : IsLocalHom ψ) :
    IsLocalHom (ψ.comp (l.restrict (U.comap l) U fun _ h ↦ h)) := by
  refine ⟨fun a ha ↦ ?_⟩
  obtain ⟨u, hu⟩ := isUnit_iff_exists_inv.mp (hψ.map_nonunit _ ha)
  have h1 : l (a : K) * (u : L) = 1 := congrArg Subtype.val hu
  have hla_ne : l (a : K) ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, zero_mul] at h1)
  have hinv : (a : K)⁻¹ ∈ U.comap l := by
    have hu_eq : (u : L) = (l (a : K))⁻¹ :=
      mul_left_cancel₀ hla_ne (h1.trans (mul_inv_cancel₀ hla_ne).symm)
    rw [ValuationSubring.mem_comap, map_inv₀, ← hu_eq]
    exact u.property
  exact isUnit_iff_exists_inv.mpr ⟨⟨(a : K)⁻¹, hinv⟩,
    Subtype.ext (mul_inv_cancel₀ fun h0 ↦ hla_ne (by rw [h0, map_zero]))⟩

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
  have h_compat {g : prodValuationRing α ⟶ CommRingCat.of U}
      {H : CommRingCat.of (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) ⟶
        CommRingCat.of L}
      (hg : g ≫ CommRingCat.ofHom U.subtype = toFieldProd α ≫ H)
      (hH : CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
          algebraMap P j.prime.asIdeal.ResidueField) ≫ H =
        CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l) :
      Z.map (CommRingCat.ofHom U.subtype) (Z.map g z) =
          Z.map (CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l) ξ ∧
        ∀ t : P, (g.hom (numerator α t) : L) =
          l.hom (algebraMap P q.asIdeal.ResidueField t) * (g.hom (denominator α t) : L) := by
    refine ⟨?_, fun t ↦ ?_⟩
    · rw [← Functor.map_comp_apply, hg, Functor.map_comp_apply, hmap,
        ← Functor.map_comp_apply, hH]
    · have h_eq (r : prodValuationRing α) : (g.hom r : L) = H.hom ((toFieldProd α).hom r) :=
        ConcreteCategory.congr_hom hg r
      have h_l : H.hom (fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField t) =
          l.hom (algebraMap P q.asIdeal.ResidueField t) := ConcreteCategory.congr_hom hH t
      have h_num : (toFieldProd α).hom (numerator α t) =
          (fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField t) *
            (toFieldProd α).hom (denominator α t) := by
        ext j
        rw [Pi.mul_apply, toFieldProd_apply, toFieldProd_apply]
        exact j.valuationSubring.coe_numerator _
      rw [h_eq, h_eq, h_num, map_mul, h_l]
  obtain ⟨h_pt₀, h_val₀⟩ := h_compat hG.symm hl.symm
  obtain ⟨h_pt', h_val'⟩ := h_compat (g := f')
    (H := CommRingCat.ofHom (Pi.evalRingHom
      (fun j : ResiduePlace α ↦ j.prime.asIdeal.ResidueField) ⟨q, O, hO⟩) ≫ l)
    (by
      ext r
      simp only [f', CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp,
        Function.comp_apply, Pi.evalRingHom_apply, projHom]
      rw [toFieldProd_apply]
      rfl)
    (by
      ext t
      simp [Pi.evalRingHom_apply])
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
    ∃ (L : Type u) (_ : Field L) (U : ValuationSubring L)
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
  have hψB_local : IsLocalHom ψB := isLocalHom_localization_atPrime_lift f.hom
  let M : Submonoid (∀ j : ResiduePlace α, j.valuationSubring) :=
    Submonoid.pi Set.univ fun j ↦ nonZeroDivisors j.valuationSubring
  have hM : ∀ m : M, IsUnit ((U.subtype.comp f₀.hom) m) := fun m ↦
    isUnit_iff_ne_zero.mpr fun h0 ↦ by
      have h0' :
          algebraMap B L (algebraMap (∀ j : ResiduePlace α, j.valuationSubring) B m.val) = 0 := by
        simpa [f₀, e, ValuationRing.coe_equivInteger_apply] using h0
      obtain ⟨t, ht⟩ := (IsLocalization.map_eq_zero_iff 𝔭.primeCompl B m.val).mp
        (IsFractionRing.injective B L (h0'.trans (map_zero _).symm))
      have ht0 : t.val = 0 := funext fun j ↦
        (mem_nonZeroDivisors_iff_right.mp (m.property j trivial)) (t.val j) (congrFun ht j)
      exact t.property (by rw [ht0]; exact 𝔭.zero_mem)
  refine ⟨L, inferInstance, U, f₀, ψ, CommRingCat.ofHom (IsLocalization.lift (S := ∀ j :
      ResiduePlace α, j.prime.asIdeal.ResidueField) (M := M) (g := U.subtype.comp f₀.hom) hM),
    by ext r; simp [f₀, ψ, ψB],
    ⟨fun a ha ↦ by simpa using (hψB_local.map_nonunit (e.symm a) ha).map e.toRingHom⟩, by
      ext r
      have h_alg : (toFieldProd α).hom r =
          algebraMap (∀ j : ResiduePlace α, j.valuationSubring)
            (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) r := by
        ext j
        rw [toFieldProd_apply]
        rfl
      simp [h_alg]⟩

/-- A point of `placeSpace Z α z` with values in a local ring `R` factors through a single residue
place `j = (q, O')` via a local ring homomorphism `φ : O' →+* R`, simultaneously for every
valuation subring `O ≤ O'` of `κ(q)` containing `α(D)`. -/
theorem exists_isLocalHom_eq_projHom_comp {Z : CommRingCat.{u} ⥤ Type v} {α : D →+* P}
    {z : Z.obj (prodValuationRing α)} {ξ : Z.obj (CommRingCat.of P)}
    [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField]
    (hZ : ∀ {L : Type u} [Field L] (U : ValuationSubring L),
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
    obtain ⟨L, _, U, f₀, ψ, G, hψ_comp, hψ_local, hG⟩ := exists_valuationSubring_factor f
    let φP : P →+* L :=
      G.hom.comp (RingHom.pi fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField)
    let q : PrimeSpectrum P := ⟨RingHom.ker φP, RingHom.ker_isPrime φP⟩
    let _ : q.asIdeal.IsPrime := q.isPrime
    have hq_unit : q.asIdeal.primeCompl ≤ Submonoid.comap φP (IsUnit.submonoid L) :=
      fun _ ht ↦ isUnit_iff_ne_zero.mpr ht
    let l : CommRingCat.of q.asIdeal.ResidueField ⟶ CommRingCat.of L :=
      CommRingCat.ofHom (Ideal.ResidueField.lift q.asIdeal φP (fun _ h ↦ h) hq_unit)
    have hl : CommRingCat.ofHom (algebraMap P q.asIdeal.ResidueField) ≫ l =
        CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
          algebraMap P j.prime.asIdeal.ResidueField) ≫ G := by
      ext t; exact Ideal.ResidueField.lift_algebraMap q.asIdeal φP (fun _ h ↦ h) hq_unit t
    have h_finite (d : D) : algebraMap P q.asIdeal.ResidueField (α d) ∈ U.comap l.hom := by
      let r : prodValuationRing α := fun j ↦ ⟨algebraMap P j.prime.asIdeal.ResidueField (α d),
        j.base_mem d⟩
      have hr : (toFieldProd α).hom r =
          fun j : ResiduePlace α ↦ algebraMap P j.prime.asIdeal.ResidueField (α d) := by
        ext j
        rw [toFieldProd_apply]
      have h1 : l.hom (algebraMap P q.asIdeal.ResidueField (α d)) =
          G.hom ((toFieldProd α).hom r) := by
        rw [hr]
        exact Ideal.ResidueField.lift_algebraMap q.asIdeal φP (fun _ h ↦ h) hq_unit (α d)
      have h2 : G.hom ((toFieldProd α).hom r) = (f₀.hom r : L) := ConcreteCategory.congr_hom hG r
      rw [ValuationSubring.mem_comap, h1, h2]; exact (f₀.hom r).property
    refine ⟨⟨q, U.comap l.hom, h_finite⟩,
      ψ.hom.comp (l.hom.restrict (U.comap l.hom) U (fun _ h ↦ h)),
      isLocalHom_comp_restrict_comap l.hom U hψ_local, fun O hO h_le ↦ ?_⟩
    have hpush := congrArg ((placeSpace Z α z).map ψ)
      (mk_eq_projHom_comp_of_valuationSubring hmap U (hZ U) f₀ hG hl O hO h_le)
    have hcomp : CommRingCat.ofHom (l.hom.restrict O U h_le) ≫ ψ =
        CommRingCat.ofHom ((ψ.hom.comp (l.hom.restrict (U.comap l.hom) U (fun _ h ↦ h))).comp
          (O.inclusion (U.comap l.hom) h_le)) := by
      ext a
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.coe_comp, Function.comp_apply]
      congr 1
    simpa [hψ_comp, Category.assoc, hcomp] using hpush

end TauCeti.ResiduePlace

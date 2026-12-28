/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PlaceSpace.LocalPoint
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Proper
public import TauCeti.RingTheory.Valuation.Composite.Basic
public import TauCeti.RingTheory.VonNeumannRegular
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.CategoryTheory.Yoneda
import TauCeti.RingTheory.Spectrum.Prime.Point

/-!
# Properness of the space of places

Let `Z` be a separated functor on commutative rings over `E`, for instance one proper over `E`
(`CategoryTheory.Functor.IsProperOver`), let `ξ ∈ Z(P)` have structure map `α : E →+* P`, and let
`z` be a point of `Z` over the product `prodValuationRing α` of the valuation rings of all residue
places of `α` that agrees with `ξ` over the product of the residue fields. If all residue fields of
`P` are algebraically closed, the space of places `placeSpace Z α z` is proper over `E` through
`placeSpaceMap Z α z`.

If `Z` is proper over `E`, such `P`, `ξ` and `z` exist with `placeSpaceMap Z α z` surjective on
points over algebraically closed fields: `P` is the product of the algebraic closures of the residue
fields of the ring `T` of a universal valuative point `a ∈ Z(T)`, `ξ` is the image of `a`, and at
each residue place the point `z` comes from `a` by the valuative criterion.

## Main results

* `TauCeti.ResiduePlace.structureMap_mem_placeGraph`: a point of the space of places gives `α e`
  the value that its structure map gives `e`.
* `TauCeti.ResiduePlace.isProperOver_placeSpace`: the space of places of a separated functor is
  proper over `E`.
* `TauCeti.ResiduePlace.map_mem_range_placeSpaceMap`: every image of `ξ` in `Z(L)`, for a field
  `L`, is an image of a point of the space of places.
* `TauCeti.ResiduePlace.placeSpaceMap_app_surjective`: `placeSpaceMap Z α z` is surjective on
  `L`-points when every point of `Z(L)` is an image of `ξ`.
* `TauCeti.ResiduePlace.exists_placeSpaceMap_app_surjective`: a functor proper over `E` has such
  `P`, `ξ`, `z`, with `P` absolutely flat and `placeSpaceMap` surjective on geometric points.

## Provenance

Mathematically follows the properness of the Riemann–Zariski space of places in proper base
change: P. Scholze, *Étale cohomology of diamonds*, Lemma 19.4, after R. Huber (1993).

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean` (`baseRingMap_mem_placeGraph`,
`isProperOver_placeSpace`) and file `src/Lib/Cohomology/Etale/ProperFunctors.lean`
(`surjective_placeSpaceMap_of_valuative_cover` and the construction in
`exists_valuativeLift_hasCohomDenseImage`), stated for `Z` with values in any universe containing
`u` and unbundled from `ValuativeLift` to the hypotheses it uses.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe u w

namespace TauCeti.ResiduePlace

variable {P : Type u} [CommRing P]

variable {Z : CommRingCat.{u} ⥤ Type (max u w)} {E : CommRingCat.{u}}
  {s : Z ⟶ uliftCoyoneda.{w}.obj (op E)}

/-- The space of places, read in a larger universe, maps the class of `f` to that of `f ≫ k`. -/
private theorem placeSpace_comp_uliftFunctor_map_up_mk {α : E →+* P}
    {z : Z.obj (prodValuationRing α)} {C C' : CommRingCat.{u}} (k : C ⟶ C')
    (f : prodValuationRing α ⟶ C) :
    (placeSpace Z α z ⋙ uliftFunctor.{w}).map k (ULift.up (Quotient.mk _ f)) =
      ULift.up (Quotient.mk _ (f ≫ k)) :=
  rfl

/-- If `z` agrees with `ξ` over the product of the residue fields, a point `⟦f⟧` of the space of
places of `z`, with `α` the structure map of `ξ`, gives `α e` the value that the structure map of
`Z.map f z` gives `e`. -/
theorem structureMap_mem_placeGraph {ξ : Z.obj (CommRingCat.of P)} {α : E →+* P}
    (hα : (s.app _ ξ).down.hom = α) {z : Z.obj (prodValuationRing α)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {C : CommRingCat.{u}} (f : prodValuationRing α ⟶ C) (e : E) :
    (α e, (s.app C (Z.map f z)).down.hom e) ∈
      placeGraph Z α z (Quotient.mk (placeSpaceSetoid Z α z C) f) := by
  subst hα
  have h_struct := congrArg (fun y ↦ (s.app _ y).down.hom e) hmap
  simp only [uliftCoyoneda_naturality_down, CommRingCat.hom_comp, RingHom.comp_apply] at h_struct
  have h_mem (j : ResiduePlace (s.app _ ξ).down.hom) :
      algebraMap P j.prime.asIdeal.ResidueField ((s.app _ ξ).down.hom e) ∈ j.valuationSubring :=
    j.base_mem e
  have h_eq : (fun j : ResiduePlace (s.app _ ξ).down.hom ↦
      (⟨_, h_mem j⟩ : j.valuationSubring)) = (s.app _ z).down.hom e := by
    funext j
    refine Subtype.ext ?_
    have := congrFun h_struct j
    rw [toFieldProd_apply] at this
    exact this.symm
  rw [uliftCoyoneda_naturality_down, CommRingCat.hom_comp, RingHom.comp_apply, ← h_eq,
    mem_placeGraph_mk_iff]
  exact (ValuationSubring.mem_fractionGraph_iff _ _).1 <|
    ValuationSubring.mem_fractionGraph_of_forall_mem
    (fun j : ResiduePlace (s.app _ ξ).down.hom ↦ j.valuationSubring) f.hom h_mem

/-- Let `Z` be separated over `E`, for instance proper over `E`, and let `z` be a point of `Z` over
the product of the valuation rings of all residue places of the structure map of `ξ ∈ Z(P)` that
agrees with `ξ` over the product of the residue fields. If all residue fields of `P` are
algebraically closed, the space of places of `z` is proper over `E`: properness of the space of
places does not need properness of `Z`. -/
theorem isProperOver_placeSpace (hZ : Z.IsSeparated (𝟭 CommRingCat.{u}))
    {ξ : Z.obj (CommRingCat.of P)} [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField]
    {α : E →+* P}
    (hα : (s.app _ ξ).down.hom = α) {z : Z.obj (prodValuationRing α)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ) :
    (placeSpace Z α z ⋙ uliftFunctor.{w}).IsProperOver (placeSpaceMap Z α z ≫ s) := by
  refine ⟨Functor.isSeparated_iff.2 ?_, prodValuationRing α,
    ULift.up (Quotient.mk _ (𝟙 _)), fun K _ _ O x hx ↦ ?_⟩
  · -- two classes agree iff the points agree and all ratios agree
    rintro C ⟨x⟩ ⟨y⟩
    induction x using Quotient.inductionOn with | h f => ?_
    induction y using Quotient.inductionOn with | h g => ?_
    obtain ⟨I, hI⟩ := Functor.isSeparated_iff.1 hZ (Z.map f z) (Z.map g z)
    let r (t : P) : C := f.hom (numerator α t) * g.hom (denominator α t) -
      g.hom (numerator α t) * f.hom (denominator α t)
    refine ⟨I ⊔ (⨆ t : P, Ideal.span ({r t} : Set C)), fun C' k ↦ ?_⟩
    rw [placeSpace_comp_uliftFunctor_map_up_mk, placeSpace_comp_uliftFunctor_map_up_mk]
    refine ULift.up_inj.trans ?_
    rw [Quotient.eq, placeSpaceSetoid_r, Functor.map_comp_apply, Functor.map_comp_apply]
    simp only [Functor.id_map] at hI
    rw [hI k, sup_le_iff, iSup_le_iff]
    simp [r, sub_eq_zero]
  -- valuative criterion: `x` factors through a place `j` by a local map `φ`, and the composite of
  -- `j` with the pullback of `O` along `φ` gives the lift
  have hinj {L : Type u} [Field L] [IsAlgClosed L] (U : ValuationSubring L) :
      Function.Injective (Z.map (CommRingCat.ofHom U.subtype)) :=
    hZ.map_injective_of_injective _ Subtype.val_injective
  obtain ⟨x⟩ := x
  obtain ⟨j, φ, hφ, hx_eq⟩ := exists_isLocalHom_eq_projHom_comp hinj hmap x
  let O' := j.valuationSubring.comapResidue (O.comap (IsLocalRing.ResidueField.lift φ))
  have h_value (e : E) : (s.app _ ((placeSpaceMap Z α z).app _ (ULift.up x))).down.hom e =
      φ ⟨_, j.base_mem e⟩ := by
    have h_graph : (α e, φ ⟨_, j.base_mem e⟩) ∈ placeGraph Z α z x := by
      rw [hx_eq j.valuationSubring j.base_mem le_rfl, mem_placeGraph_mk_iff]
      exact (ValuationSubring.mem_fractionGraph_iff _ _).1
        (ValuationSubring.mem_fractionGraph_comp_evalRingHom
          (fun j : ResiduePlace α ↦ j.valuationSubring) (F := fun j ↦ j.prime.asIdeal.ResidueField)
          j (φ.comp (j.valuationSubring.inclusion j.valuationSubring le_rfl)) (j.base_mem e))
    induction x using Quotient.inductionOn with
    | h f =>
      rw [placeSpaceMap_app_mk]
      exact placeGraph_unique Z α z (structureMap_mem_placeGraph hα hmap f e) h_graph
  have h_finite (e : E) :
      algebraMap P j.prime.asIdeal.ResidueField (α e) ∈ O' := by
    refine ValuationSubring.mem_comapResidue_iff.2 ⟨j.base_mem e, ?_⟩
    rw [ValuationSubring.mem_comap, IsLocalRing.ResidueField.lift_residue_apply, ← h_value]
    exact hx e
  have h_le : O' ≤ j.valuationSubring := ValuationSubring.comapResidue_le
  refine ⟨projHom ⟨j.prime, O', h_finite⟩ ≫ CommRingCat.ofHom
    ((φ.comp (O'.inclusion j.valuationSubring h_le)).codRestrict O fun a ↦ ?_), ?_⟩
  · obtain ⟨_, ha⟩ := ValuationSubring.mem_comapResidue_iff.1 a.property
    rw [ValuationSubring.mem_comap, IsLocalRing.ResidueField.lift_residue_apply] at ha
    exact ha
  · -- the map to `O` followed by the inclusion of `O` is `φ` on `O'`
    rw [hx_eq O' h_finite h_le, placeSpace_comp_uliftFunctor_map_up_mk, Category.id_comp]
    rfl

/-- If `z` agrees with `ξ` over the product of the residue fields, then every image of `ξ` in
`Z(L)`, for a field `L`, is an image of a point of the space of places of `z`. -/
theorem map_mem_range_placeSpaceMap {ξ : Z.obj (CommRingCat.of P)} {α : E →+* P}
    {z : Z.obj (prodValuationRing α)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {L : Type u} [Field L] (g : CommRingCat.of P ⟶ CommRingCat.of L) :
    Z.map g ξ ∈ Set.range ((placeSpaceMap Z α z).app (CommRingCat.of L)) := by
  -- the image of `ξ` under `g` is that of the class of the place at the kernel of `g` with the
  -- trivial valuation ring
  obtain ⟨p, m, hm⟩ := RingHom.exists_comp_algebraMap_residueField_eq g.hom
  let j : ResiduePlace α := ⟨p, ⊤, fun _ ↦ trivial⟩
  let π : CommRingCat.of (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) ⟶
      CommRingCat.of L := CommRingCat.ofHom (m.comp (Pi.evalRingHom _ j))
  refine ⟨ULift.up (Quotient.mk _ (toFieldProd _ ≫ π)), ?_⟩
  rw [placeSpaceMap_app_mk, Functor.map_comp_apply, hmap, ← Functor.map_comp_apply]
  refine congrArg (fun f ↦ Z.map f ξ) ?_
  ext t
  -- both sides are `m` applied to the residue of `t` at `p`, unfolding `CommRingCat` composition,
  -- `RingHom.pi` and `Pi.evalRingHom` at `j`
  exact RingHom.congr_fun hm t

/-- If `z` agrees with `ξ` over the product of the residue fields and every point of `Z(L)` is the
image of `ξ` under some `g : P ⟶ L`, then the space of places of `z` maps onto `Z(L)`. -/
theorem placeSpaceMap_app_surjective {ξ : Z.obj (CommRingCat.of P)} {α : E →+* P}
    {z : Z.obj (prodValuationRing α)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {L : Type u} [Field L] (h : ∀ y : Z.obj (CommRingCat.of L), ∃ g, Z.map g ξ = y) :
    Function.Surjective ((placeSpaceMap Z α z).app (CommRingCat.of L)) := fun y ↦ by
  obtain ⟨g, rfl⟩ := h y
  exact map_mem_range_placeSpaceMap hmap g

/-- Let `Z` be proper over `E`. There are a von Neumann regular ring `P`
(`TauCeti.IsVonNeumannRegularRing`) whose residue fields are algebraically closed, a point
`ξ ∈ Z(P)` and a point `z`
of `Z` over the product of the valuation rings of the residue places of the structure map of `ξ`,
agreeing with `ξ` over the product of the residue fields, such that the space of places of `z`
maps onto `Z(L)` for every algebraically closed field `L`. -/
theorem exists_placeSpaceMap_app_surjective (hZ : Z.IsProperOver s) :
    ∃ (P : Type u) (_ : CommRing P) (_ : ∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField)
      (ξ : Z.obj (CommRingCat.of P)) (z : Z.obj (prodValuationRing (s.app _ ξ).down.hom)),
      IsVonNeumannRegularRing P ∧
      Z.map (toFieldProd _) z =
        Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace (s.app _ ξ).down.hom ↦
          algebraMap P j.prime.asIdeal.ResidueField)) ξ ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L],
        Function.Surjective ((placeSpaceMap Z _ z).app (CommRingCat.of L)) := by
  -- `P` is the product of the algebraic closures of the residue fields of the ring `T` of a
  -- universal valuative point `a`, and `ξ` is the image of `a`
  obtain ⟨T, a, ha⟩ := hZ.exists_universal_valuative_lift
  let P := ∀ q : PrimeSpectrum T, AlgebraicClosure q.asIdeal.ResidueField
  let ι : T ⟶ CommRingCat.of P := CommRingCat.ofHom (RingHom.pi fun q ↦
    (algebraMap q.asIdeal.ResidueField (AlgebraicClosure q.asIdeal.ResidueField)).comp
      (algebraMap T q.asIdeal.ResidueField))
  let ξ : Z.obj (CommRingCat.of P) := Z.map ι a
  let pr : CommRingCat.of P ⟶ CommRingCat.of (∀ j : ResiduePlace (s.app _ ξ).down.hom,
      j.prime.asIdeal.ResidueField) :=
    CommRingCat.ofHom (RingHom.pi fun j ↦ algebraMap P j.prime.asIdeal.ResidueField)
  -- at each place `j` the point `ξ` comes from `a` through the valuation ring of `j`
  have h_lift (j : ResiduePlace (s.app _ ξ).down.hom) :
      ∃ u : T ⟶ CommRingCat.of j.valuationSubring,
        Z.map (u ≫ CommRingCat.ofHom j.valuationSubring.subtype) a =
          Z.map (ι ≫ CommRingCat.ofHom (algebraMap P j.prime.asIdeal.ResidueField)) a := by
    refine ha _ _ _ fun e ↦ ?_
    have hξ : (s.app _ ξ).down.hom e = ι ((s.app _ a).down.hom e) :=
      congrArg (fun φ ↦ φ.hom e) (uliftCoyoneda_naturality_down s ι a)
    refine (congrArg (fun φ ↦ φ.hom e ∈ j.valuationSubring)
      (uliftCoyoneda_naturality_down s (ι ≫ CommRingCat.ofHom (algebraMap P _)) a)).mpr ?_
    -- `(f ≫ g).hom x` is `g.hom (f.hom x)` by definition (`CommRingCat.hom_comp`)
    exact (congrArg (fun t ↦ algebraMap P _ t ∈ j.valuationSubring) hξ).mp (j.base_mem e)
  choose u hu using h_lift
  let z : Z.obj (prodValuationRing (s.app _ ξ).down.hom) :=
    Z.map (CommRingCat.ofHom (RingHom.pi fun j ↦ (u j).hom)) a
  have hmap : Z.map (toFieldProd _) z = Z.map pr ξ := by
    refine hZ.isSeparated.eq_of_forall_map_eq (fun j ↦ CommRingCat.ofHom (Pi.evalRingHom _ j))
      (eq_bot_iff.2 fun r hr ↦ Ideal.mem_bot.2 (funext fun j ↦
        RingHom.mem_ker.1 (Ideal.mem_iInf.1 hr j))) fun j ↦ ?_
    -- `pr` followed by evaluation at `j` is the map to the residue field of `j`
    have hpr : pr ≫ CommRingCat.ofHom (Pi.evalRingHom _ j) =
        CommRingCat.ofHom (algebraMap P j.prime.asIdeal.ResidueField) := rfl
    simp only [z, ξ, ← Functor.map_comp_apply]
    refine (congrArg (fun f ↦ Z.map f a) ?_).trans ((hu j).trans ?_)
    · ext r
      exact toFieldProd_apply _ _ _
    · rw [← hpr, Category.assoc]
  refine ⟨P, inferInstance, fun _ ↦ inferInstance, ξ, z,
    ⟨fun t ↦ ⟨fun q ↦ (t q)⁻¹, funext fun q ↦ by
      rw [Pi.mul_apply, Pi.mul_apply, mul_comm (t q)]
      exact inv_mul_mul_self _⟩⟩, hmap, ?_⟩
  -- a point `y` over `L` comes from `a` by some `v : T ⟶ L`, which extends to `P`
  intro L _ _
  refine placeSpaceMap_app_surjective hmap fun y ↦ ?_
  obtain ⟨v, rfl⟩ := ha L ⊤ y fun _ ↦ trivial
  obtain ⟨g, hg⟩ := RingHom.exists_comp_pi_algebraMap_residueField_eq
    (K := fun q ↦ AlgebraicClosure q.asIdeal.ResidueField)
    ((⊤ : ValuationSubring L).subtype.comp v.hom)
  refine ⟨CommRingCat.ofHom g, ?_⟩
  simp only [ξ, ← Functor.map_comp_apply]
  -- `hg` is the equation of the underlying ring maps of `ι ≫ ofHom g` and `v ≫ ofHom ⊤.subtype`
  exact congrArg (fun f ↦ Z.map f a) (CommRingCat.hom_ext hg)

end TauCeti.ResiduePlace

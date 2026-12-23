/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PlaceSpace.LocalPoint
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Proper
public import TauCeti.RingTheory.Valuation.Composite.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
import TauCeti.RingTheory.TestRing

/-!
# Properness of the space of places

Let `Z` be a functor on commutative rings proper over `E` (`CategoryTheory.Functor.IsProperOver`),
let `ξ ∈ Z(P)` have structure map `α : E →+* P`, and let `z` be a point of `Z` over the product
`prodValuationRing α` of the valuation rings of all residue places of `α` that agrees with `ξ`
over the product of the residue fields. If all residue fields of `P` are algebraically closed,
the space of places `placeSpace Z α z` is proper over `E` through `placeSpaceMap Z α z`.

Such `P`, `ξ` and `z` exist with `placeSpaceMap Z α z` surjective on points over algebraically
closed fields: `P` is the product of the algebraic closures of the residue fields of the ring `T`
of a universal valuative point `a ∈ Z(T)`, `ξ` is the image of `a`, and at each residue place the
point `z` comes from `a` by the valuative criterion.

## Main results

* `TauCeti.ResiduePlace.mem_placeGraph_structureMap`: a point of the space of places gives `α e`
  the value that its structure map gives `e`.
* `TauCeti.ResiduePlace.isProperOver_placeSpace`: the space of places is proper over `E`.
* `TauCeti.ResiduePlace.surjective_placeSpaceMap`: `placeSpaceMap Z α z` is surjective on
  `L`-points when every point of `Z(L)` is an image of `ξ`.
* `TauCeti.ResiduePlace.exists_surjective_placeSpaceMap`: a functor proper over `E` has such
  `P`, `ξ`, `z`, with `P` absolutely flat and `placeSpaceMap` surjective on geometric points.

## Provenance

Mathematically follows the properness of the Riemann–Zariski space of places in proper base
change: P. Scholze, *Étale cohomology of diamonds*, Lemma 19.4, after R. Huber (1993).

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean` (`baseRingMap_mem_placeGraph`,
`isProperOver_placeSpace`, `exists_algebraMap_residueField_comp_eq`) and file
`src/Lib/Cohomology/Etale/ProperFunctors.lean` (`surjective_placeSpaceMap_of_valuative_cover`,
`exists_comp_algClosureResidueProd_eq`, and the construction in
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

/-- If `z` agrees with `ξ` over the product of the residue fields, a point `⟦f⟧` of the space of
places of `z`, with `α` the structure map of `ξ`, gives `α e` the value that the structure map of
`Z.map f z` gives `e`. -/
theorem mem_placeGraph_structureMap {ξ : Z.obj (CommRingCat.of P)} {α : E →+* P}
    (hα : (s.app _ ξ).down.hom = α) {z : Z.obj (prodValuationRing α)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {C : CommRingCat.{u}} (f : prodValuationRing α ⟶ C) (e : E) :
    (α e, (s.app C (Z.map f z)).down.hom e) ∈
      placeGraph Z α z (Quotient.mk (placeSpaceSetoid Z α z C) f) := by
  subst hα
  have h₁ : (s.app _ (Z.map (toFieldProd _) z)).down.hom e =
      (toFieldProd _).hom ((s.app _ z).down.hom e) := by
    rw [NatTrans.naturality_apply]
    rfl
  have h₂ : (s.app _ (Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace
      (s.app _ ξ).down.hom ↦ algebraMap P j.prime.asIdeal.ResidueField)) ξ)).down.hom e =
      RingHom.pi (fun j : ResiduePlace (s.app _ ξ).down.hom ↦
        algebraMap P j.prime.asIdeal.ResidueField) ((s.app _ ξ).down.hom e) := by
    rw [NatTrans.naturality_apply]
    rfl
  have h_struct := h₁.symm.trans ((congrArg (fun y ↦ (s.app _ y).down.hom e) hmap).trans h₂)
  have hs : (s.app C (Z.map f z)).down.hom e = f ((s.app _ z).down.hom e) := by
    rw [NatTrans.naturality_apply]
    rfl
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
  rw [hs, ← h_eq, mem_placeGraph_mk_iff]
  exact (ValuationSubring.mem_fractionGraph_iff _ _).1 <|
    ValuationSubring.mem_fractionGraph_of_forall_mem
    (fun j : ResiduePlace (s.app _ ξ).down.hom ↦ j.valuationSubring) f.hom h_mem

/-- Let `Z` be proper over `E` and let `z` be a point of `Z` over the product of the valuation
rings of all residue places of the structure map of `ξ ∈ Z(P)` that agrees with `ξ` over the
product of the residue fields. If all residue fields of `P` are algebraically closed, the space of
places of `z` is proper over `E`. -/
theorem isProperOver_placeSpace (hZ : Z.IsProperOver s) {ξ : Z.obj (CommRingCat.of P)}
    [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField] {α : E →+* P}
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
    obtain ⟨I, hI⟩ := Functor.isSeparated_iff.1 hZ.isSeparated (Z.map f z) (Z.map g z)
    let r (t : P) : C := f.hom (numerator α t) * g.hom (denominator α t) -
      g.hom (numerator α t) * f.hom (denominator α t)
    refine ⟨I ⊔ (⨆ t : P, Ideal.span ({r t} : Set C)), fun C' k ↦ ?_⟩
    change ULift.up (Quotient.mk _ (f ≫ k)) = ULift.up (Quotient.mk _ (g ≫ k)) ↔ _
    rw [ULift.up_inj, Quotient.eq, placeSpaceSetoid_r, Functor.map_comp_apply,
      Functor.map_comp_apply]
    simp only [Functor.id_map] at hI
    rw [hI k, sup_le_iff, iSup_le_iff]
    simp [r, sub_eq_zero]
  -- valuative criterion: `x` factors through a place `j` by a local map `φ`, and the composite of
  -- `j` with the pullback of `O` along `φ` gives the lift
  have hinj {L : Type u} [Field L] [IsAlgClosed L] (U : ValuationSubring L) :
      Function.Injective (Z.map (CommRingCat.ofHom U.subtype)) :=
    hZ.isSeparated.map_injective_of_injective _ Subtype.val_injective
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
      exact placeGraph_unique Z α z (mem_placeGraph_structureMap hα hmap f e) h_graph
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
  · rw [hx_eq O' h_finite h_le]
    rfl

/-- A ring homomorphism to a field factors through the residue field at its kernel. -/
private theorem exists_comp_algebraMap_residueField_eq {R F : Type u} [CommRing R] [Field F]
    (g : R →+* F) : ∃ (q : PrimeSpectrum R) (l : q.asIdeal.ResidueField →+* F),
      l.comp (algebraMap R q.asIdeal.ResidueField) = g := by
  have := RingHom.ker_isPrime g
  have h₂ : (RingHom.ker g).primeCompl ≤ (IsUnit.submonoid F).comap g := fun t ht ↦
    IsUnit.mk0 (g t) fun h ↦ ht (RingHom.mem_ker.2 h)
  exact ⟨⟨RingHom.ker g, this⟩, Ideal.ResidueField.lift _ g le_rfl h₂,
    RingHom.ext (Ideal.ResidueField.lift_algebraMap _ g le_rfl h₂)⟩

/-- A ring homomorphism from `T` to an algebraically closed field extends to the product of the
algebraic closures of the residue fields of `T`. -/
private theorem exists_comp_pi_algebraClosure_eq {T L : Type u} [CommRing T] [Field L]
    [IsAlgClosed L] (v : T →+* L) :
    ∃ g : (∀ q : PrimeSpectrum T, AlgebraicClosure q.asIdeal.ResidueField) →+* L,
      g.comp (RingHom.pi fun q ↦ (algebraMap q.asIdeal.ResidueField
        (AlgebraicClosure q.asIdeal.ResidueField)).comp (algebraMap T q.asIdeal.ResidueField)) =
        v := by
  obtain ⟨q₀, l₀, hl₀⟩ := exists_comp_algebraMap_residueField_eq v
  let := l₀.toAlgebra
  let k : AlgebraicClosure q₀.asIdeal.ResidueField →ₐ[q₀.asIdeal.ResidueField] L :=
    IsAlgClosed.lift
  refine ⟨k.toRingHom.comp (Pi.evalRingHom _ q₀), RingHom.ext fun t ↦ ?_⟩
  exact (k.commutes _).trans (RingHom.congr_fun hl₀ t)

/-- Points of a separated functor over a product of rings are determined by their projections. -/
private theorem eq_of_forall_map_evalRingHom_eq (hZ : Z.IsSeparated (𝟭 CommRingCat.{u}))
    {ι : Type u} {K : ι → Type u} [∀ i, CommRing (K i)] {x y : Z.obj (CommRingCat.of (∀ i, K i))}
    (h : ∀ i, Z.map (CommRingCat.ofHom (Pi.evalRingHom K i)) x =
      Z.map (CommRingCat.ofHom (Pi.evalRingHom K i)) y) : x = y := by
  obtain ⟨J, hJ⟩ := Functor.isSeparated_iff.1 hZ x y
  simp only [Functor.id_map] at hJ
  simpa using (hJ (𝟙 _)).2 fun r hr ↦ funext fun i ↦ (hJ _).1 (h i) hr

/-- If `z` agrees with `ξ` over the product of the residue fields and every point of `Z(L)` is the
image of `ξ` under some `g : P ⟶ L`, then the space of places of `z` maps onto `Z(L)`: the image
of `ξ` under `g` is that of the class of the place at the kernel of `g` with the trivial valuation
ring. -/
theorem surjective_placeSpaceMap {ξ : Z.obj (CommRingCat.of P)} {α : E →+* P}
    {z : Z.obj (prodValuationRing α)}
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    {L : Type u} [Field L] (h : ∀ y : Z.obj (CommRingCat.of L), ∃ g, Z.map g ξ = y) :
    Function.Surjective ((placeSpaceMap Z α z).app (CommRingCat.of L)) := by
  intro y
  obtain ⟨g, rfl⟩ := h y
  obtain ⟨p, m, hm⟩ := exists_comp_algebraMap_residueField_eq g.hom
  let j : ResiduePlace α := ⟨p, ⊤, fun _ ↦ trivial⟩
  let π : CommRingCat.of (∀ j : ResiduePlace α, j.prime.asIdeal.ResidueField) ⟶
      CommRingCat.of L := CommRingCat.ofHom (m.comp (Pi.evalRingHom _ j))
  refine ⟨ULift.up (Quotient.mk _ (toFieldProd _ ≫ π)), ?_⟩
  rw [placeSpaceMap_app_mk, Functor.map_comp_apply, hmap, ← Functor.map_comp_apply]
  refine congrArg (fun f ↦ Z.map f ξ) ?_
  ext t
  exact RingHom.congr_fun hm t

/-- Let `Z` be proper over `E`. There are a ring `P` whose residue fields are algebraically closed
and in which every `t` satisfies `y * t * t = t` for some `y`, a point `ξ ∈ Z(P)` and a point `z`
of `Z` over the product of the valuation rings of the residue places of the structure map of `ξ`,
agreeing with `ξ` over the product of the residue fields, such that the space of places of `z`
maps onto `Z(L)` for every algebraically closed field `L`. For `P` one takes the product of the
algebraic closures of the residue fields of the ring `T` of a universal valuative point `a`, and
`ξ` is the image of `a`. -/
theorem exists_surjective_placeSpaceMap (hZ : Z.IsProperOver s) :
    ∃ (P : Type u) (_ : CommRing P) (_ : ∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField)
      (ξ : Z.obj (CommRingCat.of P)) (z : Z.obj (prodValuationRing (s.app _ ξ).down.hom)),
      (∀ t : P, ∃ y, y * t * t = t) ∧
      Z.map (toFieldProd _) z =
        Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace (s.app _ ξ).down.hom ↦
          algebraMap P j.prime.asIdeal.ResidueField)) ξ ∧
      ∀ (L : Type u) [Field L] [IsAlgClosed L],
        Function.Surjective ((placeSpaceMap Z _ z).app (CommRingCat.of L)) := by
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
      congrArg (fun x ↦ x.down.hom e) (NatTrans.naturality_apply s ι a)
    rw [NatTrans.naturality_apply s (ι ≫ CommRingCat.ofHom (algebraMap P _)) a]
    exact (congrArg (fun t ↦ algebraMap P _ t ∈ j.valuationSubring) hξ).mp (j.base_mem e)
  choose u hu using h_lift
  let z : Z.obj (prodValuationRing (s.app _ ξ).down.hom) :=
    Z.map (CommRingCat.ofHom (RingHom.pi fun j ↦ (u j).hom)) a
  have hmap : Z.map (toFieldProd _) z = Z.map pr ξ := by
    refine eq_of_forall_map_evalRingHom_eq hZ.isSeparated fun j ↦ ?_
    change Z.map _ (Z.map (toFieldProd _) (Z.map (CommRingCat.ofHom (RingHom.pi fun j ↦
      (u j).hom)) a)) = Z.map _ (Z.map pr (Z.map ι a))
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← Functor.map_comp_apply,
      ← Functor.map_comp_apply]
    refine (congrArg (fun f ↦ Z.map f a) ?_).trans
      ((hu j).trans (congrArg (fun f ↦ Z.map f a) rfl))
    ext r
    exact toFieldProd_apply _ _ _
  refine ⟨P, inferInstance, fun _ ↦ inferInstance, ξ, z,
    fun t ↦ ⟨fun q ↦ (t q)⁻¹, funext fun q ↦ ?_⟩, hmap, ?_⟩
  · change (t q)⁻¹ * t q * t q = t q
    by_cases h : t q = 0 <;> simp [h]
  -- a point `y` over `L` comes from `a` by some `v : T ⟶ L`, which extends to `P`
  intro L _ _
  refine surjective_placeSpaceMap hmap fun y ↦ ?_
  obtain ⟨v, rfl⟩ := ha L ⊤ y fun _ ↦ trivial
  obtain ⟨g, hg⟩ := exists_comp_pi_algebraClosure_eq ((⊤ : ValuationSubring L).subtype.comp v.hom)
  refine ⟨CommRingCat.ofHom g, ?_⟩
  change Z.map _ (Z.map ι a) = _
  rw [← Functor.map_comp_apply]
  exact congrArg (fun f ↦ Z.map f a) (CommRingCat.hom_ext hg)

end TauCeti.ResiduePlace

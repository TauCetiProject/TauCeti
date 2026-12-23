/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.Ring.PlaceSpace.LocalPoint
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.Separated
public import TauCeti.CategoryTheory.Abelian.FunctorCohomology.LocallyConstantClass
public import TauCeti.CategoryTheory.Subfunctor.Representable
public import TauCeti.CategoryTheory.Subfunctor.ULift
public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed.Splitting
public import TauCeti.RingTheory.TestRing

import Mathlib.Algebra.Category.Ring.Instances
import Mathlib.RingTheory.LocalProperties.Basic
import TauCeti.RingTheory.Valuation.Ideal.Map

/-!
# Places finite on a subring of a residue field, and their values

Let `α : D →+* P`, `Z` a functor on commutative rings and `z ∈ Z(prodValuationRing α)`, and let
`q` be a prime of `P`. For an ideal `J` of `D` and a subring `B` of `κ(q)`,
`placesFiniteOn Z α z q J B` is the subfunctor of the space of places `placeSpace Z α z` of the
places that kill `q` and the elements `α d` with `d ∈ J`, and take a finite value at some
preimage in `P` of each element of `B`. Such a place `x` with values in `C` gives a ring map
`B / J B → C` sending the class of the residue of `t` to the value of `x` at `t`; this is the
value map `valueMap Z α z q J B` to the functor corepresented by `B / J B`, for `B` absolutely
integrally closed and containing the image of `D`.

When `P` is absolutely flat with algebraically closed residue fields, `q` is maximal, `z` agrees
with a point `ξ ∈ Z(P)` over the product of the residue fields, `Z` is separated and `B` is a
valuation ring of `κ(q)`, the value map is bijective at every ring. A point in a local ring killing
`q` comes from a single place `(q, V)` (`exists_valuationSubring_eq_finiteValueSubring`), and
points are separated by the localizations at maximal ideals (`placeSpace_ext`). If moreover `D` is
absolutely integrally closed, of any two elements one divides the other and `J` is prime, then
`B / J B` is a test ring (`isTestRing_quotient_extendedIdeal`). The places finite on `B` are cut
out of the space of places by an affine condition: killing the numerators and inverting the
denominators of a fixed set of elements (`relativelyRepresentable_placesFiniteOn`). So the places
finite on a valuation ring `B` have the cohomology of the functor corepresented by the test ring
`B / J B`: the locally constant functions on its spectrum in degree `0`, and nothing in positive
degrees.

## Main definitions and results

* `TauCeti.ResiduePlace.exists_valuationSubring_eq_finiteValueSubring`: a point in a local ring
  killing the maximal ideal `q` is finite exactly on a valuation ring `V` of `κ(q)` and comes from
  the place `(q, O)` for every valuation ring `O ⊆ V` over `D`.
* `TauCeti.ResiduePlace.placesFiniteOn`, `placesFiniteOn_antitone`, `placesFiniteOn_sup`: the
  places finite on `B`, antitone in `B`, and finite on `B₁ ⊔ B₂` exactly when finite on both.
* `TauCeti.ResiduePlace.relativelyRepresentable_killingPlaces`,
  `relativelyRepresentable_placesFiniteOn`: the inclusions of the places killing an ideal and of
  the places finite on `B` into the space of places are affine.
* `TauCeti.ResiduePlace.residueValue`, `valueMap`, `valueMap_app_mk`: the value map.
* `TauCeti.ResiduePlace.placeSpace_ext`: points of the space of places of a separated functor
  are determined in the localizations at maximal ideals.
* `TauCeti.ResiduePlace.bijective_valueMap`: the value map is bijective when `B` is a valuation
  ring.
* `TauCeti.ResiduePlace.isTestRing_quotient_extendedIdeal`: `B / J B` is a test ring.
* `TauCeti.ResiduePlace.isAcyclicOver_uliftValueMap`: the value map of the places finite on a
  valuation ring `B` is acyclic.

## Provenance

Mathematically follows the reduction of proper base change to spaces of places: P. Scholze,
*Étale cohomology of diamonds*, Theorem 19.2 and Lemma 19.4, after R. Huber (1993).

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`cf8d57980d503952316f62ee86a46790e7d60e8c`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/Cohomology/ProperBaseChange/PlaceSpace.lean` (`le_of_mem_killingPlaces`,
`exists_valuationSubring_eq_finiteValueSubring`, `mem_fractionGraph_projHom`,
`placesFiniteOn`) and file `src/Lib/Cohomology/ProperBaseChange/Theorem.lean` (`residueValue`,
`valueMap`, `baseRingMap_valueMap_mk`, `placesFiniteOn_eq_inf_of_isSplitting`, and the
bijectivity and radicality steps of `isAcyclicOver_of_mem_or_inv_mem`). Here "kills `J`" is read
off the graph of the place instead of its structure map, which removes `Z`'s map to the base, and
separation uses the localizations at maximal ideals directly.
-/

public section

noncomputable section

open CategoryTheory Opposite

universe t w u v

namespace TauCeti.ResiduePlace

variable {D P : Type u} [CommRing D] [CommRing P] {Z : CommRingCat.{u} ⥤ Type v} {α : D →+* P}
  {z : Z.obj (prodValuationRing α)}

/-- If `P` is absolutely flat and a point `x` of the space of places over a nontrivial ring kills
an ideal `q` and a prime ideal `q'` of `P`, then `q ≤ q'`. -/
theorem le_of_mem_killingPlaces (h_flat : ∀ t : P, ∃ y, y * t * t = t) {q q' : Ideal P}
    (hq' : q'.IsPrime) {C : CommRingCat.{u}} [Nontrivial C] {x : (placeSpace Z α z).obj C}
    (hq : x ∈ (killingPlaces Z α z q).obj C) (h_kill : x ∈ (killingPlaces Z α z q').obj C) :
    q ≤ q' := by
  -- for `t ∈ q` with `y * t * t = t`, either `t ∈ q'` or `1 - y * t ∈ q'`; in the second case `x`
  -- kills `y * t` and `1 - y * t`, so it gives `1` the value `0`
  intro t ht
  obtain ⟨y, hy⟩ := h_flat t
  have h_prod : (1 - y * t) * t ∈ q' := by simp [sub_mul, hy]
  refine (hq'.mem_or_mem h_prod).resolve_left fun hmem ↦ ?_
  have h_one : ((1 : P), (0 : C)) ∈ placeGraph Z α z x := by
    simpa using add_mem ((mem_killingPlaces_obj_iff Z α z).1 hq _ (q.mul_mem_left y ht))
      ((mem_killingPlaces_obj_iff Z α z).1 h_kill _ hmem)
  exact one_ne_zero (placeGraph_unique Z α z (one_mem _) h_one)

/-- The class of `projHom j ≫ φ` gives an element `t` with residue in the valuation ring of `j` the
value `φ t`. -/
theorem mem_placeGraph_projHom (j : ResiduePlace α) {C : CommRingCat.{u}}
    (φ : CommRingCat.of j.valuationSubring ⟶ C) {t : P}
    (ht : algebraMap P j.prime.asIdeal.ResidueField t ∈ j.valuationSubring) :
    (t, φ ⟨_, ht⟩) ∈ placeGraph Z α z (Quotient.mk (placeSpaceSetoid Z α z C) (projHom j ≫ φ)) := by
  rw [mem_placeGraph_mk_iff]
  exact (ValuationSubring.mem_fractionGraph_iff _ _).1
    (ValuationSubring.mem_fractionGraph_comp_evalRingHom
      (fun j : ResiduePlace α ↦ j.valuationSubring) (F := fun j ↦ j.prime.asIdeal.ResidueField)
      j φ.hom ht)

section LocalPoint

variable {ξ : Z.obj (CommRingCat.of P)} [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField]

/-- Let `q` be a maximal ideal of the absolutely flat ring `P` and `x` a point of the space of
places in a local ring `R` that kills `q`. There are a valuation ring `V` of `κ(q)` over `D` and a
local map `φ : V → R` such that `V` is the subring of `κ(q)` on which `x` is finite, and `x` is the
class of `prodValuationRing α → O ⊆ V → R` for every valuation ring `O ⊆ V` over `D`. -/
theorem exists_valuationSubring_eq_finiteValueSubring
    (hZ : ∀ {L : Type u} [Field L] [IsAlgClosed L] (U : ValuationSubring L),
      Function.Injective (Z.map (CommRingCat.ofHom U.subtype)))
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    (h_flat : ∀ t : P, ∃ y, y * t * t = t) (q : Ideal P) [hq_max : q.IsMaximal]
    {R : Type u} [CommRing R] [IsLocalRing R] {x : (placeSpace Z α z).obj (CommRingCat.of R)}
    (hq : x ∈ (killingPlaces Z α z q).obj _) :
    ∃ (V : ValuationSubring q.ResidueField)
      (_ : ∀ d : D, algebraMap P q.ResidueField (α d) ∈ V) (φ : V →+* R),
      finiteValueSubring Z α z q ⟨x, hq⟩ = V.toSubring ∧
      ∀ (O : ValuationSubring q.ResidueField) (hO : ∀ d : D, algebraMap P q.ResidueField (α d) ∈ O)
        (h_le : O ≤ V), x = Quotient.mk (placeSpaceSetoid Z α z (CommRingCat.of R))
          (projHom ⟨⟨q, hq_max.isPrime⟩, O, hO⟩ ≫
            CommRingCat.ofHom (φ.comp (O.inclusion V h_le))) := by
  obtain ⟨⟨⟨q', hq'⟩, V, hV⟩, φ, hφ, hx⟩ := exists_isLocalHom_eq_projHom_comp hZ hmap x
  have h_kill : x ∈ (killingPlaces Z α z q').obj (CommRingCat.of R) := by
    rw [hx V hV le_rfl]
    exact projHom_mem_killingPlaces Z α z ⟨⟨q', hq'⟩, V, hV⟩ _
  -- `q'` is `q`, as `q` is maximal
  obtain rfl : q = q' := hq_max.eq_of_le hq'.ne_top (le_of_mem_killingPlaces h_flat hq' hq h_kill)
  refine ⟨V, hV, φ, ?_, hx⟩
  obtain rfl := hx V hV le_rfl
  refine Subring.ext (q.algebraMap_residueField_surjective.forall.mpr fun t ↦ ?_)
  rw [mem_finiteValueSubring_iff]
  by_cases ht : algebraMap P q.ResidueField t ∈ V
  · simp [denominator, ht]
  · -- `φ` is local, and `t⁻¹` is not a unit of `V` when `t ∉ V`
    have h_nonunit : ¬IsUnit (V.denominator (algebraMap P q.ResidueField t)) := by
      intro h
      have h1 := (V.valuation_eq_one_iff _).1 h
      rw [ValuationSubring.coe_denominator_of_notMem V ht, map_inv₀, inv_eq_one] at h1
      exact ht ((V.valuation_le_one_iff _).1 h1.le)
    simp only [ValuationSubring.mem_toSubring, ht, iff_false]
    intro h
    have h2 :
        IsUnit (φ (V.inclusion V le_rfl (V.denominator (algebraMap P q.ResidueField t)))) := by
      simpa [denominator, projHom] using h
    exact h_nonunit ((isUnit_map_iff φ _).mp h2)

end LocalPoint

section ValueMap

variable (Z α z) (q : Ideal P) [q.IsPrime]

/-- The places that kill the prime `q` of `P` and the elements `α d`, `d ∈ J`, of an ideal `J` of
`D`, and take finite values on the subring `B` of `κ(q)`: every `b ∈ B` is the residue of some `t`
to which the place gives a finite value. -/
def placesFiniteOn (J : Ideal D) (B : Subring q.ResidueField) : Subfunctor (placeSpace Z α z) where
  obj C := {x | x ∈ (killingPlaces Z α z q).obj C ∧ (∀ d ∈ J, (α d, 0) ∈ placeGraph Z α z x) ∧
    ∀ b ∈ B, ∃ t c, (t, c) ∈ placeGraph Z α z x ∧ algebraMap P q.ResidueField t = b}
  map k _ hx := ⟨(killingPlaces Z α z _).map k hx.1,
    fun d hd ↦ by simpa using placeGraph_map Z α z k (hx.2.1 d hd), fun b hb ↦ by
      obtain ⟨t, c, h, rfl⟩ := hx.2.2 b hb
      exact ⟨t, k c, placeGraph_map Z α z k h, rfl⟩⟩

variable {Z α z q}

/-- Unfolds `placesFiniteOn`. -/
theorem mem_placesFiniteOn_iff {J : Ideal D} {B : Subring q.ResidueField} {C : CommRingCat.{u}}
    {x : (placeSpace Z α z).obj C} :
    x ∈ (placesFiniteOn Z α z q J B).obj C ↔ x ∈ (killingPlaces Z α z q).obj C ∧
      (∀ d ∈ J, (α d, 0) ∈ placeGraph Z α z x) ∧
      ∀ b ∈ B, ∃ t c, (t, c) ∈ placeGraph Z α z x ∧ algebraMap P q.ResidueField t = b :=
  Iff.rfl

/-- A place killing `q` is finite on `B` exactly when `B` lies in its subring of finite values. -/
theorem forall_exists_mem_placeGraph_iff {B : Subring q.ResidueField} {C : CommRingCat.{u}}
    {x : (placeSpace Z α z).obj C} (hx : x ∈ (killingPlaces Z α z q).obj C) :
    (∀ b ∈ B, ∃ t c, (t, c) ∈ placeGraph Z α z x ∧ algebraMap P q.ResidueField t = b) ↔
      B ≤ finiteValueSubring Z α z q ⟨x, hx⟩ :=
  forall₂_congr fun _ _ ↦ (mem_finiteValueSubring Z α z (y := ⟨x, hx⟩)).symm

/-- Places finite on a larger ring are finite on a smaller one. -/
theorem placesFiniteOn_antitone (J : Ideal D) {B B' : Subring q.ResidueField} (h : B ≤ B') :
    placesFiniteOn Z α z q J B' ≤ placesFiniteOn Z α z q J B :=
  fun _ _ hx ↦ ⟨hx.1, hx.2.1, fun b hb ↦ hx.2.2 b (h hb)⟩

/-- The places finite on the ring generated by `B₁` and `B₂` are those finite on both. -/
theorem placesFiniteOn_sup (J : Ideal D) (B₁ B₂ : Subring q.ResidueField) :
    placesFiniteOn Z α z q J (B₁ ⊔ B₂) =
      placesFiniteOn Z α z q J B₁ ⊓ placesFiniteOn Z α z q J B₂ := by
  refine le_antisymm (le_inf (placesFiniteOn_antitone J le_sup_left)
    (placesFiniteOn_antitone J le_sup_right)) fun C x ⟨h₁, h₂⟩ ↦ ⟨h₁.1, h₁.2.1, ?_⟩
  exact (forall_exists_mem_placeGraph_iff h₁.1).2 (sup_le
    ((forall_exists_mem_placeGraph_iff h₁.1).1 h₁.2.2)
    ((forall_exists_mem_placeGraph_iff h₂.1).1 h₂.2.2))

/-- The pairs of the graph of `x` whose first entry has residue in `B`. -/
private def graphOn (B : Subring q.ResidueField) {C : CommRingCat.{u}}
    (x : (placeSpace Z α z).obj C) : Subring (P × C) :=
  placeGraph Z α z x ⊓ B.comap ((algebraMap P q.ResidueField).comp (RingHom.fst P C))

/-- For a place `x` killing `q` and finite on `B`, the ring map `B →+* C` sending the residue of
`t` to the value of `x` at `t`. -/
def residueValue {J : Ideal D} {B : Subring q.ResidueField} {C : CommRingCat.{u}}
    {x : (placeSpace Z α z).obj C} (hx : x ∈ (placesFiniteOn Z α z q J B).obj C) : B →+* C :=
  RingHom.liftOfSurjective
    ((((algebraMap P q.ResidueField).comp (RingHom.fst P C)).comp
      (graphOn (q := q) B x).subtype).codRestrict B fun w ↦ w.property.2)
    (fun b ↦ by
      obtain ⟨t, c, h, hb⟩ := hx.2.2 b b.property
      exact ⟨⟨(t, c), h, by simp [hb]⟩, Subtype.ext hb⟩)
    ⟨(RingHom.snd P C).comp (graphOn (q := q) B x).subtype, fun w hw ↦ by
      -- a pair `(t, c)` with `t ∈ q` has `c = 0`, as `x` kills `q`
      have ht : w.val.1 ∈ q := (Ideal.ker_algebraMap_residueField q).le
        (RingHom.mem_ker.2 (congrArg Subtype.val (RingHom.mem_ker.1 hw)))
      have h0 := (mem_killingPlaces_obj_iff Z α z).1 hx.1 _ ht
      exact placeGraph_unique Z α z w.property.1 h0⟩

/-- `residueValue` sends the residue of `t` to the value of the place at `t`. -/
theorem residueValue_apply {J : Ideal D} {B : Subring q.ResidueField} {C : CommRingCat.{u}}
    {x : (placeSpace Z α z).obj C} (hx : x ∈ (placesFiniteOn Z α z q J B).obj C) {t : P} {c : C}
    (h : (t, c) ∈ placeGraph Z α z x) (ht : algebraMap P q.ResidueField t ∈ B) :
    residueValue hx ⟨_, ht⟩ = c :=
  RingHom.liftOfSurjective_comp_apply _ _ _ (⟨(t, c), h, ht⟩ : graphOn (q := q) B x)

open absolutelyIntegrallyClosedSubrings in
/-- A place killing `J` and finite on `B` kills the extended ideal `J B`. -/
theorem extendedIdeal_le_ker_residueValue {J : Ideal D}
    {B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α)}
    {C : CommRingCat.{u}} {x : (placeSpace Z α z).obj C}
    (hx : x ∈ (placesFiniteOn Z α z q J B.val).obj C) :
    extendedIdeal J B ≤ RingHom.ker (residueValue hx) := by
  refine Ideal.map_le_iff_le_comap.2 fun d hd ↦ ?_
  have h0 := hx.2.1 d hd
  have h_eq : toRingHom B d = ⟨algebraMap P q.ResidueField (α d), range_le B ⟨d, rfl⟩⟩ :=
    Subtype.ext (coe_toRingHom_apply B d)
  rw [Ideal.mem_comap, RingHom.mem_ker, h_eq]
  exact residueValue_apply hx h0 _

variable (Z α z q) in
open absolutelyIntegrallyClosedSubrings in
/-- The value map. A place `x` with values in `C` that kills `q` and `J` and is finite on `B` gives
the ring map `B / J B → C` sending the class of the residue of `t` to the value of `x` at `t`. -/
def valueMap (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α)) :
    (placesFiniteOn Z α z q J B.val).toFunctor ⟶
      coyoneda.obj (Opposite.op ((quotientFunctor J _).obj B)) where
  app C := TypeCat.ofHom fun x ↦ CommRingCat.ofHom
    (Ideal.Quotient.lift _ (residueValue x.property) (extendedIdeal_le_ker_residueValue x.property))
  naturality C C' k := by
    ext x
    apply CommRingCat.hom_ext
    refine Ideal.Quotient.ringHom_ext (RingHom.ext fun ⟨b, hb⟩ ↦ ?_)
    obtain ⟨t, c, h, rfl⟩ := x.property.2.2 b hb
    change residueValue ((placesFiniteOn Z α z q J B.val).map k x.property) ⟨_, hb⟩ =
      k.hom (residueValue x.property ⟨_, hb⟩)
    rw [residueValue_apply x.property h hb, residueValue_apply _ (placeGraph_map Z α z k h) hb]

open absolutelyIntegrallyClosedSubrings in
/-- The value map sends the class of the residue of `t` to the value of the place at `t`. -/
theorem valueMap_app_mk {J : Ideal D}
    {B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α)}
    {C : CommRingCat.{u}} (x : (placesFiniteOn Z α z q J B.val).toFunctor.obj C) {t : P} {c : C}
    (h : (t, c) ∈ placeGraph Z α z x.val) (ht : algebraMap P q.ResidueField t ∈ B.val) :
    ((valueMap Z α z q J B).app C x).hom (Ideal.Quotient.mk _ ⟨_, ht⟩) = c :=
  residueValue_apply x.property h ht

end ValueMap

/-- The class of `prodValuationRing α → V → C`, for a valuation ring `V ⊇ B` of `κ(q)` over `D`, is
a place killing `q` and finite on `B`; it kills `J` when `φ` kills the images of `J`. -/
theorem mk_projHom_mem_placesFiniteOn (q : Ideal P) [hq : q.IsMaximal] {J : Ideal D}
    {B : Subring q.ResidueField} (V : ValuationSubring q.ResidueField)
    (hV : ∀ d : D, algebraMap P q.ResidueField (α d) ∈ V) (hBV : B ≤ V.toSubring)
    {C : CommRingCat.{u}} (φ : CommRingCat.of V ⟶ C) (hφ : ∀ d ∈ J, φ ⟨_, hV d⟩ = 0) :
    Quotient.mk (placeSpaceSetoid Z α z C) (projHom ⟨⟨q, hq.isPrime⟩, V, hV⟩ ≫ φ) ∈
      (placesFiniteOn Z α z q J B).obj C := by
  refine ⟨projHom_mem_killingPlaces Z α z ⟨⟨q, hq.isPrime⟩, V, hV⟩ φ, fun d hd ↦ ?_, fun b hb ↦ ?_⟩
  · simpa [hφ d hd] using mem_placeGraph_projHom (Z := Z) (z := z) ⟨⟨q, hq.isPrime⟩, V, hV⟩ φ (hV d)
  · obtain ⟨t, rfl⟩ := q.algebraMap_residueField_surjective b
    exact ⟨t, _, mem_placeGraph_projHom (Z := Z) (z := z) ⟨⟨q, hq.isPrime⟩, V, hV⟩ φ (hBV hb),
      rfl⟩

section Representable

/-- A place `⟦f⟧` lies in `placesFiniteOn` exactly when `f` kills the numerators of the elements of
`q` and of the image of `J`, and inverts the denominators of the elements with residue in `B`. -/
theorem mk_mem_placesFiniteOn_iff (q : Ideal P) [q.IsMaximal] (J : Ideal D)
    (B : Subring q.ResidueField) {C : CommRingCat.{u}} (f : prodValuationRing α ⟶ C) :
    (Quotient.mk (placeSpaceSetoid Z α z C) f : (placeSpace Z α z).obj C) ∈
        (placesFiniteOn Z α z q J B).obj C ↔
      (∀ t ∈ (q : Set P) ∪ α '' J, f.hom (numerator α t) = 0) ∧
        ∀ t : P, algebraMap P q.ResidueField t ∈ B → IsUnit (f.hom (denominator α t)) := by
  have h_zero (t : P) : (t, 0) ∈ placeGraph Z α z (Quotient.mk (placeSpaceSetoid Z α z C) f) ↔
      f.hom (numerator α t) = 0 := by
    rw [mem_placeGraph_mk_iff, mul_zero]
  refine ⟨fun h ↦ ?_, fun ⟨hI, hB⟩ ↦ ?_⟩
  · obtain ⟨hk, hJ, hB⟩ := mem_placesFiniteOn_iff.1 h
    refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
    · rcases ht with ht | ⟨d, hd, rfl⟩
      exacts [(h_zero t).1 ((mem_killingPlaces_obj_iff Z α z).1 hk t ht), (h_zero _).1 (hJ d hd)]
    · exact (mem_finiteValueSubring_iff Z α z q f hk t).1
        ((forall_exists_mem_placeGraph_iff hk).1 hB ht)
  · have hk : (Quotient.mk (placeSpaceSetoid Z α z C) f : (placeSpace Z α z).obj C) ∈
        (killingPlaces Z α z q).obj C :=
      (mem_killingPlaces_obj_iff Z α z).2 fun t ht ↦ (h_zero t).2 (hI t (Or.inl ht))
    refine mem_placesFiniteOn_iff.2 ⟨hk, fun d hd ↦ (h_zero _).2 (hI _ (Or.inr ⟨d, hd, rfl⟩)),
      (forall_exists_mem_placeGraph_iff hk).2 fun b hb ↦ ?_⟩
    obtain ⟨t, rfl⟩ := q.algebraMap_residueField_surjective b
    exact (mem_finiteValueSubring_iff Z α z q f hk t).2 (hB t hb)

/-- A subfunctor of the space of places is affine over it if a place `⟦f⟧` lies in it exactly
when `f` kills a fixed set `K` and inverts a fixed set `S` of elements of `prodValuationRing α`:
over a place `⟦f⟧` with values in `A`, the maps along which it lands in the subfunctor are those
that factor through the localization of `A ⧸ (f(K))` at the image of `f(S)`. -/
theorem relativelyRepresentable_ulift_ι_of_mk_mem_iff (U : Subfunctor (placeSpace Z α z))
    (K S : Set (prodValuationRing α))
    (hU : ∀ (C : CommRingCat.{u}) (f : prodValuationRing α ⟶ C),
      (Quotient.mk (placeSpaceSetoid Z α z C) f : (placeSpace Z α z).obj C) ∈ U.obj C ↔
        (∀ a ∈ K, f.hom a = 0) ∧ ∀ a ∈ S, IsUnit (f.hom a)) :
    uliftCoyoneda.{w}.relativelyRepresentable U.ulift.{w}.ι := by
  refine Subfunctor.relativelyRepresentable_ι_of_forall_exists_epi _ fun A ⟨y⟩ ↦ ?_
  induction y using Quotient.inductionOn with | h f => ?_
  let I : Ideal A := Ideal.span (f.hom '' K)
  let M : Submonoid (A ⧸ I) := Submonoid.closure ((fun a ↦ Ideal.Quotient.mk I (f.hom a)) '' S)
  let π : A ⟶ CommRingCat.of (A ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  have : Epi π := ConcreteCategory.epi_of_surjective _ Ideal.Quotient.mk_surjective
  refine ⟨.of (Localization M), π ≫ CommRingCat.ofHom (algebraMap _ (Localization M)),
    epi_comp _ _, fun C g ↦ ?_⟩
  refine (hU C (f ≫ g)).trans ?_
  simp only [CommRingCat.hom_comp, RingHom.comp_apply]
  refine ⟨fun ⟨hI, hM⟩ ↦ ?_, ?_⟩
  · have hI' : I ≤ RingHom.ker g.hom :=
      Ideal.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact hI a ha)
    let g₁ : A ⧸ I →+* C := Ideal.Quotient.lift I g.hom hI'
    have hM' : M ≤ (IsUnit.submonoid C).comap g₁ :=
      Submonoid.closure_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact hM a ha)
    have hM'' (m : M) : IsUnit (g₁ m) := hM' m.property
    exact ⟨CommRingCat.ofHom (IsLocalization.lift hM''), CommRingCat.hom_ext
      (RingHom.ext fun a ↦ IsLocalization.lift_eq hM'' (Ideal.Quotient.mk I a))⟩
  · rintro ⟨g', rfl⟩
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · have hmem : f.hom a ∈ I := Ideal.subset_span ⟨a, ha, rfl⟩
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, π]
      rw [Ideal.Quotient.eq_zero_iff_mem.2 hmem, map_zero, map_zero]
    · have hmem : Ideal.Quotient.mk I (f.hom a) ∈ M := Submonoid.subset_closure ⟨a, ha, rfl⟩
      simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply, π]
      exact (IsLocalization.map_units (Localization M) ⟨_, hmem⟩).map g'.hom

/-- The inclusion of the places killing an ideal `I` of `P` is affine: a place `⟦f⟧` kills `I`
exactly when `f` kills the numerators of the elements of `I`. -/
theorem relativelyRepresentable_killingPlaces (I : Ideal P) :
    uliftCoyoneda.{w}.relativelyRepresentable (killingPlaces Z α z I).ulift.{w}.ι :=
  relativelyRepresentable_ulift_ι_of_mk_mem_iff _ (numerator α '' I) ∅ fun C f ↦ by
    simp only [Set.forall_mem_image, Set.mem_empty_iff_false, false_imp_iff, implies_true,
      and_true]
    exact (mem_killingPlaces_obj_iff Z α z).trans
      (forall₂_congr fun t _ ↦ by rw [mem_placeGraph_mk_iff, mul_zero])

/-- The inclusion of the places finite on `B` is affine: a place `⟦f⟧` lies in `placesFiniteOn`
exactly when `f` kills the numerators of the elements of `q` and of the image of `J`, and inverts
the denominators of the elements with residue in `B`. -/
theorem relativelyRepresentable_placesFiniteOn (q : Ideal P) [q.IsMaximal] (J : Ideal D)
    (B : Subring q.ResidueField) :
    uliftCoyoneda.{w}.relativelyRepresentable (placesFiniteOn Z α z q J B).ulift.{w}.ι :=
  relativelyRepresentable_ulift_ι_of_mk_mem_iff _ (numerator α '' ((q : Set P) ∪ α '' J))
    (denominator α '' {t | algebraMap P q.ResidueField t ∈ B}) fun C f ↦ by
    rw [mk_mem_placesFiniteOn_iff, Set.forall_mem_image, Set.forall_mem_image]
    rfl

end Representable

section Bijective

/-- Points of the space of places of a separated functor are determined by their images in the
localizations at all maximal ideals. -/
theorem placeSpace_ext (hZ : Z.IsSeparated (𝟭 CommRingCat.{u})) {C : CommRingCat.{u}}
    {x y : (placeSpace Z α z).obj C}
    (h : ∀ m : MaximalSpectrum C,
      (placeSpace Z α z).map (CommRingCat.ofHom (algebraMap C (Localization.AtPrime m.asIdeal))) x =
        (placeSpace Z α z).map
          (CommRingCat.ofHom (algebraMap C (Localization.AtPrime m.asIdeal))) y) :
    x = y := by
  induction x using Quotient.inductionOn with | h f => ?_
  induction y using Quotient.inductionOn with | h g => ?_
  have hm (m : MaximalSpectrum C) := (placeSpaceSetoid_r Z α z _ _).1 (Quotient.exact (h m))
  have h0 {r : C} (hr : ∀ m : MaximalSpectrum C,
      algebraMap C (Localization.AtPrime m.asIdeal) r = 0) : r = 0 :=
    eq_zero_of_localization r fun m hm' ↦ hr ⟨m, hm'⟩
  refine Quotient.sound ((placeSpaceSetoid_r Z α z f g).2 ⟨?_, fun t ↦ ?_⟩)
  · obtain ⟨I, hI⟩ := Functor.isSeparated_iff.1 hZ (Z.map f z) (Z.map g z)
    simp only [Functor.id_map] at hI
    have hIm (m : MaximalSpectrum C) := (hI (CommRingCat.ofHom
      (algebraMap C (Localization.AtPrime m.asIdeal)))).1 (by
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply]
        exact (hm m).1)
    simpa using (hI (𝟙 _)).2 fun r hr ↦ h0 fun m ↦ hIm m hr
  · refine sub_eq_zero.1 (h0 fun m ↦ ?_)
    have := (hm m).2 t
    simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply] at this
    simp [this]

open absolutelyIntegrallyClosedSubrings in
/-- Let `B` be a valuation ring of the residue field of a maximal ideal `q` of the absolutely flat
ring `P`, whose residue fields are algebraically closed, and let `z` agree with `ξ ∈ Z(P)` over the
product of the residue fields, for a separated `Z`. Then the value map identifies the places that
kill `q` and `J` and are finite on `B` with the functor corepresented by `B / J B`. -/
theorem bijective_valueMap {ξ : Z.obj (CommRingCat.of P)}
    [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField]
    (hZ : Z.IsSeparated (𝟭 CommRingCat.{u}))
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    (h_flat : ∀ t : P, ∃ y, y * t * t = t) (q : Ideal P) [hq : q.IsMaximal] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α))
    (hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val) (C : CommRingCat.{u}) :
    Function.Bijective ((valueMap Z α z q J B).app C) := by
  let V : ValuationSubring q.ResidueField := { B.val with mem_or_inv_mem' := hB }
  let j : ResiduePlace α := ⟨⟨q, hq.isPrime⟩, V, fun d ↦ range_le B ⟨d, rfl⟩⟩
  let U := placesFiniteOn Z α z q J B.val
  let R := (quotientFunctor J ((algebraMap P q.ResidueField).comp α)).obj B
  let π : CommRingCat.of V ⟶ R := CommRingCat.ofHom (Ideal.Quotient.mk (extendedIdeal J B))
  have h_val {C : CommRingCat.{u}} {φ : CommRingCat.of V ⟶ C} {x : U.toFunctor.obj C}
      (hx : x.val = Quotient.mk (placeSpaceSetoid Z α z C) (projHom j ≫ φ)) :
      π ≫ (valueMap Z α z q J B).app C x = φ := by
    ext ⟨b, hb⟩
    obtain ⟨t, rfl⟩ := q.algebraMap_residueField_surjective b
    refine valueMap_app_mk x ?_ hb
    rw [hx]
    exact mem_placeGraph_projHom j φ hb
  let x₀ : U.toFunctor.obj R := ⟨_, mk_projHom_mem_placesFiniteOn q V j.base_mem le_rfl π
    fun d hd ↦ Ideal.Quotient.eq_zero_iff_mem.2
      ((Subtype.ext (coe_toRingHom_apply B d).symm : (⟨_, j.base_mem d⟩ : B.val) = _) ▸
        Ideal.mem_map_of_mem _ hd)⟩
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun φ ↦ U.toFunctor.map φ x₀, fun x ↦ ?_, fun φ ↦ ?_⟩
  · -- in each localization `C_m` of `C`, the image `y` of `x` is the class of `projHom j ≫ ψ`
    -- for some `ψ`, which the value map identifies with `π ≫ σ(x) ≫ (C → C_m)`
    refine Subtype.ext (placeSpace_ext hZ fun m ↦ ?_)
    let loc : C ⟶ CommRingCat.of (Localization.AtPrime m.asIdeal) :=
      CommRingCat.ofHom (algebraMap _ _)
    let y := U.toFunctor.map loc x
    have hy_fin : V.toSubring ≤ finiteValueSubring Z α z q ⟨y.val, y.property.1⟩ := fun b hb ↦ by
      obtain ⟨t, c, h, rfl⟩ := y.property.2.2 b hb
      exact (mem_finiteValueSubring Z α z).2 ⟨t, c, h, rfl⟩
    obtain ⟨V', -, φ', h_eq, hx'⟩ :=
      exists_valuationSubring_eq_finiteValueSubring
        (fun _ ↦ hZ.map_injective_of_injective _ Subtype.val_injective) hmap h_flat q y.property.1
    have hy := hx' V j.base_mem fun b hb ↦ by simpa [h_eq] using hy_fin hb
    have h1 := h_val (x := y) hy
    have h2 : (valueMap Z α z q J B).app _ y = (valueMap Z α z q J B).app C x ≫ loc := by
      apply CommRingCat.hom_ext
      refine Ideal.Quotient.ringHom_ext (RingHom.ext fun ⟨b, hb⟩ ↦ ?_)
      obtain ⟨t, c, h, rfl⟩ := x.property.2.2 b hb
      change ((valueMap Z α z q J B).app _ y).hom (Ideal.Quotient.mk _ ⟨_, hb⟩) =
        loc.hom (((valueMap Z α z q J B).app C x).hom (Ideal.Quotient.mk _ ⟨_, hb⟩))
      rw [valueMap_app_mk y (placeGraph_map Z α z loc h) hb, valueMap_app_mk x h hb]
    change (placeSpace Z α z).map loc ((placeSpace Z α z).map ((valueMap Z α z q J B).app C x)
      (Quotient.mk _ (projHom j ≫ π))) = y.val
    rw [placeSpace_map_mk, placeSpace_map_mk, hy, ← h1, h2]
    simp only [Category.assoc]
    rfl
  · -- the image of `x₀` under `φ` has the values `π ≫ φ`, and `π` is surjective
    have h_comp : π ≫ (valueMap Z α z q J B).app C (U.toFunctor.map φ x₀) = π ≫ φ :=
      h_val (φ := π ≫ φ) rfl
    exact CommRingCat.hom_ext (Ideal.Quotient.ringHom_ext (congrArg CommRingCat.Hom.hom h_comp))

end Bijective

section TestRing

open absolutelyIntegrallyClosedSubrings

variable {K : Type u} [Field K] {γ : D →+* K}

/-- If `D` is absolutely integrally closed and of any two elements one divides the other, `J` is
a prime of `D` and `B` a valuation ring of `K` containing the image of `D`, then `B / J B` is a test
ring: `J B` is radical, since `x ^ 2 ∈ J B` is divisible by the image of some `c ^ 2 ∈ J`. -/
theorem isTestRing_quotient_extendedIdeal [IsAbsolutelyIntegrallyClosed D] [PreValuationRing D]
    (J : Ideal D) [hJ : J.IsPrime] (B : absolutelyIntegrallyClosedSubrings γ)
    (hB : ∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) : IsTestRing (B.val ⧸ extendedIdeal J B) := by
  let V : ValuationSubring K := { B.val with mem_or_inv_mem' := hB }
  have : IsAbsolutelyIntegrallyClosed V := inferInstanceAs (IsAbsolutelyIntegrallyClosed B.val)
  have : IsTestRing V := IsTestRing.of_preValuationRing
  have : PreValuationRing B.val := inferInstanceAs (PreValuationRing V)
  have hdvd (x : B.val) (hx : x ∈ extendedIdeal J B) : ∃ a ∈ J, toRingHom B a ∣ x :=
    (Ideal.mem_map_iff_exists_dvd (toRingHom B)).1 hx
  have h_rad : (extendedIdeal J B).IsRadical := by
    refine (Ideal.isRadical_iff_pow_one_lt 2 one_lt_two).2 fun x hx ↦ ?_
    obtain ⟨a, ha, hax⟩ := hdvd _ hx
    obtain ⟨c, rfl⟩ : ∃ c : D, c ^ 2 = a := by
      obtain ⟨c, hc⟩ := IsAbsolutelyIntegrallyClosed.exists_pow_nat_eq a two_pos
      exact ⟨c, hc⟩
    rw [map_pow] at hax
    have hcx : toRingHom B c ∣ x := (IsIntegrallyClosed.pow_dvd_pow_iff (R := V) two_ne_zero).1 hax
    exact Ideal.mem_of_dvd _ hcx (Ideal.mem_map_of_mem _ (hJ.isRadical ⟨2, ha⟩))
  exact IsTestRing.quotient (A := V) h_rad

end TestRing

section Cohomology

open absolutelyIntegrallyClosedSubrings

variable (Z α z) in
/-- The value map of the places finite on `B`, on the places lifted to the universe of the
cohomology. -/
def uliftValueMap (q : Ideal P) [q.IsPrime] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α)) :
    (placesFiniteOn Z α z q J B.val).ulift.{w}.toFunctor ⟶
      uliftCoyoneda.{w}.obj (op ((quotientFunctor J _).obj B)) where
  app C := TypeCat.ofHom fun x ↦ ULift.up ((valueMap Z α z q J B).app C ⟨x.val.down, x.property⟩)
  naturality C C' k := by
    -- abstract the value map, so that its definition is not unfolded
    have h := NatTrans.naturality_apply (valueMap Z α z q J B) k
    generalize valueMap Z α z q J B = v at h ⊢
    ext x
    exact congrArg ULift.up (h ⟨x.val.down, x.property⟩)

/-- The lifted value map is the value map on the underlying place. -/
theorem uliftValueMap_app_down (q : Ideal P) [q.IsPrime] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α))
    {C : CommRingCat.{u}} (x : (placesFiniteOn Z α z q J B.val).ulift.{w}.toFunctor.obj C) :
    ((uliftValueMap.{w} Z α z q J B).app C x).down =
      (valueMap Z α z q J B).app C ⟨x.val.down, x.property⟩ := by
  rfl

/-- The test ring `B / J B` for a valuation ring `B` and a prime `J`. -/
abbrev quotientTestRing [IsAbsolutelyIntegrallyClosed D] [PreValuationRing D] {K : Type u} [Field K]
    {γ : D →+* K} (J : Ideal D) [J.IsPrime]
    (B : absolutelyIntegrallyClosedSubrings γ) (hB : ∀ x : K, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    TestRingCat.{u} :=
  ⟨(quotientFunctor J γ).obj B,
    (CommRingCat.isTestRing_iff _).mpr (isTestRing_quotient_extendedIdeal J B hB)⟩

variable {ξ : Z.obj (CommRingCat.of P)} [∀ q : PrimeSpectrum P, IsAlgClosed q.asIdeal.ResidueField]

/-- The lifted value map is bijective at every ring when `B` is a valuation ring. -/
theorem bijective_uliftValueMap_app (hZ : Z.IsSeparated (𝟭 CommRingCat.{u}))
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    (h_flat : ∀ t : P, ∃ y, y * t * t = t) (q : Ideal P) [q.IsMaximal] (J : Ideal D)
    (B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α))
    (hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val) (C : CommRingCat.{u}) :
    Function.Bijective ((uliftValueMap.{w} Z α z q J B).app C) :=
  Equiv.ulift.symm.bijective.comp ((bijective_valueMap hZ hmap h_flat q J B hB C).comp
    ⟨fun _ _ h ↦ Subtype.ext (ULift.ext congr(($h).val)), fun x ↦ ⟨⟨⟨x.val⟩, x.property⟩, rfl⟩⟩)

variable (Λ : Type w) [AddCommGroup Λ] [HasExt.{t} (TestRingCat.{u} ⥤ AddCommGrpCat.{max w u})]
  [IsAbsolutelyIntegrallyClosed D] [PreValuationRing D]

/-- The value map of the places finite on a valuation ring `B` is acyclic: the places have the
cohomology of the functor corepresented by the test ring `B / J B`, the locally constant functions
on its spectrum in degree `0` and nothing in positive degrees. -/
theorem isAcyclicOver_uliftValueMap (hZ : Z.IsSeparated (𝟭 CommRingCat.{u}))
    (hmap : Z.map (toFieldProd α) z =
      Z.map (CommRingCat.ofHom (RingHom.pi fun j : ResiduePlace α ↦
        algebraMap P j.prime.asIdeal.ResidueField)) ξ)
    (h_flat : ∀ t : P, ∃ y, y * t * t = t) (q : Ideal P) [q.IsMaximal] (J : Ideal D)
    [J.IsPrime] (B : absolutelyIntegrallyClosedSubrings ((algebraMap P q.ResidueField).comp α))
    (hB : ∀ x : q.ResidueField, x ∈ B.val ∨ x⁻¹ ∈ B.val) :
    TestRingCat.IsAcyclicOver.{t} Λ (uliftValueMap.{w} Z α z q J B) :=
  TestRingCat.isAcyclicOver_of_bijective Λ (quotientTestRing J B hB)
    (uliftValueMap.{w} Z α z q J B)
    (fun A ↦ bijective_uliftValueMap_app hZ hmap h_flat q J B hB A.obj)

end Cohomology

end TauCeti.ResiduePlace

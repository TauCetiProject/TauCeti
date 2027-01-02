/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
public import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs
public import TauCeti.AlgebraicGeometry.Scheme.LocalSpectrum
public import TauCeti.Topology.NoetherianSpace.ClosedPoints

import Mathlib.Topology.JacobsonSpace
import TauCeti.AlgebraicGeometry.AffineScheme.Basic
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.RingTheory.Spectrum.Prime.Topology
import TauCeti.Topology.KrullDimension.Basic
import TauCeti.Topology.Sheaves.Stalks.FiniteFamilies
import TauCeti.Topology.Sober

/-!
# Generic points of schemes and the specialization order

The generic stalk morphism and its open-set formulas are in
`TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Defs`.

The points of a scheme are ordered by specialization: `x ≤ y` when `y` generizes `x`. On an
irreducible scheme the generic point generizes every point, so it is maximal for this order, and
it is the only maximal point: a point with no proper generization is generized by the generic
point and generizes it, hence equals it because the underlying space of a scheme is T₀. Since the
points of coheight zero are the maximal ones, this identifies the points of coheight zero of an
irreducible scheme with its generic point. More generally, on any scheme the maximal points for
this order are exactly the generic points of the irreducible components
(`TauCeti.isMax_iff_mem_genericPoints`, for any quasi-sober space), so on a scheme of dimension
at most one every other point has codimension exactly one
(`TauCeti.coheight_eq_one_iff_notMem_genericPoints`). On an irreducible scheme
of dimension at most one, every point other than the generic point has codimension exactly one.
Every nondominant morphism from an irreducible scheme to an irreducible scheme of dimension
at most one is constant at the image of the source generic point.

On an integral scheme `X`, the morphism `Spec k(X) ⟶ X` from the spectrum of the function field
to the generic point is quasi-compact, since `Spec k(X)` is a single point. Over a nonempty affine
open `U`, the preimage of `U` is all of `Spec k(X)`, and the induced ring map from `Γ(X, U)` to
its sections `k(X)` makes them a fraction field of `Γ(X, U)`. This is how the normalization of `X`
in its function field is computed on affine opens.

For a domain `R` with a chosen fraction field `K`, the spectrum of `K` is identified with the
spectrum of the function field of `Spec R` over `Spec R`, so that generic fibres computed along
`R → K` and along the generic point of `Spec R` agree. For a field `k`, the generic point
`Spec k(Spec k) ⟶ Spec k` is an isomorphism.

For a morphism `X ⟶ S` to an irreducible scheme and a dominant base change `T ⟶ S`, the generic
fibre of `X ×_S T` over `T` maps to that of `X` over `S`, in a unique way over `X`.

## Main results

* `TauCeti.AlgebraicGeometry.Scheme.isMax_genericPoint`: the generic point of an irreducible
  scheme is maximal for the specialization order;
* `TauCeti.AlgebraicGeometry.Scheme.eq_genericPoint_of_isMax`: a point of an irreducible scheme
  which is maximal for the specialization order is the generic point;
* `TauCeti.AlgebraicGeometry.Scheme.isMax_iff_eq_genericPoint`: the maximal points for the
  specialization order on an irreducible scheme are exactly the generic point;
* `TauCeti.AlgebraicGeometry.Scheme.eq_of_specializes_of_notMem`: on an irreducible scheme, a
  generization of a codimension-one point outside a nonempty open is the point itself;
* `TauCeti.AlgebraicGeometry.Scheme.coheight_eq_one_iff_ne_genericPoint`: on an irreducible
  scheme of dimension at most one, the points of codimension one are exactly the points other
  than the generic point.
* `TauCeti.AlgebraicGeometry.Scheme.isClosed_singleton_of_ne_genericPoint`: on an irreducible
  scheme of dimension at most one, every point other than the generic point is closed.
* `AlgebraicGeometry.Scheme.Hom.apply_eq_of_not_isDominant`: a nondominant morphism from an
  irreducible scheme to an irreducible scheme of dimension at most one is constant on points.
* `TauCeti.AlgebraicGeometry.Scheme.surjective_of_isClosedImmersion`: on such a scheme, a closed
  immersion from an irreducible scheme with more than one point is surjective.
* `TauCeti.AlgebraicGeometry.Scheme.isClosed_of_isLocallyClosed_of_genericPoint_notMem`: on a
  Noetherian irreducible scheme of dimension at most one, a locally closed set missing the generic
  point is closed, since all its points are closed. For instance, the zero locus of a function on
  an open subset which does not vanish at the generic point is closed in the whole scheme.
* `TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem`: on such a scheme,
  a closed set missing the generic point is finite.
* `TauCeti.AlgebraicGeometry.Scheme.isOpen_insert_of_genericPoint_mem`: on such a scheme, adding a
  point to a nonempty open set gives an open set.
* `AlgebraicGeometry.Scheme.Hom.exists_dense_preimage_le_of_preimage_genericPoint_subset`: for a
  quasi-compact morphism to an irreducible scheme, an open neighbourhood of the generic fibre
  contains the preimage of a dense open.
* `TauCeti.AlgebraicGeometry.Scheme.eq_bot_of_genericPoint_notMem`: on an irreducible scheme, an
  open missing the generic point is empty.
* `TauCeti.AlgebraicGeometry.Scheme.subsingleton_of_genericPoint_notMem` and
  `TauCeti.AlgebraicGeometry.Scheme.subsingleton_preimage_of_genericPoint_notMem`: the sections
  over such an open, or over its preimage under any morphism, form the zero ring.
* `TauCeti.AlgebraicGeometry.Scheme.quasiCompact_fromSpecStalk_genericPoint`: the generic point
  `Spec k(X) ⟶ X` of an integral scheme is quasi-compact.
* `TauCeti.AlgebraicGeometry.Scheme.isFractionRing_app_fromSpecStalk_genericPoint`: on an integral
  scheme, the sections of `Spec k(X)` over the preimage of an affine open `U` form the
  localization of `Γ(X, U)` at its non-zero-divisors (`IsFractionRing`), a field when `U` is
  nonempty.
* `AlgebraicGeometry.Scheme.exists_isAffineOpen_isUnit_germ_eq`: finitely many nonzero
  rational functions have unit representatives on a common nonempty affine subopen.
* `AlgebraicGeometry.IsAffineOpen.valuationRing_localization`: on an integral scheme whose stalks
  over a nonempty affine open `U` are valuation rings, the localizations of `Γ(X, U)` at primes
  are valuation rings.
* `TauCeti.AlgebraicGeometry.Scheme.algEquivAppPreimageSpecExtension`: on an integral scheme, for
  a field extension `L` of `k(X)`, the sections of `Spec L` over the preimage of a nonempty open `U`
  along `Spec L ⟶ Spec k(X) ⟶ X` are `L`, as a `Γ(X, U)`-algebra.
* `TauCeti.isFractionRing_functionField_spec`: for a domain `R`, the function field of `Spec R` is
  an `R`-algebra (`TauCeti.algebraFunctionFieldSpec`) and a fraction field of `R`.
* `TauCeti.specFractionRingIsoFunctionField`: `Spec K ≅ Spec k(Spec R)` for a fraction field `K`
  of a domain `R`, compatibly with the maps to `Spec R`
  (`TauCeti.specFractionRingIsoFunctionField_hom_fromSpecStalk`), with dominant morphisms
  `Spec R' ⟶ Spec R` (`TauCeti.specFractionRingIsoFunctionField_hom_specMap_functionFieldMap`),
  with stalk localizations (`TauCeti.inv_specMap_functionFieldMap_fromSpecStalk`), and with
  Cartesian squares (`TauCeti.isPullback_specFractionRingIsoFunctionField`).
* `TauCeti.isIso_fromSpecStalk_genericPoint_spec`: the generic point of the spectrum of a field is
  an isomorphism.
* `TauCeti.AlgebraicGeometry.existsUnique_comp_eq_comp_of_isPullback`: the unique morphism between
  generic fibres under a dominant change of the base.

## References

The formulas for germs of global functions on `Spec R` and pullback along `Spec.map` follow
`QPainleve/AlgebraicGeometry/OrderOfVanishing/Base.lean` and
`QPainleve/AlgebraicGeometry/Scheme/FunctionField.lean`, respectively, from QPainleve
(https://github.com/q-painleve-lean/QPainleve, Apache-2.0).
-/

public section

open AlgebraicGeometry

namespace TauCeti

namespace AlgebraicGeometry

namespace Scheme

universe u

variable {X : Scheme.{u}} [IrreducibleSpace X]

/-- In an irreducible Jacobson scheme with more than one point, every nonempty open subset contains
a point other than the generic point: otherwise the generic point would be closed, hence the only
point. -/
theorem exists_mem_ne_genericPoint {X : Scheme.{u}} [IrreducibleSpace X] [JacobsonSpace X]
    [Nontrivial X] {V : X.Opens} (hV : (V : Set X).Nonempty) : ∃ x ∈ V, x ≠ genericPoint X := by
  obtain ⟨x, hxV, hx⟩ := nonempty_inter_closedPoints hV V.isOpen.isLocallyClosed
  refine ⟨x, hxV, fun hxη ↦ not_subsingleton X ⟨fun y z ↦ ?_⟩⟩
  have hy := (genericPoint_spec X).specializes (Set.mem_univ y)
  have hz := (genericPoint_spec X).specializes (Set.mem_univ z)
  rw [← hxη] at hy hz
  exact (hy.mem_closed hx rfl).trans (hz.mem_closed hx rfl).symm

/-- The generic point of an irreducible scheme is maximal for the specialization order: it
generizes every point. -/
theorem isMax_genericPoint : IsMax (genericPoint X) := fun y _ ↦ genericPoint_specializes y

/-- A point of an irreducible scheme which is maximal for the specialization order, that is, a
point of coheight zero, is the generic point. -/
theorem eq_genericPoint_of_isMax {y : X} (hy : IsMax y) : y = genericPoint X :=
  (Specializes.antisymm (hy (genericPoint_specializes y)) (genericPoint_specializes y)).eq

/-- The points of an irreducible scheme which are maximal for the specialization order are
exactly the generic point. -/
theorem isMax_iff_eq_genericPoint {y : X} : IsMax y ↔ y = genericPoint X :=
  ⟨eq_genericPoint_of_isMax, fun h ↦ h ▸ isMax_genericPoint⟩

/-- On an irreducible scheme, a generization `y` of a codimension-one point `x` which lies outside a
nonempty open `U` is `x` itself: a strict generization of `x` is maximal, hence the generic point,
and the generic point lies in every nonempty open. -/
theorem eq_of_specializes_of_notMem {U : X.Opens} (hU : (U : Set X).Nonempty) {x y : X}
    (hx : Order.coheight x = 1) (hyx : y ⤳ x) (hy : y ∉ U) : y = x := by
  by_contra hne
  have hlt : x < y := ⟨hyx, fun hxy ↦ hne (Specializes.antisymm hyx hxy).eq⟩
  have hfin : Order.coheight y < ⊤ :=
    (Order.coheight_anti hlt.le).trans_lt (hx ▸ ENat.one_lt_top)
  have hmax : IsMax y := Order.coheight_eq_zero.mp <| Order.lt_one_iff.mp <|
    hx ▸ Order.coheight_strictAnti hlt hfin
  obtain ⟨u, hu⟩ := hU
  exact hy (eq_genericPoint_of_isMax hmax ▸ (genericPoint_specializes u).mem_open U.isOpen hu)

/-- If a nonempty open of an irreducible scheme contains all codimension-one points, then
every point outside it has codimension at least two. -/
theorem two_le_coheight_of_notMem {U : X.Opens} (hU : (U : Set X).Nonempty)
    (h₁ : ∀ x : X, Order.coheight x = 1 → x ∈ U) {x : X} (hx : x ∉ U) :
    2 ≤ Order.coheight x := by
  obtain ⟨u, hu⟩ := hU
  have h₀ : Order.coheight x ≠ 0 := fun h ↦
    hx (eq_genericPoint_of_isMax (Order.coheight_eq_zero.mp h) ▸
      (genericPoint_specializes u).mem_open U.isOpen hu)
  by_contra! h
  exact hx (h₁ x (le_antisymm (Order.le_of_lt_add_one h) (Order.one_le_iff_ne_zero.mpr h₀)))

/-- On an irreducible scheme of dimension at most one, the points of codimension one are exactly
the points other than the generic point. -/
theorem coheight_eq_one_iff_ne_genericPoint
    (hX : topologicalKrullDim X ≤ 1) {y : X} : Order.coheight y = 1 ↔ y ≠ genericPoint X := by
  rw [TauCeti.coheight_eq_one_iff_notMem_genericPoints hX, ← TauCeti.isMax_iff_mem_genericPoints,
    isMax_iff_eq_genericPoint]

/-- On an irreducible scheme of dimension at most one, every point other than the generic point
is closed, since it has codimension one. -/
theorem isClosed_singleton_of_ne_genericPoint (hX : topologicalKrullDim X ≤ 1) {z : X}
    (hz : z ≠ genericPoint X) : IsClosed ({z} : Set X) := by
  have hdim (y : X) : Order.coheight y ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim y).trans hX
  exact TauCeti.isClosed_singleton_of_forall_coheight_le_one_of_coheight_eq_one hdim
    ((coheight_eq_one_iff_ne_genericPoint hX).mpr hz)

/-- A dominant preimmersion between irreducible schemes sends a point to the generic point
iff that point is the generic point. -/
@[simp]
theorem _root_.AlgebraicGeometry.Scheme.Hom.apply_eq_genericPoint_iff
    {Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y) [IsPreimmersion f] [IsDominant f] {x : X} :
    f x = genericPoint Y ↔ x = genericPoint X :=
  ⟨fun h ↦ f.isEmbedding.injective (h.trans f.genericPoint_eq_of_isDominant.symm),
    fun h ↦ h ▸ f.genericPoint_eq_of_isDominant⟩

/-- A point not fixed by a dominant endomorphism of an irreducible scheme is not the
generic point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.ne_genericPoint_of_apply_ne
    (f : X ⟶ X) [IsDominant f] {x : X} (hx : f x ≠ x) : x ≠ genericPoint X :=
  fun h ↦ hx (h ▸ f.genericPoint_eq_of_isDominant)

/-- A nondominant morphism between irreducible schemes with target of dimension at most one
sends every point to the image of the source generic point. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.apply_eq_of_not_isDominant
    {Y : Scheme.{u}} [IrreducibleSpace Y] (f : X ⟶ Y) (hdim : topologicalKrullDim Y ≤ 1)
    (hf : ¬ IsDominant f) (x : X) : f x = f (genericPoint X) := by
  have hclosed : IsClosed {f (genericPoint X)} :=
    Scheme.isClosed_singleton_of_ne_genericPoint hdim
      (mt isDominant_iff_genericPoint_eq.mpr hf)
  have hmem := specializes_iff_mem_closure.mp
    (f.base.hom.map_specializes (genericPoint_specializes x))
  rwa [hclosed.closure_eq, Set.mem_singleton_iff] at hmem

/-- On an irreducible scheme of dimension at most one, a closed immersion from an irreducible
scheme with more than one point is surjective. -/
theorem surjective_of_isClosedImmersion (hX : topologicalKrullDim X ≤ 1) {C : Scheme.{u}}
    [IrreducibleSpace C] [Nontrivial C] (i : C ⟶ X) [IsClosedImmersion i] : Surjective i := by
  -- The image of the generic point of `C` is not a closed point of `X`: its preimage would be a
  -- closed point generizing every point of `C`. So it is the generic point of `X`.
  have hgen : i (genericPoint C) = genericPoint X := by
    by_contra hne
    have hcl := (isClosed_singleton_of_ne_genericPoint hX hne).preimage i.continuous
    rw [← Set.image_singleton, i.isClosedEmbedding.injective.preimage_image] at hcl
    have h (c : C) : c = genericPoint C := by
      simpa [hcl.closure_eq] using specializes_iff_mem_closure.mp (genericPoint_specializes c)
    obtain ⟨a, b, hab⟩ := exists_pair_ne C
    exact hab ((h a).trans (h b).symm)
  exact ⟨fun x ↦ (genericPoint_specializes x).mem_closed i.isClosedEmbedding.isClosed_range
    ⟨_, hgen⟩⟩

/-- On a Noetherian irreducible scheme of dimension at most one, a locally closed set which does
not contain the generic point is closed: all of its points have codimension one, so they are
closed points. -/
theorem isClosed_of_isLocallyClosed_of_genericPoint_notMem [TopologicalSpace.NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) {s : Set X} (hs : IsLocallyClosed s)
    (hgs : genericPoint X ∉ s) : IsClosed s :=
  hs.isClosed_of_subset_closedPoints fun _ hz ↦
    isClosed_singleton_of_ne_genericPoint hX fun h ↦ hgs (h ▸ hz)

/-- On a Noetherian irreducible scheme of dimension at most one, a closed set which does not
contain the generic point is finite: all of its points have codimension one, and a proper closed
subset contains only finitely many points of codimension one. -/
theorem finite_of_isClosed_of_genericPoint_notMem [TopologicalSpace.NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) {s : Set X} (hs : IsClosed s)
    (hgs : genericPoint X ∉ s) : s.Finite := by
  have : QuasiSober s := hs.isClosedEmbedding_subtypeVal.quasiSober
  refine (TopologicalSpace.NoetherianSpace.finite_coheight_one_of_closure_ne_univ
    (p := s) ?_).subset fun x hx ↦
      ⟨hx, (coheight_eq_one_iff_ne_genericPoint hX).mpr fun h ↦ hgs (h ▸ hx)⟩
  rw [hs.closure_eq]
  exact fun h ↦ hgs (h ▸ Set.mem_univ _)

/-- On a Noetherian irreducible scheme of dimension at most one, adding a point to an open set
containing the generic point gives an open set, since the complement is a finite set of closed
points. -/
theorem isOpen_insert_of_genericPoint_mem [TopologicalSpace.NoetherianSpace X]
    (hX : topologicalKrullDim X ≤ 1) {W : X.Opens} (hW : genericPoint X ∈ W) (x : X) :
    IsOpen (insert x (W : Set X)) := by
  have hfin := finite_of_isClosed_of_genericPoint_notMem hX W.isOpen.isClosed_compl fun h ↦ h hW
  have h : (insert x (W : Set X))ᶜ = ⋃ t ∈ (insert x (W : Set X))ᶜ, {t} :=
    (Set.biUnion_of_singleton _).symm
  rw [← isClosed_compl_iff, h]
  exact (hfin.subset (Set.compl_subset_compl.2 (Set.subset_insert _ _))).isClosed_biUnion
    fun t ht ↦ isClosed_singleton_of_ne_genericPoint hX fun h ↦ ht (.inr (h ▸ hW))

open CategoryTheory in
/-- For a closed map to an irreducible Noetherian curve, the complement of an open
containing the generic fibre maps to a finite set. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.finite_image_compl_of_preimage_genericPoint_subset
    {Y : Scheme.{u}} (f : Y ⟶ X) [TopologicalSpace.NoetherianSpace X]
    (hcl : IsClosedMap f) (hd : topologicalKrullDim X ≤ 1) {U : Y.Opens}
    (h : f ⁻¹' {genericPoint X} ⊆ U) : (f '' (U : Set Y)ᶜ).Finite := by
  apply TauCeti.AlgebraicGeometry.Scheme.finite_of_isClosed_of_genericPoint_notMem hd
    (hcl _ U.isOpen.isClosed_compl)
  rintro ⟨x, hx, e⟩
  exact hx (h (Set.mem_preimage.mpr (Set.mem_singleton_iff.mpr e)))

open CategoryTheory in
/-- **An open neighbourhood of the generic fibre contains the fibres over a dense open.** Let `f` be
quasi-compact with irreducible target `X`. If an open `W` contains the fibre over the generic point
of `X`, then it contains the preimage of a dense open subset of `X`. -/
theorem _root_.AlgebraicGeometry.Scheme.Hom.exists_dense_preimage_le_of_preimage_genericPoint_subset
    {Y : Scheme.{u}} (f : Y ⟶ X) [QuasiCompact f]
    {W : Y.Opens} (hW : f ⁻¹' {genericPoint X} ⊆ W) :
    ∃ U : X.Opens, Dense (U : Set X) ∧ f ⁻¹ᵁ U ≤ W := by
  let i := (Scheme.IdealSheafData.vanishingIdeal W.compl).subschemeι
  have hη : genericPoint X ∉ closure (Set.range (i ≫ f)) := fun h ↦ by
    obtain ⟨z, hz⟩ := (i ≫ f).exists_specializes_of_mem_closure_range h
    have hz' : i z ∉ W :=
      (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_compl_iff W _).mp ⟨z, rfl⟩
    exact hz' (hW (hz.antisymm (genericPoint_specializes _)).eq)
  refine ⟨⟨(closure (Set.range (i ≫ f)))ᶜ, isClosed_closure.isOpen_compl⟩,
    isClosed_closure.isOpen_compl.dense ⟨_, hη⟩, fun x hx ↦ ?_⟩
  by_contra hxW
  obtain ⟨z, rfl⟩ :=
    (Scheme.IdealSheafData.mem_range_subschemeι_vanishingIdeal_compl_iff W _).mpr hxW
  exact hx (subset_closure ⟨z, rfl⟩)

/-- On an irreducible scheme, an open which does not contain the generic point is empty: the
generic point generizes every point, so it lies in every nonempty open. -/
theorem eq_bot_of_genericPoint_notMem {U : X.Opens} (h : genericPoint X ∉ U) : U = ⊥ := by
  ext x
  exact ⟨fun hx ↦ h ((genericPoint_specializes x).mem_open U.isOpen hx), fun hx ↦ hx.elim⟩

/-- On an irreducible scheme, the ring of sections over an open missing the generic point is the
zero ring, since the open is empty. -/
theorem subsingleton_of_genericPoint_notMem {U : X.Opens} (h : genericPoint X ∉ U) :
    Subsingleton Γ(X, U) := by
  rw [eq_bot_of_genericPoint_notMem h]
  infer_instance

open CategoryTheory in
/-- On an irreducible scheme `X`, the ring of sections of any `Z ⟶ X` over the preimage of an open
missing the generic point is the zero ring, since the preimage is empty. -/
theorem subsingleton_preimage_of_genericPoint_notMem {Z : Scheme.{u}} (φ : Z ⟶ X) {U : X.Opens}
    (h : genericPoint X ∉ U) : Subsingleton Γ(Z, φ ⁻¹ᵁ U) := by
  rw [eq_bot_of_genericPoint_notMem h, Scheme.Hom.preimage_bot]
  infer_instance

open CategoryTheory in
/-- Pulling a section over a nonempty open back to the spectrum of the generic stalk is the
germ map followed by the identification of the stalk with the global sections of its spectrum. -/
theorem _root_.AlgebraicGeometry.Scheme.fromSpecStalk_genericPoint_appLE (X : Scheme.{u})
    [IrreducibleSpace X] (U : X.Opens) [Nonempty U] :
    (X.fromSpecStalk (genericPoint X)).appLE U ⊤ (fromSpecStalk_preimage_eq_top
        (genericPoint_mem U)).ge =
      X.germToFunctionField U ≫ (Scheme.ΓSpecIso X.functionField).inv :=
  Scheme.fromSpecStalk_appLE (genericPoint_mem U)

open CategoryTheory in
/-- For an open `U` containing `x`, the restriction from the global sections of `Spec 𝒪_{X,x}` to
the preimage of `U` under `Spec 𝒪_{X,x} ⟶ X` is an isomorphism, since this preimage is everything.
It is the last factor of `AlgebraicGeometry.Scheme.fromSpecStalk_app`. -/
theorem isIso_presheaf_map_fromSpecStalk_preimage_le_top {X : Scheme.{u}} {x : X} {U : X.Opens}
    (hx : x ∈ U) :
    IsIso ((Spec (X.presheaf.stalk x)).presheaf.map
      (homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤)).op) := by
  rw [show homOfLE (le_top : X.fromSpecStalk x ⁻¹ᵁ U ≤ ⊤) =
    eqToHom (fromSpecStalk_preimage_eq_top hx) from Subsingleton.elim _ _, eqToHom_op, eqToHom_map]
  infer_instance

/-- The generic point `Spec k(X) ⟶ X` of an integral scheme is quasi-compact, since `Spec k(X)` is
a single point. -/
instance quasiCompact_fromSpecStalk_genericPoint {X : Scheme.{u}} [IsIntegral X] :
    QuasiCompact (X.fromSpecStalk (genericPoint X)) :=
  have : Finite (Spec X.functionField) := inferInstanceAs (Finite (PrimeSpectrum X.functionField))
  ⟨fun _ _ _ ↦ (Set.toFinite _).isCompact⟩

open CategoryTheory in
/-- On an integral scheme `X`, the sections of `Spec k(X)` over the preimage of an affine open `U`
under `Spec k(X) ⟶ X` form the localization of `Γ(X, U)` at its non-zero-divisors
(`IsFractionRing`): for nonempty `U` the preimage is all of `Spec k(X)`, whose ring of global
sections is the field `k(X)`; if `U` is empty both rings are zero rings. -/
theorem isFractionRing_app_fromSpecStalk_genericPoint {X : Scheme.{u}} [IsIntegral X]
    {U : X.Opens} (hU : IsAffineOpen U) :
    letI := ((X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
    IsFractionRing Γ(X, U) Γ(Spec X.functionField, X.fromSpecStalk (genericPoint X) ⁻¹ᵁ U) := by
  set f := X.fromSpecStalk (genericPoint X)
  let := (f.app U).hom.toAlgebra
  by_cases hη : genericPoint X ∈ U
  swap
  · -- `U` is empty, so both rings of sections are zero rings.
    have := subsingleton_of_genericPoint_notMem hη
    have := subsingleton_preimage_of_genericPoint_notMem f hη
    exact ⟨fun _ ↦ isUnit_of_subsingleton _, fun _ ↦ ⟨(0, 1), Subsingleton.elim _ _⟩,
      fun _ ↦ ⟨1, Subsingleton.elim _ _⟩⟩
  have : Nonempty U := ⟨⟨_, hη⟩⟩
  let ι := (Scheme.ΓSpecIso X.functionField).inv ≫
    (Spec X.functionField).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op
  have := isIso_presheaf_map_fromSpecStalk_preimage_le_top hη
  have hι : Function.Bijective ι.hom := ConcreteCategory.bijective_of_isIso _
  have key : f.app U = X.germToFunctionField U ≫ ι := Scheme.fromSpecStalk_app hη
  have := functionField_isFractionRing_of_isAffineOpen X U hU
  exact IsLocalization.isLocalization_of_algEquiv _ <|
    AlgEquiv.ofBijective
      { toRingHom := ι.hom, commutes' := fun a ↦ (ConcreteCategory.congr_hom key a).symm } hι

open CategoryTheory in
/-- Finitely many nonzero rational functions on an integral scheme can be represented by
units on a nonempty affine subopen of any given nonempty open. -/
theorem _root_.AlgebraicGeometry.Scheme.exists_isAffineOpen_isUnit_germ_eq
    (X : Scheme.{u}) [IsIntegral X] (V : X.Opens) [Nonempty V] {ι : Type*} [Finite ι]
    (b : ι → X.functionField) (hb : ∀ i, b i ≠ 0) :
    ∃ (U : X.Opens) (_ : IsAffineOpen U) (_ : Nonempty U), U ≤ V ∧
      ∃ a : ι → Γ(X, U), ∀ i, X.germToFunctionField U (a i) = b i ∧ IsUnit (a i) := by
  let g : ι ⊕ ι → X.functionField := Sum.elim b fun i ↦ (b i)⁻¹
  obtain ⟨W, hWV, hηW, c, hc⟩ := X.presheaf.exists_le_germ_eq_family g
    (TauCeti.AlgebraicGeometry.Scheme.genericPoint_mem V)
  obtain ⟨U, hU, hηU, hUW⟩ := exists_isAffineOpen_mem_and_subset hηW
  let : Nonempty U := ⟨⟨_, hηU⟩⟩
  let j : U ⟶ W := homOfLE hUW
  let a (k : ι ⊕ ι) : Γ(X, U) := X.presheaf.map j.op (c k)
  have ha (k : ι ⊕ ι) : X.germToFunctionField U (a k) = g k :=
    (X.presheaf.germ_res_apply j _ hηU (c k)).trans (hc k)
  refine ⟨U, hU, inferInstance, hUW.trans hWV, fun i ↦ a (.inl i), fun i ↦ ⟨ha _, ?_⟩⟩
  refine isUnit_iff_exists_inv.mpr ⟨a (.inr i), X.germToFunctionField_injective U ?_⟩
  rw [map_mul, map_one, ha, ha]
  exact mul_inv_cancel₀ (hb i)

/-- On an integral scheme, if the stalks at the points of a nonempty affine open `U` are valuation
rings, then the sections over `U` localize at each prime ideal to a valuation ring: the
localization is the stalk at the corresponding point. -/
theorem _root_.AlgebraicGeometry.IsAffineOpen.valuationRing_localization {X : Scheme.{u}}
    [IsIntegral X] {U : X.Opens} (hU : IsAffineOpen U)
    (hX : ∀ x ∈ U, ValuationRing (X.presheaf.stalk x)) [Nonempty U] (P : Ideal Γ(X, U))
    [P.IsPrime] : ValuationRing (Localization.AtPrime P) := by
  let y : PrimeSpectrum Γ(X, U) := ⟨P, inferInstance⟩
  have hy : hU.fromSpec y ∈ U := hU.fromSpec_mem y
  let := TopCat.Presheaf.algebra_section_stalk X.presheaf ⟨_, hy⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk (hU.fromSpec y)) P :=
    hU.isLocalization_stalk' y hy
  have := hX (hU.fromSpec y) hy
  exact Function.Surjective.valuationRing (IsLocalization.algEquiv P.primeCompl
    (X.presheaf.stalk (hU.fromSpec y)) (Localization.AtPrime P)).toRingHom
    (AlgEquiv.surjective _)

open CategoryTheory in
/-- Let `L` be a field extension of the function field `k(X)` of an integral scheme `X`. Over a
nonempty open `U` of `X`, the sections of `Spec L` over the preimage of `U` along
`Spec L ⟶ Spec k(X) ⟶ X` are `L`, as a `Γ(X, U)`-algebra through `k(X)`: the preimage is all of
`Spec L`, whose ring of global sections is `L`. -/
noncomputable def algEquivAppPreimageSpecExtension {X : Scheme.{u}} [IsIntegral X] (L : Type u)
    [Field L] [Algebra X.functionField L] {U : X.Opens} [Nonempty U] [Algebra Γ(X, U) L]
    [IsScalarTower Γ(X, U) X.functionField L] :
    letI := ((Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
    L ≃ₐ[Γ(X, U)] Γ(Spec (.of L), (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ U) :=
  letI f := Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
    X.fromSpecStalk (genericPoint X)
  letI := (f.app U).hom.toAlgebra
  have hη : genericPoint X ∈ U :=
    ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using ‹Nonempty U›)
  -- The preimage of `U` is all of `Spec L`, so restriction from `⊤` is an isomorphism.
  have htop : f ⁻¹ᵁ U = ⊤ := by
    rw [Scheme.Hom.comp_preimage, Scheme.fromSpecStalk_preimage_eq_top hη,
      Scheme.Hom.preimage_top]
  have : IsIso ((Spec (.of L)).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op) := by
    rw [show homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤) = eqToHom htop from Subsingleton.elim _ _,
      eqToHom_op, eqToHom_map]
    infer_instance
  let ι := (Scheme.ΓSpecIso (.of L)).inv ≫
    (Spec (.of L)).presheaf.map (homOfLE (le_top : f ⁻¹ᵁ U ≤ ⊤)).op
  have key : f.app U =
      X.germToFunctionField U ≫ CommRingCat.ofHom (algebraMap X.functionField L) ≫ ι := by
    have hnat : (Scheme.ΓSpecIso X.functionField).inv ≫
        (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L))).app ⊤ =
          CommRingCat.ofHom (algebraMap X.functionField L) ≫ (Scheme.ΓSpecIso (.of L)).inv :=
      (Scheme.ΓSpecIso_inv_naturality _).symm
    rw [Scheme.Hom.comp_app, Scheme.fromSpecStalk_app hη, Category.assoc, Category.assoc,
      Scheme.Hom.naturality, reassoc_of% hnat]
    -- The two restriction maps are along the same inclusion of opens of `Spec L`.
    rfl
  .ofBijective
    { toRingHom := ι.hom
      commutes' a := by
        rw [IsScalarTower.algebraMap_apply Γ(X, U) X.functionField L]
        change _ = (f.app U).hom a
        rw [key]
        rfl } (ConcreteCategory.bijective_of_isIso ι)

open CategoryTheory in
/-- The underlying ring homomorphism of `algEquivAppPreimageSpecExtension` identifies `L` with the
global sections of `Spec L` and then restricts them to the preimage of `U`. -/
theorem algEquivAppPreimageSpecExtension_toRingHom {X : Scheme.{u}} [IsIntegral X] (L : Type u)
    [Field L] [Algebra X.functionField L] {U : X.Opens} [Nonempty U] [Algebra Γ(X, U) L]
    [IsScalarTower Γ(X, U) X.functionField L] :
    letI := ((Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
    (algEquivAppPreimageSpecExtension L (U := U) : L →+* _) =
      ((Scheme.ΓSpecIso (.of L)).inv ≫ (Spec (.of L)).presheaf.map (homOfLE (le_top :
        (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
          X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ U ≤ ⊤)).op).hom := by
  unfold algEquivAppPreimageSpecExtension
  rfl

open CategoryTheory in
/-- `algEquivAppPreimageSpecExtension` sends `a : L` to the restriction of the corresponding global
section of `Spec L` to the preimage of `U`. This is not a `simp` lemma: `simp` rewrites the
preimage `(f ≫ g) ⁻¹ᵁ U` occurring in the type of its left-hand side. -/
theorem algEquivAppPreimageSpecExtension_apply {X : Scheme.{u}} [IsIntegral X] (L : Type u)
    [Field L] [Algebra X.functionField L] {U : X.Opens} [Nonempty U] [Algebra Γ(X, U) L]
    [IsScalarTower Γ(X, U) X.functionField L] (a : L) :
    letI := ((Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
      X.fromSpecStalk (genericPoint X)).app U).hom.toAlgebra
    algEquivAppPreimageSpecExtension L (U := U) a =
      (Spec (.of L)).presheaf.map (homOfLE (le_top :
        (Spec.map (CommRingCat.ofHom (algebraMap X.functionField L)) ≫
          X.fromSpecStalk (genericPoint X)) ⁻¹ᵁ U ≤ ⊤)).op
        ((Scheme.ΓSpecIso (.of L)).inv a) :=
  RingHom.congr_fun (algEquivAppPreimageSpecExtension_toRingHom L) a

open CategoryTheory in
/-- On a separated integral scheme, the canonical maps from the spectra of two stalks agree along
any ring homomorphism of the stalks compatible with the function-field maps. -/
theorem _root_.AlgebraicGeometry.Scheme.fromSpecStalk_eq_specMap_comp_fromSpecStalk
    {X : Scheme.{u}} [IsIntegral X] [X.IsSeparated] {x y : X}
    (e : X.presheaf.stalk y →+* X.presheaf.stalk x)
    (he : ∀ a : X.presheaf.stalk y,
      algebraMap (X.presheaf.stalk x) X.functionField (e a) =
        algebraMap (X.presheaf.stalk y) X.functionField a) :
    X.fromSpecStalk x = Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk y := by
  have hg (z : X) :
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk z) X.functionField)) ≫
        X.fromSpecStalk z = X.fromSpecStalk (genericPoint X) :=
    X.SpecMap_stalkSpecializes_fromSpecStalk ((genericPoint_spec X).specializes trivial)
  set ι := Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField))
  have hdom : IsDominant ι :=
    ⟨RingHom.denseRange_comap_of_injective _
      (IsFractionRing.injective (X.presheaf.stalk x) X.functionField)⟩
  refine ext_of_isDominant (f := X.fromSpecStalk x)
    (g := Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk y) ι ?_
  have hr : CommRingCat.ofHom e ≫
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField) =
      CommRingCat.ofHom (algebraMap (X.presheaf.stalk y) X.functionField) := by
    ext a
    exact he a
  have hcomp : Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk x) X.functionField)) ≫
      Spec.map (CommRingCat.ofHom e) =
      Spec.map (CommRingCat.ofHom (algebraMap (X.presheaf.stalk y) X.functionField)) := by
    rw [← Spec.map_comp, hr]
  exact (hg x).trans ((hg y).symm.trans
    ((congrArg (· ≫ X.fromSpecStalk y) hcomp).symm.trans (Category.assoc _ _ _)))

open CategoryTheory in
/-- If the canonical maps from the spectra of two stalks agree along a local ring homomorphism of
the stalks, then the two points coincide: both are the image of the closed point. -/
theorem _root_.AlgebraicGeometry.Scheme.eq_of_fromSpecStalk_eq_specMap_comp
    {X : Scheme.{u}} {x y : X} (e : X.presheaf.stalk y →+* X.presheaf.stalk x) [IsLocalHom e]
    (hl : X.fromSpecStalk x = Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk y) :
    x = y := by
  have hp := congrArg (fun f : Spec (X.presheaf.stalk x) ⟶ X ↦
    f (IsLocalRing.closedPoint (X.presheaf.stalk x))) hl
  calc
    x = (Spec.map (CommRingCat.ofHom e) ≫ X.fromSpecStalk y)
        (IsLocalRing.closedPoint (X.presheaf.stalk x)) :=
      Scheme.fromSpecStalk_closedPoint.symm.trans hp
    _ = X.fromSpecStalk y (Spec.map (CommRingCat.ofHom e)
        (IsLocalRing.closedPoint (X.presheaf.stalk x))) := Scheme.Hom.comp_apply _ _ _
    _ = y := (congrArg (X.fromSpecStalk y)
      (Spec_closedPoint (f := CommRingCat.ofHom e))).trans
        Scheme.fromSpecStalk_closedPoint

end Scheme

end AlgebraicGeometry

end TauCeti

namespace TauCeti

open CategoryTheory

universe u

section FunctionField

variable (R K : Type u) [CommRing R] [IsDomain R] [CommRing K] [Algebra R K] [IsFractionRing R K]

/-- The function field of `Spec R` is an `R`-algebra through the map to the generic stalk.
Mathlib states this instance over the bundled ring `CommRingCat.of R`, where instance search does
not find the domain hypothesis on `R`. -/
noncomputable instance algebraFunctionFieldSpec : Algebra R (Spec (.of R)).functionField :=
  instAlgebraCarrierFunctionFieldSpec (.of R)

/-- The function field of `Spec R` is a fraction field of the domain `R`, so it is isomorphic as an
`R`-algebra to any chosen fraction field `K` of `R` (`IsLocalization.algEquiv`). -/
instance isFractionRing_functionField_spec : IsFractionRing R (Spec (.of R)).functionField :=
  functionField_isFractionRing_of_affine (.of R)

/-- The image of `r ∈ R` in the function field of `Spec R` is the germ at the generic point of the
global function `r`. -/
lemma germToFunctionField_ΓSpecIso_inv (r : R) :
    (Spec (.of R)).germToFunctionField ⊤ ((Scheme.ΓSpecIso (.of R)).inv r) =
      algebraMap R (Spec (.of R)).functionField r := by
  rw [Scheme.ΓSpecIso_inv]
  exact StructureSheaf.algebraMap_germ_apply ⊤ (genericPoint (Spec (.of R))) trivial r

/-- For a ring homomorphism `φ : R →+* R'` of domains with `Spec φ` dominant, the pullback of
rational functions along `Spec φ` extends `φ` to the fraction fields: it sends the image of `r`
in `K(Spec R)` to the image of `φ r` in `K(Spec R')`. -/
@[simp]
lemma functionFieldMap_specMap_algebraMap {R' : Type u} [CommRing R'] [IsDomain R']
    (φ : R →+* R') [IsDominant (Spec.map (CommRingCat.ofHom φ))] (r : R) :
    (Spec.map (CommRingCat.ofHom φ)).functionFieldMap
        (algebraMap R (Spec (.of R)).functionField r) =
      algebraMap R' (Spec (.of R')).functionField (φ r) := by
  have h := (Spec.map (CommRingCat.ofHom φ)).SpecMap_functionFieldMap_fromSpecStalk
  rw [Spec.fromSpecStalk_eq, Spec.fromSpecStalk_eq, ← Spec.map_comp, ← Spec.map_comp,
    Spec.map_inj] at h
  exact ConcreteCategory.congr_hom h r

/-- The spectrum of a chosen fraction field `K` of a domain `R` is isomorphic to the spectrum of
the function field of `Spec R`, over `Spec R`
(`TauCeti.specFractionRingIsoFunctionField_hom_fromSpecStalk`). -/
noncomputable def specFractionRingIsoFunctionField :
    Spec (.of K) ≅ Spec (Spec (.of R)).functionField :=
  asIso (Spec.map (RingEquiv.toCommRingCatIso
    (IsLocalization.algEquiv (nonZeroDivisors R) (Spec (.of R)).functionField K).toRingEquiv).hom)

/-- The isomorphism `Spec K ≅ Spec K(Spec R)` lies over `Spec R`: followed by the generic point of
`Spec R`, it is the morphism induced by `R → K`. -/
@[reassoc (attr := simp)]
lemma specFractionRingIsoFunctionField_hom_fromSpecStalk :
    (specFractionRingIsoFunctionField R K).hom ≫
        (Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R))) =
      Spec.map (CommRingCat.ofHom (algebraMap R K)) := by
  rw [Spec.fromSpecStalk_eq', specFractionRingIsoFunctionField, asIso_hom]
  -- `rw [← Spec.map_comp]` fails here: the stalk in `Spec.fromSpecStalk_eq'` is the stalk of the
  -- structure presheaf, which matches the function field only up to unfolding.
  refine (Spec.map_comp _ _).symm.trans (congrArg Spec.map ?_)
  ext r
  exact (IsLocalization.algEquiv (nonZeroDivisors R) (Spec (.of R)).functionField K).commutes r

/-- A dominant morphism `Spec R' ⟶ Spec R` between affine integral schemes induces on function
fields, through the canonical identifications with chosen fraction fields `K` and `K'`, the
corresponding map `Spec K' ⟶ Spec K`. -/
@[reassoc]
lemma specFractionRingIsoFunctionField_hom_specMap_functionFieldMap
    {R' K' : Type u} [CommRing R'] [IsDomain R'] [CommRing K'] [Algebra R' K']
    [IsFractionRing R' K'] (φ : R →+* R') [IsDominant (Spec.map (CommRingCat.ofHom φ))]
    (φK : K →+* K') (hφK : ∀ r : R, φK (algebraMap R K r) = algebraMap R' K' (φ r)) :
    (specFractionRingIsoFunctionField R' K').hom ≫
        Spec.map (Spec.map (CommRingCat.ofHom φ)).functionFieldMap =
      Spec.map (CommRingCat.ofHom φK) ≫ (specFractionRingIsoFunctionField R K).hom := by
  -- Compare both morphisms after postcomposing with the generic point `Spec k(Spec R) ⟶ Spec R`,
  -- which is a monomorphism (`IsPreimmersion`).
  rw [← cancel_mono ((Spec (.of R)).fromSpecStalk (genericPoint (Spec (.of R)))),
    Category.assoc, _root_.AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
    specFractionRingIsoFunctionField_hom_fromSpecStalk_assoc,
    Category.assoc, specFractionRingIsoFunctionField_hom_fromSpecStalk,
    ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  exact CommRingCat.hom_ext (RingHom.ext fun r ↦ (hφK r).symm)

end FunctionField

/-- On an integral scheme `S`, the inverse of the function-field isomorphism induced by
`Spec 𝒪_{S,s} ⟶ S` is the canonical identification of `Spec K(S)` with the spectrum of the
function field of `Spec 𝒪_{S,s}`. -/
lemma inv_specMap_functionFieldMap_fromSpecStalk {S : Scheme.{u}} [IsIntegral S] (s : S) :
    inv (Spec.map (S.fromSpecStalk s).functionFieldMap) =
      (specFractionRingIsoFunctionField (S.presheaf.stalk s) S.functionField).hom := by
  refine IsIso.inv_eq_of_inv_hom_id ?_
  have h :
      (specFractionRingIsoFunctionField (S.presheaf.stalk s) S.functionField).hom ≫
          (Spec (S.presheaf.stalk s)).fromSpecStalk
            (genericPoint (Spec (S.presheaf.stalk s))) =
        Spec.map (CommRingCat.ofHom (algebraMap (S.presheaf.stalk s) S.functionField)) :=
    specFractionRingIsoFunctionField_hom_fromSpecStalk (S.presheaf.stalk s) S.functionField
  rw [← cancel_mono (S.fromSpecStalk (genericPoint S)), Category.assoc,
    _root_.AlgebraicGeometry.Scheme.Hom.SpecMap_functionFieldMap_fromSpecStalk,
    reassoc_of% h, Category.id_comp]
  exact S.SpecMap_stalkSpecializes_fromSpecStalk (genericPoint_specializes s)

/-- Given a Cartesian square over chosen fraction fields `K → K'` compatible with a dominant
morphism `Spec R' ⟶ Spec R`, transport it to a Cartesian square over the function fields of
`Spec R` and `Spec R'`. -/
lemma isPullback_specFractionRingIsoFunctionField
    {R R' K K' : Type u} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
    [CommRing K] [Algebra R K] [IsFractionRing R K]
    [CommRing K'] [Algebra R' K'] [IsFractionRing R' K']
    (φ : R →+* R') [IsDominant (Spec.map (CommRingCat.ofHom φ))]
    (φK : K →+* K') (hφK : ∀ r : R, φK (algebraMap R K r) = algebraMap R' K' (φ r))
    {C C' : Scheme.{u}} {toK : C ⟶ Spec (.of K)} {toK' : C' ⟶ Spec (.of K')} {c' : C' ⟶ C}
    (H : IsPullback c' toK' toK (Spec.map (CommRingCat.ofHom φK))) :
    IsPullback c' (toK' ≫ (specFractionRingIsoFunctionField R' K').hom)
      (toK ≫ (specFractionRingIsoFunctionField R K).hom)
      (Spec.map (Spec.map (CommRingCat.ofHom φ)).functionFieldMap) :=
  H.of_iso (Iso.refl _) (Iso.refl _) (specFractionRingIsoFunctionField R' K')
    (specFractionRingIsoFunctionField R K) (by simp) (by simp) (by simp)
    (specFractionRingIsoFunctionField_hom_specMap_functionFieldMap R K φ φK hφK).symm

/-- The generic point `Spec K(Spec k) ⟶ Spec k` of the spectrum of a field is an isomorphism: the
generic point of `Spec k` is its closed point, whose stalk is `k` (`Spec_stalkClosedPointIso`). -/
instance isIso_fromSpecStalk_genericPoint_spec (k : Type u) [Field k] :
    IsIso ((Spec (.of k)).fromSpecStalk (genericPoint (Spec (.of k)))) := by
  have h : genericPoint (Spec (.of k)) = IsLocalRing.closedPoint (CommRingCat.of k) :=
    Subsingleton.elim _ _
  rw [h, ← Spec_stalkClosedPointIso]
  infer_instance

end TauCeti

namespace TauCeti.AlgebraicGeometry

universe u

open CategoryTheory

variable {X S Xη X' T Xη' : Scheme.{u}} {p : X ⟶ S} {ι : Xη ⟶ X} {p' : X' ⟶ T} {ι' : Xη' ⟶ X'}
  {g : T ⟶ S} {g' : X' ⟶ X} [IrreducibleSpace S] [IrreducibleSpace T]
  {q : Xη ⟶ Spec S.functionField} {q' : Xη' ⟶ Spec T.functionField}

/-- **The map of generic fibres.** Let `X' = X ×_S T` be the base change of `X` along a dominant
morphism `g : T ⟶ S` of irreducible schemes. The projection `X' ⟶ X` restricts to a unique morphism
from the generic fibre of `X'` over `T` to the generic fibre of `X` over `S`. -/
theorem existsUnique_comp_eq_comp_of_isPullback [IsDominant g] (hX : IsPullback g' p' p g)
    (h : IsPullback ι q p (S.fromSpecStalk (genericPoint S)))
    (h' : IsPullback ι' q' p' (T.fromSpecStalk (genericPoint T))) :
    ∃! γ : Xη' ⟶ Xη, γ ≫ ι = ι' ≫ g' := by
  have : Mono ι := h.mono_fst_of_mono
  refine ⟨h.lift (ι' ≫ g') (q' ≫ Spec.map g.functionFieldMap) ?_, h.lift_fst _ _ _,
    fun γ hγ ↦ ?_⟩
  · rw [Category.assoc, hX.w, reassoc_of% h'.w, Category.assoc,
      g.SpecMap_functionFieldMap_fromSpecStalk]
  · rw [← cancel_mono ι, hγ, h.lift_fst]

end TauCeti.AlgebraicGeometry

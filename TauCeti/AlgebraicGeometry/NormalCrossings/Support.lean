/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.NormalCrossings.Strict
import Mathlib.AlgebraicGeometry.Artinian
import TauCeti.AlgebraicGeometry.IdealSheaf.Comap
import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.Scheme.GenericPoint.Basic
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Strict normal crossings supports

A closed subset `Z` of a scheme `X` is a *strict normal crossings support* if it is the support of
a strict normal crossings divisor
(`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings`).
The empty divisor is allowed, so `∅` is a strict normal crossings support of every scheme. This is
the form in which boundaries enter desingularization theorems: one asks that the reduced inverse
image of a prescribed nowhere dense closed subset under a resolving alteration be such a support,
without fixing a scheme structure or a decomposition into components.

A nonempty strict normal crossings support has pure codimension one: its maximal points, the
generic points of its irreducible components, have coheight one. So the origin of the affine plane
is not a strict normal crossings support, although it lies on the strict normal crossings divisor
`V(xy)`. In particular a strict normal crossings support contains no generic point of an
irreducible component, so it is nowhere dense. Strict normal crossings divisors, and hence their
supports, restrict to open subschemes
(`AlgebraicGeometry.Scheme.IdealSheafData.IsStrictNormalCrossings.comap`).

Conversely, a closed subset of a locally Noetherian scheme all of whose points have codimension one
and regular local rings is a strict normal crossings support: with its reduced structure it is a
divisor whose local rings are fields. On a locally Noetherian scheme of dimension at most one the
points outside the generic points of the components are exactly the points of codimension one, so
there the strict normal crossings supports are exactly the closed nowhere dense subsets along which
the scheme is regular. This is the boundary condition in the resolution of one-dimensional schemes.

## Main definitions

* `AlgebraicGeometry.Scheme.IsSNCSupport`: `Z` is the support of a strict normal crossings divisor.

## Main results

* `AlgebraicGeometry.Scheme.isSNCSupport_empty`: the empty set is a strict normal crossings
  support.
* `AlgebraicGeometry.Scheme.IsSNCSupport.preimage`: restriction to an open subscheme preserves
  strict normal crossings supports.
* `AlgebraicGeometry.Scheme.IsSNCSupport.coheight_eq_one_of_isGenericPoint`: every irreducible
  component of a strict normal crossings support has codimension one.
* `AlgebraicGeometry.Scheme.IsSNCSupport.disjoint_genericPoints` and
  `AlgebraicGeometry.Scheme.IsSNCSupport.isNowhereDense`: a strict normal crossings support
  contains no generic point of an irreducible component, and is nowhere dense.
* `AlgebraicGeometry.Scheme.isSNCSupport_of_forall_coheight_eq_one`: a closed set of codimension-one
  points with regular local rings is a strict normal crossings support.
* `AlgebraicGeometry.Scheme.isSNCSupport_iff_of_topologicalKrullDim_le_one`: in dimension at most
  one, the strict normal crossings supports are the closed nowhere dense subsets along which the
  scheme is regular.

## References

* L. Illusie, Y. Laszlo, F. Orgogozo (eds.), *Travaux de Gabber sur l'uniformisation locale et la
  cohomologie étale des schémas quasi-excellents*, Astérisque 363–364 (2014), Exposé X, §3.3.3.
* M. Temkin, *Tame distillation and desingularization by p-alterations*, Ann. of Math. 186
  (2017), §1.2.
-/

public section

open CategoryTheory Limits Order

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}}

/-- A subset `Z` of a scheme `X` is a *strict normal crossings support* if it is the support of a
strict normal crossings divisor on `X`. The empty divisor is allowed, so `Z` may be empty. -/
def IsSNCSupport (X : Scheme.{u}) (Z : Set X) : Prop :=
  ∃ D : X.IdealSheafData, D.IsStrictNormalCrossings ∧ (D.support : Set X) = Z

theorem isSNCSupport_iff {Z : Set X} :
    X.IsSNCSupport Z ↔
      ∃ D : X.IdealSheafData, D.IsStrictNormalCrossings ∧ (D.support : Set X) = Z :=
  Iff.rfl

/-- The support of a strict normal crossings divisor is a strict normal crossings support. -/
theorem IdealSheafData.IsStrictNormalCrossings.isSNCSupport {D : X.IdealSheafData}
    (hD : D.IsStrictNormalCrossings) : X.IsSNCSupport D.support :=
  ⟨D, hD, rfl⟩

/-- **The empty set is a strict normal crossings support**, the support of the empty divisor. -/
@[simp]
theorem isSNCSupport_empty (X : Scheme.{u}) : X.IsSNCSupport ∅ :=
  ⟨⊤, IdealSheafData.isStrictNormalCrossings_top, by simp⟩

namespace IsSNCSupport

variable {Z : Set X}

/-- A strict normal crossings support is closed. -/
theorem isClosed (hZ : X.IsSNCSupport Z) : IsClosed Z := by
  obtain ⟨D, -, rfl⟩ := hZ
  exact D.support.isClosed

/-- A scheme is regular at every point of a strict normal crossings support. -/
theorem isRegularLocalRing (hZ : X.IsSNCSupport Z) {x : X} (hx : x ∈ Z) :
    IsRegularLocalRing (X.presheaf.stalk x) := by
  obtain ⟨D, hD, rfl⟩ := hZ
  obtain ⟨C, rfl, hreg, -⟩ := IdealSheafData.isStrictNormalCrossings_iff.mp hD
  exact hreg x hx

/-- **Strict normal crossings supports restrict to open subschemes.** The inverse image of a
strict normal crossings support along an open immersion is a strict normal crossings support. -/
theorem preimage {Z : Set Y} (hZ : Y.IsSNCSupport Z) (f : X ⟶ Y) [IsOpenImmersion f] :
    X.IsSNCSupport (f ⁻¹' Z) := by
  obtain ⟨D, hD, rfl⟩ := hZ
  exact ⟨D.comap f, hD.comap f, by simp⟩

/-- **The maximal points of a strict normal crossings support have codimension one.** A point of
a strict normal crossings support that has no proper generization in it has coheight one. -/
theorem coheight_eq_one_of_maximal (hZ : X.IsSNCSupport Z) {x : X} (hx : Maximal (· ∈ Z) x) :
    coheight x = 1 := by
  obtain ⟨D, hD, rfl⟩ := hZ
  obtain ⟨C, rfl, -, hC⟩ := IdealSheafData.isStrictNormalCrossings_iff.mp hD
  -- `x` lies on some component `D_i`, at a point `y` of its subscheme.
  obtain ⟨i, hi⟩ := C.mem_support_divisor.mp hx.prop
  have hrange : Set.range (C.stratum {i}).subschemeι = (C.comp i).support := by
    rw [IdealSheafData.range_subschemeι, SNCData.stratum_singleton]
  obtain ⟨y, rfl⟩ : x ∈ Set.range (C.stratum {i}).subschemeι := hrange ▸ hi
  -- `y` is a maximal point of the subscheme, since its generizations stay in the support.
  have hy : IsMax y := fun b hb ↦ by
    have hemb := (C.stratum {i}).subschemeι.isEmbedding
    rw [Scheme.le_iff_specializes, ← hemb.specializes_iff, ← Scheme.le_iff_specializes] at hb ⊢
    refine hx.2 ?_ hb
    have hb' : (C.stratum {i}).subschemeι b ∈ (C.comp i).support := by
      rw [← SetLike.mem_coe, ← hrange]
      exact ⟨b, rfl⟩
    exact C.mem_support_divisor.mpr ⟨i, hb'⟩
  have h := ((SNCData.isTransverse_iff C).mp hC {i} (Finset.singleton_nonempty i)).2 y
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, coheight_eq_zero.mpr hy,
    Finset.card_singleton] at h
  exact_mod_cast h

/-- **The irreducible components of a strict normal crossings support have codimension one.**
Let `T` be an irreducible component of a strict normal crossings support `Z`, that is, a maximal
irreducible subset of `Z`. Its generic point has coheight one. -/
theorem coheight_eq_one_of_isGenericPoint (hZ : X.IsSNCSupport Z) {T : Set X}
    (hT : Maximal (fun T ↦ IsIrreducible T ∧ T ⊆ Z) T) {η : X} (hη : IsGenericPoint η T) :
    coheight η = 1 := by
  refine hZ.coheight_eq_one_of_maximal ⟨hT.prop.2 hη.mem, fun z hz hηz ↦ ?_⟩
  -- The closure of a generization `z` of `η` in `Z` is irreducible, lies in `Z` and contains `T`.
  rw [Scheme.le_iff_specializes] at hηz ⊢
  have hsub : closure {z} ⊆ Z := hZ.isClosed.closure_subset_iff.mpr (by simpa using hz)
  have hTz : T ⊆ closure {z} := by
    rw [← hη.def]
    exact closure_minimal (by simpa [specializes_iff_mem_closure] using hηz) isClosed_closure
  exact specializes_iff_mem_closure.mpr
    (hη.def ▸ hT.2 ⟨isIrreducible_singleton.closure, hsub⟩ hTz (subset_closure rfl))

/-- **A strict normal crossings support contains no generic point of an irreducible component.**
Its maximal points have codimension one, while the generic points of the irreducible components
have codimension zero. -/
theorem disjoint_genericPoints (hZ : X.IsSNCSupport Z) : Disjoint Z (genericPoints X) := by
  refine Set.disjoint_left.mpr fun z hz hgen ↦ ?_
  have hmax : IsMax z := TauCeti.AlgebraicGeometry.Scheme.isMax_iff_mem_genericPoints.mpr hgen
  have h := hZ.coheight_eq_one_of_maximal ⟨hz, fun _ _ hzy ↦ hmax hzy⟩
  rw [coheight_eq_zero.mpr hmax] at h
  exact zero_ne_one h

/-- **A strict normal crossings support is nowhere dense**: a nonempty open subset of it would
contain the generic point of an irreducible component. -/
theorem isNowhereDense (hZ : X.IsSNCSupport Z) : IsNowhereDense Z := by
  rw [hZ.isClosed.isNowhereDense_iff, ← Set.not_nonempty_iff_eq_empty]
  intro h
  obtain ⟨z, hzZ, hzg⟩ := (dense_iff_closure_eq.mpr genericPoints.closure).inter_open_nonempty
    _ isOpen_interior h
  exact Set.disjoint_left.mp hZ.disjoint_genericPoints (interior_subset hzZ) hzg

end IsSNCSupport

/-- **Codimension-one points with regular local rings form a strict normal crossings support.**
Let `Z` be a closed subset of a locally Noetherian scheme `X` all of whose points have codimension
one, and suppose that `X` is regular at each point of `Z`. Then `Z` is a strict normal crossings
support: with its reduced structure it is a regular divisor, since no point of `Z` generizes
another and so its local rings are fields. -/
theorem isSNCSupport_of_forall_coheight_eq_one [IsLocallyNoetherian X] {Z : Set X}
    (hZ : IsClosed Z) (hcoh : ∀ z ∈ Z, coheight z = 1)
    (hreg : ∀ z ∈ Z, IsRegularLocalRing (X.presheaf.stalk z)) : X.IsSNCSupport Z := by
  let D := IdealSheafData.vanishingIdeal ⟨Z, hZ⟩
  have hD : (D.support : Set X) = Z := IdealSheafData.coe_support_vanishingIdeal _
  have hmem (y : D.subscheme) : D.subschemeι y ∈ Z := by
    rw [← hD, ← IdealSheafData.range_subschemeι]
    exact ⟨y, rfl⟩
  -- No point of `Z` has a proper generization in `Z`, so every point of the reduced subscheme on
  -- `Z` has coheight zero.
  have hcoh₀ (y : D.subscheme) : coheight y = 0 := by
    refine coheight_eq_zero.mpr fun y' hyy' ↦ ?_
    have hle : D.subschemeι y ≤ D.subschemeι y' :=
      (Scheme.le_iff_specializes.mp hyy').map D.subschemeι.continuous
    by_cases h : D.subschemeι y' ≤ D.subschemeι y
    · exact (D.subschemeι.isEmbedding.injective
        ((Scheme.le_iff_specializes.mp h).antisymm (Scheme.le_iff_specializes.mp hle)).eq).ge
    · have := coheight_strictAnti (lt_of_le_not_ge hle h) (by simp [hcoh _ (hmem y')])
      simp [hcoh _ (hmem y), hcoh _ (hmem y')] at this
  have : IsLocallyNoetherian D.subscheme := LocallyOfFiniteType.isLocallyNoetherian D.subschemeι
  have : IsLocallyArtinian D.subscheme := .of_topologicalKrullDim_le_zero <| by
    rw [TauCeti.topologicalKrullDim_eq_iSup_coheight]
    exact iSup_le fun y ↦ by simp [hcoh₀ y]
  refine ⟨D, IdealSheafData.isStrictNormalCrossings_of_isRegular
    (fun x hx ↦ hreg x (by rwa [← SetLike.mem_coe, hD] at hx)) fun y ↦ ?_, hD⟩
  rw [ringKrullDim_stalk_eq_coheight, ringKrullDim_stalk_eq_coheight, hcoh _ (hmem y), hcoh₀ y]
  simp

/-- **Strict normal crossings supports in dimension at most one.** On a locally Noetherian scheme
of dimension at most one, a subset is a strict normal crossings support exactly when it is closed,
nowhere dense, and the scheme is regular at each of its points. In particular, on a regular scheme
of dimension at most one every closed nowhere dense subset is a strict normal crossings support. -/
theorem isSNCSupport_iff_of_topologicalKrullDim_le_one [IsLocallyNoetherian X]
    (hX : topologicalKrullDim X ≤ 1) {Z : Set X} :
    X.IsSNCSupport Z ↔
      IsClosed Z ∧ IsNowhereDense Z ∧ ∀ z ∈ Z, IsRegularLocalRing (X.presheaf.stalk z) := by
  refine ⟨fun h ↦ ⟨h.isClosed, h.isNowhereDense, fun _ ↦ h.isRegularLocalRing⟩,
    fun ⟨hZ, hnd, hreg⟩ ↦ isSNCSupport_of_forall_coheight_eq_one hZ (fun z hz ↦ ?_) hreg⟩
  -- `Z` contains no generic point of a component, so `z` is not maximal: its coheight is
  -- positive, and at most the dimension.
  have h₀ : coheight z ≠ 0 := fun h ↦ Set.disjoint_left.mp hnd.disjoint_genericPoints hz
    (TauCeti.AlgebraicGeometry.Scheme.isMax_iff_mem_genericPoints.mp (coheight_eq_zero.mp h))
  have h₁ : coheight z ≤ 1 := by
    exact_mod_cast (TauCeti.coheight_le_topologicalKrullDim z).trans hX
  exact le_antisymm h₁ (Order.one_le_iff_ne_zero.mpr h₀)

/-- **A closed point of affine `n`-space is not a strict normal crossings support for `n ≠ 1`.**
Its coheight is the number of variables `n`, not one. For `n = 2` this says that the origin of the
affine plane is not a strict normal crossings support, although it lies on the strict normal
crossings divisor `V(xy)`. -/
theorem not_isSNCSupport_singleton_of_isMaximal {k ι : Type u} [Field k] [Finite ι]
    (hι : Nat.card ι ≠ 1) {x : Spec (.of (MvPolynomial ι k))} (hx : x.asIdeal.IsMaximal) :
    ¬(Spec (.of (MvPolynomial ι k))).IsSNCSupport {x} := fun hZ ↦ by
  have h := hZ.coheight_eq_one_of_maximal (x := x) ⟨rfl, fun y hy _ ↦ hy ▸ le_rfl⟩
  rw [← idealHeight_eq_coheight, MvPolynomial.height_eq_natCard_of_isMaximal] at h
  exact hι (by exact_mod_cast h)

end AlgebraicGeometry.Scheme

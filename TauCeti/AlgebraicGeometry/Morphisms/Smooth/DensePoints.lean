/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.RingTheory.Valuation.ValuationRing
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.RationalPoint
public import TauCeti.AlgebraicGeometry.Scheme.SectionValue
public import TauCeti.Topology.Algebra.PointTopology.Scheme.Basic
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.AlgebraicGeometry.ValuativeCriterion
import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.AlgebraicGeometry.Morphisms.Separated
import TauCeti.AlgebraicGeometry.Morphisms.Smooth.GeometricallyReduced
import TauCeti.RingTheory.Spectrum.Prime.Topology

/-!
# Density of geometric points of a smooth scheme over a domain

Let `k` be a commutative ring contained in a separably closed field `K`, for instance a valuation
ring `k` of `K = ℂ`, and let `X` be a smooth scheme over `k`. Then the `K`-points of `X` over `k`
are dense in `X`, in the Zariski topology of the whole scheme `X` and not only of its generic
fibre. So two morphisms from `X` to a separated scheme that agree on all `K`-points are equal.

The base change of `X` to `K` is smooth over the separably closed field `K`, so its rational
points are dense (`AlgebraicGeometry.Scheme.Hom.denseRange_rationalSections`). The projection
from the base change to `X` is dominant, as `Spec K ⟶ Spec k` is dominant and the smooth morphism
`X ⟶ Spec k` is open (`AlgebraicGeometry.IsDominant.pullback_fst_of_isOpenMap`).

Over a valuation ring `O` with separably closed fraction field `K`, every `K`-point of a universally
closed scheme over `O` extends to a section by the valuative criterion, so for `X` smooth and
universally closed over `O` the `K`-points of the sections of `X` are dense
(`AlgebraicGeometry.dense_range_specMap_comp_left`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.denseRange_points`: for `X` smooth over `k` and `K` separably
  closed, the `K`-points of `X` are dense.
* `AlgebraicGeometry.Scheme.Hom.dense_iUnion_range_points`: the same, as the density of the union
  of the images of the `K`-points.
* `AlgebraicGeometry.Scheme.Hom.ext_of_points`: for `X` smooth over `k` and `K` separably closed,
  two morphisms from `X` that agree over a separated morphism and on all `K`-points are equal.
* `AlgebraicGeometry.Scheme.Hom.eq_of_sectionValue_points_eq`: for `X` smooth over `k` and `K`
  separably closed, a regular function on an open subset of `X` is determined by its values at the
  `K`-points.
* `AlgebraicGeometry.dense_range_specMap_comp_left`: over a valuation ring with separably closed
  fraction field `K`, the `K`-points of the sections of a smooth, universally closed scheme are
  dense.

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Section 2.2, Corollary 13: on a smooth
  scheme over a field, the closed points with separable residue field are dense.
-/

public section

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry TauCeti.SchemePointTopology

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k K : Type u} [CommRing k] [Field K] [Algebra k K] [FaithfulSMul k K]
  {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Density of geometric points.** For a scheme `X` smooth over a ring `k` contained in a
separably closed field `K`, the images of the `K`-points of `X` over `k` are dense in `X`. -/
theorem denseRange_points [IsSepClosed K] [Smooth f] :
    DenseRange fun x : Points (R := K) f ↦ x.val default := by
  -- `Spec K ⟶ Spec k` is dominant and `f` is open, so the base change `X_K ⟶ X` is dominant
  have : IsDominant (Spec.algebraMap k K) :=
    ⟨RingHom.denseRange_comap_of_injective _ (FaithfulSMul.algebraMap_injective k K)⟩
  have hfst := IsDominant.pullback_fst_of_isOpenMap f (Spec.algebraMap k K) f.isOpenMap
  have h := hfst.denseRange.comp
    (denseRange_rationalSections (pullback.snd f (Spec.algebraMap k K)))
    (pullback.fst f (Spec.algebraMap k K)).continuous
  refine Dense.mono (Set.range_subset_iff.2 fun s ↦ ?_) h
  have hs : (s.val ≫ pullback.fst f (Spec.algebraMap k K)) ≫ f = Spec.algebraMap k K := by
    rw [Category.assoc, pullback.condition, reassoc_of% s.property]
  exact ⟨⟨_, hs⟩, Scheme.Hom.comp_apply _ _ _⟩

/-- For a scheme `X` smooth over a ring `k` contained in a separably closed field `K`, the union
of the images of the `K`-points of `X` over `k` is dense in `X`. -/
theorem dense_iUnion_range_points [IsSepClosed K] [Smooth f] :
    Dense (⋃ x : Points (R := K) f, Set.range x.val) :=
  (denseRange_points f).mono (Set.range_subset_iff.2 fun x ↦
    Set.mem_iUnion.2 ⟨x, default, rfl⟩)

/-- Let `X` be smooth over a ring `k` contained in a separably closed field `K`. Two morphisms
`g h : X ⟶ Y` that agree over a separated morphism `s : Y ⟶ Z` and on all `K`-points of `X` over
`k` are equal. -/
theorem ext_of_points [IsSepClosed K] [Smooth f] {Y Z : Scheme.{u}} {g h : X ⟶ Y} (s : Y ⟶ Z)
    [IsSeparated s] (hs : g ≫ s = h ≫ s)
    (hgh : ∀ x : Points (R := K) f, x.val ≫ g = x.val ≫ h) : g = h := by
  have : IsDomain k := (FaithfulSMul.algebraMap_injective k K).isDomain
  have : IsReduced X := f.isReduced_of_smooth
  exact ext_of_dense_iUnion_range_of_isSeparated s hs _ (dense_iUnion_range_points f) hgh

/-- Let `X` be smooth over a ring `k` contained in a separably closed field `K`. Two regular
functions on an open subset of `X` with the same values at all `K`-points of `X` over `k` are
equal. -/
theorem eq_of_sectionValue_points_eq [IsSepClosed K] [Smooth f] {U : X.Opens} {s t : Γ(X, U)}
    (hst : ∀ x : Points (R := K) f, x.val.sectionValue s = x.val.sectionValue t) : s = t := by
  have : IsDomain k := (FaithfulSMul.algebraMap_injective k K).isDomain
  have : IsReduced X := f.isReduced_of_smooth
  exact eq_of_sectionValue_eq_of_denseRange (denseRange_points (K := K) f) hst

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry

/-- **Density of the generic points of sections over a valuation ring.** Let `O` be a valuation
ring with separably closed fraction field `K` and `A` a smooth, universally closed scheme over
`O`. Then the points of `A` at which the `K`-points of its sections over `O` lie are dense: the
`K`-points of `A` are dense (`AlgebraicGeometry.Scheme.Hom.denseRange_points`), and each extends
to a section by the valuative criterion. -/
theorem dense_range_specMap_comp_left {O K : Type u} [CommRing O] [IsDomain O] [ValuationRing O]
    [Field K] [IsSepClosed K] [Algebra O K] [IsFractionRing O K] (A : Over (Spec (.of O)))
    [Smooth A.hom] [UniversallyClosed A.hom] :
    Dense (Set.range fun P : 𝟙_ (Over (Spec (.of O))) ⟶ A ↦
      (Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ P.left) (IsLocalRing.closedPoint K)) := by
  have : FaithfulSMul O K :=
    (faithfulSMul_iff_algebraMap_injective O K).2 (IsFractionRing.injective O K)
  refine (Scheme.Hom.denseRange_points (K := K) A.hom).mono ?_
  rintro _ ⟨x, rfl⟩
  -- the `K`-point `x` extends to a section by the valuative criterion
  have h : UniversallyClosed A.hom := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  obtain ⟨⟨l⟩⟩ := h.1 ⟨O, K, x.val, 𝟙 _, ⟨by simpa using x.property⟩⟩
  obtain ⟨P, hP⟩ : ∃ P : 𝟙_ (Over (Spec (.of O))) ⟶ A,
      Spec.map (CommRingCat.ofHom (algebraMap O K)) ≫ P.left = x.val :=
    ⟨Over.homMk l.l (by simpa only [Over.tensorUnit_hom] using l.fac_right), l.fac_left⟩
  refine ⟨P, ?_⟩
  beta_reduce
  rw [hP]
  exact congrArg x.val (Subsingleton.elim _ _)

end AlgebraicGeometry

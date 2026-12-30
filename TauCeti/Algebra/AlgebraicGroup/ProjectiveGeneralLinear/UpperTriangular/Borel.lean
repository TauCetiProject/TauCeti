/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Over
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.UpperTriangular.Geometry
import TauCeti.Algebra.AlgebraicGroup.Borel.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Borel.Existence
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Dynamic.Weight.Parabolic.Geometry
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Classification
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Separation
import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.BaseChange

/-!
# The upper-triangular subgroup of `PGLₙ₊₁` is a Borel subgroup

The image in `PGLₙ₊₁` of the group of invertible upper-triangular matrices is a Borel subgroup,
over every field and in every characteristic.

It is a Borel candidate
(`TauCeti.ProjectiveGeneralLinear.UpperTriangular.isBorelCandidate_definingHopfIdeal`): it is
smooth, connected and geometrically solvable. For maximality, let the field be algebraically closed
and let `B` be a Borel candidate of `PGLₙ₊₁` which contains it. The preimage of `B` in `GLₙ₊₁` has a
solvable group of rational points, because it is an extension by scalar matrices. The Zariski
closure of this group contains the upper-triangular matrices, so it is the stabilizer of a flag. In
particular it is smooth and connected, hence a Borel candidate of `GLₙ₊₁`, and therefore equal to
the group of upper-triangular matrices. The compatibility of `GLₙ₊₁ → PGLₙ₊₁` with base change then
gives the result over every field.

## Main results

* `TauCeti.ProjectiveGeneralLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal`: the
  statement over an algebraically closed field.
* `TauCeti.ProjectiveGeneralLinear.UpperTriangular.isBorelOver_definingHopfIdeal`: the statement
  over every field.

## References

* J. S. Milne, *Algebraic Groups* (2017), §17.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), Proposition 11.14 (images of Borel
  subgroups under surjective homomorphisms).
-/

public section

open CategoryTheory

namespace TauCeti.ProjectiveGeneralLinear.UpperTriangular

universe u

variable {k : Type u} [Field k] {n : ℕ}

/-- The preimage in `GLₙ` of a closed subgroup of `PGLₙ` with solvable group of rational points has
a solvable group of rational points: it is an extension by scalar matrices. -/
private theorem isSolvable_quotientPointsSubgroup_map
    (B : HopfIdeal k (ProjectiveGeneralLinear.coordinateHopfAlgebra n k))
    [Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup _ B (CommAlgCat.of k k))] :
    Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup _
      (B.map (ProjectiveGeneralLinear.conjugationMap n k).hom) (CommAlgCat.of k k)) := by
  rw [CommHopfAlgCat.quotientPointsSubgroup_map_eq_comap]
  let f := BialgHom.mapDomain (A := k) (ProjectiveGeneralLinear.conjugationMap n k).hom
  let S := CommHopfAlgCat.quotientPointsSubgroup _ B (CommAlgCat.of k k)
  have hf : f.ker ≤ Subgroup.center _ := fun g hg ↦ by
    rw [MonoidHom.mem_ker, ← ProjectiveGeneralLinear.pointOfMatrix_pointsMulEquiv,
      ProjectiveGeneralLinear.pointOfMatrix_eq_one_iff] at hg
    exact Subgroup.mem_center_iff.mpr fun h ↦ (GeneralLinear.pointsMulEquiv n).injective <| by
      simpa using Subgroup.mem_center_iff.mp hg (GeneralLinear.pointsMulEquiv n h)
  exact Group.isSolvable_of_ker_le_range (Subgroup.center (S.comap f)).subtype
    (f.subgroupComap S) fun g hg ↦ by
      rw [Subgroup.range_subtype, Subgroup.mem_center_iff]
      exact fun h ↦ Subtype.ext (Subgroup.mem_center_iff.mp (hf (congrArg Subtype.val hg)) h)

/-- A Borel candidate of `PGLₙ₊₁` containing the upper-triangular subgroup is contained in it, on
rational points of `GLₙ₊₁`. -/
private theorem quotientPointsSubgroup_map_le [IsAlgClosed k]
    {B : HopfIdeal k (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) k)}
    (hB : HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) k)) B)
    (hBD : B ≤ definingHopfIdeal k (n + 1)) :
    CommHopfAlgCat.quotientPointsSubgroup _
        (B.map (ProjectiveGeneralLinear.conjugationMap (n + 1) k).hom) (CommAlgCat.of k k) ≤
      CommHopfAlgCat.quotientPointsSubgroup _
        (GeneralLinear.UpperTriangular.definingHopfIdeal k (n + 1)) (CommAlgCat.of k k) := by
  let I := B.map (ProjectiveGeneralLinear.conjugationMap (n + 1) k).hom
  let P := CommHopfAlgCat.quotientPointsSubgroup _ I (CommAlgCat.of k k)
  let J := HopfIdeal.vanishingIdeal P
  have hIJ : I ≤ J := (HopfIdeal.le_vanishingIdeal_iff P I).mpr le_rfl
  have hJU : J ≤ GeneralLinear.UpperTriangular.definingHopfIdeal k (n + 1) := by
    refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) (le_trans ?_
      (HopfIdeal.le_quotientPointsSubgroup_vanishingIdeal P))
    refine CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ (HopfIdeal.map_le_iff.mpr
      fun x hx ↦ (mem_definingHopfIdeal k (n + 1) x).mp (hBD hx)) _
  have hJP : CommHopfAlgCat.quotientPointsSubgroup _ J (CommAlgCat.of k k) ≤ P :=
    CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ hIJ _
  have : Group.IsSolvable (WithConv (CommHopfAlgCat.quotient _ B →ₐ[k] k)) :=
    hB.geometricallySolvable.isSolvable
  have : Group.IsSolvable (CommHopfAlgCat.quotientPointsSubgroup _ B (CommAlgCat.of k k)) :=
    Group.isSolvable_of_surjective (MonoidHom.rangeRestrict_surjective _)
  have : Group.IsSolvable P := isSolvable_quotientPointsSubgroup_map B
  obtain ⟨w, -, hw⟩ := GeneralLinear.exists_antitone_eq_weightParabolicDefiningHopfIdeal hJU
  have hJ : HopfIdeal.IsBorelCandidate k
      (FiniteTypeCommHopfAlgCat.of k (GeneralLinear.coordinateHopfAlgebra k (n + 1))) J := by
    rw [hw]
    refine .mk (GeneralLinear.smoothCommHopfAlgProperty_weightParabolicCoordinateHopfAlgebra k w)
      (GeneralLinear.geometricallyConnectedCommHopfAlgProperty_weightParabolicCoordinateHopfAlgebra
        k w) ?_
    rw [← hw]
    have := Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hJP)
    have : Group.IsSolvable (WithConv (CommHopfAlgCat.quotient
        (GeneralLinear.coordinateHopfAlgebra k (n + 1)) J →ₐ[k] k)) :=
      Group.isSolvable_of_isSolvable_injective (G' := CommHopfAlgCat.quotientPointsSubgroup
        (GeneralLinear.coordinateHopfAlgebra k (n + 1)) J (CommAlgCat.of k k))
        (MonoidHom.ofInjective
          (CommHopfAlgCat.quotientPointsHom_injective _ J (CommAlgCat.of k k))).injective
    exact geometricallySolvablePointsCommHopfAlgProperty_of_isAlgClosed _
  have hUJ := ((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp
    (GeneralLinear.UpperTriangular.isBorelOverAlgClosed_definingHopfIdeal k (n + 1))).2.2 hJ hJU
  exact (HopfIdeal.le_vanishingIdeal_iff P _).mp hUJ

variable (k n)

/-- **The upper-triangular subgroup of `PGLₙ₊₁` is a Borel subgroup over an algebraically closed
field.** -/
theorem isBorelOverAlgClosed_definingHopfIdeal [IsAlgClosed k] :
    HopfIdeal.IsBorelOverAlgClosed k
      (FiniteTypeCommHopfAlgCat.of k (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) k))
      (definingHopfIdeal k (n + 1)) := by
  obtain ⟨B, hBD, hB⟩ :=
    HopfIdeal.exists_minimal_isBorelCandidate_le _ (isBorelCandidate_definingHopfIdeal k (n + 1))
  suffices definingHopfIdeal k (n + 1) ≤ B by
    rw [HopfIdeal.isBorelOverAlgClosed_iff, le_antisymm this hBD]
    exact ⟨inferInstance, hB⟩
  have : IsReduced (CommHopfAlgCat.quotient
      (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) k) B) :=
    ((smoothCommHopfAlgProperty_iff_geometricallyReduced k _).mp hB.prop.smooth).isReduced
  refine HopfIdeal.le_of_quotientPointsSubgroup_le (K := k) fun q hq ↦ ?_
  obtain ⟨g, rfl⟩ := ProjectiveGeneralLinear.mapPointsFunctor_conjugationMap_app_surjective
    (n + 1) k q
  have hg := quotientPointsSubgroup_map_le hB.prop hBD
    ((CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff _ B _ g).mpr hq)
  refine (CommHopfAlgCat.mem_quotientPointsSubgroup_map_iff _ (definingHopfIdeal k (n + 1)) _
    g).mp (CommHopfAlgCat.quotientPointsSubgroup_le_of_le _ (HopfIdeal.map_le_iff.mpr
      fun x hx ↦ (mem_definingHopfIdeal k (n + 1) x).mp hx) _ hg)

/-- The base change of the projective upper-triangular subgroup along `k → K` is contained in the
projective upper-triangular subgroup over `K`. -/
private theorem conjugationMap_coordinateHopfAlgebraBaseChangeIso_mem (K : Type u) [Field K]
    [Algebra k K] {x : CommHopfAlgCat.baseChange (K := K)
      (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) k)}
    (hx : x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal k (n + 1))) :
    (ProjectiveGeneralLinear.conjugationMap (n + 1) K).hom
        ((ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso (n + 1) k K).hom.hom x) ∈
      GeneralLinear.UpperTriangular.definingHopfIdeal K (n + 1) := by
  let c := CommHopfAlgCat.baseChangeMap (K := K)
    (ProjectiveGeneralLinear.conjugationMap (n + 1) k)
  have hc : c.hom x ∈ CommHopfAlgCat.baseChangeHopfIdeal (K := K)
      (GeneralLinear.UpperTriangular.definingHopfIdeal k (n + 1)) := by
    have h := CommHopfAlgCat.baseChangeHopfIdeal_toIdeal_le_ker_baseChangeMap (K := K)
      (definingHopfIdeal k (n + 1)) (restriction k (n + 1)) (HopfIdeal.ker_toIdeal _).le
      (HopfIdeal.mem_toIdeal.mpr hx)
    rw [restriction_def, GeneralLinear.UpperTriangular.coordinateMap_def,
      CommHopfAlgCat.baseChangeMap_comp] at h
    exact (CommHopfAlgCat.mem_baseChangeHopfIdeal_iff _ _).mpr h
  have h := ConcreteCategory.congr_hom
    (ProjectiveGeneralLinear.baseChangeMap_conjugationMap_comp (n + 1) k K) x
  rw [← GeneralLinear.UpperTriangular.map_baseChangeHopfIdeal_definingHopfIdeal k K]
  exact h ▸ HopfIdeal.mem_map_of_mem _ hc

/-- **The upper-triangular subgroup of `PGLₙ₊₁` is a Borel subgroup over every field**: it is smooth
and has Borel geometric fibers. -/
theorem isBorelOver_definingHopfIdeal :
    HopfIdeal.IsBorelOver k (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) k)
      (definingHopfIdeal k (n + 1)) := by
  refine .mk inferInstance fun K _ _ _ ↦ ?_
  let φ := ProjectiveGeneralLinear.coordinateHopfAlgebraBaseChangeIso (n + 1) k K
  let e : FiniteTypeCommHopfAlgCat.baseChange (K := K) (FiniteTypeCommHopfAlgCat.of k
        (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) k)) ≅
      FiniteTypeCommHopfAlgCat.of K (ProjectiveGeneralLinear.coordinateHopfAlgebra (n + 1) K) :=
    ObjectProperty.isoMk _ φ
  let I := CommHopfAlgCat.baseChangeHopfIdeal (K := K) (definingHopfIdeal k (n + 1))
  have hB := (isBorelOverAlgClosed_definingHopfIdeal K n).comapOfIso e
  -- One inclusion is formal, and the base change of `I` is still a Borel candidate.
  have hle : I ≤ (definingHopfIdeal K (n + 1)).comapOfSurjective
      (FiniteTypeCommHopfAlgCat.toBialgHom e.hom) (ConcreteCategory.bijective_of_isIso e.hom).2 :=
    fun x hx ↦ HopfIdeal.mem_comapOfSurjective.mpr <| (mem_definingHopfIdeal K (n + 1) _).mpr <|
      conjugationMap_coordinateHopfAlgebraBaseChangeIso_mem k n K hx
  have hI := (isBorelCandidate_definingHopfIdeal k (n + 1)).baseChange (K := K)
  rwa [le_antisymm (((HopfIdeal.isBorelOverAlgClosed_iff _ _ _).mp hB).2.2 hI hle) hle] at hB

end TauCeti.ProjectiveGeneralLinear.UpperTriangular

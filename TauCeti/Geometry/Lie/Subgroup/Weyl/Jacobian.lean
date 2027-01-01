/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.Subgroup.Weyl.Density
import TauCeti.Geometry.Lie.Adjoint.InvariantForm
import TauCeti.Geometry.Lie.Subgroup.Commutative
import TauCeti.LinearAlgebra.BilinearForm.Isometry.DetSubId

/-!
# The Weyl density as a determinant on the Lie algebra

Let `K` be a commutative subgroup of a compact Lie group `G`. Translated back to the identity, the
derivative of the conjugation map `(gK, t) ↦ g t g⁻¹` sends `X ∈ 𝔤 ⧸ 𝔨` and `Y ∈ 𝔨` to
`Ad g (Ad t⁻¹ X - X + Y)` (`Subgroup.mfderiv_cosetConj`). For a projection `P` of `𝔤` onto `𝔨`,
which splits `𝔤` into `𝔤 ⧸ 𝔨` and `𝔨`, this is the endomorphism `Ad g ∘ (Ad t⁻¹ - 1 + P)` of `𝔤`.
Its absolute determinant is the Weyl density `TauCeti.Lie.weylDensity K t`. If `G` and `K` are
connected, the determinant itself is the Weyl density, so it is nonnegative. These statements are
about the endomorphism; the Weyl integration formula needs them for the change of variables along
the conjugation map.

## Main results

* `TauCeti.Lie.abs_det_Ad_comp_eq_weylDensity`: the absolute determinant of
  `Ad g ∘ (Ad t⁻¹ - 1 + P)` is the Weyl density.
* `TauCeti.Lie.weylDensity_eq_det`: for a connected commutative subgroup of a compact Lie group, the
  Weyl density is the determinant of `Ad t⁻¹ - 1` on `𝔤 ⧸ 𝔨`, without the absolute value.
* `TauCeti.Lie.det_Ad_comp_eq_weylDensity`: if the compact Lie group is connected too, the
  determinant of `Ad g ∘ (Ad t⁻¹ - 1 + P)` is the Weyl density, without the absolute value.

## References

* T. Bröcker and T. tom Dieck, *Representations of Compact Lie Groups*, Springer GTM 98 (1985),
  Chapter IV, §1.
-/

public section

noncomputable section

namespace TauCeti.Lie

open Set
open scoped ContDiff Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G]
  [FiniteDimensional ℝ E] [LieGroup I ∞ G] [T2Space G]

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField
attribute [local instance] ContMDiffMul.boundarylessManifold

noncomputable local instance : FiniteDimensional ℝ (LeftInvariantDerivation I G) :=
  finiteDimensional_leftInvariantDerivation
    (ContMDiffMul.isInteriorPoint (I := I) (n := ∞) (by simp) (1 : G))

variable {K : Subgroup G} [IsMulCommutative K]

/-- **The absolute determinant of `Ad g ∘ (Ad t⁻¹ - 1 + P)` is the Weyl density**, for a commutative
subgroup `K` of a compact Lie group, `t ∈ K` and a projection `P` of `𝔤` onto the Lie algebra `𝔨` of
`K`. The motivation is `Subgroup.mfderiv_cosetConj`: splitting `𝔤` by `P`, this endomorphism has the
form of the derivative of the conjugation map there. -/
theorem abs_det_Ad_comp_eq_weylDensity [CompactSpace G]
    {P : LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G}
    (hP : ∀ X, P X ∈ lieSubalgebraOfSubgroup (I := I) K)
    (hPK : ∀ X ∈ lieSubalgebraOfSubgroup (I := I) K, P X = X) (g : G) (t : K) :
    |LinearMap.det ((Ad (I := I) g).toLinearEquiv.toLinearMap ∘ₗ
      ((Ad (I := I) ((t : G)⁻¹)).toLinearEquiv.toLinearMap - LinearMap.id + P))| =
        weylDensity (I := I) K t := by
  rw [LinearMap.det_comp, abs_mul, abs_det_Ad, one_mul, weylDensity_def]
  refine congrArg _ (LinearMap.det_add_eq_det_mapQ (fun X hX ↦ ?_) hP hPK _)
  exact sub_eq_zero.2 (Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (K.inv_mem t.property) hX)

/-- **The Weyl density without the absolute value.** For a connected commutative subgroup
`K` of a compact Lie group, the endomorphism `Ad t⁻¹ - 1` of `𝔤 ⧸ 𝔨` has nonnegative determinant, so
this determinant is the Weyl density. -/
theorem weylDensity_eq_det [CompactSpace G] (hK : IsPreconnected (K : Set G)) (t : K) :
    weylDensity (I := I) K t =
      LinearMap.det (Submodule.mapQ _ _
        ((Ad (I := I) ((t : G)⁻¹)).toLinearEquiv.toLinearMap - LinearMap.id)
        (lieSubalgebraOfSubgroup_le_comap_Ad_sub_id
          (Subgroup.le_normalizer (K.inv_mem t.property)))) := by
  obtain ⟨B, -, hpos, hB⟩ := exists_posDef_forall_isIsometry_Ad I G
  rw [weylDensity_def]
  exact abs_of_nonneg ((hB _).det_mapQ_sub_id_nonneg hpos
    (fun X hX ↦ Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (K.inv_mem t.property) hX)
    (det_Ad_pos hK (K.inv_mem t.property)) _)

/-- **The determinant of `Ad g ∘ (Ad t⁻¹ - 1 + P)` is the Weyl density**, without the absolute
value, for a connected commutative subgroup `K` of a compact connected Lie group, `t ∈ K` and a
projection `P` of `𝔤` onto the Lie algebra `𝔨` of `K`. In particular, this determinant is
nonnegative. -/
theorem det_Ad_comp_eq_weylDensity [CompactSpace G] [PreconnectedSpace G]
    (hK : IsPreconnected (K : Set G))
    {P : LeftInvariantDerivation I G →ₗ[ℝ] LeftInvariantDerivation I G}
    (hP : ∀ X, P X ∈ lieSubalgebraOfSubgroup (I := I) K)
    (hPK : ∀ X ∈ lieSubalgebraOfSubgroup (I := I) K, P X = X) (g : G) (t : K) :
    LinearMap.det ((Ad (I := I) g).toLinearEquiv.toLinearMap ∘ₗ
      ((Ad (I := I) ((t : G)⁻¹)).toLinearEquiv.toLinearMap - LinearMap.id + P)) =
        weylDensity (I := I) K t := by
  have hg : 0 < LinearMap.det (Ad (I := I) g).toLinearEquiv.toLinearMap :=
    det_Ad_pos (K := ⊤) (by simpa using isPreconnected_univ) (Subgroup.mem_top g)
  rw [LinearMap.det_comp, ← abs_of_pos hg, abs_det_Ad, one_mul, weylDensity_eq_det hK]
  exact LinearMap.det_add_eq_det_mapQ (fun X hX ↦ sub_eq_zero.2
    (Ad_apply_eq_self_of_mem_lieSubalgebraOfSubgroup (K.inv_mem t.property) hX)) hP hPK _

end TauCeti.Lie

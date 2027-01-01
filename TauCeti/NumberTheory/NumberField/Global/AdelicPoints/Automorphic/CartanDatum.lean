/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.SmoothConnected
public import TauCeti.Geometry.Lie.RealReductive.TraceForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CuspForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
import TauCeti.Analysis.Matrix.Cartan.Closed.Conjugation
import TauCeti.Geometry.Lie.RealReductive.Matrix
import TauCeti.Geometry.Lie.RealReductive.MaximalCompact
import TauCeti.Geometry.Lie.RealReductive.Pi

/-!
# Cartan data at infinity for automorphic forms

Let `G` be a smooth affine group over a number field `K` whose groups of points `G(K_w)` at the
infinite places are real reductive. The space of automorphic forms on `G(K) \ G(𝔸_K)` depends on a
maximal compact subgroup `K_w` of each `G(K_w)`, chosen in `TauCeti.AdelicPoints.AutomorphicData`.

* The product `K_∞ = ∏_w K_w` is the fixed subgroup of a reductive Cartan datum of the real Lie
  group `∏_w G(K_w)`
  (`TauCeti.AdelicPoints.AutomorphicData.exists_reductiveCartanDatum_fixedSubgroup_eq`).
* Two choices are conjugate
  (`TauCeti.AdelicPoints.AutomorphicData.exists_compactSubgroup_eq_conj_smul`), so right translation
  by an element of `∏_w G(K_w)` carries the automorphic forms for one choice onto those for the
  other (`TauCeti.AdelicPoints.AutomorphicData.exists_map_rightTranslate_automorphicForms_eq`), and
  likewise for cusp forms
  (`TauCeti.AdelicPoints.AutomorphicData.exists_map_rightTranslate_cuspForms_eq`).

The hypothesis on the groups `G(K_w)` holds for `G = GL_n`
(`TauCeti.AdelicPoints.isRealReductive_infiniteLocalPoints_generalLinear`).

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open NumberField Matrix Matrix.GeneralLinearGroup TauCeti.CommHopfAlgCat
open scoped ContDiff Manifold NumberField Pointwise NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology TauCeti.Lie

universe u

/-! ### The general linear group -/

/-- **The points of `GL_n` at an infinite place are a real reductive group.** -/
theorem isRealReductive_infiniteLocalPoints_generalLinear {K : Type*} [Field K] (n : ℕ)
    (w : InfinitePlace K) :
    IsRealReductive 𝓘(ℝ, ModelSpace K (GeneralLinear.coordinateHopfAlgebra K n) w.Completion)
      (InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w) := by
  have h (𝕜 : Type) [RCLike 𝕜] (e : w.Completion ≃+* 𝕜) (he : Continuous e)
      (he' : Continuous e.symm) :
      Nonempty (FiniteCartanMatrixModel
        (InfiniteLocalPoints K (GeneralLinear.coordinateHopfAlgebra K n) w)) :=
    let f : GL (Fin n) w.Completion ≃ₜ* GL (Fin n) 𝕜 :=
      { mapEquiv (Fin n) e with
        continuous_toFun := Continuous.units_map _ (continuous_id.matrix_map he)
        continuous_invFun := Continuous.units_map _ (continuous_id.matrix_map he') }
    (FiniteCartanMatrixModel.nonempty_generalLinearGroup 𝕜 (Fin n)).map fun M ↦
      M.congr ((GeneralLinear.pointsContinuousMulEquiv n).trans f).symm
  refine isRealReductive_iff_nonempty_finiteCartanMatrixModel.2 ?_
  obtain hw | hw := w.isReal_or_isComplex
  · exact h ℝ (InfinitePlace.Completion.ringEquivRealOfIsReal hw)
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).continuous
      (InfinitePlace.Completion.isometryEquivRealOfIsReal hw).symm.continuous
  · exact h ℂ (InfinitePlace.Completion.ringEquivComplexOfIsComplex hw)
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).continuous
      (InfinitePlace.Completion.isometryEquivComplexOfIsComplex hw).symm.continuous

namespace AutomorphicData

section

variable {K H : Type u} [Field K] [NumberField K] [CommRing H] [HopfAlgebra K H]
  [Algebra.Smooth K H]

/-- **The chosen maximal compact subgroup at infinity is the fixed subgroup of a Cartan datum.** If
the groups `G(K_w)` at the infinite places are real reductive, there is a reductive Cartan datum of
`∏_w G(K_w)` whose fixed subgroup is `K_∞`. -/
theorem exists_reductiveCartanDatum_fixedSubgroup_eq (d : AutomorphicData K H)
    (hG : ∀ w, IsRealReductive 𝓘(ℝ, ModelSpace K H w.Completion) (InfiniteLocalPoints K H w)) :
    ∃ D : ReductiveCartanDatum (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w),
      D.fixedSubgroup = d.compactSubgroupAtInfinity :=
  (IsRealReductive.pi hG).maximal_isCompact_iff_exists_reductiveCartanDatum.1
    d.maximal_isCompact_compactSubgroupAtInfinity

/-- Any two choices of maximal compact subgroups at infinity are conjugate, if the groups `G(K_w)`
at the infinite places are real reductive. -/
theorem exists_compactSubgroup_eq_conj_smul (d d' : AutomorphicData K H)
    (hG : ∀ w, IsRealReductive 𝓘(ℝ, ModelSpace K H w.Completion) (InfiniteLocalPoints K H w)) :
    ∃ y : ∀ w, InfiniteLocalPoints K H w,
      ∀ w, d'.compactSubgroup w = MulAut.conj (y w) • d.compactSubgroup w := by
  choose y hy using fun w ↦ (hG w).exists_eq_conj_smul_of_maximal_isCompact
    (d.maximal_isCompact_compactSubgroup w) (d'.maximal_isCompact_compactSubgroup w)
  exact ⟨y, hy⟩

/-- **Independence of all choices, up to translation.** If the groups `G(K_w)` at the infinite
places are real reductive, the spaces of automorphic forms for any two data are right translates of
each other, by an element of `∏_w G(K_w)`. -/
theorem exists_map_rightTranslate_automorphicForms_eq (d d' : AutomorphicData K H)
    (hG : ∀ w, IsRealReductive 𝓘(ℝ, ModelSpace K H w.Completion) (InfiniteLocalPoints K H w)) :
    ∃ y : ∀ w, InfiniteLocalPoints K H w,
      d.automorphicForms.map (adelicSmoothFunctions.rightTranslate (infinitePointsModel K H)
        (∀ w, InfiniteLocalPoints K H w) (FiniteAdelicPoints (𝓞 K) K H) (y, 1)) =
          d'.automorphicForms :=
  (d.exists_compactSubgroup_eq_conj_smul d' hG).imp fun y hy ↦
    map_rightTranslate_automorphicForms (y, 1) hy

end

/-- **Independence of all choices, up to translation.** If the groups `G(K_w)` at the infinite
places are real reductive, the spaces of cusp forms for any two data are right translates of each
other, by an element of `∏_w G(K_w)`. -/
theorem exists_map_rightTranslate_cuspForms_eq {K : Type u} [Field K] [NumberField K]
    {G : FiniteTypeCommHopfAlgCat.{u, u} K} [Algebra.Smooth K G]
    (d d' : AutomorphicData K G)
    (hG : ∀ w, IsRealReductive 𝓘(ℝ, ModelSpace K G w.Completion) (InfiniteLocalPoints K G w)) :
    ∃ y : ∀ w, InfiniteLocalPoints K G w,
      d.cuspForms.map (adelicSmoothFunctions.rightTranslate (infinitePointsModel K G)
        (∀ w, InfiniteLocalPoints K G w) (FiniteAdelicPoints (𝓞 K) K G) (y, 1)) = d'.cuspForms :=
  (d.exists_compactSubgroup_eq_conj_smul d' hG).imp fun y hy ↦
    map_rightTranslate_cuspForms (y, 1) hy

end AutomorphicData

end TauCeti.AdelicPoints

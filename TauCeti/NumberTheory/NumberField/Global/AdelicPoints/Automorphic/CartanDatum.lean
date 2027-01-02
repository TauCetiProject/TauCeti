/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.LinearlyReductive
public import TauCeti.Geometry.Lie.RealReductive.InvariantForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.CuspForm
public import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.Automorphic.Form
import TauCeti.Geometry.Lie.RealReductive.MaximalCompact
import TauCeti.Geometry.Lie.RealReductive.Pi
import TauCeti.NumberTheory.NumberField.Global.AdelicPoints.InfinitePoints.RealReductive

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

The hypothesis on the groups `G(K_w)` holds for every linearly reductive group `G`
(`TauCeti.AdelicPoints.isRealReductive_infiniteLocalPoints`), in particular for every connected
reductive group (`TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`). For these groups the
Cartan datum with fixed subgroup `K_∞` therefore exists without further hypotheses, see
`exists_reductiveCartanDatum_fixedSubgroup_eq_of_isLinearlyReductive` in the namespace
`TauCeti.AdelicPoints.AutomorphicData`.

## References

* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*,
  Proc. Sympos. Pure Math. 33, Part 1 (1979), §4.
-/

public section

noncomputable section

open NumberField TauCeti.CommHopfAlgCat
open scoped ContDiff Manifold NumberField Pointwise NumberField.InfinitePlace.Completion

namespace TauCeti.AdelicPoints

open PointTopology TauCeti.Lie

universe u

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

/-- **The chosen maximal compact subgroup at infinity of a linearly reductive group is the fixed
subgroup of a Cartan datum.** This applies to every connected reductive group over a number field,
by `TauCeti.reductiveCommHopfAlgProperty.linearlyReductive`. -/
theorem exists_reductiveCartanDatum_fixedSubgroup_eq_of_isLinearlyReductive
    (d : AutomorphicData K H) (hH : Coalgebra.IsLinearlyReductive.{u, u, u} K H) :
    ∃ D : ReductiveCartanDatum (infinitePointsModel K H) (∀ w, InfiniteLocalPoints K H w),
      D.fixedSubgroup = d.compactSubgroupAtInfinity :=
  d.exists_reductiveCartanDatum_fixedSubgroup_eq fun w ↦ isRealReductive_infiniteLocalPoints hH w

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

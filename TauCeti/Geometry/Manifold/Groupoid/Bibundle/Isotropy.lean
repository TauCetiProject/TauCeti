/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Groupoid.Bibundle.Morita
public import TauCeti.Geometry.Manifold.Groupoid.Bibundle
public import TauCeti.Geometry.Manifold.Groupoid.Isotropy.Basic

/-!
# Isotropy Lie groups of a smooth biprincipal bibundle

Let Lie groupoids `C` and `D` act smoothly on smooth maps `p : X → C` and `q : X → D` from a
manifold `X`, by commuting actions (`TauCeti.GroupoidAction.IsBibundle p q`), such that the
action of `C` is smoothly principal over `q` and the action of `D` is smoothly principal over `p`
(`TauCeti.IsPrincipalLieGroupoidAction`): a smooth Morita equivalence between `C` and `D`.

At every point `x` of `X` the bibundle identifies the isotropy group of `C` at `p x` with the
isotropy group of `D` at `q x`, an isotropy arrow `g` corresponding to the unique isotropy arrow
`k` with `k · (g · x) = x` (`TauCeti.GroupoidAction.IsBibundle.isotropyMulEquiv`). Both isotropy
groups are Lie groups, with the constant-rank level atlases
`TauCeti.IsLieGroupoid.isotropyChartedSpace`. This file shows that the identification is smooth
(`TauCeti.GroupoidAction.IsBibundle.contMDiff_isotropyMulEquiv`): the arrow `k` is the division
map of the principal action of `D`, applied to the points `g · x` and `x`, and the division map of
a smooth principal action depends smoothly on smooth families of points
(`TauCeti.IsPrincipalLieGroupoidAction.contMDiff_div_comp`). Its inverse is the identification of
the bibundle read in the opposite order, smooth for the same reason. So the identification is an
isomorphism of Lie groups, a diffeomorphism which is a group isomorphism
(`TauCeti.GroupoidAction.IsBibundle.isotropyDiffeomorph`): Morita equivalent Lie groupoids have
isomorphic isotropy Lie groups at corresponding points.

The orbit spaces correspond as well. The base maps `p` and `q` of the two principal actions are
surjective submersions, hence open quotient maps
(`TauCeti.IsPrincipalLieGroupoidAction.isOpenQuotientMap`), so the coarse spaces of `C` and `D`
are homeomorphic by `TauCeti.GroupoidAction.IsBibundle.isomorphismClassesHomeomorph`.

## Main definitions

* `TauCeti.GroupoidAction.IsBibundle.isotropyDiffeomorph`: the isomorphism of isotropy Lie groups
  at corresponding points of a smooth biprincipal bibundle.

## Main results

* `TauCeti.GroupoidAction.IsBibundle.contMDiff_isotropyMulEquiv`: the isomorphism of isotropy
  groups of a smooth biprincipal bibundle is smooth.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Studies in
  Advanced Mathematics 91, Cambridge University Press, 2003, Section 5.4 (Morita equivalent Lie
  groupoids have isomorphic isotropy Lie groups).
-/

public section

noncomputable section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

namespace GroupoidAction

namespace IsBibundle

variable {E H E' H' F G F' G' EX HX : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [J.Boundaryless]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace G]
  {I' : ModelWithCorners ℝ F G} [I'.Boundaryless]
  [NormedAddCommGroup F'] [NormedSpace ℝ F'] [FiniteDimensional ℝ F'] [TopologicalSpace G']
  {J' : ModelWithCorners ℝ F' G'} [J'.Boundaryless]
  [NormedAddCommGroup EX] [NormedSpace ℝ EX] [FiniteDimensional ℝ EX] [TopologicalSpace HX]
  {K : ModelWithCorners ℝ EX HX} [K.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C]
  {D : Type*} [Category D] [IsGroupoid D]
  [TopologicalSpace D] [ChartedSpace G D] [IsManifold I' ∞ D]
  [TopologicalSpace (Quiver.Total D)] [ChartedSpace G' (Quiver.Total D)]
  [IsManifold J' ∞ (Quiver.Total D)] [IsLieGroupoid I' J' D]
  {X : Type*} [TopologicalSpace X] [ChartedSpace HX X] [IsManifold K ∞ X]
  {p : X → C} {q : X → D} [GroupoidAction C p] [GroupoidAction D q]
  (hb : IsBibundle p q)
include hb

/-- **The isomorphism of isotropy groups of a smooth biprincipal bibundle is smooth**, for the
constant-rank level atlases of the isotropy groups at `p x` and at `q x`. Only the action of `D`
needs to be smoothly principal. -/
theorem contMDiff_isotropyMulEquiv (hC : IsPrincipal p q)
    (hD : IsPrincipalLieGroupoidAction J' K I q p) (x : X) [IsLieGroupoidAction I J K p] :
    letI := IsLieGroupoid.isotropyChartedSpace I J (p x)
    letI := IsLieGroupoid.isotropyChartedSpace I' J' (q x)
    ContMDiff
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - IsLieGroupoid.anchorRank I J
        (p x)) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ F' - finrank ℝ F) → ℝ) - IsLieGroupoid.anchorRank I' J'
        (q x)) → ℝ) ∞
      (hb.isotropyMulEquiv hC hD.isPrincipal x) := by
  let := IsLieGroupoid.isotropyChartedSpace I J (p x)
  let := IsLieGroupoid.isotropyChartedSpace I' J' (q x)
  refine (IsLieGroupoid.contMDiff_isotropy_iff I' J' (q x) le_rfl).2 ?_
  simp only [arrow_isotropyMulEquiv_apply]
  -- The image of `g` is the arrow of `D` carrying `g · x` to `x`, a smooth function of `g`.
  exact hD.contMDiff_div_comp le_rfl
    ((IsLieGroupoid.contMDiff_isotropyArrow I J (p x)).groupoidAct I J le_rfl contMDiff_const _)
    contMDiff_const _

variable (hC : IsPrincipalLieGroupoidAction J K I' p q)
  (hD : IsPrincipalLieGroupoidAction J' K I q p) (x : X)

/-- **A smooth biprincipal bibundle identifies the isotropy Lie groups.** At every point `x`, the
isomorphism of isotropy groups `TauCeti.GroupoidAction.IsBibundle.isotropyMulEquiv` from `C` at
`p x` to `D` at `q x` is a diffeomorphism for their constant-rank level atlases
(`TauCeti.GroupoidAction.IsBibundle.coe_isotropyDiffeomorph`). -/
def isotropyDiffeomorph [IsLieGroupoidAction I J K p] [IsLieGroupoidAction I' J' K q] :
    letI := IsLieGroupoid.isotropyChartedSpace I J (p x)
    letI := IsLieGroupoid.isotropyChartedSpace I' J' (q x)
    Diffeomorph
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - IsLieGroupoid.anchorRank I J
        (p x)) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ F' - finrank ℝ F) → ℝ) - IsLieGroupoid.anchorRank I' J'
        (q x)) → ℝ)
      (Isotropy C (p x)) (Isotropy D (q x)) ∞ :=
  letI := IsLieGroupoid.isotropyChartedSpace I J (p x)
  letI := IsLieGroupoid.isotropyChartedSpace I' J' (q x)
  { toEquiv := (hb.isotropyMulEquiv hC.isPrincipal hD.isPrincipal x).toEquiv
    contMDiff_toFun := hb.contMDiff_isotropyMulEquiv hC.isPrincipal hD x
    contMDiff_invFun := by
      have h := hb.symm.contMDiff_isotropyMulEquiv (J := J') (I' := I) hD.isPrincipal hC x
      rw [← isotropyMulEquiv_symm] at h
      exact h }

/-- The underlying map of the isotropy diffeomorphism is the isomorphism of isotropy groups. -/
@[simp]
theorem coe_isotropyDiffeomorph [IsLieGroupoidAction I J K p] [IsLieGroupoidAction I' J' K q] :
    letI := IsLieGroupoid.isotropyChartedSpace I J (p x)
    letI := IsLieGroupoid.isotropyChartedSpace I' J' (q x)
    ⇑(hb.isotropyDiffeomorph hC hD x) = hb.isotropyMulEquiv hC.isPrincipal hD.isPrincipal x :=
  (rfl)

/-- The inverse of the isotropy diffeomorphism is the isotropy diffeomorphism of the bibundle read
in the opposite order. -/
@[simp]
theorem isotropyDiffeomorph_symm [IsLieGroupoidAction I J K p] [IsLieGroupoidAction I' J' K q] :
    letI := IsLieGroupoid.isotropyChartedSpace I J (p x)
    letI := IsLieGroupoid.isotropyChartedSpace I' J' (q x)
    (hb.isotropyDiffeomorph hC hD x).symm = hb.symm.isotropyDiffeomorph hD hC x := by
  let := IsLieGroupoid.isotropyChartedSpace I J (p x)
  let := IsLieGroupoid.isotropyChartedSpace I' J' (q x)
  exact Diffeomorph.ext fun g ↦ congrFun (congrArg DFunLike.coe
    (hb.isotropyMulEquiv_symm hC.isPrincipal hD.isPrincipal x)) g

end IsBibundle

end GroupoidAction

end TauCeti

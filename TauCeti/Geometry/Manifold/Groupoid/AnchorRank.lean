/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Groupoid.Fibers
public import TauCeti.Geometry.Manifold.RegularValue.Rank
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# The anchor rank of a Lie groupoid

For a Lie groupoid `C` with object model `I` and arrow model `J`, the target map `t` restricted to
the source fibre `s⁻¹(x)` has constant rank. At an arrow `g` its rank is the dimension of
`dt(ker ds_g)` (`TauCeti.IsLieGroupoid.mfderivRank_target_sourceFiber`). Since `ker ds_g` and
`ker dt_g` have the same dimension, this equals the dimension of `ds(ker dt_g)`
(`TauCeti.IsLieGroupoid.finrank_map_ker_mfderiv_source_eq`), the rank of the source map on the
target fibre through `g` (`TauCeti.IsLieGroupoid.mfderivRank_source_targetFiber`). Left translation
by `g` carries the target fibre through the unit `1_x` diffeomorphically onto the target fibre
through `g` and preserves sources. So the rank at `g` is the rank at `1_x`, the **anchor rank**
`TauCeti.IsLieGroupoid.anchorRank I J x`, the dimension of `dt(ker ds)` at `1_x`
(`TauCeti.IsLieGroupoid.mfderivRank_target_sourceFiber_eq_anchorRank`). Right translation by `g`
then shows that the anchor rank is constant along orbits
(`TauCeti.IsLieGroupoid.anchorRank_eq_of_hom`). At every arrow `a`, the anchor rank at its source
and the dimension of `ker ds_a ⊓ ker dt_a` add up to the dimension of the source fibres
(`TauCeti.IsLieGroupoid.anchorRank_add_finrank_ker_inf_ker`).

## Main definitions

* `TauCeti.IsLieGroupoid.anchorRank I J x`: the dimension of `dt(ker ds)` at the unit `1_x`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), proof of Theorem 5.4.
-/

public section

open CategoryTheory Module
open scoped Manifold ContDiff

namespace TauCeti

namespace IsLieGroupoid

variable {E H E' H' : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E'] [TopologicalSpace H']
  (J : ModelWithCorners ℝ E' H') [J.Boundaryless]
  {C : Type*} [Category C] [IsGroupoid C]
  [TopologicalSpace C] [ChartedSpace H C] [IsManifold I ∞ C]
  [TopologicalSpace (Quiver.Total C)] [ChartedSpace H' (Quiver.Total C)]
  [IsManifold J ∞ (Quiver.Total C)]
  [IsLieGroupoid I J C]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsGroupoid C] [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C] in
/-- The **anchor rank** of a Lie groupoid at an object `x`: the dimension of the image under the
target differential `dt` of the source-vertical tangent space `ker ds` at the unit `1_x`. This is
the rank at `x` of the anchor `dt : ker ds → TC` of the Lie algebroid of `C`. -/
noncomputable def anchorRank (x : C) : ℕ :=
  finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).ker.map
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).toLinearMap)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [FiniteDimensional ℝ E'] [J.Boundaryless]
  [IsGroupoid C] [IsManifold I ∞ C] [IsManifold J ∞ (Quiver.Total C)] [IsLieGroupoid I J C] in
theorem anchorRank_def (x : C) :
    anchorRank I J x =
      finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).ker.map
        (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).toLinearMap) :=
  (rfl)

/-- At every arrow `a` of a Lie groupoid, the image of `ker ds_a` under `dt_a` and the image of
`ker dt_a` under `ds_a` have the same dimension, because `ker ds_a` and `ker dt_a` do. -/
theorem finrank_map_ker_mfderiv_source_eq (a : Quiver.Total C) :
    finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker.map
        (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).toLinearMap) =
      finrank ℝ ((mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).ker.map
        (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).toLinearMap) := by
  have h₁ := LinearMap.finrank_map_add_finrank_inf_ker
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).toLinearMap
    (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker
  have h₂ := LinearMap.finrank_map_add_finrank_inf_ker
    (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).toLinearMap
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).ker
  have h₃ := finrank_ker_mfderiv_source_add I J a
  have h₄ := finrank_ker_mfderiv_target_add I J a
  rw [inf_comm] at h₂
  omega

/-- The rank of the target map on the source fibre over `x` at an arrow `a` is the dimension of the
image of `ker ds_a` under `dt_a`. -/
theorem mfderivRank_target_sourceFiber (x : C) (a : {a : Quiver.Total C // a.left = x}) :
    letI := sourceFiberChartedSpace I J x
    mfderivRank 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a =
      finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a.val).ker.map
        (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a.val).toLinearMap) := by
  let := sourceFiberChartedSpace I J x
  have := isManifold_sourceFiber I J x
  have hval := ((isSmoothEmbedding_coe_sourceFiber I J x).contMDiff.mdifferentiable
    (by simp)) a
  have ht := (contMDiff_target I J C).mdifferentiable (by simp) a.val
  rw [mfderivRank_def, show (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) =
    Quiver.Total.right ∘ Subtype.val from rfl, mfderiv_comp a ht hval,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    ← range_mfderiv_coe_sourceFiber I J x a]

/-- The rank of the source map on the target fibre over `x` at an arrow `a` is the dimension of the
image of `ker dt_a` under `ds_a`. -/
theorem mfderivRank_source_targetFiber (x : C) (a : {a : Quiver.Total C // a.right = x}) :
    letI := targetFiberChartedSpace I J x
    mfderivRank 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun a : {a : Quiver.Total C // a.right = x} ↦ a.val.left) a =
      finrank ℝ ((mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a.val).ker.map
        (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a.val).toLinearMap) := by
  let := targetFiberChartedSpace I J x
  have := isManifold_targetFiber I J x
  have hval := ((isSmoothEmbedding_coe_targetFiber I J x).contMDiff.mdifferentiable
    (by simp)) a
  have hs := (contMDiff_source I J C).mdifferentiable (by simp) a.val
  rw [mfderivRank_def, show (fun a : {a : Quiver.Total C // a.right = x} ↦ a.val.left) =
    Quiver.Total.left ∘ Subtype.val from rfl, mfderiv_comp a hs hval,
    ContinuousLinearMap.toLinearMap_comp, LinearMap.range_comp,
    ← range_mfderiv_coe_targetFiber I J x a]

/-- **The target map has constant rank on every source fibre.** On the source fibre over `x`, the
rank of the target map at every arrow is the anchor rank at `x`. -/
theorem mfderivRank_target_sourceFiber_eq_anchorRank (x : C)
    (a : {a : Quiver.Total C // a.left = x}) :
    letI := sourceFiberChartedSpace I J x
    mfderivRank 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = anchorRank I J x := by
  obtain ⟨a, rfl⟩ := a
  let := targetFiberChartedSpace I J a.left
  let := targetFiberChartedSpace I J a.right
  -- Left translation by `a` carries the unit `1_{s(a)}` to `a` and preserves sources.
  have hcomp : (fun b : {b : Quiver.Total C // b.right = a.right} ↦ b.val.left) ∘
      leftMulDiffeomorph I J a =
        fun b : {b : Quiver.Total C // b.right = a.left} ↦ b.val.left := by
    ext b
    simp
  have h := Diffeomorph.mfderivRank_comp_diffeomorph
    (I := 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) (J := I) (leftMulDiffeomorph I J a) (by simp)
    (fun b : {b : Quiver.Total C // b.right = a.right} ↦ b.val.left)
    ⟨⟨a.left, a.left, 𝟙 a.left⟩, rfl⟩
  rw [hcomp, leftMulDiffeomorph_apply_unit, mfderivRank_source_targetFiber,
    mfderivRank_source_targetFiber] at h
  rw [mfderivRank_target_sourceFiber, finrank_map_ker_mfderiv_source_eq, ← h, anchorRank_def,
    finrank_map_ker_mfderiv_source_eq]

/-- **The anchor rank is constant along orbits**: an arrow `x ⟶ y` forces equal anchor ranks at
`x` and at `y`. -/
theorem anchorRank_eq_of_hom {x y : C} (f : x ⟶ y) : anchorRank I J y = anchorRank I J x := by
  let a : Quiver.Total C := ⟨x, y, f⟩
  let := sourceFiberChartedSpace I J a.left
  let := sourceFiberChartedSpace I J a.right
  -- Right translation by `a` carries the unit `1_{t(a)}` to `a` and preserves targets.
  have hcomp : (fun b : {b : Quiver.Total C // b.left = a.left} ↦ b.val.right) ∘
      rightMulDiffeomorph I J a =
        fun b : {b : Quiver.Total C // b.left = a.right} ↦ b.val.right := by
    ext b
    simp
  have h := Diffeomorph.mfderivRank_comp_diffeomorph
    (I := 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) (J := I) (rightMulDiffeomorph I J a) (by simp)
    (fun b : {b : Quiver.Total C // b.left = a.left} ↦ b.val.right)
    ⟨⟨a.right, a.right, 𝟙 a.right⟩, rfl⟩
  rw [hcomp, rightMulDiffeomorph_apply_unit, mfderivRank_target_sourceFiber_eq_anchorRank,
    mfderivRank_target_sourceFiber_eq_anchorRank] at h
  exact h

/-- At every arrow `a` of a Lie groupoid, the dimension of the image of `ker ds_a` under `dt_a`
and the dimension of `ker ds_a ⊓ ker dt_a` add up to `dim(arrows) - dim(objects)`, the dimension of
the source fibres. -/
theorem finrank_map_ker_mfderiv_source_add_finrank_ker_inf_ker (a : Quiver.Total C) :
    finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker.map
        (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).toLinearMap) +
        finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker ⊓
          (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).ker :
            Submodule ℝ (TangentSpace J a)) =
      finrank ℝ E' - finrank ℝ E := by
  have h₁ := LinearMap.finrank_map_add_finrank_inf_ker
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).toLinearMap
    (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker
  have h₂ := finrank_ker_mfderiv_source_add I J a
  omega

/-- At every arrow `a` of a Lie groupoid, the anchor rank at the source of `a` and the dimension of
`ker ds_a ⊓ ker dt_a` add up to `dim(arrows) - dim(objects)`, the dimension of the source fibres.
At an isotropy arrow `a` at `x` the intersection is the tangent space of the isotropy group
(`TauCeti.IsLieGroupoid.range_mfderiv_isotropyArrow`); at the unit `1_x` it is the kernel of the
anchor. -/
theorem anchorRank_add_finrank_ker_inf_ker (a : Quiver.Total C) :
    anchorRank I J a.left +
        finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) a).ker ⊓
          (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) a).ker :
            Submodule ℝ (TangentSpace J a)) =
      finrank ℝ E' - finrank ℝ E := by
  let := sourceFiberChartedSpace I J a.left
  rw [← finrank_map_ker_mfderiv_source_add_finrank_ker_inf_ker I J a,
    ← mfderivRank_target_sourceFiber_eq_anchorRank I J a.left ⟨a, rfl⟩,
    mfderivRank_target_sourceFiber]

end IsLieGroupoid

end TauCeti

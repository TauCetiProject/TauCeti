/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.ConstantRank.Level
public import TauCeti.Geometry.Manifold.Groupoid.Fibers
public import TauCeti.Geometry.Manifold.PullbackGroupoid
import TauCeti.Geometry.Manifold.SmoothEmbedding.Diffeomorph
import TauCeti.LinearAlgebra.Dimension.RankNullity

/-!
# Isotropy Lie groups of a Lie groupoid

The isotropy group `TauCeti.Isotropy C x` of a groupoid `C` at an object `x` consists of the total
arrows with source and target `x`. Its product `g * h` is `h ≫ g`, first `h` and then `g`, so that
it is isomorphic to Mathlib's automorphism group `CategoryTheory.Aut x`
(`TauCeti.Isotropy.mulEquivAut`). It carries the subspace topology of the total arrows.

For a Lie groupoid `C` with object model `I` and arrow model `J`, the isotropy group at `x` is the
level over `x` of the target map `t` restricted to the source fibre `s⁻¹(x)`. This restriction has
constant rank. At an arrow `g` its rank is the dimension of `dt(ker ds_g)`
(`TauCeti.IsLieGroupoid.mfderivRank_target_sourceFiber`). Since `ker ds_g` and `ker dt_g` have the
same dimension, this equals the dimension of `ds(ker dt_g)`, the rank of the source map on the
target fibre through `g`. Left translation by `g` carries the target fibre through the unit `1_x`
diffeomorphically onto the target fibre through `g` and preserves sources. So the rank at `g` is the
rank at `1_x`, the **anchor rank** `TauCeti.IsLieGroupoid.anchorRank I J x`, the dimension of
`dt(ker ds)` at `1_x` (`TauCeti.IsLieGroupoid.mfderivRank_target_sourceFiber_eq_anchorRank`).
Right translation by `g` then shows that the anchor rank is constant along orbits
(`TauCeti.IsLieGroupoid.anchorRank_eq_of_hom`). The anchor rank and the dimension of
`ker ds ⊓ ker dt` at `1_x` add up to the dimension of the source fibres
(`TauCeti.IsLieGroupoid.anchorRank_add_finrank_ker_inf_ker`).

The constant-rank level theorem `TauCeti.exists_constantRankFiber_smoothEmbedding` therefore makes
the isotropy group an embedded submanifold of the source fibre
(`TauCeti.IsLieGroupoid.isotropyChartedSpace`,
`TauCeti.IsLieGroupoid.isSmoothEmbedding_isotropyToSourceFiber`), tangent to the kernel of the
differential of `t` on the source fibre
(`TauCeti.IsLieGroupoid.range_mfderiv_isotropyToSourceFiber`). Its tangent space at `g` inside the
tangent space of the arrows is `ker ds_g ⊓ ker dt_g`
(`TauCeti.IsLieGroupoid.range_mfderiv_isotropyArrow`). It is closed in the source fibre, Hausdorff
and second-countable, and maps into it are smooth exactly when they are smooth into the arrows
(`TauCeti.IsLieGroupoid.contMDiff_isotropy_iff`). Composition and inversion of arrows are smooth,
so the isotropy group is a Lie group (`TauCeti.IsLieGroupoid.lieGroup_isotropy`). No
Hausdorffness of the total arrows is needed: the source fibres of a Lie groupoid are Hausdorff by
definition.

## Main definitions

* `TauCeti.Isotropy C x`: the isotropy group of `C` at `x`, with its group structure and topology.
* `TauCeti.Isotropy.mulEquivAut`: its isomorphism with `CategoryTheory.Aut x`.
* `TauCeti.IsLieGroupoid.anchorRank I J x`: the dimension of `dt(ker ds)` at the unit `1_x`.
* `TauCeti.IsLieGroupoid.isotropyChartedSpace I J x`: the constant-rank level atlas on the isotropy
  group at `x`.

## References

* I. Moerdijk and J. Mrčun, *Introduction to Foliations and Lie Groupoids*, Cambridge Stud. Adv.
  Math. 91, Cambridge University Press (2003), Theorem 5.4.
-/

public section

open CategoryTheory Function Module Topology
open scoped Manifold ContDiff

namespace TauCeti

/-! ### The isotropy group of a groupoid at an object -/

/-- The **isotropy group** of a category `C` at an object `x`: the total arrows of `C` whose
source and target are both `x`. Its product `g * h` is `h ≫ g`, first `h` and then `g`, as in
`CategoryTheory.Aut x`; Mathlib's `CategoryTheory.Groupoid.vertexGroup` on `x ⟶ x` uses the
opposite product. -/
@[ext]
structure Isotropy (C : Type*) [Category C] (x : C) where
  /-- The underlying total arrow. -/
  arrow : Quiver.Total C
  /-- The source of the arrow is `x`. -/
  left_eq : arrow.left = x
  /-- The target of the arrow is `x`. -/
  right_eq : arrow.right = x

namespace Isotropy

variable {C : Type*} [Category C] {x : C}

instance : One (Isotropy C x) :=
  ⟨⟨⟨x, x, 𝟙 x⟩, rfl, rfl⟩⟩

instance : Mul (Isotropy C x) :=
  ⟨fun g h ↦ ⟨h.arrow.comp g.arrow (h.right_eq.trans g.left_eq.symm),
    (Quiver.Total.comp_left _ _ _).trans h.left_eq,
    (Quiver.Total.comp_right _ _ _).trans g.right_eq⟩⟩

@[simp]
theorem arrow_one : (1 : Isotropy C x).arrow = ⟨x, x, 𝟙 x⟩ :=
  (rfl)

/-- The product `g * h` in the isotropy group is the composite `h ≫ g`. -/
@[simp]
theorem arrow_mul (g h : Isotropy C x) :
    (g * h).arrow = h.arrow.comp g.arrow (h.right_eq.trans g.left_eq.symm) :=
  (rfl)

variable [IsGroupoid C]

noncomputable instance : Inv (Isotropy C x) :=
  ⟨fun g ↦ ⟨⟨g.arrow.right, g.arrow.left, inv g.arrow.hom⟩, g.right_eq, g.left_eq⟩⟩

@[simp]
theorem arrow_inv (g : Isotropy C x) :
    g⁻¹.arrow = ⟨g.arrow.right, g.arrow.left, inv g.arrow.hom⟩ :=
  (rfl)

noncomputable instance : Group (Isotropy C x) where
  mul_assoc g h k := Isotropy.ext (Quiver.Total.comp_assoc _ _ _ _ _ _ _).symm
  one_mul g := by
    obtain ⟨⟨y, z, f⟩, hy, hz⟩ := g
    dsimp only at hy hz
    subst hy hz
    exact Isotropy.ext (by simp)
  mul_one g := by
    obtain ⟨⟨y, z, f⟩, hy, hz⟩ := g
    dsimp only at hy hz
    subst hy hz
    exact Isotropy.ext (by simp)
  inv_mul_cancel g := by
    obtain ⟨⟨y, z, f⟩, hy, hz⟩ := g
    dsimp only at hy hz
    subst hy hz
    exact Isotropy.ext (by simp)

/-- The isotropy group at `x` is the automorphism group `Aut x`: an arrow `g` with source and
target `x` is read as the automorphism `g : x ⟶ x`. -/
noncomputable def mulEquivAut (x : C) : Isotropy C x ≃* Aut x where
  toFun g := .of (asIso (Quiver.homOfEq g.arrow.hom g.left_eq g.right_eq))
  invFun e := ⟨⟨x, x, e.asIso.hom⟩, rfl, rfl⟩
  left_inv g := Isotropy.ext (Quiver.Total.mk_homOfEq _ _ _)
  right_inv e := by
    ext : 2
    simp
  map_mul' g h := by
    -- Compare both automorphisms as total arrows `x ⟶ x`.
    have key : (⟨x, x, Quiver.homOfEq (g * h).arrow.hom (g * h).left_eq (g * h).right_eq⟩ :
          Quiver.Total C) =
        ⟨x, x, Quiver.homOfEq h.arrow.hom h.left_eq h.right_eq ≫
          Quiver.homOfEq g.arrow.hom g.left_eq g.right_eq⟩ := by
      rw [Quiver.Total.mk_homOfEq, Quiver.Total.mk_homOfEq_comp_homOfEq, arrow_mul]
    refine Aut.ext (Iso.ext ?_)
    rw [Aut.mul_asIso, Iso.trans_hom]
    exact eq_of_heq (Quiver.Total.mk.inj key).2.2

@[simp]
theorem mulEquivAut_apply_asIso_hom (g : Isotropy C x) :
    (mulEquivAut x g).asIso.hom = Quiver.homOfEq g.arrow.hom g.left_eq g.right_eq :=
  (rfl)

@[simp]
theorem arrow_mulEquivAut_symm_apply (e : Aut x) :
    ((mulEquivAut x).symm e).arrow = ⟨x, x, e.asIso.hom⟩ :=
  (rfl)

end Isotropy

/-- The isotropy group carries the subspace topology of the total arrows. -/
instance {C : Type*} [Category C] [TopologicalSpace (Quiver.Total C)] {x : C} :
    TopologicalSpace (Isotropy C x) :=
  .induced Isotropy.arrow ‹_›

/-- The underlying arrow map embeds the isotropy group topologically into the total arrows. -/
theorem Isotropy.isEmbedding_arrow {C : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]
    {x : C} : IsEmbedding (Isotropy.arrow : Isotropy C x → Quiver.Total C) :=
  ⟨⟨rfl⟩, fun _ _ ↦ Isotropy.ext⟩

/-- An isotropy arrow at `x`, as an arrow of the source fibre over `x`. -/
def Isotropy.toSourceFiber {C : Type*} [Category C] {x : C} (g : Isotropy C x) :
    {a : Quiver.Total C // a.left = x} :=
  ⟨g.arrow, g.left_eq⟩

@[simp]
theorem Isotropy.coe_toSourceFiber {C : Type*} [Category C] {x : C} (g : Isotropy C x) :
    (g.toSourceFiber : Quiver.Total C) = g.arrow :=
  (rfl)

/-- The isotropy group at `x` is homeomorphic to the level over `x` of the target map on the source
fibre over `x`. -/
private def Isotropy.homeomorphLevel {C : Type*} [Category C] [TopologicalSpace (Quiver.Total C)]
    (x : C) : Isotropy C x ≃ₜ
      {a : {a : Quiver.Total C // a.left = x} // (fun a : {a : Quiver.Total C // a.left = x} ↦
        a.val.right) a = x} where
  toFun g := ⟨g.toSourceFiber, g.right_eq⟩
  invFun a := ⟨a.val.val, a.val.property, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (Isotropy.isEmbedding_arrow.continuous.subtype_mk _).subtype_mk _
  continuous_invFun := Isotropy.isEmbedding_arrow.continuous_iff.2
    (continuous_subtypeVal.comp continuous_subtypeVal)

/-! ### The rank of the target map on source fibres -/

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
  have hunit : leftMulDiffeomorph I J a ⟨⟨a.left, a.left, 𝟙 a.left⟩, rfl⟩ = ⟨a, rfl⟩ :=
    Subtype.ext ((coe_leftMulDiffeomorph_apply I J a _).trans (Quiver.Total.unit_comp a))
  have h := Diffeomorph.mfderivRank_comp_diffeomorph
    (I := 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ)) (J := I) (leftMulDiffeomorph I J a) (by simp)
    (fun b : {b : Quiver.Total C // b.right = a.right} ↦ b.val.left)
    ⟨⟨a.left, a.left, 𝟙 a.left⟩, rfl⟩
  rw [hcomp, hunit, mfderivRank_source_targetFiber, mfderivRank_source_targetFiber] at h
  rw [mfderivRank_target_sourceFiber, finrank_map_ker_mfderiv_source_eq, ← h, anchorRank,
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

/-- The anchor rank at `x` and the dimension of `ker ds ⊓ ker dt` at the unit `1_x` add up to
`dim(arrows) - dim(objects)`, the dimension of the source fibres. -/
theorem anchorRank_add_finrank_ker_inf_ker (x : C) :
    anchorRank I J x +
        finrank ℝ ((mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).ker ⊓
          (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).ker :
            Submodule ℝ (TangentSpace J (⟨x, x, 𝟙 x⟩ : Quiver.Total C))) =
      finrank ℝ E' - finrank ℝ E := by
  have h₁ := LinearMap.finrank_map_add_finrank_inf_ker
    (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).toLinearMap
    (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) ⟨x, x, 𝟙 x⟩).ker
  have h₂ := finrank_ker_mfderiv_source_add I J (⟨x, x, 𝟙 x⟩ : Quiver.Total C)
  rw [anchorRank]
  omega

/-! ### The isotropy Lie group -/

/-- The target map of a Lie groupoid is smooth on every source fibre. -/
theorem contMDiff_target_sourceFiber (x : C) :
    letI := sourceFiberChartedSpace I J x
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I ∞
      (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) :=
  letI := sourceFiberChartedSpace I J x
  (contMDiff_target I J C).comp (isSmoothEmbedding_coe_sourceFiber I J x).contMDiff

/-- The constant-rank level atlas on the level over `x` of the target map on the source fibre over
`x`. -/
@[instance_reducible]
private noncomputable def levelChartedSpace (x : C) :
    ChartedSpace (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x} :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  constantRankFiberChartedSpace (contMDiff_target_sourceFiber I J x).contMDiffOn isOpen_univ
    (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

private theorem isManifold_level (x : C) :
    letI := levelChartedSpace I J x
    IsManifold 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      ∞ {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x} :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  isManifold_constantRankFiber (contMDiff_target_sourceFiber I J x).contMDiffOn isOpen_univ
    (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

private theorem isSmoothEmbedding_coe_level (x : C) :
    letI := sourceFiberChartedSpace I J x
    letI := levelChartedSpace I J x
    Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) ∞
      (Subtype.val : {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x} → _) :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  isSmoothEmbedding_coe_constantRankFiber (contMDiff_target_sourceFiber I J x).contMDiffOn
    isOpen_univ (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

private theorem range_mfderiv_coe_level (x : C) :
    letI := sourceFiberChartedSpace I J x
    letI := levelChartedSpace I J x
    ∀ z : {a : {a : Quiver.Total C // a.left = x} //
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) a = x},
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Subtype.val z).range =
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
          (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) z.val).ker :=
  letI := sourceFiberChartedSpace I J x
  haveI := isManifold_sourceFiber I J x
  range_mfderiv_coe_constantRankFiber (contMDiff_target_sourceFiber I J x).contMDiffOn
    isOpen_univ (by simp) (fun _ _ ↦ Set.mem_univ _)
    (fun a _ ↦ mfderivRank_target_sourceFiber_eq_anchorRank I J x a)

/-- The smooth atlas on the isotropy group at `x`, pulled back from the constant-rank level
manifold `TauCeti.constantRankFiberChartedSpace` of the target map on the source fibre over `x`.
Its dimension is `dim(arrows) - dim(objects) - anchorRank I J x`. It is not a global instance. -/
@[instance_reducible]
noncomputable def isotropyChartedSpace (x : C) :
    ChartedSpace (Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      (Isotropy C x) :=
  letI := levelChartedSpace I J x
  (Isotropy.homeomorphLevel x).pullbackChartedSpace

/-- The isotropy group at `x`, with its constant-rank level atlas, is a smooth manifold. -/
theorem isManifold_isotropy (x : C) :
    letI := isotropyChartedSpace I J x
    IsManifold 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      ∞ (Isotropy C x) :=
  letI := levelChartedSpace I J x
  haveI := isManifold_level I J x
  (Isotropy.homeomorphLevel x).pullback_isManifold _ _

/-- The isotropy group at `x` is a smoothly embedded submanifold of the source fibre over `x`. -/
theorem isSmoothEmbedding_isotropyToSourceFiber (x : C) :
    letI := isotropyChartedSpace I J x
    letI := sourceFiberChartedSpace I J x
    Manifold.IsSmoothEmbedding
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) ∞
      (Isotropy.toSourceFiber : Isotropy C x → {a : Quiver.Total C // a.left = x}) := by
  let := sourceFiberChartedSpace I J x
  let := levelChartedSpace I J x
  let := isotropyChartedSpace I J x
  have := isManifold_isotropy I J x
  have h := isSmoothEmbedding_comp_diffeomorph
    ((Isotropy.homeomorphLevel x).pullbackDiffeomorph _ _) (isSmoothEmbedding_coe_level I J x)
  rwa [Homeomorph.coe_pullbackDiffeomorph] at h

/-- Inside the tangent space of the source fibre over `x`, the tangent space of the isotropy group
at `g` is the kernel of the differential of the target map on the source fibre. -/
theorem range_mfderiv_isotropyToSourceFiber (x : C) (g : Isotropy C x) :
    letI := isotropyChartedSpace I J x
    letI := sourceFiberChartedSpace I J x
    LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
        𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Isotropy.toSourceFiber g).toLinearMap =
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) g.toSourceFiber).ker := by
  let := sourceFiberChartedSpace I J x
  let := levelChartedSpace I J x
  let := isotropyChartedSpace I J x
  -- `toSourceFiber` is the level inclusion after the pulled-back diffeomorphism onto the level.
  have h := Diffeomorph.range_mfderiv_comp_diffeomorph
    (K := 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ))
    ((Isotropy.homeomorphLevel x).pullbackDiffeomorph
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) ∞)
    (by simp) Subtype.val g
  rw [Homeomorph.coe_pullbackDiffeomorph, range_mfderiv_coe_level] at h
  exact h

/-- **Universal property of the isotropy group.** A map into the isotropy group at `x` is smooth
exactly when the underlying arrows depend smoothly on the point. -/
theorem contMDiff_isotropy_iff (x : C) {F G X : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace G] {K : ModelWithCorners ℝ F G} [TopologicalSpace X] [ChartedSpace G X]
    {f : X → Isotropy C x} :
    letI := isotropyChartedSpace I J x
    ContMDiff K
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) ∞
        f ↔
      ContMDiff K J ∞ fun p ↦ (f p).arrow := by
  let := isotropyChartedSpace I J x
  let := sourceFiberChartedSpace I J x
  rw [(isSmoothEmbedding_isotropyToSourceFiber I J x).contMDiff_iff_comp,
    (isSmoothEmbedding_coe_sourceFiber I J x).contMDiff_iff_comp]
  rfl

/-- The underlying arrow map of the isotropy group at `x` is smooth. -/
theorem contMDiff_isotropyArrow (x : C) :
    letI := isotropyChartedSpace I J x
    ContMDiff 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      J ∞ (Isotropy.arrow : Isotropy C x → Quiver.Total C) :=
  letI := isotropyChartedSpace I J x
  (contMDiff_isotropy_iff I J x).1 contMDiff_id

/-- **The isotropy group of a Lie groupoid is a Lie group.** With its constant-rank level atlas,
the isotropy group at `x` has smooth multiplication `(g, h) ↦ h ≫ g` and smooth inversion. -/
theorem lieGroup_isotropy (x : C) :
    letI := isotropyChartedSpace I J x
    LieGroup 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      ∞ (Isotropy C x) := by
  let := isotropyChartedSpace I J x
  have := isManifold_isotropy I J x
  have harrow := contMDiff_isotropyArrow I J x
  exact
    { contMDiff_mul := (contMDiff_isotropy_iff I J x).2 <|
        ContMDiff.totalComp I J C le_rfl (harrow.comp contMDiff_snd) (harrow.comp contMDiff_fst)
          fun p ↦ p.2.right_eq.trans p.1.left_eq.symm
      contMDiff_inv := (contMDiff_isotropy_iff I J x).2 <|
        (contMDiff_inverse (I := I) (J := J) (C := C)).comp harrow }

/-- **The tangent space of the isotropy group.** Inside the tangent space of the arrows at an
isotropy arrow `g`, the tangent space of the isotropy group is `ker ds_g ⊓ ker dt_g`. -/
theorem range_mfderiv_isotropyArrow (x : C) (g : Isotropy C x) :
    letI := isotropyChartedSpace I J x
    LinearMap.range (mfderiv
        𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) J
        (Isotropy.arrow : Isotropy C x → Quiver.Total C) g).toLinearMap =
      (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g.arrow).ker ⊓
        (mfderiv J I (Quiver.Total.right : Quiver.Total C → C) g.arrow).ker := by
  let := sourceFiberChartedSpace I J x
  have := isManifold_sourceFiber I J x
  let := isotropyChartedSpace I J x
  have := isManifold_isotropy I J x
  have hval := (isSmoothEmbedding_coe_sourceFiber I J x).contMDiff.mdifferentiable (by simp)
    g.toSourceFiber
  have hsf := (isSmoothEmbedding_isotropyToSourceFiber I J x).contMDiff.mdifferentiable (by simp) g
  -- `d(arrow) = d(val) ∘ d(toSourceFiber)`, with `range d(val) = ker ds` and
  -- `range d(toSourceFiber) = ker (dt ∘ d(val))`.
  have harrow : mfderiv
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ) J
      (Isotropy.arrow : Isotropy C x → Quiver.Total C) g =
      (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val g.toSourceFiber).comp
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
          𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Isotropy.toSourceFiber g) :=
    mfderiv_comp (g := Subtype.val) (f := Isotropy.toSourceFiber) g hval hsf
  have hT : mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
      (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) g.toSourceFiber =
      (mfderiv J I Quiver.Total.right g.arrow).comp
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J Subtype.val g.toSourceFiber) :=
    mfderiv_comp (g := Quiver.Total.right) (f := Subtype.val) g.toSourceFiber
      ((contMDiff_target I J C).mdifferentiable (by simp) g.arrow) hval
  have hrange : LinearMap.range (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J
      Subtype.val g.toSourceFiber).toLinearMap =
      (mfderiv J I (Quiver.Total.left : Quiver.Total C → C) g.arrow).ker :=
    range_mfderiv_coe_sourceFiber I J x g.toSourceFiber
  have hsfr := range_mfderiv_isotropyToSourceFiber I J x g
  rw [harrow]
  ext v
  rw [LinearMap.mem_range, Submodule.mem_inf]
  constructor
  · rintro ⟨u, rfl⟩
    have hu := hsfr ▸ LinearMap.mem_range_self (mfderiv
      𝓘(ℝ, Fin (finrank ℝ (Fin (finrank ℝ E' - finrank ℝ E) → ℝ) - anchorRank I J x) → ℝ)
      𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) Isotropy.toSourceFiber g).toLinearMap u
    rw [LinearMap.mem_ker, hT] at hu
    refine ⟨?_, hu⟩
    rw [← hrange]
    exact LinearMap.mem_range_self (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) J
      Subtype.val g.toSourceFiber).toLinearMap _
  · rintro ⟨hs, ht⟩
    rw [← hrange] at hs
    obtain ⟨w, rfl⟩ := hs
    have hw : w ∈ (mfderiv 𝓘(ℝ, Fin (finrank ℝ E' - finrank ℝ E) → ℝ) I
        (fun a : {a : Quiver.Total C // a.left = x} ↦ a.val.right) g.toSourceFiber).ker := by
      rw [LinearMap.mem_ker, hT]
      exact ht
    rw [← hsfr] at hw
    obtain ⟨u, rfl⟩ := hw
    exact ⟨u, rfl⟩

include I J in
/-- The isotropy group at `x` is Hausdorff, as a subspace of the Hausdorff source fibre over `x`. -/
theorem t2Space_isotropy (x : C) : T2Space (Isotropy C x) :=
  have := t2Space_sourceFiber (I := I) (J := J) (C := C) x
  (IsEmbedding.subtypeVal.of_comp_iff.1 Isotropy.isEmbedding_arrow :
    IsEmbedding (Isotropy.toSourceFiber :
      Isotropy C x → {a : Quiver.Total C // a.left = x})).t2Space

include I J in
/-- The isotropy group at `x` is second-countable, as a subspace of the arrows. -/
theorem secondCountableTopology_isotropy (x : C) : SecondCountableTopology (Isotropy C x) :=
  have := secondCountableTopology_arrows (I := I) (J := J) (C := C)
  Isotropy.isEmbedding_arrow.secondCountableTopology

include I J in
/-- The isotropy group at `x` is a closed subspace of the source fibre over `x`: it is the level
over `x` of the target map into the Hausdorff object manifold. -/
theorem isClosedEmbedding_isotropyToSourceFiber (x : C) :
    IsClosedEmbedding
      (Isotropy.toSourceFiber : Isotropy C x → {a : Quiver.Total C // a.left = x}) :=
  have := t2Space_objects (I := I) (J := J) (C := C)
  ⟨IsEmbedding.subtypeVal.of_comp_iff.1 Isotropy.isEmbedding_arrow, by
    have hrange : Set.range (Isotropy.toSourceFiber : Isotropy C x → _) =
        {a : {a : Quiver.Total C // a.left = x} | a.val.right = x} :=
      Set.ext fun a ↦ ⟨fun ⟨g, hg⟩ ↦ hg ▸ g.right_eq, fun h ↦ ⟨⟨a.val, a.property, h⟩, rfl⟩⟩
    rw [hrange]
    exact isClosed_eq ((contMDiff_target I J C).continuous.comp continuous_subtypeVal)
      continuous_const⟩

end IsLieGroupoid

end TauCeti

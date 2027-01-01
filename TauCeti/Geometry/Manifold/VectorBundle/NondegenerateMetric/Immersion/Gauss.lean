/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Immersion.InducedConnection
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LocalFrame
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorBundle.SectionAlongMap.Tangent

/-!
# The Gauss, Codazzi and Ricci equations of a nondegenerate immersion

Let `f : M → N` be `C³` at `x`, let `g` be a nondegenerate metric on `N` of any signature and `∇` a
smooth Levi-Civita connection of `g`, and let `∇^M` be a Levi-Civita connection of a nondegenerate
metric `gM` on `M` which near `x` is given by the forms induced from `g`. With the second
fundamental form `B`, the normal connection `∇^⊥` and the convention
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z`, the curvatures are related by

* the **Gauss equation**
  `gM (R^M(u, v) w, z) =`
  `  g (R(df u, df v) df w, df z) + g (B(u, z), B(v, w)) - g (B(u, w), B(v, z))`;
* the **Codazzi equation** `(R(df X, df Y) df Z)^⊥ = (∇^⊥_X B)(Y, Z) - (∇^⊥_Y B)(X, Z)`, where
  `(∇^⊥_X B)(Y, Z) = ∇^⊥_X (B(Y, Z)) - B(∇^M_X Y, Z) - B(Y, ∇^M_X Z)`;
* the **Ricci equation**
  `(R(df X, df Y) η)^⊥ = ∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η - B(X, S_η Y) + B(Y, S_η X)`
  for a field `η` along `f`, with the shape operator `S`. It uses neither a metric on `M` nor
  compatibility or torsion hypotheses.

All three come from differentiating the decompositions `∇_Y (df Z) = df (∇^M_Y Z) + B(Y, Z)` and
`∇_Y η = - df (S_η Y) + ∇^⊥_Y η` once more, and from the commutator identity for the covariant
derivative along `f`. For positive-definite metrics the Gauss and Codazzi equations are
`TauCeti.inner_curvatureTensor_eq_inner_curvatureTensor_add` and
`TauCeti.inner_curvatureTensor_eq_inner_codazzi`, which are deduced from the ones here, and the
Ricci equation is `TauCeti.inner_immersionNormalConnection_sub_sub_eq_inner_curvatureTensor_add`.

## Main results

In the namespace `TauCeti.Manifold.ContMDiffNondegenerateMetric`:

* `IsLeviCivitaConnection.apply_curvatureTensor_eq_apply_curvatureTensor_mfderiv_add`: the Gauss
  equation.
* `IsLeviCivitaConnection.normalPart_curvatureTensor_mfderiv`: the Codazzi equation.
* `normalPart_curvatureTensor`: the Ricci equation.

## References

* B. O'Neill, *Semi-Riemannian Geometry with Applications to Relativity*, Academic Press, 1983,
  Chapter 4 (the Gauss and Codazzi equations).
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018), Chapter 8
  (the fundamental equations of a submanifold, among them the Ricci equation).
* The arguments are adapted from Tau Ceti's formalizations for positive-definite metrics, with `g`
  in place of the inner product: the Gauss and Codazzi equations from
  `TauCeti.Geometry.Manifold.Riemannian.Immersion.Gauss.Manifold`, which deduces its statements from
  the ones here, and the Ricci equation from
  `TauCeti.Geometry.Manifold.Riemannian.Immersion.RicciEquation`.
-/

public section

noncomputable section

open Bundle Filter CovariantDerivative VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti.Manifold.ContMDiffNondegenerateMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N] [T2Space N] [IsManifold J ∞ N]
  {k l : ℕ∞ω} {g : ContMDiffNondegenerateMetric (I := J) (M := N) k}
  {gM : ContMDiffNondegenerateMetric (I := I) (M := M) l}
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)}
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {f : M → N} {x : M}

section Ricci

/-- The normal part of a second covariant derivative along `f`: for a field `η` along `f`,
`(∇_v ∇_Y η)^⊥ = ∇^⊥_v ∇^⊥_Y η - B (v, S_η Y)`. -/
theorem normalPart_alongMap_alongMap [ContMDiffCovariantDerivative cov 1] (hk : k ≠ 0)
    (hx : (g.inducedFormL I f x).IsInvertible) {η : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    {Y : Π y : M, TangentSpace I y} (hY : CMDiffAt 1 (T% Y) x) (v : TangentSpace I x) :
    g.normalPart I f x (cov.alongMap I f (fun y ↦ cov.alongMap I f η y (Y y)) x v) =
      g.normalConnection I cov f (fun y ↦ g.normalConnection I cov f η y (Y y)) x v -
        g.secondFundamentalForm I cov f x v (g.shapeOperator I cov f η x (Y x)) := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hk1 : 1 ≤ k := ENat.one_le_iff_ne_zero_withTop.2 hk
  have hη' : ContMDiffAt I J.tangent (1 + 1) (fun y ↦ TotalSpace.mk' F (f y) (η y)) x := by
    rwa [one_add_one_eq_two]
  have hf : ContMDiffAt I J 2 f x := (contMDiffAt_proj (TangentSpace J)).comp x hη
  have hb := FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x)
  have hS := (contMDiffAt_shapeOperator_apply (cov := cov) hk1 hx hη' hY).mdifferentiableAt
    one_ne_zero
  have hdS := hf.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl hS
  have hN := mdifferentiableAt_sectionCoord f _
    ((contMDiffAt_normalConnection_apply (cov := cov) hk1 hx hη' hY).mdifferentiableAt
      one_ne_zero) hb
  have hsplit : (fun y ↦ cov.alongMap I f η y (Y y)) =
      (fun y ↦ g.normalConnection I cov f η y (Y y)) -
        fun y ↦ mfderiv I J f y (g.shapeOperator I cov f η y (Y y)) := by
    funext y
    rw [Pi.sub_apply, ← neg_mfderiv_shapeOperator_add_normalConnection I g cov f η y (Y y)]
    abel
  rw [hsplit, cov.alongMap_sub f _ _ hN hdS, sub_apply, map_sub, ← normalConnection_apply,
    secondFundamentalForm_apply hf hx hS]

/-- **The Ricci equation.** For a field `η` along `f`, `C²` at `x`, and vector fields `X`, `Y`,
`C¹` at `x`, the normal part of `R(df X, df Y) η` is
`∇^⊥_X ∇^⊥_Y η - ∇^⊥_Y ∇^⊥_X η - ∇^⊥_[X, Y] η - B(X, S_η Y) + B(Y, S_η X)`. -/
theorem normalPart_curvatureTensor [ContMDiffCovariantDerivative cov ∞] (hk : k ≠ 0)
    (hx : (g.inducedFormL I f x).IsInvertible) {η : Π y : M, TangentSpace J (f y)}
    (hη : ContMDiffAt I J.tangent 2 (fun y ↦ TotalSpace.mk' F (f y) (η y)) x)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiffAt 1 (T% X) x) (hY : CMDiffAt 1 (T% Y) x) :
    g.normalPart I f x
        (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x)) (η x)) =
      g.normalConnection I cov f (fun y ↦ g.normalConnection I cov f η y (Y y)) x (X x) -
          g.normalConnection I cov f (fun y ↦ g.normalConnection I cov f η y (X y)) x (Y x) -
          g.normalConnection I cov f η x (mlieBracket I X Y x) -
        g.secondFundamentalForm I cov f x (X x) (g.shapeOperator I cov f η x (Y x)) +
        g.secondFundamentalForm I cov f x (Y x) (g.shapeOperator I cov f η x (X x)) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).one_of_contMDiff
  have : CompleteSpace E := completeSpace_of_isInvertible_inducedFormL hx
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hη (hX.mdifferentiableAt one_ne_zero)
    (hY.mdifferentiableAt one_ne_zero), map_sub, map_sub,
    normalPart_alongMap_alongMap hk hx hη hY, normalPart_alongMap_alongMap hk hx hη hX,
    ← normalConnection_apply]
  abel

end Ricci

section Gauss

variable [FiniteDimensional ℝ E]

/-- The Levi-Civita derivative of the induced metric has the regularity of its description as a
tangential part: for `Y` of class `C¹` and `Z` of class `C²` at `x`, the field `∇^M_Y Z` is `C¹`. -/
private theorem contMDiffAt_apply_of_eventually_eq_inducedFormL
    [ContMDiffCovariantDerivative cov 1]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    CMDiffAt 1 (T% fun y ↦ covM Z y (Y y)) x := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have : IsManifold I (2 + 1) M := .of_le (n := ∞) (by norm_cast)
  have hf2 : ContMDiffAt I J 2 f x := hf.of_le (by norm_num)
  have hdZ : ContMDiffAt I J.tangent (1 + 1)
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
    hf.mfderiv_apply_sectionAlong (b := id) (hZ.of_le one_add_one_eq_two.le) (by norm_num)
  refine (contMDiffAt_tangentialPart_apply hf2 (ENat.one_le_iff_ne_zero_withTop.2 hk)
    one_add_one_eq_two.le (isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds)
    (cov.contMDiffAt_alongMap_apply hdZ hY)).congr_of_eventuallyEq ?_
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf2,
    eventually_eventually_nhds.2 hgM,
    (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hZ] with y hfy hgy hZy
  rw [hM.apply_eq_tangentialPart_alongMap hcov hk hfy hgy (hZy.mdifferentiableAt two_ne_zero)]

/-- The derivative of the Gauss formula:
`∇_v ∇_Y (df Z) = ∇_v (df (∇^M_Y Z)) + ∇_v (B(Y, Z))`. -/
private theorem alongMap_alongMap_mfderiv_eq_add [ContMDiffCovariantDerivative cov 1]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (v : TangentSpace I x) :
    cov.alongMap I f
        (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) x v =
      cov.alongMap I f (fun y ↦ mfderiv I J f y (covM Z y (Y y))) x v +
        cov.alongMap I f (fun y ↦ g.secondFundamentalForm I cov f y (Y y) (Z y)) x v := by
  have : IsManifold J 2 N := .of_le (n := ∞) (by norm_cast)
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hf2 : ContMDiffAt I J 2 f x := hf.of_le (by norm_num)
  -- The Gauss formula holds near `x`.
  have hGF : ∀ᶠ y in 𝓝 x, cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y) =
      mfderiv I J f y (covM Z y (Y y)) + g.secondFundamentalForm I cov f y (Y y) (Z y) := by
    filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hf2,
      eventually_eventually_nhds.2 hgM,
      (contMDiffAt_iff_contMDiffAt_nhds (n := 2) (by simp)).1 hZ] with y hfy hgy hZy
    exact hM.alongMap_mfderiv_eq_mfderiv_add_secondFundamentalForm hcov hk hfy hgy
      (hZy.mdifferentiableAt two_ne_zero) (Y y)
  rw [cov.alongMap_congr f _ hGF]
  exact congrArg (· v) (cov.alongMap_add f _ _
    (hf2.mdifferentiableAt_sectionCoord_mfderiv_of_mdifferentiableAt le_rfl
      ((contMDiffAt_apply_of_eventually_eq_inducedFormL hM hcov hk hf hgM hY hZ).mdifferentiableAt
        one_ne_zero))
    (mdifferentiableAt_sectionCoord f _
      (mdifferentiableAt_secondFundamentalForm_apply (cov := cov) hk hf
        (isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds) hY hZ)
      (FiberBundle.mem_baseSet_trivializationAt F (TangentSpace J) (f x))))

/-- The derivative of the Gauss formula paired with a tangent vector:
`g (∇_v ∇_Y (df Z), df w) = gM (∇^M_v ∇^M_Y Z, w) - g (B(v, w), B(Y, Z))`. -/
private theorem apply_alongMap_alongMap_mfderiv [ContMDiffCovariantDerivative cov 1]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x) (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x)
    (v w : TangentSpace I x) :
    g (f x) (cov.alongMap I f
        (fun y ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (Z y)) y (Y y)) x v)
        (mfderiv I J f x w) =
      gM x (covM (fun y ↦ covM Z y (Y y)) x v) w -
        g (f x) (g.secondFundamentalForm I cov f x v w)
          (g.secondFundamentalForm I cov f x (Y x) (Z x)) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hf2 : ContMDiffAt I J 2 f x := hf.of_le (by norm_num)
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  rw [alongMap_alongMap_mfderiv_eq_add hM hcov hk hf hgM hY hZ, map_add, add_apply,
    ← hM.apply_eq_apply_alongMap_mfderiv hcov hk hf2 hgM
      ((contMDiffAt_apply_of_eventually_eq_inducedFormL hM hcov hk hf hgM hY hZ).mdifferentiableAt
        one_ne_zero),
    apply_alongMap_mfderiv_of_eventually_mem hcov.isMetricCompatible hk hf2 hx
      (mdifferentiableAt_secondFundamentalForm_apply (cov := cov) hk hf hx hY hZ)
      (.of_forall fun y ↦ secondFundamentalForm_mem _ _), sub_eq_add_neg]

/-- **The Gauss equation** at every signature. Let `f : M → N` be `C³` at `x`, let `gM` and `g` be
nondegenerate metrics on `M` and `N` such that `gM` is induced from `g` near `x`, and let `∇^M` and
`∇` be smooth Levi-Civita connections of them. With the second fundamental
form `B` of `f`, for tangent vectors `u, v, w, z` at `x`,
`gM (R^M(u, v) w, z) =`
`  g (R(df u, df v) df w, df z) + g (B(u, z), B(v, w)) - g (B(u, w), B(v, z))`. -/
theorem IsLeviCivitaConnection.apply_curvatureTensor_eq_apply_curvatureTensor_mfderiv_add
    [T2Space M] [ContMDiffCovariantDerivative cov ∞] [ContMDiffCovariantDerivative covM ∞]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y) (u v w z : TangentSpace I x) :
    gM x (covM.curvatureTensor x u v w) z =
      g (f x) (cov.curvatureTensor (f x) (mfderiv I J f x u) (mfderiv I J f x v)
          (mfderiv I J f x w)) (mfderiv I J f x z) +
        g (f x) (g.secondFundamentalForm I cov f x u z)
          (g.secondFundamentalForm I cov f x v w) -
        g (f x) (g.secondFundamentalForm I cov f x u w)
          (g.secondFundamentalForm I cov f x v z) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).one_of_contMDiff
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
  obtain ⟨Z, hZ, rfl⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hX1 : CMDiffAt 1 (T% X) x := (hX x).of_le (by simp)
  have hY1 : CMDiffAt 1 (T% Y) x := (hY x).of_le (by simp)
  have hZ2 : CMDiffAt 2 (T% Z) x := (hZ x).of_le (by simp)
  have hdZ : ContMDiffAt I J.tangent 2
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
    hf.mfderiv_apply_sectionAlong (b := id) hZ2 (by norm_num)
  rw [covM.curvatureTensor_apply x hX hY hZ, curvatureOperator_apply,
    ← cov.alongMap_alongMap_sub_alongMap_alongMap hdZ (hX1.mdifferentiableAt one_ne_zero)
      (hY1.mdifferentiableAt one_ne_zero)]
  simp only [map_sub, sub_apply]
  rw [apply_alongMap_alongMap_mfderiv hM hcov hk hf hgM hY1 hZ2,
    apply_alongMap_alongMap_mfderiv hM hcov hk hf hgM hX1 hZ2,
    hM.apply_eq_apply_alongMap_mfderiv hcov hk (hf.of_le (by norm_num)) hgM
      (hZ2.mdifferentiableAt two_ne_zero),
    g.apply_comm (f x) (g.secondFundamentalForm I cov f x (Y x) z)]
  ring

/-- **The Codazzi equation** at every signature. Let `f : M → N` be `C³` at `x`, let `∇` be a smooth
Levi-Civita connection of `g`, and let `∇^M` be a Levi-Civita connection of a metric on `M` induced
from `g` near `x`. For vector fields `X, Y` of class `C¹` and `Z` of class `C²` at `x`, the normal
part of `R(df X, df Y) df Z` is `(∇^⊥_X B)(Y, Z) - (∇^⊥_Y B)(X, Z)`, where
`(∇^⊥_X B)(Y, Z) = ∇^⊥_X (B(Y, Z)) - B(∇^M_X Y, Z) - B(Y, ∇^M_X Z)`. -/
theorem IsLeviCivitaConnection.normalPart_curvatureTensor_mfderiv
    [ContMDiffCovariantDerivative cov ∞]
    (hM : gM.IsLeviCivitaConnection covM) (hcov : g.IsLeviCivitaConnection cov)
    (hk : k ≠ 0) (hf : ContMDiffAt I J 3 f x)
    (hgM : ∀ᶠ y in 𝓝 x, gM y = g.inducedFormL I f y) {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiffAt 1 (T% X) x) (hY : CMDiffAt 1 (T% Y) x) (hZ : CMDiffAt 2 (T% Z) x) :
    g.normalPart I f x (cov.curvatureTensor (f x) (mfderiv I J f x (X x)) (mfderiv I J f x (Y x))
        (mfderiv I J f x (Z x))) =
      (g.normalConnection I cov f (fun y ↦ g.secondFundamentalForm I cov f y (Y y) (Z y)) x (X x) -
          g.secondFundamentalForm I cov f x (covM Y x (X x)) (Z x) -
          g.secondFundamentalForm I cov f x (Y x) (covM Z x (X x))) -
        (g.normalConnection I cov f (fun y ↦ g.secondFundamentalForm I cov f y (X y) (Z y)) x
            (Y x) -
          g.secondFundamentalForm I cov f x (covM X x (Y x)) (Z x) -
          g.secondFundamentalForm I cov f x (X x) (covM Z x (Y x))) := by
  have : IsManifold I 2 M := .of_le (n := ∞) (by norm_cast)
  have hf2 : ContMDiffAt I J 2 f x := hf.of_le (by norm_num)
  have hx : (g.inducedFormL I f x).IsInvertible :=
    isInvertible_inducedFormL_of_apply_eq hgM.self_of_nhds
  have : ContMDiffCovariantDerivative cov 1 :=
    (inferInstance : ContMDiffCovariantDerivative cov ∞).one_of_contMDiff
  have hX' := hX.mdifferentiableAt one_ne_zero
  have hY' := hY.mdifferentiableAt one_ne_zero
  have hdZ : ContMDiffAt I J.tangent 2
      (fun y ↦ TotalSpace.mk' F (f y) (mfderiv I J f y (Z y))) x :=
    hf.mfderiv_apply_sectionAlong (b := id) hZ (by norm_num)
  have hc {V : Π y : M, TangentSpace I y} (hV : CMDiffAt 1 (T% V) x) :
      MDiffAt (T% fun y ↦ covM Z y (V y)) x :=
    (contMDiffAt_apply_of_eventually_eq_inducedFormL hM hcov hk hf hgM hV hZ).mdifferentiableAt
      one_ne_zero
  have htor := (CovariantDerivative.isTorsionFree_iff covM).1 hM.isTorsionFree hX' hY'
  rw [← cov.alongMap_alongMap_sub_alongMap_alongMap hdZ hX' hY',
    alongMap_alongMap_mfderiv_eq_add hM hcov hk hf hgM hY hZ,
    alongMap_alongMap_mfderiv_eq_add hM hcov hk hf hgM hX hZ]
  simp only [map_sub, map_add, normalConnection_apply]
  rw [← secondFundamentalForm_apply hf2 hx (hc hY), ← secondFundamentalForm_apply hf2 hx (hc hX),
    ← secondFundamentalForm_apply hf2 hx (hZ.mdifferentiableAt two_ne_zero), ← htor]
  simp only [map_sub, sub_apply]
  abel

end Gauss

end TauCeti.Manifold.ContMDiffNondegenerateMetric

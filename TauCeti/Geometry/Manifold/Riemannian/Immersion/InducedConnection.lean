/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Immersion.SecondFundamentalForm.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.AlongMap.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.Basic
import TauCeti.Geometry.Manifold.VectorField.Regularity

/-!
# The induced connection of an isometric immersion into a Riemannian manifold

Let `f : M → N` be a map between Riemannian manifolds whose differential preserves inner products,
`⟪v, w⟫ = ⟪df v, df w⟫`, and let `∇^N` be a metric-compatible torsion-free covariant derivative on
`TN` (the Levi-Civita connection of `N`). For vector fields `X` and `Y` on `M`, `∇^N_X (df Y)`
denotes the covariant derivative along `f` of the tangent field `df Y : y ↦ df_y (Y y)`
(`CovariantDerivative.alongMap`). The **induced tangential connection** is Levi-Civita: for the
Levi-Civita connection `∇^M` of `M`,

`⟪∇^M_X Y, w⟫ = ⟪∇^N_X (df Y), df w⟫` for every tangent vector `w`
(`CovariantDerivative.IsLeviCivitaConnection.inner_apply_eq_inner_alongMap`).

Equivalently `df (∇^M_X Y)` is the tangential part of `∇^N_X (df Y)`
(`TauCeti.mfderiv_covariantDerivative_eq_starProjection_alongMap`), and the **Gauss formula**
`∇^N_X (df Y) = df (∇^M_X Y) + B(X, Y)` holds with the second fundamental form `B`
(`TauCeti.alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm`).

The proof evaluates the Koszul formula of `∇^M`. The derivative of `⟪Y, Z⟫ = ⟪df Y, df Z⟫` is
computed by metric compatibility along `f`
(`CovariantDerivative.IsMetricCompatible.mvfderiv_inner_alongMap`), and
`df [X, Y] = ∇^N_X (df Y) - ∇^N_Y (df X)` by the pulled-back torsion identity
(`CovariantDerivative.alongMap_mfderiv_sub_alongMap_mfderiv`). For a flat ambient inner product
space this is `CovariantDerivative.IsLeviCivitaConnection.inner_apply_eq_inner_mvfderiv`.

## References

* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Springer GTM 176 (2018),
  Chapters 7–8 (curvature and submanifolds), the convention reference of the
  RiemannianGeometry roadmap.
-/

public section

open Bundle FiberBundle Manifold Filter VectorField
open scoped ContDiff Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]

/-- For a map `f` which is `C²` at `x` and a vector field `Y` differentiable at `x`, the reading
of `df Y` in the chart of `N` at `f x` is differentiable at `x`. -/
theorem mdifferentiableAt_sectionCoord_mfderiv [IsManifold I 2 M] [IsManifold J 2 N] {f : M → N}
    {x : M} (hf : ContMDiffAt I J 2 f x) {Y : Π y : M, TangentSpace I y}
    (hY : MDifferentiableAt I I.tangent (fun y ↦ (Y y : TangentBundle I M)) x) :
    MDifferentiableAt I 𝓘(ℝ, F)
      (sectionCoord ℝ (F := F) f (fun y ↦ mfderiv I J f y (Y y)) (f x)) x := by
  have hφ : ContMDiffAt I 𝓘(ℝ, F) 2 (extChartAt J (f x) ∘ f) x :=
    (contMDiffAt_extChartAt (n := 2)).comp x hf
  exact (mdifferentiableAt_mvfderiv_apply hφ le_rfl hY).congr_of_eventuallyEq
    (sectionCoord_mfderiv_eventuallyEq (hf.of_le (by norm_num)) Y)

end TauCeti

namespace CovariantDerivative

open TauCeti TauCeti.Manifold

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {f : M → N} {x : M}

/-- **The induced tangential connection is Levi-Civita.** Let `f : M → N` be `C²` at `x` with
differential preserving inner products near `x`, and let `∇^N` be metric compatible and torsion
free. Then the Levi-Civita connection `∇^M` of `M` satisfies `⟪∇^M_X Y, w⟫ = ⟪∇^N_X (df Y), df w⟫`
at `x`: `df (∇^M_X Y)` is the tangential part of the covariant derivative of `df Y` along `f`. -/
theorem IsLeviCivitaConnection.inner_apply_eq_inner_alongMap (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiffAt I J 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x)
    (w : TangentSpace I x) :
    inner ℝ (covM Y x (X x)) w =
      inner ℝ (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x (X x)) (mfderiv I J f x w) := by
  have hf1 : MDifferentiableAt I J f x := hf.mdifferentiableAt (by norm_num)
  let Z : Π y : M, TangentSpace I y := extend E w
  have hZ : MDiffAt (T% Z) x := mdifferentiableAt_extend I E w
  -- `D U V` is the covariant derivative of `df V` along `U`, and `A U V W` the Koszul block.
  let D : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) → TangentSpace J (f x) :=
    fun U V ↦ cov.alongMap I f (fun y ↦ mfderiv I J f y (V y)) x (U x)
  let A : (Π y : M, TangentSpace I y) → (Π y : M, TangentSpace I y) →
      (Π y : M, TangentSpace I y) → ℝ :=
    fun U V W ↦ inner ℝ (D U V) (mfderiv I J f x (W x))
  -- The product rule for the induced inner product of two fields.
  have hdiff {U V W : Π y : M, TangentSpace I y} (hV : MDiffAt (T% V) x)
      (hW : MDiffAt (T% W) x) :
      mvfderiv I (fun y ↦ inner ℝ (V y) (W y)) x (U x) = A U V W + A U W V := by
    have heq : (fun y ↦ inner ℝ (V y) (W y)) =ᶠ[𝓝 x]
        fun y ↦ inner ℝ (mfderiv I J f y (V y)) (mfderiv I J f y (W y)) :=
      hg.mono fun y hy ↦ hy (V y) (W y)
    rw [heq.mvfderiv_eq, hcov.mvfderiv_inner_alongMap hf1
      (mdifferentiableAt_sectionCoord_mfderiv hf hV)
      (mdifferentiableAt_sectionCoord_mfderiv hf hW),
      real_inner_comm _ (mfderiv I J f x (V x))]
  -- The differential carries brackets to differences of covariant derivatives along `f`.
  have hbracket {U V W : Π y : M, TangentSpace I y} (hU : MDiffAt (T% U) x)
      (hV : MDiffAt (T% V) x) :
      inner ℝ (mlieBracket I U V x) (W x) = A U V W - A V U W := by
    rw [hg.self_of_nhds, ← cov.alongMap_mfderiv_sub_alongMap_mfderiv ht hf hU hV, inner_sub_left]
  have hk := h.two_inner_eq_koszul hX hY hZ
  rw [TauCeti.Manifold.koszul_apply, hdiff hY hZ, hdiff hZ hX, hdiff hX hY,
    hbracket hX hY, hbracket hX hZ, hbracket hY hZ] at hk
  have hw : Z x = w := by simp [Z]
  simp only [A, D, hw] at hk
  linarith

end CovariantDerivative

namespace TauCeti

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I 2 M]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
  {covM : CovariantDerivative I E (fun x : M ↦ TangentSpace I x)}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {G : Type*} [TopologicalSpace G] {J : ModelWithCorners ℝ F G}
  {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)] [IsManifold J 2 N]
  [IsContMDiffRiemannianBundle J 1 F (fun y : N ↦ TangentSpace J y)]
  {cov : CovariantDerivative J F (fun y : N ↦ TangentSpace J y)} {f : M → N} {x : M}

/-- **The tangential part of the ambient derivative.** For an isometric immersion `f`, `C²` at `x`,
and a metric-compatible torsion-free `∇^N`, the image `df (∇^M_X Y)` of the Levi-Civita derivative
of `M` is the orthogonal projection of `∇^N_X (df Y)` onto the range of `df_x`. -/
theorem mfderiv_covariantDerivative_eq_starProjection_alongMap
    (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiffAt I J 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    mfderiv I J f x (covM Y x (X x)) =
      (LinearMap.range (mfderiv I J f x).toLinearMap).starProjection
        (cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x (X x)) := by
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (LinearMap.mem_range_self (mfderiv I J f x).toLinearMap _) ?_).symm
  rintro _ ⟨w, rfl⟩
  rw [inner_sub_left, ContinuousLinearMap.coe_coe, ← hg.self_of_nhds,
    h.inner_apply_eq_inner_alongMap hcov ht hf hg hX hY w, sub_self]

/-- **The Gauss formula.** For an isometric immersion `f`, `C²` at `x`, and a metric-compatible
torsion-free `∇^N`, the covariant derivative of `df Y` along `f` splits into the image of the
Levi-Civita derivative of `M` and the second fundamental form:
`∇^N_X (df Y) = df (∇^M_X Y) + B(X, Y)`. -/
theorem alongMap_mfderiv_eq_mfderiv_add_immersionSecondFundamentalForm
    (h : covM.IsLeviCivitaConnection)
    (hcov : CovariantDerivative.IsMetricCompatible (I := J) (V := fun y : N ↦ TangentSpace J y) cov)
    (ht : cov.IsTorsionFree) (hf : ContMDiffAt I J 2 f x)
    (hg : ∀ᶠ y in 𝓝 x, ∀ v w : TangentSpace I y,
      inner ℝ v w = inner ℝ (mfderiv I J f y v) (mfderiv I J f y w))
    {X Y : Π y : M, TangentSpace I y} (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) :
    cov.alongMap I f (fun y ↦ mfderiv I J f y (Y y)) x (X x) =
      mfderiv I J f x (covM Y x (X x)) + immersionSecondFundamentalForm cov f X Y x := by
  rw [mfderiv_covariantDerivative_eq_starProjection_alongMap h hcov ht hf hg hX hY,
    starProjection_range_add_immersionSecondFundamentalForm]

end TauCeti

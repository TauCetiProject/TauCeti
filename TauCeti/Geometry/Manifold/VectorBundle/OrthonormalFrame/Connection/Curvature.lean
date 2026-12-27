/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Associated.CovariantDerivative.Curvature
public import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor
public import TauCeti.Geometry.Manifold.VectorBundle.OrthonormalFrame.Connection.Associated
import TauCeti.Geometry.Lie.FundamentalVectorField.Orthogonal
import TauCeti.Geometry.Lie.Tangent.Bracket
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Regularity
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The curvature of the connection form of a metric connection

Let `E → B` be a smooth Riemannian vector bundle with a metric-compatible `C^∞` covariant
derivative `∇`, and let `ω` be the connection form that `∇` induces on the orthonormal frame
bundle `Fr(E)`, with structure group the orthogonal group `O(V)`
(`CovariantDerivative.orthonormalFrameConnectionForm`). Its curvature is
`F_ω = dω + ½ [ω ∧ ω]` (`TauCeti.gaugeCurvature`). This file shows that `F_ω` is the curvature of
`∇`: the curvature operator `R^∇(X, Y) = ∇_X ∇_Y - ∇_Y ∇_X - ∇_[X, Y]`
(`CovariantDerivative.curvatureOperator`) is `F_ω` acting on `E` through the frames.

**Transport.** Let `Φ_b` identify the fibres of the associated bundle `Fr(E) ×_{O(V)} V` with
those of `E`, `[φ, v] ↦ φ v`. The covariant derivative `∇^ω` that `ω` induces on
`Fr(E) ×_{O(V)} V` is `∇` read through `Φ`
(`covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`, in the
namespace `CovariantDerivative`), and so is its curvature:

`R^{∇^ω}(X, Y) (Φ⁻¹ τ) = Φ⁻¹ (R^∇(X, Y) τ)`

(`curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`, and
`associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm` for sections of
`Fr(E) ×_{O(V)} V`, both in the namespace `CovariantDerivative`). The curvature at `x` involves
second derivatives, so the identity of first derivatives is used at every point near `x`, and
the outer covariant derivatives only see these germs.

**Local frames.** The curvature of an induced connection is the curvature form acting through the
infinitesimal action of the structure group
(`TauCeti.AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk`), and the Lie
algebra of `O(V)` acts on `V` by the skew-adjoint endomorphisms attached to it by
`Unitary.lieAlgebraEquiv` (`TauCeti.fundamentalLinearMap_unitary_apply`). So along a local
orthonormal frame `s`,

`R^∇(X, Y) τ = s ((s^* F_ω)(X, Y) (s⁻¹ τ))`

(`CovariantDerivative.curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm`):
in the frame, the curvature of `∇` is the curvature form of `ω` pulled back along `s`, a
skew-adjoint endomorphism of `V`. In particular `(s^* F_ω)(a, b) = 0` for tangent vectors `a` and
`b` at `x` with `R^∇(a, b) = 0`
(`CovariantDerivative.mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero`).

For the Levi-Civita connection of a Riemannian manifold, which is metric-compatible, `ω` is the
Levi-Civita connection form on the orthonormal frame bundle, and its curvature form is the
Riemann curvature. This is the form in which the Riemann curvature enters the curvature of a spin
or `Spinᶜ` connection on spinors.

## Main results

All in the namespace `CovariantDerivative`:

* `curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm`: the
  curvature of the connection induced by `ω` on `Fr(E) ×_{O(V)} V` is the curvature of `∇`, read
  on sections of `E`.
* `associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm`: the same, read
  on sections of `Fr(E) ×_{O(V)} V`.
* `curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm`: in a local
  orthonormal frame `s`, the curvature of `∇` is the curvature form of `ω` pulled back along `s`.
* `mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero`: that pulled back curvature
  form vanishes on every pair of tangent vectors on which the curvature of `∇` does.
* `exists_bracket_mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero`: the same, with
  the Lie bracket supplied, for use at a concrete model fibre `V`.

## References

* S. Kobayashi and K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter III, §5 (the curvature of the linear connection determined by a connection in the
  bundle of frames).
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §11.13 and Theorem 11.15 (the curvature of induced connections).
-/

public section

noncomputable section

open Bundle Filter Manifold TauCeti TauCeti.OrthonormalFrameBundle
open scoped ContDiff Manifold Topology

attribute [local instance] LieGroup.minSmoothness_of_isRCLikeNormedField

namespace CovariantDerivative

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB ∞ B] [T2Space B]
  [SigmaCompactSpace B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, NormedAddCommGroup (E b)] [∀ b, InnerProductSpace ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E] [ContMDiffVectorBundle ∞ F E IB]
  [IsContMDiffRiemannianBundle IB ∞ F E] [ContinuousFiberNorm F E]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [Fact (Module.finrank ℝ V = Module.finrank ℝ F)]
  (cov : CovariantDerivative IB F E) [ContMDiffCovariantDerivative cov ∞]

section Transport

variable (V) in
/-- **The curvature of the connection form of a metric connection is the curvature of the
connection**, read on sections of `E`. Let `Φ_b` identify the fibres of the bundle
`Fr(E) ×_{O(V)} V` associated with the orthonormal frame bundle with those of `E`,
`[φ, v] ↦ φ v`. For a section `τ` of `E` differentiable near `x` whose covariant derivatives along
`X` and `Y` are differentiable at `x`, the curvature of the covariant derivative `∇^ω` that the
connection form of `∇` induces on `Fr(E) ×_{O(V)} V` satisfies
`R^{∇^ω}(X, Y) (Φ⁻¹ τ) = Φ⁻¹ (R^∇(X, Y) τ)` at `x`. -/
theorem curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
    (hcov : cov.IsMetricCompatible) {X Y : Π y : B, TangentSpace IB y} {τ : ∀ y, E y} {x : B}
    (hτ : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y)
    (hXτ : MDiffAt (T% (fun y ↦ cov τ y (X y))) x)
    (hYτ : MDiffAt (T% (fun y ↦ cov τ y (Y y))) x) :
    curvatureOperator
        (AssociatedBundle.covariantDerivative (F := V)
          (cov.orthonormalFrameConnectionForm V hcov)) X Y
        (fun y ↦ (associatedLinearIsometryEquiv ℝ F E V y).symm (τ y)) x =
      (associatedLinearIsometryEquiv ℝ F E V x).symm (curvatureOperator cov X Y τ x) := by
  set covω := AssociatedBundle.covariantDerivative (F := V)
    (cov.orthonormalFrameConnectionForm V hcov)
  -- Near `x`, the inner covariant derivatives are those of `∇`, read through `Φ⁻¹`.
  have hinner (Z : Π y : B, TangentSpace IB y) :
      (fun y ↦ covω (fun z ↦ (associatedLinearIsometryEquiv ℝ F E V z).symm (τ z)) y (Z y))
        =ᶠ[𝓝 x] fun y ↦ (associatedLinearIsometryEquiv ℝ F E V y).symm (cov τ y (Z y)) :=
    hτ.mono fun y hy ↦
      cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm V
        hcov hy (Z y)
  -- So the outer covariant derivatives are those of `∇`, read through `Φ⁻¹`.
  have houter (Z W : Π y : B, TangentSpace IB y) (hZ : MDiffAt (T% (fun y ↦ cov τ y (Z y))) x) :
      covω (fun y ↦ covω (fun z ↦ (associatedLinearIsometryEquiv ℝ F E V z).symm (τ z)) y (Z y))
          x (W x) =
        (associatedLinearIsometryEquiv ℝ F E V x).symm
          (cov (fun y ↦ cov τ y (Z y)) x (W x)) := by
    have hd : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
        ((associatedLinearIsometryEquiv ℝ F E V y).symm (cov τ y (Z y)))) x :=
      (mdifferentiableAt_associatedLinearIsometryEquiv_iff (n := ∞) (by simp)).1 (by simpa using hZ)
    rw [covω.isCovariantDerivativeOn.congr_of_eventuallyEq
      (hd.congr_of_eventuallyEq ((hinner Z).mono fun y hy ↦ by simp only [hy])) hd univ_mem
      (hinner Z)]
    exact cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
      V hcov hZ (W x)
  rw [curvatureOperator_apply, curvatureOperator_apply, houter Y X hYτ, houter X Y hXτ,
    cov.covariantDerivative_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm V
      hcov hτ.self_of_nhds, LinearIsometryEquiv.map_sub, LinearIsometryEquiv.map_sub]

/-- **The curvature of the connection form of a metric connection is the curvature of the
connection**, read on sections of the associated bundle. Let `Φ_b` identify the fibres of the
bundle `Fr(E) ×_{O(V)} V` associated with the orthonormal frame bundle with those of `E`,
`[φ, v] ↦ φ v`. For a section `σ` of `Fr(E) ×_{O(V)} V` differentiable near `x` whose covariant
derivatives along `X` and `Y` for the covariant derivative `∇^ω` that the connection form of `∇`
induces are differentiable at `x`, the curvature of `∇^ω` satisfies
`Φ_x (R^{∇^ω}(X, Y) σ) = R^∇(X, Y) (Φ σ)` at `x`. -/
theorem associatedLinearIsometryEquiv_curvatureOperator_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible) {X Y : Π y : B, TangentSpace IB y}
    {σ : ∀ y, AssociatedBundle (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) V y} {x : B}
    (hσ : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun z ↦ TotalSpace.mk' V z (σ z)) y)
    (hXσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
      (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov) σ y
        (X y))) x)
    (hYσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
      (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov) σ y
        (Y y))) x) :
    associatedLinearIsometryEquiv ℝ F E V x
        (curvatureOperator
          (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov)) X Y
          σ x) =
      curvatureOperator cov X Y (fun y ↦ associatedLinearIsometryEquiv ℝ F E V y (σ y)) x := by
  -- The covariant derivatives of `Φ σ` near `x` are those of `σ`, read through `Φ`.
  have hτ (Z : Π y : B, TangentSpace IB y)
      (hZσ : MDifferentiableAt IB (IB.prod 𝓘(ℝ, V)) (fun y ↦ TotalSpace.mk' V y
        (AssociatedBundle.covariantDerivative (cov.orthonormalFrameConnectionForm V hcov) σ y
          (Z y))) x) :
      MDiffAt (T% (fun y ↦
        cov (fun z ↦ associatedLinearIsometryEquiv ℝ F E V z (σ z)) y (Z y))) x :=
    ((mdifferentiableAt_associatedLinearIsometryEquiv_iff (n := ∞) (by simp)).2
      hZσ).congr_of_eventuallyEq <|
      hσ.mono fun y hy ↦ by
        dsimp only
        rw [← cov.associatedLinearIsometryEquiv_covariantDerivative_orthonormalFrameConnectionForm
          hcov hy (Z y)]
  have h := cov.curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
    V hcov (hσ.mono fun y hy ↦
      (mdifferentiableAt_associatedLinearIsometryEquiv_iff (n := ∞) (by simp)).2 hy) (hτ X hXσ)
    (hτ Y hYσ)
  simp only [LinearIsometryEquiv.symm_apply_apply] at h
  rw [h, LinearIsometryEquiv.apply_symm_apply]

end Transport

/-- The model space of the orthogonal group `unitary (V →L[ℝ] V)`, which is its Lie algebra. -/
local notation "𝔬(" V ")" => LieSubalgebra.toSubmodule
  (TauCeti.Lie.lieSubalgebraOfSubgroup (I := 𝓘(ℝ, V →L[ℝ] V)) (unitarySubgroup (V →L[ℝ] V)ˣ))

/-- **The curvature of a metric connection in a local orthonormal frame is the curvature form of
its connection form.** Let `ω` be the connection form of `∇` on the orthonormal frame bundle, with
curvature `F_ω = dω + ½ [ω ∧ ω]` computed with the Lie bracket `β` of the Lie algebra of the
orthogonal group. Let `s` be a family of orthonormal frames of `E`, `C²` at `x` as a section of
the frame bundle, and `τ` a section of `E` smooth on an open set `U ∋ x`. For vector fields `X`
and `Y` differentiable at `x`,

`R^∇(X, Y) τ x = s x ((s^* F_ω)(X x, Y x) ((s x)⁻¹ (τ x)))`,

where the Lie algebra element `(s^* F_ω)(X x, Y x)` acts on `V` as the skew-adjoint endomorphism
attached to it by `Unitary.lieAlgebraEquiv`. -/
theorem curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm
    (hcov : cov.IsMetricCompatible) (β : 𝔬(V) →L[ℝ] 𝔬(V) →L[ℝ] 𝔬(V))
    (hβ : ∀ a b : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)),
      β a b = ⁅a, b⁆)
    {s : ∀ y, Fiber ℝ F E V y} {τ : ∀ y, E y} {U : Set B} {X Y : Π y : B, TangentSpace IB y}
    {x : B}
    (hs : ContMDiffAt IB (IB.prod (Unitary.model (V →L[ℝ] V))) 2
      (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩) x)
    (hU : IsOpen U) (hx : x ∈ U)
    (hτ : ContMDiffOn IB (IB.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (τ y)) U)
    (hX : MDifferentiableAt IB IB.tangent (fun y ↦ (X y : TangentBundle IB B)) x)
    (hY : MDifferentiableAt IB IB.tangent (fun y ↦ (Y y : TangentBundle IB B)) x) :
    curvatureOperator cov X Y τ x =
      (s x).frame ((Unitary.lieAlgebraEquiv (V →L[ℝ] V)
        (mpullback (F := 𝔬(V)) IB (IB.prod (Unitary.model (V →L[ℝ] V)))
          (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩)
          (gaugeCurvature β (cov.orthonormalFrameConnectionForm V hcov)).val x ![X x, Y x]) :
          V →L[ℝ] V) ((s x).frame.symm (τ x))) := by
  have hτx : ContMDiffAt IB (IB.prod 𝓘(ℝ, F)) ∞ (fun y ↦ TotalSpace.mk' F y (τ y)) x :=
    hτ.contMDiffAt (hU.mem_nhds hx)
  have hτd : ∀ᶠ y in 𝓝 x, MDiffAt (T% τ) y := by
    filter_upwards [hU.mem_nhds hx] with y hy
    exact ((hτ y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
  -- The covariant derivative of `τ` is a smooth one-form on `U`, so `∇_X τ` and `∇_Y τ` are
  -- differentiable at `x`.
  have hcovτ := (((cov.contMDiffCovariantDerivativeOn_of_isOpen (n := ∞) hU).contMDiff
    (σ := τ) (by simpa using hτ)).contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := cov.curvatureOperator_orthonormalFrameConnectionForm_associatedLinearIsometryEquiv_symm
    V hcov hτd (hcovτ.clm_bundle_apply hX) (hcovτ.clm_bundle_apply hY)
  rw [LinearIsometryEquiv.eq_symm_apply] at h
  -- The curvature of the induced connection is read along `s` from that of the connection form;
  -- this needs the action of the orthogonal group on `V` to be `C²`.
  have : ContMDiffSMul (Unitary.model (V →L[ℝ] V)) 𝓘(ℝ, V) (minSmoothness ℝ 2)
      (unitary (V →L[ℝ] V)) V := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  rw [← h, AssociatedBundle.curvatureOperator_covariantDerivative_of_eventuallyEq_mk β hβ
    (cov.isConnectionForm_orthonormalFrameConnectionForm hcov) hs
    (hs.frame_symm_apply (hτx.of_le (by simp))) hX hY
    (.of_forall fun y ↦ associatedLinearIsometryEquiv_symm_apply (s y) (τ y)),
    associatedLinearIsometryEquiv_mk]
  -- The Lie algebra of the orthogonal group acts on `V` by skew-adjoint endomorphisms.
  exact congrArg (s x).frame (fundamentalLinearMap_unitary_apply _ _)

/-- **The curvature form of a metric connection vanishes in the flat directions of the
connection.** Let `ω` be the connection form of `∇` on the orthonormal frame bundle, with curvature
`F_ω = dω + ½ [ω ∧ ω]` computed with the Lie bracket `β` of the Lie algebra of the orthogonal
group, and let `s` be a family of orthonormal frames of `E`, `C²` at `x` as a section of the frame
bundle. If the curvature tensor of `∇` satisfies `R^∇(a, b) = 0` for two tangent vectors `a` and
`b` at `x`, then `(s^* F_ω)(a, b) = 0`. -/
theorem mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero
    (hcov : cov.IsMetricCompatible) (β : 𝔬(V) →L[ℝ] 𝔬(V) →L[ℝ] 𝔬(V))
    (hβ : ∀ a b : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)),
      β a b = ⁅a, b⁆)
    {s : ∀ y, Fiber ℝ F E V y} {x : B} {a b : TangentSpace IB x}
    (hs : ContMDiffAt IB (IB.prod (Unitary.model (V →L[ℝ] V))) 2
      (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩) x)
    (h : cov.curvatureTensor x a b = 0) :
    mpullback (F := 𝔬(V)) IB (IB.prod (Unitary.model (V →L[ℝ] V)))
      (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, s y⟩)
      (gaugeCurvature β (cov.orthonormalFrameConnectionForm V hcov)).val x ![a, b] = 0 := by
  obtain ⟨X, hX, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ a
  obtain ⟨Y, hY, rfl⟩ := FiberBundle.exists_contMDiff_section_eq IB EB ∞ b
  -- An element of the Lie algebra vanishes if it annihilates every vector `v`; extend the vector
  -- `s x v` to a smooth section of `E`.
  refine (Unitary.lieAlgebraEquiv (V →L[ℝ] V)).injective ((Subtype.ext
    (ContinuousLinearMap.ext fun v ↦ (s x).frame.injective ?_)).trans (map_zero _).symm)
  obtain ⟨τ, hτ, hτx⟩ := FiberBundle.exists_contMDiff_section_eq IB F ∞ ((s x).frame v)
  have key := cov.curvatureOperator_eq_frame_gaugeCurvature_orthonormalFrameConnectionForm hcov β
    hβ hs isOpen_univ (Set.mem_univ x) hτ.contMDiffOn ((hX x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp))
  rw [← cov.curvatureTensor_apply x hX hY hτ, h, hτx, LinearIsometryEquiv.symm_apply_apply] at key
  simpa using key.symm

variable (V) in
/-- **The curvature form of a metric connection vanishes in the flat directions of the
connection**, with the Lie bracket supplied. The Lie bracket of the Lie algebra of the orthogonal
group `O(V)`, read on its model space, is a continuous bilinear map `β`, and the curvature form of
the connection form of `∇` computed with `β`, pulled back along a family `t` of orthonormal frames
that is `C²` at `x`, vanishes on every pair of tangent vectors on which the curvature of `∇` does.

This is `mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero` with `β` and its bracket
identity provided by the lemma. Use it at a concrete `V` such as `EuclideanSpace ℝ (Fin n)`: there,
synthesising the Lie group instance of `O(V)` and checking the bracket identity against the
expected type at the call site time out, whereas for a general `V` both are cheap. -/
theorem exists_bracket_mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero
    (hcov : cov.IsMetricCompatible) :
    ∃ β : GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) →L[ℝ]
        GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)) →L[ℝ]
          GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)),
      (∀ a b, β a b = ⁅a, b⁆) ∧
      ∀ (t : ∀ y, Fiber ℝ F E V y) (x : B) (a b : TangentSpace IB x),
        ContMDiffAt IB (IB.prod (Unitary.model (V →L[ℝ] V))) 2
          (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V)
            ⟨y, t y⟩) x →
        cov.curvatureTensor x a b = 0 →
        mpullback (F := GroupLieAlgebra (Unitary.model (V →L[ℝ] V)) (unitary (V →L[ℝ] V)))
          IB (IB.prod (Unitary.model (V →L[ℝ] V)))
          (fun y ↦ ManifoldTotalSpace.homeomorph (unitary (V →L[ℝ] V)) (Fiber ℝ F E V) ⟨y, t y⟩)
          (gaugeCurvature β (cov.orthonormalFrameConnectionForm V hcov)).val x ![a, b] = 0 := by
  have : LieGroup (Unitary.model (V →L[ℝ] V)) (minSmoothness ℝ 3) (unitary (V →L[ℝ] V)) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    infer_instance
  have hβ := GroupLieAlgebra.bracketCLM_apply (E := 𝔬(V)) (Unitary.model (V →L[ℝ] V))
    (unitary (V →L[ℝ] V))
  exact ⟨GroupLieAlgebra.bracketCLM (E := 𝔬(V)) (Unitary.model (V →L[ℝ] V))
    (unitary (V →L[ℝ] V)), hβ, fun t x a b ht h ↦
      cov.mpullback_gaugeCurvature_orthonormalFrameConnectionForm_eq_zero hcov _ hβ ht h⟩

end CovariantDerivative

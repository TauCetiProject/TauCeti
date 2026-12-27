/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Geometry.Manifold.VectorField.LieBracket
public import Mathlib.Topology.Homotopy.Contractible
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Geometry.Manifold.Complex.LeviForm
public import TauCeti.Geometry.Manifold.ContMDiff.Subtype
public import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import Mathlib.Analysis.Normed.Module.Connected
import TauCeti.Geometry.Manifold.MFDeriv.Chart.Basic
import TauCeti.Geometry.Manifold.VectorField.LieBracket
import TauCeti.Geometry.Manifold.VectorField.Opens

/-!
# The open unit ball as a complex manifold

For a complex normed space `E`, `TauCeti.ComplexUnitBall E` is the open unit ball of `E` as a
complex manifold. It is a type synonym for the open subset `TauCeti.unitBallOpens E`, so
that it can carry Riemannian metrics and distances other than those restricted from `E`. For
`E = ℂⁿ` with its Euclidean norm it is the bounded model of complex hyperbolic `n`-space.

All charts of the ball are the inclusion `coe` into `E`, so its calculus is that of `E`: tangent
vectors are vectors of `E`, and the Levi form of a function `u ∘ coe` is that of `u`.

## Main definitions

* `TauCeti.ComplexUnitBall E`: the open unit ball as a complex manifold.
* `TauCeti.ComplexUnitBall.map`: the map of balls induced by a linear isometry.

## Main results

* `TauCeti.ComplexUnitBall.chartAt_target`, `TauCeti.ComplexUnitBall.coe_chartAt_symm`: every chart
  of the ball maps it onto the open unit ball of `E`, with inverse the identity there.
  `TauCeti.ComplexUnitBall.mfderiv_chartAt_symm_apply`: the differential of that inverse is the
  identity.
* `TauCeti.ComplexUnitBall.measurableEmbedding_coe`: the inclusion is a measurable embedding, so
  σ-finite measures on `E` pull back to σ-finite measures on the ball.
* `TauCeti.ComplexUnitBall.contMDiff_coe` and `TauCeti.ComplexUnitBall.contMDiff_coe_comp_iff`:
  the inclusion is smooth, and smoothness of maps into the ball is tested in `E`.
* `TauCeti.ComplexUnitBall.homeomorphBall`: the homeomorphism with the subtype `Metric.ball 0 1`.
* `TauCeti.ComplexUnitBall.mfderiv_apply`: the differential of a map of balls
  `ComplexUnitBall E → ComplexUnitBall F` which is the restriction of a map `A : E → F` is the
  derivative of `A`. `TauCeti.ComplexUnitBall.mfderiv_apply_of_hasFDerivAt_coe` and
  `TauCeti.ComplexUnitBall.mfderiv_comp_coe_apply` are the versions for maps from a normed space
  into the ball and from the ball into a normed space. In particular the differential of the
  inclusion is the identity (`TauCeti.ComplexUnitBall.mfderiv_coe_apply`).
* `TauCeti.ComplexUnitBall.contMDiff_vectorField_comp_coe`,
  `TauCeti.ComplexUnitBall.mlieBracket_vectorField_comp_coe`: the restriction of a vector field on
  `E` to the ball is smooth, and restriction commutes with the Lie bracket.
* `TauCeti.ComplexUnitBall.contMDiff_map`, `TauCeti.ComplexUnitBall.mfderiv_map_apply`: the map of
  balls induced by a linear isometry `L` is analytic, with differential `L`.
* `TauCeti.ComplexUnitBall.manifoldLeviForm_comp_coe`: the Levi form of `u ∘ coe` is that of `u`.
-/

public section

open Manifold TopologicalSpace
open scoped ContDiff Manifold

noncomputable section

namespace TauCeti

variable (E : Type*) [NormedAddCommGroup E]

/-- The open unit ball of a complex normed space `E` as a complex manifold. It is a type synonym
for the open subset `TauCeti.unitBallOpens E`, so that it can carry its own Riemannian
metric and distance. -/
def ComplexUnitBall : Type _ := unitBallOpens E

/- `ComplexUnitBall E` is a type synonym for the open subset `unitBallOpens E`; the `show`
terms below unfold the synonym to read the subtype fields. -/

namespace ComplexUnitBall

instance instTopologicalSpace : TopologicalSpace (ComplexUnitBall E) :=
  inferInstanceAs (TopologicalSpace (unitBallOpens E))

instance instChartedSpace : ChartedSpace E (ComplexUnitBall E) :=
  inferInstanceAs (ChartedSpace E (unitBallOpens E))

instance instT3Space : T3Space (ComplexUnitBall E) :=
  inferInstanceAs (T3Space (unitBallOpens E))

instance instSecondCountableTopology [SecondCountableTopology E] :
    SecondCountableTopology (ComplexUnitBall E) :=
  inferInstanceAs (SecondCountableTopology (unitBallOpens E))

variable {E}

instance instMeasurableSpace : MeasurableSpace (ComplexUnitBall E) :=
  borel _

instance instBorelSpace : BorelSpace (ComplexUnitBall E) :=
  ⟨rfl⟩

/-- The point of `E` represented by a point of the ball. -/
@[coe]
def coe (x : ComplexUnitBall E) : E :=
  (show unitBallOpens E from x).val

instance instCoeOut : CoeOut (ComplexUnitBall E) E := ⟨coe⟩

/-- The point of the ball represented by a vector of norm less than `1`. -/
def mk (x : E) (hx : ‖x‖ < 1) : ComplexUnitBall E :=
  (⟨x, mem_unitBallOpens.2 hx⟩ : unitBallOpens E)

@[simp]
theorem coe_mk (x : E) (hx : ‖x‖ < 1) : (mk x hx : E) = x :=
  (rfl)

/-- Points of the ball have norm less than `1`. -/
theorem norm_coe_lt_one (x : ComplexUnitBall E) : ‖(x : E)‖ < 1 :=
  mem_unitBallOpens.1 (show unitBallOpens E from x).property

/-- The function `1 - ‖x‖²` is positive on the ball. -/
theorem one_sub_norm_sq_pos (x : ComplexUnitBall E) : 0 < 1 - ‖(x : E)‖ ^ 2 := by
  nlinarith [norm_nonneg (x : E), x.norm_coe_lt_one]

@[simp]
theorem mk_coe (x : ComplexUnitBall E) : mk (x : E) x.norm_coe_lt_one = x :=
  (rfl)

theorem coe_injective : Function.Injective (coe : ComplexUnitBall E → E) :=
  Subtype.val_injective

@[simp, norm_cast]
theorem coe_inj {x y : ComplexUnitBall E} : (x : E) = y ↔ x = y :=
  coe_injective.eq_iff

@[ext]
theorem ext {x y : ComplexUnitBall E} (h : (x : E) = y) : x = y :=
  coe_injective h

/-- The points of `E` coming from the ball are those of norm less than `1`. -/
@[simp]
theorem range_coe : Set.range (coe : ComplexUnitBall E → E) = Metric.ball 0 1 :=
  (Subtype.range_coe (s := (unitBallOpens E : Set E))).trans (coe_unitBallOpens E)

/-- The origin is the base point of the ball. -/
instance instZero : Zero (ComplexUnitBall E) := ⟨mk 0 (by simp)⟩

@[simp]
theorem coe_zero : ((0 : ComplexUnitBall E) : E) = 0 :=
  (rfl)

instance instInhabited : Inhabited (ComplexUnitBall E) := ⟨0⟩

/-- Every chart of the ball is its inclusion in `E`. -/
@[simp]
theorem chartAt_apply (x y : ComplexUnitBall E) : chartAt E x y = (y : E) := by
  -- the charts of the ball are, by definition of its instance, those of `unitBallOpens E`
  change chartAt E (show unitBallOpens E from x) (show unitBallOpens E from y) = _
  rw [TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq, OpenPartialHomeomorph.subtypeRestr_coe]
  -- the restriction of the identity to the subtype is the coercion, which is `coe` by definition
  rfl

/-- The charts of the ball do not depend on the base point. -/
theorem chartAt_eq (x y : ComplexUnitBall E) : chartAt E x = chartAt E y := by
  -- the charts of the ball are, by definition of its instance, those of `unitBallOpens E`
  change chartAt E (show unitBallOpens E from x) = chartAt E (show unitBallOpens E from y)
  rw [TopologicalSpace.Opens.chartAt_eq, TopologicalSpace.Opens.chartAt_eq, chartAt_self_eq,
    chartAt_self_eq]

/-- Every chart of the ball is defined on the whole ball. -/
@[simp]
theorem chartAt_source (x : ComplexUnitBall E) : (chartAt E x).source = Set.univ :=
  Set.eq_univ_of_forall fun y ↦ chartAt_eq y x ▸ mem_chart_source E y

/-- Every chart of the ball takes values in the open unit ball of `E`. -/
@[simp]
theorem chartAt_target (x : ComplexUnitBall E) : (chartAt E x).target = Metric.ball 0 1 := by
  rw [← (chartAt E x).image_source_eq_target, chartAt_source, Set.image_univ, ← range_coe]
  exact congrArg Set.range (funext (chartAt_apply x))

/-- The inverse of every chart of the ball sends a point of the ball, read in `E`, to itself. -/
@[simp]
theorem chartAt_symm_coe (x y : ComplexUnitBall E) : (chartAt E x).symm (y : E) = y := by
  simpa using (chartAt E x).left_inv (x := y) (by simp)

/-- The inverse of every chart of the ball sends a vector of norm less than `1` to the point of
the ball it represents. -/
@[simp]
theorem coe_chartAt_symm (x : ComplexUnitBall E) {y : E} (hy : ‖y‖ < 1) :
    ((chartAt E x).symm y : E) = y := by
  simpa using congrArg coe (chartAt_symm_coe x (mk y hy))

/-- The inclusion of the ball into `E` is an open embedding. -/
theorem isOpenEmbedding_coe : Topology.IsOpenEmbedding (coe : ComplexUnitBall E → E) :=
  (unitBallOpens E).isOpen.isOpenEmbedding_subtypeVal

/-- The inclusion of the ball into `E` is continuous. -/
@[fun_prop]
theorem continuous_coe : Continuous (coe : ComplexUnitBall E → E) :=
  isOpenEmbedding_coe.continuous

variable (E) in
/-- The manifold `ComplexUnitBall E` is homeomorphic to the subtype `Metric.ball 0 1` of `E`. -/
def homeomorphBall : ComplexUnitBall E ≃ₜ Metric.ball (0 : E) 1 where
  toFun x := ⟨x, mem_ball_zero_iff.2 x.norm_coe_lt_one⟩
  invFun w := mk w (mem_ball_zero_iff.1 w.property)
  left_inv := mk_coe
  right_inv w := Subtype.ext (coe_mk _ (mem_ball_zero_iff.1 w.property))
  continuous_toFun := continuous_coe.subtype_mk _
  continuous_invFun := isOpenEmbedding_coe.isInducing.continuous_iff.2 <|
    continuous_subtypeVal.congr fun w ↦ (coe_mk _ (mem_ball_zero_iff.1 w.property)).symm

@[simp]
theorem coe_homeomorphBall (x : ComplexUnitBall E) : (homeomorphBall E x : E) = x :=
  (rfl)

@[simp]
theorem coe_homeomorphBall_symm (w : Metric.ball (0 : E) 1) : ((homeomorphBall E).symm w : E) = w :=
  coe_mk _ (mem_ball_zero_iff.1 w.property)

/-- The inclusion of the ball into `E` is a measurable embedding. -/
theorem measurableEmbedding_coe [MeasurableSpace E] [BorelSpace E] :
    MeasurableEmbedding (coe : ComplexUnitBall E → E) :=
  isOpenEmbedding_coe.measurableEmbedding

/-- A σ-finite measure on `E` pulls back to a σ-finite measure on the ball. -/
instance instSigmaFiniteComapCoe [MeasurableSpace E] [BorelSpace E]
    (μ : MeasureTheory.Measure E) [MeasureTheory.SigmaFinite μ] :
    MeasureTheory.SigmaFinite (μ.comap (coe : ComplexUnitBall E → E)) :=
  .comap μ measurableEmbedding_coe.measurable.nullMeasurable

/-- The open unit ball is contractible, being convex. In particular it is simply connected. -/
instance instContractibleSpace [NormedSpace ℝ E] : ContractibleSpace (ComplexUnitBall E) :=
  have : ContractibleSpace (Metric.ball (0 : E) 1) := Metric.contractibleSpace_ball one_pos
  (isOpenEmbedding_coe.isEmbedding.toHomeomorph.trans (.setCongr range_coe)).contractibleSpace

section Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedSpace 𝕜 E]

/-- The open unit ball is a manifold, analytic over every scalar field of `E`. -/
instance instIsManifold : IsManifold 𝓘(𝕜, E) ω (ComplexUnitBall E) :=
  inferInstanceAs (IsManifold 𝓘(𝕜, E) ω (unitBallOpens E))

/-- The inclusion of the ball into `E` is analytic. -/
theorem contMDiff_coe {n : ℕ∞ω} :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E) n (coe : ComplexUnitBall E → E) :=
  contMDiff_subtypeVal (U := unitBallOpens E)

/-- A map into the ball is `C^n` iff its composite with the inclusion into `E` is. -/
@[simp]
theorem contMDiff_coe_comp_iff
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω} {f : M → ComplexUnitBall E} :
    ContMDiff I 𝓘(𝕜, E) n (coe ∘ f) ↔ ContMDiff I 𝓘(𝕜, E) n f :=
  TauCeti.ContMDiff.subtypeVal_comp_iff (unitBallOpens E) (f : M → unitBallOpens E)

/-- Following a map into the ball by the inclusion into `E` does not change its differential. -/
theorem mfderiv_coe_comp_apply
    {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 F H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {f : M → ComplexUnitBall E} {x : M}
    (v : TangentSpace I x) :
    mfderiv I 𝓘(𝕜, E) (coe ∘ f) x v = mfderiv I 𝓘(𝕜, E) f x v :=
  TauCeti.Manifold.mfderiv_subtype_val_comp_apply (U := unitBallOpens E)
    (f := (f : M → unitBallOpens E)) v

/-- If a map `f` between balls is the restriction of a map `A` between the ambient spaces, with
derivative `L` at `x`, then the differential of `f` at `x` is `L`. -/
theorem mfderiv_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : ComplexUnitBall E → ComplexUnitBall F} {A : E → F} {L : E →L[𝕜] F}
    {x : ComplexUnitBall E} (hA : HasFDerivAt A L (x : E)) (hf : ∀ y, (f y : F) = A y) (v : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) f x v = L v := by
  -- Read the base point of `hA` as a point of the open subset, as in the general lemma.
  have hA' : HasFDerivAt A L (show unitBallOpens E from x).val := hA
  have h := TauCeti.Manifold.mfderiv_apply_of_subtype_val_comp_eq (I := 𝓘(𝕜, E)) (I' := 𝓘(𝕜, F))
    (U := unitBallOpens E) (V := unitBallOpens F) (x := x) (f := f) (funext hf) v
  rw [hA'.hasMFDerivAt.mfderiv] at h
  exact h

/-- If a map `f` from a normed space into the ball has, read in `E`, the derivative `L` at `y`, then
its differential at `y` is `L`. -/
theorem mfderiv_apply_of_hasFDerivAt_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : F → ComplexUnitBall E} {L : F →L[𝕜] E} {y : F} (hf : HasFDerivAt (fun z ↦ (f z : E)) L y)
    (v : F) : mfderiv 𝓘(𝕜, F) 𝓘(𝕜, E) f y v = L v := by
  -- the tangent spaces of `F` and `E` are `F` and `E` by definition
  exact (mfderiv_coe_comp_apply (𝕜 := 𝕜) (f := f) v).symm.trans
    (DFunLike.congr_fun hf.hasMFDerivAt.mfderiv v)

/-- The differential at `x` of the restriction to the ball of a map `f` on `E` is the derivative
of `f` at `x`. -/
theorem mfderiv_comp_coe_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {L : E →L[𝕜] F} {x : ComplexUnitBall E} (hf : HasFDerivAt f L (x : E)) (v : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) (fun y : ComplexUnitBall E ↦ f y) x v = L v := by
  -- `coe` is the inclusion of the open subset `unitBallOpens E`, and the tangent spaces of the ball
  -- and of `E` are `E`, by definition.
  exact (TauCeti.Manifold.mfderiv_comp_subtype_val_apply (U := unitBallOpens E) (f := f) (x := x)
    v).trans (DFunLike.congr_fun hf.hasMFDerivAt.mfderiv v)

/-- The differential of the inclusion of the ball in `E` is the identity. -/
@[simp]
theorem mfderiv_coe_apply (x : ComplexUnitBall E) (v : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (coe : ComplexUnitBall E → E) x v = v :=
  mfderiv_comp_coe_apply (hasFDerivAt_id (𝕜 := 𝕜) (x : E)) v

/-- The restriction to the ball of a map on `E` is differentiable where the map is. -/
theorem mdifferentiableAt_comp_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
    {f : E → F} {x : ComplexUnitBall E} (hf : DifferentiableAt 𝕜 f (x : E)) :
    MDifferentiableAt 𝓘(𝕜, E) 𝓘(𝕜, F) (fun y : ComplexUnitBall E ↦ f y) x :=
  hf.mdifferentiableAt.comp x ((contMDiff_coe (n := 1) x).mdifferentiableAt one_ne_zero)

/-- The differential of the inverse of every chart of the ball is the identity. -/
@[simp]
theorem mfderiv_chartAt_symm_apply (x : ComplexUnitBall E) {y : E} (hy : ‖y‖ < 1) (v : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, E) (chartAt E x).symm y v = v := by
  have h := mfderiv_chartAt_symm_self (𝕜 := 𝕜) (E := E) (mk y hy)
  rw [chartAt_eq _ x, chartAt_apply, coe_mk] at h
  exact DFunLike.congr_fun h v

/-- A function on `E` which is `C^n` at the points of the ball restricts to a `C^n` function on
the ball. -/
theorem contMDiff_comp_coe {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {n : ℕ∞ω}
    {f : E → F} (hf : ∀ x : E, ‖x‖ < 1 → ContDiffAt 𝕜 n f x) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n fun x : ComplexUnitBall E ↦ f x := fun x ↦
  (hf x x.norm_coe_lt_one).contMDiffAt.comp x (contMDiff_coe x)

/-- A vector field on `E`, restricted to the open subset `unitBallOpens E`. -/
private theorem tangentSpaceOpenEquiv_symm_comp (X : E → E) :
    (fun y : unitBallOpens E ↦ (TauCeti.Manifold.tangentSpaceOpenEquiv (I := 𝓘(𝕜, E)) y).symm
      (X y : TangentSpace 𝓘(𝕜, E) (y : E))) = fun y : unitBallOpens E ↦ X y :=
  funext fun y ↦ TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := 𝓘(𝕜, E)) y _

/-- The restriction to the ball of a vector field on `E` which is `C^n` at the points of the ball is
`C^n`. -/
theorem contMDiff_vectorField_comp_coe {n : ℕ∞ω} {X : E → E}
    (hX : ∀ x : E, ‖x‖ < 1 → ContDiffAt 𝕜 n X x) :
    ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, E).tangent n fun x : ComplexUnitBall E ↦
      (⟨x, X x⟩ : TangentBundle 𝓘(𝕜, E) (ComplexUnitBall E)) := fun x ↦
  -- the ball is the open subset `unitBallOpens E` by definition
  (TauCeti.Manifold.contMDiffAt_restrictOpen_vectorField (U := unitBallOpens E) (x := x)
    (X := fun y ↦ (X y : TangentSpace 𝓘(𝕜, E) y))
    (contMDiffAt_vectorSpace_iff_contDiffAt.2 (hX x x.norm_coe_lt_one))).congr_of_eventuallyEq
      (.of_forall fun y ↦ congrArg (Bundle.TotalSpace.mk' E y)
        (congrFun (tangentSpaceOpenEquiv_symm_comp (𝕜 := 𝕜) X) y).symm)

/-- The Lie bracket of the restrictions to the ball of two vector fields on `E` is the restriction
of their Lie bracket. -/
theorem mlieBracket_vectorField_comp_coe [CompleteSpace E] {X Y : E → E} {x : ComplexUnitBall E}
    (hX : ContDiffAt 𝕜 1 X (x : E)) (hY : ContDiffAt 𝕜 1 Y (x : E)) :
    VectorField.mlieBracket 𝓘(𝕜, E) (fun y : ComplexUnitBall E ↦ X y)
      (fun y : ComplexUnitBall E ↦ Y y) x = VectorField.lieBracket 𝕜 X Y x := by
  have h := TauCeti.Manifold.mlieBracket_restrictOpen_vectorField (U := unitBallOpens E) (x := x)
    (X := fun y ↦ (X y : TangentSpace 𝓘(𝕜, E) y)) (Y := fun y ↦ (Y y : TangentSpace 𝓘(𝕜, E) y))
    (contMDiffAt_vectorSpace_iff_contDiffAt.2 hX) (contMDiffAt_vectorSpace_iff_contDiffAt.2 hY)
  -- by definition the ball is the open subset `unitBallOpens E`, and its tangent spaces are `E`
  exact (congrArg₂ (fun V W ↦ VectorField.mlieBracket 𝓘(𝕜, E) V W x)
    (tangentSpaceOpenEquiv_symm_comp (𝕜 := 𝕜) X)
    (tangentSpaceOpenEquiv_symm_comp (𝕜 := 𝕜) Y)).symm.trans
      ((h.trans (TauCeti.Manifold.tangentSpaceOpenEquiv_symm_apply (I := 𝓘(𝕜, E)) _ _)).trans
        (congrFun VectorField.mlieBracket_eq_lieBracket (x : E)))

end Manifold

section Map

variable [NormedSpace ℂ E] {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

/-- The map of unit balls induced by a linear isometry `L : E → F`. For an inclusion of a subspace
it is the inclusion of a sub-ball through the origin. -/
def map (L : E →ₗᵢ[ℂ] F) (x : ComplexUnitBall E) : ComplexUnitBall F :=
  mk (L x) (by rw [L.norm_map]; exact x.norm_coe_lt_one)

@[simp]
theorem coe_map (L : E →ₗᵢ[ℂ] F) (x : ComplexUnitBall E) : (map L x : F) = L x :=
  coe_mk _ _

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜 ℂ] [NormedSpace 𝕜 E]
  [IsScalarTower 𝕜 ℂ E] [NormedSpace 𝕜 F] [IsScalarTower 𝕜 ℂ F]

/-- The map of balls induced by a linear isometry is analytic, over every scalar field of `ℂ`. -/
theorem contMDiff_map {n : ℕ∞ω} (L : E →ₗᵢ[ℂ] F) : ContMDiff 𝓘(𝕜, E) 𝓘(𝕜, F) n (map L) := by
  rw [← contMDiff_coe_comp_iff, show coe ∘ map L = fun x : ComplexUnitBall E ↦ L x from
    funext (coe_map L)]
  exact contMDiff_comp_coe (f := L) fun _ _ ↦
    (L.toContinuousLinearMap.restrictScalars 𝕜).contDiff.contDiffAt

/-- The differential of the map of balls induced by a linear isometry `L` is `L`. -/
@[simp]
theorem mfderiv_map_apply (L : E →ₗᵢ[ℂ] F) (x : ComplexUnitBall E) (v : E) :
    mfderiv 𝓘(𝕜, E) 𝓘(𝕜, F) (map L) x v = L v :=
  mfderiv_apply (L.toContinuousLinearMap.restrictScalars 𝕜).hasFDerivAt (coe_map L) v

end Map

section Levi

variable [NormedSpace ℂ E]

/-- **The Levi form on the ball is computed in `E`**: the Levi form at `x` of the restriction to
the ball of a function `u` on `E` is the Levi form of `u` at `x`. -/
@[simp]
theorem manifoldLeviForm_comp_coe (u : E → ℝ) (x : ComplexUnitBall E) :
    manifoldLeviForm E (fun y : ComplexUnitBall E ↦ u y) x = leviForm u (x : E) := by
  rw [manifoldLeviForm_def, chartAt_apply]
  refine leviForm_congr_of_eventuallyEq ?_
  filter_upwards [(chartAt E x).open_target.mem_nhds (mem_chart_target E x)] with y hy
  exact congrArg u ((chartAt_apply x _).symm.trans ((chartAt E x).right_inv hy))

end Levi

end ComplexUnitBall

end TauCeti

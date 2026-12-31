/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne
public import TauCeti.Geometry.Manifold.DifferentialForm.LocalPrimitive.Basic
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.Basic
import TauCeti.Geometry.Manifold.Riemannian.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual

/-!
# Metric duals of real one-forms

The metric dual `α.metricDual` represents a real one-form by the Riemannian inner product.
It vanishes exactly at the zeros of the form and agrees with the gradient of every local
primitive. A `Cⁿ` form has a `Cⁿ` dual for a `Cⁿ` metric. In particular, the negative dual of
a smooth closed one-form is a smooth vector field even when no global potential exists.
Conversely, a smooth vector field `X` is the metric dual of the smooth one-form `X♭ = ⟪X, ·⟫`
(`TauCeti.SmoothForm.metricFlat`, `TauCeti.SmoothForm.metricDual_metricFlat`), and `(σ♯)♭ = σ`
(`TauCeti.SmoothForm.metricFlat_metricDual`).

The construction uses the fibrewise Riesz equivalence and the degree-one alternating-map
identification. The potential comparison fixes the sign for descending trajectories:
`df(-α.metricDual) = -‖α.metricDual‖²` wherever `df = α`.

## References

* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 1.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002), §1.
-/

public noncomputable section

open Bundle Filter Set
open scoped ContDiff Manifold Topology

namespace TauCeti

open Riemannian.Tensor

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

namespace RoughForm

/-- The metric dual of a real one-form, using the Riemannian metric on each tangent fibre. -/
def metricDual (α : RoughForm I M ℝ 1) (x : M) : TangentSpace I x :=
  rieszDual x ((ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (ι := Fin 1) 0).symm (α x))

/-- The metric dual is the Riesz representative of the degree-one form. -/
theorem metricDual_def (α : RoughForm I M ℝ 1) (x : M) :
    α.metricDual x = rieszDual x
      ((ContinuousAlternatingMap.ofSubsingletonLIE
        (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (ι := Fin 1) 0).symm (α x)) :=
  (rfl)

variable {α : RoughForm I M ℝ 1} {x : M}

/-- Pairing the metric dual with a vector evaluates the one-form on that vector. -/
@[simp]
theorem inner_metricDual (v : TangentSpace I x) :
    inner ℝ (α.metricDual x) v = α x ![v] := by
  simp [metricDual_def, ContinuousAlternatingMap.ofSubsingleton_symm_apply_apply,
    Matrix.vec_single_eq_const]

/-- The metric dual is uniquely determined by its pairing with tangent vectors. -/
theorem eq_metricDual_iff {w : TangentSpace I x} :
    w = α.metricDual x ↔ ∀ v, inner ℝ w v = α x ![v] := by
  exact ⟨fun h v ↦ h ▸ inner_metricDual v, fun h ↦
    ext_inner_right ℝ fun v ↦ (h v).trans (inner_metricDual v).symm⟩

/-- A one-form is the covector `⟪α♯, ·⟫` of its metric dual `α♯`. -/
theorem apply_eq_ofSubsingleton_innerSL_metricDual :
    α x = ContinuousAlternatingMap.ofSubsingleton ℝ (TangentSpace I x) ℝ (0 : Fin 1)
      (innerSL ℝ (α.metricDual x)) := by
  ext v
  rw [ContinuousAlternatingMap.ofSubsingleton_apply_apply, innerSL_apply_apply, inner_metricDual]
  congr 1
  funext i
  rw [Fin.fin_one_eq_zero i, Matrix.cons_val_zero]

/-- The metric dual vanishes precisely at the zeros of the form. -/
@[simp]
theorem metricDual_eq_zero_iff : α.metricDual x = 0 ↔ α x = 0 := by
  simp only [metricDual_def, LinearIsometryEquiv.map_eq_zero_iff]

/-- The zero one-form has zero metric dual. -/
@[simp]
theorem metricDual_zero : (0 : RoughForm I M ℝ 1).metricDual = 0 := by
  funext x
  simp

/-- Metric duality is additive. -/
@[simp]
theorem metricDual_add (α β : RoughForm I M ℝ 1) :
    (α + β).metricDual = α.metricDual + β.metricDual := by
  funext x
  simp only [metricDual_def, Pi.add_apply, LinearIsometryEquiv.map_add]

/-- Metric duality commutes with real scalar multiplication. -/
@[simp]
theorem metricDual_smul (c : ℝ) (α : RoughForm I M ℝ 1) :
    (c • α).metricDual = c • α.metricDual := by
  funext x
  simp [metricDual_def]

/-- Negating the form reverses its metric dual. -/
@[simp]
theorem metricDual_neg (α : RoughForm I M ℝ 1) : (-α).metricDual = -α.metricDual := by
  funext x
  simp only [metricDual_def, Pi.neg_apply, map_neg]
  exact (rieszDual (I := I) x).toLinearEquiv.map_neg _

/-- Evaluating a form on its dual gives the squared length of the dual. -/
theorem apply_metricDual : α x ![α.metricDual x] = ‖α.metricDual x‖ ^ 2 := by
  rw [← inner_metricDual, real_inner_self_eq_norm_sq]

/-- The negative dual decreases a local potential at the squared speed. -/
theorem apply_neg_metricDual : α x ![-α.metricDual x] = -‖α.metricDual x‖ ^ 2 := by
  have h := inner_metricDual (α := α) (-α.metricDual x)
  simpa only [inner_neg_right, real_inner_self_eq_norm_sq] using h.symm

/-- The dual of the differential of a function is its Riemannian gradient. -/
@[simp]
theorem metricDual_mextDeriv_ofFunction (f : M → ℝ) :
    (mextDeriv (RoughForm.ofFunction I f)).metricDual = Manifold.mgradient I f := by
  funext x
  rw [metricDual_def, Manifold.mgradient_def, mextDeriv_ofFunction]
  simp

end RoughForm

/-- On the domain of a local primitive, metric duality is the ordinary gradient. -/
theorem IsPrimitiveOn.metricDual_eq_mgradient {α : RoughForm I M ℝ 1}
    {f : M → ℝ} {U : Set M} (hf : IsPrimitiveOn α f U) {x : M} (hx : x ∈ U) :
    α.metricDual x = Manifold.mgradient I f x := by
  rw [← RoughForm.metricDual_mextDeriv_ofFunction]
  simp only [RoughForm.metricDual_def, hf.mextDeriv_eq x hx]

/-- A local primitive decreases in the negative metric-dual direction at the squared speed. -/
theorem IsPrimitiveOn.mvfderiv_neg_metricDual {α : RoughForm I M ℝ 1}
    {f : M → ℝ} {U : Set M} (hf : IsPrimitiveOn α f U) {x : M} (hx : x ∈ U) :
    mvfderiv I f x (-α.metricDual x) = -‖α.metricDual x‖ ^ 2 := by
  rw [hf.metricDual_eq_mgradient hx, Manifold.mvfderiv_apply_neg_mgradient]

/-- For a `Cⁿ` metric a `Cⁿ` real one-form has a `Cⁿ` metric-dual vector field. -/
theorem IsSmoothForm.contMDiff_metricDual {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {α : RoughForm I M ℝ 1} (hα : IsSmoothForm I n α) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, α.metricDual x⟩ : TangentBundle I M)) := by
  let Φ := fun x ↦ (ContinuousAlternatingMap.ofSubsingletonLIE
    (𝕜 := ℝ) (E := TangentSpace I x) (F := ℝ) (ι := Fin 1) 0).symm (α x)
  have hΦ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun x ↦ TotalSpace.mk' (E →L[ℝ] ℝ) x (Φ x)) :=
    isSmoothForm_ofSubsingleton_iff.mp (by simpa [Φ] using hα)
  intro x
  simp only [RoughForm.metricDual_def]
  refine contMDiffAt_rieszDual x (mem_chart_source H x) fun j ↦ ?_
  have hframe := contMDiffAt_chartLocalFrame (I := I) (n := n) x j
  have h := (hΦ x).clm_bundle_apply hframe
  rw [contMDiffAt_section_iff] at h
  simpa only [Trivial.eq_trivialization M ℝ, Trivial.trivialization_apply] using h

/-- For a continuous metric, the norm of the metric dual of a continuous one-form is
continuous. -/
theorem IsSmoothForm.continuous_norm_metricDual
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {α : RoughForm I M ℝ 1} (hα : IsSmoothForm I 0 α) :
    Continuous (fun x ↦ ‖α.metricDual x‖) := by
  have : IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
    IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle (IB := I) (n := 0)
  have : IsManifold I ((0 : ℕ∞ω) + 1) M := by
    simpa only [zero_add] using (inferInstance : IsManifold I 1 M)
  exact (continuous_norm_bundle E (fun x : M ↦ TangentSpace I x)).comp
    hα.contMDiff_metricDual.continuous

/-- A continuous one-form has a uniformly positive dual norm on any compact region without
zeros, including the empty region. -/
theorem IsSmoothForm.exists_pos_le_norm_metricDual
    [IsContMDiffRiemannianBundle I 0 E (fun x : M ↦ TangentSpace I x)]
    {α : RoughForm I M ℝ 1} {K : Set M} (hα : IsSmoothForm I 0 α)
    (hK : IsCompact K) (hne : ∀ x ∈ K, α x ≠ 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ K, c ≤ ‖α.metricDual x‖ := by
  exact hK.exists_forall_le' hα.continuous_norm_metricDual.continuousOn fun x hx ↦
    norm_pos_iff.mpr (mt RoughForm.metricDual_eq_zero_iff.mp (hne x hx))

/-- The negative metric dual has the same regularity as the form and metric. -/
theorem IsSmoothForm.contMDiff_neg_metricDual {n : ℕ∞ω} [IsManifold I (n + 1) M]
    [IsContMDiffRiemannianBundle I n E (fun x : M ↦ TangentSpace I x)]
    {α : RoughForm I M ℝ 1} (hα : IsSmoothForm I n α) :
    ContMDiff I I.tangent n (fun x ↦ (⟨x, -α.metricDual x⟩ : TangentBundle I M)) := by
  simpa only [RoughForm.metricDual_neg, Pi.neg_apply] using hα.neg.contMDiff_metricDual

namespace SmoothForm

variable [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

/-- For a smooth metric, the metric dual of a smooth one-form is a smooth vector field. -/
theorem contMDiff_metricDual (σ : SmoothForm I M ℝ 1) :
    ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, RoughForm.metricDual σ.val x⟩ : TangentBundle I M)) := by
  have : IsManifold I (∞ + 1) M := by simpa using (inferInstance : IsManifold I ∞ M)
  exact σ.isSmoothForm.contMDiff_metricDual

/-- For a smooth metric, the metric dual of a smooth one-form is differentiable at every
point. -/
theorem mdifferentiableAt_metricDual (σ : SmoothForm I M ℝ 1) (x : M) :
    MDiffAt (T% (RoughForm.metricDual σ.val)) x :=
  (σ.contMDiff_metricDual x).mdifferentiableAt (by simp)

omit [IsManifold I ∞ M] [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)] in
/-- The metric dual of a smooth one-form is the Riesz representative of its section of the
cotangent bundle. -/
theorem metricDual_eq_rieszDual_degreeOneEquiv (σ : SmoothForm I M ℝ 1) (x : M) :
    RoughForm.metricDual σ.val x = rieszDual x (degreeOneEquiv σ x) :=
  ext_inner_right ℝ fun v ↦ by
    rw [RoughForm.inner_metricDual, inner_rieszDual, degreeOneEquiv_apply_apply_vec]

omit [FiniteDimensional ℝ E] in
/-- The smooth one-form `X♭ = ⟪X, ·⟫` of a smooth vector field `X`, as a linear map in `X`. -/
def metricFlat : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯ →ₗ[ℝ] SmoothForm I M ℝ 1 :=
  degreeOneEquiv.symm.toLinearMap ∘ₗ
    { toFun X := ⟨fun x ↦ innerSL ℝ (X x),
        IsContMDiffRiemannianBundle.contMDiff_innerSL.clm_bundle_apply X.contMDiff⟩
      map_add' X Y := by ext x v; simp
      map_smul' c X := by ext x v; simp }

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
@[simp]
theorem metricFlat_apply (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) (x : M)
    (v : Fin 1 → TangentSpace I x) : (metricFlat X).val x v = inner ℝ (X x) (v 0) :=
  degreeOneEquiv_symm_apply_apply _ x v

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- `X ↦ X♭` commutes with multiplication by smooth functions: `(f X)♭ = f X♭`. -/
@[simp]
theorem metricFlat_smul_function (f : C^∞⟮I, M; ℝ⟯)
    (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    metricFlat (f • X) = funSMulₗ f (metricFlat X) := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  simp only [metricFlat_apply, coe_funSMulₗ, _root_.smul_apply, ContMDiffSection.smul_apply,
    real_inner_smul_left, smul_eq_mul]

omit [IsManifold I ∞ M] in
/-- The metric dual of `X♭` is `X`. -/
@[simp]
theorem metricDual_metricFlat (X : Cₛ^∞⟮I; E, fun x : M ↦ TangentSpace I x⟯) :
    RoughForm.metricDual (metricFlat X).val = X :=
  funext fun x ↦ (RoughForm.eq_metricDual_iff.2 fun v ↦ by simp).symm

/-- The one-form `(σ♯)♭` of the metric dual of a smooth one-form `σ` is `σ`. -/
@[simp]
theorem metricFlat_metricDual (σ : SmoothForm I M ℝ 1) :
    metricFlat ⟨RoughForm.metricDual σ.val, σ.contMDiff_metricDual⟩ = σ := by
  refine Subtype.ext (funext fun x ↦ ContinuousAlternatingMap.ext fun v ↦ ?_)
  rw [metricFlat_apply]
  exact (RoughForm.inner_metricDual (v 0)).trans (congrArg _ (FinVec.etaExpand_eq v))

end SmoothForm

end TauCeti

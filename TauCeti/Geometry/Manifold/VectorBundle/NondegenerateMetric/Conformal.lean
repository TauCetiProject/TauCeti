/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Musical
public import TauCeti.Geometry.Manifold.VectorBundle.NondegenerateMetric.Signature
public import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Conformal
public import TauCeti.LinearAlgebra.BilinearForm.Dual.Form
public import TauCeti.LinearAlgebra.QuadraticForm.Signature
public import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Conformal change of a nondegenerate metric

Multiplying a nondegenerate metric `g` of class `C^k` by a nowhere vanishing function `f` of
class `C^k` gives another nondegenerate metric `f • g` of class `C^k`. For the factor `e^{2u}`
with `u` of class `C^k` this is the conformal change `e^{2u} g`.

A positive factor keeps the signature at every point, and a negative factor exchanges the
positive and negative inertia indices. Every nonzero factor keeps strongness. Rescaling is
compatible with lowering the regularity and with the positive-definite specialization: the
rescaling of a Riemannian metric by a positive function, read as a nondegenerate metric, is the
rescaling of the nondegenerate metric.

## Main definitions

* `TauCeti.Manifold.ContMDiffNondegenerateMetric.rescale`: the metric `f • g` for a nowhere
  vanishing function `f` of class `C^k`.
* `TauCeti.Manifold.ContMDiffNondegenerateMetric.conformal`: the conformal change `e^{2u} g`.

## Main results

* `rescale_one`, `rescale_rescale`, `rescale_inv_rescale`, `rescale_rescale_inv`: the action laws
  of rescaling.
* `conformal_zero`, `conformal_conformal`: the action laws of the conformal change.
* `toBilinForm_rescale`: the bilinear form of `f • g` at `x` is `f x` times that of `g`.
* `dualForm_rescale`: the inverse metric of `f • g` is `f⁻¹ • g⁻¹`.
* `ofLE_rescale`, `ofLE_conformal`: compatibility with lowering the regularity.
* `signature_rescale_apply_of_pos`, `signature_rescale_apply_of_neg`: signatures at a point.
* `signature_rescale_of_pos`, `signature_rescale_of_neg`, `signature_conformal`: signatures.
* `isStrong_rescale_iff`, `isStrong_conformal_iff`: strongness.
* `Bundle.ContMDiffRiemannianMetric.toNondegenerateMetric_rescale`: compatibility with the
  rescaling of Riemannian metrics.
* `Bundle.ContMDiffRiemannianMetric.conformal_ofRiemannianBundle_apply`: the conformal change by
  `φ` of a Riemannian metric `g`, read as a nondegenerate metric, is `f g` for `f = e^{2φ}`.
-/

public section

noncomputable section

open Bundle
open scoped ContDiff Manifold

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

namespace ContMDiffNondegenerateMetric

variable (g : ContMDiffNondegenerateMetric (I := I) (M := M) k)

/-- The nondegenerate metric `f • g` obtained by multiplying a nondegenerate metric `g` of class
`C^k` by a nowhere vanishing function `f` of class `C^k`. -/
def rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0) :
    ContMDiffNondegenerateMetric (I := I) (M := M) k where
  toContMDiffSection := ⟨fun x ↦ f x • g x, hf.smul_section g.contMDiff⟩
  symm x := ⟨fun v w ↦ by
    simp [g.apply_comm x v w]⟩
  nondegenerate x := by
    have key : ∀ v : TangentSpace I x, (∀ w, f x * g x v w = 0) → v = 0 := fun v hv ↦
      (g.nondegenerate x).1 v fun w ↦ by
        simpa [hf0 x] using hv w
    refine ⟨fun v hv ↦ key v fun w ↦ ?_, fun w hw ↦ key w fun v ↦ ?_⟩
    · simpa using hv w
    · simpa [g.apply_comm x w v] using hw v

/-- The rescaled metric `f • g` is `f x` times `g` in the tangent space at `x`. -/
@[simp]
theorem rescale_apply (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0) (x : M)
    (v w : TangentSpace I x) : g.rescale f hf hf0 x v w = f x * g x v w :=
  (rfl)

/-- The bilinear form of the rescaled metric `f • g` at `x` is `f x` times that of `g`. -/
theorem rescale_apply_eq_smul (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0)
    (x : M) : g.rescale f hf hf0 x = f x • g x :=
  (rfl)

/-- The algebraic bilinear form of the rescaled metric `f • g` at `x` is `f x` times that of `g`. -/
theorem toBilinForm_rescale (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0) (x : M) :
    (g.rescale f hf hf0 x).toBilinForm = f x • (g x).toBilinForm :=
  LinearMap.ext₂ fun v w ↦ by simp

/-- The inverse metric of the rescaled metric `f • g` at `x` is `(f x)⁻¹` times that of `g`. -/
@[simp]
theorem dualForm_rescale [FiniteDimensional ℝ E] (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf0 : ∀ x, f x ≠ 0) (x : M) :
    (g.rescale f hf hf0 x).toBilinForm.dualForm ((g.rescale f hf hf0).nondegenerate x) =
      (f x)⁻¹ • (g x).toBilinForm.dualForm (g.nondegenerate x) := by
  simp only [toBilinForm_rescale]
  exact LinearMap.BilinForm.dualForm_smul (g.nondegenerate x) (hf0 x) _

/-- Rescaling by the constant function `1` does not change the metric. -/
@[simp]
theorem rescale_one : g.rescale (fun _ ↦ 1) contMDiff_const (fun _ ↦ one_ne_zero) = g :=
  ext fun x v w ↦ by simp

/-- Rescaling `f • g` by `h` is rescaling `g` by the product `h f`. -/
@[simp]
theorem rescale_rescale {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0)
    {h : M → ℝ} (hh : ContMDiff I 𝓘(ℝ) k h) (hh0 : ∀ x, h x ≠ 0) :
    (g.rescale f hf hf0).rescale h hh hh0 =
      g.rescale (fun x ↦ h x * f x) (hh.mul hf) (fun x ↦ mul_ne_zero (hh0 x) (hf0 x)) :=
  ext fun x v w ↦ by simp [mul_assoc]

/-- Rescaling `f • g` by `f⁻¹` gives back `g`. -/
theorem rescale_inv_rescale {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0) :
    (g.rescale f hf hf0).rescale (fun x ↦ (f x)⁻¹) (hf.inv₀ hf0)
      (fun x ↦ inv_ne_zero (hf0 x)) = g :=
  ext fun x v w ↦ by simp [inv_mul_cancel₀ (hf0 x)]

/-- Rescaling `f⁻¹ • g` by `f` gives back `g`. -/
theorem rescale_rescale_inv {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0) :
    (g.rescale (fun x ↦ (f x)⁻¹) (hf.inv₀ hf0) (fun x ↦ inv_ne_zero (hf0 x))).rescale f hf
      hf0 = g :=
  ext fun x v w ↦ by simp [mul_inv_cancel₀ (hf0 x)]

/-- Rescaling commutes with lowering the regularity. -/
theorem ofLE_rescale {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0) {l : ℕ∞ω}
    (hlk : l ≤ k) :
    (g.rescale f hf hf0).ofLE hlk = (g.ofLE hlk).rescale f (hf.of_le hlk) hf0 :=
  ext fun _ _ _ ↦ by simp

/-- The quadratic form of the rescaled metric at `x` is `f x` times that of `g`. -/
theorem toQuadraticMap_rescale {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0)
    (x : M) :
    (g.rescale f hf hf0 x).toBilinForm.toQuadraticMap =
      f x • (g x).toBilinForm.toQuadraticMap := by
  ext v
  simp

/-- Rescaling keeps the signature at a point where the factor is positive. -/
theorem signature_rescale_apply_of_pos {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf0 : ∀ x, f x ≠ 0) {x : M} (hx : 0 < f x) :
    (g.rescale f hf hf0).signature x = g.signature x :=
  Prod.ext
    (by rw [signature_fst, signature_fst, toQuadraticMap_rescale,
      QuadraticForm.sigPos_smul_of_pos _ hx])
    (by rw [signature_snd, signature_snd, toQuadraticMap_rescale,
      QuadraticForm.sigNeg_smul_of_pos _ hx])

/-- Rescaling exchanges the positive and negative inertia indices at a point where the factor
is negative. -/
theorem signature_rescale_apply_of_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf0 : ∀ x, f x ≠ 0) {x : M} (hx : f x < 0) :
    (g.rescale f hf hf0).signature x = (g.signature x).swap :=
  Prod.ext
    (by rw [signature_fst, Prod.fst_swap, signature_snd, toQuadraticMap_rescale,
      QuadraticForm.sigPos_smul_of_neg _ hx])
    (by rw [signature_snd, Prod.snd_swap, signature_fst, toQuadraticMap_rescale,
      QuadraticForm.sigNeg_smul_of_neg _ hx])

/-- Rescaling by a positive function keeps the signature at every point. -/
theorem signature_rescale_of_pos {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf_pos : ∀ x, 0 < f x) :
    (g.rescale f hf fun x ↦ (hf_pos x).ne').signature = g.signature :=
  funext fun x ↦ g.signature_rescale_apply_of_pos hf _ (hf_pos x)

/-- Rescaling by a negative function exchanges the positive and negative inertia indices at
every point. -/
theorem signature_rescale_of_neg {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f)
    (hf_neg : ∀ x, f x < 0) :
    (g.rescale f hf fun x ↦ (hf_neg x).ne).signature = fun x ↦ (g.signature x).swap :=
  funext fun x ↦ g.signature_rescale_apply_of_neg hf _ (hf_neg x)

/-- Rescaling by a nowhere vanishing function keeps strongness: `f • g` is strong exactly when
`g` is. -/
@[simp]
theorem isStrong_rescale_iff {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) k f) (hf0 : ∀ x, f x ≠ 0) :
    (g.rescale f hf hf0).IsStrong ↔ g.IsStrong := by
  simp only [isStrong_iff, rescale_apply_eq_smul]
  exact forall_congr' fun x ↦ ContinuousLinearMap.isInvertible_smul_iff (hf0 x)

/-- The conformal change `e^{2u} g` of a nondegenerate metric `g` of class `C^k` by a function `u`
of class `C^k`. -/
def conformal (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) k u) :
    ContMDiffNondegenerateMetric (I := I) (M := M) k :=
  g.rescale (fun x ↦ Real.exp (2 * u x))
    (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu))
    (fun _ ↦ (Real.exp_pos _).ne')

/-- The conformal change `e^{2u} g` is the rescaling by `e^{2u}`. -/
theorem conformal_eq_rescale (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) k u) :
    g.conformal u hu = g.rescale (fun x ↦ Real.exp (2 * u x))
      (Real.contDiff_exp.comp_contMDiff (contMDiff_const.mul hu))
      (fun _ ↦ (Real.exp_pos _).ne') :=
  (rfl)

/-- The conformal change `e^{2u} g` is `e^{2u(x)}` times `g` in the tangent space at `x`. -/
@[simp]
theorem conformal_apply (u : M → ℝ) (hu : ContMDiff I 𝓘(ℝ) k u) (x : M)
    (v w : TangentSpace I x) : g.conformal u hu x v w = Real.exp (2 * u x) * g x v w := by
  rw [conformal_eq_rescale, rescale_apply]

/-- The conformal change by the zero function does not change the metric. -/
@[simp]
theorem conformal_zero : g.conformal (fun _ ↦ 0) contMDiff_const = g :=
  ext fun x v w ↦ by simp

/-- Two successive conformal changes, by `u` and then by `v`, are the conformal change by
`u + v`. -/
@[simp]
theorem conformal_conformal {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) k u) {v : M → ℝ}
    (hv : ContMDiff I 𝓘(ℝ) k v) :
    (g.conformal u hu).conformal v hv = g.conformal (u + v) (hu.add hv) :=
  ext fun x a b ↦ by
    simp only [conformal_apply, Pi.add_apply, ← mul_assoc, ← Real.exp_add]
    ring_nf

/-- The conformal change commutes with lowering the regularity. -/
theorem ofLE_conformal {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) k u) {l : ℕ∞ω} (hlk : l ≤ k) :
    (g.conformal u hu).ofLE hlk = (g.ofLE hlk).conformal u (hu.of_le hlk) :=
  ext fun _ _ _ ↦ by simp

/-- A conformal change keeps the signature at every point. -/
@[simp]
theorem signature_conformal {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) k u) :
    (g.conformal u hu).signature = g.signature := by
  rw [conformal_eq_rescale]
  exact g.signature_rescale_of_pos _ fun _ ↦ Real.exp_pos _

/-- A conformal change keeps strongness. -/
@[simp]
theorem isStrong_conformal_iff {u : M → ℝ} (hu : ContMDiff I 𝓘(ℝ) k u) :
    (g.conformal u hu).IsStrong ↔ g.IsStrong := by
  rw [conformal_eq_rescale]
  exact g.isStrong_rescale_iff _ _

end ContMDiffNondegenerateMetric

end TauCeti.Manifold

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k : ℕ∞ω}

/-- The rescaling of a Riemannian metric by a positive function, read as a nondegenerate metric,
is the rescaling of the nondegenerate metric. -/
theorem toNondegenerateMetric_rescale
    (g : ContMDiffRiemannianMetric I k E (fun x : M ↦ TangentSpace I x)) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ) k f) (hf_pos : ∀ x, 0 < f x) :
    (g.rescale f hf hf_pos).toNondegenerateMetric =
      g.toNondegenerateMetric.rescale f hf fun x ↦ (hf_pos x).ne' :=
  TauCeti.Manifold.ContMDiffNondegenerateMetric.ext fun _ _ _ ↦ by simp

/-- The conformal change by `φ` of `g`, regarded as a nondegenerate metric, is `f g` for
`f = e^(2φ)`. -/
theorem conformal_ofRiemannianBundle_apply
    (g : ContMDiffRiemannianMetric I ∞ E (fun x : M ↦ TangentSpace I x))
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ) ∞ f) (hf_pos : ∀ x, 0 < f x) {φ : M → ℝ}
    (hfφ : ∀ x, f x = Real.exp (2 * φ x)) (hφ : ContMDiff I 𝓘(ℝ) ∞ φ) (x : M)
    (v w : TangentSpace I x) :
    (letI : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩;
      (TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle I M).conformal φ hφ) x v w =
    (g.rescale f hf hf_pos).inner x v w := by
  let _ : RiemannianBundle (fun x : M ↦ TangentSpace I x) := ⟨g.toRiemannianMetric⟩
  rw [TauCeti.Manifold.ContMDiffNondegenerateMetric.conformal_apply,
    TauCeti.Manifold.ContMDiffNondegenerateMetric.ofRiemannianBundle_apply,
    inner_riemannianBundle, rescale_inner, hfφ]

end Bundle.ContMDiffRiemannianMetric

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Basic
public import TauCeti.Geometry.Lie.TestFunction.Convolution.Basic
public import TauCeti.MeasureTheory.Group.HaarMeasureWithValues.RCLike
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Lie.Basic
import TauCeti.MeasureTheory.Integral.Bochner.LocallyConstant

/-!
# Convolution of adelic test functions

Let `G` be a real Lie group with a measure `μ` that is finite on compact sets, and `Gf` a Hausdorff
topological group with a complex-valued Haar measure `ν`. The convolution of adelic test functions
in `C_c^∞(G) ⊗ C_c^∞(Gf)` is the tensor product of the two convolutions,
`(a ⊗ f) * (b ⊗ k) = (a * b) ⊗ (f * k)`.

On underlying functions it is the convolution on the product group. For a general `ν` this is an
iterated integral (`TauCeti.AdelicTestFunction.toFunction_convolution`), and if `ν` comes from a
measure `m` on `Gf` it is
`(F * F') p = ∫ F q * F' (q⁻¹ * p) d(μ × m)(q)`
(`TauCeti.AdelicTestFunction.toFunction_convolution_ofMeasureRCLike`).

## Main definitions

* `TauCeti.AdelicTestFunction.convolution μ ν`: the convolution, a `ℂ`-bilinear map.

## Main results

* `TauCeti.AdelicTestFunction.convolution_assoc`: convolution is associative if `μ` is left
  invariant.
* `TauCeti.AdelicTestFunction.support_convolution_subset`,
  `TauCeti.AdelicTestFunction.tsupport_convolution_subset`: `supp (F * F') ⊆ supp F * supp F'`.
* `TauCeti.AdelicTestFunction.integrable_toFunction`: adelic test functions are integrable for a
  product measure.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

noncomputable section

open Function LocallyConstant MeasureTheory Set
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [MeasurableSpace G] [OpensMeasurableSpace G] (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf] [IsTopologicalGroup Gf] [T2Space Gf]
  (ν : HaarMeasureWithValues ℂ Gf)

/-- The **convolution** of adelic test functions, the `ℂ`-bilinear map with
`(a ⊗ f) * (b ⊗ k) = (a * b) ⊗ (f * k)`. -/
def convolution : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf →ₗ[ℂ]
    AdelicTestFunction I G Gf :=
  TensorProduct.map₂ (LieTestFunction.convolution μ) ν.convolution

@[simp]
theorem convolution_tmul (a b : LieTestFunction I G) (f k : compactlySupported ℂ Gf ℂ) :
    convolution μ ν (a ⊗ₜ[ℂ] f) (b ⊗ₜ[ℂ] k) =
      LieTestFunction.convolution μ a b ⊗ₜ[ℂ] ν.convolution f k :=
  (rfl)

/-- Convolution of adelic test functions is associative for a left-invariant measure `μ`. -/
theorem convolution_assoc [MeasurableMul G] [μ.IsMulLeftInvariant]
    (F₁ F₂ F₃ : AdelicTestFunction I G Gf) :
    convolution μ ν (convolution μ ν F₁ F₂) F₃ = convolution μ ν F₁ (convolution μ ν F₂ F₃) := by
  induction F₁ using TensorProduct.inductionOn with
  | add F F' h h' => simp only [map_add, LinearMap.add_apply, h, h']
  | tmul a₁ f₁ =>
    induction F₂ using TensorProduct.inductionOn with
    | add F F' h h' => simp only [map_add, LinearMap.add_apply, h, h']
    | tmul a₂ f₂ =>
      induction F₃ using TensorProduct.inductionOn with
      | add F F' h h' => simp only [map_add, h, h']
      | tmul a₃ f₃ =>
        simp only [convolution_tmul, LieTestFunction.convolution_assoc, ν.convolution_assoc]

/-! ### The underlying function of a convolution -/

omit [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G] in
/-- The integrand of the convolution of two pure tensors. -/
private theorem convolution_finiteSlice_tmul_apply (a b : LieTestFunction I G)
    (f k : compactlySupported ℂ Gf ℂ) (x g : G) (h : Gf) :
    (ν.convolution (finiteSlice I Gf x (a ⊗ₜ[ℂ] f)) (finiteSlice I Gf (x⁻¹ * g) (b ⊗ₜ[ℂ] k)) :
        LocallyConstant Gf ℂ) h =
      a x * b (x⁻¹ * g) * (ν.convolution f k : LocallyConstant Gf ℂ) h := by
  simp only [finiteSlice_tmul, map_smul, LinearMap.smul_apply, Submodule.coe_smul,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  ring

/-- The archimedean integrand of a convolution of adelic test functions is integrable. -/
theorem integrable_convolution_finiteSlice (F F' : AdelicTestFunction I G Gf) (g : G) (h : Gf) :
    Integrable (fun x ↦ (ν.convolution (finiteSlice I Gf x F) (finiteSlice I Gf (x⁻¹ * g) F') :
      LocallyConstant Gf ℂ) h) μ := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
    exact h₁.add h₂
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ =>
      simp only [map_add, Submodule.coe_add, FunLike.coe_add, Pi.add_apply]
      exact h₁.add h₂
    | tmul b k =>
      simp only [convolution_finiteSlice_tmul_apply]
      exact (LieTestFunction.integrable_mul_inv_mul μ a b g).mul_const _

/-- **The function underlying a convolution**, for a general complex-valued Haar measure `ν` on
`Gf`: `(F * F') (g, h) = ∫ x, (F (x, ·) ⋆ F' (x⁻¹ * g, ·)) h ∂μ`. -/
theorem toFunction_convolution (F F' : AdelicTestFunction I G Gf) (g : G) (h : Gf) :
    toFunction I G Gf (convolution μ ν F F') (g, h) =
      ∫ x, (ν.convolution (finiteSlice I Gf x F) (finiteSlice I Gf (x⁻¹ * g) F') :
        LocallyConstant Gf ℂ) h ∂μ := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ =>
    simp only [map_add, LinearMap.add_apply, Submodule.coe_add, FunLike.coe_add, Pi.add_apply,
      h₁, h₂]
    exact (integral_add (integrable_convolution_finiteSlice μ ν F₁ F' g h)
      (integrable_convolution_finiteSlice μ ν F₂ F' g h)).symm
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ =>
      simp only [map_add, Submodule.coe_add, FunLike.coe_add, Pi.add_apply, h₁, h₂]
      exact (integral_add (integrable_convolution_finiteSlice μ ν (a ⊗ₜ[ℂ] f) F₁ g h)
        (integrable_convolution_finiteSlice μ ν (a ⊗ₜ[ℂ] f) F₂ g h)).symm
    | tmul b k =>
      simp only [convolution_finiteSlice_tmul_apply, convolution_tmul, toFunction_tmul,
        LieTestFunction.convolution_apply]
      exact (integral_mul_const _ _).symm

/-! ### Supports -/

/-- **Support of a convolution**: `supp (F * F') ⊆ supp F * supp F'` in `G × Gf`. -/
theorem support_convolution_subset (F F' : AdelicTestFunction I G Gf) :
    support (toFunction I G Gf (convolution μ ν F F')) ⊆
      support (toFunction I G Gf F) * support (toFunction I G Gf F') := by
  rintro ⟨g, h⟩ hp
  obtain ⟨x, hx⟩ : ∃ x, (ν.convolution (finiteSlice I Gf x F) (finiteSlice I Gf (x⁻¹ * g) F') :
      LocallyConstant Gf ℂ) h ≠ 0 := by
    by_contra! h0
    exact hp (by simp only [toFunction_convolution, h0, integral_zero])
  obtain ⟨y, hy, z, hz, hyz⟩ := ν.support_convolution_subset _ _ hx
  rw [mem_support, finiteSlice_apply] at hy hz
  exact ⟨(x, y), hy, (x⁻¹ * g, z), hz, Prod.ext (mul_inv_cancel_left x g) hyz⟩

/-- The support closure of a convolution lies in the product of the support closures. -/
theorem tsupport_convolution_subset (F F' : AdelicTestFunction I G Gf) :
    tsupport (toFunction I G Gf (convolution μ ν F F')) ⊆
      tsupport (toFunction I G Gf F) * tsupport (toFunction I G Gf F') := by
  have := I.t2Space_of_lieGroup ∞ (G := G)
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  exact closure_minimal ((support_convolution_subset μ ν F F').trans
    (mul_subset_mul (subset_tsupport _) (subset_tsupport _)))
    ((hasCompactSupport_toFunction F).isCompact.mul
      (hasCompactSupport_toFunction F').isCompact).isClosed

/-! ### Integrability and convolution on the product group -/

section Product

variable [MeasurableSpace Gf] (m : Measure Gf) [IsFiniteMeasureOnCompacts m]

omit [Group G] [LieGroup I ∞ G] [Group Gf] [IsTopologicalGroup Gf] [T2Space Gf] in
/-- An adelic test function is integrable on `G × Gf` for the product of two measures that are
finite on compact sets. -/
theorem integrable_toFunction [OpensMeasurableSpace Gf] (F : AdelicTestFunction I G Gf) :
    Integrable (toFunction I G Gf F) (μ.prod m) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    simpa only [funext (toFunction_tmul a f)] using
      (a.continuous.integrable_of_hasCompactSupport a.hasCompactSupport).mul_prod
        (compactlySupported.integrable m f)
  | add F F' h₁ h₂ =>
    rw [map_add]
    exact h₁.add h₂

omit [LieGroup I ∞ G] [MeasurableSpace G] [OpensMeasurableSpace G] [IsTopologicalGroup Gf]
  [T2Space Gf] [MeasurableSpace Gf] in
/-- The convolution integrand of two pure tensors on `G × Gf` is a product of functions of the two
variables. -/
private theorem toFunction_tmul_mul_toFunction_tmul (a b : LieTestFunction I G)
    (f k : compactlySupported ℂ Gf ℂ) (p q : G × Gf) :
    toFunction I G Gf (a ⊗ₜ[ℂ] f) q * toFunction I G Gf (b ⊗ₜ[ℂ] k) (q⁻¹ * p) =
      a q.1 * b (q.1⁻¹ * p.1) *
        ((f : LocallyConstant Gf ℂ) q.2 * (k : LocallyConstant Gf ℂ) (q.2⁻¹ * p.2)) := by
  simp only [toFunction_tmul, Prod.fst_mul, Prod.snd_mul, Prod.fst_inv, Prod.snd_inv]
  ring

omit [T2Space Gf] in
/-- The convolution integrand `q ↦ F q * F' (q⁻¹ * p)` is integrable on `G × Gf`. -/
theorem integrable_toFunction_mul_toFunction [OpensMeasurableSpace Gf]
    (F F' : AdelicTestFunction I G Gf) (p : G × Gf) :
    Integrable (fun q ↦ toFunction I G Gf F q * toFunction I G Gf F' (q⁻¹ * p)) (μ.prod m) := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ =>
    simp only [map_add, Pi.add_apply, add_mul]
    exact h₁.add h₂
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ =>
      simp only [map_add, Pi.add_apply, mul_add]
      exact h₁.add h₂
    | tmul b k =>
      simp only [toFunction_tmul_mul_toFunction_tmul]
      exact (LieTestFunction.integrable_mul_inv_mul μ a b p.1).mul_prod
        (compactlySupported.integrable_mul_inv_mul m f k p.2)

/-- **Convolution is convolution on the product group**: for the Haar measure on compact open sets
defined by a measure `m` on `Gf`, `(F * F') p = ∫ q, F q * F' (q⁻¹ * p) ∂(μ.prod m)`. -/
theorem toFunction_convolution_ofMeasureRCLike [BorelSpace Gf] [SFinite μ] [SFinite m]
    [m.IsMulLeftInvariant] (F F' : AdelicTestFunction I G Gf) (p : G × Gf) :
    toFunction I G Gf (convolution μ (.ofMeasureRCLike ℂ m) F F') p =
      ∫ q, toFunction I G Gf F q * toFunction I G Gf F' (q⁻¹ * p) ∂(μ.prod m) := by
  rw [integral_prod _ (integrable_toFunction_mul_toFunction μ m F F' p)]
  simp only [toFunction_convolution μ _ F F' p.1 p.2,
    HaarMeasureWithValues.convolution_ofMeasureRCLike_apply, finiteSlice_apply, Prod.inv_mk,
    Prod.mul_def]

end Product

end TauCeti.AdelicTestFunction

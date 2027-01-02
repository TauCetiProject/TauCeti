/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Lie.TestFunction.Adelic.Convolution
public import TauCeti.Geometry.Lie.TestFunction.Adelic.Involution

/-!
# Translations of adelic test functions

Let `G` be a real Lie group and `Gf` a topological group. An element `y` of `G × Gf` acts on the
adelic test functions `C_c^∞(G) ⊗ C_c^∞(Gf)` by left translation, `F ↦ F (y⁻¹ ·)`, and by right
translation, `F ↦ F (· y)`. On pure tensors both are the translations of the two factors. These are
the two regular representations of `G × Gf` on its test functions, and they commute.

Left translation of a convolution translates the first factor, right translation the second, and
the involution `F^* p = conj (F p⁻¹)` exchanges the two translations.

## Main definitions

* `TauCeti.AdelicTestFunction.leftTranslate y`: the left translation `F ↦ F (y⁻¹ ·)`.
* `TauCeti.AdelicTestFunction.rightTranslate y`: the right translation `F ↦ F (· y)`.

## Main results

* `TauCeti.AdelicTestFunction.toFunction_leftTranslate`,
  `TauCeti.AdelicTestFunction.toFunction_rightTranslate`: the functions underlying the translates.
* `TauCeti.AdelicTestFunction.tsupport_leftTranslate`,
  `TauCeti.AdelicTestFunction.tsupport_rightTranslate`: their supports.
* `TauCeti.AdelicTestFunction.leftTranslate_convolution`,
  `TauCeti.AdelicTestFunction.rightTranslate_convolution`: `L(y) (F * F') = L(y) F * F'` for a
  left-invariant measure on `G`, and `R(y) (F * F') = F * R(y) F'`.
* `TauCeti.AdelicTestFunction.involution_leftTranslate`,
  `TauCeti.AdelicTestFunction.involution_rightTranslate`: `(L(y) F)^* = R(y) F^*` and
  `(R(y) F)^* = L(y) F^*`.

## References

* J. Getz, *An introduction to automorphic representations* (course notes), §§3.1–3.4.
* J. Bernstein, B. Krötz, *Smooth Fréchet globalizations of Harish-Chandra modules*, §§2.3–2.5.
-/

public section

noncomputable section

open Function LocallyConstant MeasureTheory
open scoped ContDiff Manifold Pointwise TensorProduct

namespace TauCeti.AdelicTestFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  {Gf : Type*} [TopologicalSpace Gf] [Group Gf]

section Translate

variable [SeparatelyContinuousMul Gf]

/-- **Left translation** `F ↦ F (y⁻¹ ·)` of adelic test functions by an element `y` of `G × Gf`. -/
def leftTranslate (y : G × Gf) : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  TensorProduct.map (LieTestFunction.leftTranslate y.1) (compactlySupportedRep ℂ Gf Gf ℂ y.2)

/-- **Right translation** `F ↦ F (· y)` of adelic test functions by an element `y` of `G × Gf`. -/
def rightTranslate (y : G × Gf) : AdelicTestFunction I G Gf →ₗ[ℂ] AdelicTestFunction I G Gf :=
  TensorProduct.map (LieTestFunction.rightTranslate y.1) (compactlySupportedRightRep ℂ Gf ℂ y.2)

@[simp]
theorem leftTranslate_tmul (y : G × Gf) (a : LieTestFunction I G) (f : compactlySupported ℂ Gf ℂ) :
    leftTranslate y (a ⊗ₜ[ℂ] f) =
      LieTestFunction.leftTranslate y.1 a ⊗ₜ[ℂ] compactlySupportedRep ℂ Gf Gf ℂ y.2 f :=
  (rfl)

@[simp]
theorem rightTranslate_tmul (y : G × Gf) (a : LieTestFunction I G)
    (f : compactlySupported ℂ Gf ℂ) :
    rightTranslate y (a ⊗ₜ[ℂ] f) =
      LieTestFunction.rightTranslate y.1 a ⊗ₜ[ℂ] compactlySupportedRightRep ℂ Gf ℂ y.2 f :=
  (rfl)

/-- The function underlying a left translate: `L(y) F p = F (y⁻¹ * p)`. -/
@[simp]
theorem toFunction_leftTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) (p : G × Gf) :
    toFunction I G Gf (leftTranslate y F) p = toFunction I G Gf F (y⁻¹ * p) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp
  | add F F' h h' => simp only [map_add, Pi.add_apply, h, h']

/-- The function underlying a right translate: `R(y) F p = F (p * y)`. -/
@[simp]
theorem toFunction_rightTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) (p : G × Gf) :
    toFunction I G Gf (rightTranslate y F) p = toFunction I G Gf F (p * y) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp
  | add F F' h h' => simp only [map_add, Pi.add_apply, h, h']

@[simp]
theorem leftTranslate_one (F : AdelicTestFunction I G Gf) : leftTranslate 1 F = F := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp
  | add F F' h h' => simp only [map_add, h, h']

@[simp]
theorem rightTranslate_one (F : AdelicTestFunction I G Gf) : rightTranslate 1 F = F := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp
  | add F F' h h' => simp only [map_add, h, h']

theorem leftTranslate_mul (x y : G × Gf) (F : AdelicTestFunction I G Gf) :
    leftTranslate (x * y) F = leftTranslate x (leftTranslate y F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp [LieTestFunction.leftTranslate_mul]
  | add F F' h h' => simp only [map_add, h, h']

theorem rightTranslate_mul (x y : G × Gf) (F : AdelicTestFunction I G Gf) :
    rightTranslate (x * y) F = rightTranslate x (rightTranslate y F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f => simp [LieTestFunction.rightTranslate_mul]
  | add F F' h h' => simp only [map_add, h, h']

/-- Left and right translations commute. -/
theorem leftTranslate_rightTranslate (x y : G × Gf) (F : AdelicTestFunction I G Gf) :
    leftTranslate x (rightTranslate y F) = rightTranslate y (leftTranslate x F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    have h : LieTestFunction.leftTranslate x.1 (LieTestFunction.rightTranslate y.1 a) =
        LieTestFunction.rightTranslate y.1 (LieTestFunction.leftTranslate x.1 a) :=
      LieTestFunction.ext fun g ↦ by simp [mul_assoc]
    simp only [leftTranslate_tmul, rightTranslate_tmul, h,
      compactlySupportedRightRep_compactlySupportedRep]
  | add F F' h h' => simp only [map_add, h, h']

@[simp]
theorem support_leftTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) :
    support (toFunction I G Gf (leftTranslate y F)) = y • support (toFunction I G Gf F) := by
  ext p
  simp [Set.mem_smul_set_iff_inv_smul_mem]

@[simp]
theorem support_rightTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) :
    support (toFunction I G Gf (rightTranslate y F)) =
      MulOpposite.op y⁻¹ • support (toFunction I G Gf F) := by
  ext p
  simp [Set.mem_smul_set_iff_inv_smul_mem]

/-- Left translation by `y` moves the support closure to its left translate by `y`. -/
@[simp]
theorem tsupport_leftTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) :
    tsupport (toFunction I G Gf (leftTranslate y F)) = y • tsupport (toFunction I G Gf F) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  rw [tsupport, support_leftTranslate, closure_smul, tsupport]

/-- Right translation by `y` moves the support closure to its right translate by `y⁻¹`. -/
@[simp]
theorem tsupport_rightTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) :
    tsupport (toFunction I G Gf (rightTranslate y F)) =
      MulOpposite.op y⁻¹ • tsupport (toFunction I G Gf F) := by
  have := topologicalGroup_of_lieGroup I ∞ (G := G)
  rw [tsupport, support_rightTranslate, closure_smul, tsupport]

/-! ### The involution -/

section Involution

variable [ContinuousInv Gf]

/-- The involution exchanges the two translations: `(L(y) F)^* = R(y) F^*`. -/
theorem involution_leftTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) :
    involution I G Gf (leftTranslate y F) = rightTranslate y (involution I G Gf F) := by
  induction F using TensorProduct.inductionOn with
  | tmul a f =>
    rw [leftTranslate_tmul, involution_tmul, involution_tmul, rightTranslate_tmul]
    congr 1
    · exact LieTestFunction.ext fun g ↦ by simp
    · exact compactlySupported.ext fun h ↦ by simp
  | add F F' h h' => simp only [map_add, h, h']

/-- The involution exchanges the two translations: `(R(y) F)^* = L(y) F^*`. -/
theorem involution_rightTranslate (y : G × Gf) (F : AdelicTestFunction I G Gf) :
    involution I G Gf (rightTranslate y F) = leftTranslate y (involution I G Gf F) := by
  rw [← involution_involution (leftTranslate y _), involution_leftTranslate, involution_involution]

end Involution

end Translate

/-! ### Convolution -/

section Convolution

variable [IsTopologicalGroup Gf] [T2Space Gf] [MeasurableSpace G] [OpensMeasurableSpace G]
  (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (ν : HaarMeasureWithValues ℂ Gf)

/-- Left translation of a convolution translates the first factor: `L(y) (F * F') = L(y) F * F'`,
for a left-invariant measure on `G`. -/
theorem leftTranslate_convolution [MeasurableMul G] [μ.IsMulLeftInvariant] (y : G × Gf)
    (F F' : AdelicTestFunction I G Gf) :
    leftTranslate y (convolution μ ν F F') = convolution μ ν (leftTranslate y F) F' := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b k => simp only [convolution_tmul, leftTranslate_tmul,
        LieTestFunction.leftTranslate_convolution, ν.convolution_compactlySupportedRep_left]

/-- Right translation of a convolution translates the second factor:
`R(y) (F * F') = F * R(y) F'`. -/
theorem rightTranslate_convolution (y : G × Gf) (F F' : AdelicTestFunction I G Gf) :
    rightTranslate y (convolution μ ν F F') = convolution μ ν F (rightTranslate y F') := by
  induction F using TensorProduct.inductionOn with
  | add F₁ F₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
  | tmul a f =>
    induction F' using TensorProduct.inductionOn with
    | add F₁ F₂ h₁ h₂ => simp only [map_add, h₁, h₂]
    | tmul b k =>
      -- Right translation by `y.2` is the action of `op y.2⁻¹` in the opposite group.
      have h (l : compactlySupported ℂ Gf ℂ) : compactlySupportedRightRep ℂ Gf ℂ y.2 l =
          compactlySupportedRep ℂ Gfᵐᵒᵖ Gf ℂ (MulOpposite.op y.2⁻¹) l :=
        compactlySupported.ext fun x ↦ by simp
      simp only [convolution_tmul, rightTranslate_tmul, h,
        LieTestFunction.rightTranslate_convolution, ν.convolution_compactlySupportedRep_right]

end Convolution

end TauCeti.AdelicTestFunction

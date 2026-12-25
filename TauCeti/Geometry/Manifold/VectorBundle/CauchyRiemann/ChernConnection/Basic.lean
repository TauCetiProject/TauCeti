/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
public import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Connection
import TauCeti.Analysis.InnerProductSpace.Complex.Basic
import TauCeti.Geometry.Manifold.ContMDiff.MFDeriv
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
import TauCeti.Geometry.Manifold.VectorBundle.Bilinear.SmulRight
import TauCeti.Geometry.Manifold.VectorBundle.GramSchmidt
import TauCeti.Geometry.Manifold.VectorBundle.Hom.Basic
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.Dual
import TauCeti.Geometry.Manifold.VectorBundle.Riemannian.InnerDerivative

/-!
# The Chern connection of a complex linear Cauchy–Riemann operator

Let `V` be a complex vector bundle over a manifold `M` with an almost complex structure `j`, with a
Hermitian metric: a real fibre metric `⟪·, ·⟫` which multiplication by `i` preserves. Let `D` be a
complex linear real Cauchy–Riemann operator on `V`, such as the Dolbeault operator `∂bar` of a
holomorphic vector bundle. The *Chern connection* of `D` and the metric is the complex linear
connection `∇` on `V` which preserves the metric and has `(0,1)`-part `D`
(`TauCeti.IsChernConnection`). This file proves that it exists, is unique and is as regular as the
data allow. Integrability of `j` or of `D` plays no role.

## The construction

For sections `τ`, `σ` differentiable at `x` and a tangent vector `v`, the three conditions on `∇`
and the invariance of the metric under `i` give

`⟪τ, ∇_v σ⟫ = ½ (d⟪τ, σ⟫ (v) + d⟪i τ, σ⟫ (j v)) - ⟪D_v τ, σ⟫ + ⟪τ, D_v σ⟫`

(`TauCeti.IsChernConnection.inner_apply`). The right hand side is `TauCeti.chernPairing`. It
determines `∇ σ`. The Leibniz rule for `D` makes it tensorial in `τ`, so it also defines a vector
`∇_v σ`, and the same formula shows that `∇` has the required properties. Uniqueness is proved
without the invariance of the metric (`TauCeti.IsChernConnection.apply_eq`).
The first term is the real part of `∂⟪τ, σ⟫`, for the Hermitian form with real part `⟪·, ·⟫`: where
`D τ = 0` and `D σ = 0` the formula says `⟪τ, ∇σ⟫ = ∂⟪τ, σ⟫`.

## Main definitions

* `TauCeti.IsChernConnection j D cov`: `cov` is a Chern connection of `D`.
* `TauCeti.IsRealCauchyRiemannOperator.chernConnection`: the Chern connection of `D`.

## Main results

* `TauCeti.IsRealCauchyRiemannOperator.isChernConnection_chernConnection`: existence.
* `TauCeti.IsChernConnection.apply_eq`: uniqueness, on sections differentiable at the point.
* `TauCeti.IsRealCauchyRiemannOperator.contMDiffCovariantDerivative_chernConnection`: for a
  `C^n` operator and a `C^(n + 1)` metric, the Chern connection is `C^n`.

## References

* J.-P. Demailly, *Complex Analytic and Differential Geometry*, Chapter V, (12.1)–(12.4).
-/

public section

open Bundle Module Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {j : SmoothAlmostComplexStructure I M}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)] [∀ x, NormedAddCommGroup (V x)]
  [∀ x, InnerProductSpace ℝ (V x)] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [FiberBundle F V]
  {D : (Π x : M, V x) → Π x : M, TangentSpace I x →L[ℝ] V x}

open SmoothAlmostComplexStructure (isZeroOneForm_iff dbarSMulRight_apply)

/-! ### The pairing determining the connection -/

variable (j D) in
/-- The value `⟪τ, ∇σ⟫` which the Chern connection `∇` of `D` must have at `x`:
`½ (d⟪τ, σ⟫ (v) + d⟪i τ, σ⟫ (j v)) - ⟪D_v τ, σ⟫ + ⟪τ, D_v σ⟫`
(`TauCeti.IsChernConnection.inner_apply`). -/
def chernPairing (τ σ : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] ℝ :=
  (2⁻¹ : ℝ) • (mvfderiv I (fun y ↦ inner ℝ (τ y) (σ y)) x +
    (mvfderiv I (fun y ↦ inner ℝ (Complex.I • τ y) (σ y)) x).comp (j.toEndomorphism x)) -
    (innerSL ℝ (σ x)).comp (D τ x) + (innerSL ℝ (τ x)).comp (D σ x)

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
theorem chernPairing_apply (τ σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    chernPairing j D τ σ x v =
      2⁻¹ * (mvfderiv I (fun y ↦ inner ℝ (τ y) (σ y)) x v +
        mvfderiv I (fun y ↦ inner ℝ (Complex.I • τ y) (σ y)) x (j x v)) -
        inner ℝ (D τ x v) (σ x) + inner ℝ (τ x) (D σ x v) := by
  rw [real_inner_comm]
  rfl

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)] in
/-- The pairing with first argument `i τ`: multiplication by `i` twice is `-1`. -/
private theorem chernPairing_I_smul_apply (τ σ : Π x : M, V x) (x : M) (v : TangentSpace I x) :
    chernPairing j D (Complex.I • τ) σ x v =
      2⁻¹ * (mvfderiv I (fun y ↦ inner ℝ (Complex.I • τ y) (σ y)) x v -
        mvfderiv I (fun y ↦ inner ℝ (τ y) (σ y)) x (j x v)) -
        inner ℝ (D (Complex.I • τ) x v) (σ x) + inner ℝ (Complex.I • τ x) (D σ x v) := by
  have h : (fun y ↦ inner ℝ (Complex.I • (Complex.I • τ) y) (σ y)) =
      -fun y ↦ inner ℝ (τ y) (σ y) := by
    funext y
    simp [Complex.I_smul_I_smul]
  rw [chernPairing_apply, h, mvfderiv_neg, neg_apply, ← sub_eq_add_neg]
  rfl

variable [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F V] [VectorBundle ℂ F V]
  [IsContMDiffRiemannianBundle I 1 F V] {τ σ σ' : Π x : M, V x} {x : M}

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- The pairing with the derivative of a Chern connection is tensorial in its first argument. -/
theorem IsRealCauchyRiemannOperator.tensorialAt_chernPairing
    (hD : IsRealCauchyRiemannOperator F j D) (hσ : MDiffAt (T% σ) x) :
    TensorialAt I F (fun τ ↦ chernPairing j D τ σ x) x where
  add {τ τ'} hτ hτ' := by
    have hI := hτ.const_smul_section Complex.I
    have hI' := hτ'.const_smul_section Complex.I
    have h₁ := hσ.mvfderiv_inner_bundle_add hτ hτ'
    have h₂ := hσ.mvfderiv_inner_bundle_add hI hI'
    rw [← smul_add] at h₂
    simp only [real_inner_comm _ (σ _)] at h₁ h₂
    ext v
    have h₁v := congrArg (fun L ↦ L v) h₁
    have h₂v := congrArg (fun L ↦ L (j x v)) h₂
    simp only [add_apply] at h₁v h₂v
    rw [chernPairing_apply, h₁v]
    simp only [Pi.smul_apply] at h₂v ⊢
    rw [h₂v]
    simp only [add_apply, chernPairing_apply, hD.add hτ hτ', Pi.add_apply, inner_add_left]
    ring
  smul {f τ} hf hτ := by
    have hI := hτ.const_smul_section Complex.I
    have h₁ := hσ.mvfderiv_inner_bundle_smul_apply hf hτ
    have h₂ := hσ.mvfderiv_inner_bundle_smul_apply hf hI
    have hc : f • Complex.I • τ = Complex.I • f • τ :=
      funext fun y ↦ smul_comm (f y) Complex.I (τ y)
    rw [hc] at h₂
    simp only [real_inner_comm _ (σ _)] at h₁ h₂
    ext v
    have h₂v := h₂ (j x v)
    simp only [Pi.smul_apply] at h₂v
    rw [chernPairing_apply, h₁ v, h₂v]
    simp only [smul_apply, chernPairing_apply, hD.leibniz hτ hf, add_apply,
      dbarSMulRight_apply, Pi.smul_apply', inner_add_left, real_inner_smul_left, smul_eq_mul]
    ring

/-! ### Chern connections -/

variable [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]

variable (j D) in
/-- A connection `∇` on a complex vector bundle with a fibre metric is a *Chern connection* of an
operator `D` with values in `(0,1)`-forms if it is complex linear, preserves the metric and has
`(0,1)`-part `D`. The first and the last condition are imposed on sections at the points where they
are differentiable. -/
structure IsChernConnection (cov : CovariantDerivative I F V) : Prop where
  /-- The connection commutes with multiplication by `i`. -/
  apply_I_smul ⦃σ : Π x : M, V x⦄ ⦃x : M⦄ (hσ : MDiffAt (T% σ) x) :
    cov (Complex.I • σ) x = Complex.I • cov σ x
  /-- The connection preserves the metric. -/
  isMetricCompatible : cov.IsMetricCompatible
  /-- The `(0,1)`-part of the connection is the given operator. -/
  zeroOnePart_apply ⦃σ : Π x : M, V x⦄ ⦃x : M⦄ (hσ : MDiffAt (T% σ) x) :
    j.zeroOnePart (cov σ x) = D σ x

namespace IsChernConnection

variable {cov cov' : CovariantDerivative I F V}

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] in
/-- The derivative along `j v` is determined by the derivative along `v` and the `(0,1)`-part:
`∇_{j v} σ = i ∇_v σ - 2 i D_v σ`. -/
theorem apply_almostComplex (h : IsChernConnection j D cov) (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    cov σ x (j x v) = Complex.I • cov σ x v - (2 : ℝ) • Complex.I • D σ x v := by
  rw [← h.zeroOnePart_apply hσ, j.zeroOnePart_apply, smul_comm Complex.I (2⁻¹ : ℝ), smul_smul,
    mul_inv_cancel₀ two_ne_zero, one_smul, smul_add, Complex.I_smul_I_smul]
  abel

omit [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℂ F V] in
/-- Where `D σ` vanishes, the covariant derivative of a Chern connection is complex linear in the
direction: it is a `(1,0)`-form. -/
theorem apply_almostComplex_of_eq_zero (h : IsChernConnection j D cov) (hσ : MDiffAt (T% σ) x)
    (h0 : D σ x = 0) (v : TangentSpace I x) :
    cov σ x (j x v) = Complex.I • cov σ x v := by
  rw [h.apply_almostComplex hσ, h0, zero_apply, smul_zero, smul_zero, sub_zero]

/-- **The formula for a Chern connection**: `⟪τ, ∇σ⟫` is determined by the metric and `D`. -/
theorem inner_apply (h : IsChernConnection j D cov)
    (hI : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)
    (hτ : MDiffAt (T% τ) x) (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    inner ℝ (τ x) (cov σ x v) = chernPairing j D τ σ x v := by
  have hIτ := hτ.const_smul_section Complex.I
  have hd {τ : Π y : M, V y} (hτ : MDiffAt (T% τ) x) (w : TangentSpace I x) :
      mvfderiv I (fun y ↦ inner ℝ (τ y) (σ y)) x w =
        inner ℝ (cov τ x w) (σ x) + inner ℝ (τ x) (cov σ x w) := by
    simpa using h.isMetricCompatible.mvfderiv_inner_eq (FiberBundle.extend E w) hτ hσ
  have h₂ := hd hIτ (j x v)
  rw [h.apply_I_smul hτ] at h₂
  simp only [Pi.smul_apply, smul_apply] at h₂
  rw [chernPairing_apply, hd hτ, h₂, h.apply_almostComplex hτ, h.apply_almostComplex hσ]
  simp only [inner_sub_right, inner_sub_left, smul_sub, smul_comm Complex.I (2 : ℝ),
    Complex.I_smul_I_smul, inner_neg_left, real_inner_smul_left, real_inner_smul_right, hI]
  ring

/-- **Uniqueness of the Chern connection.** Two Chern connections of the same operator agree on
every section at the points where it is differentiable. The metric need not be Hermitian. -/
theorem apply_eq (h : IsChernConnection j D cov) (h' : IsChernConnection j D cov')
    (hσ : MDiffAt (T% σ) x) : cov σ x = cov' σ x := by
  ext v
  -- The difference `w` of the two derivatives satisfies `⟪a, i w⟫ = ⟪i a, w⟫` for all `a`.
  have key {cov : CovariantDerivative I F V} (h : IsChernConnection j D cov) {τ : Π y : M, V y}
      (hτ : MDiffAt (T% τ) x) :
      inner ℝ (τ x) (Complex.I • cov σ x v) - inner ℝ (Complex.I • τ x) (cov σ x v) =
        mvfderiv I (fun y ↦ inner ℝ (τ y) (σ y)) x (j x v) -
          mvfderiv I (fun y ↦ inner ℝ (Complex.I • τ y) (σ y)) x v +
          2 * inner ℝ (Complex.I • D τ x v) (σ x) + 2 * inner ℝ (τ x) (Complex.I • D σ x v) := by
    have h₁ := h.isMetricCompatible.mvfderiv_inner_eq (fun _ ↦ j x v) hτ hσ
    have h₂ := h.isMetricCompatible.mvfderiv_inner_eq (fun _ ↦ v)
      (hτ.const_smul_section Complex.I) hσ
    beta_reduce at h₁ h₂
    rw [h.apply_almostComplex hτ, h.apply_almostComplex hσ] at h₁
    rw [h.apply_I_smul hτ] at h₂
    simp only [Pi.smul_apply, smul_apply] at h₂
    simp only [inner_sub_right, inner_sub_left, real_inner_smul_left, real_inner_smul_right] at h₁
    linear_combination h₂ - h₁
  obtain ⟨w, hw⟩ : ∃ w, w = cov σ x v - cov' σ x v := ⟨_, rfl⟩
  have hτ := FiberBundle.mdifferentiableAt_extend I F (Complex.I • w)
  have hsub := (key h hτ).trans (key h' hτ).symm
  have hww : inner ℝ (Complex.I • w) (Complex.I • w) = -inner ℝ w w := by
    rw [FiberBundle.extend_apply_self, Complex.I_smul_I_smul] at hsub
    have h₁ : inner ℝ (Complex.I • w) (Complex.I • w) =
        inner ℝ (Complex.I • w) (Complex.I • cov σ x v) -
          inner ℝ (Complex.I • w) (Complex.I • cov' σ x v) := by
      rw [← inner_sub_right, ← smul_sub, ← hw]
    have h₂ : inner ℝ w w = inner ℝ w (cov σ x v) - inner ℝ w (cov' σ x v) := by
      rw [← inner_sub_right, ← hw]
    rw [inner_neg_left, inner_neg_left] at hsub
    linear_combination hsub + h₁ + h₂
  have h0 : inner ℝ w w = 0 :=
    le_antisymm (by linarith [real_inner_self_nonneg (x := Complex.I • w)]) real_inner_self_nonneg
  exact sub_eq_zero.1 (hw.symm.trans (inner_self_eq_zero.1 h0))

end IsChernConnection

/-! ### Existence -/

variable (F j D) in
/-- The vector-valued one-form `∇σ` with `⟪τ, ∇σ⟫ = chernPairing j D τ σ`, written in an
orthonormal basis of the fibre. -/
private def chernDerivative (σ : Π x : M, V x) (x : M) : TangentSpace I x →L[ℝ] V x :=
  haveI := VectorBundle.finiteDimensional ℝ F V x
  ∑ i, (chernPairing j D (FiberBundle.extend F (stdOrthonormalBasis ℝ (V x) i)) σ x).smulRight
    (stdOrthonormalBasis ℝ (V x) i)

omit [∀ x, ContinuousSMul ℂ (V x)] in
private theorem inner_chernDerivative (hD : IsRealCauchyRiemannOperator F j D)
    (hτ : MDiffAt (T% τ) x) (hσ : MDiffAt (T% σ) x) (v : TangentSpace I x) :
    inner ℝ (τ x) (chernDerivative j F D σ x v) = chernPairing j D τ σ x v := by
  have := VectorBundle.finiteDimensional ℝ F V x
  let b := stdOrthonormalBasis ℝ (V x)
  let B := TensorialAt.mkHom _ x (hD.tensorialAt_chernPairing hσ)
  have hB (w : V x) : chernPairing j D (FiberBundle.extend F w) σ x = B w :=
    (TensorialAt.mkHom_apply_eq_extend (hD.tensorialAt_chernPairing hσ) w).symm
  have hBτ : B (τ x) = chernPairing j D τ σ x := TensorialAt.mkHom_apply _ hτ
  rw [← hBτ]
  conv_rhs => rw [← b.sum_repr' (τ x), map_sum]
  simp only [chernDerivative, hB, sum_apply, ContinuousLinearMap.smulRight_apply, inner_sum,
    real_inner_smul_right, map_smul, smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm, mul_comm]

omit [IsManifold I ∞ M] [∀ x, Module ℂ (V x)] [∀ x, IsScalarTower ℝ ℂ (V x)]
  [∀ x, ContinuousSMul ℂ (V x)] [NormedSpace ℂ F] [IsScalarTower ℝ ℂ F] [VectorBundle ℝ F V]
  [VectorBundle ℂ F V] [IsContMDiffRiemannianBundle I 1 F V] [FiniteDimensional ℝ F]
  [ContMDiffVectorBundle 1 F V I] in
private theorem ext_inner_section {a b : V x}
    (h : ∀ τ : Π y : M, V y, MDiffAt (T% τ) x → inner ℝ (τ x) a = inner ℝ (τ x) b) : a = b :=
  ext_inner_left ℝ fun w ↦ by
    simpa using h (FiberBundle.extend F w) (FiberBundle.mdifferentiableAt_extend I F w)

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- For a metric preserved by `i`, `σ ↦ chernDerivative j F D σ` is a covariant derivative. -/
private theorem isCovariantDerivativeOn_chernDerivative (hD : IsRealCauchyRiemannOperator F j D)
    (hI : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w) :
    IsCovariantDerivativeOn F (chernDerivative j F D) univ where
  add {σ σ' x} hσ hσ' _ := by
    ext v
    refine ext_inner_section (F := F) (I := I) fun τ hτ ↦ ?_
    have hIτ := hτ.const_smul_section Complex.I
    have h₂ := hIτ.mvfderiv_inner_bundle_add hσ hσ'
    simp only [Pi.smul_apply] at h₂
    rw [inner_chernDerivative hD hτ (mdifferentiableAt_add_section hσ hσ'), add_apply,
      inner_add_right, inner_chernDerivative hD hτ hσ, inner_chernDerivative hD hτ hσ',
      chernPairing_apply, chernPairing_apply, chernPairing_apply,
      hτ.mvfderiv_inner_bundle_add hσ hσ', h₂, hD.add hσ hσ']
    simp only [add_apply, Pi.add_apply, inner_add_right]
    ring
  leibniz {σ f x} hσ hf _ := by
    ext v
    refine ext_inner_section (F := F) (I := I) fun τ hτ ↦ ?_
    have hIτ := hτ.const_smul_section Complex.I
    have h₂ := hIτ.mvfderiv_inner_bundle_smul_apply hf hσ (j x v)
    simp only [Pi.smul_apply] at h₂
    rw [inner_chernDerivative hD hτ (hf.smul_section hσ), chernPairing_apply,
      hτ.mvfderiv_inner_bundle_smul_apply hf hσ, h₂, hD.leibniz hσ hf]
    simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, inner_add_right,
      real_inner_smul_right, inner_chernDerivative hD hτ hσ, chernPairing_apply,
      dbarSMulRight_apply, Pi.smul_apply', real_inner_I_smul_left (hI x)]
    ring

namespace IsRealCauchyRiemannOperator

/-- **The Chern connection** of a real Cauchy–Riemann operator `D` on a complex vector bundle with
a Hermitian metric, that is a fibre metric preserved by multiplication by `i`. For a complex linear
`D` it is the unique complex linear connection which preserves the metric and has `(0,1)`-part `D`
(`TauCeti.IsRealCauchyRiemannOperator.isChernConnection_chernConnection`,
`TauCeti.IsChernConnection.apply_eq`). -/
def chernConnection (hD : IsRealCauchyRiemannOperator F j D)
    (hI : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w) :
    CovariantDerivative I F V where
  toFun := chernDerivative j F D
  isCovariantDerivativeOnUniv := isCovariantDerivativeOn_chernDerivative hD hI

variable (hD : IsRealCauchyRiemannOperator F j D)
  (hI : ∀ x (v w : V x), inner ℝ (Complex.I • v) (Complex.I • w) = inner ℝ v w)

omit [∀ x, ContinuousSMul ℂ (V x)] in
/-- **The formula for the Chern connection.** It needs no complex linearity of `D`. -/
theorem inner_chernConnection (hτ : MDiffAt (T% τ) x) (hσ : MDiffAt (T% σ) x)
    (v : TangentSpace I x) :
    inner ℝ (τ x) (hD.chernConnection hI σ x v) = chernPairing j D τ σ x v :=
  inner_chernDerivative hD hτ hσ v

/-- **Existence of the Chern connection.** The Chern connection of a complex linear real
Cauchy–Riemann operator `D` is complex linear, preserves the metric and has `(0,1)`-part `D`. -/
theorem isChernConnection_chernConnection (hDℂ : IsComplexLinearOperator F D) :
    IsChernConnection j D (hD.chernConnection hI) where
  apply_I_smul σ x hσ := by
    ext v
    refine ext_inner_section (F := F) (I := I) fun τ hτ ↦ ?_
    have hIτ := hτ.const_smul_section Complex.I
    rw [inner_chernConnection hD hI hτ (hσ.const_smul_section Complex.I), smul_apply,
      ← neg_neg (inner ℝ (τ x) _), ← real_inner_I_smul_left (hI x)]
    have h := inner_chernConnection hD hI hIτ hσ v
    rw [Pi.smul_apply] at h
    have h₁ : (fun y ↦ inner ℝ (τ y) ((Complex.I • σ) y)) =
        -fun y ↦ inner ℝ (Complex.I • τ y) (σ y) := by
      funext y
      simp [real_inner_I_smul_left (hI y)]
    have h₂ : (fun y ↦ inner ℝ (Complex.I • τ y) ((Complex.I • σ) y)) =
        fun y ↦ inner ℝ (τ y) (σ y) := funext fun y ↦ hI y _ _
    rw [h, chernPairing_apply, chernPairing_I_smul_apply, h₁, h₂, hDℂ.complex_I_smul hσ,
      hDℂ.complex_I_smul hτ, mvfderiv_neg, neg_apply]
    simp only [Pi.smul_apply, smul_apply, real_inner_I_smul_left (hI x)]
    ring
  isMetricCompatible := by
    have : IsManifold I 1 M := .of_le (n := ∞) (by simp)
    refine (CovariantDerivative.isMetricCompatible_iff _).2 fun {x X σ τ} _ hσ hτ ↦ ?_
    have h (y : M) : inner ℝ (Complex.I • τ y) (σ y) = -inner ℝ (Complex.I • σ y) (τ y) := by
      rw [real_inner_I_smul_left (hI y), real_inner_comm]
    have h' : (fun y ↦ inner ℝ (Complex.I • τ y) (σ y)) =
        -fun y ↦ inner ℝ (Complex.I • σ y) (τ y) := funext h
    have h'' : (fun y ↦ inner ℝ (τ y) (σ y)) = fun y ↦ inner ℝ (σ y) (τ y) :=
      funext fun y ↦ real_inner_comm _ _
    beta_reduce
    rw [real_inner_comm (τ x), inner_chernConnection hD hI hτ hσ,
      inner_chernConnection hD hI hσ hτ, chernPairing_apply, chernPairing_apply, h', h'',
      mvfderiv_neg, neg_apply, real_inner_comm (σ x) (D τ x (X x)),
      real_inner_comm (τ x) (D σ x (X x))]
    ring
  zeroOnePart_apply σ x hσ := by
    ext v
    refine ext_inner_section (F := F) (I := I) fun τ hτ ↦ ?_
    have hIτ := hτ.const_smul_section Complex.I
    have h := inner_chernConnection hD hI hIτ hσ (j x v)
    rw [chernPairing_I_smul_apply, j.apply_apply, map_neg, hDℂ.complex_I_smul hτ, smul_apply,
      isZeroOneForm_iff.1 (hD.isZeroOneForm τ x), isZeroOneForm_iff.1 (hD.isZeroOneForm σ x)] at h
    simp only [Pi.smul_apply, smul_neg, Complex.I_smul_I_smul, neg_neg,
      real_inner_I_smul_left (hI x) (τ x)] at h
    rw [j.zeroOnePart_apply, real_inner_smul_right, inner_add_right,
      inner_chernConnection hD hI hτ hσ, chernPairing_apply]
    linear_combination -(2⁻¹ : ℝ) * h

/-! ### Regularity -/

section Regularity

variable [FiniteDimensional ℝ E] [T2Space M]

omit [∀ x, IsScalarTower ℝ ℂ (V x)] [∀ x, ContinuousSMul ℂ (V x)]
  [IsContMDiffRiemannianBundle I 1 F V] [FiniteDimensional ℝ F] [ContMDiffVectorBundle 1 F V I]
  [FiniteDimensional ℝ E] [T2Space M] in
/-- For a `C^n` operator `D`, a `C^(n + 1)` metric and `C^(n + 1)` sections `τ` and `σ`, the
covector field `⟪τ, ∇σ⟫` determined by `D` and the metric is `C^n`. -/
theorem _root_.TauCeti.contMDiff_chernPairing {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    [ContMDiffVectorBundle (n + 1) F V I] [IsContMDiffRiemannianBundle I (n + 1) F V]
    (hDn : ContMDiffCovariantDerivativeOn F n D univ)
    (hτ : CMDiff (n + 1) (T% τ)) (hσ : CMDiff (n + 1) (T% σ)) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y
        (chernPairing j D τ σ y)) := by
  have hnn : n ≤ n + 1 := le_self_add
  have : IsContMDiffRiemannianBundle I n F V := .of_le hnn
  have : ContMDiffVectorBundle n F V I := .of_le hnn
  have hIτ : CMDiff (n + 1) (T% fun y ↦ Complex.I • τ y) :=
    contMDiff_const.smul_totalSpace hτ
  have hd₁ : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) fun y ↦ inner ℝ (τ y) (σ y) := hτ.inner_bundle hσ
  have hd₂ : ContMDiff I 𝓘(ℝ, ℝ) (n + 1) fun y ↦ inner ℝ (Complex.I • τ y) (σ y) :=
    hIτ.inner_bundle hσ
  have h₁ := hd₁.contMDiff_totalSpaceMk_mvfderiv
  have h₂ := hd₂.contMDiff_totalSpaceMk_mvfderiv.clm_bundle_comp
    (V₃ := Trivial M ℝ) (F₃ := ℝ) (j.toEndomorphism.contMDiff.of_le (hnn.trans hn))
  have h₃ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y
        ((innerSL ℝ (σ y)).comp (D τ y))) :=
    ContMDiff.clm_bundle_comp (V₃ := Trivial M ℝ) (F₃ := ℝ)
      (fun y ↦ contMDiffWithinAt_univ.1 (ContMDiffWithinAt.innerSL_bundle (b := id)
        ((hσ.of_le hnn) y).contMDiffWithinAt))
      (contMDiffOn_univ.1 (hDn.contMDiff hτ.contMDiffOn))
  have h₄ : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] ℝ)) n
      (fun y ↦ TotalSpace.mk' (E →L[ℝ] ℝ) (E := fun y ↦ TangentSpace I y →L[ℝ] ℝ) y
        ((innerSL ℝ (τ y)).comp (D σ y))) :=
    ContMDiff.clm_bundle_comp (V₃ := Trivial M ℝ) (F₃ := ℝ)
      (fun y ↦ contMDiffWithinAt_univ.1 (ContMDiffWithinAt.innerSL_bundle (b := id)
        ((hτ.of_le hnn) y).contMDiffWithinAt))
      (contMDiffOn_univ.1 (hDn.contMDiff hσ.contMDiffOn))
  exact ((h₁.add_section h₂).const_smul_section.sub_section h₃).add_section h₄

/-- **Regularity of the Chern connection.** On a `C^(n + 1)` bundle with a `C^(n + 1)` metric, the
Chern connection of a `C^n` operator is `C^n`. -/
theorem contMDiffCovariantDerivative_chernConnection {n : ℕ∞ω} (hn : n + 1 ≤ ∞)
    [ContMDiffVectorBundle (n + 1) F V I] [IsContMDiffRiemannianBundle I (n + 1) F V]
    (hDn : ContMDiffCovariantDerivativeOn F n D univ) :
    (hD.chernConnection hI).ContMDiffCovariantDerivative n := by
  have hnn : n ≤ n + 1 := le_self_add
  have : ENat.LEInfty (n + 1) := ⟨hn⟩
  have : IsContMDiffRiemannianBundle I n F V := .of_le hnn
  have : ContMDiffVectorBundle n F V I := .of_le hnn
  refine ⟨⟨fun {σ} hσ x₀ _ ↦ ?_⟩⟩
  rw [contMDiffOn_univ] at hσ
  obtain ⟨N, hN, -, u, hu⟩ := exists_nhds_orthonormal_sections (I := I) (n := n + 1) (F := F)
    (V := V) x₀
  -- Near `x₀`, in an orthonormal frame `u`, the connection is `∇σ = ∑ i, ⟪u i, ∇σ⟫ ⊗ u i`.
  have hsum := ContMDiffAt.sum_section (s := Finset.univ) fun i _ ↦
    (contMDiff_chernPairing (j := j) hn hDn (u i).contMDiff hσ x₀).clm_bundle_smulRight
      (((u i).contMDiff.of_le hnn) x₀)
  refine (hsum.congr_of_eventuallyEq ?_).contMDiffWithinAt
  filter_upwards [hN] with y hy
  let b := OrthonormalBasis.mk (hu y hy).1 (hu y hy).2
  refine congrArg (TotalSpace.mk' (E →L[ℝ] F) y) ?_
  ext v
  have hdσ : MDiffAt (T% σ) y := hσ.mdifferentiable (by simp) y
  rw [← b.sum_repr' (hD.chernConnection hI σ y v)]
  simp only [sum_apply, ContinuousLinearMap.smulRight_apply, b, OrthonormalBasis.coe_mk]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_chernConnection hD hI ((u i).contMDiff.mdifferentiable (by simp) y) hdσ]

end Regularity

end IsRealCauchyRiemannOperator

end TauCeti

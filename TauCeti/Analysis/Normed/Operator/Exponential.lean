/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import TauCeti.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import TauCeti.Analysis.Normed.Algebra.Exponential
import TauCeti.Analysis.Normed.Algebra.OneSubExpNegDivSelf.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Intertwining
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Exponentials of bounded operators

This file records facts about the exponential of a continuous linear endomorphism of a normed
space. The norm bounds for exponentials in a general normed algebra live in
`TauCeti/Analysis/Normed/Algebra/Exponential.lean`.

## Main results

* `ContinuousLinearMap.restrictScalars_exp`: scalar restriction commutes with the exponential.

* `ContinuousLinearMap.exp_add_smul`, `ContinuousLinearMap.exp_add_smul_apply`: exponentials of
  scalar multiples of a bounded operator compose additively.
* `ContinuousLinearMap.exp_neg_apply_exp_apply`: `exp (-A) (exp A x) = x`.
* `ContinuousLinearMap.hasDerivAt_exp_smul_apply`, `ContinuousLinearMap.apply_exp_smul_apply`: the
  orbit `t ↦ exp (t • A) z` has derivative `exp (t • A) (A z)`, and `A` commutes with `exp (t • A)`.
* `ContinuousLinearMap.comp_exp_of_comp_eq`: a bounded operator intertwining `A` with `B`
  intertwines `exp A` with `exp B`, and so maps the orbits `exp (t • A) x` to those of `B`
  (`ContinuousLinearMap.apply_exp_smul_apply_of_comp_eq`).
* `ContinuousLinearMap.expEquiv`: the exponential of a bounded operator as a continuous linear
  automorphism with inverse `exp (-B)`, with `ContinuousLinearMap.coe_expEquiv` and
  `ContinuousLinearMap.coe_expEquiv_symm` identifying it and its inverse with `exp B` and
  `exp (-B)`.
* `ContinuousLinearMap.exp_apply_of_apply_eq_smul`: the exponential of an operator acts on an
  eigenvector by the scalar exponential of the eigenvalue, and
  `ContinuousLinearMap.exp_smul_apply_of_apply_eq_smul`: if `A v = μ v`, then
  `exp (t A) v = e ^ (μ t) v`.
* `ContinuousLinearMap.exp_smul_sub_smul_id`: shifting `A` by `δ` rescales `exp (t A)` by
  `e ^ (-δ t)`.
* `ContinuousLinearMap.exp_withLpProdMap`: the exponential of a block sum on an `L^p` product is
  the block sum of the exponentials.
* `ContinuousLinearMap.exp_apply_eq_cos_smul_add_sin_smul`: the exponential of a real operator
  acting on a pair of vectors `x, y` by `x ↦ a y`, `y ↦ -a x` rotates `x` by the angle `a`.
* `ContinuousLinearMap.exp_pi_div_sqrt_smul_apply_eq_neg`: if `B x = a y` and `B y = -b x` with
  `a b > 0`, then `exp ((π / √(a b)) B)` sends `x` to `-x`.
* `ContinuousLinearMap.exp_apply_of_apply_eq_zero`: the exponential of an operator fixes its kernel.
* `ContinuousLinearMap.exp_apply_eq_self_iff`: if `‖B‖ < log 2`, the fixed vectors of `exp B` are
  the kernel of `B`.
* `ContinuousLinearMap.toMatrix_exp`: in a basis of a finite-dimensional space, the matrix of
  `exp L` is the matrix exponential of the matrix of `L`.
* `ContinuousLinearMap.exp_smul_apply_sub_eq_intervalIntegral`: the Duhamel identity
  `exp (t • B) x - x = ∫₀ᵗ exp (u • B) (B x) du` for the orbits of a real bounded operator.
* `ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt`: a continuous function on `[0, ∞)`
  with right derivative `A (z t)` is the linear flow `t ↦ exp (t • A) (z 0)` of its initial value.
* `ContinuousLinearMap.eq_exp_smul_apply_of_hasDerivWithinAt_Iic`: the same for a continuous
  function on `(-∞, 0]` with left derivative `A (z t)`.
* `ContinuousLinearMap.apply_eq_zero_of_comp_exp_smul_eq`: at a critical point `φ` of a functional
  invariant under `exp (s • J)`, the second derivative vanishes in the direction `J φ`.
* `ContinuousLinearMap.norm_apply_exp_smul_apply`: if `J` is skew for the form `⟪ι ·, ι ·⟫`, then
  `exp (s • J)` preserves `‖ι ·‖`.
* `ContinuousLinearMap.norm_exp_smul_apply`: the exponential of a skew operator on a real inner
  product space is an isometry.
-/

public section

open NormedSpace Topology
open scoped ENNReal

namespace ContinuousLinearMap

section Operator

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [CompleteSpace X]

/-- Restricting a bounded operator to real scalars commutes with the exponential. -/
theorem restrictScalars_exp [NormedSpace ℝ X] [IsScalarTower ℝ 𝕜 X] (A : X →L[𝕜] X) :
    (exp A).restrictScalars ℝ = exp (A.restrictScalars ℝ) := by
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
  let +nondep : NormedAlgebra ℚ (X →L[ℝ] X) := .restrictScalars ℚ ℝ _
  let φ : (X →L[𝕜] X) →+* (X →L[ℝ] X) :=
    { toFun := restrictScalars ℝ
      map_one' := by
        ext x
        simp only [coe_restrictScalars', one_apply_eq_self]
      map_mul' := by
        intro B C
        ext x
        simp only [coe_restrictScalars', mul_apply_eq_comp]
      map_zero' := restrictScalars_zero
      map_add' := restrictScalars_add }
  have hφ : Continuous φ := by
    -- The local rational normed algebras carry the operator norm topologies. Expose the
    -- underlying restriction map in those topologies to apply the restriction isometry.
    change Continuous (fun B : X →L[𝕜] X => B.restrictScalars ℝ)
    exact (restrictScalarsIsometry 𝕜 X X ℝ ℝ).continuous
  exact NormedSpace.map_exp φ hφ A

/-- Exponentials of scalar multiples of the same bounded operator split over addition. -/
theorem exp_add_smul (A : X →L[𝕜] X) (s t : 𝕜) :
    exp ((s + t) • A) = (exp (s • A)).comp (exp (t • A)) := by
  exact (NormedSpace.exp_add_smul A s t).trans (ContinuousLinearMap.mul_def _ _)

/-- Pointwise form of `ContinuousLinearMap.exp_add_smul`:
`exp ((s + t) • A) x = exp (s • A) (exp (t • A) x)`. -/
theorem exp_add_smul_apply (A : X →L[𝕜] X) (s t : 𝕜) (x : X) :
    exp ((s + t) • A) x = exp (s • A) (exp (t • A) x) := by
  rw [ContinuousLinearMap.exp_add_smul, ContinuousLinearMap.comp_apply]

/-- The orbit `t ↦ exp (t • A) z` of a bounded operator has derivative `exp (t • A) (A z)`. -/
theorem hasDerivAt_exp_smul_apply (A : X →L[𝕜] X) (t : 𝕜) (z : X) :
    HasDerivAt (fun s : 𝕜 ↦ exp (s • A) z) (exp (t • A) (A z)) t := by
  simpa [mul_apply_eq_comp] using
    (hasDerivAt_exp_smul_const A t).clm_apply (hasDerivAt_const t z)

omit [CompleteSpace X] in
/-- A bounded operator commutes with the exponentials of its scalar multiples:
`A (exp (t • A) z) = exp (t • A) (A z)`. -/
theorem apply_exp_smul_apply (A : X →L[𝕜] X) (t : 𝕜) (z : X) :
    A (exp (t • A) z) = exp (t • A) (A z) := by
  simpa [mul_apply_eq_comp] using congr($(((Commute.refl A).smul_right t).exp_right) z)

/-- **Intertwiners intertwine exponentials.** If a bounded operator `ι : X → Y` intertwines `A`
with `B`, `ι ∘ A = B ∘ ι`, then it intertwines their exponentials: `ι ∘ exp A = exp B ∘ ι`. For
instance, the inclusion of an invariant subspace intertwines the restriction of an operator with
the operator itself. -/
theorem comp_exp_of_comp_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] (ι : X →L[𝕜] Y) {A : X →L[𝕜] X} {B : Y →L[𝕜] Y}
    (h : ι.comp A = B.comp ι) : ι.comp (exp A) = (exp B).comp ι := by
  have hpow (n : ℕ) : ι.comp (A ^ n) = (B ^ n).comp ι := by
    induction n with
    | zero => rfl
    | succ n hn =>
      rw [pow_succ, pow_succ, mul_def, mul_def, ← comp_assoc, hn, comp_assoc, h, comp_assoc]
  -- compose the exponential series of `A` with `ι` on the left and that of `B` on the right
  have hA := (exp_series_hasSum_exp' (𝕂 := 𝕜) A).mapL (compL 𝕜 X X Y ι)
  have hB := (exp_series_hasSum_exp' (𝕂 := 𝕜) B).mapL ((compL 𝕜 X Y Y).flip ι)
  simp only [compL_apply, flip_apply, comp_smul, smul_comp, hpow] at hA hB
  exact hA.unique hB

/-- A bounded operator `T` intertwining `A` with `B`, `T ∘ A = B ∘ T`, maps the orbits of the linear
flow of `A` to those of `B`. -/
theorem apply_exp_smul_apply_of_comp_eq {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]
    [CompleteSpace Y] {T : X →L[𝕜] Y} {A : X →L[𝕜] X} {B : Y →L[𝕜] Y} (h : T ∘L A = B ∘L T)
    (t : 𝕜) (x : X) : T (exp (t • A) x) = exp (t • B) (T x) :=
  congr($(T.comp_exp_of_comp_eq (A := t • A) (B := t • B) (by rw [comp_smul, h, smul_comp])) x)

/-- The exponential of a block sum `A ⊕ B` on an `L^p` product is the block sum of the
exponentials. -/
theorem exp_withLpProdMap {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y] [CompleteSpace Y]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (A : X →L[𝕜] X) (B : Y →L[𝕜] Y) :
    exp (A.withLpProdMap p B) = (exp A).withLpProdMap p (exp B) := by
  -- The two projections intertwine the block sum with its blocks.
  have h₁ := comp_exp_of_comp_eq (WithLp.fstL p 𝕜 X Y) (A := A.withLpProdMap p B) (B := A)
    (by ext; simp)
  have h₂ := comp_exp_of_comp_eq (WithLp.sndL p 𝕜 X Y) (A := A.withLpProdMap p B) (B := B)
    (by ext; simp)
  ext v
  exact WithLp.ofLp_injective p <| Prod.ext (by simpa using congr($h₁ v))
    (by simpa using congr($h₂ v))

/-- The exponential of `-A` undoes the exponential of `A`. -/
@[simp]
theorem exp_neg_apply_exp_apply (A : X →L[𝕜] X) (x : X) : exp (-A) (exp A x) = x := by
  simpa using (A.exp_add_smul_apply (-1) 1 x).symm

/-- The exponential of `A` undoes the exponential of `-A`. -/
@[simp]
theorem exp_apply_exp_neg_apply (A : X →L[𝕜] X) (x : X) : exp A (exp (-A) x) = x := by
  simpa only [neg_neg] using (-A).exp_neg_apply_exp_apply x

/-- The exponential `exp B` of a continuous endomorphism of a Banach space, as a continuous linear
automorphism with inverse `exp (-B)`. -/
noncomputable def expEquiv (B : X →L[𝕜] X) : X ≃L[𝕜] X :=
  .ofContinuousLinearMap (exp B) (exp (-B))
    (by
      let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
      rw [← ContinuousLinearMap.mul_def, ← exp_add_of_commute (Commute.refl B).neg_right,
        add_neg_cancel, exp_zero, ContinuousLinearMap.one_def])
    (by
      let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
      rw [← ContinuousLinearMap.mul_def, ← exp_add_of_commute (Commute.refl B).neg_left,
        neg_add_cancel, exp_zero, ContinuousLinearMap.one_def])

@[simp]
theorem expEquiv_apply (B : X →L[𝕜] X) (x : X) :
    B.expEquiv x = exp B x :=
  (rfl)

@[simp]
theorem expEquiv_symm_apply (B : X →L[𝕜] X) (x : X) :
    B.expEquiv.symm x = exp (-B) x :=
  (rfl)

@[simp]
theorem coe_expEquiv (B : X →L[𝕜] X) :
    (B.expEquiv : X →L[𝕜] X) = exp B :=
  ContinuousLinearMap.ext B.expEquiv_apply

@[simp]
theorem coe_expEquiv_symm (B : X →L[𝕜] X) :
    (B.expEquiv.symm : X →L[𝕜] X) = exp (-B) :=
  ContinuousLinearMap.ext B.expEquiv_symm_apply

/-- **The exponential of an operator acts exponentially on an eigenvector.** If `B x = μ • x`,
then `exp B x = exp μ • x`. The statement also covers `x = 0`, without requiring a bundled
`Module.End.HasEigenvector` witness. -/
theorem exp_apply_of_apply_eq_smul (B : X →L[𝕜] X) {x : X} {μ : 𝕜}
    (hx : B x = μ • x) : exp B x = exp μ • x := by
  have hpow (n : ℕ) : (B ^ n) x = μ ^ n • x := by
    induction n with
    | zero => simp
    | succ n hn => rw [pow_succ, mul_apply_eq_comp, hx, map_smul, hn, smul_smul, ← pow_succ']
  have hop := (exp_series_hasSum_exp' (𝕂 := 𝕜) B).mapL (ContinuousLinearMap.apply 𝕜 X x)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow, smul_smul] at hop
  have hscalar := (exp_series_hasSum_exp' (𝕂 := 𝕜) μ).smul_const x
  simp only [smul_eq_mul] at hscalar
  exact hop.unique hscalar

/-- The exponential of an operator fixes every vector in its kernel: if `B x = 0`, then
`exp B x = x`. -/
theorem _root_.ContinuousLinearMap.exp_apply_of_apply_eq_zero {B : X →L[𝕜] X} {x : X}
    (hx : B x = 0) : exp B x = x := by
  simpa using B.exp_apply_of_apply_eq_smul (μ := 0) (by rw [hx, zero_smul])

/-- **The fixed vectors of a small exponential are the kernel.** If `‖B‖ < log 2`, then `exp B`
fixes `x` exactly when `B x = 0`. The bound is needed: for `B = 2π J`, the generator of the
rotations of the plane, `exp B = 1` fixes every vector while `B` has trivial kernel. -/
theorem _root_.ContinuousLinearMap.exp_apply_eq_self_iff {B : X →L[𝕜] X} (hB : ‖B‖ < Real.log 2)
    {x : X} : exp B x = x ↔ B x = 0 := by
  refine ⟨fun h ↦ ?_, ContinuousLinearMap.exp_apply_of_apply_eq_zero⟩
  -- Factor `exp B - 1` as `φ(-B) * B`, where `φ(a) = (1 - exp (-a)) / a` is the series
  -- `oneSubExpNegDivSelf`, which is invertible in this range.
  obtain ⟨u, hu⟩ := isUnit_oneSubExpNegDivSelf (𝕂 := 𝕜) (a := -B) (by rwa [norm_neg])
  have hfac : (u : X →L[𝕜] X) * B = exp B - 1 := by
    have h := oneSubExpNegDivSelf_mul (𝕂 := 𝕜) (-B)
    rw [neg_neg, mul_neg] at h
    rw [hu, ← neg_sub, ← h, neg_neg]
  have hux : (u : X →L[𝕜] X) (B x) = 0 := by
    rw [← mul_apply_eq_comp, hfac, sub_apply, h, one_apply_eq_self, sub_self]
  have h' := congrArg (↑u⁻¹ : X →L[𝕜] X) hux
  rwa [← mul_apply_eq_comp, Units.inv_mul, one_apply_eq_self, map_zero] at h'

end Operator

section Matrix

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
  [FiniteDimensional 𝕜 X] {ι : Type*} [Fintype ι] [DecidableEq ι]

open scoped Matrix.Norms.L2Operator in
/-- In a basis of a finite-dimensional space, the matrix of the exponential of an operator is the
matrix exponential of its matrix: taking matrices is a continuous ring homomorphism. -/
theorem toMatrix_exp (b : Module.Basis ι 𝕜 X) (L : X →L[𝕜] X) :
    LinearMap.toMatrix b b (exp L : X →L[𝕜] X) = exp (LinearMap.toMatrix b b L) := by
  let f : (X →L[𝕜] X) →+* Matrix ι ι 𝕜 :=
    (LinearMap.toMatrixAlgEquiv b).toRingHom.comp ContinuousLinearMap.toLinearMapRingHom
  have hfg (L : X →L[𝕜] X) : f L = LinearMap.toMatrix b b L := by
    ext i j
    simp [f, LinearMap.toMatrixAlgEquiv_apply, LinearMap.toMatrix_apply]
  have hf : Continuous f :=
    (ContinuousLinearMap.toMatrixCLM b).continuous.congr fun L ↦ by simp [hfg]
  have : CompleteSpace X := FiniteDimensional.completeSpace 𝕜 X
  let +nondep : NormedAlgebra ℚ (X →L[𝕜] X) := .restrictScalars ℚ 𝕜 _
  rw [← hfg, NormedSpace.map_exp f hf, hfg]

end Matrix

section Real

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]

/-- The linear flow of `A` acts on an eigenvector `v` with `A v = μ • v` by `e ^ (μ t)`. The
statement also covers `v = 0`. -/
theorem exp_smul_apply_of_apply_eq_smul {A : X →L[ℝ] X} {v : X} {μ : ℝ} (hv : A v = μ • v)
    (t : ℝ) : exp (t • A) v = Real.exp (μ * t) • v := by
  rw [Real.exp_eq_exp_ℝ]
  exact (t • A).exp_apply_of_apply_eq_smul (by rw [smul_apply, hv, smul_smul, mul_comm])

/-- Shifting the generator by a scalar `δ` rescales the linear flow by `e ^ (-δ t)`. -/
theorem exp_smul_sub_smul_id (A : X →L[ℝ] X) (δ t : ℝ) :
    exp (t • (A - δ • ContinuousLinearMap.id ℝ X)) = Real.exp (-(δ * t)) • exp (t • A) := by
  rw [← exp_add_real_smul_one]
  congr 1
  rw [smul_sub, smul_smul, neg_smul, ← sub_eq_add_neg, one_def, mul_comm t]

/-- **The exponential of an operator rotating a pair of vectors.** If `B x = a • y` and
`B y = -(a • x)`, so that `B` acts on the span of `x` and `y` as `a` times a quarter turn, then
`exp B x = cos a • x + sin a • y`. -/
theorem exp_apply_eq_cos_smul_add_sin_smul (B : X →L[ℝ] X) {x y : X} {a : ℝ}
    (hx : B x = a • y) (hy : B y = -(a • x)) :
    exp B x = Real.cos a • x + Real.sin a • y := by
  -- The real-linear map `z ↦ re z • x + im z • y` intertwines multiplication by `a i` with `B`.
  let Φ : ℂ →L[ℝ] X := Complex.reCLM.smulRight x + Complex.imCLM.smulRight y
  have hΦ (z : ℂ) : B (Φ z) = Φ (a * Complex.I * z) := by
    simp only [Φ, add_apply, smulRight_apply, Complex.reCLM_apply, Complex.imCLM_apply, map_add,
      map_smul, hx, hy, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    module
  have hpow (n : ℕ) : (B ^ n) x = Φ ((a * Complex.I) ^ n) := by
    induction n with
    | zero => simp [Φ]
    | succ n hn => rw [pow_succ', mul_apply_eq_comp, hn, hΦ, ← pow_succ']
  have hop := (exp_series_hasSum_exp' (𝕂 := ℝ) B).mapL (ContinuousLinearMap.apply ℝ X x)
  simp only [ContinuousLinearMap.apply_apply, smul_apply, hpow] at hop
  have hscalar := (exp_series_hasSum_exp' (𝕂 := ℝ) ((a : ℂ) * Complex.I)).mapL Φ
  simp only [map_smul] at hscalar
  rw [hop.unique hscalar, ← Complex.exp_eq_exp_ℂ]
  simp [Φ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]

/-- **Half a period of an infinitesimal rotation is `-1`.** If `B x = a • y` and `B y = -(b • x)`
with `a * b > 0`, then `exp ((π / √(a * b)) • B)` sends `x` to `-x`. -/
theorem exp_pi_div_sqrt_smul_apply_eq_neg (B : X →L[ℝ] X) {x y : X} {a b : ℝ} (hab : 0 < a * b)
    (hx : B x = a • y) (hy : B y = -(b • x)) :
    exp ((Real.pi / √(a * b)) • B) x = -x := by
  have hω := (Real.sqrt_pos.2 hab).ne'
  have hsq := Real.sq_sqrt hab.le
  set ω := √(a * b)
  -- Rescaling `y` to `(a / ω) • y` makes the two speeds equal.
  have h := exp_apply_eq_cos_smul_add_sin_smul ((Real.pi / ω) • B) (x := x) (y := (a / ω) • y)
    (a := Real.pi) ?_ ?_
  · rwa [Real.cos_pi, Real.sin_pi, zero_smul, add_zero, neg_one_smul] at h
  · rw [smul_apply, hx, smul_smul, smul_smul, div_mul_eq_mul_div, mul_div_assoc]
  · rw [smul_apply, map_smul, hy, smul_neg, smul_neg, smul_smul, smul_smul]
    congr 2
    field_simp
    exact hsq.symm

/-- **The Duhamel identity for the exponential of a bounded operator.** For `B : X →L[ℝ] X`,
`exp (t B) x - x = ∫₀ᵗ exp (u B) (B x) du`.

This is the fundamental theorem of calculus applied to the differentiable orbit
`u ↦ exp (u B) x`, whose derivative is the continuous function `u ↦ exp (u B) (B x)`. -/
theorem exp_smul_apply_sub_eq_intervalIntegral
    (B : X →L[ℝ] X) (t : ℝ) (x : X) :
    exp (t • B) x - x = ∫ u in (0 : ℝ)..t, exp (u • B) (B x) := by
  have hderiv : ∀ u : ℝ, HasDerivAt (fun v : ℝ => exp (v • B) x) (exp (u • B) (B x)) u := by
    intro u
    simpa [mul_apply_eq_comp] using
      (hasDerivAt_exp_smul_const B u).clm_apply (hasDerivAt_const u x)
  have hcont : Continuous fun u : ℝ => exp (u • B) (B x) :=
    (differentiable_exp_smul_const ℝ B).continuous.clm_apply continuous_const
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hderiv u)
    (hcont.intervalIntegrable 0 t)]
  simp

/-- A continuous function on `[0, ∞)` with right derivative `A (z t)` at every `t ≥ 0` is the linear
flow `t ↦ exp (t • A) (z 0)` of its initial value, by uniqueness for the linear equation. -/
theorem eq_exp_smul_apply_of_hasDerivWithinAt {A : X →L[ℝ] X}
    {z : ℝ → X} (hz_cont : ContinuousOn z (Set.Ici 0))
    (hz : ∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt z (A (z t)) (Set.Ici t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    z t = exp (t • A) (z 0) :=
  ODE_solution_unique_of_mem_Icc_right (v := fun _ x ↦ A x) (s := fun _ ↦ Set.univ)
    (K := ‖A‖₊) (fun _ _ ↦ A.lipschitzWith.lipschitzOnWith)
    (hz_cont.mono Set.Icc_subset_Ici_self) (fun t ht ↦ hz t ht.1) (fun _ _ ↦ Set.mem_univ _)
    (((differentiable_exp_smul_const ℝ A).continuous.clm_apply continuous_const).continuousOn)
    (fun t _ ↦ ((hasDerivAt_exp_smul_const' A t).clm_apply
      (hasDerivAt_const t (z 0))).hasDerivWithinAt.congr_deriv (by simp [mul_apply_eq_comp]))
    (fun _ _ ↦ Set.mem_univ _) (by simp) ⟨ht, le_rfl⟩

/-- A continuous function on `(-∞, 0]` with left derivative `A (z t)` at every `t ≤ 0` is the linear
flow `t ↦ exp (t • A) (z 0)` of its value at `0`: reversing time turns it into a forward solution
for `-A`. -/
theorem eq_exp_smul_apply_of_hasDerivWithinAt_Iic {A : X →L[ℝ] X}
    {z : ℝ → X} (hz_cont : ContinuousOn z (Set.Iic 0))
    (hz : ∀ t ∈ Set.Iic (0 : ℝ), HasDerivWithinAt z (A (z t)) (Set.Iic t) t)
    {t : ℝ} (ht : t ≤ 0) :
    z t = exp (t • A) (z 0) := by
  have h := eq_exp_smul_apply_of_hasDerivWithinAt (A := -A) (z := fun s ↦ z (-s))
    (hz_cont.comp continuous_neg.continuousOn fun _ hs ↦ neg_nonpos.2 hs)
    (fun s hs ↦ by
      simpa [Function.comp_def] using (hz (-s) (neg_nonpos.2 hs)).scomp s
        (hasDerivWithinAt_neg s (Set.Ici s)) fun _ hu ↦ neg_le_neg hu)
    (neg_nonneg.2 ht)
  simpa using h

/-- **Invariance kills the second variation in the symmetry direction.** Let `𝓢` be invariant
under `exp (s • J)`, have derivative `𝓢' u` at every `u` near `φ`, and let `𝓢'` have derivative
`S` at `φ`. If `φ` is a critical point, `𝓢' φ = 0`, then `S (J φ) = 0`. -/
theorem apply_eq_zero_of_comp_exp_smul_eq (J : X →L[ℝ] X) {𝓢 : X → ℝ}
    {𝓢' : X → X →L[ℝ] ℝ} {S : X →L[ℝ] X →L[ℝ] ℝ} {φ : X}
    (hinv : ∀ (s : ℝ) u, 𝓢 (exp (s • J) u) = 𝓢 u)
    (h𝓢 : ∀ᶠ u in 𝓝 φ, HasFDerivAt 𝓢 (𝓢' u) u) (h𝓢' : HasFDerivAt 𝓢' S φ)
    (hcrit : 𝓢' φ = 0) (p : X) :
    S (J φ) p = 0 := by
  -- Differentiating `𝓢 (exp (s • J) u) = 𝓢 u` at `s = 0` gives `𝓢' u (J u) = 0` near `φ`.
  have h0 : (fun u ↦ 𝓢' u (J u)) =ᶠ[𝓝 φ] fun _ ↦ (0 : ℝ) := by
    filter_upwards [h𝓢] with u hu
    have h1 : HasDerivAt (fun s : ℝ ↦ 𝓢 (exp (s • J) u)) (𝓢' u (J u)) 0 := by
      have hu' : HasFDerivAt 𝓢 (𝓢' u) (exp ((0 : ℝ) • J) u) := by
        simpa using hu
      have h := J.hasDerivAt_exp_smul_apply 0 u
      rw [zero_smul, exp_zero, one_apply_eq_self] at h
      exact hu'.comp_hasDerivAt (0 : ℝ) h
    simp only [hinv] at h1
    exact h1.unique (hasDerivAt_const 0 (𝓢 u))
  -- Differentiating `𝓢' u (J u) = 0` at `φ` gives `S p (J φ) = 0`.
  have h := ((h𝓢'.clm_apply J.hasFDerivAt).congr_of_eventuallyEq h0.symm).unique
    (hasFDerivAt_const (0 : ℝ) φ)
  have hp := congr($h p)
  rw [second_derivative_symmetric_of_eventually h𝓢 h𝓢']
  simpa [hcrit] using hp

section Skew

open scoped RealInnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- If `J` is skew for the form `⟪ι ·, ι ·⟫`, then `exp (s • J)` preserves `‖ι ·‖`. -/
theorem norm_apply_exp_smul_apply (J : X →L[ℝ] X) {ι : X →L[ℝ] H}
    (hJ : ∀ x, ⟪ι (J x), ι x⟫ = 0) (s : ℝ) (u : X) : ‖ι (exp (s • J) u)‖ = ‖ι u‖ := by
  have hd (t : ℝ) : HasDerivAt (fun t : ℝ ↦ ‖ι (exp (t • J) u)‖ ^ 2) 0 t := by
    have h := (ι.hasFDerivAt.comp_hasDerivAt t (J.hasDerivAt_exp_smul_apply t u)).norm_sq
    simp only [Function.comp_def] at h
    rwa [← J.apply_exp_smul_apply, real_inner_comm (ι (J _)) (ι _), hJ, mul_zero] at h
  have h := is_const_of_deriv_eq_zero (fun t ↦ (hd t).differentiableAt) (fun t ↦ (hd t).deriv) s 0
  simp only [zero_smul, exp_zero, one_apply_eq_self] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

/-- The exponential of a skew operator on a real inner product space is an isometry:
if `⟪J x, x⟫ = 0` for every `x`, then `‖exp (s • J) u‖ = ‖u‖`. -/
theorem norm_exp_smul_apply [CompleteSpace H] (J : H →L[ℝ] H) (hJ : ∀ x, ⟪J x, x⟫ = 0) (s : ℝ)
    (u : H) : ‖exp (s • J) u‖ = ‖u‖ := by
  simpa using J.norm_apply_exp_smul_apply (ι := ContinuousLinearMap.id ℝ H)
    (fun x ↦ by simpa using hJ x) s u

end Skew

end Real

end ContinuousLinearMap

end

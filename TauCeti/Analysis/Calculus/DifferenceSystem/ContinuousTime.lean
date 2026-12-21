/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Polynomial.Basic
public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
public import TauCeti.Analysis.Calculus.FDeriv.InverseProduct
public import TauCeti.FieldTheory.RatFunc.NumDenom
import Mathlib.Analysis.Calculus.Deriv.Inv
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Matrix
import TauCeti.Data.Matrix.Basic
import TauCeti.Algebra.Ring.Commutator

/-!
# Continuous-time q-Lax and zero-curvature equations

Let `𝔸` be a normed `𝕜`-algebra, `σ : Z → Z` a spatial shift, and `A B : Z → E → 𝔸` families
depending on a parameter in a normed `𝕜`-space `E`. Suppose
`A z t * B z t = B (σ z) t * C` near `s` for a constant `C`, and `A z`, `B z`, and `B (σ z)`
are differentiable at `s`. If `B z s` and `B (σ z) s` are invertible, differentiating the
horizontal equation gives the continuous-time `q`-Lax equation

`∂ᵥ A(z, s) = Ω(σ z, s) v * A(z, s) - A(z, s) * Ω(z, s) v`,

where `Ω z s = rightMaurerCartan 𝕜 (B z) s` is the right Maurer–Cartan form `(∂B) B⁻¹`.

This file proves:
* the forward `q`-Lax equation (`DifferentiableAt.fderiv_eq_rightMaurerCartan_mul_sub_mul`),
  its compatibility with parameter pullback, and the Lax equation satisfied by the pointwise
  inverse (`DifferentiableAt.fderiv_ringInverse_eq_mul_sub_mul`);
* finite horizontal transport (`IsOpen.mul_eq_mul_of_fderiv_eq` and
  `IsOpen.mul_mul_ringInverse_eq_of_fderiv_eq`) for given solutions of the Maurer–Cartan and
  `q`-Lax equations on a preconnected open parameter set;
* rationality in the spectral variable `z` of the right Maurer–Cartan form for a ratio
  `p(z, s)⁻¹ • P(z, s)` of polynomial families in `z` with differentiable coefficients in `s`
  (`map_eval_rationalRightMaurerCartan` and `rationalRightMaurerCartan_eq_mul_inv_sub`);
* concrete rank-one `q = 1/2` and noncommuting `2 × 2` zero-curvature witnesses.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Matrix
open scoped Matrix.Norms.Operator Ring Topology

namespace TauCeti

section General

variable {𝕜 E 𝔸 : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- **Continuous-time `q`-Lax equation**: suppose `A`, `B₁`, and `B₂` are differentiable
at `s`, and `B₁ s` and `B₂ s` are invertible. If `A t * B₁ t = B₂ t * C` near `s`
for a constant `C`, the derivative of `A` is determined by the right Maurer–Cartan forms of
`B₁` and `B₂`. -/
theorem _root_.DifferentiableAt.fderiv_eq_rightMaurerCartan_mul_sub_mul {A B₁ B₂ : E → 𝔸} {C : 𝔸}
    {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hB : DifferentiableAt 𝕜 B₁ s)
    (hB₂ : DifferentiableAt 𝕜 B₂ s) (hBu : IsUnit (B₁ s)) (hB₂u : IsUnit (B₂ s))
    (hhor : ∀ᶠ t in 𝓝 s, A t * B₁ t = B₂ t * C) (v : E) :
    fderiv 𝕜 A s v =
      rightMaurerCartan 𝕜 B₂ s v * A s - A s * rightMaurerCartan 𝕜 B₁ s v := by
  have hlhs := (hA.hasFDerivAt.fun_mul' hB.hasFDerivAt).congr_of_eventuallyEq
    (hhor.mono fun _ ht ↦ ht.symm)
  have hrhs := hB₂.hasFDerivAt.fun_mul' (hasFDerivAt_const C s)
  have huniq := congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v) (hlhs.unique hrhs)
  have hval : C = (B₂ s)⁻¹ʳ * (A s * B₁ s) := by
    rw [hhor.self_of_nhds, ← mul_assoc, Ring.inverse_mul_cancel _ hB₂u, one_mul]
  have hmul : A s * (fderiv 𝕜 B₁ s v * (B₁ s)⁻¹ʳ) + fderiv 𝕜 A s v =
      fderiv 𝕜 B₂ s v * (C * (B₁ s)⁻¹ʳ) := by
    simpa [MulOpposite.smul_eq_mul_unop, add_mul, mul_assoc, Ring.mul_inverse_cancel _ hBu]
      using congrArg (· * (B₁ s)⁻¹ʳ) huniq
  rw [rightMaurerCartan_apply, rightMaurerCartan_apply]
  have hrhs' : fderiv 𝕜 B₂ s v * (C * (B₁ s)⁻¹ʳ) =
      fderiv 𝕜 B₂ s v * (B₂ s)⁻¹ʳ * A s := by
    rw [hval, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hBu, mul_one, ← mul_assoc]
  rw [hrhs'] at hmul
  exact eq_sub_of_add_eq' hmul

/-- If the pulled-back families satisfy the horizontal equation near `u` for a constant `C`,
differentiability of `A ∘ φ` at `u` and the hypotheses on the two frames yield the `q`-Lax
equation with the respective pullbacks of the right Maurer–Cartan forms of `B₁` and `B₂`. -/
theorem _root_.DifferentiableAt.fderiv_comp_eq_rightMaurerCartan_mul_sub_mul {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {A B₁ B₂ : E → 𝔸} {φ : E' → E} {C : 𝔸} {u : E'}
    (hA : DifferentiableAt 𝕜 (A ∘ φ) u) (hB : DifferentiableAt 𝕜 B₁ (φ u))
    (hB₂ : DifferentiableAt 𝕜 B₂ (φ u)) (hφ : DifferentiableAt 𝕜 φ u)
    (hBu : IsUnit (B₁ (φ u))) (hB₂u : IsUnit (B₂ (φ u)))
    (hhor : ∀ᶠ w in 𝓝 u, A (φ w) * B₁ (φ w) = B₂ (φ w) * C) (v : E') :
    fderiv 𝕜 (A ∘ φ) u v =
      (rightMaurerCartan 𝕜 B₂ (φ u) ∘L fderiv 𝕜 φ u) v * A (φ u) -
        A (φ u) * (rightMaurerCartan 𝕜 B₁ (φ u) ∘L fderiv 𝕜 φ u) v := by
  rw [← hB₂.rightMaurerCartan_comp hφ, ← hB.rightMaurerCartan_comp hφ]
  exact hA.fderiv_eq_rightMaurerCartan_mul_sub_mul (B₁ := B₁ ∘ φ) (B₂ := B₂ ∘ φ)
    (hB.comp u hφ) (hB₂.comp u hφ) hBu hB₂u hhor v

private theorem rightMaurerCartan_inv_smul_sum {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → 𝔸) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (∑ k : Fin d, p_c k s * z ^ (k : ℕ)) ≠ 0) (v : E) :
    let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
    let P (t : E) : 𝔸 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
    DifferentiableAt 𝕜 (fun t ↦ (p t)⁻¹ • P t) s ∧
      rightMaurerCartan 𝕜 (fun t ↦ (p t)⁻¹ • P t) s v =
        ((p s)⁻¹ • (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s v) +
          (-(p s ^ 2)⁻¹ * (∑ k : Fin d, z ^ (k : ℕ) * fderiv 𝕜 (p_c k) s v)) • P s) *
          ((p s)⁻¹ • P s)⁻¹ʳ := by
  intro p P
  have hp_f : HasFDerivAt p (∑ k : Fin d, z ^ (k : ℕ) • fderiv 𝕜 (p_c k) s) s := by
    exact HasFDerivAt.fun_sum fun k _ ↦ (hp_diff k).hasFDerivAt.mul_const (z ^ (k : ℕ))
  have hP_f : HasFDerivAt P (∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s) s :=
    HasFDerivAt.fun_sum fun k _ ↦ (hP_diff k).hasFDerivAt.const_smul (z ^ (k : ℕ))
  have hB_f := ((hasFDerivAt_inv hp_ne).comp s hp_f).fun_smul hP_f
  refine ⟨hB_f.differentiableAt, ?_⟩
  have hf_eq := hB_f.fderiv
  dsimp only [Function.comp_def] at hf_eq
  rw [rightMaurerCartan_apply, hf_eq]
  simp only [add_apply, smul_apply, smulRight_apply, sum_apply, ContinuousLinearMap.comp_apply,
    toSpanSingleton_apply, smul_eq_mul, neg_mul, neg_smul, mul_neg]
  rw [mul_comm (∑ x : Fin d, z ^ (x : ℕ) * fderiv 𝕜 (p_c x) s v)]

section HasSummableGeomSeries

variable [HasSummableGeomSeries 𝔸]

/-- Inverting a unit-valued solution exchanges the two coefficients in the Lax equation. -/
theorem _root_.DifferentiableAt.fderiv_ringInverse_eq_mul_sub_mul {A : E → 𝔸} {X Y : 𝔸} {s : E}
    (hA : DifferentiableAt 𝕜 A s) (hAu : IsUnit (A s)) (v : E)
    (hlax : fderiv 𝕜 A s v = X * A s - A s * Y) :
    fderiv 𝕜 (fun t ↦ (A t)⁻¹ʳ) s v = Y * (A s)⁻¹ʳ - (A s)⁻¹ʳ * X := by
  have h := congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v) (hA.hasFDerivAt.ringInverse hAu).fderiv
  rw [h]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, mulLeftRight_apply, hlax, mul_sub,
    sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hAu, mul_one]
  rw [← mul_assoc, Ring.inverse_mul_cancel _ hAu, one_mul]
  abel

/-- Under the Maurer–Cartan and Lax equations on a preconnected open set where `B₂` is
unit-valued, the family `t ↦ (B₂ t)⁻¹ʳ * A t * B₁ t` is constant. -/
theorem _root_.IsOpen.ringInverse_mul_mul_eq_of_fderiv_eq [IsRCLikeNormedField 𝕜]
    {A B₁ B₂ : E → 𝔸} {Ω₁ Ω₂ : E → E → 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hA : DifferentiableOn 𝕜 A U) (hB : DifferentiableOn 𝕜 B₁ U)
    (hB₂ : DifferentiableOn 𝕜 B₂ U)
    (hB₂u : ∀ t ∈ U, IsUnit (B₂ t))
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₁ t v = Ω₁ t v * B₁ t)
    (hdB₂ : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₂ t v = Ω₂ t v * B₂ t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 A t v = Ω₂ t v * A t - A t * Ω₁ t v)
    {s t : E} (hs : s ∈ U) (ht : t ∈ U) :
    (B₂ s)⁻¹ʳ * A s * B₁ s = (B₂ t)⁻¹ʳ * A t * B₁ t := by
  have hz (x : E) (hx : x ∈ U) :
      fderiv 𝕜 (fun t ↦ (B₂ t)⁻¹ʳ * (A * B₁) t) x = 0 := by
    simpa only [Pi.mul_apply, mul_assoc] using
      (hA.differentiableAt (hU.mem_nhds hx)).fderiv_ringInverse_mul_mul_eq_zero
        (hB.differentiableAt (hU.mem_nhds hx)) (hB₂.differentiableAt (hU.mem_nhds hx))
        (hB₂u x hx) (hdB x hx) (hdB₂ x hx) (hlax x hx)
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  simpa only [Pi.mul_apply, mul_assoc] using
    hU.is_const_of_fderiv_eq_zero hUc ((hB₂.inverse hB₂u).mul (hA.mul hB)) hz hs ht

/-- Frames satisfying the Maurer–Cartan equations with identity initial values intertwine
the solution of the Lax equation with its initial value on a preconnected open set. -/
theorem _root_.IsOpen.mul_eq_mul_of_fderiv_eq [IsRCLikeNormedField 𝕜]
    {A B₁ B₂ : E → 𝔸} {Ω₁ Ω₂ : E → E → 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) {s₀ : E} (hs₀ : s₀ ∈ U)
    (hA : DifferentiableOn 𝕜 A U) (hB : DifferentiableOn 𝕜 B₁ U)
    (hB₂ : DifferentiableOn 𝕜 B₂ U)
    (hB₂u : ∀ t ∈ U, IsUnit (B₂ t))
    (hinit : B₁ s₀ = 1) (hinitσ : B₂ s₀ = 1)
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₁ t v = Ω₁ t v * B₁ t)
    (hdB₂ : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₂ t v = Ω₂ t v * B₂ t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 A t v = Ω₂ t v * A t - A t * Ω₁ t v)
    {s : E} (hs : s ∈ U) :
    A s * B₁ s = B₂ s * A s₀ := by
  have hconst := hU.ringInverse_mul_mul_eq_of_fderiv_eq hUc hA hB hB₂ hB₂u hdB hdB₂ hlax hs hs₀
  rw [hinitσ, hinit, Ring.inverse_one, one_mul, mul_one] at hconst
  calc A s * B₁ s = B₂ s * ((B₂ s)⁻¹ʳ * A s * B₁ s) := by
        rw [mul_assoc, Ring.mul_inverse_cancel_left _ _ (hB₂u s hs)]
    _ = B₂ s * A s₀ := by rw [hconst]

/-- The Maurer–Cartan and `q`-Lax equations give transport between two parameters when
`B₂ t` is invertible throughout `U` and `B₁ s` is invertible at the source. -/
theorem _root_.IsOpen.mul_mul_ringInverse_eq_of_fderiv_eq [IsRCLikeNormedField 𝕜]
    {A B₁ B₂ : E → 𝔸} {Ω₁ Ω₂ : E → E → 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U)
    (hA : DifferentiableOn 𝕜 A U) (hB : DifferentiableOn 𝕜 B₁ U)
    (hB₂ : DifferentiableOn 𝕜 B₂ U)
    (hB₂u : ∀ t ∈ U, IsUnit (B₂ t))
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₁ t v = Ω₁ t v * B₁ t)
    (hdB₂ : ∀ t ∈ U, ∀ v, fderiv 𝕜 B₂ t v = Ω₂ t v * B₂ t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 A t v = Ω₂ t v * A t - A t * Ω₁ t v)
    {s s' : E} (hs : s ∈ U) (hs' : s' ∈ U) (hBu : IsUnit (B₁ s)) :
    A s' * (B₁ s' * (B₁ s)⁻¹ʳ) = (B₂ s' * (B₂ s)⁻¹ʳ) * A s := by
  have hc := hU.ringInverse_mul_mul_eq_of_fderiv_eq hUc hA hB hB₂ hB₂u hdB hdB₂ hlax hs' hs
  rw [← mul_assoc, eq_comm, Ring.eq_mul_inverse_iff_mul_eq _ _ _ hBu]
  simp only [mul_assoc] at hc ⊢
  rw [← hc, Ring.mul_inverse_cancel_left _ _ (hB₂u s' hs')]

end HasSummableGeomSeries

end General

section RationalMaurerCartan

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

attribute [local instance] Classical.decEq

/-- Polynomial numerator of the right Maurer–Cartan form of `p(z, s)⁻¹ • P(z, s)`:
`p * (∂ᵥP * adj P) - (∂ᵥp * det P) * 1`. -/
def rationalRightMaurerCartanNum {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) : Matrix ι ι (Polynomial 𝕜) :=
  Polynomial.ofFn d (fun k ↦ p_c k s) •
    (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
      fderiv 𝕜 (fun t ↦ P_c k t i j) s v)) *
      (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).adjugate) -
    (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v) *
      (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det) • 1

theorem rationalRightMaurerCartanNum_def {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) :
    rationalRightMaurerCartanNum p_c P_c s v =
      Polynomial.ofFn d (fun k ↦ p_c k s) •
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
          fderiv 𝕜 (fun t ↦ P_c k t i j) s v)) *
          (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).adjugate) -
        (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v) *
          (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det) • 1 := by rfl

section Denominator

variable {R T : Type*} [CommRing R]

/-- Polynomial denominator of the right Maurer–Cartan form of `p(z, s)⁻¹ • P(z, s)`:
`p * det P`. -/
def rationalRightMaurerCartanDenom {d m : ℕ} (p_c : Fin d → T → R)
    (P_c : Fin m → T → Matrix ι ι R) (s : T) : Polynomial R :=
  Polynomial.ofFn d (fun k ↦ p_c k s) *
    (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det

theorem rationalRightMaurerCartanDenom_def {d m : ℕ} (p_c : Fin d → T → R)
    (P_c : Fin m → T → Matrix ι ι R) (s : T) :
    rationalRightMaurerCartanDenom p_c P_c s =
      Polynomial.ofFn d (fun k ↦ p_c k s) *
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det := by rfl

end Denominator

/-- Rational matrix `Ω_v(z, s) ∈ Matrix ι ι (RatFunc 𝕜)` giving the right Maurer–Cartan form of
`B(z, s) = p(z, s)⁻¹ • P(z, s)` in the spectral variable `z`. -/
def rationalRightMaurerCartan {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) : Matrix ι ι (RatFunc 𝕜) :=
  Matrix.of fun i j ↦
    algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanNum p_c P_c s v i j) /
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanDenom p_c P_c s)

@[simp] theorem rationalRightMaurerCartan_apply {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) (i j : ι) :
    rationalRightMaurerCartan p_c P_c s v i j =
    algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanNum p_c P_c s v i j) /
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanDenom p_c P_c s) := by rfl

/-- Mapping the polynomial numerator commutes with the adjugate and determinant formula. -/
theorem _root_.RingHom.map_rationalRightMaurerCartanNum {R : Type*} [CommRing R]
    (φ : Polynomial 𝕜 →+* R) {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) :
    let P := (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map φ
    let dP := (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
      fderiv 𝕜 (fun t ↦ P_c k t i j) s v))).map φ
    (rationalRightMaurerCartanNum p_c P_c s v).map φ =
      φ (Polynomial.ofFn d (fun k ↦ p_c k s)) • (dP * P.adjugate) -
        (φ (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)) * P.det) • 1 := by
  intro P dP
  have hadj : (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).adjugate.map φ =
      P.adjugate := by
    simpa only [RingHom.mapMatrix_apply] using
      φ.map_adjugate (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s)))
  have hdet : φ (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det = P.det :=
    φ.map_det _
  simp only [rationalRightMaurerCartanNum_def, Matrix.map_sub_smul_one,
    Matrix.map_smul' φ _ _ (map_mul φ), Matrix.map_mul, map_mul, hadj, hdet, dP]

/-- Matrix identity in `Matrix ι ι (RatFunc 𝕜)`: whenever `p` and `det P` are nonzero
polynomials, `rationalRightMaurerCartan` equals `(∂ᵥP) * P⁻¹ - (∂ᵥp / p) • 1`. -/
theorem rationalRightMaurerCartan_eq_mul_inv_sub {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E)
    (hp : Polynomial.ofFn d (fun k ↦ p_c k s) ≠ 0)
    (hP : (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det ≠ 0) :
    let ιR := algebraMap (Polynomial 𝕜) (RatFunc 𝕜)
    let dP : Matrix ι ι (Polynomial 𝕜) :=
      matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
        fderiv 𝕜 (fun t ↦ P_c k t i j) s v))
    rationalRightMaurerCartan p_c P_c s v =
      dP.map ιR * ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map ιR)⁻¹ -
        (ιR (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)) /
          ιR (Polynomial.ofFn d (fun k ↦ p_c k s))) • 1 := by
  intro ιR dP
  have hinj := IsFractionRing.injective (Polynomial 𝕜) (RatFunc 𝕜)
  have hpR : ιR (Polynomial.ofFn d (fun k ↦ p_c k s)) ≠ 0 := (map_ne_zero_iff ιR hinj).mpr hp
  have hPR : ιR (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det ≠ 0 :=
    (map_ne_zero_iff ιR hinj).mpr hP
  have hdet : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map ιR).det =
      ιR (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).det := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  rw [Matrix.inv_def, hdet]
  ext i j
  have hm := congrFun (congrFun (ιR.map_rationalRightMaurerCartanNum p_c P_c s v) i) j
  rw [Matrix.map_apply] at hm
  rw [rationalRightMaurerCartan_apply, hm, rationalRightMaurerCartanDenom_def, map_mul]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_smul, smul_eq_mul, div_eq_mul_inv,
    mul_inv, Ring.inverse_eq_inv', hdet]
  dsimp only [ιR, dP] at hpR hPR ⊢
  field_simp [hpR, hPR]

private theorem eval_matPolyEquiv_symm_ofFn_fderiv {m : ℕ} (P_c : Fin m → E → Matrix ι ι 𝕜)
    {s : E} (hP : ∀ k, DifferentiableAt 𝕜 (P_c k) s) (z : 𝕜) (v : E) :
    (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ Matrix.of fun i j ↦
      fderiv 𝕜 (fun t ↦ P_c k t i j) s v))).map (Polynomial.eval z) =
        ∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s v := by
  rw [matPolyEquiv_symm_ofFn_map_eval]
  refine Finset.sum_congr rfl fun k _ ↦ congrArg _ <| Matrix.ext fun i j ↦ ?_
  let L := Matrix.entryContinuousLinearMap 𝕜 𝕜 i j
  simpa [L, Function.comp_def] using
    congrArg (fun T : E →L[𝕜] 𝕜 ↦ T v) (L.hasFDerivAt.comp s (hP k).hasFDerivAt).fderiv

/-- **Rationality of the right Maurer–Cartan form**: for `B(z, t) = p(z, t)⁻¹ • P(z, t)` with
polynomial `p, P` in `z` whose coefficients are differentiable at `s`, at every `z` where
`p(z, s) ≠ 0` and `det P(z, s) ≠ 0`, `B z` is differentiable and invertible at `s`, and its
right Maurer–Cartan form equals the evaluation of `rationalRightMaurerCartan` at `z`. -/
theorem map_eval_rationalRightMaurerCartan {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z ≠ 0)
    (hP_det : ((matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k s))).map
      (Polynomial.eval z)).det ≠ 0)
    (v : E) :
    let B (w : 𝕜) (t : E) : Matrix ι ι 𝕜 :=
      ((Polynomial.ofFn d (fun k ↦ p_c k t)).eval w)⁻¹ •
        (matPolyEquiv.symm (Polynomial.ofFn m (fun k ↦ P_c k t))).map (Polynomial.eval w)
    DifferentiableAt 𝕜 (B z) s ∧ IsUnit (B z s) ∧
      (rationalRightMaurerCartan p_c P_c s v).map (RatFunc.eval (RingHom.id 𝕜) z) =
        rightMaurerCartan 𝕜 (B z) s v := by
  intro B
  let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
  let P (t : E) : Matrix ι ι 𝕜 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
  have hB_eq : B z = fun t ↦ (p t)⁻¹ • P t := funext fun t ↦ by
    simp [B, p, P, Polynomial.eval_ofFn]
  have hp_eval : (Polynomial.ofFn d (fun k ↦ p_c k s)).eval z = p s := by
    simp [p, Polynomial.eval_ofFn]
  have hp_ne' : p s ≠ 0 := hp_eval ▸ hp_ne
  have hP_det' : (P s).det ≠ 0 := by simpa [P] using hP_det
  have huB : IsUnit ((p s)⁻¹ • P s) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hp_ne')) hP_det'
  have hinvB : ((p s)⁻¹ • P s)⁻¹ʳ = p s • (P s)⁻¹ := by
    rw [← Matrix.nonsing_inv_eq_ringInverse, Matrix.nonsing_inv_smul, inv_inv]
  obtain ⟨hdiff, hmc⟩ := rightMaurerCartan_inv_smul_sum p_c P_c hp_diff hP_diff hp_ne' v
  refine ⟨by rwa [hB_eq], by rwa [hB_eq], ?_⟩
  rw [hB_eq, hmc, hinvB]
  have hden_ev : (rationalRightMaurerCartanDenom p_c P_c s).eval z = p s * (P s).det := by
    rw [rationalRightMaurerCartanDenom, Polynomial.eval_mul, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]
    simp [hp_eval, P]
  let dP := ∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s v
  let dp := ∑ k : Fin d, z ^ (k : ℕ) * fderiv 𝕜 (p_c k) s v
  have hdp_eval : (Polynomial.ofFn d (fun k ↦ fderiv 𝕜 (p_c k) s v)).eval z = dp := by
    simp [dp, Polynomial.eval_ofFn, mul_comm]
  have hnum : (rationalRightMaurerCartanNum p_c P_c s v).map (Polynomial.eval z) =
      p s • (dP * (P s).adjugate) - (dp * (P s).det) • 1 := by
    simpa only [Polynomial.coe_evalRingHom, hp_eval, hdp_eval,
      eval_matPolyEquiv_symm_ofFn_fderiv P_c hP_diff, matPolyEquiv_symm_ofFn_map_eval]
      using (Polynomial.evalRingHom z).map_rationalRightMaurerCartanNum p_c P_c s v
  ext i j
  have hrat := RingHom.eval_algebraMap_div_algebraMap (RingHom.id 𝕜) (a := z)
    (p := rationalRightMaurerCartanNum p_c P_c s v i j)
    (q := rationalRightMaurerCartanDenom p_c P_c s)
    (by simpa only [Polynomial.eval₂_id, hden_ev] using mul_ne_zero hp_ne' hP_det')
  have hm := congrFun (congrFun hnum i) j
  rw [Matrix.map_apply] at hm
  rw [Matrix.map_apply, rationalRightMaurerCartan_apply, hrat, Polynomial.eval₂_id,
    Polynomial.eval₂_id, hm, hden_ev]
  dsimp only [p, P, dp, dP] at hp_ne' hP_det' ⊢
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.inv_def,
    Matrix.mul_adjugate, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, Ring.inverse_eq_inv']
  by_cases hij : i = j <;> simp [hij, sub_eq_add_neg] <;>
    field_simp [hp_ne', hP_det'] <;> congr 1

end RationalMaurerCartan

section Examples

/- Concrete rank-one `q = 1/2` example: `B(z, s) = z² / (z² - s)`,
`A(z, s) = (z² - s) / (z² - 4s)`, and `Ω(z, s) = 1 / (z² - s)` satisfy the horizontal equation,
the formula for the right Maurer–Cartan form, and the continuous-time `q`-Lax equation. -/
example {z s : ℂ} (hz0 : z ≠ 0) (hz : z ^ 2 - s ≠ 0)
    (hz4 : z ^ 2 - 4 * s ≠ 0) :
    let B (w t : ℂ) : ℂ := w ^ 2 / (w ^ 2 - t)
    let A (w t : ℂ) : ℂ := (w ^ 2 - t) / (w ^ 2 - 4 * t)
    let Ω (w t : ℂ) : ℂ := (w ^ 2 - t)⁻¹
    A z s * B z s = B (z / 2) s * A z 0 ∧
      rightMaurerCartan ℂ (B z) s 1 = Ω z s ∧
      fderiv ℂ (A z) s 1 = Ω (z / 2) s * A z s - A z s * Ω z s := by
  intro B A Ω
  have hz_half : (z / 2) ^ 2 - s ≠ 0 := fun h ↦ hz4 (by linear_combination 4 * h)
  have hhor : A z s * B z s = B (z / 2) s * A z 0 := by
    simp only [A, B, mul_zero, sub_zero]; field_simp [hz, hz4, hz_half]; ring
  have hB_deriv : HasDerivAt (B z) (z ^ 2 * (z ^ 2 - s)⁻¹ ^ 2) s := by
    rw [show B z = fun t ↦ z ^ 2 * (z ^ 2 - t)⁻¹ from funext fun _ ↦ div_eq_mul_inv _ _]
    have hsub : HasDerivAt (fun t : ℂ ↦ z ^ 2 - t) (-1) s := by
      simpa using (hasDerivAt_const s (z ^ 2)).fun_sub (hasDerivAt_id s)
    convert (hsub.inv hz).const_mul (z ^ 2) using 1; field_simp [hz]
  have hω : rightMaurerCartan ℂ (B z) s 1 = Ω z s := by
    rw [rightMaurerCartan_apply, fderiv_apply_one_eq_deriv, hB_deriv.deriv, Ring.inverse_eq_inv']
    simp only [B, Ω]; field_simp [hz, pow_ne_zero 2 hz0]
  refine ⟨hhor, hω, ?_⟩
  have hA_deriv : HasDerivAt (A z)
      ((-1 * (z ^ 2 - 4 * s) - (z ^ 2 - s) * (-4)) / (z ^ 2 - 4 * s) ^ 2) s :=
    (by simpa using (hasDerivAt_const s (z ^ 2)).fun_sub (hasDerivAt_id s) :
      HasDerivAt (fun t : ℂ ↦ z ^ 2 - t) (-1) s).fun_div
      (by simpa using (hasDerivAt_const s (z ^ 2)).fun_sub ((hasDerivAt_id s).const_mul 4)) hz4
  rw [fderiv_apply_one_eq_deriv, hA_deriv.deriv]; simp only [A, Ω]
  rw [show (z / 2) ^ 2 - s = (z ^ 2 - 4 * s) / 4 by ring]; field_simp [hz, hz4]; ring

/- Concrete noncommuting `2 × 2` zero-curvature check: for
`B(s, t) = (1 + s • E₁₂) * (1 + t • E₂₁)`, the right Maurer–Cartan components are
`Ωₛ = E₁₂` and `Ωₜ = !![s, -s²; 1, -s]`, and the Maurer–Cartan flatness equation gives
`∂ₛ Ωₜ - ∂ₜ Ωₛ = [Ωₛ, Ωₜ] = !![1, -2s; 0, -1]`. -/
example (p : ℂ × ℂ) :
    let E₁₂ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
    let E₂₁ : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 1 0 1
    let B (q : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (1 + q.1 • E₁₂) * (1 + q.2 • E₂₁)
    rightMaurerCartan ℂ B p (1, 0) = E₁₂ ∧
      rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] ∧
      ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
        !![1, -2 * p.1; 0, -1] ∧
      fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (0, 1)) p (1, 0) -
        fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (1, 0)) p (0, 1) =
        !![1, -2 * p.1; 0, -1] := by
  intro E₁₂ E₂₁ B
  have hE₁₂ : E₁₂ * E₁₂ = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : ℂ)) 0 (1 : Fin 2) 0 (by decide) 1
  have hE₂₁ : E₂₁ * E₂₁ = 0 :=
    Matrix.single_mul_single_of_ne (c := (1 : ℂ)) 1 (0 : Fin 2) 1 (by decide) 1
  have h1 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.1 • E₁₂) :=
    contDiff_const.add (contDiff_fst.smul contDiff_const)
  have h2 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.2 • E₂₁) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have hu1 := (IsNilpotent.smul (⟨2, by rw [sq, hE₁₂]⟩ : IsNilpotent E₁₂) p.1).isUnit_one_add
  have hu2 := (IsNilpotent.smul (⟨2, by rw [sq, hE₂₁]⟩ : IsNilpotent E₂₁) p.2).isUnit_one_add
  have hω_formula (v : ℂ × ℂ) : rightMaurerCartan ℂ B p v =
      v.1 • E₁₂ + (1 + p.1 • E₁₂) * (v.2 • E₂₁) * (1 - p.1 • E₁₂) := by
    have hz : (p.1 • E₁₂) * (p.1 • E₁₂) = 0 := by simp [hE₁₂]
    rw [rightMaurerCartan_mul (h1.contDiffAt.differentiableAt two_ne_zero)
      (h2.contDiffAt.differentiableAt two_ne_zero) hu2,
      differentiableAt_fst.rightMaurerCartan_one_add_smul_const hE₁₂,
      differentiableAt_snd.rightMaurerCartan_one_add_smul_const hE₂₁,
      Ring.inverse_of_isUnit hu1, Units.val_inv_eq_one_sub hu1.unit _ hu1.unit_spec hz,
      fderiv_fst, fderiv_snd]
    simp only [add_apply, ContinuousLinearMap.comp_apply, mulLeftRight_apply, smulRight_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']
  have hωs : rightMaurerCartan ℂ B p (1, 0) = E₁₂ := by simp [hω_formula]
  have hωt : rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] := by
    rw [hω_formula]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E₁₂, E₂₁, Matrix.single_apply, Matrix.mul_apply, Fin.sum_univ_two, pow_two]
  have hcomm : ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
      !![1, -2 * p.1; 0, -1] := by
    rw [hωs, hωt, Ring.lie_def]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [E₁₂, Matrix.single_apply, Matrix.vecMul_apply_eq_sum, two_mul, sub_eq_add_neg]
  exact ⟨hωs, hωt, hcomm,
    ((h1.mul h2).contDiffAt.fderiv_rightMaurerCartan_apply_sub_swap (by simp) (hu1.mul hu2)
      (1, 0) (0, 1)).trans hcomm⟩

end Examples

end TauCeti

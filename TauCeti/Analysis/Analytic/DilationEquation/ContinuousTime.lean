/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import TauCeti.Analysis.PDE.YangMills.GaugeIdentities
public import TauCeti.FieldTheory.RatFunc.NumDenom
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import TauCeti.Analysis.Calculus.FDeriv.Mul

/-!
# Continuous-time q-Lax and zero-curvature equations

Let `𝔸` be a normed `𝕜`-algebra, `σ : Z → Z` a spatial shift, and `A B : Z → E → 𝔸` families
depending on a parameter in a normed `𝕜`-space `E`. When `B` satisfies
`A z t * B z t = B (σ z) t * A z s₀` near `s` and is invertible at `(z, s)` and `(σ z, s)`,
differentiating in the parameter gives the continuous-time `q`-Lax equation

`∂ᵥ A(z, s) = Ω(σ z, s) v * A(z, s) - A(z, s) * Ω(z, s) v`,

where `Ω z s = rightMaurerCartan 𝕜 (B z) s` is the right Maurer–Cartan form `(∂B) B⁻¹`.

This file proves:
* the forward `q`-Lax equation (`fderiv_eq_rightMaurerCartan_mul_sub_mul`) and its compatibility
  with parameter pullback, base-point change, time-dependent gauges, and spatial reversal;
* the converse integration theorem (`mul_eq_mul_of_isOpen_isPreconnected_fderiv_eq` and
  `mul_pairTransport_eq_of_isOpen_isPreconnected_fderiv_eq`) on a connected open parameter set;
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

variable {𝕜 E 𝔸 Z : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E]
  [NormedSpace 𝕜 E] [NormedRing 𝔸] [NormedAlgebra 𝕜 𝔸]

/-- **Continuous-time `q`-Lax equation**: if `A z t * B z t = B (σ z) t * A z s₀` near `s` and
`B` is invertible at `(z, s)` and `(σ z, s)`, then the parameter derivative of `A` is determined
by the right Maurer–Cartan form of `B`. -/
theorem fderiv_eq_rightMaurerCartan_mul_sub_mul {σ : Z → Z} {A B : Z → E → 𝔸} {z : Z} {s s₀ : E}
    (hA : DifferentiableAt 𝕜 (A z) s) (hB : DifferentiableAt 𝕜 (B z) s)
    (hBσ : DifferentiableAt 𝕜 (B (σ z)) s) (hBu : IsUnit (B z s)) (hBσu : IsUnit (B (σ z) s))
    (hhor : ∀ᶠ t in 𝓝 s, A z t * B z t = B (σ z) t * A z s₀) (v : E) :
    fderiv 𝕜 (A z) s v =
      rightMaurerCartan 𝕜 (B (σ z)) s v * A z s - A z s * rightMaurerCartan 𝕜 (B z) s v := by
  have hlhs := (hA.hasFDerivAt.fun_mul' hB.hasFDerivAt).congr_of_eventuallyEq
    (hhor.mono fun _ ht ↦ ht.symm)
  have hrhs := hBσ.hasFDerivAt.fun_mul' (hasFDerivAt_const (A z s₀) s)
  have huniq := congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v) (hlhs.unique hrhs)
  have hval : A z s₀ = (B (σ z) s)⁻¹ʳ * (A z s * B z s) := by
    rw [hhor.self_of_nhds, ← mul_assoc, Ring.inverse_mul_cancel _ hBσu, one_mul]
  have hmul := congrArg (· * (B z s)⁻¹ʳ) huniq
  simp only [add_apply, smul_apply, zero_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop,
    MulOpposite.unop_op, mul_zero, zero_add, add_mul, mul_assoc,
    Ring.mul_inverse_cancel _ hBu, mul_one] at hmul
  rw [rightMaurerCartan_apply, rightMaurerCartan_apply]
  have hrhs' : fderiv 𝕜 (B (σ z)) s v * (A z s₀ * (B z s)⁻¹ʳ) =
      fderiv 𝕜 (B (σ z)) s v * (B (σ z) s)⁻¹ʳ * A z s := by
    rw [hval, mul_assoc, mul_assoc, Ring.mul_inverse_cancel _ hBu, mul_one, ← mul_assoc]
  rw [hrhs'] at hmul
  exact eq_sub_of_add_eq' hmul

/-- Pulling back `(A, B)` along a differentiable parameter map `φ` satisfies the continuous-time
`q`-Lax equation with the pulled-back right Maurer–Cartan form. -/
theorem fderiv_comp_eq_rightMaurerCartan_mul_sub_mul {E' : Type*} [NormedAddCommGroup E']
    [NormedSpace 𝕜 E'] {σ : Z → Z} {A B : Z → E → 𝔸} {φ : E' → E} {z : Z} {u u₀ : E'}
    (hA : DifferentiableAt 𝕜 (A z) (φ u)) (hB : DifferentiableAt 𝕜 (B z) (φ u))
    (hBσ : DifferentiableAt 𝕜 (B (σ z)) (φ u)) (hφ : DifferentiableAt 𝕜 φ u)
    (hBu : IsUnit (B z (φ u))) (hBσu : IsUnit (B (σ z) (φ u)))
    (hhor : ∀ᶠ w in 𝓝 u, A z (φ w) * B z (φ w) = B (σ z) (φ w) * A z (φ u₀)) (v : E') :
    fderiv 𝕜 (A z ∘ φ) u v =
      (rightMaurerCartan 𝕜 (B (σ z)) (φ u) ∘L fderiv 𝕜 φ u) v * A z (φ u) -
        A z (φ u) * (rightMaurerCartan 𝕜 (B z) (φ u) ∘L fderiv 𝕜 φ u) v := by
  rw [← rightMaurerCartan_comp hBσ hφ, ← rightMaurerCartan_comp hB hφ]
  exact fderiv_eq_rightMaurerCartan_mul_sub_mul (A := fun w ↦ A w ∘ φ) (B := fun w ↦ B w ∘ φ)
    (hA.comp u hφ) (hB.comp u hφ) (hBσ.comp u hφ) hBu hBσu hhor v

omit [NormedAddCommGroup E] in
/-- Re-normalizing `B` at a new base point `s₁` gives a trivialization normalized at `s₁` that
intertwines `A z t` with `A z s₁`. -/
theorem changeBasePoint_trivialization {σ : Z → Z} {A B : Z → E → 𝔸} {z : Z} {t s₀ s₁ : E}
    (ht : A z t * B z t = B (σ z) t * A z s₀) (hs₁ : A z s₁ * B z s₁ = B (σ z) s₁ * A z s₀)
    (hBu : IsUnit (B z s₁)) (hBσu : IsUnit (B (σ z) s₁)) :
    B z s₁ * (B z s₁)⁻¹ʳ = 1 ∧
      A z t * (B z t * (B z s₁)⁻¹ʳ) = (B (σ z) t * (B (σ z) s₁)⁻¹ʳ) * A z s₁ := by
  refine ⟨Ring.mul_inverse_cancel _ hBu, ?_⟩
  have h0 : A z s₀ = (B (σ z) s₁)⁻¹ʳ * (A z s₁ * B z s₁) := by
    rw [hs₁, ← mul_assoc, Ring.inverse_mul_cancel _ hBσu, one_mul]
  calc A z t * (B z t * (B z s₁)⁻¹ʳ) = (A z t * B z t) * (B z s₁)⁻¹ʳ := (mul_assoc _ _ _).symm
    _ = B (σ z) t * ((B (σ z) s₁)⁻¹ʳ * (A z s₁ * B z s₁)) * (B z s₁)⁻¹ʳ := by rw [ht, h0]
    _ = (B (σ z) t * (B (σ z) s₁)⁻¹ʳ) * A z s₁ * (B z s₁ * (B z s₁)⁻¹ʳ) := by simp only [mul_assoc]
    _ = (B (σ z) t * (B (σ z) s₁)⁻¹ʳ) * A z s₁ := by rw [Ring.mul_inverse_cancel _ hBu, mul_one]

/-- Re-normalizing `B` at a new base point leaves its right Maurer–Cartan form unchanged. -/
theorem rightMaurerCartan_changeBasePoint {B : Z → E → 𝔸} {z : Z} {s s₁ : E}
    (hB : DifferentiableAt 𝕜 (B z) s) (hBu : IsUnit (B z s₁)) :
    rightMaurerCartan 𝕜 (fun t ↦ B z t * (B z s₁)⁻¹ʳ) s = rightMaurerCartan 𝕜 (B z) s :=
  rightMaurerCartan_mul_const hB hBu.ringInverse

omit [NormedAddCommGroup E] in
/-- A time-dependent gauge transformation `G` preserves normalization at `s₀` and the horizontal
intertwining equation. -/
theorem gauge_trivialization {σ : Z → Z} {A B G : Z → E → 𝔸} {z : Z} {t s₀ : E}
    (hinit : B z s₀ = 1) (ht : A z t * B z t = B (σ z) t * A z s₀)
    (hGt : IsUnit (G z t)) (hG₀ : IsUnit (G z s₀)) (hGσ₀ : IsUnit (G (σ z) s₀)) :
    let A' w u := G (σ w) u * A w u * (G w u)⁻¹ʳ
    let B' w u := G w u * B w u * (G w s₀)⁻¹ʳ
    B' z s₀ = 1 ∧ A' z t * B' z t = B' (σ z) t * A' z s₀ := by
  intro A' B'
  refine ⟨by simp [B', hinit, Ring.mul_inverse_cancel _ hG₀], ?_⟩
  calc A' z t * B' z t
      = G (σ z) t * A z t * ((G z t)⁻¹ʳ * G z t) * B z t * (G z s₀)⁻¹ʳ := by
        simp only [A', B', mul_assoc]
    _ = G (σ z) t * (A z t * B z t) * (G z s₀)⁻¹ʳ := by
        rw [Ring.inverse_mul_cancel _ hGt, mul_one]; simp only [mul_assoc]
    _ = G (σ z) t * B (σ z) t * A z s₀ * (G z s₀)⁻¹ʳ := by rw [ht]; simp only [mul_assoc]
    _ = G (σ z) t * B (σ z) t * ((G (σ z) s₀)⁻¹ʳ * G (σ z) s₀) * A z s₀ * (G z s₀)⁻¹ʳ := by
        rw [Ring.inverse_mul_cancel _ hGσ₀, mul_one]
    _ = B' (σ z) t * A' z s₀ := by simp only [A', B', mul_assoc]

/-- The right Maurer–Cartan form of a gauge-transformed trivialization transforms by
`(GBG₀⁻¹);s = G;s + Ad(G)(B;s)`. -/
theorem rightMaurerCartan_gauge {B G : Z → E → 𝔸} {z : Z} {s s₀ : E}
    (hB : DifferentiableAt 𝕜 (B z) s) (hG : DifferentiableAt 𝕜 (G z) s)
    (hBs : IsUnit (B z s)) (hG₀ : IsUnit (G z s₀)) :
    rightMaurerCartan 𝕜 (fun t ↦ G z t * B z t * (G z s₀)⁻¹ʳ) s =
      rightMaurerCartan 𝕜 (G z) s +
        mulLeftRight 𝕜 𝔸 (G z s) (G z s)⁻¹ʳ ∘L rightMaurerCartan 𝕜 (B z) s := by
  rw [rightMaurerCartan_mul_const (O := fun t ↦ G z t * B z t) (hG.mul hB) hG₀.ringInverse,
    rightMaurerCartan_mul hG hB hBs]

omit [NormedAddCommGroup E] in
/-- Spatial reversal preserves the horizontal intertwining equation with the exact same `B`. -/
theorem mul_eq_mul_reverse_iff {σ : Z ≃ Z} {A B : Z → E → 𝔸} {z : Z} {t s₀ : E}
    (hAt : IsUnit (A (σ.symm z) t)) (hA₀ : IsUnit (A (σ.symm z) s₀)) :
    (A (σ.symm z) t)⁻¹ʳ * B z t = B (σ.symm z) t * (A (σ.symm z) s₀)⁻¹ʳ ↔
      A (σ.symm z) t * B (σ.symm z) t = B z t * A (σ.symm z) s₀ := by
  constructor <;> intro h
  · have h' := congrArg (fun x ↦ A (σ.symm z) t * x * A (σ.symm z) s₀) h
    simp only [mul_assoc, Ring.inverse_mul_cancel _ hA₀, mul_one] at h'
    rw [← mul_assoc, Ring.mul_inverse_cancel _ hAt, one_mul] at h'; exact h'.symm
  · have h' := congrArg (fun x ↦ (A (σ.symm z) t)⁻¹ʳ * x * (A (σ.symm z) s₀)⁻¹ʳ) h
    simp only [mul_assoc, Ring.mul_inverse_cancel _ hA₀, mul_one] at h'
    rw [← mul_assoc, Ring.inverse_mul_cancel _ hAt, one_mul] at h'; exact h'.symm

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
    have heq : p = fun t ↦ ∑ k : Fin d, z ^ (k : ℕ) • p_c k t := by
      ext t; simp [p, smul_eq_mul, mul_comm]
    rw [heq]
    exact HasFDerivAt.fun_sum fun k _ ↦ (hp_diff k).hasFDerivAt.const_smul (z ^ (k : ℕ))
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

private theorem rightMaurerCartan_one_add_smul_const {φ : E → 𝕜} {p : E} {N : 𝔸}
    (hφ : DifferentiableAt 𝕜 φ p) (hN : N * N = 0) (v : E) :
    IsUnit (1 + φ p • N) ∧ (1 + φ p • N)⁻¹ʳ = 1 - φ p • N ∧
      rightMaurerCartan 𝕜 (fun q ↦ 1 + φ q • N) p v = fderiv 𝕜 φ p v • N := by
  have hmul : (1 + φ p • N) * (1 - φ p • N) = 1 := by simp [mul_sub, add_mul, hN]
  have hmul' : (1 - φ p • N) * (1 + φ p • N) = 1 := by simp [mul_add, sub_mul, hN]
  let u : 𝔸ˣ := ⟨1 + φ p • N, 1 - φ p • N, hmul, hmul'⟩
  have hinv : (1 + φ p • N)⁻¹ʳ = 1 - φ p • N := Ring.inverse_unit u
  have hf : HasFDerivAt (fun q ↦ 1 + φ q • N) (fderiv 𝕜 φ p |>.smulRight N) p := by
    simpa using (hasFDerivAt_const (1 : 𝔸) p).fun_add (hφ.hasFDerivAt.smul_const N)
  refine ⟨u.isUnit, hinv, ?_⟩
  rw [rightMaurerCartan_apply, hf.fderiv, hinv, smulRight_apply]; simp [mul_sub, hN]

section HasSummableGeomSeries

variable [HasSummableGeomSeries 𝔸]

/-- Spatial reversal `A^rev z t = A(σ⁻¹ z, t)⁻¹` satisfies the reversed continuous-time `q`-Lax
equation with the exact same one-form `Ω`. -/
theorem fderiv_reverse_eq_rightMaurerCartan_mul_sub_mul {σ : Z ≃ Z} {A : Z → E → 𝔸}
    {Ω : Z → E →L[𝕜] 𝔸} {z : Z} {s : E} (hA : DifferentiableAt 𝕜 (A (σ.symm z)) s)
    (hAu : IsUnit (A (σ.symm z) s))
    (hlax : ∀ v, fderiv 𝕜 (A (σ.symm z)) s v =
      Ω z v * A (σ.symm z) s - A (σ.symm z) s * Ω (σ.symm z) v) (v : E) :
    fderiv 𝕜 (fun t ↦ (A (σ.symm z) t)⁻¹ʳ) s v =
      Ω (σ.symm z) v * (A (σ.symm z) s)⁻¹ʳ - (A (σ.symm z) s)⁻¹ʳ * Ω z v := by
  have h := congrArg (fun L : E →L[𝕜] 𝔸 ↦ L v) (hA.hasFDerivAt.ringInverse hAu).fderiv
  rw [h]
  simp only [neg_apply, ContinuousLinearMap.comp_apply, mulLeftRight_apply, hlax v, mul_sub,
    sub_mul, mul_assoc, Ring.mul_inverse_cancel _ hAu, mul_one]
  rw [← mul_assoc, Ring.inverse_mul_cancel _ hAu, one_mul]
  abel

/-- If `B` solves `∂ᵥB = Ω v * B` and `A` solves the continuous-time `q`-Lax equation
`∂ᵥA = Ω(σ z) v * A - A * Ω z v`, then the conjugated family
`t ↦ B(σ z, t)⁻¹ * A(z, t) * B(z, t)` has zero parameter derivative at `s`. -/
theorem fderiv_ringInverse_mul_mul_eq_zero {σ : Z → Z} {A B : Z → E → 𝔸}
    {Ω : Z → E →L[𝕜] 𝔸} {z : Z} {s : E}
    (hA : DifferentiableAt 𝕜 (A z) s) (hB : DifferentiableAt 𝕜 (B z) s)
    (hBσ : DifferentiableAt 𝕜 (B (σ z)) s) (hBσu : IsUnit (B (σ z) s))
    (hdB : ∀ v, fderiv 𝕜 (B z) s v = Ω z v * B z s)
    (hdBσ : ∀ v, fderiv 𝕜 (B (σ z)) s v = Ω (σ z) v * B (σ z) s)
    (hlax : ∀ v, fderiv 𝕜 (A z) s v = Ω (σ z) v * A z s - A z s * Ω z v) :
    fderiv 𝕜 (fun t ↦ (B (σ z) t)⁻¹ʳ * A z t * B z t) s = 0 := by
  have hderiv :=
    ((hBσ.hasFDerivAt.ringInverse hBσu).fun_mul' hA.hasFDerivAt).fun_mul' hB.hasFDerivAt
  rw [hderiv.fderiv]
  ext v
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, neg_apply, mulLeftRight_apply,
    zero_apply, smul_eq_mul, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, hdB v, hdBσ v,
    hlax v, mul_sub, sub_mul, add_mul, neg_mul, mul_assoc]
  rw [← mul_assoc (B (σ z) s), Ring.mul_inverse_cancel _ hBσu, one_mul]
  abel

/-- **Converse horizontal transport on a connected open set**: if `B` integrates the
Maurer–Cartan equation `∂ᵥB = Ω v * B` with `B(z, s₀) = B(σ z, s₀) = 1` and `A` solves the
continuous-time `q`-Lax equation on a connected open set `U`, then
`A(z, s) * B(z, s) = B(σ z, s) * A(z, s₀)` for all `s ∈ U`. -/
theorem mul_eq_mul_of_isOpen_isPreconnected_fderiv_eq [IsRCLikeNormedField 𝕜]
    {σ : Z → Z} {A B : Z → E → 𝔸} {Ω : Z → E → E →L[𝕜] 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) {z : Z} {s₀ : E} (hs₀ : s₀ ∈ U)
    (hA : DifferentiableOn 𝕜 (A z) U) (hB : DifferentiableOn 𝕜 (B z) U)
    (hBσ : DifferentiableOn 𝕜 (B (σ z)) U)
    (hBσu : ∀ t ∈ U, IsUnit (B (σ z) t))
    (hinit : B z s₀ = 1) (hinitσ : B (σ z) s₀ = 1)
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 (B z) t v = Ω z t v * B z t)
    (hdBσ : ∀ t ∈ U, ∀ v, fderiv 𝕜 (B (σ z)) t v = Ω (σ z) t v * B (σ z) t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 (A z) t v = Ω (σ z) t v * A z t - A z t * Ω z t v)
    {s : E} (hs : s ∈ U) :
    A z s * B z s = B (σ z) s * A z s₀ := by
  let : RCLike 𝕜 := IsRCLikeNormedField.rclike 𝕜
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  have hdiff : DifferentiableOn 𝕜 (fun t ↦ (B (σ z) t)⁻¹ʳ * A z t * B z t) U := fun t ht ↦
    (((hBσ.differentiableAt (hU.mem_nhds ht)).inverse (hBσu t ht)).mul
      (hA.differentiableAt (hU.mem_nhds ht))).mul
      (hB.differentiableAt (hU.mem_nhds ht)) |>.differentiableWithinAt
  have hconst := hU.is_const_of_fderiv_eq_zero hUc hdiff
    (fun t ht ↦ fderiv_ringInverse_mul_mul_eq_zero (Ω := fun w ↦ Ω w t)
      (hA.differentiableAt (hU.mem_nhds ht)) (hB.differentiableAt (hU.mem_nhds ht))
      (hBσ.differentiableAt (hU.mem_nhds ht)) (hBσu t ht) (hdB t ht) (hdBσ t ht) (hlax t ht))
    hs hs₀
  rw [hinitσ, hinit, Ring.inverse_one, one_mul, mul_one] at hconst
  calc A z s * B z s = B (σ z) s * ((B (σ z) s)⁻¹ʳ * A z s * B z s) := by
        rw [mul_assoc, ← mul_assoc (B (σ z) s), Ring.mul_inverse_cancel _ (hBσu s hs), one_mul]
    _ = B (σ z) s * A z s₀ := by rw [hconst]

/-- **Converse pair-groupoid transport**: under the hypotheses of
`mul_eq_mul_of_isOpen_isPreconnected_fderiv_eq`, the ratio `B(z, s') * B(z, s)⁻¹` transports `A z s`
horizontally to `A z s'` for all `s, s' ∈ U`. -/
theorem mul_pairTransport_eq_of_isOpen_isPreconnected_fderiv_eq [IsRCLikeNormedField 𝕜]
    {σ : Z → Z} {A B : Z → E → 𝔸} {Ω : Z → E → E →L[𝕜] 𝔸} {U : Set E}
    (hU : IsOpen U) (hUc : IsPreconnected U) {z : Z} {s₀ : E} (hs₀ : s₀ ∈ U)
    (hA : DifferentiableOn 𝕜 (A z) U) (hB : DifferentiableOn 𝕜 (B z) U)
    (hBσ : DifferentiableOn 𝕜 (B (σ z)) U)
    (hBu : ∀ t ∈ U, IsUnit (B z t)) (hBσu : ∀ t ∈ U, IsUnit (B (σ z) t))
    (hinit : B z s₀ = 1) (hinitσ : B (σ z) s₀ = 1)
    (hdB : ∀ t ∈ U, ∀ v, fderiv 𝕜 (B z) t v = Ω z t v * B z t)
    (hdBσ : ∀ t ∈ U, ∀ v, fderiv 𝕜 (B (σ z)) t v = Ω (σ z) t v * B (σ z) t)
    (hlax : ∀ t ∈ U, ∀ v, fderiv 𝕜 (A z) t v = Ω (σ z) t v * A z t - A z t * Ω z t v)
    {s s' : E} (hs : s ∈ U) (hs' : s' ∈ U) :
    A z s' * (B z s' * (B z s)⁻¹ʳ) = (B (σ z) s' * (B (σ z) s)⁻¹ʳ) * A z s :=
  (changeBasePoint_trivialization
    (mul_eq_mul_of_isOpen_isPreconnected_fderiv_eq hU hUc hs₀ hA hB hBσ hBσu hinit hinitσ
      hdB hdBσ hlax hs')
    (mul_eq_mul_of_isOpen_isPreconnected_fderiv_eq hU hUc hs₀ hA hB hBσ hBσu hinit hinitσ
      hdB hdBσ hlax hs)
    (hBu s hs) (hBσu s hs)).2

end HasSummableGeomSeries

end General

section RationalMaurerCartan

variable {𝕜 E ι : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [Fintype ι] [DecidableEq ι]

/-- The polynomial `∑ k : Fin d, c k * X^k` over `𝕜`. -/
def polyOfCoeff {d : ℕ} (c : Fin d → 𝕜) : Polynomial 𝕜 :=
  ∑ k : Fin d, Polynomial.C (c k) * Polynomial.X ^ (k : ℕ)

/-- Evaluating `polyOfCoeff c` at `z`. -/
@[simp]
theorem eval_polyOfCoeff {d : ℕ} (c : Fin d → 𝕜) (z : 𝕜) :
    (polyOfCoeff c).eval z = ∑ k : Fin d, c k * z ^ (k : ℕ) := by
  rw [polyOfCoeff, ← Polynomial.coe_evalRingHom, map_sum]
  simp [Polynomial.coe_evalRingHom]

/-- The matrix polynomial `∑ k : Fin m, C k * X^k` over `𝕜`. -/
def matrixPolyOfCoeff {m : ℕ} (C : Fin m → Matrix ι ι 𝕜) : Matrix ι ι (Polynomial 𝕜) :=
  Matrix.of fun i j ↦ ∑ k : Fin m, Polynomial.C (C k i j) * Polynomial.X ^ (k : ℕ)

omit [Fintype ι] [DecidableEq ι] in
/-- Evaluating `matrixPolyOfCoeff C` entrywise at `z`. -/
@[simp]
theorem map_eval_matrixPolyOfCoeff {m : ℕ} (C : Fin m → Matrix ι ι 𝕜) (z : 𝕜) :
    (matrixPolyOfCoeff C).map (Polynomial.eval z) = ∑ k : Fin m, z ^ (k : ℕ) • C k := by
  ext i j
  rw [Matrix.map_apply, matrixPolyOfCoeff, Matrix.of_apply, ← Polynomial.coe_evalRingHom, map_sum,
    Matrix.sum_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_mul, map_pow, Polynomial.coe_evalRingHom, Polynomial.eval_C, Polynomial.eval_X,
    Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- Polynomial numerator of the right Maurer–Cartan form of `p(z, s)⁻¹ • P(z, s)`:
`p * (∂ᵥP * adj P) - (∂ᵥp * det P) * 1`. -/
def rationalRightMaurerCartanNum {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) : Matrix ι ι (Polynomial 𝕜) :=
  polyOfCoeff (fun k ↦ p_c k s) •
    (matrixPolyOfCoeff (fun k ↦ Matrix.of fun i j ↦ fderiv 𝕜 (fun t ↦ P_c k t i j) s v) *
      (matrixPolyOfCoeff (fun k ↦ P_c k s)).adjugate) -
    (polyOfCoeff (fun k ↦ fderiv 𝕜 (p_c k) s v) *
      (matrixPolyOfCoeff (fun k ↦ P_c k s)).det) • 1

/-- Polynomial denominator of the right Maurer–Cartan form of `p(z, s)⁻¹ • P(z, s)`:
`p * det P`. -/
def rationalRightMaurerCartanDenom {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s : E) : Polynomial 𝕜 :=
  polyOfCoeff (fun k ↦ p_c k s) * (matrixPolyOfCoeff (fun k ↦ P_c k s)).det

/-- Rational matrix `Ω_v(z, s) ∈ Matrix ι ι (RatFunc 𝕜)` giving the right Maurer–Cartan form of
`B(z, s) = p(z, s)⁻¹ • P(z, s)` in the spectral variable `z`. -/
def rationalRightMaurerCartan {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) : Matrix ι ι (RatFunc 𝕜) :=
  Matrix.of fun i j ↦
    algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanNum p_c P_c s v i j) /
      algebraMap (Polynomial 𝕜) (RatFunc 𝕜) (rationalRightMaurerCartanDenom p_c P_c s)

/-- Entrywise identity in `Matrix ι ι (RatFunc 𝕜)`: whenever `p` and `det P` are nonzero
polynomials, `rationalRightMaurerCartan` equals `(∂ᵥP) * P⁻¹ - (∂ᵥp / p) • 1`. -/
theorem rationalRightMaurerCartan_eq_mul_inv_sub {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E)
    (hp : polyOfCoeff (fun k ↦ p_c k s) ≠ 0)
    (hP : (matrixPolyOfCoeff (fun k ↦ P_c k s)).det ≠ 0) :
    let ιR := algebraMap (Polynomial 𝕜) (RatFunc 𝕜)
    let dP : Matrix ι ι (Polynomial 𝕜) :=
      matrixPolyOfCoeff (fun k ↦ Matrix.of fun i j ↦ fderiv 𝕜 (fun t ↦ P_c k t i j) s v)
    rationalRightMaurerCartan p_c P_c s v =
      dP.map ιR * ((matrixPolyOfCoeff (fun k ↦ P_c k s)).map ιR)⁻¹ -
        (ιR (polyOfCoeff (fun k ↦ fderiv 𝕜 (p_c k) s v)) /
          ιR (polyOfCoeff (fun k ↦ p_c k s))) • 1 := by
  intro ιR dP
  have hinj := IsFractionRing.injective (Polynomial 𝕜) (RatFunc 𝕜)
  have hpR : ιR (polyOfCoeff (fun k ↦ p_c k s)) ≠ 0 := (map_ne_zero_iff ιR hinj).mpr hp
  have hPR : ιR (matrixPolyOfCoeff (fun k ↦ P_c k s)).det ≠ 0 := (map_ne_zero_iff ιR hinj).mpr hP
  have hdet : ((matrixPolyOfCoeff fun k ↦ P_c k s).map ιR).det =
      ιR (matrixPolyOfCoeff fun k ↦ P_c k s).det := by
    rw [← RingHom.mapMatrix_apply, RingHom.map_det]
  have hadj : ((matrixPolyOfCoeff fun k ↦ P_c k s).map ιR).adjugate =
      (matrixPolyOfCoeff fun k ↦ P_c k s).adjugate.map ιR := by
    rw [← RingHom.mapMatrix_apply, ← RingHom.map_adjugate, RingHom.mapMatrix_apply]
  rw [Matrix.inv_def, hdet, hadj]; ext i j
  simp only [rationalRightMaurerCartan, rationalRightMaurerCartanNum,
    rationalRightMaurerCartanDenom, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply,
    Matrix.mul_smul, map_sub, map_mul, smul_eq_mul, div_eq_mul_inv, Matrix.one_apply,
    Matrix.mul_apply, map_sum, mul_inv, Ring.inverse_eq_inv', Matrix.map_apply]
  rw [apply_ite (algebraMap (Polynomial 𝕜) (RatFunc 𝕜)), map_one, map_zero]
  by_cases hij : i = j <;>
    (simp only [hij, ↓reduceIte, mul_one, mul_zero, sub_zero];
      dsimp only [ιR, dP] at hpR hPR ⊢; field_simp [hpR, hPR])

private theorem eval_rationalRightMaurerCartanNum {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) (s v : E) (z : 𝕜) (i j : ι) :
    let p_s := (polyOfCoeff fun k ↦ p_c k s).eval z
    let P_s := (matrixPolyOfCoeff fun k ↦ P_c k s).map (Polynomial.eval z)
    let dP_s := (matrixPolyOfCoeff (fun k ↦ Matrix.of fun a b ↦
      fderiv 𝕜 (fun t ↦ P_c k t a b) s v)).map (Polynomial.eval z)
    (rationalRightMaurerCartanNum p_c P_c s v i j).eval z =
      p_s * (dP_s * P_s.adjugate) i j -
        (polyOfCoeff fun k ↦ fderiv 𝕜 (p_c k) s v).eval z * P_s.det * (1 : Matrix ι ι 𝕜) i j := by
  intro p_s P_s dP_s
  rw [rationalRightMaurerCartanNum, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Polynomial.eval_sub, smul_eq_mul, smul_eq_mul, Polynomial.eval_mul, Polynomial.eval_mul,
    Polynomial.eval_mul]
  have hmul : ((matrixPolyOfCoeff (fun k ↦ Matrix.of fun a b ↦
      fderiv 𝕜 (fun t ↦ P_c k t a b) s v) *
      (matrixPolyOfCoeff fun k ↦ P_c k s).adjugate) i j).eval z =
      (dP_s * P_s.adjugate) i j := by
    let φ := Polynomial.evalRingHom z
    have h := congrFun (congrFun (Matrix.map_mul (f := φ)
      (L := matrixPolyOfCoeff (fun k ↦ Matrix.of fun a b ↦ fderiv 𝕜 (fun t ↦ P_c k t a b) s v))
      (M := (matrixPolyOfCoeff fun k ↦ P_c k s).adjugate)) i) j
    have hadj : ((matrixPolyOfCoeff fun k ↦ P_c k s).adjugate).map (Polynomial.eval z) =
        P_s.adjugate := by
      change ((matrixPolyOfCoeff fun k ↦ P_c k s).adjugate).map φ = P_s.adjugate
      rw [← RingHom.mapMatrix_apply, RingHom.map_adjugate, RingHom.mapMatrix_apply]
      rfl
    simpa only [Matrix.map_apply, φ, Polynomial.coe_evalRingHom, hadj] using h
  have hdet : ((matrixPolyOfCoeff fun k ↦ P_c k s).det).eval z = P_s.det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det]; rfl
  have hone : ((1 : Matrix ι ι (Polynomial 𝕜)) i j).eval z = (1 : Matrix ι ι 𝕜) i j := by
    by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
  rw [hmul, hdet, hone]

private theorem isUnit_inv_smul_matrix {p : 𝕜} {P : Matrix ι ι 𝕜} (hp : p ≠ 0)
    (hP : P.det ≠ 0) : IsUnit (p⁻¹ • P) ∧ (p⁻¹ • P)⁻¹ʳ = p • P⁻¹ := by
  have hr : p⁻¹ • P * (p • P⁻¹) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hp, one_smul,
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hP)]
  have hl : p • P⁻¹ * (p⁻¹ • P) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hp, one_smul,
      Matrix.nonsing_inv_mul P (isUnit_iff_ne_zero.mpr hP)]
  let u : (Matrix ι ι 𝕜)ˣ := ⟨p⁻¹ • P, p • P⁻¹, hr, hl⟩
  exact ⟨u.isUnit, Ring.inverse_unit u⟩

/-- **Rationality of the right Maurer–Cartan form**: for `B(z, t) = p(z, t)⁻¹ • P(z, t)` with
polynomial `p, P` in `z` whose coefficients are differentiable at `s`, at every `z` where
`p(z, s) ≠ 0` and `det P(z, s) ≠ 0`, `B z` is differentiable and invertible at `s`, and its
right Maurer–Cartan form equals the evaluation of `rationalRightMaurerCartan` at `z`. -/
theorem map_eval_rationalRightMaurerCartan {d m : ℕ} (p_c : Fin d → E → 𝕜)
    (P_c : Fin m → E → Matrix ι ι 𝕜) {s : E} {z : 𝕜}
    (hp_diff : ∀ k, DifferentiableAt 𝕜 (p_c k) s)
    (hP_diff : ∀ k, DifferentiableAt 𝕜 (P_c k) s)
    (hp_ne : (polyOfCoeff (fun k ↦ p_c k s)).eval z ≠ 0)
    (hP_det : ((matrixPolyOfCoeff (fun k ↦ P_c k s)).map (Polynomial.eval z)).det ≠ 0) (v : E) :
    let B (w : 𝕜) (t : E) : Matrix ι ι 𝕜 :=
      ((polyOfCoeff (fun k ↦ p_c k t)).eval w)⁻¹ •
        (matrixPolyOfCoeff (fun k ↦ P_c k t)).map (Polynomial.eval w)
    DifferentiableAt 𝕜 (B z) s ∧ IsUnit (B z s) ∧
      (rationalRightMaurerCartan p_c P_c s v).map (RatFunc.eval (RingHom.id 𝕜) z) =
        rightMaurerCartan 𝕜 (B z) s v := by
  intro B
  let p (t : E) : 𝕜 := ∑ k : Fin d, p_c k t * z ^ (k : ℕ)
  let P (t : E) : Matrix ι ι 𝕜 := ∑ k : Fin m, z ^ (k : ℕ) • P_c k t
  have hB_eq : B z = fun t ↦ (p t)⁻¹ • P t := funext fun t ↦ by simp [B, p, P]
  have hp_ne' : p s ≠ 0 := by simpa [p] using hp_ne
  have hP_det' : (P s).det ≠ 0 := by simpa [P] using hP_det
  obtain ⟨huB, hinvB⟩ := isUnit_inv_smul_matrix hp_ne' hP_det'
  obtain ⟨hdiff, hmc⟩ := rightMaurerCartan_inv_smul_sum p_c P_c hp_diff hP_diff hp_ne' v
  refine ⟨by rwa [hB_eq], by rwa [hB_eq], ?_⟩
  rw [hB_eq, hmc, hinvB]
  have hden_ev : (rationalRightMaurerCartanDenom p_c P_c s).eval z = p s * (P s).det := by
    rw [rationalRightMaurerCartanDenom, Polynomial.eval_mul, ← Polynomial.coe_evalRingHom,
      RingHom.map_det]; simp [p, P]
  have hdP_eq : (matrixPolyOfCoeff (fun k ↦ Matrix.of fun a b ↦
      fderiv 𝕜 (fun t ↦ P_c k t a b) s v)).map (Polynomial.eval z) =
      ∑ k : Fin m, z ^ (k : ℕ) • fderiv 𝕜 (P_c k) s v := by
    rw [map_eval_matrixPolyOfCoeff]
    refine Finset.sum_congr rfl fun k _ ↦ congrArg _ <| Matrix.ext fun a b ↦ ?_
    let L : Matrix ι ι 𝕜 →L[𝕜] 𝕜 := LinearMap.mkContinuous
      { toFun := fun M ↦ M a b, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      1 fun M ↦ by
        rw [one_mul]; have h := Matrix.linfty_opNorm_mulVec M (Pi.single b (1 : 𝕜))
        rw [show ‖(Pi.single b (1 : 𝕜) : ι → 𝕜)‖ = 1 by simp [Pi.norm_single], mul_one] at h
        exact (by simpa [Matrix.mulVec_single] using norm_le_pi_norm (M *ᵥ Pi.single b 1) a :
          ‖M a b‖ ≤ ‖M *ᵥ Pi.single b 1‖).trans h
    exact congrArg (fun T : E →L[𝕜] 𝕜 ↦ T v) (L.hasFDerivAt.comp s (hP_diff k).hasFDerivAt).fderiv
  ext i j
  have hrat := RingHom.eval_algebraMap_div_algebraMap (RingHom.id 𝕜) (a := z)
    (p := rationalRightMaurerCartanNum p_c P_c s v i j)
    (q := rationalRightMaurerCartanDenom p_c P_c s)
    (by simpa [Polynomial.eval₂_id, hden_ev] using mul_ne_zero hp_ne' hP_det')
  rw [Matrix.map_apply, rationalRightMaurerCartan, Matrix.of_apply,
    show RatFunc.eval (RingHom.id 𝕜) z _ = _ by simpa [Polynomial.eval₂_id] using hrat,
    eval_rationalRightMaurerCartanNum, hden_ev]
  simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.inv_def,
    Matrix.mul_adjugate, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
    hdP_eq, p, P, eval_polyOfCoeff, map_eval_matrixPolyOfCoeff]
  have hcomm (f : Fin d → 𝕜) :
      (∑ x : Fin d, f x * z ^ (x : ℕ)) = ∑ x : Fin d, z ^ (x : ℕ) * f x :=
    Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hp_ne'' : (∑ x : Fin d, z ^ (x : ℕ) * p_c x s) ≠ 0 := by rwa [← hcomm]
  rw [hcomm (fun x ↦ p_c x s), hcomm (fun x ↦ fderiv 𝕜 (p_c x) s v)]
  by_cases hij : i = j <;> simp only [hij, ↓reduceIte, mul_one, mul_zero, neg_zero, add_zero,
    sub_eq_add_neg, Ring.inverse_eq_inv'] <;> (field_simp [hp_ne'', hP_det']; exact rfl)

end RationalMaurerCartan

section Examples

/-- Concrete rank-one `q = 1/2` example: `B(z, s) = z² / (z² - s)`,
`A(z, s) = (z² - s) / (z² - 4s)`, and `Ω(z, s) = 1 / (z² - s)` satisfy the horizontal equation,
the Maurer–Cartan identity, and the continuous-time `q`-Lax equation. -/
theorem example_rankOne_half {z s : ℂ} (hz0 : z ≠ 0) (hz : z ^ 2 - s ≠ 0)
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

/-- Concrete noncommuting `2 × 2` zero-curvature check: for
`B(s, t) = (1 + s • E₁₂) * (1 + t • E₂₁)`, the right Maurer–Cartan components are
`Ωₛ = E₁₂` and `Ωₜ = !![s, -s²; 1, -s]`, and the Maurer–Cartan flatness equation gives
`∂ₛ Ωₜ - ∂ₜ Ωₛ = [Ωₛ, Ωₜ] = !![1, -2s; 0, -1]`. -/
theorem example_two_by_two_zeroCurvature (p : ℂ × ℂ) :
    let E₁₂ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 0, 0]
    let E₂₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
    let B (q : ℂ × ℂ) : Matrix (Fin 2) (Fin 2) ℂ := (1 + q.1 • E₁₂) * (1 + q.2 • E₂₁)
    rightMaurerCartan ℂ B p (1, 0) = E₁₂ ∧
      rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] ∧
      ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
        !![1, -2 * p.1; 0, -1] ∧
      fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (0, 1)) p (1, 0) -
        fderiv ℂ (fun q ↦ rightMaurerCartan ℂ B q (1, 0)) p (0, 1) =
        !![1, -2 * p.1; 0, -1] := by
  intro E₁₂ E₂₁ B
  have hE₁₂ : E₁₂ * E₁₂ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂]
  have hE₂₁ : E₂₁ * E₂₁ = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E₂₁]
  have h1 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.1 • E₁₂) :=
    contDiff_const.add (contDiff_fst.smul contDiff_const)
  have h2 : ContDiff ℂ 2 (fun q : ℂ × ℂ ↦ 1 + q.2 • E₂₁) :=
    contDiff_const.add (contDiff_snd.smul contDiff_const)
  have hω_formula (v : ℂ × ℂ) : rightMaurerCartan ℂ B p v =
      v.1 • E₁₂ + (1 + p.1 • E₁₂) * (v.2 • E₂₁) * (1 - p.1 • E₁₂) := by
    have ⟨_, hinv1, hmc1⟩ :=
      rightMaurerCartan_one_add_smul_const (φ := Prod.fst) (p := p) differentiableAt_fst hE₁₂ v
    have ⟨hu2, _, hmc2⟩ :=
      rightMaurerCartan_one_add_smul_const (φ := Prod.snd) (p := p) differentiableAt_snd hE₂₁ v
    rw [rightMaurerCartan_mul (h1.contDiffAt.differentiableAt two_ne_zero)
      (h2.contDiffAt.differentiableAt two_ne_zero) hu2, add_apply, ContinuousLinearMap.comp_apply,
      mulLeftRight_apply, hmc1, hmc2, hinv1, (hasFDerivAt_fst (𝕜 := ℂ) (E := ℂ) (F := ℂ)).fderiv,
      (hasFDerivAt_snd (𝕜 := ℂ) (E := ℂ) (F := ℂ)).fderiv]; simp
  have hωs : rightMaurerCartan ℂ B p (1, 0) = E₁₂ := by simp [hω_formula]
  have hωt : rightMaurerCartan ℂ B p (0, 1) = !![p.1, -p.1 ^ 2; 1, -p.1] := by
    rw [hω_formula]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂, E₂₁, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hcomm : ⁅rightMaurerCartan ℂ B p (1, 0), rightMaurerCartan ℂ B p (0, 1)⁆ =
      !![1, -2 * p.1; 0, -1] := by
    rw [hωs, hωt, Ring.lie_def]
    ext i j; fin_cases i <;> fin_cases j <;> simp [E₁₂]; ring
  have hu1 := (rightMaurerCartan_one_add_smul_const (φ := Prod.fst) (p := p)
    differentiableAt_fst hE₁₂ 0).1
  have hu2 := (rightMaurerCartan_one_add_smul_const (φ := Prod.snd) (p := p)
    differentiableAt_snd hE₂₁ 0).1
  exact ⟨hωs, hωt, hcomm,
    (fderiv_rightMaurerCartan_apply_sub_swap (h1.mul h2).contDiffAt (by simp) (hu1.mul hu2)
      (1, 0) (0, 1)).trans hcomm⟩

end Examples

end TauCeti

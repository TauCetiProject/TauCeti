/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.L2Form.Basic
public import TauCeti.Geometry.Manifold.Riemannian.WittenLaplacian

/-!
# Exponentially small iterated Witten Laplacians

Let `f` and `g` be smooth functions on an oriented Riemannian manifold and `Δ_t` the Witten
Laplacian of `f`. Conjugating by `e^{-t g}` gives an operator which is a quadratic polynomial in
`t`, since the Witten operators of `f` become those of `f - g` and `f + g`:

`Δ_t (e^{-t g} α) = e^{-t g} (L_{f - g, f + g, t} α)`, where `L` is the Laplacian of the pair
`(d + t d(f - g) ∧ ·, d^* + t ι_{grad (f + g)})`

(`TauCeti.wittenLaplacian_expSMulEquiv_neg`). On a compact manifold the `L²` norms of the iterates
of `L` on a fixed form grow at most polynomially in `t`. Hence, if `Δ_t (e^{-t g} β)` vanishes at
every point where `g < c`, then for every `i ≥ 1` the `L²` norm of `Δ_tⁱ (e^{-t g} β)` is
`O((1 + t²)ⁱ e^{-c t})` for `t ≥ 0`
(`TauCeti.exists_norm_toL2Form_wittenLaplacian_pow_expSMulEquiv_neg_le`).

This is how the cut-off Gaussian ground state at a critical point of a Morse function, with `g` half
the squared distance to it and `β` equal to a constant form near it, is seen to be a quasimode of
`Δ_t` with an exponentially small error, together with its iterated Witten Laplacians.

## Main results

* `TauCeti.wittenLaplacian_expSMulEquiv_neg`: conjugation of the Witten Laplacian by `e^{-t g}`.
* `TauCeti.exists_norm_toL2Form_wittenLaplacian_pow_expSMulEquiv_neg_le`: the exponential bound.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du complexe
  de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340.
-/

public section

noncomputable section

open Bundle MeasureTheory Set
open scoped Manifold ContDiff

namespace TauCeti

/-- The iterates of a quadratic pencil of endomorphisms, applied to a fixed vector, grow at most
polynomially in the parameter, for every seminorm. -/
private theorem exists_seminorm_pow_add_smul_add_smul_le {W : Type*} [AddCommGroup W] [Module ℝ W]
    (q : Seminorm ℝ W) (P₀ P₁ P₂ : Module.End ℝ W) (i : ℕ) (w : W) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, q (((P₀ + t • P₁ + t ^ 2 • P₂) ^ i) w) ≤ C * (1 + t ^ 2) ^ i := by
  induction i generalizing w with
  | zero => exact ⟨q w, apply_nonneg q w, fun t ↦ by simp⟩
  | succ i ih =>
    obtain ⟨C₀, h₀, hC₀⟩ := ih (P₀ w)
    obtain ⟨C₁, h₁, hC₁⟩ := ih (P₁ w)
    obtain ⟨C₂, h₂, hC₂⟩ := ih (P₂ w)
    refine ⟨C₀ + C₁ + C₂, by positivity, fun t ↦ ?_⟩
    have ht : |t| ≤ 1 + t ^ 2 := by nlinarith [sq_abs t, sq_nonneg (|t| - 1), abs_nonneg t]
    have hle : (1 : ℝ) ≤ 1 + t ^ 2 := by linarith [sq_nonneg t]
    have hle' : t ^ 2 ≤ 1 + t ^ 2 := by linarith
    rw [pow_succ, mul_apply_eq_comp]
    generalize hP : (P₀ + t • P₁ + t ^ 2 • P₂) ^ i = P at hC₀ hC₁ hC₂ ⊢
    simp only [LinearMap.add_apply, LinearMap.smul_apply, map_add, map_smul]
    refine (map_add_le_add q _ _).trans ((add_le_add_left (map_add_le_add q _ _) _).trans ?_)
    rw [map_smul_eq_mul, map_smul_eq_mul, Real.norm_eq_abs, Real.norm_of_nonneg (sq_nonneg t)]
    have e₀ := hC₀ t
    have e₁ := hC₁ t
    have e₂ := hC₂ t
    rw [hP] at e₀ e₁ e₂
    calc q (P (P₀ w)) + |t| * q (P (P₁ w)) + t ^ 2 * q (P (P₂ w))
        ≤ (1 + t ^ 2) * (C₀ * (1 + t ^ 2) ^ i) + (1 + t ^ 2) * (C₁ * (1 + t ^ 2) ^ i) +
            (1 + t ^ 2) * (C₂ * (1 + t ^ 2) ^ i) := by
          gcongr
          exact e₀.trans (le_mul_of_one_le_left (by positivity) hle)
      _ = _ := by ring

section Conjugation

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {k : ℕ}

/-- Multiplications by `e^{t f}` and `e^{-t g}` compose to multiplication by `e^{t (f - g)}`. -/
private theorem expSMulEquiv_expSMulEquiv_neg (f g h : C^∞⟮I, M; ℝ⟯) (t : ℝ)
    (hfg : ∀ x, h x = f x - g x) (α : SmoothForm I M ℝ k) :
    expSMulEquiv k f t (expSMulEquiv k g (-t) α) = expSMulEquiv k h t α := by
  refine Subtype.ext (funext fun x ↦ ?_)
  simp only [coe_expSMulEquiv, smul_smul, ← Real.exp_add, hfg]
  congr 2
  ring

variable (f g : C^∞⟮I, M; ℝ⟯) (t : ℝ)

/-- Conjugation by `e^{-t g}` turns the Witten differential of `f` into that of `f - g`. -/
theorem wittenExtDerivₗ_expSMulEquiv_neg (α : SmoothForm I M ℝ k) :
    wittenExtDerivₗ f t k (expSMulEquiv k g (-t) α) =
      expSMulEquiv (k + 1) g (-t) (wittenExtDerivₗ (f - g) t k α) := by
  refine (expSMulEquiv (k + 1) f t).injective ?_
  rw [expSMulEquiv_wittenExtDerivₗ, expSMulEquiv_expSMulEquiv_neg f g (f - g) t (fun _ ↦ rfl),
    expSMulEquiv_expSMulEquiv_neg f g (f - g) t (fun _ ↦ rfl), expSMulEquiv_wittenExtDerivₗ]

variable [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {m l : ℕ} (o : Manifold.Orientation I M (Fin m))

/-- Conjugation by `e^{-t g}` turns the Witten codifferential of `f` into that of `f + g`. -/
theorem wittenCodifferential_expSMulEquiv_neg (hkl : k + 1 + l = m) (β : SmoothForm I M ℝ (k + 1)) :
    wittenCodifferential o f t hkl (expSMulEquiv (k + 1) g (-t) β) =
      expSMulEquiv k g (-t) (wittenCodifferential o (f + g) t hkl β) := by
  have h (j : ℕ) (γ : SmoothForm I M ℝ j) :
      expSMulEquiv j f (-t) (expSMulEquiv j g (-t) γ) = expSMulEquiv j (f + g) (-t) γ := by
    refine Subtype.ext (funext fun x ↦ ?_)
    simp only [coe_expSMulEquiv, smul_smul, ← Real.exp_add, ContMDiffMap.coe_add, Pi.add_apply]
    congr 2
    ring
  refine (expSMulEquiv k f (-t)).injective ?_
  rw [expSMulEquiv_neg_wittenCodifferential, h, h, expSMulEquiv_neg_wittenCodifferential]

/-- **Conjugation of the Witten Laplacian by `e^{-t g}`**: the result is the Laplacian of the Witten
differential of `f - g` and the Witten codifferential of `f + g`. -/
theorem wittenLaplacian_expSMulEquiv_neg (hkl : k + l = m) (α : SmoothForm I M ℝ k) :
    wittenLaplacian o f t hkl (expSMulEquiv k g (-t) α) =
      expSMulEquiv k g (-t) (SmoothForm.laplacian (wittenExtDerivₗ (f - g) t)
        (fun hkl ↦ wittenCodifferential o (f + g) t hkl) hkl α) := by
  rcases k with _ | k <;> rcases l with _ | l
  · simp
  · have hkl' : 0 + 1 + l = m := by omega
    rw [wittenLaplacian_zero_add_one o f t hkl hkl', SmoothForm.laplacian_zero_add_one _ _ hkl hkl',
      wittenExtDerivₗ_expSMulEquiv_neg, wittenCodifferential_expSMulEquiv_neg]
  · rw [wittenLaplacian_add_one_zero, SmoothForm.laplacian_add_one_zero,
      wittenCodifferential_expSMulEquiv_neg, wittenExtDerivₗ_expSMulEquiv_neg]
  · have hkl' : k + 1 + 1 + l = m := by omega
    rw [wittenLaplacian_add_one_add_one o f t hkl hkl',
      SmoothForm.laplacian_add_one_add_one _ _ hkl hkl', wittenExtDerivₗ_expSMulEquiv_neg,
      wittenCodifferential_expSMulEquiv_neg, wittenCodifferential_expSMulEquiv_neg,
      wittenExtDerivₗ_expSMulEquiv_neg, map_add]

/-- The iterated Witten Laplacians of `e^{-t g} α` are `e^{-t g}` times the iterates of a quadratic
pencil which does not depend on `α`. -/
private theorem exists_wittenLaplacian_pow_expSMulEquiv_neg_eq (hkl : k + l = m) :
    ∃ P₀ P₁ P₂ : Module.End ℝ (SmoothForm I M ℝ k), ∀ (t : ℝ) (i : ℕ) (α : SmoothForm I M ℝ k),
      (wittenLaplacian o f t hkl ^ i) (expSMulEquiv k g (-t) α) =
        expSMulEquiv k g (-t) (((P₀ + t • P₁ + t ^ 2 • P₂) ^ i) α) := by
  refine ⟨SmoothForm.laplacian (mextDerivₗ I) (fun hkl ↦ SmoothForm.codifferential o hkl) hkl,
    SmoothForm.laplacian (mextDerivₗ I) (fun {k _} _ ↦ SmoothForm.gradInteriorₗ (f + g) k) hkl +
      SmoothForm.laplacian (SmoothForm.extDerivWedgeₗ (f - g))
        (fun hkl ↦ SmoothForm.codifferential o hkl) hkl,
    SmoothForm.laplacian (SmoothForm.extDerivWedgeₗ (f - g))
      (fun {k _} _ ↦ SmoothForm.gradInteriorₗ (f + g) k) hkl, fun t i α ↦ ?_⟩
  induction i with
  | zero => simp
  | succ i ih =>
    have hD : wittenExtDerivₗ (I := I) (f - g) t =
        fun k ↦ mextDerivₗ I k + t • SmoothForm.extDerivWedgeₗ (f - g) k :=
      funext (wittenExtDerivₗ_eq_add_smul (f - g) t)
    rw [pow_succ' _ i, mul_apply_eq_comp, ih, wittenLaplacian_expSMulEquiv_neg, pow_succ' _ i,
      mul_apply_eq_comp]
    simp only [hD, wittenCodifferential_eq_add_smul_gradInteriorₗ, SmoothForm.laplacian_add_smul]

end Conjugation

section Decay

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M] [SecondCountableTopology M] [CompactSpace M]
  {m k l : ℕ}

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

open compactlySupportedForms

/-- If `e^{-t g} η` vanishes at every point where `g < c`, then its `L²` norm is at most `e^{-c t}`
times that of `η`, for `t ≥ 0`. -/
private theorem norm_toL2Form_expSMulEquiv_neg_le (g : C^∞⟮I, M; ℝ⟯) {c t : ℝ} (ht : 0 ≤ t)
    {η : SmoothForm I M ℝ k} (h : ∀ x, g x < c → (expSMulEquiv k g (-t) η).val x = 0) :
    ‖toL2Form I M k (ofCompactSpace I M k (expSMulEquiv k g (-t) η))‖ ≤
      Real.exp (-c * t) * ‖toL2Form I M k (ofCompactSpace I M k η)‖ := by
  rw [norm_toL2Form, norm_toL2Form, ← ENNReal.toReal_ofReal (Real.exp_pos (-c * t)).le,
    ← ENNReal.toReal_mul]
  have hmeas := (ContMDiffSection.memLp_norm_of_mem_compactlySupported (p := 2)
    (μ := riemannianVolume I M) (toContinuousSection I M k
      (ofCompactSpace I M k (expSMulEquiv k g (-t) η))).property).aestronglyMeasurable
  simp only [toContinuousSection_apply] at hmeas
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (eLpNorm_toWithFiberMetric_ne_top _)) (eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas
      (.of_forall fun x ↦ ?_) 2)
  rw [norm_norm, norm_norm, coe_ofCompactSpace, coe_ofCompactSpace]
  rcases lt_or_ge (g x) c with hx | hx
  · rw [h x hx, map_zero, norm_zero]
    positivity
  · rw [coe_expSMulEquiv]
    dsimp only
    rw [map_smul, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (by nlinarith)) (norm_nonneg _)

/-- **Exponentially small iterated Witten Laplacians.** On a compact oriented Riemannian manifold,
let `Δ_t` be the Witten Laplacian of `f`, `g` a smooth function and `β` a smooth `k`-form. If, for
all `t ≥ 0`, the form `Δ_t (e^{-t g} β)` vanishes at every point where `g < c`, then for every `i`
the `L²` norm of `Δ_tⁱ⁺¹ (e^{-t g} β)` is at most a constant times `(1 + t²)ⁱ⁺¹ e^{-c t}` for
`t ≥ 0`. -/
theorem exists_norm_toL2Form_wittenLaplacian_pow_expSMulEquiv_neg_le
    (o : Manifold.Orientation I M (Fin m)) (f g : C^∞⟮I, M; ℝ⟯) (hkl : k + l = m) {c : ℝ}
    {β : SmoothForm I M ℝ k}
    (h : ∀ t, 0 ≤ t → ∀ x, g x < c →
      (wittenLaplacian o f t hkl (expSMulEquiv k g (-t) β)).val x = 0) (i : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, 0 ≤ t →
      ‖toL2Form I M k (ofCompactSpace I M k
        ((wittenLaplacian o f t hkl ^ (i + 1)) (expSMulEquiv k g (-t) β)))‖ ≤
      C * (1 + t ^ 2) ^ (i + 1) * Real.exp (-c * t) := by
  obtain ⟨P₀, P₁, P₂, hP⟩ := exists_wittenLaplacian_pow_expSMulEquiv_neg_eq f g o hkl
  obtain ⟨C, hC, hCt⟩ := exists_seminorm_pow_add_smul_add_smul_le
    ((normSeminorm ℝ _).comp (toL2Form I M k ∘ₗ (ofCompactSpace I M k).toLinearMap)) P₀ P₁ P₂
    (i + 1) β
  refine ⟨C, hC, fun t ht ↦ ?_⟩
  -- Every iterate vanishes where `g < c`, an open set, as `Δ_t` is local.
  have hopen : IsOpen {x | g x < c} := isOpen_lt g.contMDiff.continuous continuous_const
  have hsupp : ∀ j : ℕ, _root_.tsupport (α := E [⋀^Fin k]→L[ℝ] ℝ)
      ((wittenLaplacian o f t hkl ^ (j + 1)) (expSMulEquiv k g (-t) β)).val ⊆
        {x | g x < c}ᶜ := by
    intro j
    induction j with
    | zero =>
      rw [zero_add, pow_one]
      exact closure_minimal (fun x hx hxc ↦ hx (h t ht x hxc)) hopen.isClosed_compl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp]
      exact (tsupport_wittenLaplacian_subset o f t hkl _).trans ih
  have hle := norm_toL2Form_expSMulEquiv_neg_le g ht (c := c)
    (η := ((P₀ + t • P₁ + t ^ 2 • P₂) ^ (i + 1)) β) fun x hx ↦ by
      rw [← hP]
      exact image_eq_zero_of_notMem_tsupport fun hx' ↦ hsupp i hx' hx
  rw [hP]
  refine hle.trans ?_
  rw [mul_comm]
  gcongr
  exact hCt t

end Decay

end TauCeti

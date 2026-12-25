/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.HadamardPerron.Cone
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Comp
import TauCeti.Analysis.Normed.Operator.MethodOfContinuity

/-!
# The action of a perturbed split linear map on slopes

A continuous linear map `σ : U → S` is the slope of the plane `{(u, σ u)}` in `U × S`. A continuous
linear map `T` of `U × S` sends this plane to the plane of another slope when the map
`u ↦ (T (u, σ u)).1` is invertible. The new slope is `TauCeti.HadamardPerron.slopeTransform T σ`.

This file studies this action when `T` is a perturbation of a split linear map `(x, y) ↦ (A x, B y)`
in the sense of `TauCeti.HadamardPerron.IsPerturbedSplit`, with rates `μ` and `λ` and perturbation
size `δ`. The derivative of a perturbed split map at a point of its box is such a linear map
(`TauCeti.HadamardPerron.IsPerturbedSplit.of_hasFDerivAt`), so this is the action of the derivatives
on the candidate tangent planes of the invariant graphs of the Hadamard–Perron theorem.

For a linear map, the increment bounds of `IsPerturbedSplit` on a box of one positive radius
imply those on every box. The results below assume them for every radius.

## Main results

Let `γ` be a bound for the norms of the slopes, with `μ - (1 + γ) δ > 0`, and let `U` be complete.

* `TauCeti.HadamardPerron.IsPerturbedSplit.isInvertible_fst_comp_iff`: the image of the plane of `σ`
  projects isomorphically to `U`, so that the slope transform of `σ` is its slope, if and only if
  `A` is surjective. Otherwise the slope transform of every such `σ` is zero by convention, and the
  estimates below hold trivially.
* `TauCeti.HadamardPerron.IsPerturbedSplit.norm_slopeTransform_le`: the slope transform preserves
  the slopes of norm at most `γ`, if `δ (1 + γ) ^ 2 ≤ γ (μ - λ)`. If this inequality is strict,
  the transformed slopes have norm less than `γ`
  (`TauCeti.HadamardPerron.IsPerturbedSplit.norm_slopeTransform_lt`).
* `TauCeti.HadamardPerron.IsPerturbedSplit.norm_slopeTransform_sub_le`: the slope transform
  multiplies distances by at most `(λ + δ (1 + γ)) / (μ - (1 + γ) δ)`, the factor of the graph
  transform.
* `TauCeti.HadamardPerron.eq_of_forall_slopeTransform_eq`: a sequence of slopes of norm at most `γ`
  which is carried into itself by a sequence of such linear maps is unique, if this factor is less
  than one.

## References

* V. Climenhaga and Ya. Pesin, *Hadamard–Perron theorems and effective hyperbolicity*,
  Theorem 11.1, *Ergodic Theory and Dynamical Systems*, 2016.
  [arXiv:1303.2375](https://arxiv.org/abs/1303.2375).
* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*,
  Theorem 6.2.8, Cambridge University Press, 1995.
-/

public section

open ContinuousLinearMap Filter Function Metric Set
open scoped NNReal Topology

namespace TauCeti.HadamardPerron

variable {U S : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup S]
  [NormedSpace ℝ S]

/-- The slope of the image under `T` of the plane `{(u, σ u)}` of slope `σ`: the composition of
`u ↦ (T (u, σ u)).2` with the inverse of `u ↦ (T (u, σ u)).1`. If the latter map is not invertible,
the value is zero, by the convention for `ContinuousLinearMap.inverse`. -/
noncomputable def slopeTransform (T : U × S →L[ℝ] U × S) (σ : U →L[ℝ] S) : U →L[ℝ] S :=
  (snd ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ) ∘L
    (fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ).inverse

theorem slopeTransform_def (T : U × S →L[ℝ] U × S) (σ : U →L[ℝ] S) :
    slopeTransform T σ = (snd ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ) ∘L
      (fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ).inverse := (rfl)

section Invertible

variable {T : U × S →L[ℝ] U × S} {σ : U →L[ℝ] S}

/-- The slope transform sends the first component of the image of `(u, σ u)` to the second one. -/
theorem slopeTransform_apply_fst
    (h : (fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ).IsInvertible) (u : U) :
    slopeTransform T σ (T (u, σ u)).1 = (T (u, σ u)).2 := by
  have hu : (fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ).inverse (T (u, σ u)).1 = u :=
    h.inverse_apply_eq.2 rfl
  rw [slopeTransform_def, ContinuousLinearMap.comp_apply, hu]
  simp

/-- The slope transform is the only linear map which sends the first component of the image of
`(u, σ u)` to the second one, for every `u`. -/
theorem eq_slopeTransform_iff
    (h : (fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ).IsInvertible) {τ : U →L[ℝ] S} :
    τ = slopeTransform T σ ↔ ∀ u, τ (T (u, σ u)).1 = (T (u, σ u)).2 := by
  refine ⟨fun hτ u ↦ hτ ▸ slopeTransform_apply_fst h u, fun hτ ↦ ContinuousLinearMap.ext fun v ↦ ?_⟩
  obtain ⟨e, he⟩ := h
  obtain ⟨u, rfl⟩ := e.surjective v
  have hu : e u = (T (u, σ u)).1 := congrArg (fun L : U →L[ℝ] U ↦ L u) he
  rw [hu, hτ, slopeTransform_apply_fst ⟨e, he⟩]

/-- The slope transform is continuous in the linear map and in the slope. -/
theorem continuousAt_slopeTransform [CompleteSpace U]
    (h : (fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ).IsInvertible) :
    ContinuousAt (fun p : (U × S →L[ℝ] U × S) × (U →L[ℝ] S) ↦ slopeTransform p.1 p.2) (T, σ) := by
  have hprod : Continuous fun p : (U × S →L[ℝ] U × S) × (U →L[ℝ] S) ↦
      p.1 ∘L (ContinuousLinearMap.id ℝ U).prod p.2 := by
    have heq (σ : U →L[ℝ] S) : (ContinuousLinearMap.id ℝ U).prod σ =
        inl ℝ U S + inr ℝ U S ∘L σ := by
      ext <;> simp
    simp only [heq]
    exact continuous_fst.clm_comp (continuous_const.add (continuous_const.clm_comp continuous_snd))
  have hfst : Continuous fun p : (U × S →L[ℝ] U × S) × (U →L[ℝ] S) ↦
      fst ℝ U S ∘L p.1 ∘L (ContinuousLinearMap.id ℝ U).prod p.2 := continuous_const.clm_comp hprod
  simp only [slopeTransform_def]
  exact (continuous_const.clm_comp hprod).continuousAt.clm_comp
    (ContinuousAt.comp (g := inverse) (h.contDiffAt_map_inverse (n := 0)).continuousAt
      hfst.continuousAt)

end Invertible

/-- A split linear map preserves the horizontal plane. -/
@[simp]
theorem slopeTransform_prodMap_zero (A : U →L[ℝ] U) (B : S →L[ℝ] S) :
    slopeTransform (A.prodMap B) 0 = 0 := by
  have h : snd ℝ U S ∘L A.prodMap B ∘L (ContinuousLinearMap.id ℝ U).prod 0 = 0 := by
    ext u
    simp
  rw [slopeTransform_def, h, zero_comp]

namespace IsPerturbedSplit

variable {A : U →L[ℝ] U} {B : S →L[ℝ] S} {μ lam : ℝ} {γ δ : ℝ≥0} {r : ℝ}

/-- If the increments of `p ∘ f - C` are bounded by `δ (‖Δx‖ + ‖Δy‖)` near `z`, so are the values
of its derivative. -/
private theorem norm_apply_sub_le_of_hasFDerivAt {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : U × S → U × S} {T : U × S →L[ℝ] U × S} {z : U × S}
    (hz : z ∈ ball 0 r) (hT : HasFDerivAt f T z) (p C : U × S →L[ℝ] G)
    (hp : ∀ z ∈ ball (0 : U × S) r, ∀ z' ∈ ball (0 : U × S) r,
      ‖(p (f z) - C z) - (p (f z') - C z')‖ ≤ δ * (‖z.1 - z'.1‖ + ‖z.2 - z'.2‖)) (w : U × S) :
    ‖p (T w) - C w‖ ≤ δ * (‖w.1‖ + ‖w.2‖) := by
  have hz₀ : z + (0 : ℝ) • w = z := by simp
  have hline : HasDerivAt (fun t : ℝ ↦ z + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add z
  have hf : HasDerivAt (fun t : ℝ ↦ f (z + t • w)) (T w) 0 :=
    HasFDerivAt.comp_hasDerivAt 0 (by rwa [hz₀]) hline
  have hg : HasDerivAt (fun t : ℝ ↦ p (f (z + t • w)) - C (z + t • w)) (p (T w) - C w) 0 :=
    (p.hasFDerivAt.comp_hasDerivAt 0 hf).sub (C.hasFDerivAt.comp_hasDerivAt 0 hline)
  refine hg.le_of_lip' (by positivity) ?_
  filter_upwards [hline.continuousAt.eventually_mem
    (isOpen_ball.mem_nhds (by rwa [hz₀] : z + (0 : ℝ) • w ∈ ball (0 : U × S) r))] with t ht
  refine (hp _ ht _ (by rwa [hz₀])).trans_eq ?_
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, zero_smul, add_zero,
    add_sub_cancel_left, norm_smul, sub_zero]
  ring

/-- The derivative of a perturbed split map at a point of its box is a perturbed split map with
the same constants, on the box of any radius. -/
theorem of_hasFDerivAt {f : U × S → U × S} (hf : IsPerturbedSplit A B μ lam δ r f) {z : U × S}
    (hz : z ∈ ball 0 r) {T : U × S →L[ℝ] U × S} (hT : HasFDerivAt f T z) (ρ : ℝ) :
    IsPerturbedSplit A B μ lam δ ρ T where
  map_zero := T.map_zero
  le_norm_apply := hf.le_norm_apply
  opNorm_le := hf.opNorm_le
  norm_fst_sub_le w _ w' _ := by
    have := norm_apply_sub_le_of_hasFDerivAt hz hT (fst ℝ U S) (A ∘L fst ℝ U S)
      hf.norm_fst_sub_le (w - w')
    rw [sub_sub_sub_comm]
    simpa using this
  norm_snd_sub_le w _ w' _ := by
    have := norm_apply_sub_le_of_hasFDerivAt hz hT (snd ℝ U S) (B ∘L snd ℝ U S)
      hf.norm_snd_sub_le (w - w')
    rw [sub_sub_sub_comm]
    simpa using this

variable {T : U × S →L[ℝ] U × S} {σ τ : U →L[ℝ] S}
  (hT : ∀ ρ, IsPerturbedSplit A B μ lam δ ρ T)

include hT

theorem norm_fst_apply_sub_le (w : U × S) : ‖(T w).1 - A w.1‖ ≤ δ * (‖w.1‖ + ‖w.2‖) := by
  have hw : w ∈ ball (0 : U × S) (‖w‖ + 1) := by simp
  simpa using (hT (‖w‖ + 1)).norm_fst_sub_le w hw 0 (mem_ball_self (by positivity))

theorem norm_snd_apply_sub_le (w : U × S) : ‖(T w).2 - B w.2‖ ≤ δ * (‖w.1‖ + ‖w.2‖) := by
  have hw : w ∈ ball (0 : U × S) (‖w‖ + 1) := by simp
  simpa using (hT (‖w‖ + 1)).norm_snd_sub_le w hw 0 (mem_ball_self (by positivity))

/-- On the plane of a slope of norm at most `γ`, the first component of `T` multiplies the norm of
the first component by at least `μ - (1 + γ) δ`. -/
theorem mul_norm_le_norm_fst_apply (hσ : ‖σ‖ ≤ γ) (u : U) :
    (μ - (1 + γ) * δ) * ‖u‖ ≤ ‖(T (u, σ u)).1‖ := by
  have h₁ := norm_fst_apply_sub_le hT (u, σ u)
  have h₂ := mul_le_mul_of_nonneg_left (σ.le_of_opNorm_le hσ u) δ.coe_nonneg
  have h₃ := norm_sub_norm_le (A u) (T (u, σ u)).1
  rw [norm_sub_rev] at h₃
  dsimp only at h₁
  linarith [(hT 0).le_norm_apply u]

/-- On the plane of a slope of norm at most `γ`, the norm of the second component of `T` is at most
`λ γ + δ (1 + γ)` times the norm of the first component of the argument. -/
theorem norm_snd_apply_le (hσ : ‖σ‖ ≤ γ) (u : U) :
    ‖(T (u, σ u)).2‖ ≤ (lam * γ + δ * (1 + γ)) * ‖u‖ := by
  have h₀ := σ.le_of_opNorm_le hσ u
  have h₁ := norm_snd_apply_sub_le hT (u, σ u)
  have h₂ := mul_le_mul_of_nonneg_left h₀ δ.coe_nonneg
  have h₃ := (B.le_of_opNorm_le (hT 0).opNorm_le (σ u)).trans
    (mul_le_mul_of_nonneg_left h₀ (hT 0).rate_nonneg)
  have h₄ := norm_sub_norm_le (T (u, σ u)).2 (B (σ u))
  dsimp only at h₁
  linarith

/-- Let `τ` be a slope of norm at most `γ`. Then `T` sends a vertical vector `(0, y)` to a vector
whose distance to the plane of `τ`, measured along `S`, is at most `(λ + δ (1 + γ)) ‖y‖`. -/
theorem norm_snd_sub_apply_fst_le (hτ : ‖τ‖ ≤ γ) (y : S) :
    ‖(T (0, y)).2 - τ (T (0, y)).1‖ ≤ (lam + δ * (1 + γ)) * ‖y‖ := by
  have h₁ : ‖(T (0, y)).1‖ ≤ δ * ‖y‖ := by simpa using norm_fst_apply_sub_le hT (0, y)
  have h₂ : ‖(T (0, y)).2 - B y‖ ≤ δ * ‖y‖ := by simpa using norm_snd_apply_sub_le hT (0, y)
  have h₃ := (τ.le_of_opNorm_le hτ (T (0, y)).1).trans
    (mul_le_mul_of_nonneg_left h₁ γ.coe_nonneg)
  have h₄ := B.le_of_opNorm_le (hT 0).opNorm_le y
  have h₅ := norm_sub_norm_le (T (0, y)).2 (B y)
  linarith [norm_sub_le (T (0, y)).2 (τ (T (0, y)).1)]

variable [CompleteSpace U]

/-- Let `U` be complete. The image under `T` of the plane of a slope of norm at most `γ` projects
isomorphically to `U` if and only if `A` is surjective. -/
theorem isInvertible_fst_comp_iff (hexp : 0 < μ - (1 + γ) * δ) (hσ : ‖σ‖ ≤ γ) :
    (fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ).IsInvertible ↔ Surjective A := by
  set L : U →L[ℝ] U := fst ℝ U S ∘L T ∘L (ContinuousLinearMap.id ℝ U).prod σ
  have hL (u : U) : L u = (T (u, σ u)).1 := by simp [L]
  -- the method of continuity on the segment from `A` to `L`
  have hC : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u,
      ‖u‖ ≤ (μ - (1 + γ) * δ)⁻¹ * ‖AffineMap.lineMap A L t u‖ := by
    rintro t ⟨ht₀, ht₁⟩ u
    have h₁ := norm_fst_apply_sub_le hT (u, σ u)
    have h₂ := mul_le_mul_of_nonneg_left (σ.le_of_opNorm_le hσ u) δ.coe_nonneg
    have h₃ : ‖t • (L u - A u)‖ ≤ ‖L u - A u‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht₀]
      exact mul_le_of_le_one_left (norm_nonneg _) ht₁
    have h₄ : AffineMap.lineMap A L t u = A u + t • (L u - A u) := by
      simp only [AffineMap.lineMap_apply_module, add_apply, smul_apply]
      module
    rw [le_inv_mul_iff₀ hexp, h₄]
    rw [hL] at h₃ ⊢
    dsimp only at h₁
    linarith [(hT 0).le_norm_apply u, norm_le_add_norm_add (A u) (t • ((T (u, σ u)).1 - A u))]
  refine ⟨fun h ↦ (surjective_iff_of_forall_norm_le_lineMap hC).2 h.surjective, fun hA ↦
    isInvertible_of_surjective_of_forall_norm_le
      ((surjective_iff_of_forall_norm_le_lineMap hC).1 hA) (C := (μ - (1 + γ) * δ)⁻¹) fun u ↦ ?_⟩
  simpa using hC 1 (right_mem_Icc.2 zero_le_one) u

/-- If `A` is not surjective, the slope transform of a slope of norm at most `γ` is zero, by the
convention for `ContinuousLinearMap.inverse`. -/
private theorem slopeTransform_eq_zero (hA : ¬ Surjective A) (hexp : 0 < μ - (1 + γ) * δ)
    (hσ : ‖σ‖ ≤ γ) : slopeTransform T σ = 0 := by
  rw [slopeTransform_def,
    inverse_of_not_isInvertible (mt (isInvertible_fst_comp_iff hT hexp hσ).1 hA), comp_zero]

section Transform

variable (hexp : 0 < μ - (1 + γ) * δ)

include hexp

private theorem norm_slopeTransform_le_div (hσ : ‖σ‖ ≤ γ) :
    ‖slopeTransform T σ‖ ≤ (lam * γ + δ * (1 + γ)) / (μ - (1 + γ) * δ) := by
  have hlam := (hT 0).rate_nonneg
  by_cases hA : Surjective A
  swap
  · rw [slopeTransform_eq_zero hT hA hexp hσ, norm_zero]
    exact div_nonneg (by positivity) hexp.le
  have hinv := (isInvertible_fst_comp_iff hT hexp hσ).2 hA
  refine opNorm_le_bound _ (div_nonneg (by positivity) hexp.le) fun v ↦ ?_
  obtain ⟨e, he⟩ := id hinv
  obtain ⟨u, rfl⟩ := e.surjective v
  have hu : e u = (T (u, σ u)).1 := congrArg (fun L : U →L[ℝ] U ↦ L u) he
  rw [hu, slopeTransform_apply_fst hinv, div_mul_eq_mul_div, le_div_iff₀ hexp]
  calc ‖(T (u, σ u)).2‖ * (μ - (1 + γ) * δ)
      ≤ (lam * γ + δ * (1 + γ)) * ‖u‖ * (μ - (1 + γ) * δ) :=
        mul_le_mul_of_nonneg_right (norm_snd_apply_le hT hσ u) hexp.le
    _ = (lam * γ + δ * (1 + γ)) * ((μ - (1 + γ) * δ) * ‖u‖) := by ring
    _ ≤ (lam * γ + δ * (1 + γ)) * ‖(T (u, σ u)).1‖ :=
        mul_le_mul_of_nonneg_left (mul_norm_le_norm_fst_apply hT hσ u) (by positivity)

/-- **Invariance of the slopes of norm at most `γ`.** This is the invariance of the unstable cone
`‖y‖ ≤ γ ‖x‖`. -/
theorem norm_slopeTransform_le (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hσ : ‖σ‖ ≤ γ) :
    ‖slopeTransform T σ‖ ≤ γ :=
  (norm_slopeTransform_le_div hT hexp hσ).trans ((div_le_iff₀ hexp).2 (by linarith))

/-- If the smallness condition for the invariance of the unstable cone is strict, the transforms of
the slopes of norm at most `γ` have norm less than `γ`. -/
theorem norm_slopeTransform_lt (hsmall : δ * (1 + γ) ^ 2 < γ * (μ - lam)) (hσ : ‖σ‖ ≤ γ) :
    ‖slopeTransform T σ‖ < γ :=
  (norm_slopeTransform_le_div hT hexp hσ).trans_lt ((div_lt_iff₀ hexp).2 (by linarith))

/-- **Lipschitz estimate for the slope transform**, with the factor of the graph transform. The
slope transform is a contraction when `λ + δ (1 + γ) < μ - (1 + γ) δ`. -/
theorem norm_slopeTransform_sub_le (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hσ : ‖σ‖ ≤ γ)
    (hτ : ‖τ‖ ≤ γ) : ‖slopeTransform T σ - slopeTransform T τ‖ ≤
      (lam + δ * (1 + γ)) / (μ - (1 + γ) * δ) * ‖σ - τ‖ := by
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := add_nonneg (hT 0).rate_nonneg (by positivity)
  by_cases hA : Surjective A
  swap
  · rw [slopeTransform_eq_zero hT hA hexp hσ, slopeTransform_eq_zero hT hA hexp hτ, sub_zero,
      norm_zero]
    exact mul_nonneg (div_nonneg hθ hexp.le) (norm_nonneg _)
  have hinv := (isInvertible_fst_comp_iff hT hexp hσ).2 hA
  refine opNorm_le_bound _ (mul_nonneg (div_nonneg hθ hexp.le) (norm_nonneg _)) fun v ↦ ?_
  obtain ⟨e, he⟩ := id hinv
  obtain ⟨u, rfl⟩ := e.surjective v
  have hu : e u = (T (u, σ u)).1 := congrArg (fun L : U →L[ℝ] U ↦ L u) he
  -- the point of the image plane of `σ` differs from one of the image plane of `τ` by a vertical
  -- vector
  have hsplit : T (u, σ u) = T (u, τ u) + T (0, (σ - τ) u) := by
    rw [← map_add]
    simp
  have hτu := slopeTransform_apply_fst ((isInvertible_fst_comp_iff hT hexp hτ).2 hA) u
  have hdiff : (slopeTransform T σ - slopeTransform T τ) (T (u, σ u)).1 =
      (T (0, (σ - τ) u)).2 - slopeTransform T τ (T (0, (σ - τ) u)).1 := by
    rw [sub_apply, slopeTransform_apply_fst hinv, hsplit, Prod.fst_add, Prod.snd_add, map_add, hτu]
    abel
  rw [hu, hdiff, mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hexp]
  calc _ ≤ (lam + δ * (1 + γ)) * (‖σ - τ‖ * ‖u‖) * (μ - (1 + γ) * δ) :=
        mul_le_mul_of_nonneg_right ((norm_snd_sub_apply_fst_le hT
          (norm_slopeTransform_le hT hexp hsmall hτ) _).trans
            (mul_le_mul_of_nonneg_left ((σ - τ).le_opNorm u) hθ)) hexp.le
    _ = (lam + δ * (1 + γ)) * (‖σ - τ‖ * ((μ - (1 + γ) * δ) * ‖u‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_norm_le_norm_fst_apply hT hσ u) (norm_nonneg _)) hθ

end Transform

end IsPerturbedSplit

/-- **Uniqueness of invariant slopes.** Let `T n`, for `n : ℤ`, be perturbed split linear maps with
uniform constants. If `λ + δ (1 + γ) < μ - (1 + γ) δ`, there is at most one sequence of slopes `σ n`
of norm at most `γ` such that `σ (n + 1)` is the transform of `σ n` under `T n` for every `n`. -/
theorem eq_of_forall_slopeTransform_eq [CompleteSpace U] {A : ℤ → U →L[ℝ] U} {B : ℤ → S →L[ℝ] S}
    {μ lam : ℝ} {γ δ : ℝ≥0} {T : ℤ → U × S →L[ℝ] U × S}
    (hT : ∀ n ρ, IsPerturbedSplit (A n) (B n) μ lam δ ρ (T n))
    (hsmall : δ * (1 + γ) ^ 2 ≤ γ * (μ - lam)) (hgap : lam + δ * (1 + γ) < μ - (1 + γ) * δ)
    {σ τ : ℤ → U →L[ℝ] S} (hσ : ∀ n, ‖σ n‖ ≤ γ) (hτ : ∀ n, ‖τ n‖ ≤ γ)
    (hσT : ∀ n, slopeTransform (T n) (σ n) = σ (n + 1))
    (hτT : ∀ n, slopeTransform (T n) (τ n) = τ (n + 1)) : σ = τ := by
  have hθ : 0 ≤ lam + δ * (1 + (γ : ℝ)) := add_nonneg (hT 0 0).rate_nonneg (by positivity)
  have hexp := hθ.trans_lt hgap
  have hpow (L : ℕ) : ∀ n, ‖σ n - τ n‖ ≤
      ((lam + δ * (1 + γ)) / (μ - (1 + γ) * δ)) ^ L * (2 * γ) := by
    induction L with
    | zero => exact fun n ↦ (norm_sub_le_of_le (hσ n) (hτ n)).trans_eq (by ring)
    | succ L ih =>
      intro n
      obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by ring⟩
      rw [← hσT, ← hτT, pow_succ', mul_assoc]
      exact (IsPerturbedSplit.norm_slopeTransform_sub_le (hT m) hexp hsmall (hσ m)
        (hτ m)).trans (mul_le_mul_of_nonneg_left (ih m) (div_nonneg hθ hexp.le))
  funext n
  refine sub_eq_zero.1 (norm_le_zero_iff.1 (ge_of_tendsto' (x := atTop) ?_ fun L ↦ hpow L n))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hθ hexp.le)
    ((div_lt_one hexp).2 hgap)).mul_const (2 * (γ : ℝ))

end TauCeti.HadamardPerron

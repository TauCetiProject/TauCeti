/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Topology.MetricSpace.Holder
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Topology.MetricSpace.Holder

/-!
# Iterated derivatives under a linear change of variables

For a continuous linear equivalence `e`, the iterated derivative of `f ∘ e` at `y` is the iterated
derivative of `f` at `e y` precomposed with `e` in every slot. Hence the norm of the `i`-th
derivative of `f ∘ e` at `y` is at most `‖e‖ ^ i` times that of `f` at `e y`, and the norm of the
`i`-th derivative of `f` at `e y` is at most `‖e⁻¹‖ ^ i` times that of `f ∘ e` at `y`. A Hölder
bound for the `i`-th derivative of `f ∘ e` transfers to one for the `i`-th derivative of `f`, at the
cost of the factor `‖e⁻¹‖ ^ (i + r)`; in the other direction, a Hölder bound for the `i`-th
derivative of `f` gives one for `z ↦ f (e (z - c))`, at the cost of `‖e‖ ^ (i + r)`
(`ContinuousLinearEquiv.holderOnWith_iteratedFDeriv_comp_sub`). The second Fréchet derivative of
`f ∘ e` at `y`, applied to `v` and `w`, is that of `f` at `e y` applied to `e v` and `e w`; when
`e` takes values in the scalar field, it is `e v * e w` times the second derivative of `f`. No
differentiability of `f` is needed.

In particular, for a rescaling `z ↦ f (a • z)` the `i`-th derivative at `x` is `a ^ i` times that
of `f` at `a • x`, again without any differentiability of `f`
(`TauCeti.iteratedFDeriv_comp_const_smul_apply`); for a dilation `z ↦ f (x + a • z)` about `x`
its norm is `‖a‖ ^ i` times that of the `i`-th derivative of `f` at `x + a • z`
(`TauCeti.norm_iteratedFDeriv_comp_add_const_smul`); for a reflection `z ↦ f (a - z)` the
`i`-th derivative at `x` is `(-1) ^ i` times that of `f` at `a - x`
(`TauCeti.iteratedFDeriv_comp_const_sub`). A Hölder bound on a set `t` for the `i`-th
derivative of `f` transfers to the rescaled map on any set that rescaling maps into `t`
(`HolderOnWith.iteratedFDeriv_comp_const_smul`).

A dilation `e z = δ z` multiplies distances by `δ` (`TauCeti.dist_dilation`), and for `δ > 0` it
pulls `closedBall x ρ` back to `closedBall (δ⁻¹ x) (ρ / δ)`
(`TauCeti.preimage_closedBall_dilation`). If `g` is `r`-Hölder on `t` with constant `C`, then
`y ↦ δ^k g (e y)` is `r`-Hölder with constant `C δ^{k+r}` on any set that `e` maps into `t`
(`HolderOnWith.pow_smul_comp_dilation`). For a dilation `e z = δ z` with `δ ≥ 0`, bounds on
`‖f‖`, `‖Df‖` and `‖D²f‖` and a Hölder bound for `D²f` on a set `t` give bounds
`N₀ + δ N₁ + δ² N₂` and a Hölder bound for `D²(f ∘ e)` on any set that `e` maps into `t`
(`HolderOnWith.norm_le_and_iteratedFDeriv_two_comp_dilation`), and a Hölder bound for an iterated
derivative of `f ∘ e` on `e ⁻¹' s` gives one for that of `f` on `s`, at the cost of `δ⁻ⁱ δ⁻ʳ`
(`HolderOnWith.iteratedFDeriv_of_comp_dilation`).
-/

public section

namespace ContinuousLinearEquiv

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]

/-- **Iterated derivatives under a linear change of variables.** For a continuous linear
equivalence `e`, the `i`-th derivative of `f ∘ e` at `x` is the `i`-th derivative of `f` at `e x`
precomposed with `e` in every slot. Unlike `ContinuousLinearMap.iteratedFDeriv_comp_right`, no
differentiability of `f` is needed. -/
theorem iteratedFDeriv_comp_right (e : G ≃L[𝕜] E) (f : E → F) (x : G) (i : ℕ) :
    iteratedFDeriv 𝕜 i (f ∘ e) x =
      (iteratedFDeriv 𝕜 i f (e x)).compContinuousLinearMap fun _ => (e : G →L[𝕜] E) :=
  (e : G →L[𝕜] E).iteratedFDeriv_comp_right_of_rightInverse (e.symm : E →L[𝕜] G)
    e.apply_symm_apply f x

/-- **Second derivatives under a linear change of variables.** For a continuous linear
equivalence `e`, the second derivative of `f ∘ e` at `z`, applied to `v` and `w`, is the second
derivative of `f` at `e z` applied to `e v` and `e w`. No differentiability of `f` is needed. -/
theorem fderiv_fderiv_comp_right_apply_apply (e : G ≃L[𝕜] E) (f : E → F) (z v w : G) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ e)) z v w = fderiv 𝕜 (fderiv 𝕜 f) (e z) (e v) (e w) := by
  have h := iteratedFDeriv_two_apply (𝕜 := 𝕜) (f ∘ e) z ![v, w]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h, e.iteratedFDeriv_comp_right, ContinuousMultilinearMap.compContinuousLinearMap_apply,
    iteratedFDeriv_two_apply]
  simp

/-- **Second derivatives along a one-dimensional linear change of variables.** For a continuous
linear equivalence `e` onto the scalar field and a function `f` of one variable, the second
derivative of `f ∘ e` at `z`, applied to `v` and `w`, is `e v * e w` times the second derivative
of `f` at `e z`. For instance, `e` may be the coordinate `PiLp.equivOfUnique p 𝕜 fun _ : ι ↦ 𝕜` of
a one-dimensional `L^p` space such as `EuclideanSpace ℝ (Fin 1)`. No differentiability of `f` is
needed. -/
theorem fderiv_fderiv_comp_right_apply (e : G ≃L[𝕜] 𝕜) (f : 𝕜 → F) (z v w : G) :
    fderiv 𝕜 (fderiv 𝕜 (f ∘ e)) z v w = (e v * e w) • deriv (deriv f) (e z) := by
  have h := iteratedFDeriv_two_apply (𝕜 := 𝕜) (f ∘ e) z ![v, w]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h
  rw [← h, e.iteratedFDeriv_comp_right]
  simp [iteratedFDeriv_apply_eq_iteratedDeriv_mul_prod, iteratedDeriv_succ, Fin.prod_univ_two]

/-- Under a linear change of variables `e`, the `i`-th derivative of `f ∘ e` at `y` is bounded by
`‖e‖ ^ i` times the `i`-th derivative of `f` at `e y`. -/
theorem norm_iteratedFDeriv_comp_right_le (e : G ≃L[𝕜] E) (f : E → F) (y : G) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (f ∘ e) y‖ ≤ ‖(e : G →L[𝕜] E)‖ ^ i * ‖iteratedFDeriv 𝕜 i f (e y)‖ := by
  rw [e.iteratedFDeriv_comp_right]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans_eq ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_comm]

/-- Under a linear change of variables `e`, the `i`-th derivative of `f` at `e y` is bounded by
`‖e⁻¹‖ ^ i` times the `i`-th derivative of `f ∘ e` at `y`. -/
theorem norm_iteratedFDeriv_le_pow_mul_norm_iteratedFDeriv_comp_right (e : G ≃L[𝕜] E)
    (f : E → F) (y : G) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i f (e y)‖ ≤
      ‖(e.symm : E →L[𝕜] G)‖ ^ i * ‖iteratedFDeriv 𝕜 i (f ∘ e) y‖ := by
  have hf : (f ∘ e) ∘ e.symm = f := by
    funext z
    simp
  simpa only [hf, symm_apply_apply] using e.symm.norm_iteratedFDeriv_comp_right_le (f ∘ e) (e y) i

open scoped NNReal in
/-- **Hölder continuity of iterated derivatives under a linear change of variables.** If the
`i`-th derivative of `f ∘ e` is `r`-Hölder with constant `C` on `e ⁻¹' s`, then the `i`-th
derivative of `f` is `r`-Hölder on `s` with constant `C ‖e⁻¹‖ ^ i ‖e⁻¹‖ ^ r`. -/
theorem holderOnWith_iteratedFDeriv_of_comp_right (e : G ≃L[𝕜] E) {f : E → F} {s : Set E}
    {C r : ℝ≥0} {i : ℕ} (h : HolderOnWith C r (iteratedFDeriv 𝕜 i (f ∘ e)) (e ⁻¹' s)) :
    HolderOnWith (C * ‖(e.symm : E →L[𝕜] G)‖₊ ^ i * ‖(e.symm : E →L[𝕜] G)‖₊ ^ (r : ℝ)) r
      (iteratedFDeriv 𝕜 i f) s := by
  -- `Dⁱf = L ∘ Dⁱ(f ∘ e) ∘ e⁻¹`, where `L` precomposes with `e⁻¹` in every slot.
  set L := ContinuousMultilinearMap.compContinuousLinearMapL (F := F)
    fun _ : Fin i => (e.symm : E →L[𝕜] G)
  have hf : iteratedFDeriv 𝕜 i f = L ∘ iteratedFDeriv 𝕜 i (f ∘ e) ∘ (e.symm : E →L[𝕜] G) := by
    funext x
    have hfe : (f ∘ e) ∘ e.symm = f := by
      funext z
      simp
    simpa [L, hfe] using e.symm.iteratedFDeriv_comp_right (f ∘ e) x i
  have hL : ‖L‖₊ ≤ ‖(e.symm : E →L[𝕜] G)‖₊ ^ i := by
    rw [← NNReal.coe_le_coe]
    push_cast
    simpa using ContinuousMultilinearMap.norm_compContinuousLinearMapL_le F
      fun _ : Fin i => (e.symm : E →L[𝕜] G)
  have hmaps : Set.MapsTo (e.symm : E →L[𝕜] G) s (e ⁻¹' s) := fun x hx => by simpa using hx
  have hcomp := L.lipschitzWith.holderWith.comp_holderOnWith
    (h.comp ((e.symm : E →L[𝕜] G).lipschitzWith.holderWith.holderOnWith s) hmaps)
  rw [mul_one, one_mul, NNReal.coe_one, NNReal.rpow_one] at hcomp
  rw [hf]
  refine hcomp.mono_const ?_
  calc ‖L‖₊ * (C * ‖(e.symm : E →L[𝕜] G)‖₊ ^ (r : ℝ))
      ≤ ‖(e.symm : E →L[𝕜] G)‖₊ ^ i * (C * ‖(e.symm : E →L[𝕜] G)‖₊ ^ (r : ℝ)) := by gcongr
    _ = _ := by ring

open scoped NNReal in
/-- **Hölder continuity of iterated derivatives under an affine change of variables.** If the
`i`-th derivative of `f` is `r`-Hölder with constant `C` on `s`, then the `i`-th derivative of
`z ↦ f (e (z - c))` is `r`-Hölder on `{z | e (z - c) ∈ s}`, with constant `C ‖e‖ ^ i ‖e‖ ^ r`. -/
theorem holderOnWith_iteratedFDeriv_comp_sub (e : G ≃L[𝕜] E) (c : G) {f : E → F} {s : Set E}
    {C r : ℝ≥0} {i : ℕ} (h : HolderOnWith C r (iteratedFDeriv 𝕜 i f) s) :
    HolderOnWith (C * ‖(e : G →L[𝕜] E)‖₊ ^ i * ‖(e : G →L[𝕜] E)‖₊ ^ (r : ℝ)) r
      (iteratedFDeriv 𝕜 i fun z ↦ f (e (z - c))) {z | e (z - c) ∈ s} := by
  -- Read through `e⁻¹`, the map is the translate `w ↦ f (w - e c)`.
  have hcomp : (fun z ↦ f (e (z - c))) ∘ e.symm = fun w ↦ f (w - e c) := by
    funext w
    simp [map_sub]
  have ht : HolderOnWith C r (iteratedFDeriv 𝕜 i ((fun z ↦ f (e (z - c))) ∘ e.symm))
      (e.symm ⁻¹' {z | e (z - c) ∈ s}) := by
    rw [hcomp]
    intro x hx y hy
    have hx' : x - e c ∈ s := by simpa [map_sub] using hx
    have hy' : y - e c ∈ s := by simpa [map_sub] using hy
    rw [iteratedFDeriv_comp_sub, iteratedFDeriv_comp_sub]
    simpa only [edist_sub_right] using h _ hx' _ hy'
  simpa using e.symm.holderOnWith_iteratedFDeriv_of_comp_right ht

end ContinuousLinearEquiv

section Rescaling

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

open scoped NNReal

namespace TauCeti

/-- **Iterated derivatives of a rescaling.** The `i`-th derivative of `z ↦ f (a • z)` at `x` is
`a ^ i` times the `i`-th derivative of `f` at `a • x`. Unlike Mathlib's
`iteratedFDeriv_comp_const_smul`, no differentiability of `f` is needed. -/
theorem iteratedFDeriv_comp_const_smul_apply (f : E → F) (a : 𝕜) (x : E) (i : ℕ) :
    iteratedFDeriv 𝕜 i (fun z ↦ f (a • z)) x = a ^ i • iteratedFDeriv 𝕜 i f (a • x) := by
  rcases eq_or_ne a 0 with rfl | ha
  · rcases eq_or_ne i 0 with rfl | hi
    · ext
      simp
    · simp only [zero_smul, zero_pow hi, iteratedFDeriv_const_of_ne hi, Pi.zero_apply]
  · have h := (ContinuousLinearEquiv.smulLeft (Units.mk0 a ha) : E ≃L[𝕜] E)
      |>.iteratedFDeriv_comp_right f x i
    ext v
    simpa [Function.comp_def, ContinuousMultilinearMap.map_smul_univ] using
      congrArg (fun L ↦ L v) h

/-- The norm of the `i`-th derivative of `z ↦ f (a • z)` at `x` is `‖a‖ ^ i` times that of the
`i`-th derivative of `f` at `a • x`. No differentiability of `f` is needed. -/
theorem norm_iteratedFDeriv_comp_const_smul (f : E → F) (a : 𝕜) (x : E) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (fun z ↦ f (a • z)) x‖ = ‖a‖ ^ i * ‖iteratedFDeriv 𝕜 i f (a • x)‖ := by
  rw [iteratedFDeriv_comp_const_smul_apply, norm_smul, norm_pow]

/-- The norm of the `i`-th derivative of the dilation `z ↦ f (x + a • z)` about `x` at `z` is
`‖a‖ ^ i` times that of the `i`-th derivative of `f` at `x + a • z`. No differentiability of `f`
is needed. -/
theorem norm_iteratedFDeriv_comp_add_const_smul (f : E → F) (x : E) (a : 𝕜) (z : E) (i : ℕ) :
    ‖iteratedFDeriv 𝕜 i (fun y ↦ f (x + a • y)) z‖ =
      ‖a‖ ^ i * ‖iteratedFDeriv 𝕜 i f (x + a • z)‖ := by
  rw [norm_iteratedFDeriv_comp_const_smul (fun y ↦ f (x + y)) a z i, iteratedFDeriv_comp_add_left]

/-- **Iterated derivatives of a reflection.** The `i`-th derivative of `z ↦ f (a - z)` at `x` is
`(-1) ^ i` times the `i`-th derivative of `f` at `a - x`. No differentiability of `f` is
needed. -/
theorem iteratedFDeriv_comp_const_sub (f : E → F) (a x : E) (i : ℕ) :
    iteratedFDeriv 𝕜 i (fun z ↦ f (a - z)) x = (-1 : 𝕜) ^ i • iteratedFDeriv 𝕜 i f (a - x) := by
  have h := iteratedFDeriv_comp_const_smul_apply (fun z ↦ f (a + z)) (-1 : 𝕜) x i
  simpa only [neg_one_smul, ← sub_eq_add_neg, iteratedFDeriv_comp_add_left] using h

end TauCeti

namespace HolderOnWith

/-- If the `i`-th derivative of `f` is `r`-Hölder with constant `C` on `t` and rescaling by `a`
maps `s` into `t`, then the `i`-th derivative of `z ↦ f (a • z)` is `r`-Hölder on `s` with
constant `‖a‖ ^ i C ‖a‖ ^ r`. No differentiability of `f` is needed. -/
theorem iteratedFDeriv_comp_const_smul {f : E → F} {i : ℕ} {C r : ℝ≥0}
    {s t : Set E} (hf : HolderOnWith C r (iteratedFDeriv 𝕜 i f) t) (a : 𝕜)
    (hst : Set.MapsTo (a • ·) s t) :
    HolderOnWith (‖a‖₊ ^ i * (C * ‖a‖₊ ^ (r : ℝ))) r
      (iteratedFDeriv 𝕜 i fun z ↦ f (a • z)) s := by
  have h := hf.comp_const_smul a hst
  refine HolderOnWith.of_dist_le fun x hx y hy ↦ ?_
  simp only [TauCeti.iteratedFDeriv_comp_const_smul_apply, dist_eq_norm, ← smul_sub, norm_smul,
    norm_pow]
  push_cast [mul_assoc]
  gcongr
  simpa [dist_eq_norm, mul_assoc] using h.dist_le hx hy

end HolderOnWith

end Rescaling

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

open scoped NNReal

namespace TauCeti

/-- **Distances under a dilation.** If `e z = δ z` with `δ ≥ 0`, then `e` multiplies distances
by `δ`. -/
theorem dist_dilation {e : E → E} {δ : ℝ≥0} (he : ∀ z, e z = (δ : ℝ) • z) (y z : E) :
    dist (e y) (e z) = δ * dist y z := by
  rw [he, he, dist_smul₀, Real.norm_of_nonneg δ.coe_nonneg]

/-- A dilation `e z = δ z` with `δ ≥ 0` is `δ`-Lipschitz. -/
theorem lipschitzWith_dilation {e : E → E} {δ : ℝ≥0} (he : ∀ z, e z = (δ : ℝ) • z) :
    LipschitzWith δ e :=
  LipschitzWith.of_dist_le_mul fun y z ↦ (dist_dilation he y z).le

/-- A dilation `e z = δ z` with `δ > 0` pulls `closedBall x ρ` back to
`closedBall (δ⁻¹ x) (ρ / δ)`. -/
theorem preimage_closedBall_dilation {e : E → E} {δ : ℝ≥0} (hδ : 0 < δ)
    (he : ∀ z, e z = (δ : ℝ) • z) (x : E) (ρ : ℝ) :
    e ⁻¹' Metric.closedBall x ρ = Metric.closedBall ((δ : ℝ)⁻¹ • x) (ρ / δ) := by
  have hδ' : (0 : ℝ) < δ := hδ
  have hx : e ((δ : ℝ)⁻¹ • x) = x := by rw [he, smul_inv_smul₀ hδ'.ne']
  ext y
  rw [Set.mem_preimage, Metric.mem_closedBall, Metric.mem_closedBall, le_div_iff₀ hδ', mul_comm,
    ← dist_dilation he, hx]

/-- A dilation `e z = δ z` with `δ > 0` pulls `ball x ρ` back to `ball (δ⁻¹ x) (ρ / δ)`. -/
theorem preimage_ball_dilation {e : E → E} {δ : ℝ≥0} (hδ : 0 < δ)
    (he : ∀ z, e z = (δ : ℝ) • z) (x : E) (ρ : ℝ) :
    e ⁻¹' Metric.ball x ρ = Metric.ball ((δ : ℝ)⁻¹ • x) (ρ / δ) := by
  have hδ' : (0 : ℝ) < δ := hδ
  have hx : e ((δ : ℝ)⁻¹ • x) = x := by rw [he, smul_inv_smul₀ hδ'.ne']
  ext y
  rw [Set.mem_preimage, Metric.mem_ball, Metric.mem_ball, lt_div_iff₀ hδ', mul_comm,
    ← dist_dilation he, hx]

end TauCeti

namespace HolderOnWith

/-- **Rescaled coefficients under a dilation.** Let `e z = δ z` with `δ ≥ 0` map `s` into `t`. If
`g` is `r`-Hölder on `t` with constant `C` and `C δ^{k+r} ≤ M`, then `y ↦ δ^k g (e y)` is
`r`-Hölder on `s` with constant `M`. -/
theorem pow_smul_comp_dilation {g : E → F} {e : E → E} {δ : ℝ≥0} (he : ∀ z, e z = (δ : ℝ) • z)
    {s t : Set E} (hst : Set.MapsTo e s t) {C r M : ℝ≥0} {k : ℕ} (hg : HolderOnWith C r g t)
    (hM : C * δ ^ ((k : ℝ) + r) ≤ M) :
    HolderOnWith M r (fun y ↦ (δ : ℝ) ^ k • g (e y)) s := by
  have h := (hg.comp ((TauCeti.lipschitzWith_dilation he).holderWith.holderOnWith s) hst).smul
    ((δ : ℝ) ^ k)
  rw [mul_one] at h
  refine h.mono_const (le_of_eq_of_le ?_ hM)
  rw [nnNorm_pow, NNReal.nnNorm_eq, NNReal.rpow_add_of_nonneg _ (Nat.cast_nonneg k) r.coe_nonneg,
    NNReal.rpow_natCast]
  ring

/-- **Bounds under a dilation.** Let `e z = δ z` with `δ ≥ 0` map `s` into `t`. If `‖f‖ ≤ N₀`,
`‖Df‖ ≤ N₁` and `‖D²f‖ ≤ N₂` on `t` and `D²f` is `r`-Hölder on `t` with constant `C`, then
`‖f ∘ e‖`, `‖D(f ∘ e)‖` and `‖D²(f ∘ e)‖` are at most `N₀ + δ N₁ + δ² N₂` on `s`, and
`D²(f ∘ e)` is `r`-Hölder on `s` with constant `δ² C δ^r`. No differentiability of `f` is
needed. -/
theorem norm_le_and_iteratedFDeriv_two_comp_dilation {f : E → F} {e : E → E} {δ : ℝ≥0}
    (he : ∀ z, e z = (δ : ℝ) • z) {s t : Set E} (hst : Set.MapsTo e s t) {N₀ N₁ N₂ C r : ℝ≥0}
    (hC : HolderOnWith C r (iteratedFDeriv ℝ 2 f) t) (hN₀ : ∀ x ∈ t, ‖f x‖ ≤ N₀)
    (hN₁ : ∀ x ∈ t, ‖fderiv ℝ f x‖ ≤ N₁) (hN₂ : ∀ x ∈ t, ‖iteratedFDeriv ℝ 2 f x‖ ≤ N₂) :
    (∀ z ∈ s, ‖(f ∘ e) z‖ ≤ (N₀ + δ * N₁ + δ ^ 2 * N₂ : ℝ≥0)) ∧
      (∀ z ∈ s, ‖fderiv ℝ (f ∘ e) z‖ ≤ (N₀ + δ * N₁ + δ ^ 2 * N₂ : ℝ≥0)) ∧
      (∀ z ∈ s, ‖iteratedFDeriv ℝ 2 (f ∘ e) z‖ ≤ (N₀ + δ * N₁ + δ ^ 2 * N₂ : ℝ≥0)) ∧
      HolderOnWith (δ ^ 2 * (C * δ ^ (r : ℝ))) r (iteratedFDeriv ℝ 2 (f ∘ e)) s := by
  have hfe : f ∘ e = fun z ↦ f ((δ : ℝ) • z) := funext fun z ↦ by simp [he]
  have hst' : Set.MapsTo ((δ : ℝ) • ·) s t := fun z hz ↦ by simpa [he] using hst hz
  have hδ : ‖(δ : ℝ)‖ = δ := Real.norm_of_nonneg δ.coe_nonneg
  have h₀ : (0 : ℝ) ≤ N₀ := N₀.coe_nonneg
  have h₁ : (0 : ℝ) ≤ δ * N₁ := by positivity
  have h₂ : (0 : ℝ) ≤ δ ^ 2 * N₂ := by positivity
  rw [hfe]
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_, ?_⟩
  · push_cast
    linarith [hN₀ _ (hst' hz)]
  · rw [← norm_iteratedFDeriv_one, TauCeti.norm_iteratedFDeriv_comp_const_smul, pow_one,
      norm_iteratedFDeriv_one, hδ]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (hN₁ _ (hst' hz)) δ.coe_nonneg]
  · rw [TauCeti.norm_iteratedFDeriv_comp_const_smul, hδ]
    push_cast
    linarith [mul_le_mul_of_nonneg_left (hN₂ _ (hst' hz)) (sq_nonneg (δ : ℝ))]
  · simpa only [NNReal.nnNorm_eq] using hC.iteratedFDeriv_comp_const_smul (δ : ℝ) hst'

/-- **Undoing a dilation.** Let `e z = δ z` with `δ > 0`. If the `i`-th derivative of `f ∘ e` is
`r`-Hölder with constant `C` on `e ⁻¹' s`, then the `i`-th derivative of `f` is `r`-Hölder on `s`
with constant `C δ⁻ⁱ δ⁻ʳ`. No differentiability of `f` is needed. -/
theorem iteratedFDeriv_of_comp_dilation {f : E → F} {e : E → E} {δ : ℝ≥0} (hδ : 0 < δ)
    (he : ∀ z, e z = (δ : ℝ) • z) {s : Set E} {C r : ℝ≥0} {i : ℕ}
    (h : HolderOnWith C r (iteratedFDeriv ℝ i (f ∘ e)) (e ⁻¹' s)) :
    HolderOnWith (C * δ⁻¹ ^ i * δ⁻¹ ^ (r : ℝ)) r (iteratedFDeriv ℝ i f) s := by
  have hδ' : (δ : ℝ) ≠ 0 := by exact_mod_cast hδ.ne'
  have hfe : (fun z ↦ (f ∘ e) ((δ : ℝ)⁻¹ • z)) = f :=
    funext fun z ↦ by simp [he, smul_inv_smul₀ hδ']
  have hmaps : Set.MapsTo ((δ : ℝ)⁻¹ • ·) s (e ⁻¹' s) := fun z hz ↦ by
    simpa [he, smul_inv_smul₀ hδ'] using hz
  have h' := h.iteratedFDeriv_comp_const_smul ((δ : ℝ)⁻¹) hmaps
  rw [hfe, ← NNReal.coe_inv, NNReal.nnNorm_eq] at h'
  exact h'.mono_const (le_of_eq (by ring))

end HolderOnWith

end Dilation

namespace LinearIsometryEquiv

/-- Linear isometries on either side preserve differences of iterated derivative fields,
without any differentiability assumption on the function. -/
theorem norm_iteratedFDeriv_sub_comp
    {𝕜 E E' F F' : Type*} [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup E'] [NormedSpace 𝕜 E']
    [NormedAddCommGroup F] [NormedSpace 𝕜 F] [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    (e : E' ≃ₗᵢ[𝕜] E) (t : F ≃ₗᵢ[𝕜] F') (f : E → F) (j : ℕ) (x y : E') :
    ‖iteratedFDeriv 𝕜 j (t ∘ f ∘ e) x - iteratedFDeriv 𝕜 j (t ∘ f ∘ e) y‖ =
      ‖iteratedFDeriv 𝕜 j f (e x) - iteratedFDeriv 𝕜 j f (e y)‖ := by
  have hr (z : E') : iteratedFDeriv 𝕜 j (f ∘ e) z =
      (iteratedFDeriv 𝕜 j f (e z)).compContinuousLinearMap fun _ => (e : E' →L[𝕜] E) := by
    simpa only [← iteratedFDerivWithin_univ, Set.preimage_univ, LinearIsometryEquiv.coe_coe] using
      e.toContinuousLinearEquiv.iteratedFDerivWithin_comp_right f uniqueDiffOn_univ
        (Set.mem_univ z) j
  have htjet (z : E') : iteratedFDeriv 𝕜 j (t ∘ f ∘ e) z =
      (t : F →L[𝕜] F').compContinuousMultilinearMap (iteratedFDeriv 𝕜 j (f ∘ e) z) := by
    simpa only [LinearIsometryEquiv.coe_coe, Function.comp_assoc] using
      t.toContinuousLinearEquiv.iteratedFDeriv_comp_left (f := f ∘ e) (x := z) (i := j)
  rw [htjet, htjet]
  have ht : (t : F →L[𝕜] F').compContinuousMultilinearMap
      (iteratedFDeriv 𝕜 j (f ∘ e) x) -
      (t : F →L[𝕜] F').compContinuousMultilinearMap (iteratedFDeriv 𝕜 j (f ∘ e) y) =
      (t : F →L[𝕜] F').compContinuousMultilinearMap
        (iteratedFDeriv 𝕜 j (f ∘ e) x - iteratedFDeriv 𝕜 j (f ∘ e) y) := by ext; simp
  rw [ht, ← t.toContinuousLinearMap_toLinearIsometry,
    t.toLinearIsometry.norm_compContinuousMultilinearMap, hr, hr]
  have he : (iteratedFDeriv 𝕜 j f (e x)).compContinuousLinearMap (fun _ => (e : E' →L[𝕜] E)) -
      (iteratedFDeriv 𝕜 j f (e y)).compContinuousLinearMap (fun _ => (e : E' →L[𝕜] E)) =
      (iteratedFDeriv 𝕜 j f (e x) - iteratedFDeriv 𝕜 j f (e y)).compContinuousLinearMap
        (fun _ => (e : E' →L[𝕜] E)) := by ext; simp
  rw [he, ContinuousMultilinearMap.norm_compContinuous_linearIsometryEquiv]


open scoped NNReal in
/-- Composing with linear isometries preserves a local Hölder bound on an actual derivative
field, including at points where the function need not be differentiable. -/
theorem holderOnWith_iteratedFDeriv_comp {E E' T Tu : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
    [NormedAddCommGroup T] [NormedSpace ℝ T] [NormedAddCommGroup Tu] [NormedSpace ℝ Tu]
    (e : E' ≃ₗᵢ[ℝ] E) (t : T ≃ₗᵢ[ℝ] Tu) (v : E → T)
    {C α : ℝ≥0} (j : ℕ) {S : Set E} (hv : HolderOnWith C α (iteratedFDeriv ℝ j v) S) :
    HolderOnWith C α (iteratedFDeriv ℝ j (t ∘ v ∘ e)) (e ⁻¹' S) := by
  rw [holderOnWith_iff_dist_le] at hv ⊢
  intro x hx y hy
  rw [dist_eq_norm, LinearIsometryEquiv.norm_iteratedFDeriv_sub_comp]
  have hxy := hv (e x) hx (e y) hy
  rw [e.dist_map] at hxy
  simpa only [dist_eq_norm] using hxy

end LinearIsometryEquiv

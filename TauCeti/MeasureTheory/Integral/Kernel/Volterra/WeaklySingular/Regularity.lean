/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Integral.Kernel.Volterra.WeaklySingular.Basic
import TauCeti.Analysis.Calculus.ContinuousMap.Convex
import TauCeti.Analysis.SpecialFunctions.Integrals.Basic
import TauCeti.Analysis.SpecialFunctions.Pow.IteratedDeriv
import TauCeti.MeasureTheory.Integral.IntervalIntegral.PowerBounds
import TauCeti.Topology.ContinuousOn.Extension

/-!
# Regularity of solutions of weakly singular Volterra equations

Let `α < 1`, let the operator-valued kernel `K` be of class `C^n` on the triangle
`{(t, s) | 0 ≤ s ≤ t ≤ T}`, let `g` be of class `C^n` on `[0, T]`, and let `y` be a continuous
solution of

`y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds`, `t ∈ [0, T]`.

For `0 < α < 1` the solution is in general not differentiable at `0`, where it behaves like
`t^(1 - α)`, however smooth `K` and `g` are. This is the only obstruction: the solution has the form
`y(t) = Φ(t, t^(1 - α))` with a function `Φ` of class `C^n` on `[0, T] × ℝ`. In particular `y` is
`C^n` on `(0, T]`, and for `0 ≤ α < 1` its derivative of order `j`, `1 ≤ j ≤ n`, is at most a
constant times `t^(1 - α - j)`.

The proof is by dilation. For `λ ∈ [0, T]` the function `u_λ(x) = y(λ x)` on `[0, 1]` satisfies

`u_λ(x) = g(λ x) + λ^(1 - α) ∫₀ˣ (x - r)^(-α) K(λ x, λ r) u_λ(r) dr`,

that is `(1 - λ^(1 - α) V_λ) u_λ = g(λ ·)` in the space of the continuous functions on `[0, 1]`. The
operator `V_λ` and the function `g(λ ·)` are `C^n` functions of `λ` in the operator norm and the
uniform norm, and `1 - ρ V_λ` is invertible for every real `ρ`, by the unique solvability of the
equation. Since inversion is smooth, `(1 - ρ V_λ)⁻¹ g(λ ·)` is a `C^n` function of `(λ, ρ)`, and
`Φ(λ, ρ)` is its value at `1`.

## Main results

* `TauCeti.exists_contDiffOn_prod_of_volterra_weaklySingular`: the solution is
  `y(t) = Φ(t, t^(1 - α))`, with `Φ` of class `C^n` on `[0, T] × ℝ`.
* `TauCeti.contDiffOn_Ioc_of_volterra_weaklySingular`: the solution is `C^n` on `(0, T]`.
* `TauCeti.exists_norm_iteratedDerivWithin_le_of_volterra_weaklySingular`: for `0 ≤ α < 1` and
  `1 ≤ j ≤ n`, the derivative of order `j` on `(0, T]` is `O(t^(1 - α - j))`.

## References

* H. Brunner, *Collocation Methods for Volterra Integral and Related Functional Differential
  Equations*, Cambridge University Press, 2004, Chapter 6.
-/

public section

open ContinuousMap MeasureTheory Set
open scoped ContDiff

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T α : ℝ}

/-! ### The integral operator on continuous functions on `[0, 1]` -/

/-- A continuous map on the triangle `0 ≤ s ≤ t ≤ 1`, as a function of `t` and `s`, extended by
zero. -/
private noncomputable def triangleExtend {F : Type*} [NormedAddCommGroup F]
    (v : C(volterraTriangle 1, F)) (t s : ℝ) : F :=
  Function.extend Subtype.val v 0 (t, s)

private theorem triangleExtend_apply {F : Type*} [NormedAddCommGroup F]
    (v : C(volterraTriangle 1, F)) {t s : ℝ} (h : (t, s) ∈ volterraTriangle 1) :
    triangleExtend v t s = v ⟨(t, s), h⟩ :=
  Subtype.val_injective.extend_apply v 0 ⟨(t, s), h⟩

private theorem continuousOn_triangleExtend {F : Type*} [NormedAddCommGroup F]
    (v : C(volterraTriangle 1, F)) :
    ContinuousOn (Function.uncurry (triangleExtend v)) (volterraTriangle 1) :=
  v.continuous.continuousOn_extend_subtypeVal 0

private theorem mem_triangle_of_mem_uIcc {t s : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hs : s ∈ uIcc 0 t) :
    (t, s) ∈ volterraTriangle 1 := by
  rw [uIcc_of_le ht.1] at hs
  exact mem_volterraTriangle.2 ⟨hs.1, hs.2, ht.2⟩

private theorem intervalIntegrable_triangleExtend (hα : α < 1) (v : C(volterraTriangle 1, E))
    (t : ℝ) : IntervalIntegrable (fun s ↦ (t - s) ^ (-α) • triangleExtend v t s) volume 0 t := by
  by_cases ht : t ∈ Icc (0 : ℝ) 1
  swap
  · -- For `t` outside `[0, 1]` the integrand vanishes.
    have h (s : ℝ) : triangleExtend v t s = 0 :=
      Function.extend_apply' _ _ _ fun ⟨p, hp⟩ ↦ ht <| by
        obtain ⟨h0, hs, h1⟩ := mem_volterraTriangle.1 p.property
        rw [hp] at h0 hs h1
        exact ⟨h0.trans hs, h1⟩
    simp only [h, smul_zero]
    exact intervalIntegrable_const
  exact (intervalIntegrable_sub_rpow (by linarith) 0 t).smul_continuousOn <|
    (continuousOn_triangleExtend v).comp (f := fun s ↦ (t, s)) (by fun_prop)
      fun _ hs ↦ mem_triangle_of_mem_uIcc ht hs

/-- The integral `t ↦ ∫₀ᵗ (t - s)^(-α) v(t, s) ds` of a continuous function on the triangle. -/
private noncomputable def triangleIntegralFun (hα : α < 1) (v : C(volterraTriangle 1, E)) :
    C(Icc (0 : ℝ) 1, E) :=
  ⟨fun t ↦ ∫ s in 0..(t : ℝ), ((t : ℝ) - s) ^ (-α) • triangleExtend v t s,
    (continuousOn_integral_sub_rpow_smul hα (continuousOn_triangleExtend v)).domRestrict⟩

private theorem triangleIntegralFun_apply (hα : α < 1) (v : C(volterraTriangle 1, E))
    (t : Icc (0 : ℝ) 1) : triangleIntegralFun hα v t =
      ∫ s in 0..(t : ℝ), ((t : ℝ) - s) ^ (-α) • triangleExtend v t s :=
  rfl

private theorem triangleIntegralFun_add (hα : α < 1) (v w : C(volterraTriangle 1, E)) :
    triangleIntegralFun hα (v + w) = triangleIntegralFun hα v + triangleIntegralFun hα w := by
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [add_apply, triangleIntegralFun_apply]
  rw [← intervalIntegral.integral_add (intervalIntegrable_triangleExtend hα v t)
    (intervalIntegrable_triangleExtend hα w t)]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  simp only [triangleExtend_apply _ (mem_triangle_of_mem_uIcc t.property hs), add_apply, smul_add]

private theorem triangleIntegralFun_smul (hα : α < 1) (c : ℝ) (v : C(volterraTriangle 1, E)) :
    triangleIntegralFun hα (c • v) = c • triangleIntegralFun hα v := by
  refine ContinuousMap.ext fun t ↦ ?_
  simp only [smul_apply, triangleIntegralFun_apply]
  rw [← intervalIntegral.integral_smul]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  simp only [triangleExtend_apply _ (mem_triangle_of_mem_uIcc t.property hs), smul_apply,
    smul_comm c]

private theorem norm_triangleIntegralFun_le (hα : α < 1) (v : C(volterraTriangle 1, E)) :
    ‖triangleIntegralFun hα v‖ ≤ 1 / (1 - α) * ‖v‖ := by
  have hα' : 0 < 1 - α := by linarith
  refine (norm_le _ (by positivity)).2 fun t ↦ ?_
  have ht := t.property
  refine (TauCeti.intervalIntegral.norm_integral_le_of_norm_le_mul_sub_rpow_left (K := ‖v‖)
    (u := -α) (by linarith) ht.1 ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
    have h := Real.rpow_nonneg (sub_nonneg.2 hs.2) (-α)
    rw [norm_smul, Real.norm_of_nonneg h, mul_comm, triangleExtend_apply v
      (mem_volterraTriangle.2 ⟨hs.1.le, hs.2, ht.2⟩)]
    exact mul_le_mul_of_nonneg_right (v.norm_coe_le_norm _) h
  · rw [sub_zero, neg_add_eq_sub, mul_comm]
    gcongr
    exact Real.rpow_le_one ht.1 ht.2 hα'.le

/-- The operator `v ↦ ∫₀ᵗ (t - s)^(-α) v(t, s) ds` from the continuous functions on the triangle to
the continuous functions on `[0, 1]`. -/
private noncomputable def triangleIntegral (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hα : α < 1) : C(volterraTriangle 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  LinearMap.mkContinuous (𝕜 := ℝ) (𝕜₂ := ℝ) (σ := RingHom.id ℝ)
    { toFun := triangleIntegralFun hα
      map_add' := triangleIntegralFun_add hα
      map_smul' := triangleIntegralFun_smul hα }
    (1 / (1 - α)) (norm_triangleIntegralFun_le hα)

private theorem triangleIntegral_apply (hα : α < 1) (v : C(volterraTriangle 1, E))
    (t : Icc (0 : ℝ) 1) :
    triangleIntegral E hα v t = ∫ s in 0..(t : ℝ), ((t : ℝ) - s) ^ (-α) • triangleExtend v t s :=
  rfl

/-- The second coordinate on the triangle, as a map to `[0, 1]`. -/
private def triangleSnd : C(volterraTriangle 1, Icc (0 : ℝ) 1) :=
  ⟨fun p ↦ ⟨(p : ℝ × ℝ).2, (mem_volterraTriangle.1 p.property).1,
    (mem_volterraTriangle.1 p.property).2.1.trans (mem_volterraTriangle.1 p.property).2.2⟩,
    by fun_prop⟩

private theorem triangleSnd_apply (p : volterraTriangle 1) :
    (triangleSnd p : ℝ) = (p : ℝ × ℝ).2 :=
  rfl

/-- The operator `u ↦ ∫₀ᵗ (t - s)^(-α) k(t, s) u(s) ds` on the continuous functions on `[0, 1]`. -/
private noncomputable def kernelOp (hα : α < 1) (k : C(volterraTriangle 1, E →L[ℝ] E)) :
    C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E) :=
  (triangleIntegral E hα).comp ((applyContinuousLinearMap k).comp (compCLM ℝ E triangleSnd))

/-- The operator with kernel `k` applied to `u`, for functions `K` and `w` of real variables with
the values of `k` and `u`. -/
private theorem kernelOp_apply (hα : α < 1) {k : C(volterraTriangle 1, E →L[ℝ] E)}
    {K : ℝ → ℝ → E →L[ℝ] E} (hK : ∀ p : volterraTriangle 1, k p = K (p : ℝ × ℝ).1 (p : ℝ × ℝ).2)
    {u : C(Icc (0 : ℝ) 1, E)} {w : ℝ → E} (hw : ∀ x : Icc (0 : ℝ) 1, u x = w x)
    (t : Icc (0 : ℝ) 1) :
    kernelOp hα k u t = ∫ s in 0..(t : ℝ), ((t : ℝ) - s) ^ (-α) • K t s (w s) := by
  rw [kernelOp, ContinuousLinearMap.comp_apply, triangleIntegral_apply]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have h := mem_triangle_of_mem_uIcc t.property hs
  simp only [triangleExtend_apply _ h, ContinuousLinearMap.comp_apply,
    applyContinuousLinearMap_apply, compCLM_apply, comp_apply, hK, hw, triangleSnd_apply]

/-- The values of `(1 - V) u`, for functions `K` and `w` of real variables with the values of the
kernel `k` of `V` and of `u`. -/
private theorem one_sub_kernelOp_apply (hα : α < 1) {k : C(volterraTriangle 1, E →L[ℝ] E)}
    {K : ℝ → ℝ → E →L[ℝ] E} (hK : ∀ p : volterraTriangle 1, k p = K (p : ℝ × ℝ).1 (p : ℝ × ℝ).2)
    {u : C(Icc (0 : ℝ) 1, E)} {w : ℝ → E} (hw : ∀ x : Icc (0 : ℝ) 1, u x = w x)
    (t : Icc (0 : ℝ) 1) :
    (1 - kernelOp hα k) u t = w t - ∫ s in 0..(t : ℝ), ((t : ℝ) - s) ^ (-α) • K t s (w s) := by
  simp only [sub_apply, one_apply_eq_self, hw, kernelOp_apply hα hK hw]

/-- In an incomplete space the integral is zero by definition. -/
private theorem kernelOp_of_not_completeSpace (hE : ¬CompleteSpace E) (hα : α < 1)
    (k : C(volterraTriangle 1, E →L[ℝ] E)) : kernelOp hα k = 0 := by
  refine ContinuousLinearMap.ext fun u ↦ ContinuousMap.ext fun t ↦ ?_
  rw [kernelOp, ContinuousLinearMap.comp_apply, triangleIntegral_apply]
  simp [intervalIntegral, integral_of_not_completeSpace hE]

/-- Unique solvability of the weakly singular equation, as invertibility of `1 - V`. -/
private theorem isUnit_one_sub_kernelOp (hα : α < 1)
    (k : C(volterraTriangle 1, E →L[ℝ] E)) : IsUnit (1 - kernelOp hα k) := by
  by_cases hE : CompleteSpace E
  swap
  · simp [kernelOp_of_not_completeSpace hE]
  have hsol (g : C(Icc (0 : ℝ) 1, E)) := volterra_weaklySingular_existsUnique_solution_clm hα
    (continuousOn_triangleExtend k)
    ((g.continuous.comp (continuous_projIcc (h := zero_le_one))).continuousOn (s := Icc 0 1))
  have hk (p : volterraTriangle 1) : k p = triangleExtend k (p : ℝ × ℝ).1 (p : ℝ × ℝ).2 :=
    (triangleExtend_apply k p.property).symm
  have hproj (g : C(Icc (0 : ℝ) 1, E)) (x : Icc (0 : ℝ) 1) :
      (g ∘ projIcc 0 1 zero_le_one) x = g x := by simp
  rw [ContinuousLinearMap.isUnit_iff_bijective]
  refine ⟨(injective_iff_map_eq_zero _).2 fun u hu ↦ ?_, fun g ↦ ?_⟩
  · obtain ⟨y, -, -, hy⟩ := hsol 0
    have hzero := hy 0 continuousOn_const fun t _ ↦ by simp
    refine ContinuousMap.ext fun x ↦ ?_
    have hu' := hy (u ∘ projIcc 0 1 zero_le_one)
      (u.continuous.comp continuous_projIcc).continuousOn fun t ht ↦ ?_
    · rw [← hproj u x, hu' x.property, ← hzero x.property, Pi.zero_apply, zero_apply]
    · have h := DFunLike.congr_fun hu ⟨t, ht⟩
      rw [one_sub_kernelOp_apply hα hk (fun x ↦ (hproj u x).symm), zero_apply, sub_eq_zero] at h
      simpa [projIcc_of_mem zero_le_one ht] using h
  · obtain ⟨y, hyc, hy, -⟩ := hsol g
    let v : C(Icc (0 : ℝ) 1, E) := ⟨fun x ↦ y x, hyc.domRestrict⟩
    have hv (x : Icc (0 : ℝ) 1) : v x = y x := rfl
    refine ⟨v, ContinuousMap.ext fun x ↦ ?_⟩
    rw [one_sub_kernelOp_apply hα hk hv, sub_eq_iff_eq_add, hy x x.property, hproj]

/-! ### Dilation -/

/-- If `f` has a Taylor series up to order `n` on a convex set `s`, then `λ ↦ (x ↦ f (λ x))`, with
`x` in a compact set `A`, is `C^n` in the uniform norm on every set of numbers `λ` with
`λ A ⊆ s`. -/
private theorem contDiffOn_mkD_dilation {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ∞} {f : G → F}
    {p : G → FormalMultilinearSeries ℝ G F} {s A : Set G} [CompactSpace A]
    (hf : HasFTaylorSeriesUpToOn n f p s) (hs : Convex ℝ s) {J : Set ℝ}
    (hJ : ∀ c ∈ J, ∀ x : A, c • (x : G) ∈ s) :
    ContDiffOn ℝ n (fun c : ℝ ↦ mkD (fun x : A ↦ f (c • (x : G))) 0) J := by
  let ι : C(A, G) := ⟨Subtype.val, continuous_subtypeVal⟩
  have h := (hf.contDiffOn_mkD_comp hs 0).comp (f := fun c : ℝ ↦ c • ι) (s := J) (by fun_prop)
    fun c hc x ↦ by simpa only [ι, smul_apply, coe_mk] using hJ c hc x
  simpa only [Function.comp_def, ι, smul_apply, coe_mk] using h

private theorem mkD_dilation_apply {G F : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    [NormedAddCommGroup F] {f : G → F} {s A : Set G} (hf : ContinuousOn f s) {c : ℝ}
    (hc : ∀ x : A, c • (x : G) ∈ s) (x : A) :
    mkD (fun x : A ↦ f (c • (x : G))) 0 x = f (c • (x : G)) :=
  mkD_apply_of_continuous (hf.comp_continuous (by fun_prop) hc)

/-- `(λ, ρ) ↦ (1 - ρ V)⁻¹ f` is `C^n` if the kernel of `V` and the function `f` are `C^n` functions
of `λ` in the uniform norm. -/
private theorem contDiffOn_inverse_kernelOp (hα : α < 1) {n : ℕ∞} {J : Set ℝ}
    {k : ℝ → C(volterraTriangle 1, E →L[ℝ] E)} {f : ℝ → C(Icc (0 : ℝ) 1, E)}
    (hk : ContDiffOn ℝ n k J) (hf : ContDiffOn ℝ n f J) :
    ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ Ring.inverse (1 - kernelOp hα (p.2 • k p.1)) (f p.1))
      (J ×ˢ univ) := by
  have hfst : MapsTo (Prod.fst : ℝ × ℝ → ℝ) (J ×ˢ univ) J := fun _ hp ↦ hp.1
  by_cases hE : CompleteSpace E
  swap
  · simpa [kernelOp_of_not_completeSpace hE, Function.comp_def] using hf.comp contDiffOn_fst hfst
  have hsmul : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ p.2 • k p.1) (J ×ˢ univ) :=
    contDiffOn_snd.smul (hk.comp contDiffOn_fst hfst)
  have hop : ContDiffOn ℝ n (fun p : ℝ × ℝ ↦ kernelOp hα (p.2 • k p.1)) (J ×ˢ univ) := by
    simp only [kernelOp]
    exact contDiffOn_const.clm_comp
      (((ContinuousLinearMap.contDiff _).comp_contDiffOn hsmul).clm_comp contDiffOn_const)
  refine ContDiffOn.clm_apply (fun p hp ↦ ?_) (hf.comp contDiffOn_fst hfst)
  obtain ⟨v, hv⟩ := isUnit_one_sub_kernelOp hα (p.2 • k p.1)
  -- `by exact` matches the compact-open topology of `C([0, 1], E)` with its normed topology.
  have hinv := contDiffAt_ringInverse ℝ (n := n)
    (R := C(Icc (0 : ℝ) 1, E) →L[ℝ] C(Icc (0 : ℝ) 1, E)) (by exact v)
  rw [hv] at hinv
  exact hinv.comp_contDiffWithinAt p ((contDiffOn_const.sub hop) p hp)

/-- For `c ∈ [0, T]`, a solution `y` of the equation on `[0, T]` gives the solution `y(c ·)` of the
dilated equation on `[0, 1]`, in the form `(1 - V) u = f` for the kernel
`c^(1 - α) K(c ·, c ·)`. -/
private theorem one_sub_kernelOp_dilation (hα : α < 1) {K : ℝ → ℝ → E →L[ℝ] E} {g y : ℝ → E}
    (heq : ∀ t ∈ Icc 0 T, y t = g t + ∫ s in 0..t, (t - s) ^ (-α) • K t s (y s))
    {c : ℝ} (hc : c ∈ Icc 0 T) {k : C(volterraTriangle 1, E →L[ℝ] E)}
    (hk : ∀ p : volterraTriangle 1, k p = K (c * (p : ℝ × ℝ).1) (c * (p : ℝ × ℝ).2))
    {u f : C(Icc (0 : ℝ) 1, E)} (hu : ∀ x : Icc (0 : ℝ) 1, u x = y (c * x))
    (hf : ∀ x : Icc (0 : ℝ) 1, f x = g (c * x)) :
    (1 - kernelOp hα (c ^ (1 - α) • k)) u = f := by
  refine ContinuousMap.ext fun x ↦ ?_
  have hx := x.property
  have hdil : ∫ s in 0..(x : ℝ), ((x : ℝ) - s) ^ (-α) •
        (c ^ (1 - α) • K (c * x) (c * s)) (y (c * s)) =
      ∫ s in 0..c * x, (c * x - s) ^ (-α) • K (c * x) s (y s) := by
    rw [integral_mul_sub_rpow_smul (-α) hc.1, neg_add_eq_sub, ← intervalIntegral.integral_smul]
    simp only [smul_apply, smul_comm (c ^ (1 - α))]
  rw [one_sub_kernelOp_apply hα (K := fun t s ↦ c ^ (1 - α) • K (c * t) (c * s))
    (w := fun s ↦ y (c * s)) (fun p ↦ by rw [smul_apply, hk]) hu, hdil, hf,
    heq _ ⟨mul_nonneg hc.1 hx.1, (mul_le_of_le_one_right hc.1 hx.2).trans hc.2⟩,
    add_sub_cancel_right]

/-! ### Regularity of the solution -/

/-- **Structure of the solution of a weakly singular Volterra equation.** Let `α < 1` and `n ≤ ∞`,
let the operator-valued kernel `K` be `C^n` on the triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}` and let `g`
be `C^n` on `[0, T]`. A continuous solution of `y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds` on
`[0, T]` is `y(t) = Φ(t, t^(1 - α))`, with a function `Φ` of class `C^n` on `[0, T] × ℝ`. -/
theorem exists_contDiffOn_prod_of_volterra_weaklySingular (hα : α < 1) {n : ℕ∞}
    {K : ℝ → ℝ → E →L[ℝ] E} (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    {g y : ℝ → E} (hg : ContDiffOn ℝ n g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, y t = g t + ∫ s in 0..t, (t - s) ^ (-α) • K t s (y s)) :
    ∃ Φ : ℝ × ℝ → E, ContDiffOn ℝ n Φ (Icc 0 T ×ˢ univ) ∧
      ∀ t ∈ Icc 0 T, y t = Φ (t, t ^ (1 - α)) := by
  rcases le_or_gt T 0 with hT | hT
  · exact ⟨fun _ ↦ y 0, contDiffOn_const, fun t ht ↦ by rw [le_antisymm (ht.2.trans hT) ht.1]⟩
  have hmem₂ : ∀ c ∈ Icc 0 T, ∀ p : volterraTriangle 1,
      c • (p : ℝ × ℝ) ∈ volterraTriangle T := fun c hc p ↦ by
    obtain ⟨h0, hst, ht⟩ := mem_volterraTriangle.1 p.property
    exact mem_volterraTriangle.2 ⟨mul_nonneg hc.1 h0, mul_le_mul_of_nonneg_left hst hc.1,
      (mul_le_of_le_one_right hc.1 ht).trans hc.2⟩
  have hmem₁ : ∀ c ∈ Icc 0 T, ∀ x : Icc (0 : ℝ) 1, c • (x : ℝ) ∈ Icc 0 T := fun c hc x ↦
    ⟨mul_nonneg hc.1 x.property.1, (mul_le_of_le_one_right hc.1 x.property.2).trans hc.2⟩
  let k (c : ℝ) : C(volterraTriangle 1, E →L[ℝ] E) :=
    mkD (fun p : volterraTriangle 1 ↦ Function.uncurry K (c • (p : ℝ × ℝ))) 0
  let f (c : ℝ) : C(Icc (0 : ℝ) 1, E) := mkD (fun x : Icc (0 : ℝ) 1 ↦ g (c • (x : ℝ))) 0
  have hΦ := contDiffOn_inverse_kernelOp hα
    (contDiffOn_mkD_dilation (hK.ftaylorSeriesWithin (uniqueDiffOn_volterraTriangle hT.ne'))
      (convex_volterraTriangle T) hmem₂)
    (contDiffOn_mkD_dilation (hg.ftaylorSeriesWithin (uniqueDiffOn_Icc hT)) (convex_Icc 0 T) hmem₁)
  -- `by exact` matches the compact-open topology of `C([0, 1], E)` with its normed topology.
  have hone : ContDiff ℝ n fun v : C(Icc (0 : ℝ) 1, E) ↦ v 1 := by
    exact ContinuousLinearMap.contDiff (E := C(Icc (0 : ℝ) 1, E)) (evalCLM ℝ 1)
  refine ⟨fun p ↦ Ring.inverse (1 - kernelOp hα (p.2 • k p.1)) (f p.1) 1,
    hone.comp_contDiffOn hΦ, fun t ht ↦ ?_⟩
  have hk (p : volterraTriangle 1) : k t p = K (t * (p : ℝ × ℝ).1) (t * (p : ℝ × ℝ).2) := by
    rw [mkD_dilation_apply hK.continuousOn (hmem₂ t ht)]
    simp only [Function.uncurry_def, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  have hf (x : Icc (0 : ℝ) 1) : f t x = g (t * x) := by
    rw [mkD_dilation_apply hg.continuousOn (hmem₁ t ht), smul_eq_mul]
  have hu (x : Icc (0 : ℝ) 1) :
      mkD (fun x : Icc (0 : ℝ) 1 ↦ y (t • (x : ℝ))) 0 x = y (t * x) := by
    rw [mkD_dilation_apply hy (hmem₁ t ht), smul_eq_mul]
  have hdil := one_sub_kernelOp_dilation hα heq ht hk hu hf
  have hU := isUnit_one_sub_kernelOp hα (t ^ (1 - α) • k t)
  beta_reduce
  rw [← hdil, ← mul_apply_eq_comp, Ring.inverse_mul_cancel _ hU, one_apply_eq_self, hu,
    Icc.coe_one, mul_one]

/-- A continuous solution of `y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds` on `[0, T]`, with
`α < 1` and data `K` and `g` of class `C^n`, `n ≤ ∞`, is `C^n` on `(0, T]`. -/
theorem contDiffOn_Ioc_of_volterra_weaklySingular (hα : α < 1) {n : ℕ∞}
    {K : ℝ → ℝ → E →L[ℝ] E} (hK : ContDiffOn ℝ n (Function.uncurry K) (volterraTriangle T))
    {g y : ℝ → E} (hg : ContDiffOn ℝ n g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, y t = g t + ∫ s in 0..t, (t - s) ^ (-α) • K t s (y s)) :
    ContDiffOn ℝ n y (Ioc 0 T) := by
  obtain ⟨Φ, hΦ, hyΦ⟩ := exists_contDiffOn_prod_of_volterra_weaklySingular hα hK hg hy heq
  refine ContDiffOn.congr ?_ fun t ht ↦ hyΦ t (Ioc_subset_Icc_self ht)
  exact hΦ.comp (contDiffOn_id.prodMk (contDiffOn_id.rpow_const_of_ne fun t ht ↦ ht.1.ne'))
    fun t ht ↦ ⟨Ioc_subset_Icc_self ht, mem_univ _⟩

/-- **Derivatives of the solution of a weakly singular Volterra equation.** Let `0 ≤ α < 1`, and let
`y` be a continuous solution of `y(t) = g(t) + ∫₀ᵗ (t - s)^(-α) K(t, s) y(s) ds` on `[0, T]`, with
`K` of class `C^m` on the triangle `{(t, s) | 0 ≤ s ≤ t ≤ T}` and `g` of class `C^m` on `[0, T]`.
For `1 ≤ j ≤ m` the derivative of order `j` of `y` on `(0, T]` is at most a constant times
`t^(1 - α - j)`. -/
theorem exists_norm_iteratedDerivWithin_le_of_volterra_weaklySingular (hα : α ∈ Ico (0 : ℝ) 1)
    {m j : ℕ} (hj : j ∈ Icc 1 m) {K : ℝ → ℝ → E →L[ℝ] E}
    (hK : ContDiffOn ℝ m (Function.uncurry K) (volterraTriangle T)) {g y : ℝ → E}
    (hg : ContDiffOn ℝ m g (Icc 0 T)) (hy : ContinuousOn y (Icc 0 T))
    (heq : ∀ t ∈ Icc 0 T, y t = g t + ∫ s in 0..t, (t - s) ^ (-α) • K t s (y s)) :
    ∃ C ≥ 0, ∀ t ∈ Ioc 0 T,
      ‖iteratedDerivWithin j y (Ioc 0 T) t‖ ≤ C * t ^ (1 - α - j) := by
  obtain ⟨Φ, hΦ, hyΦ⟩ :=
    exists_contDiffOn_prod_of_volterra_weaklySingular hα.2 (n := m) hK hg hy heq
  obtain ⟨C, hC0, hC⟩ := (hΦ.mono (prod_mono_right (subset_univ (Icc 0 (T ^ (1 - α))))))
    |>.exists_norm_iteratedDerivWithin_comp_rpow_le ⟨sub_nonneg.2 hα.2.le, sub_le_self 1 hα.1⟩ hj
  refine ⟨C, hC0, fun t ht ↦ ?_⟩
  rw [iteratedDerivWithin_congr (fun t ht ↦ hyΦ t (Ioc_subset_Icc_self ht)) ht]
  exact hC t ht

end TauCeti

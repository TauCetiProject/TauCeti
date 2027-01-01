/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.ClosestPoint.Estimate
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Pseudoholomorphic curves in dimension four have no interior closest point

In an almost complex manifold of real dimension four, two holomorphic curves that are close to each
other at interior points must meet. For holomorphic curves in `ℂ²` this is the stability of
intersections. This file proves the local statement behind it for a variable almost complex
structure `J`, without any assumption on the area of the curves: the squared distance between the
points of two `J`-holomorphic maps, multiplied by `e^{-ψ}` for a weight `ψ` whose Laplacian is large
compared with its gradient, has no positive local minimum
(`TauCeti.exists_forall_not_eventually_le`).

Real dimension four enters through a dimension count. The tangent planes of the two curves and the
complex line through the difference `f` of the two points are spanned by `2 + 2 + 2 > 4` real
directions, so the two curves can be moved, not both trivially, in such a way that `f` changes by a
complex multiple of itself. Along this motion `TauCeti.exists_forall_laplacian_le` bounds the
Laplacian of the weight at a minimum.

## Main results

* `TauCeti.exists_forall_not_eventually_le`: there is no interior minimum, with constants uniform
  near a point of the first curve and over all curves that come close to it.

## References

* C. H. Taubes, *SW ⇒ Gr: from the Seiberg–Witten equations to pseudo-holomorphic curves*, J. Amer.
  Math. Soc. 9 (1996), 845–918, Section 6, for the positivity of the limit of zero sets on
  pseudoholomorphic discs, which this statement serves.
-/

public section

open Filter Topology

namespace TauCeti

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The derivative of an affine reparametrization `ζ ↦ u (z + a ζ)`. -/
private theorem hasFDerivAt_affine {u : ℂ → W} {z a ζ : ℂ}
    (hu : DifferentiableAt ℝ u (z + a * ζ)) :
    HasFDerivAt (fun ζ ↦ u (z + a * ζ))
      ((fderiv ℝ u (z + a * ζ)).comp (ContinuousLinearMap.mul ℝ ℂ a)) ζ :=
  hu.hasFDerivAt.comp ζ ((ContinuousLinearMap.mul ℝ ℂ a).hasFDerivAt.const_add z)

/-- An affine reparametrization `ζ ↦ u (z + a ζ)` of a `C²` map is `C²`, its derivative is that of
`u` applied after multiplication by `a`, and its Laplacian at `0` is `|a|²` times that of `u`. -/
private theorem affine_jet {u : ℂ → W} {z : ℂ} (a : ℂ) (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 2 (fun ζ ↦ u (z + a * ζ)) 0 ∧
      (∀ᶠ ζ in 𝓝 0, ∀ w, fderiv ℝ (fun ζ ↦ u (z + a * ζ)) ζ w = fderiv ℝ u (z + a * ζ) (a * w)) ∧
      fderiv ℝ (fderiv ℝ (fun ζ ↦ u (z + a * ζ))) 0 1 1 +
        fderiv ℝ (fderiv ℝ (fun ζ ↦ u (z + a * ζ))) 0 Complex.I Complex.I =
      ‖a‖ ^ 2 • (fderiv ℝ (fderiv ℝ u) z 1 1 + fderiv ℝ (fderiv ℝ u) z Complex.I Complex.I) := by
  have ht : Tendsto (fun ζ : ℂ ↦ z + a * ζ) (𝓝 0) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have h0 : z + a * 0 = z := by simp
  have hev : ∀ᶠ ζ in 𝓝 0, ∀ w, fderiv ℝ (fun ζ ↦ u (z + a * ζ)) ζ w =
      fderiv ℝ u (z + a * ζ) (a * w) := by
    filter_upwards [ht.eventually (hu.eventually (by simp))] with ζ hζ w
    rw [(hasFDerivAt_affine (hζ.differentiableAt two_ne_zero)).fderiv]
    rfl
  have hc : ContDiffAt ℝ 2 (fun ζ ↦ u (z + a * ζ)) 0 :=
    ContDiffAt.comp (g := u) (0 : ℂ) (by rwa [h0]) (by fun_prop)
  refine ⟨hc, hev, ?_⟩
  have hd := hu.fderiv_right (m := 1) le_rfl
  have hB (w : ℂ) : fderiv ℝ (fderiv ℝ (fun ζ ↦ u (z + a * ζ))) 0 w w =
      fderiv ℝ (fderiv ℝ u) z (a * w) (a * w) := by
    have h1 := ((hc.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
      |>.clm_apply (hasFDerivAt_const w (0 : ℂ))
    have h2 := (hasFDerivAt_affine (u := fderiv ℝ u) (z := z) (a := a) (ζ := 0)
      (by rw [h0]; exact hd.differentiableAt one_ne_zero)).clm_apply
        (hasFDerivAt_const (a * w) (0 : ℂ))
    have := DFunLike.congr_fun (h1.unique (h2.congr_of_eventuallyEq (hev.mono fun ζ h ↦ h w))) w
    simpa using this
  rw [hB, hB]
  set B := fderiv ℝ (fderiv ℝ u) z
  have hs : B Complex.I 1 = B 1 Complex.I := (hu.isSymmSndFDerivAt (by simp)).eq _ _
  have e1 : a * 1 = a.re • 1 + a.im • Complex.I := by
    apply Complex.ext <;> simp
  have e2 : a * Complex.I = (-a.im) • 1 + a.re • Complex.I := by
    apply Complex.ext <;> simp
  have e3 : ‖a‖ ^ 2 = a.re ^ 2 + a.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [e1, e2, e3]
  simp only [map_add, map_smul, add_apply, smul_apply, hs]
  module

/-- If `J² = -1`, a nonzero vector `f` and `J f` are linearly independent. -/
private theorem eq_zero_of_smul_add_smul {J : V →L[ℝ] V} (hsq : ∀ v, J (J v) = -v) {f : V}
    (hf : f ≠ 0) {a b : ℝ} (h : a • f + b • J f = 0) : a = 0 ∧ b = 0 := by
  have h1 : a • J f - b • f = 0 := by
    have := congrArg J h
    rw [map_add, map_smul, map_smul, hsq, map_zero] at this
    rw [← this]; module
  have h2 : (a ^ 2 + b ^ 2) • f = 0 := by
    calc (a ^ 2 + b ^ 2) • f = a • (a • f + b • J f) - b • (a • J f - b • f) := by module
      _ = 0 := by rw [h, h1]; simp
  have h3 := (smul_eq_zero.1 h2).resolve_right hf
  constructor <;> nlinarith [sq_nonneg a, sq_nonneg b]

/-- A complex linear map from `ℂ` is determined by its value at `1`. -/
private theorem apply_eq_re_smul_add_im_smul {J : V →L[ℝ] V} {T : ℂ →L[ℝ] V}
    (hT : ∀ w, T (Complex.I * w) = J (T w)) (w : ℂ) : T w = w.re • T 1 + w.im • J (T 1) := by
  rw [← hT, mul_one, ← map_smul, ← map_smul, ← map_add]
  congr 1
  apply Complex.ext <;> simp

/-- **Dimension count.** In real dimension at most four, for a nonzero vector `f` and two real
linear maps `S`, `T` from `ℂ`, some nonzero pair `(a, b)` makes `T b - S a` a complex multiple of
`f`. -/
private theorem exists_combination [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V ≤ 4)
    {J : V →L[ℝ] V} (hsq : ∀ v, J (J v) = -v) {f : V} (hf : f ≠ 0) (S T : ℂ →L[ℝ] V) :
    ∃ (a b : ℂ) (c₁ c₂ : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ T b - S a = c₁ • f + c₂ • J f := by
  let L : (ℂ × ℂ) × (ℝ × ℝ) →ₗ[ℝ] V :=
    { toFun := fun x ↦ T x.1.2 - S x.1.1 - (x.2.1 • f + x.2.2 • J f)
      map_add' := fun x y ↦ by simp only [Prod.fst_add, Prod.snd_add, map_add]; module
      map_smul' := fun r x ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_eq_mul, RingHom.id_apply]
        module }
  have hker : LinearMap.ker L ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
    have h : Module.finrank ℝ ((ℂ × ℂ) × (ℝ × ℝ)) = 6 := by
      simp [Module.finrank_prod, Complex.finrank_real_complex]
    omega)
  obtain ⟨⟨⟨a, b⟩, c₁, c₂⟩, hx, hne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hL : T b - S a = c₁ • f + c₂ • J f := sub_eq_zero.1 hx
  refine ⟨a, b, c₁, c₂, ?_, hL⟩
  by_contra! h
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := eq_zero_of_smul_add_smul hsq hf (by rw [← hL]; simp)
  exact hne rfl

/-- A complex linear map from `ℂ` with a nonzero zero vanishes. -/
private theorem eq_zero_of_apply_eq_zero {J : V →L[ℝ] V} (hsq : ∀ v, J (J v) = -v) {T : ℂ →L[ℝ] V}
    (hT : ∀ w, T (Complex.I * w) = J (T w)) {b : ℂ} (hb : b ≠ 0) (h : T b = 0) : T = 0 := by
  have h1 : T 1 = 0 := by
    by_contra h1
    rw [apply_eq_re_smul_add_im_smul hT] at h
    obtain ⟨h2, h3⟩ := eq_zero_of_smul_add_smul hsq h1 h
    exact hb (Complex.ext h2 h3)
  ext w
  rw [apply_eq_re_smul_add_im_smul hT, h1]
  simp

/-- Precomposing a `J`-holomorphic map with `ζ ↦ z + a ζ` gives a `J`-holomorphic map, with
derivative `du_z(a)` in the direction `1` at `0`. -/
private theorem affine_isJHolomorphic {J : V → V →L[ℝ] V} {u : ℂ → V} {z : ℂ} (a : ℂ)
    (hu : ContDiffAt ℝ 2 u z)
    (hCR : ∀ᶠ ζ in 𝓝 z, ∀ w, fderiv ℝ u ζ (Complex.I * w) = J (u ζ) (fderiv ℝ u ζ w)) :
    ContDiffAt ℝ 2 (fun ζ ↦ u (z + a * ζ)) 0 ∧
      (∀ᶠ ζ in 𝓝 0, fderiv ℝ (fun ζ ↦ u (z + a * ζ)) ζ Complex.I =
        J (u (z + a * ζ)) (fderiv ℝ (fun ζ ↦ u (z + a * ζ)) ζ 1)) ∧
      fderiv ℝ (fun ζ ↦ u (z + a * ζ)) 0 1 = fderiv ℝ u z a := by
  obtain ⟨u2, u1, -⟩ := affine_jet a hu
  have hza : Tendsto (fun ζ : ℂ ↦ z + a * ζ) (𝓝 0) (𝓝 z) :=
    Continuous.tendsto' (by fun_prop) _ _ (by simp)
  refine ⟨u2, ?_, by simpa using u1.self_of_nhds 1⟩
  filter_upwards [u1, hza.eventually hCR] with ζ h1 h2
  rw [h1, h1, mul_one, mul_comm a Complex.I, h2]

/-- The bounds of `exists_forall_laplacian_le`, rescaled by the speed `α` of a reparametrization,
force `α = 0` and then `η = 0` when the Laplacian `Λ` of the weight is large compared with its
gradient `G`. -/
private theorem eq_zero_of_bounds {C M G α ξ η n g Λ : ℝ} (hC : 0 < C) (hM : 0 < M) (hG : 0 ≤ G)
    (hα : 0 ≤ α) (hξ0 : 0 ≤ ξ) (hη0 : 0 ≤ η) (hn0 : 0 ≤ n) (hn : n * (1 + G) < 1) (hg0 : 0 ≤ g)
    (hξ : ξ ≤ M * α) (hg : g ≤ 2 * (G * α)) (h1 : η ≤ C * (ξ + n * g))
    (h2 : α ^ 2 * Λ ≤ C * ((ξ + η) ^ 2 + (ξ + η) * g))
    (hΛ : (C * (M + C * (M + 2)) ^ 2 + 2 * C * (M + C * (M + 2))) * (1 + G) < Λ) :
    α = 0 ∧ η = 0 := by
  have hnG : n * G ≤ 1 := by linarith
  have h3 : η ≤ C * (M + 2) * α := by
    calc η ≤ C * (ξ + n * g) := h1
      _ ≤ C * (M * α + n * (2 * (G * α))) := by gcongr
      _ = C * (M * α + 2 * (n * G) * α) := by ring
      _ ≤ C * (M * α + 2 * 1 * α) := by gcongr
      _ = C * (M + 2) * α := by ring
  set C' := M + C * (M + 2) with hC'
  have h4 : ξ + η ≤ C' * α := by rw [hC']; linarith
  have h5 : α ^ 2 * Λ ≤ α ^ 2 * (C * C' ^ 2 + 2 * C * C' * G) := by
    calc α ^ 2 * Λ ≤ C * ((ξ + η) ^ 2 + (ξ + η) * g) := h2
      _ ≤ C * ((C' * α) ^ 2 + C' * α * (2 * (G * α))) := by gcongr
      _ = _ := by ring
  have hα0 : α = 0 := by
    by_contra h
    have hpos : 0 < α ^ 2 := by positivity
    have h6 := le_of_mul_le_mul_left h5 hpos
    have : 0 ≤ C * C' ^ 2 * G := by positivity
    have : 0 < 2 * C * C' := by positivity
    nlinarith
  exact ⟨hα0, le_antisymm (by simpa [hα0] using h3) hη0⟩

/-- **Two pseudoholomorphic curves have no interior closest point, in real dimension four.** Let `J`
be a `C²` almost complex structure on a space of real dimension at most four, `Q` a `C²` field of
`J`-invariant inner products and `u` a `J`-holomorphic map near `z₀`. Then there is a constant `C`
such that, for `z` near `z₀` and `p ≠ u z` near `u z₀`, for every `J`-holomorphic `φ` immersed at
`0` with `φ 0 = p`, and every `C²` weight `ψ` with `C (1 + |∇ψ(z)|) < Δψ(z)` and
`|p - u z| (1 + |∇ψ(z)|) < 1`, the function `(x, ζ) ↦ Q(u x)(φ ζ - u x, φ ζ - u x) e^{-ψ(x)}` has no
local minimum at `(z, 0)`.

By a dimension count some nonzero pair of speeds `(a, b)` makes `b φ'(0) - a u'(z)` a complex
multiple of `p - u z`; the estimate `TauCeti.exists_forall_laplacian_le` then applies to
`ζ ↦ u (z + a ζ)` and `ζ ↦ φ (b ζ)`. -/
theorem exists_forall_not_eventually_le [FiniteDimensional ℝ V] (hV : Module.finrank ℝ V ≤ 4)
    {J : V → V →L[ℝ] V} {Q : V → V →L[ℝ] V →L[ℝ] ℝ} {u : ℂ → V} {z₀ : ℂ}
    (hJ : ContDiffAt ℝ 2 J (u z₀)) (hQ : ContDiffAt ℝ 2 Q (u z₀))
    (hsq : ∀ᶠ x in 𝓝 (u z₀), ∀ v, J x (J x v) = -v)
    (hs : ∀ᶠ x in 𝓝 (u z₀), ∀ v w, Q x v w = Q x w v)
    (hinv : ∀ᶠ x in 𝓝 (u z₀), ∀ v w, Q x (J x v) (J x w) = Q x v w)
    (hpos : ∀ v, v ≠ 0 → 0 < Q (u z₀) v v) (hu : ContDiffAt ℝ 2 u z₀)
    (hCR : ∀ᶠ z in 𝓝 z₀, ∀ w, fderiv ℝ u z (Complex.I * w) = J (u z) (fderiv ℝ u z w)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ y : ℂ × V in 𝓝 (z₀, u z₀), y.2 ≠ u y.1 →
      ∀ (φ : ℂ → V) (ψ : ℂ → ℝ), φ 0 = y.2 → ContDiffAt ℝ 2 φ 0 → fderiv ℝ φ 0 ≠ 0 →
      (∀ᶠ ζ in 𝓝 0, ∀ w, fderiv ℝ φ ζ (Complex.I * w) = J (φ ζ) (fderiv ℝ φ ζ w)) →
      ContDiffAt ℝ 2 ψ y.1 → ‖y.2 - u y.1‖ * (1 + ‖fderiv ℝ ψ y.1‖) < 1 →
      C * (1 + ‖fderiv ℝ ψ y.1‖) < fderiv ℝ (fderiv ℝ ψ) y.1 1 1 +
        fderiv ℝ (fderiv ℝ ψ) y.1 Complex.I Complex.I →
      ¬ ∀ᶠ x : ℂ × ℂ in 𝓝 (y.1, 0),
        Q (u y.1) (y.2 - u y.1) (y.2 - u y.1) * Real.exp (ψ x.1 - ψ y.1) ≤
          Q (u x.1) (φ x.2 - u x.1) (φ x.2 - u x.1) := by
  obtain ⟨C, hC, hb⟩ := exists_forall_laplacian_le hJ hQ hsq hs hinv hpos
  set M := ‖fderiv ℝ u z₀‖ + 1
  have hM0 : 0 < M := by positivity
  have hMb : ∀ᶠ z in 𝓝 z₀, ‖fderiv ℝ u z‖ < M :=
    (hu.fderiv_right (m := 1) le_rfl).continuousAt.norm.eventually_lt_const (lt_add_one _)
  set C' := M + C * (M + 2)
  refine ⟨C * C' ^ 2 + 2 * C * C', by positivity, ?_⟩
  have hfst : Tendsto Prod.fst (𝓝 (z₀, u z₀)) (𝓝 z₀) := continuous_fst.tendsto (z₀, u z₀)
  have hpair : Tendsto (fun y : ℂ × V ↦ (u y.1, y.2)) (𝓝 (z₀, u z₀)) (𝓝 (u z₀, u z₀)) :=
    (hu.continuousAt.tendsto.comp hfst).prodMk_nhds (continuous_snd.tendsto (z₀, u z₀))
  have hfeq := hu.continuousAt.eventually hsq
  filter_upwards [hpair.eventually hb, hfst.eventually hMb, hfst.eventually hfeq,
    hfst.eventually (hCR.eventually_nhds), hfst.eventually (hu.eventually (by simp)),
    (continuous_snd.tendsto (z₀, u z₀)).eventually hsq]
    with ⟨z, p⟩ hb hMz hsqz hCRz huz hsqp hne φ ψ hφ0 hφ hφ1 hCRφ hψ hn hΔ hmin
  dsimp only at *
  subst hφ0
  set G := ‖fderiv ℝ ψ z‖ with hG
  have hG0 : 0 ≤ G := norm_nonneg _
  obtain ⟨a, b, c₁, c₂, hab, hc⟩ := exists_combination hV hsqz (sub_ne_zero.2 hne)
    (fderiv ℝ u z) (fderiv ℝ φ 0)
  obtain ⟨u2, u1, hu1⟩ := affine_isJHolomorphic a huz hCRz
  obtain ⟨φ2, φ1, hφ1'⟩ := affine_isJHolomorphic (z := 0) b hφ hCRφ
  simp only [zero_add] at φ2 φ1 hφ1'
  obtain ⟨ψ2, ψ1, ψΔ⟩ := affine_jet a hψ
  have hψw (w : ℂ) : |fderiv ℝ (fun ζ ↦ ψ (z + a * ζ)) 0 w| ≤ G * (‖a‖ * ‖w‖) := by
    rw [ψ1.self_of_nhds w, mul_zero, add_zero, ← norm_mul]
    exact (fderiv ℝ ψ z).le_of_opNorm_le hG.ge _
  have hsub : fderiv ℝ (fun ζ ↦ ψ (z + a * ζ) - ψ z) = fderiv ℝ (fun ζ ↦ ψ (z + a * ζ)) :=
    funext fun ζ ↦ fderiv_sub_const _
  obtain ⟨R1, R2⟩ := hb hne.symm (fun ζ ↦ u (z + a * ζ)) (fun ζ ↦ φ (b * ζ))
    (fun ζ ↦ ψ (z + a * ζ) - ψ z) (by simp) (by simp) (by simp) u2 φ2 (ψ2.sub contDiffAt_const)
    u1 φ1 ⟨c₁, c₂, by rw [hu1, hφ1', hc]⟩
    ((Continuous.tendsto' (by fun_prop) _ _ (by simp) :
      Tendsto (fun ζ : ℂ ↦ (z + a * ζ, b * ζ)) (𝓝 0) (𝓝 (z, 0))).eventually hmin)
  rw [hsub, hu1, hφ1'] at R1 R2
  rw [ψΔ, smul_eq_mul] at R2
  have hξ : ‖fderiv ℝ u z a‖ ≤ M * ‖a‖ := (fderiv ℝ u z).le_of_opNorm_le hMz.le a
  have g1 := hψw 1
  have gI := hψw Complex.I
  rw [norm_one, mul_one] at g1
  rw [Complex.norm_I, mul_one] at gI
  obtain ⟨ha, hη⟩ := eq_zero_of_bounds (by positivity) hM0 hG0 (norm_nonneg a) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) hn (by positivity) hξ (by linarith) R1 R2 hΔ
  exact hφ1 (eq_zero_of_apply_eq_zero hsqp hCRφ.self_of_nhds
    (hab.resolve_left (not_not.2 (norm_eq_zero.1 ha))) (norm_eq_zero.1 hη))

end TauCeti

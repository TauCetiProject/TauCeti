/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.Solvability
import TauCeti.Analysis.Holder.C2HolderBoundary.Ball
import TauCeti.Analysis.Holder.FaaDiBruno
import TauCeti.Analysis.Holder.Jet.Bounds
import TauCeti.Analysis.Holder.Leibniz
import TauCeti.Analysis.InnerProductSpace.Harmonic.Kelvin
import TauCeti.Analysis.InnerProductSpace.LinearIsometry.ApplyEq
import TauCeti.Analysis.PDE.Perron.Poisson
import TauCeti.Analysis.PDE.Regularity.Hessian.Schauder.FlatBoundary.Basic
import TauCeti.Geometry.Euclidean.Inversion

/-!
# Kellogg's theorem on balls

Let `0 < α < 1` and let `B = B(c, R) ⊆ ℝ^{n+1}` be a ball. This file proves that for every
`f ∈ C^{0,α}(B)` the Dirichlet problem for Poisson's equation

`Δu = f` in `B`, `u = 0` on `∂B`,

has a solution `u ∈ C^{2,α}(B)`: the Laplacian maps the elements of `C^{2,α}(B)` vanishing on `∂B`
onto `C^{0,α}(B)` (`TauCeti.CkHolderSpaceOn.surjective_laplacianL_comp_subtypeL_of_eq_ball`).
With the method of continuity this gives the Schauder theory of the Dirichlet problem on balls:
for an operator `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` with coefficients in `C^{0,α}(B)`, `a`
uniformly elliptic and `c ≤ 0`, and for all `f ∈ C^{0,α}(B)` and `φ ∈ C^{2,α}(B)`, the problem
`L u = f` in `B`, `u = φ` on `∂B` has exactly one solution `u ∈ C^{2,α}(B)`
(in the `TauCeti.CkHolderSpaceOn` namespace,
`existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq_of_eq_ball`),
and `L` is an isomorphism of Banach spaces from the elements of `C^{2,α}(B)` vanishing on `∂B`
onto `C^{0,α}(B)`
(`TauCeti.CkHolderSpaceOn.isInvertible_nonDivergenceOperatorL_comp_subtypeL_of_eq_ball`).

## The argument

* **Perron's solution.** Every boundary point of a ball admits a barrier
  (`TauCeti.exists_isBarrier_ball`), so Perron's method gives a solution `u` of `Δu = f` that is
  `C²` in `B`, continuous on `closure B` and zero on `∂B`, with `D²u` locally `α`-Hölder in `B`
  (`TauCeti.PDE.exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier`).
* **The Kelvin transform at a boundary point.** Let `ξ ∈ ∂B` and let `p = 2c - ξ` be the antipodal
  point. The inversion `z ↦ z / ‖z‖²` in the unit sphere about `p` carries `B` onto a half-space
  and `∂B` minus `p` onto its boundary hyperplane: with `a = ξ - c`, a point `z ≠ 0` satisfies
  `‖z / ‖z‖² - a‖² - R² = ‖z‖⁻² (1 - 2 ⟪z, a⟫)`. After a rigid motion that half-space is
  `{y | 0 < y 0}`, and `ξ` corresponds to the origin. The Kelvin transform
  `v(y) = ‖y'‖^{1-n} u(p + y' / ‖y'‖²)`, `y'` the rigidly moved `y`, is then `C²` above the
  hyperplane, continuous up to it and zero on it, and `Δv(y) = ‖y'‖^{-n-3} f(p + y' / ‖y'‖²)` is
  `α`-Hölder near every point of the closed half-space
  (`TauCeti.laplacian_kelvinTransform`).
* **Flat boundary regularity.** By Schauder regularity up to a flat boundary for solutions that
  are only continuous up to it
  (in the `TauCeti.PDE` namespace,
  `exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_of_laplacian_of_continuousOn`),
  `D²v` is `α`-Hölder above the hyperplane near the origin.
* **Back to `u`.** The Kelvin transform is an involution, so near `ξ` the function `u` is the
  product of the smooth factor `‖x - p‖^{1-n}` with `v` composed with a smooth map. The chain rule
  for second derivatives (`TauCeti.holderOnWith_fderiv_fderiv_comp`) and Leibniz's rule
  (`ContinuousLinearMap.holderOnWith_iteratedFDeriv_comp₂`) make `D²u` `α`-Hölder on `B` near `ξ`.
* **Gluing.** The local bounds near the points of the compact set `closure B` give a global
  Hölder bound on `B` (`IsCompact.exists_holderOnWith_and_norm_le_of_subset`), and `u` defines an
  element of `C^{2,α}(B)` vanishing on `∂B` whose Laplacian is `f`.

## References

* O. D. Kellogg, *On the derivatives of harmonic functions on the boundary*, Trans. Amer. Math.
  Soc. 33 (1931).
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Chapter 4 (Hölder estimates for Poisson's equation, at the boundary in Section 4.4),
  Theorem 6.8 (the method of continuity) and Theorem 6.14 (the Dirichlet problem on `C^{2,α}`
  domains, of which the statements here are the case of a ball).
* S. Axler, P. Bourdon, W. Ramey, *Harmonic Function Theory*, 2nd ed., Springer GTM 137, 2001,
  Chapter 4 (the Kelvin transform).
-/

public section

noncomputable section

open InnerProductSpace Laplacian Metric Set Filter Topology TopologicalSpace EuclideanGeometry
open scoped NNReal RealInnerProductSpace

namespace TauCeti

namespace PDE

variable {n : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-! ### The geometry of a ball under inversion -/

/-- The inversion in the unit sphere about the origin is `z ↦ z / ‖z‖²`. -/
private theorem inversion_zero_one_eq (z : E) : inversion (0 : E) 1 z = (‖z‖ ^ 2)⁻¹ • z := by
  simp [inversion]

/-- **The image of a sphere through the centre of inversion.** Let `‖a‖ = R`, so that the sphere of
radius `R` about `c` passes through `c - a`. For `z ≠ 0`, the point `c - a + z / ‖z‖²` satisfies
`dist (c - a + z / ‖z‖²) c ^ 2 - R² = ‖z‖⁻² (1 - 2 ⟪z, a⟫)`. -/
private theorem dist_inversion_add_sub_sq {c a : E} {R : ℝ} (ha : ‖a‖ = R) {z : E} (hz : z ≠ 0) :
    dist (inversion 0 1 z + (c - a)) c ^ 2 - R ^ 2 = (‖z‖ ^ 2)⁻¹ * (1 - 2 * ⟪z, a⟫) := by
  have hz' : ‖z‖ ≠ 0 := norm_ne_zero_iff.2 hz
  rw [dist_eq_norm, show inversion 0 1 z + (c - a) - c = inversion 0 1 z - a by abel, ← ha,
    inversion_zero_one_eq, norm_sub_sq_real, norm_smul, inner_smul_left, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  simp only [RCLike.conj_to_real]
  field_simp
  ring

/-- The inversion in the unit sphere about the origin, followed by the translation by `c - a`,
carries the closed half-space `{⟪z, a⟫ ≥ 1/2}` into the closed ball of radius `R = ‖a‖` about `c`,
the open half-space into the ball and the boundary hyperplane into the sphere. -/
private theorem inversion_add_sub_mem {c a : E} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ = R) {z : E}
    (hz : 1 / 2 ≤ ⟪z, a⟫) :
    z ≠ 0 ∧ inversion 0 1 z + (c - a) ∈ closedBall c R ∧
      (1 / 2 < ⟪z, a⟫ → inversion 0 1 z + (c - a) ∈ ball c R) ∧
      (⟪z, a⟫ = 1 / 2 → inversion 0 1 z + (c - a) ∈ sphere c R) := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    rw [inner_zero_left] at hz
    norm_num at hz
  have h := dist_inversion_add_sub_sq (c := c) ha hz0
  have hpos : 0 < (‖z‖ ^ 2)⁻¹ := inv_pos.2 (pow_pos (norm_pos_iff.2 hz0) 2)
  refine ⟨hz0, mem_closedBall.2 ((sq_le_sq₀ dist_nonneg hR.le).1 ?_), fun h' ↦
    mem_ball.2 ((sq_lt_sq₀ dist_nonneg hR.le).1 ?_), fun h' ↦
    mem_sphere.2 ((sq_eq_sq₀ dist_nonneg hR.le).1 ?_)⟩
  · nlinarith [mul_nonneg hpos.le (by linarith : 0 ≤ 2 * ⟪z, a⟫ - 1)]
  · nlinarith [mul_pos hpos (by linarith : 0 < 2 * ⟪z, a⟫ - 1)]
  · rw [h'] at h
    linarith

/-- The point `c - a` of the sphere of radius `R = ‖a‖` about `c` lies outside the ball. -/
private theorem ne_sub_of_mem_ball {c a : E} {R : ℝ} (ha : ‖a‖ = R) {x : E} (hx : x ∈ ball c R) :
    x ≠ c - a := by
  rintro rfl
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, ha] at hx
  exact lt_irrefl _ hx

/-- Conversely, the inversion about `c - a` carries the ball of radius `R = ‖a‖` about `c` into
the open half-space `{⟪z, a⟫ > 1/2}`. -/
private theorem one_half_lt_inner_inversion {c a : E} {R : ℝ} (ha : ‖a‖ = R) {x : E}
    (hx : x ∈ ball c R) : 1 / 2 < ⟪inversion 0 1 (x - (c - a)), a⟫ := by
  have hz : inversion (0 : E) 1 (x - (c - a)) ≠ 0 := by
    rw [← norm_ne_zero_iff, norm_inversion_zero_one]
    exact inv_ne_zero (norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_sub_of_mem_ball ha hx)))
  have h := dist_inversion_add_sub_sq (c := c) ha hz
  rw [inversion_inversion (0 : E) one_ne_zero, sub_add_cancel] at h
  have hpos : 0 < (‖inversion (0 : E) 1 (x - (c - a))‖ ^ 2)⁻¹ :=
    inv_pos.2 (pow_pos (norm_pos_iff.2 hz) 2)
  have h2 : dist x c ^ 2 < R ^ 2 :=
    (sq_lt_sq₀ dist_nonneg (dist_nonneg.trans (mem_ball.1 hx).le)).2 (mem_ball.1 hx)
  by_contra hcon
  nlinarith [mul_nonneg hpos.le (by linarith : 0 ≤ 1 - 2 * ⟪inversion (0 : E) 1 (x - (c - a)), a⟫)]

/-- There is a linear isometry `Q` of `ℝ^{n+1}` carrying the first coordinate to the direction of
`a`: `⟪Q y, a⟫ = ‖a‖ y 0`. -/
private theorem exists_linearIsometryEquiv_inner_eq (a : E) :
    ∃ Q : E ≃ₗᵢ[ℝ] E, ∀ y, ⟪Q y, a⟫ = ‖a‖ * y 0 := by
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_apply_eq rfl
    (v := ‖a‖ • EuclideanSpace.single (0 : Fin (n + 1)) (1 : ℝ)) (w := a) (by simp [norm_smul])
  refine ⟨Q, fun y ↦ ?_⟩
  conv_lhs => rw [← hQ, LinearIsometryEquiv.inner_map_map, inner_smul_right,
    EuclideanSpace.inner_single_right]
  simp

/-! ### Hölder second derivatives through a smooth change of variables -/

/-- **Hölder second derivatives through a smooth change of variables and a smooth factor.** Let
`v` be `C²` on a bounded convex open set `H₀` with `α`-Hölder second derivative there, and let `χ`
and `φ` be `C³` on an open set `U` containing the closure of a bounded convex open set `S`, with
`χ` mapping `S` into `H₀`. Then `x ↦ φ x * v (χ x)` has `α`-Hölder second derivative on `S`. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_mul_comp {v φ : E → ℝ} {χ : E → E}
    {H₀ S U : Set E} {K α : ℝ≥0} (hα : α ≤ 1) (hH₀ : IsOpen H₀) (hH₀c : Convex ℝ H₀)
    (hH₀b : Bornology.IsBounded H₀) (hv : ContDiffOn ℝ 2 v H₀)
    (hvH : HolderOnWith K α (iteratedFDeriv ℝ 2 v) H₀) (hS : IsOpen S) (hSc : Convex ℝ S)
    (hSb : Bornology.IsBounded S) (hU : IsOpen U) (hSU : closure S ⊆ U)
    (hχ : ContDiffOn ℝ 3 χ U) (hφ : ContDiffOn ℝ 3 φ U) (hmaps : MapsTo χ S H₀) :
    ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 fun x ↦ φ x * v (χ x)) S := by
  have hK := hSb.isCompact_closure
  -- The bounds on `v` and its derivatives on `H₀`.
  obtain ⟨N, hN⟩ := hv.exists_bound_iteratedFDeriv_of_holderOnWith hH₀ hH₀c hH₀b hvH
  have hvH' (j : ℕ) (hj : j ≤ 2) := hv.holderOnWith_iteratedFDeriv_of_le hH₀ hH₀c hj hα hN hvH
  -- The bounds on `χ` and its derivatives on `S`; `χ` is Lipschitz there.
  obtain ⟨Mχ, Hχ, hMχ, hHχ⟩ :=
    hχ.exists_bound_and_holderOnWith_iteratedFDeriv_of_isCompact (k := 2) hU hα hK hSU
  obtain ⟨-, Lχ, -, hLχ⟩ :=
    hχ.exists_bound_and_holderOnWith_iteratedFDeriv_of_isCompact (k := 2) hU le_rfl hK hSU
  have hχL : HolderOnWith Lχ 1 χ S :=
    (holderOnWith_iteratedFDeriv_zero_iff.1 (hLχ 0 (by norm_num))).mono subset_closure
  -- The second derivative of `v ∘ χ` is Hölder on `S`, by the chain rule.
  have hw : ContDiffOn ℝ 2 (v ∘ χ) S :=
    hv.comp ((hχ.of_le (by norm_num)).mono (subset_closure.trans hSU)) hmaps
  have hv1 : HolderOnWith (K + 3 * N) α (fderiv ℝ v) H₀ :=
    holderOnWith_iteratedFDeriv_one_iff.1 (hvH' 1 (by norm_num))
  have hv2 : HolderOnWith (K + 3 * N) α (fderiv ℝ (fderiv ℝ v)) H₀ :=
    holderOnWith_iteratedFDeriv_one_iff.1 (holderOnWith_iteratedFDeriv_succ_iff.1 (hvH' 2 le_rfl))
  have hc1 := hv1.comp hχL hmaps
  have hc2 := hv2.comp hχL hmaps
  rw [mul_one] at hc1 hc2
  have hD2 := holderOnWith_fderiv_fderiv_comp (g := v) (τ := χ) (s := S) (α := α)
      (N₁ := N) (N₂ := N) (G₁ := Mχ) (G₂ := Mχ)
      (fun z hz ↦ hv.contDiffAt (hH₀.mem_nhds (hmaps hz)))
      (fun z hz ↦ (hχ.contDiffAt (hU.mem_nhds (hSU (subset_closure hz)))).of_le (by norm_num))
      (fun z hz ↦ by simpa only [norm_iteratedFDeriv_one] using hN 1 (by norm_num) _ (hmaps hz))
      (fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hN 2 le_rfl _ (hmaps hz))
      (fun z hz ↦ by
        simpa only [norm_iteratedFDeriv_one] using hMχ 1 (by norm_num) z (subset_closure hz))
      (fun z hz ↦ by
        rw [← norm_iteratedFDeriv_one, norm_iteratedFDeriv_fderiv]
        exact hMχ 2 le_rfl z (subset_closure hz))
      hc1 hc2
      ((holderOnWith_iteratedFDeriv_one_iff.1 (hHχ 1 (by norm_num))).mono subset_closure)
      ((holderOnWith_iteratedFDeriv_one_iff.1
        (holderOnWith_iteratedFDeriv_succ_iff.1 (hHχ 2 le_rfl))).mono subset_closure)
  have hD2' := holderOnWith_iteratedFDeriv_succ_iff.2 (holderOnWith_iteratedFDeriv_one_iff.2 hD2)
  obtain ⟨Nw, hNw⟩ := hw.exists_bound_iteratedFDeriv_of_holderOnWith hS hSc hSb hD2'
  -- The bounds on `φ` and its derivatives on `S`, and Leibniz's rule.
  obtain ⟨Mφ, Hφ, hMφ, hHφ⟩ :=
    hφ.exists_bound_and_holderOnWith_iteratedFDeriv_of_isCompact (k := 2) hU hα hK hSU
  have h := (ContinuousLinearMap.mul ℝ ℝ).holderOnWith_iteratedFDeriv_comp₂ (k := 2)
    ((hφ.of_le (by norm_num)).mono (subset_closure.trans hSU)) hw hS
    (fun j hj x hx ↦ hMφ j hj x (subset_closure hx)) hNw
    (fun j hj ↦ (hHφ j hj).mono subset_closure)
    (fun j hj ↦ hw.holderOnWith_iteratedFDeriv_of_le hS hSc hj hα hNw hD2')
  exact ⟨_, by simpa using h⟩

/-! ### The Kelvin transform at a boundary point -/

/-- The Laplacian of the Kelvin transform `v(y) = K[u(· + p)](Q y + b)` in rigidly moved
coordinates: `Δv(y) = ‖Q y + b‖^{-N-2} Δu(p + ι(Q y + b))`, `N` the dimension and `ι` the inversion
in the unit sphere about the origin. -/
private theorem laplacian_kelvinTransform_comp {u : E → ℝ} {p b : E} (Q : E ≃ₗᵢ[ℝ] E) {y : E}
    (hy : Q y + b ≠ 0) (hu : ContDiffAt ℝ 2 u (inversion 0 1 (Q y + b) + p)) :
    Δ (fun y ↦ kelvinTransform (fun z ↦ u (z + p)) (Q y + b)) y =
      ‖Q y + b‖ ^ (-(Module.finrank ℝ E : ℝ) - 2) * Δ u (inversion 0 1 (Q y + b) + p) := by
  have hcomp : (fun y ↦ kelvinTransform (fun z ↦ u (z + p)) (Q y + b)) =
      (fun z ↦ kelvinTransform (fun z ↦ u (z + p)) (z + b)) ∘ Q := rfl
  have hw : ContDiffAt ℝ 2 (fun z ↦ u (z + p)) (inversion 0 1 (Q y + b)) :=
    ContDiffAt.comp (g := u) (f := fun z ↦ z + p) _ hu (contDiffAt_id.add contDiffAt_const)
  rw [hcomp, laplacian_comp_linearIsometryEquiv_right, Function.comp_apply,
    laplacian_comp_add_right]
  beta_reduce
  rw [laplacian_kelvinTransform hy hw, laplacian_comp_add_right, smul_eq_mul]

/-- In the rotated coordinates, the hyperplane `{y | y 0 = 0}` is carried to
`{z | ⟪z, a⟫ = 1/2}` by `y ↦ Q y + (2R²)⁻¹ a`. -/
private theorem inner_add_smul_eq {a : E} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ = R) {Q : E ≃ₗᵢ[ℝ] E}
    (hQ : ∀ y, ⟪Q y, a⟫ = R * y 0) (y : E) :
    ⟪Q y + (2 * R ^ 2)⁻¹ • a, a⟫ = R * y 0 + 1 / 2 := by
  rw [inner_add_left, hQ, inner_smul_left, real_inner_self_eq_norm_sq, ha]
  simp only [RCLike.conj_to_real]
  field_simp

/-- **The Laplacian of the Kelvin transform at a boundary point is Hölder.** Let `‖a‖ = R`, so that
`c - a` lies on the sphere of radius `R` about `c`, and let `Q` rotate the first coordinate to the
direction of `a`. If `Δu = f` in the ball for a bounded `α`-Hölder `f`, then the Laplacian of the
Kelvin transform `v(y) = K[u(· + c - a)](Q y + (2R²)⁻¹ a)` is `α`-Hölder above the hyperplane
`{y | y 0 = 0}` near each point of the closed half-space. -/
private theorem exists_holderOnWith_laplacian_kelvinTransform {α : ℝ≥0} (hα1 : α ≤ 1)
    {c a : E} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ = R) {Q : E ≃ₗᵢ[ℝ] E}
    (hQ : ∀ y, ⟪Q y, a⟫ = R * y 0) {u f : E → ℝ} {K M : ℝ≥0} (hu : ContDiffOn ℝ 2 u (ball c R))
    (hΔ : ∀ x ∈ ball c R, Δ u x = f x) (hf : HolderOnWith K α f (ball c R))
    (hfb : ∀ x ∈ ball c R, ‖f x‖ ≤ M) {y₀ : E} (hy₀ : 0 ≤ y₀ 0) :
    ∃ T ∈ 𝓝 y₀, ∃ K' : ℝ≥0, HolderOnWith K' α
      (Δ fun y ↦ kelvinTransform (fun z ↦ u (z + (c - a))) (Q y + (2 * R ^ 2)⁻¹ • a))
      (T ∩ {z | 0 < z 0}) := by
  set b : E := (2 * R ^ 2)⁻¹ • a
  have hm {y : E} (hy : 0 ≤ y 0) := inversion_add_sub_mem (c := c) hR ha (z := Q y + b)
    (by rw [inner_add_smul_eq hR ha hQ]; nlinarith)
  have hball {y : E} (hy : 0 < y 0) : inversion 0 1 (Q y + b) + (c - a) ∈ ball c R :=
    (hm hy.le).2.2.1 (by rw [inner_add_smul_eq hR ha hQ]; nlinarith)
  have hz := (hm hy₀).1
  have hQc : ContDiffAt ℝ 1 (fun y : E ↦ Q y + b) y₀ :=
    (Q.contDiff.add contDiff_const).contDiffAt
  -- The weight `‖Q y + b‖^{-N-2}` and the map `Ψ` are Lipschitz near `y₀`, the weight is bounded.
  obtain ⟨Lω, tω, htω, hLω⟩ :=
    ((contDiffAt_norm_rpow_of_ne (-(Module.finrank ℝ E : ℝ) - 2) hz).comp y₀
      hQc).exists_lipschitzOnWith
  obtain ⟨LΨ, tΨ, htΨ, hLΨ⟩ := (((contDiffAt_inversion (c := 0) (R := 1) hz).comp y₀ hQc).add
    (contDiffAt_const (c := c - a))).exists_lipschitzOnWith
  have htb := ((contDiffAt_norm_rpow_of_ne (n := 0) (-(Module.finrank ℝ E : ℝ) - 2) hz).comp y₀
    (hQc.of_le zero_le_one)).continuousAt.norm.eventually_lt_const (lt_add_one _)
  set T := tω ∩ tΨ ∩ {y | ‖‖Q y + b‖ ^ (-(Module.finrank ℝ E : ℝ) - 2)‖ <
    ‖‖Q y₀ + b‖ ^ (-(Module.finrank ℝ E : ℝ) - 2)‖ + 1}
  have hωH := (hLω.mono fun y (hy : y ∈ T ∩ {z | 0 < z 0}) ↦ hy.1.1.1).holderOnWith_of_norm_le
    (M := (‖‖Q y₀ + b‖ ^ (-(Module.finrank ℝ E : ℝ) - 2)‖ + 1).toNNReal)
    (fun y hy ↦ (le_of_lt hy.1.2).trans (Real.le_coe_toNNReal _)) hα1
  have hfΨ := hf.comp (holderOnWith_one.2 (hLΨ.mono fun y (hy : y ∈ T ∩ {z | 0 < z 0}) ↦
    hy.1.1.2)) fun y hy ↦ hball hy.2
  rw [mul_one] at hfΨ
  -- On `T` above the hyperplane, `Δv = ‖Q y + b‖^{-N-2} f(Ψ y)`.
  refine ⟨T, inter_mem (inter_mem htω htΨ) htb, _, (hωH.smul_of_norm_le hfΨ
    (fun y hy ↦ (le_of_lt hy.1.2).trans (Real.le_coe_toNNReal _))
    fun y hy ↦ hfb _ (hball hy.2)).congr fun y hy ↦ ?_⟩
  rw [laplacian_kelvinTransform_comp Q (hm hy.2.le).1
    (hu.contDiffAt (isOpen_ball.mem_nhds (hball hy.2))), hΔ _ (hball hy.2)]
  rfl

/-- **Regularity of the Kelvin transform up to the flat boundary.** Under the hypotheses of
`exists_holderOnWith_laplacian_kelvinTransform`, if moreover `u` is continuous on the closed ball
and zero on the sphere, then the Kelvin transform `v` is `C²` above the hyperplane and `D²v` is
`α`-Hölder above it near the origin. -/
private theorem kelvinTransform_regularity {α : ℝ≥0} (hα : 0 < α) (hα1 : α < 1)
    {c a : E} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ = R) {Q : E ≃ₗᵢ[ℝ] E}
    (hQ : ∀ y, ⟪Q y, a⟫ = R * y 0) {u f : E → ℝ} {K M : ℝ≥0} (hu : ContDiffOn ℝ 2 u (ball c R))
    (huc : ContinuousOn u (closedBall c R)) (h0 : ∀ x ∈ sphere c R, u x = 0)
    (hΔ : ∀ x ∈ ball c R, Δ u x = f x) (hf : HolderOnWith K α f (ball c R))
    (hfb : ∀ x ∈ ball c R, ‖f x‖ ≤ M) :
    ContDiffOn ℝ 2 (fun y ↦ kelvinTransform (fun z ↦ u (z + (c - a))) (Q y + (2 * R ^ 2)⁻¹ • a))
        {y | 0 < y 0} ∧ ∃ T ∈ 𝓝 (0 : E), ∃ K₁ : ℝ≥0, HolderOnWith K₁ α
      (iteratedFDeriv ℝ 2
        fun y ↦ kelvinTransform (fun z ↦ u (z + (c - a))) (Q y + (2 * R ^ 2)⁻¹ • a))
      (T ∩ {y | 0 < y 0}) := by
  set b : E := (2 * R ^ 2)⁻¹ • a
  have hm {y : E} (hy : 0 ≤ y 0) := inversion_add_sub_mem (c := c) hR ha (z := Q y + b)
    (by rw [inner_add_smul_eq hR ha hQ]; nlinarith)
  have hball {y : E} (hy : 0 < y 0) : inversion 0 1 (Q y + b) + (c - a) ∈ ball c R :=
    (hm hy.le).2.2.1 (by rw [inner_add_smul_eq hR ha hQ]; nlinarith)
  -- The Kelvin transform is `‖Q y + b‖^{2-N} u(Ψ y)`.
  have hv : (fun y ↦ kelvinTransform (fun z ↦ u (z + (c - a))) (Q y + b)) = fun y ↦
      ‖Q y + b‖ ^ (2 - (Module.finrank ℝ E : ℝ)) * u (inversion 0 1 (Q y + b) + (c - a)) := by
    funext y
    simp [kelvinTransform_apply]
  have hQc {k : WithTop ℕ∞} : ContDiff ℝ k fun y : E ↦ Q y + b := Q.contDiff.add contDiff_const
  have hvC : ContDiffOn ℝ 2 (fun y ↦ kelvinTransform (fun z ↦ u (z + (c - a))) (Q y + b))
      {y | 0 < y 0} := by
    intro y (hy : 0 < y 0)
    have hz := (hm hy.le).1
    have hu' : ContDiffAt ℝ 2 u (inversion 0 1 (Q y + b) + (c - a)) :=
      hu.contDiffAt (isOpen_ball.mem_nhds (hball hy))
    rw [hv]
    exact (((contDiffAt_norm_rpow_of_ne _ hz).comp y hQc.contDiffAt).mul
      (ContDiffAt.comp (g := u) y hu' (((contDiffAt_inversion hz).comp y hQc.contDiffAt).add
        contDiffAt_const))).contDiffWithinAt
  have hvc : ContinuousOn (fun y ↦ kelvinTransform (fun z ↦ u (z + (c - a))) (Q y + b))
      (univ ∩ {y | 0 ≤ y 0}) := by
    rw [hv]
    refine ContinuousOn.mul (fun y hy ↦ ?_) (huc.comp (fun y hy ↦ ?_) fun y hy ↦ (hm hy.2).2.1)
    · exact (((contDiffAt_norm_rpow_of_ne (n := 0) _ (hm hy.2).1).comp y
        hQc.contDiffAt).continuousAt).continuousWithinAt
    · exact ((((contDiffAt_inversion (n := 0) (hm hy.2).1).comp y hQc.contDiffAt).add
        contDiffAt_const).continuousAt).continuousWithinAt
  refine ⟨hvC, exists_mem_nhds_holderOnWith_iteratedFDeriv_two_inter_of_laplacian_of_continuousOn
    hα hα1 isOpen_univ (hvC.mono inter_subset_right) hvc (fun y _ hy ↦ ?_)
    (fun y _ hy ↦ exists_holderOnWith_laplacian_kelvinTransform hα1.le hR ha hQ hu hΔ hf hfb hy)
    (mem_univ (0 : E)) (by simp)⟩
  rw [congrFun hv y, h0 _ ((hm hy.ge).2.2.2 (by rw [inner_add_smul_eq hR ha hQ, hy]; ring)),
    mul_zero]

/-- **The Kelvin transform is an involution.** Away from the pole `p`, the function `u` is
recovered from its Kelvin transform `v(y) = K[u(· + p)](Q y + b)` about `p`, read in the
coordinates `y = Q⁻¹(ι(x - p) - b)`: `u x = ‖x - p‖^{2-N} v(Q⁻¹(ι(x - p) - b))`. -/
private theorem eq_mul_kelvinTransform {u : E → ℝ} {p b : E} (Q : E ≃ₗᵢ[ℝ] E) {x : E}
    (hx : x ≠ p) :
    u x = ‖x - p‖ ^ (2 - (Module.finrank ℝ E : ℝ)) * kelvinTransform (fun z ↦ u (z + p))
      (Q (Q.symm (inversion 0 1 (x - p) - b)) + b) := by
  have h := kelvinTransform_kelvinTransform (fun z ↦ u (z + p)) (sub_ne_zero.2 hx)
  simp only [sub_add_cancel] at h
  rw [← h, kelvinTransform_apply, smul_eq_mul, LinearIsometryEquiv.apply_symm_apply,
    sub_add_cancel]

/-- The coordinates `χ x = Q⁻¹(ι(x - (c - a)) - (2R²)⁻¹ a)` of the inverse Kelvin chart send the
point `c + a` of the sphere to the origin and the ball into the half-space `{y | 0 < y 0}`. -/
private theorem kelvinChart_symm_apply {c a : E} {R : ℝ} (hR : 0 < R) (ha : ‖a‖ = R)
    {Q : E ≃ₗᵢ[ℝ] E} (hQ : ∀ y, ⟪Q y, a⟫ = R * y 0) :
    Q.symm (inversion 0 1 (c + a - (c - a)) - (2 * R ^ 2)⁻¹ • a) = 0 ∧
      ∀ x ∈ ball c R, 0 < (Q.symm (inversion 0 1 (x - (c - a)) - (2 * R ^ 2)⁻¹ • a)) 0 := by
  refine ⟨?_, fun x hx ↦ ?_⟩
  · rw [show c + a - (c - a) = (2 : ℝ) • a by rw [two_smul]; abel, inversion_zero_one_eq,
      norm_smul, ha, smul_smul]
    convert Q.symm.map_zero using 2
    rw [sub_eq_zero]
    congr 1
    norm_num
    field_simp
  · have h := inner_add_smul_eq hR ha hQ (Q.symm (inversion 0 1 (x - (c - a)) - (2 * R ^ 2)⁻¹ • a))
    rw [LinearIsometryEquiv.apply_symm_apply, sub_add_cancel] at h
    nlinarith [one_half_lt_inner_inversion ha hx]

/-- **`C^{2,α}` regularity at the boundary of a ball.** Let `0 < α < 1` and let `u` be `C²` in the
ball `B(c, R)`, continuous on the closed ball and zero on the sphere, with `Δu = f` in the ball for
a bounded `α`-Hölder `f`. Then near each point `ξ` of the sphere, `D²u` is `α`-Hölder on the part
of the ball. -/
private theorem exists_holderOnWith_iteratedFDeriv_two_ball_inter_ball {α : ℝ≥0} (hα : 0 < α)
    (hα1 : α < 1) {c ξ : E} {R : ℝ} (hR : 0 < R) (hξ : ξ ∈ sphere c R) {u f : E → ℝ}
    {K M : ℝ≥0} (hu : ContDiffOn ℝ 2 u (ball c R)) (huc : ContinuousOn u (closedBall c R))
    (h0 : ∀ x ∈ sphere c R, u x = 0) (hΔ : ∀ x ∈ ball c R, Δ u x = f x)
    (hf : HolderOnWith K α f (ball c R)) (hfb : ∀ x ∈ ball c R, ‖f x‖ ≤ M) :
    ∃ ρ > 0, ∃ L : ℝ≥0, HolderOnWith L α (iteratedFDeriv ℝ 2 u) (ball ξ ρ ∩ ball c R) := by
  -- The Kelvin transform `v` about the antipode `c - a` of `ξ = c + a`, in coordinates where
  -- `⟪Q y, a⟫ = R y 0`, is `C^{2,α}` up to the hyperplane near the origin.
  set a := ξ - c with ha_def
  have ha : ‖a‖ = R := by rw [ha_def, ← dist_eq_norm]; exact hξ
  have hξa : ξ = c + a := by rw [ha_def, add_sub_cancel]
  obtain ⟨Q, hQ⟩ := exists_linearIsometryEquiv_inner_eq a
  rw [ha] at hQ
  obtain ⟨hvC, T₁, hT₁, K₁, hK₁⟩ := kelvinTransform_regularity hα hα1 hR ha hQ hu huc h0 hΔ hf hfb
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT₁
  -- Back to `u`: `u = φ · (v ∘ χ)` away from `c - a`, with `χ` and `φ` smooth there.
  set χ : E → E := fun x ↦ Q.symm (inversion 0 1 (x - (c - a)) - (2 * R ^ 2)⁻¹ • a)
  set φ : E → ℝ := fun x ↦ ‖x - (c - a)‖ ^ (2 - (Module.finrank ℝ E : ℝ))
  obtain ⟨hχξ, hχpos⟩ := kelvinChart_symm_apply hR ha hQ
  replace hχξ : χ (c + a) = 0 := hχξ
  have hχs : ContDiffOn ℝ 3 χ {c - a}ᶜ := fun x hx ↦
    (Q.symm.contDiff.contDiffAt.comp x (((contDiffAt_inversion (sub_ne_zero.2 hx)).comp x
      (contDiffAt_id.sub contDiffAt_const)).sub contDiffAt_const)).contDiffWithinAt
  have hφs : ContDiffOn ℝ 3 φ {c - a}ᶜ := fun x hx ↦
    ((contDiffAt_norm_rpow_of_ne _ (sub_ne_zero.2 hx)).comp x
      (contDiffAt_id.sub contDiffAt_const)).contDiffWithinAt
  -- A radius `ρ < 2R = dist ξ (c - a)` such that `χ` maps the ball near `ξ` into the half-ball.
  have hpξ : dist ξ (c - a) = 2 * R := by
    rw [dist_eq_norm, hξa, show c + a - (c - a) = (2 : ℝ) • a by rw [two_smul]; abel, norm_smul,
      ha]
    norm_num
  have hξp : ξ ∈ ({c - a}ᶜ : Set E) := fun h ↦ by
    rw [mem_singleton_iff.1 h, dist_self] at hpξ
    linarith
  obtain ⟨ρ₀, hρ₀, hρ₀χ⟩ := Metric.mem_nhds_iff.1 ((hχs.contDiffAt
    (isOpen_compl_singleton.mem_nhds hξp)).continuousAt.preimage_mem_nhds
      (by rw [hξa, hχξ]; exact ball_mem_nhds 0 hr))
  have hSp : ∀ x ∈ closedBall ξ (min ρ₀ R), x ≠ c - a := fun x hx h ↦ by
    rw [h, mem_closedBall, dist_comm, hpξ] at hx
    linarith [min_le_right ρ₀ R]
  obtain ⟨L, hL⟩ := exists_holderOnWith_iteratedFDeriv_two_mul_comp (χ := χ) (φ := φ)
    (S := ball ξ (min ρ₀ R) ∩ ball c R) hα1.le
    (isOpen_ball.inter (EuclideanSpace.isOpen_setOf_pos_apply 0))
    ((convex_ball _ _).inter
      (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin (n + 1)) : E →L[ℝ] ℝ).isLinear 0))
    (isBounded_ball.subset inter_subset_left) (hvC.mono inter_subset_right)
    (hK₁.mono (inter_subset_inter_left _ hrT)) (isOpen_ball.inter isOpen_ball)
    ((convex_ball _ _).inter (convex_ball _ _)) (isBounded_ball.subset inter_subset_left)
    isOpen_compl_singleton
    (fun x hx ↦ hSp x ((closure_mono inter_subset_left).trans closure_ball_subset_closedBall hx))
    hχs hφs fun x hx ↦ ⟨hρ₀χ (ball_subset_ball (min_le_left _ _) hx.1), hχpos x hx.2⟩
  refine ⟨min ρ₀ R, lt_min hρ₀ hR, L, hL.congr fun x hx ↦ ?_⟩
  exact ((eventuallyEq_of_mem (isOpen_compl_singleton.mem_nhds (ne_sub_of_mem_ball ha hx.2))
    fun y hy ↦ (eq_mul_kelvinTransform Q hy).symm).iteratedFDeriv ℝ 2).eq_of_nhds

end PDE

namespace CkHolderSpaceOn

open PDE

variable {n : ℕ} {α : ℝ≥0} {Ω : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- A function `u` that is `C²` in a ball `Ω = B(x₀, R)`, continuous on the closed ball and zero
on the sphere, whose second derivative is `α`-Hölder in the ball, defines an element of
`C^{2,α}(Ω)` vanishing on `∂Ω`. -/
private theorem exists_mem_vanishingOnFrontierSubmodule_extend_eq {α : ℝ≥0}
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ} (hR : 0 < R)
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball x₀ R)
    {u : EuclideanSpace ℝ (Fin (n + 1)) → ℝ} (hu : ContDiffOn ℝ 2 u (ball x₀ R))
    (huc : ContinuousOn u (closedBall x₀ R)) (h0 : ∀ x ∈ sphere x₀ R, u x = 0) {L : ℝ≥0}
    (hL : HolderOnWith L α (_root_.iteratedFDeriv ℝ 2 u) (ball x₀ R)) :
    ∃ U ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ,
      ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))), U.extend x = u x := by
  obtain ⟨N, hN⟩ := hu.exists_bound_iteratedFDeriv_of_holderOnWith isOpen_ball (convex_ball x₀ R)
    isBounded_ball hL
  have hbdd (i : ℕ) (hi : i ≤ 2) : ∃ C, ∀ x : Ω, ‖_root_.iteratedFDeriv ℝ i u x‖ ≤ C :=
    ⟨N, fun x ↦ hN i hi x (hball ▸ x.property)⟩
  rw [← hball] at hu hL
  set U := ofContDiffOn (k := 2) u hu hbdd ⟨L, HolderWith.restrict_iff.2 hL⟩
  have hUe {x : EuclideanSpace ℝ (Fin (n + 1))} (hx : x ∈ Ω) : U.extend x = u x := by
    rw [extend_apply_of_mem U hx]
    exact ofContDiffOn_apply _ _ _ _ _
  refine ⟨U, (mem_vanishingOnFrontierSubmodule_iff).2 fun x hx ↦ ?_, fun x hx ↦ hUe hx⟩
  -- At a point of the sphere, `u` tends to its boundary value `0` along the ball.
  rw [hball, frontier_ball x₀ hR.ne'] at hx
  have h := (huc x (sphere_subset_closedBall hx)).tendsto.mono_left
    (nhdsWithin_mono x ball_subset_closedBall)
  rw [h0 x hx, ← hball] at h
  exact h.congr' (eventually_nhdsWithin_of_forall fun y hy ↦ (hUe hy).symm)

/-- **Kellogg's theorem on balls.** Let `0 < α < 1` and let `Ω ⊆ ℝ^{n+1}` be a ball. For every
`f ∈ C^{0,α}(Ω)` the Dirichlet problem `Δu = f` in `Ω`, `u = 0` on `∂Ω`, has a solution
`u ∈ C^{2,α}(Ω)`: the Laplacian maps the elements of `C^{2,α}(Ω)` vanishing on `∂Ω` onto
`C^{0,α}(Ω)`. The solution is unique by the maximum principle
(`TauCeti.CkHolderSpaceOn.injOn_nonDivergenceOperatorL`). -/
theorem surjective_laplacianL_comp_subtypeL_of_eq_ball (hα₀ : 0 < α) (hα₁ : α < 1)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball x₀ R) :
    Function.Surjective
      (laplacianL α Ω ℝ ∘L (vanishingOnFrontierSubmodule 2 α Ω ℝ).subtypeL) := by
  intro f
  rcases le_or_gt R 0 with hR | hR
  · -- An empty ball carries no functions to solve for.
    refine ⟨0, HolderSpace.ext fun x ↦ ?_⟩
    have hx : (x : EuclideanSpace ℝ (Fin (n + 1))) ∈ (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) :=
      x.property
    rw [hball, ball_eq_empty.2 hR] at hx
    exact hx.elim
  -- Perron's solution of `Δu = F` with zero boundary values, `F` a Hölder extension of `f`.
  obtain ⟨F, hFeq, hFH, hFb⟩ := f.exists_holderOnWith_closure_and_norm_le hα₀
  have hcl : closure (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = closedBall x₀ R := by
    rw [hball, closure_ball x₀ hR.ne']
  replace hFH : HolderOnWith ‖f‖₊ α F (closedBall x₀ R) := hcl ▸ hFH
  replace hFb : ∀ x ∈ closedBall x₀ R, ‖F x‖ ≤ ‖f‖ := hcl ▸ hFb
  obtain ⟨u, hu, huc, hΔ, hbd, hloc⟩ :=
    exists_contDiffOn_laplacian_eq_continuousOn_closure_eqOn_frontier hα₀ hα₁ isOpen_ball
      isBounded_ball exists_isBarrier_ball
      (isBounded_iff_forall_norm_le.2 ⟨‖f‖, by
        rintro _ ⟨x, hx, rfl⟩
        exact hFb x (ball_subset_closedBall hx)⟩)
      (fun x hx ↦ ⟨_, isOpen_ball.mem_nhds hx, _, hFH.mono ball_subset_closedBall⟩)
      (continuousOn_const (c := (0 : ℝ)))
  rw [closure_ball x₀ hR.ne'] at huc
  rw [frontier_ball x₀ hR.ne'] at hbd
  -- `D²u` is `α`-Hölder near every point of the closed ball, hence on the ball.
  obtain ⟨L, -, hL, -⟩ := (isCompact_closedBall x₀ R).exists_holderOnWith_and_norm_le_of_subset
    ball_subset_closedBall (f := _root_.iteratedFDeriv ℝ 2 u) (α := α) fun x hx ↦ by
      rcases (mem_closedBall.1 hx).lt_or_eq with hx | hx
      · obtain ⟨T, hT, K, hK⟩ := hloc x (mem_ball.2 hx)
        obtain ⟨ρ, hρ, hρT⟩ := Metric.mem_nhds_iff.1 hT
        exact ⟨ρ, hρ, K, hK.mono (inter_subset_left.trans hρT)⟩
      · exact exists_holderOnWith_iteratedFDeriv_two_ball_inter_ball hα₀ hα₁ hR hx hu huc
          (fun y hy ↦ hbd hy) hΔ (hFH.mono ball_subset_closedBall) (M := ‖f‖₊)
          fun y hy ↦ hFb y (ball_subset_closedBall hy)
  obtain ⟨U, hU, hUe⟩ := exists_mem_vanishingOnFrontierSubmodule_extend_eq hR hball hu huc
    (fun y hy ↦ hbd hy) hL
  refine ⟨⟨U, hU⟩, HolderSpace.ext fun x ↦ ?_⟩
  rw [ContinuousLinearMap.comp_apply, Submodule.subtypeL_apply, Submodule.coe_mk,
    laplacianL_apply U x (eventually_of_mem (Ω.isOpen.mem_nhds x.property) fun y hy ↦ hUe y hy),
    hΔ x (hball ▸ x.property), hFeq x]

section MethodOfContinuity

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  (hΩ : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))).IsLipschitzDomain E')
  (hb : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin (n + 1))))) (hα₁ : α < 1)

include hΩ hb in
/-- **The Dirichlet problem on a ball is well posed in `C^{2,α}`.** Let `0 < α < 1`, let
`Ω ⊆ ℝ^{n+1}` be a ball, and let `L u = ∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u` have coefficients in
`C^{0,α}(Ω)` with `a` uniformly elliptic and `c ≤ 0`. Then `L` is an isomorphism of Banach spaces
from the elements of `C^{2,α}(Ω)` vanishing on `∂Ω` onto `C^{0,α}(Ω)`. -/
theorem isInvertible_nonDivergenceOperatorL_comp_subtypeL_of_eq_ball (hα₀ : 0 < α)
    {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball x₀ R)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    (hc : ∀ x, c x ≤ 0) :
    (nonDivergenceOperatorL hΩ hb hα₁.le a b c ∘L
      (vanishingOnFrontierSubmodule 2 α Ω ℝ).subtypeL).IsInvertible :=
  isInvertible_nonDivergenceOperatorL_comp_subtypeL hΩ hb hα₁ hα₀
    (hball ▸ hasC2HolderBoundary_ball x₀ R hα₁.le) hlam ha hc
    (surjective_laplacianL_comp_subtypeL_of_eq_ball hα₀ hα₁ hball)

include hΩ hb in
/-- **The Dirichlet problem on a ball with boundary values in `C^{2,α}`** (Gilbarg–Trudinger,
Theorem 6.14, for balls). Under the hypotheses of
`TauCeti.CkHolderSpaceOn.isInvertible_nonDivergenceOperatorL_comp_subtypeL_of_eq_ball`, for every
`f ∈ C^{0,α}(Ω)` and every `φ ∈ C^{2,α}(Ω)` there is exactly one `u ∈ C^{2,α}(Ω)` with
`∑ᵢⱼ aⁱʲ ∂ᵢ∂ⱼu + ∑ᵢ bⁱ ∂ᵢu + c u = f` in `Ω` and `u = φ` on `∂Ω`, in the sense that `u - φ`
vanishes on `∂Ω`. -/
theorem existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq_of_eq_ball
    (hα₀ : 0 < α) {x₀ : EuclideanSpace ℝ (Fin (n + 1))} {R : ℝ}
    (hball : (Ω : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball x₀ R)
    {a : Fin (n + 1) → Fin (n + 1) → HolderSpace α Ω ℝ} {b : Fin (n + 1) → HolderSpace α Ω ℝ}
    {c : HolderSpace α Ω ℝ} {lam : ℝ} (hlam : 0 < lam)
    (ha : ∀ (x : Ω) (ξ : EuclideanSpace ℝ (Fin (n + 1))),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a i j x).toQuadraticForm' ξ)
    (hc : ∀ x, c x ≤ 0) (f : HolderSpace α Ω ℝ) (φ : CkHolderSpaceOn 2 α Ω ℝ) :
    ∃! u : CkHolderSpaceOn 2 α Ω ℝ, u - φ ∈ vanishingOnFrontierSubmodule 2 α Ω ℝ ∧
      nonDivergenceOperatorL hΩ hb hα₁.le a b c u = f :=
  existsUnique_sub_mem_vanishingOnFrontierSubmodule_and_nonDivergenceOperatorL_eq hΩ hb hα₁ hα₀
    (hball ▸ hasC2HolderBoundary_ball x₀ R hα₁.le) hlam ha hc
    (surjective_laplacianL_comp_subtypeL_of_eq_ball hα₀ hα₁ hball) f φ

end MethodOfContinuity

end CkHolderSpaceOn

end TauCeti

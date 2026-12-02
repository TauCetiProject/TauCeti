/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Normed.Operator.CompleteCodomain
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Calculus.IteratedFDeriv.Prod
import TauCeti.Analysis.Calculus.ParametricFDeriv
import TauCeti.Analysis.Calculus.SmoothSeries
import TauCeti.Analysis.Complex.Parameter.Deriv
import TauCeti.Analysis.Complex.UniformLimit
import TauCeti.Analysis.Complex.WeaklyHolomorphic

/-!
# Parameter derivatives of families of holomorphic functions

Let `H : X × ℂ → G` be a map from the product of a real normed space `X` of parameters and the
complex plane into a complex normed space `G`. Suppose that `H` is jointly `C^n` on an open
product `W ×ˢ V`, and that `z ↦ H (x, z)` is holomorphic on `V` for every `x ∈ W`.

The complex derivative of a real `C²` holomorphic function is holomorphic without any
completeness of `G` (`ContDiffOn.differentiableOn_deriv`). This is the holomorphy of parameter
derivatives (`TauCeti.differentiableAt_fderiv_slice`) applied to the family of translates
`(y, w) ↦ f (y + w)`, whose parameter derivative at `0` is the real derivative of `f`. Applied to
the slices of `H`, the complex derivative `deriv (H (x, ·))` is holomorphic in `z`
(`ContDiffOn.differentiableOn_deriv_snd`), and it is jointly `C^m` for `m + 1 ≤ n`
(`ContDiffOn.contDiffOn_deriv_snd`).

Every parameter derivative of order `k < n` is again holomorphic in `z`
(`ContDiffOn.differentiableOn_iteratedFDeriv_slice`), and it commutes with the complex derivative
(`ContDiffOn.iteratedFDeriv_deriv_comm`). When `G` is complete, the sharp-order parameter
derivatives of order `k ≤ n` are also holomorphic in `z`
(`ContDiffOn.differentiableOn_iteratedFDeriv_partial`), via uniform convergence of difference
quotients and weak holomorphy.

Holomorphy of parameter derivatives is what lets estimates for holomorphic functions of `z`,
such as Runge approximation (`TauCeti.Analysis.Complex.Runge.Parameter`), be applied to every
parameter derivative of a family. Such estimates bound parameter derivatives only. The Cauchy
estimates recover from them every mixed derivative in `(x, z)`: if `H` is `C^m`, `0 < r`,
`closedBall z r ⊆ V` and the parameter derivatives of order at most `m` at `x` are bounded by `B`
on `closedBall z r`, then
`‖iteratedFDeriv ℝ m H (x, z)‖ ≤ (1 + 2 ^ m / r) ^ m * B`
(`ContDiffOn.norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_partial_le`). Neither
finite-dimensionality of `X` nor completeness of `G` is needed. The proof splits off one
derivative at a time: the derivative of `(x, z) ↦ ∂ₓʲ H (x, z)` consists of `∂ₓʲ⁺¹ H` and
`∂_z ∂ₓʲ H = ∂ₓʲ ∂_z H`, and the Cauchy estimate on a circle of radius `r / 2` bounds the
parameter derivatives of `∂_z H` on `closedBall z (r / 2)` by `2 / r` times those of `H` on
`closedBall z r`.

When `G` is complete, these mixed-derivative Cauchy bounds yield joint `C^N` smoothness of a
series `∑' i, H i` on `W ×ˢ ball z₀ r` from eventual (`Filter.cofinite`) slice holomorphy on
`W ×ˢ ball z₀ (2 * r)` and per-order eventual summable bounds on parameter derivatives on
`W ×ˢ ball z₀ (2 * r)`
(`TauCeti.contDiffOn_tsum_of_eventually_norm_iteratedFDeriv_partial_le`), as used in constructing
solutions of the inhomogeneous Cauchy–Riemann equation depending smoothly or holomorphically on
parameters by exhaustion.

## References

* L. Hörmander, *An Introduction to Complex Analysis in Several Variables*, 3rd ed.,
  North-Holland, 1990, Chapter I, Section 1.2 (the Cauchy inequalities) and Theorem 1.4.4 (the
  inhomogeneous Cauchy–Riemann equation on an open subset of the plane).

The approach follows the mixed-derivative calculus of Tau Ceti pull request 43183.
-/

public section

open Complex Filter Metric Set Topology TauCeti

namespace ContDiffOn

variable {X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G]
  [NormedSpace ℂ G] {W : Set X} {V : Set ℂ} {H : X × ℂ → G}

/-! ### Holomorphy of derivatives in the parameters and in the complex variable -/

/-- **Holomorphy of the complex derivative.** If `f : ℂ → G` is real `C²` and holomorphic on an
open set `V`, then its complex derivative `deriv f` is holomorphic on `V`. Unlike
`DifferentiableOn.deriv`, this needs no completeness of `G`. -/
theorem differentiableOn_deriv {f : ℂ → G} (hf : ContDiffOn ℝ 2 f V) (hV : IsOpen V)
    (hhol : DifferentiableOn ℂ f V) : DifferentiableOn ℂ (deriv f) V := by
  intro z hz
  have hV' : ∀ᶠ y : ℂ in 𝓝 0, y + z ∈ V :=
    (continuous_id.add continuous_const).continuousAt.preimage_mem_nhds
      (by simpa using hV.mem_nhds hz)
  -- The family of translates `y ↦ f (y + ·)` has parameter derivative `fderiv ℝ f` at `0`.
  have hD : DifferentiableAt ℂ (fun w ↦ fderiv ℝ (fun y : ℂ ↦ f (y + w)) 0) z := by
    refine differentiableAt_fderiv_slice (h := fun y w ↦ f (y + w)) ?_ ?_
    · exact (hf.contDiffAt (by simpa using hV.mem_nhds hz)).comp (0, z)
        (contDiffAt_fst.add contDiffAt_snd)
    · filter_upwards [hV'] with y hy
      exact (hhol.differentiableAt (hV.mem_nhds hy)).comp z (differentiableAt_id.const_add y)
  simp_rw [fderiv_comp_add_right, zero_add] at hD
  refine (((ContinuousLinearMap.apply ℝ G (1 : ℂ)).differentiableAt_comp_of_map_smul
    (fun c L ↦ by simp) hD).congr_of_eventuallyEq ?_).differentiableWithinAt
  filter_upwards [hV.mem_nhds hz] with w hw
  simp [(hhol.differentiableAt (hV.mem_nhds hw)).fderiv_restrictScalars_eq_smul_deriv ℝ]

/-- **Holomorphy of the complex derivative of a family.** If `H : X × ℂ → G` is `C²` on
`W ×ˢ V` with `V` open, and `x ∈ W` is such that `z ↦ H (x, z)` is holomorphic on `V`, then the
complex derivative `deriv (fun w ↦ H (x, w))` is holomorphic on `V`. This needs no completeness of
`G`. -/
theorem differentiableOn_deriv_snd (hH : ContDiffOn ℝ 2 H (W ×ˢ V)) (hV : IsOpen V) {x : X}
    (hx : x ∈ W) (hhol : DifferentiableOn ℂ (fun z ↦ H (x, z)) V) :
    DifferentiableOn ℂ (deriv fun w ↦ H (x, w)) V :=
  (hH.comp (contDiffOn_const.prodMk contDiffOn_id) fun _ hz ↦ ⟨hx, hz⟩).differentiableOn_deriv
    hV hhol

/-- **Regularity of the complex derivative.** If `H : X × ℂ → G` is `C^n` on an open product
`W ×ˢ V` and holomorphic in its complex variable on `V`, then for `m + 1 ≤ n` its complex
derivative `(x, z) ↦ deriv (fun w ↦ H (x, w)) z` is `C^m` on `W ×ˢ V`. -/
theorem contDiffOn_deriv_snd {m n : WithTop ℕ∞} (hH : ContDiffOn ℝ n H (W ×ˢ V))
    (hW : IsOpen W) (hV : IsOpen V) (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V)
    (hmn : m + 1 ≤ n) :
    ContDiffOn ℝ m (fun p : X × ℂ ↦ deriv (fun w ↦ H (p.1, w)) p.2) (W ×ˢ V) := by
  have hU : IsOpen (W ×ˢ V) := hW.prod hV
  refine ((hH.fderiv_of_isOpen hU hmn).clm_apply
    (contDiffOn_const (c := ((0 : X), (1 : ℂ))))).congr fun p hp ↦ ?_
  exact deriv_slice_right_eq_fderiv_apply_zero_one
    ((hH.contDiffAt (hU.mem_nhds hp)).differentiableAt
      (zero_lt_one.trans_le (le_add_self.trans hmn)).ne')
    ((hhol p.1 hp.1).differentiableAt (hV.mem_nhds hp.2))

/-! ### Commutation of parameter derivatives with the complex derivative -/

/-- First-order commutation of the parameter derivative with the complex derivative: both are
the second derivative of `H` in the directions `(v, 0)` and `(0, 1)`. -/
private theorem fderiv_deriv_comm (hH : ContDiffOn ℝ 2 H (W ×ˢ V)) (hW : IsOpen W)
    (hV : IsOpen V) (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {x : X}
    (hx : x ∈ W) {z : ℂ} (hz : z ∈ V) :
    fderiv ℝ (fun y ↦ deriv (fun w ↦ H (y, w)) z) x =
      deriv (fun w ↦ fderiv ℝ (fun y ↦ H (y, w)) x) z := by
  have hH2 : ContDiffAt ℝ 2 H (x, z) := hH.contDiffAt ((hW.prod hV).mem_nhds ⟨hx, hz⟩)
  have hholx : ∀ᶠ y in 𝓝 x, DifferentiableAt ℂ (fun w ↦ H (y, w)) z :=
    eventually_of_mem (hW.mem_nhds hx) fun y hy ↦ (hhol y hy).differentiableAt (hV.mem_nhds hz)
  -- In `y`, the complex derivative is the real derivative of the slice applied to `1`, whose
  -- parameter derivative is given by the mixed-derivative identity.
  have hF : ContDiffAt ℝ (minSmoothness ℝ 2) H (x, z) := by
    rwa [minSmoothness_of_isRCLikeNormedField]
  have hD := ((ContinuousLinearMap.apply ℝ G (1 : ℂ)).hasFDerivAt.comp x
    (hasFDerivAt_spatialFDeriv hF)).congr_of_eventuallyEq
    (f₁ := fun y ↦ deriv (fun w ↦ H (y, w)) z) (by
      filter_upwards [hholx] with y hy
      simp [hy.fderiv_restrictScalars_eq_smul_deriv ℝ])
  rw [hD.fderiv, ← one_smul ℂ (deriv _ z), ← (differentiableAt_fderiv_slice
    (h := fun y w ↦ H (y, w)) hH2 hholx).fderiv_restrictScalars_eq_smul_deriv ℝ]
  ext v
  simp

/-- **Commutation of parameter derivatives with the complex derivative.** If `H : X × ℂ → G` is
`C^n` on an open product `W ×ˢ V` and holomorphic in its complex variable on `V`, then for
`k + 1 ≤ n`, `x ∈ W` and `z ∈ V`, the `k`-th parameter derivative of the complex derivative of
`H` is the complex derivative of its `k`-th parameter derivative. -/
theorem iteratedFDeriv_deriv_comm {n : WithTop ℕ∞} (hH : ContDiffOn ℝ n H (W ×ˢ V))
    (hW : IsOpen W) (hV : IsOpen V) (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V)
    {k : ℕ} (hk : k + 1 ≤ n) {x : X} (hx : x ∈ W) {z : ℂ} (hz : z ∈ V) :
    iteratedFDeriv ℝ k (fun y ↦ deriv (fun w ↦ H (y, w)) z) x =
      deriv (fun w ↦ iteratedFDeriv ℝ k (fun y ↦ H (y, w)) x) z := by
  induction k generalizing x with
  | zero =>
    -- The zeroth derivative is the value, read as a multilinear map in no variables.
    let e : G →L[ℝ] ContinuousMultilinearMap ℝ (fun _ : Fin 0 ↦ X) G :=
      (continuousMultilinearCurryFin0 ℝ X G).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have he : ∀ y, iteratedFDeriv ℝ 0 (fun x' ↦ H (x', y)) x = e (H (x, y)) := fun y ↦ by
      ext; simp [e]
    simp_rw [he]
    rw [e.deriv_comp_of_map_smul (fun c y ↦ by ext; simp [e])
      ((hhol x hx).differentiableAt (hV.mem_nhds hz))]
    ext
    simp [e]
  | succ k ih =>
    -- Uncurry the parameter derivative of the `k`-th derivative, commute it with `deriv` by the
    -- first-order case applied to the `k`-th derivative, and commute `deriv` with uncurrying.
    have hk' : (k : WithTop ℕ∞) + 1 ≤ n := le_trans (by norm_cast; omega) hk
    have hHk := hH.contDiffOn_iteratedFDeriv_partial (hW.prod hV) (k := k) (m := 2)
      (by push_cast at hk; rwa [add_assoc, one_add_one_eq_two] at hk)
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ X) G).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    have he : ∀ (f : X → G) y,
        iteratedFDeriv ℝ (k + 1) f y = e (fderiv ℝ (iteratedFDeriv ℝ k f) y) := fun f y ↦ by
      rw [iteratedFDeriv_succ_eq_comp_left]
      simp only [e, Function.comp_apply, ContinuousLinearEquiv.coe_coe,
        LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    have hev : iteratedFDeriv ℝ k (fun y ↦ deriv (fun w ↦ H (y, w)) z) =ᶠ[𝓝 x]
        fun y ↦ deriv (fun w ↦ iteratedFDeriv ℝ k (fun y' ↦ H (y', w)) y) z := by
      filter_upwards [hW.mem_nhds hx] with y hy using ih hk' hy
    simp_rw [he]
    have hholk (x' : X) (hx' : x' ∈ W) :
        DifferentiableOn ℂ (fun w ↦ iteratedFDeriv ℝ k (fun y ↦ H (y, w)) x') V :=
      hH.differentiableOn_iteratedFDeriv_slice (h := fun y w ↦ H (y, w)) hW hV hhol hk' hx'
    rw [hev.fderiv_eq, fderiv_deriv_comm hHk hW hV hholk hx hz,
      e.deriv_comp_of_map_smul (fun c f ↦ by ext; simp [e])
        (differentiableAt_fderiv_slice (h := fun y w ↦ iteratedFDeriv ℝ k (fun y' ↦ H (y', w)) y)
          (hHk.contDiffAt ((hW.prod hV).mem_nhds ⟨hx, hz⟩))
          (eventually_of_mem (hW.mem_nhds hx) fun y hy ↦
            (hholk y hy).differentiableAt (hV.mem_nhds hz)))]

/-! ### Mixed derivatives from parameter derivatives -/

/-- **Cauchy estimate for parameter derivatives of the complex derivative.** If the `k`-th
parameter derivatives of `H` at `x` are bounded by `B` on the circle `sphere w ρ`, then the
`k`-th parameter derivative at `x` of the complex derivative of `H` at `w` has norm at most
`B / ρ`. -/
private theorem norm_iteratedFDeriv_deriv_le {n : WithTop ℕ∞} (hH : ContDiffOn ℝ n H (W ×ˢ V))
    (hW : IsOpen W) (hV : IsOpen V) (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V)
    {k : ℕ} (hk : k + 1 ≤ n) {x : X} (hx : x ∈ W) {w : ℂ} {ρ B : ℝ} (hρ : 0 < ρ)
    (hball : closedBall w ρ ⊆ V)
    (hB : ∀ ζ ∈ sphere w ρ, ‖iteratedFDeriv ℝ k (fun y ↦ H (y, ζ)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ k (fun y ↦ deriv (fun w' ↦ H (y, w')) w) x‖ ≤ B / ρ := by
  rw [hH.iteratedFDeriv_deriv_comm hW hV hhol hk hx (hball (mem_closedBall_self hρ.le))]
  exact Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hρ
    ((hH.differentiableOn_iteratedFDeriv_slice (h := fun y w ↦ H (y, w)) hW hV hhol hk hx).mono
      (closure_ball_subset_closedBall.trans hball)).diffContOnCl hB

/-- Near a point of `W ×ˢ V`, the derivative of `(x, z) ↦ ∂ₓʲ H (x, z)` sends `(a, b)` to
`∂ₓʲ⁺¹ H (x, z) (a, ·) + b • ∂ₓʲ ∂_z H (x, z)`. -/
private theorem fderiv_iteratedFDeriv_partial_apply (hW : IsOpen W) (hV : IsOpen V) {j : ℕ}
    {n : WithTop ℕ∞} (hH : ContDiffOn ℝ n H (W ×ˢ V)) (hjn : (j : WithTop ℕ∞) + 1 ≤ n)
    (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {p : X × ℂ} (hp : p ∈ W ×ˢ V)
    (a : X) (b : ℂ) :
    fderiv ℝ (fun q : X × ℂ ↦ iteratedFDeriv ℝ j (fun y ↦ H (y, q.2)) q.1) p (a, b) =
      continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ X) G
          (iteratedFDeriv ℝ (j + 1) (fun y ↦ H (y, p.2)) p.1) a +
        b • iteratedFDeriv ℝ j (fun y ↦ deriv (fun w ↦ H (y, w)) p.2) p.1 := by
  have hU : IsOpen (W ×ˢ V) := hW.prod hV
  have hFd : DifferentiableAt ℝ
      (fun q : X × ℂ ↦ iteratedFDeriv ℝ j (fun y ↦ H (y, q.2)) q.1) p :=
    ((hH.contDiffOn_iteratedFDeriv_partial hU (m := 1) hjn).contDiffAt
      (hU.mem_nhds hp)).differentiableAt one_ne_zero
  have hhol' := (hH.differentiableOn_iteratedFDeriv_slice (h := fun y w ↦ H (y, w)) hW hV hhol
    hjn hp.1).differentiableAt (hV.mem_nhds hp.2)
  rw [fderiv_apply_eq_fderiv_slice_left_add_fderiv_slice_right hFd,
    hhol'.fderiv_restrictScalars_eq_smul_deriv ℝ,
    ← hH.iteratedFDeriv_deriv_comm hW hV hhol hjn hp.1 hp.2, iteratedFDeriv_succ_eq_comp_left]
  simp

/-- The `m`-th derivative of the derivative of `(x, z) ↦ ∂ₓʲ H (x, z)` in a fixed direction `u`
is bounded by `‖u‖` times the sum of the `m`-th derivatives of `∂ₓʲ⁺¹ H` and of `∂ₓʲ ∂_z H`. -/
private theorem norm_iteratedFDeriv_fderiv_apply_le (hW : IsOpen W) (hV : IsOpen V) {m j : ℕ}
    (hH : ContDiffOn ℝ (m + 1 + j : ℕ) H (W ×ˢ V))
    (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {x : X} (hx : x ∈ W) {z : ℂ}
    (hz : z ∈ V) (u : X × ℂ) :
    ‖iteratedFDeriv ℝ m (fun p ↦
        fderiv ℝ (fun q : X × ℂ ↦ iteratedFDeriv ℝ j (fun y ↦ H (y, q.2)) q.1) p u) (x, z)‖ ≤
      ‖u‖ * (‖iteratedFDeriv ℝ m
          (fun p : X × ℂ ↦ iteratedFDeriv ℝ (j + 1) (fun y ↦ H (y, p.2)) p.1) (x, z)‖ +
        ‖iteratedFDeriv ℝ m (fun p : X × ℂ ↦
          iteratedFDeriv ℝ j (fun y ↦ deriv (fun w ↦ H (y, w)) p.2) p.1) (x, z)‖) := by
  have hU : IsOpen (W ×ˢ V) := hW.prod hV
  have hxz : W ×ˢ V ∈ 𝓝 (x, z) := hU.mem_nhds ⟨hx, hz⟩
  have h₁ : ContDiffAt ℝ m
      (fun p : X × ℂ ↦ iteratedFDeriv ℝ (j + 1) (fun y ↦ H (y, p.2)) p.1) (x, z) :=
    (hH.contDiffOn_iteratedFDeriv_partial hU (by norm_cast; omega)).contDiffAt hxz
  have h₂ : ContDiffAt ℝ m (fun p : X × ℂ ↦
      iteratedFDeriv ℝ j (fun y ↦ deriv (fun w ↦ H (y, w)) p.2) p.1) (x, z) :=
    ((hH.contDiffOn_deriv_snd hW hV hhol (m := (m + j : ℕ)) (by norm_cast; omega)
      ).contDiffOn_iteratedFDeriv_partial hU (by norm_cast; omega)).contDiffAt hxz
  -- Near `(x, z)`, the derivative in the direction `u` is `T (∂ₓʲ⁺¹ H) + u.2 • ∂ₓʲ ∂_z H`.
  let T := (ContinuousLinearMap.apply ℝ (ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ X) G) u.1).comp
    (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ X) G
      |>.toContinuousLinearEquiv.toContinuousLinearMap)
  have hT : ‖T‖ ≤ ‖u.1‖ := ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun c ↦ by
    have h := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j + 1) ↦ X) G c).le_opNorm u.1
    rw [LinearIsometryEquiv.norm_map] at h
    simpa [T, mul_comm] using h
  have heq : (fun p : X × ℂ ↦
      fderiv ℝ (fun q : X × ℂ ↦ iteratedFDeriv ℝ j (fun y ↦ H (y, q.2)) q.1) p u) =ᶠ[𝓝 (x, z)]
      fun p ↦ T (iteratedFDeriv ℝ (j + 1) (fun y ↦ H (y, p.2)) p.1) +
        u.2 • iteratedFDeriv ℝ j (fun y ↦ deriv (fun w ↦ H (y, w)) p.2) p.1 := by
    filter_upwards [hxz] with p hp
    rw [fderiv_iteratedFDeriv_partial_apply hW hV hH (by norm_cast; omega) hhol hp]
    simp [T]
  have h₁' : ContDiffAt ℝ m
      (fun p : X × ℂ ↦ T (iteratedFDeriv ℝ (j + 1) (fun y ↦ H (y, p.2)) p.1)) (x, z) :=
    T.contDiff.contDiffAt.comp _ h₁
  rw [(heq.iteratedFDeriv ℝ m).self_of_nhds, fun_iteratedFDeriv_add_apply h₁' (h₂.const_smul u.2),
    iteratedFDeriv_const_smul_apply' h₂]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, mul_add]
  gcongr
  · exact (T.norm_iteratedFDeriv_comp_left h₁ le_rfl).trans
      (mul_le_mul_of_nonneg_right (hT.trans (norm_fst_le u)) (norm_nonneg _))
  · exact norm_snd_le u

/-- Splitting off one derivative: the `(m + 1)`-th derivative of `(x, z) ↦ ∂ₓʲ H (x, z)` is
bounded by the `m`-th derivatives of `∂ₓʲ⁺¹ H` and of `∂ₓʲ ∂_z H`. -/
private theorem norm_iteratedFDeriv_succ_le (hW : IsOpen W) (hV : IsOpen V) {m j : ℕ}
    (hH : ContDiffOn ℝ (m + 1 + j : ℕ) H (W ×ˢ V))
    (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {x : X} (hx : x ∈ W) {z : ℂ}
    (hz : z ∈ V) :
    ‖iteratedFDeriv ℝ (m + 1)
        (fun p : X × ℂ ↦ iteratedFDeriv ℝ j (fun y ↦ H (y, p.2)) p.1) (x, z)‖ ≤
      ‖iteratedFDeriv ℝ m
          (fun p : X × ℂ ↦ iteratedFDeriv ℝ (j + 1) (fun y ↦ H (y, p.2)) p.1) (x, z)‖ +
        ‖iteratedFDeriv ℝ m (fun p : X × ℂ ↦
          iteratedFDeriv ℝ j (fun y ↦ deriv (fun w ↦ H (y, w)) p.2) p.1) (x, z)‖ := by
  have hU : IsOpen (W ×ˢ V) := hW.prod hV
  have hF : ContDiffOn ℝ (m + 1 : ℕ)
      (fun p : X × ℂ ↦ iteratedFDeriv ℝ j (fun y ↦ H (y, p.2)) p.1) (W ×ˢ V) :=
    hH.contDiffOn_iteratedFDeriv_partial hU (by norm_cast; omega)
  rw [← norm_iteratedFDeriv_fderiv]
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ ?_
  -- Evaluating the derivative at the direction `u` commutes with the `m`-th derivative.
  have hev := iteratedFDerivWithin_clm_apply_const_apply hU.uniqueDiffOn
    (hF.fderiv_of_isOpen hU (m := m) (by push_cast; rfl)) le_rfl (x := (x, z)) ⟨hx, hz⟩ (u := u)
    (m := v)
  rw [iteratedFDerivWithin_of_isOpen _ hU (x := (x, z)) ⟨hx, hz⟩,
    iteratedFDerivWithin_of_isOpen _ hU (x := (x, z)) ⟨hx, hz⟩] at hev
  rw [← hev]
  refine ((ContinuousMultilinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right
    (norm_iteratedFDeriv_fderiv_apply_le hW hV hH hhol hx hz u) (by positivity))).trans_eq ?_
  ring

/-- The mixed-derivative bound for `(x, z) ↦ ∂ₓʲ H (x, z)`, by induction on the order `m`. -/
private theorem norm_iteratedFDeriv_iteratedFDeriv_partial_le (hW : IsOpen W) (hV : IsOpen V)
    (m : ℕ) : ∀ (j : ℕ) {H : X × ℂ → G} {x : X} {z : ℂ} {r B : ℝ},
      ContDiffOn ℝ (m + j : ℕ) H (W ×ˢ V) →
      (∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) → x ∈ W → 0 < r →
      closedBall z r ⊆ V →
      (∀ k ≤ m + j, ∀ w ∈ closedBall z r, ‖iteratedFDeriv ℝ k (fun y ↦ H (y, w)) x‖ ≤ B) →
      ‖iteratedFDeriv ℝ m
          (fun p : X × ℂ ↦ iteratedFDeriv ℝ j (fun y ↦ H (y, p.2)) p.1) (x, z)‖ ≤
        (1 + 2 ^ m / r) ^ m * B := by
  induction m with
  | zero =>
    intro j H x z r B _ _ _ hr _ hB
    simpa using hB j (by omega) z (mem_closedBall_self hr.le)
  | succ m ih =>
    intro j H x z r B hH hhol hx hr hball hB
    have hz : z ∈ V := hball (mem_closedBall_self hr.le)
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0 (Nat.zero_le _) z (mem_closedBall_self hr.le))
    have hhalf : closedBall z (r / 2) ⊆ V :=
      (closedBall_subset_closedBall (half_le_self hr.le)).trans hball
    -- The parameter part, by the induction hypothesis at order `j + 1`.
    have h₁ := ih (j + 1) (H := H) (hH.of_le (by norm_cast; omega)) hhol hx hr hball
      fun k hk w hw ↦ hB k (by omega) w hw
    -- The complex part: the Cauchy estimate on circles of radius `r / 2` bounds the parameter
    -- derivatives of `∂_z H` on `closedBall z (r / 2)` by `2 / r * B`.
    have hcauchy : ∀ k ≤ m + j, ∀ w ∈ closedBall z (r / 2),
        ‖iteratedFDeriv ℝ k (fun y ↦ deriv (fun w' ↦ H (y, w')) w) x‖ ≤ 2 / r * B := by
      intro k hk w hw
      have hsub : closedBall w (r / 2) ⊆ closedBall z r :=
        closedBall_subset_closedBall' (by linarith [mem_closedBall.1 hw])
      have := norm_iteratedFDeriv_deriv_le hH hW hV hhol (by norm_cast; omega) hx (half_pos hr)
        (hsub.trans hball) fun ζ hζ ↦ hB k (by omega) ζ (hsub (sphere_subset_closedBall hζ))
      exact this.trans_eq (by field_simp)
    have h₂ : ‖iteratedFDeriv ℝ m (fun p : X × ℂ ↦
        iteratedFDeriv ℝ j (fun y ↦ deriv (fun w ↦ H (y, w)) p.2) p.1) (x, z)‖ ≤
          (1 + 2 ^ m / (r / 2)) ^ m * (2 / r * B) := by
      rcases m with _ | m
      · simpa using hcauchy j (by omega) z (mem_closedBall_self (half_pos hr).le)
      · exact ih j (H := fun p ↦ deriv (fun w ↦ H (p.1, w)) p.2)
          (hH.contDiffOn_deriv_snd hW hV hhol (by norm_cast; omega))
          (fun x' hx' ↦ (hH.of_le (by norm_cast; omega)).differentiableOn_deriv_snd hV hx'
            (hhol x' hx'))
          hx (half_pos hr) hhalf fun k hk w hw ↦ hcauchy k (by omega) w hw
    have hpow : (2 : ℝ) ^ m / (r / 2) = 2 ^ (m + 1) / r := by field_simp; ring
    rw [hpow] at h₂
    have h2m : (2 : ℝ) ^ m ≤ 2 ^ (m + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
    have h2 : (2 : ℝ) ≤ 2 ^ (m + 1) := le_self_pow₀ (by norm_num) (by omega)
    calc _ ≤ (1 + 2 ^ m / r) ^ m * B + (1 + 2 ^ (m + 1) / r) ^ m * (2 / r * B) :=
          (norm_iteratedFDeriv_succ_le hW hV hH hhol hx hz).trans (add_le_add h₁ h₂)
      _ ≤ (1 + 2 ^ (m + 1) / r) ^ m * B + (1 + 2 ^ (m + 1) / r) ^ m * (2 ^ (m + 1) / r * B) := by
          gcongr
      _ = (1 + 2 ^ (m + 1) / r) ^ (m + 1) * B := by ring

/-- **Cauchy estimates for mixed derivatives.** Let `H : X × ℂ → G` be `C^m` on an open product
`W ×ˢ V` and holomorphic in its complex variable on `V`. Let `x ∈ W`, `0 < r` and
`closedBall z r ⊆ V`. If the parameter derivatives `iteratedFDeriv ℝ k (fun y ↦ H (y, w)) x` of
order `k ≤ m` are bounded by `B` for `w ∈ closedBall z r`, then the total `m`-th derivative of `H`
at `(x, z)` satisfies `‖iteratedFDeriv ℝ m H (x, z)‖ ≤ (1 + 2 ^ m / r) ^ m * B`. -/
theorem norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_partial_le {m : ℕ}
    (hH : ContDiffOn ℝ m H (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {x : X} (hx : x ∈ W) {z : ℂ}
    {r B : ℝ} (hr : 0 < r) (hball : closedBall z r ⊆ V)
    (hB : ∀ k ≤ m, ∀ w ∈ closedBall z r, ‖iteratedFDeriv ℝ k (fun y ↦ H (y, w)) x‖ ≤ B) :
    ‖iteratedFDeriv ℝ m H (x, z)‖ ≤ (1 + 2 ^ m / r) ^ m * B := by
  have h := norm_iteratedFDeriv_iteratedFDeriv_partial_le hW hV m 0 hH hhol hx hr hball hB
  have e : (fun p : X × ℂ ↦ iteratedFDeriv ℝ 0 (fun y ↦ H (y, p.2)) p.1) =
      (continuousMultilinearCurryFin0 ℝ X G).symm ∘ H := by
    ext p
    simp
  rwa [e, LinearIsometryEquiv.norm_iteratedFDeriv_comp_left] at h

omit [NormedSpace ℝ X] in
private theorem exists_ball_prod_norm_sub_lt {E : Type*} [NormedAddCommGroup E]
    {f : X × ℂ → E} (hf : ContinuousOn f (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    {x : X} (hx : x ∈ W) {z₀ : ℂ} {r ε' : ℝ} (hK : closedBall z₀ r ⊆ V) (hε' : 0 < ε') :
    ∃ δ > 0, ball x δ ⊆ W ∧ ∀ y ∈ ball x δ, ∀ z ∈ closedBall z₀ r,
      ‖f (y, z) - f (x, z)‖ < ε' := by
  obtain ⟨δ₀, hδ₀, hδ₀W⟩ := Metric.isOpen_iff.1 hW x hx
  have hloc : ∀ z : closedBall z₀ r, ∃ ρ > 0,
      ∀ y ∈ ball x ρ, ∀ w ∈ ball z.val ρ, ‖f (y, w) - f (x, z.val)‖ < ε' / 2 := by
    intro z
    have hcont : ContinuousAt f (x, z.val) :=
      hf.continuousAt ((hW.prod hV).mem_nhds ⟨hx, hK z.property⟩)
    obtain ⟨ρ, hρ, hρ_lt⟩ := Metric.continuousAt_iff.1 hcont (ε' / 2) (half_pos hε')
    refine ⟨ρ, hρ, fun y hy w hw ↦ ?_⟩
    simpa only [dist_eq_norm] using hρ_lt (by rw [Prod.dist_eq, max_lt_iff]; exact ⟨hy, hw⟩)
  choose ρ hρ hbound using hloc
  obtain ⟨s, hs⟩ := (isCompact_closedBall z₀ r).elim_finite_subcover
    (fun z : closedBall z₀ r ↦ ball z.val (ρ z))
    (fun _ ↦ isOpen_ball) fun z hz ↦ Set.mem_iUnion.2 ⟨⟨z, hz⟩, mem_ball_self (hρ ⟨z, hz⟩)⟩
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · refine ⟨δ₀, hδ₀, hδ₀W, fun y _ z hz ↦ ?_⟩
    have := hs hz
    simp at this
  · refine ⟨min δ₀ (s.inf' hsne ρ), lt_min hδ₀ ((Finset.lt_inf'_iff hsne).2 fun z _ ↦ hρ z),
      (ball_subset_ball (min_le_left _ _)).trans hδ₀W, fun y hy z hz ↦ ?_⟩
    obtain ⟨w, hw, hzw⟩ := Set.mem_iUnion₂.1 (hs hz)
    have hyw : y ∈ ball x (ρ w) :=
      ball_subset_ball ((min_le_right _ _).trans (Finset.inf'_le ρ hw)) hy
    calc ‖f (y, z) - f (x, z)‖
        = ‖(f (y, z) - f (x, w.val)) - (f (x, z) - f (x, w.val))‖ := by abel_nf
      _ ≤ ‖f (y, z) - f (x, w.val)‖ + ‖f (x, z) - f (x, w.val)‖ := norm_sub_le _ _
      _ < ε' / 2 + ε' / 2 := add_lt_add (hbound w y hyw z hzw)
          (hbound w x (mem_ball_self (hρ w)) z hzw)
      _ = ε' := add_halves ε'

private theorem exists_ball_norm_fderiv_partial_sub_lt
    (hH : ContDiffOn ℝ 1 H (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    {x : X} (hx : x ∈ W) {z₀ : ℂ} {r ε' : ℝ} (hK : closedBall z₀ r ⊆ V) (hε' : 0 < ε') :
    ∃ δ > 0, ball x δ ⊆ W ∧ ∀ y ∈ ball x δ, ∀ z ∈ closedBall z₀ r,
      ‖fderiv ℝ (fun y' ↦ H (y', z)) y - fderiv ℝ (fun y' ↦ H (y', z)) x‖ < ε' := by
  have hH01 : ContDiffOn ℝ (0 + 1 : WithTop ℕ∞) H (W ×ˢ V) := by rwa [zero_add]
  exact exists_ball_prod_norm_sub_lt (hH01.fderiv_partial_of_isOpen (hW.prod hV)).continuousOn
    hW hV hx hK hε'

private theorem norm_diffQuot_sub_fderiv_partial_le
    (hH : ContDiffOn ℝ 1 H (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    {x : X} {v : X} {z₀ z : ℂ} {r δ ε' : ℝ} {m : ℕ}
    (hK : closedBall z₀ r ⊆ V) (hδW : ball x δ ⊆ W)
    (hδφ : ∀ y ∈ ball x δ, ∀ w ∈ closedBall z₀ r,
      ‖fderiv ℝ (fun y' ↦ H (y', w)) y - fderiv ℝ (fun y' ↦ H (y', w)) x‖ < ε')
    (hm : ((m : ℝ) + 1)⁻¹ * ‖v‖ < δ) (hz : z ∈ ball z₀ r) :
    ‖((m : ℝ) + 1) • (H (x + ((m : ℝ) + 1)⁻¹ • v, z) - H (x, z)) -
        fderiv ℝ (fun y ↦ H (y, z)) x v‖ ≤ ε' * ‖v‖ := by
  let φ : X × ℂ → (X →L[ℝ] G) := fun p ↦ fderiv ℝ (fun y ↦ H (y, p.2)) p.1
  set t : ℝ := ((m : ℝ) + 1)⁻¹
  have ht_pos : 0 < t := by positivity
  have hmem : ∀ s ∈ Icc (0 : ℝ) 1, x + s • (t • v) ∈ ball x δ := fun s hs ↦ by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg hs.1, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    exact (mul_le_of_le_one_left (by positivity) hs.2).trans_lt hm
  let γ : ℝ → G := fun s ↦ H (x + s • (t • v), z) - s • φ (x, z) (t • v)
  have hγ : ∀ s ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt γ (φ (x + s • (t • v), z) (t • v) - φ (x, z) (t • v)) (Icc 0 1) s :=
    fun s hs ↦ by
      have hmem_s : (x + s • (t • v), z) ∈ W ×ˢ V :=
        ⟨hδW (hmem s hs), hK (ball_subset_closedBall hz)⟩
      have hHd : HasFDerivAt (fun y ↦ H (y, z)) (φ (x + s • (t • v), z)) (x + s • (t • v)) :=
        (((hH.contDiffAt ((hW.prod hV).mem_nhds hmem_s)).comp
          (x + s • (t • v)) (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt
          one_ne_zero).hasFDerivAt
      have hline : HasDerivAt (fun s : ℝ ↦ x + s • (t • v)) (t • v) s := by
        simpa only [one_smul] using ((hasDerivAt_id' s).smul_const (t • v)).const_add x
      exact ((hHd.comp_hasDerivAt s hline).sub
        (by simpa only [one_smul] using (hasDerivAt_id' s).smul_const (φ (x, z) (t • v)))
        ).hasDerivWithinAt
  have hmv := norm_image_sub_le_of_norm_deriv_le_segment_01' (fun s hs ↦ hγ s hs) fun s hs ↦ by
    rw [← sub_apply]
    calc ‖(φ (x + s • (t • v), z) - φ (x, z)) (t • v)‖
        ≤ ‖φ (x + s • (t • v), z) - φ (x, z)‖ * ‖t • v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ε' * (t * ‖v‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
          exact mul_le_mul_of_nonneg_right (hδφ _ (hmem s (Ico_subset_Icc_self hs)) z
            (ball_subset_closedBall hz)).le (by positivity)
  have hdiff_eq :
      ((m : ℝ) + 1) • (H (x + t • v, z) - H (x, z)) - φ (x, z) v = t⁻¹ • (γ 1 - γ 0) := by
    have hγ1 : γ 1 = H (x + t • v, z) - φ (x, z) (t • v) := by simp [γ]
    have hγ0 : γ 0 = H (x, z) := by simp [γ]
    have ht_inv : t⁻¹ = (m : ℝ) + 1 := inv_inv _
    rw [hγ1, hγ0]
    simp only [smul_sub, map_smul, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
    rw [ht_inv]
    abel
  rw [hdiff_eq, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
  calc t⁻¹ * ‖γ 1 - γ 0‖ ≤ t⁻¹ * (ε' * (t * ‖v‖)) := mul_le_mul_of_nonneg_left hmv (by positivity)
    _ = ε' * ‖v‖ := by field_simp

private theorem tendstoUniformlyOn_diffQuot_fderiv_partial
    (hH : ContDiffOn ℝ 1 H (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    {x : X} (hx : x ∈ W) (v : X) {z₀ : ℂ} {r : ℝ} (hK : closedBall z₀ r ⊆ V) :
    TendstoUniformlyOn
      (fun (m : ℕ) z ↦ ((m : ℝ) + 1) • (H (x + ((m : ℝ) + 1)⁻¹ • v, z) - H (x, z)))
      (fun z ↦ fderiv ℝ (fun y ↦ H (y, z)) x v) atTop (ball z₀ r) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let ε' : ℝ := ε / (2 * (‖v‖ + 1))
  obtain ⟨δ, hδ, hδW, hδφ⟩ :=
    hH.exists_ball_norm_fderiv_partial_sub_lt hW hV hx hK (by positivity : 0 < ε')
  have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * ‖v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop).mul_const ‖v‖
  filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm z hz
  rw [dist_comm, dist_eq_norm]
  refine (hH.norm_diffQuot_sub_fderiv_partial_le hW hV hK hδW hδφ hm hz).trans_lt ?_
  dsimp [ε']
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith [norm_nonneg v]

private theorem differentiableOn_fderiv_partial_apply [CompleteSpace G]
    (hH : ContDiffOn ℝ 1 H (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {x : X} (hx : x ∈ W) (v : X) :
    DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun y ↦ H (y, z)) x v) V := by
  intro z₀ hz₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hV z₀ hz₀
  have hK : closedBall z₀ (r / 2) ⊆ V := (closedBall_subset_ball (half_lt_self hr)).trans hball
  let g : ℕ → ℂ → G := fun m z ↦ ((m : ℝ) + 1) • (H (x + ((m : ℝ) + 1)⁻¹ • v, z) - H (x, z))
  have hdiff := hH.tendstoUniformlyOn_diffQuot_fderiv_partial hW hV hx v hK
  obtain ⟨δ, hδ, hδW⟩ := Metric.isOpen_iff.1 hW x hx
  have ht : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1)⁻¹ * ‖v‖) atTop (𝓝 0) := by
    simpa using ((tendsto_natCast_atTop_atTop.atTop_add
      (tendsto_const_nhds (x := (1 : ℝ)))).inv_tendsto_atTop).mul_const ‖v‖
  have hhol_g : ∀ᶠ m in atTop, DifferentiableOn ℂ (g m) (ball z₀ (r / 2)) := by
    filter_upwards [ht.eventually (gt_mem_nhds hδ)] with m hm
    have hx' : x + ((m : ℝ) + 1)⁻¹ • v ∈ W := hδW (by
      simpa [dist_eq_norm, norm_smul, abs_of_pos (by positivity : (0 : ℝ) < (m : ℝ) + 1)] using hm)
    exact (((hhol _ hx').sub (hhol _ hx)).mono (ball_subset_closedBall.trans hK)).const_smul _
  exact ((hdiff.differentiableOn hhol_g isOpen_ball).differentiableAt
    (ball_mem_nhds z₀ (half_pos hr))).differentiableWithinAt

private theorem differentiableOn_fderiv_partial [CompleteSpace G]
    (hH : ContDiffOn ℝ 1 H (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {x : X} (hx : x ∈ W) :
    DifferentiableOn ℂ (fun z ↦ fderiv ℝ (fun y ↦ H (y, z)) x) V := by
  let L (v : X) : (X →L[ℝ] G) →L[ℂ] G :=
    { toFun := fun T ↦ T v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      cont := (ContinuousLinearMap.apply ℝ G v).continuous }
  have hH01 : ContDiffOn ℝ (0 + 1 : WithTop ℕ∞) H (W ×ˢ V) := by rwa [zero_add]
  have hcont : ContinuousOn (fun z ↦ fderiv ℝ (fun y ↦ H (y, z)) x) V :=
    (hH01.fderiv_partial_of_isOpen (hW.prod hV)).continuousOn.comp
      (continuous_const.prodMk continuous_id).continuousOn fun _ hz ↦ ⟨hx, hz⟩
  exact differentiableOn_of_continuousOn_of_forall_comp L
    (fun T hT ↦ ContinuousLinearMap.ext fun v ↦ hT v) hcont
    (fun v ↦ hH.differentiableOn_fderiv_partial_apply hW hV hhol hx v) hV

/-- **Holomorphy of parameter derivatives at sharp order.** Let `H : X × ℂ → G` be jointly
`C^n` on an open product `W ×ˢ V`, with values in a complex Banach space `G`, and holomorphic in
its complex variable on `V`. Then for every `k : ℕ` with `(k : WithTop ℕ∞) ≤ n` and every
`x ∈ W`, the `k`-th parameter derivative `z ↦ iteratedFDeriv ℝ k (fun y ↦ H (y, z)) x` is
holomorphic on `V`. -/
theorem differentiableOn_iteratedFDeriv_partial [CompleteSpace G] {n : WithTop ℕ∞}
    (hH : ContDiffOn ℝ n H (W ×ˢ V)) (hW : IsOpen W) (hV : IsOpen V)
    (hhol : ∀ x ∈ W, DifferentiableOn ℂ (fun z ↦ H (x, z)) V) {k : ℕ}
    (hk : (k : WithTop ℕ∞) ≤ n) {x : X} (hx : x ∈ W) :
    DifferentiableOn ℂ (fun z ↦ iteratedFDeriv ℝ k (fun y ↦ H (y, z)) x) V := by
  induction k generalizing x with
  | zero =>
    have heq : (fun z ↦ iteratedFDeriv ℝ 0 (fun y ↦ H (y, z)) x) =
        fun z ↦ (continuousMultilinearCurryFin0 ℝ X G).symm (H (x, z)) := by
      ext z; simp
    rw [heq]
    exact ((continuousMultilinearCurryFin0 ℝ X G).symm.toContinuousLinearEquiv.toContinuousLinearMap
      ).comp_differentiableOn_of_map_smul (fun _ _ ↦ by ext; simp) (hhol x hx)
  | succ k ih =>
    let H' : X × ℂ → ContinuousMultilinearMap ℝ (fun _ : Fin k ↦ X) G :=
      fun p ↦ iteratedFDeriv ℝ k (fun y ↦ H (y, p.2)) p.1
    have hH' : ContDiffOn ℝ 1 H' (W ×ˢ V) :=
      hH.contDiffOn_iteratedFDeriv_partial (hW.prod hV) (by exact_mod_cast hk)
    have hhol' : ∀ x' ∈ W, DifferentiableOn ℂ (fun z ↦ H' (x', z)) V := fun x' hx' ↦
      ih (le_trans (by exact_mod_cast Nat.le_succ k) hk) hx'
    have hfd := hH'.differentiableOn_fderiv_partial hW hV hhol' hx
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ X) G).symm
      |>.toContinuousLinearEquiv.toContinuousLinearMap
    have heq : (fun z ↦ iteratedFDeriv ℝ (k + 1) (fun y ↦ H (y, z)) x) =
        fun z ↦ e (fderiv ℝ (fun y ↦ H' (y, z)) x) := by
      ext z m
      rw [iteratedFDeriv_succ_eq_comp_left]
      rfl
    rw [heq]
    exact e.comp_differentiableOn_of_map_smul (fun _ _ ↦ by ext; simp [e]) hfd

end ContDiffOn

namespace TauCeti

/-- **Local smoothness of a series from parameter-derivative bounds and eventual holomorphy.**
Let `H : α → X × ℂ → G` be a family of `C^N` functions on an open product `W ×ˢ ball z₀ (2 * r)`
into a complex Banach space `G`, where `W ⊆ X` is open and `0 < r`. Suppose that for cofinitely many
`i`, slices `z ↦ H i (x, z)` are holomorphic on `ball z₀ (2 * r)` for all `x ∈ W`, and that for
each finite order `k ≤ N`, cofinitely many terms have their `k`-th parameter derivatives uniformly
bounded on `W ×ˢ ball z₀ (2 * r)` by a summable weight `v k`. Then `∑' i, H i` is `C^N` on
`W ×ˢ ball z₀ r`. -/
theorem contDiffOn_tsum_of_eventually_norm_iteratedFDeriv_partial_le
    {α X G : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [NormedAddCommGroup G]
    [NormedSpace ℂ G] [CompleteSpace G] {N : ℕ∞} {W : Set X}
    {H : α → X × ℂ → G} {v : ℕ → α → ℝ} {z₀ : ℂ} {r : ℝ}
    (hW : IsOpen W) (hr : 0 < r)
    (hH : ∀ i, ContDiffOn ℝ N (H i) (W ×ˢ ball z₀ (2 * r)))
    (hhol : ∀ᶠ i in Filter.cofinite, ∀ x ∈ W,
      DifferentiableOn ℂ (fun z ↦ H i (x, z)) (ball z₀ (2 * r)))
    (hv : ∀ k : ℕ, (k : ℕ∞) ≤ N → Summable (v k))
    (hB : ∀ k : ℕ, (k : ℕ∞) ≤ N →
      ∀ᶠ i in Filter.cofinite, ∀ x ∈ W, ∀ w ∈ ball z₀ (2 * r),
        ‖iteratedFDeriv ℝ k (fun y ↦ H i (y, w)) x‖ ≤ v k i) :
    ContDiffOn ℝ N (fun p : X × ℂ ↦ ∑' i, H i p) (W ×ˢ ball z₀ r) := by
  rcases W.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · simp
  have hsub : W ×ˢ ball z₀ r ⊆ W ×ˢ ball z₀ (2 * r) :=
    prod_mono Subset.rfl (ball_subset_ball (by linarith))
  refine contDiffOn_tsum_of_eventually (hW.prod isOpen_ball) (fun i ↦ (hH i).mono hsub)
    (v := fun k i ↦ (1 + (2 : ℝ) ^ k / r) ^ k * ∑ l ∈ Finset.range (k + 1), v l i)
    (fun k hk ↦ (summable_sum fun l hl ↦
      hv l ((Nat.cast_le.2 (Nat.le_of_lt_succ (Finset.mem_range.1 hl))).trans hk)).mul_left _)
    fun k hk ↦ ?_
  have hBall : ∀ᶠ i in Filter.cofinite, ∀ l ∈ Finset.range (k + 1),
      ∀ x ∈ W, ∀ w ∈ ball z₀ (2 * r), ‖iteratedFDeriv ℝ l (fun y ↦ H i (y, w)) x‖ ≤ v l i :=
    (eventually_all_finset _).2 fun l hl ↦
      hB l ((Nat.cast_le.2 (Nat.le_of_lt_succ (Finset.mem_range.1 hl))).trans hk)
  filter_upwards [hhol, hBall] with i hi_hol hi_bd p hp
  have hv_nonneg : ∀ l ∈ Finset.range (k + 1), 0 ≤ v l i := fun l hl ↦
    (norm_nonneg _).trans (hi_bd l hl x₀ hx₀ z₀ (mem_ball_self (by positivity)))
  have hsub_r : closedBall p.2 r ⊆ ball z₀ (2 * r) :=
    closedBall_subset_ball' (by linarith [mem_ball.1 hp.2])
  refine ((hH i).of_le (mod_cast hk)).norm_iteratedFDeriv_le_of_norm_iteratedFDeriv_partial_le
    hW isOpen_ball hi_hol hp.1 hr hsub_r fun l hl w hw ↦ ?_
  have hl' : l ∈ Finset.range (k + 1) := Finset.mem_range.2 (Nat.lt_succ_of_le hl)
  exact (hi_bd l hl' p.1 hp.1 w (hsub_r hw)).trans (Finset.single_le_sum hv_nonneg hl')

end TauCeti

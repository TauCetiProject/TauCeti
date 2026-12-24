/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Positive
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Invertible

/-!
# Strongly monotone maps are diffeomorphisms

Let `f : E → E` be a differentiable map of a real inner product space whose derivative satisfies
`c ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`, with a constant `c > 0`. Integrating along the
segment from `y` to `x` gives the strong monotonicity

`c ‖x - y‖² ≤ ⟪f x - f y, x - y⟫`

(`TauCeti.mul_sq_norm_sub_le_inner_sub_of_le_inner_fderiv`), so `f` expands distances by at least
the factor `c` (`TauCeti.mul_norm_sub_le_norm_sub_of_le_inner_fderiv`). If `E` is a Hilbert space
and `f` is `C^n`, `1 ≤ n`, then `f` is a `C^n` diffeomorphism of `E`
(`ContDiff.exists_diffeomorph_coe_eq_of_le_inner_fderiv`): its derivatives are invertible
(`ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map`), so its range is open, and its range is
closed because `f` expands distances.

Unlike a perturbation of the identity (`LipschitzWith.idAddDiffeomorph`), such a map need not be
close to the identity: the condition is convex in `f`, so it is suited to interpolating between
the identity and a map whose derivative is positive but large or small.
-/

public section

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {f : E → E} {c : ℝ}

/-- **Strong monotonicity from the derivative.** If `c ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`,
then `c ‖x - y‖² ≤ ⟪f x - f y, x - y⟫` for all `x` and `y`. -/
theorem mul_sq_norm_sub_le_inner_sub_of_le_inner_fderiv (hf : Differentiable ℝ f)
    (hc : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫) (x y : E) :
    c * ‖x - y‖ ^ 2 ≤ ⟪f x - f y, x - y⟫ := by
  have hd (s : ℝ) : HasDerivAt (fun s : ℝ ↦ ⟪f (y + s • (x - y)), x - y⟫)
      ⟪fderiv ℝ f (y + s • (x - y)) (x - y), x - y⟫ s := by
    have hl : HasDerivAt (fun s : ℝ ↦ y + s • (x - y)) (x - y) s := by
      simpa using ((hasDerivAt_id s).smul_const (x - y)).const_add y
    simpa using ((hf _).hasFDerivAt.comp_hasDerivAt s hl).inner ℝ (hasDerivAt_const s (x - y))
  have h := mul_sub_le_image_sub_of_le_deriv (fun s ↦ (hd s).differentiableAt)
    (C := c * ‖x - y‖ ^ 2) (fun s ↦ by rw [(hd s).deriv]; exact hc _ _) zero_le_one
  simpa [inner_sub_left] using h

/-- If `c ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`, then `f` expands distances by at least the
factor `c`. -/
theorem mul_norm_sub_le_norm_sub_of_le_inner_fderiv (hf : Differentiable ℝ f)
    (hc : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫) (x y : E) :
    c * ‖x - y‖ ≤ ‖f x - f y‖ := by
  rcases (norm_nonneg (x - y)).eq_or_lt with h | h
  · rw [← h, mul_zero]
    exact norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h
    calc c * ‖x - y‖ * ‖x - y‖ = c * ‖x - y‖ ^ 2 := by ring
      _ ≤ ⟪f x - f y, x - y⟫ := mul_sq_norm_sub_le_inner_sub_of_le_inner_fderiv hf hc x y
      _ ≤ ‖f x - f y‖ * ‖x - y‖ := real_inner_le_norm _ _

variable [CompleteSpace E]

omit [InnerProductSpace ℝ E] in
/-- A continuous map which expands distances by a positive factor has closed range. -/
private theorem isClosed_range_of_mul_norm_sub_le (hf : Continuous f) (hc : 0 < c)
    (h : ∀ x y, c * ‖x - y‖ ≤ ‖f x - f y‖) : IsClosed (range f) := by
  refine isClosed_of_closure_subset fun z hz ↦ ?_
  obtain ⟨w, hw, hwz⟩ := mem_closure_iff_seq_limit.1 hz
  choose x hx using hw
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) f := .of_le_mul_dist fun a b ↦ by
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), dist_eq_norm, dist_eq_norm,
      le_inv_mul_iff₀ hc]
    exact h a b
  have hcau : CauchySeq x := by
    have hfx : CauchySeq (f ∘ x) := by simpa [Function.comp_def, hx] using hwz.cauchySeq
    refine ⟨inferInstance, le_trans (map_le_iff_le_comap.1 ?_) hanti.comap_uniformity_le⟩
    simpa [Filter.prod_map_map_eq, Filter.map_map, Function.comp_def] using hfx.2
  obtain ⟨a, ha⟩ := cauchySeq_tendsto_of_complete hcau
  exact ⟨a, tendsto_nhds_unique ((hf.tendsto a).comp ha) (by simpa [Function.comp_def, hx])⟩

/-- **Strongly monotone maps are diffeomorphisms.** Let `f` be a `C^n` map of a real Hilbert space
to itself, `1 ≤ n`, with `c ‖v‖² ≤ ⟪Df(x) v, v⟫` for all `x` and `v`, where `c > 0`. Then `f` is a
`C^n` diffeomorphism. -/
theorem _root_.ContDiff.exists_diffeomorph_coe_eq_of_le_inner_fderiv {n : ℕ∞ω}
    (hf : ContDiff ℝ n f) (hn : 1 ≤ n) (hc : 0 < c)
    (h : ∀ x v, c * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ f x v, v⟫) :
    ∃ Φ : E ≃ₘ^n⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, ⇑Φ = f := by
  have hd := hf.differentiable (zero_lt_one.trans_le hn).ne'
  have hexp := mul_norm_sub_le_norm_sub_of_le_inner_fderiv hd h
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have := hexp x y
    rw [hxy, sub_self, norm_zero] at this
    exact sub_eq_zero.1 (norm_le_zero_iff.1 (nonpos_of_mul_nonpos_right this hc))
  have hunit (x : E) : IsUnit (fderiv ℝ f x) :=
    ContinuousLinearMap.isUnit_of_forall_le_norm_inner_map _ (c := ⟨c, hc.le⟩) hc fun v ↦
      (mul_comm _ _).trans_le ((h x v).trans (le_abs_self _))
  choose e he using fun x ↦ ContinuousLinearMap.isInvertible_iff_isUnit.2 (hunit x)
  have hopen : IsOpenMap f := isOpenMap_of_hasStrictFDerivAt_equiv (f' := e) fun x ↦ by
    rw [he]
    exact hf.contDiffAt.hasStrictFDerivAt_fderiv (zero_lt_one.trans_le hn).ne'
  have hsurj : Function.Surjective f := by
    rw [← range_eq_univ]
    exact IsClopen.eq_univ ⟨isClosed_range_of_mul_norm_sub_le hf.continuous hc hexp,
      hopen.isOpen_range⟩ (range_nonempty f)
  let φ : E ≃ₜ E := (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    hf.continuous hopen
  exact ⟨⟨φ.toEquiv, hf.contMDiff, (φ.contDiff_symm (f₀' := e) (fun x ↦ by
    rw [he]
    exact (hd x).hasFDerivAt) hf).contMDiff⟩, rfl⟩

end TauCeti

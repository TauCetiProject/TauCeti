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
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Analysis.InnerProductSpace.Coercive
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Topology.MetricSpace.Antilipschitz.Basic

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
(`ContinuousLinearMap.isInvertible_of_coercive`), so its range is open, and its range is closed
because `f` is continuous and expands distances (`AntilipschitzWith.isClosed_range_of_continuous`).

Unlike a perturbation of the identity (`LipschitzWith.idAddDiffeomorph`), such a map need not be
close to the identity: the condition is convex in `f`, so it is suited to interpolating between
the identity and a map whose derivative is positive but large or small. For instance, a radial
map `x ↦ β (‖x‖²) • x` with `β` nondecreasing and positive is a diffeomorphism; this gives a
diffeomorphism which scales a closed ball by a factor `κ ∈ (0, 1]` and is the identity off a larger
ball (`TauCeti.exists_diffeomorph_eq_smul_of_norm_le`).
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
    c * ‖x - y‖ ≤ ‖f x - f y‖ :=
  mul_norm_le_norm_of_mul_norm_sq_le_re_inner (𝕜 := ℝ)
    (by simpa using mul_sq_norm_sub_le_inner_sub_of_le_inner_fderiv hf hc x y)

/-- A map `x ↦ β (‖x‖²) • x` with `β` nondecreasing and `κ ≤ β` has derivative at least `κ`. -/
private theorem le_inner_fderiv_comp_norm_sq_smul {β : ℝ → ℝ} {κ : ℝ} (hβ : Differentiable ℝ β)
    (hmono : Monotone β) (hκ : ∀ s, κ ≤ β s) (x v : E) :
    κ * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (fun x : E ↦ β (‖x‖ ^ 2) • x) x v, v⟫ := by
  have hd : HasFDerivAt (fun x : E ↦ β (‖x‖ ^ 2) • x) _ x :=
    ((hβ _).hasDerivAt.comp_hasFDerivAt x (hasStrictFDerivAt_norm_sq x).hasFDerivAt).smul
      (hasFDerivAt_id x)
  have hinner : ⟪fderiv ℝ (fun x : E ↦ β (‖x‖ ^ 2) • x) x v, v⟫ =
      β (‖x‖ ^ 2) * ‖v‖ ^ 2 + 2 * (deriv β (‖x‖ ^ 2) * ⟪x, v⟫ ^ 2) := by
    rw [hd.fderiv]
    simp [inner_add_left, inner_smul_left]
    ring
  rw [hinner]
  nlinarith [mul_le_mul_of_nonneg_right (hκ (‖x‖ ^ 2)) (sq_nonneg ‖v‖),
    mul_nonneg (hmono.deriv_nonneg (x := ‖x‖ ^ 2)) (sq_nonneg ⟪x, v⟫)]

variable [CompleteSpace E]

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
  choose e he using fun x ↦ (fderiv ℝ f x).isInvertible_of_coercive hc (by simpa using h x)
  have hopen : IsOpenMap f := isOpenMap_of_hasStrictFDerivAt_equiv (f' := e) fun x ↦ by
    rw [he]
    exact hf.contDiffAt.hasStrictFDerivAt_fderiv (zero_lt_one.trans_le hn).ne'
  have hanti : AntilipschitzWith (Real.toNNReal c⁻¹) f := .of_le_mul_dist fun x y ↦ by
    rw [Real.coe_toNNReal _ (inv_nonneg.2 hc.le), dist_eq_norm, dist_eq_norm, le_inv_mul_iff₀ hc]
    exact hexp x y
  have hsurj : Function.Surjective f := by
    rw [← range_eq_univ]
    exact IsClopen.eq_univ ⟨hanti.isClosed_range_of_continuous hf.continuous,
      hopen.isOpen_range⟩ (range_nonempty f)
  let φ : E ≃ₜ E := (Equiv.ofBijective f ⟨hinj, hsurj⟩).toHomeomorphOfContinuousOpen
    hf.continuous hopen
  exact ⟨⟨φ.toEquiv, hf.contMDiff, (φ.contDiff_symm (f₀' := e) (fun x ↦ by
    rw [he]
    exact (hd x).hasFDerivAt) hf).contMDiff⟩, rfl⟩

/-- There is a smooth diffeomorphism of `E` which scales the closed ball of radius `ρ` by a given
factor `κ ∈ (0, 1]` and is the identity off the open ball of radius `ρ' > ρ`. -/
theorem exists_diffeomorph_eq_smul_of_norm_le {ρ ρ' κ : ℝ} (hρρ' : ρ < ρ') (hκ : 0 < κ)
    (hκ1 : κ ≤ 1) :
    ∃ S : E ≃ₘ^∞⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ E, (∀ x, ‖x‖ ≤ ρ → S x = κ • x) ∧
      ∀ x, ρ' ≤ ‖x‖ → S x = x := by
  rcases lt_or_ge ρ 0 with hρ | hρ
  · -- The closed ball is empty.
    exact ⟨.refl _ _ _, fun x hx ↦ absurd ((norm_nonneg x).trans hx) hρ.not_ge, fun _ _ ↦ rfl⟩
  have hpos : 0 < ρ' ^ 2 - ρ ^ 2 := by nlinarith
  set β : ℝ → ℝ := fun s ↦ κ + (1 - κ) * Real.smoothTransition ((s - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2))
  have hβ : ContDiff ℝ ∞ β := contDiff_const.add (contDiff_const.mul
    (Real.smoothTransition.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _)))
  have hmono : Monotone β := fun s t hst ↦ by
    have := Real.smoothTransition.monotone (by gcongr :
      (s - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2) ≤ (t - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2))
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 hκ1)
    simpa [β] using this
  obtain ⟨S, hS⟩ := (((hβ.comp (contDiff_norm_sq ℝ)).smul contDiff_id :
    ContDiff ℝ ∞ fun x : E ↦ β (‖x‖ ^ 2) • x)).exists_diffeomorph_coe_eq_of_le_inner_fderiv
      (by simp) hκ (le_inner_fderiv_comp_norm_sq_smul (hβ.differentiable (by simp)) hmono
        fun s ↦ le_add_of_nonneg_right
          (mul_nonneg (sub_nonneg.2 hκ1) (Real.smoothTransition.nonneg _)))
  refine ⟨S, fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · have : (‖x‖ ^ 2 - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (by gcongr)) hpos.le
    simp [hS, β, Real.smoothTransition.zero_of_nonpos this]
  · have : 1 ≤ (‖x‖ ^ 2 - ρ ^ 2) / (ρ' ^ 2 - ρ ^ 2) := by
      rw [one_le_div₀ hpos]
      gcongr
      exact hρ.trans hρρ'.le
    simp [hS, β, Real.smoothTransition.one_of_one_le this]

end TauCeti

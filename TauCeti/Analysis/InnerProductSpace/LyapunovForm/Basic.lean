/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import TauCeti.Analysis.InnerProductSpace.Symmetric.Basic
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Lyapunov forms of bounded operators

A bounded operator `A` on a real inner product space *has a Lyapunov form* if there are a symmetric
operator `S` and a constant `c > 0` with

`c ‖v‖² ≤ ⟪S (A v), v⟫` for every `v`.

For matrices this is the Lyapunov inequality `S A + Aᵀ S ≥ 2c > 0`. The quadratic form
`q(v) = ⟪S v, v⟫` then decreases at rate at least `2c ‖v‖²` along every solution of `v' = -A v`,
and this monotonicity is what turns the condition into coercive estimates for the first-order
operator `d/ds + A` on the line. No symmetry of `A` is required, and `S` may be indefinite. A
symmetric operator with `α ‖v‖ ≤ ‖A v‖` has the Lyapunov form `S = A` with `c = α²`.

In finite dimensions, the inertia theorem of Ostrowski and Schneider identifies the operators with
a Lyapunov form as the hyperbolic ones, those without eigenvalues on the imaginary axis. This file
proves the easy half: an operator with a Lyapunov form has no purely imaginary eigenvalue
(`ContinuousLinearMap.HasLyapunovForm.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`). The converse
is `ContinuousLinearMap.hasLyapunovForm_iff_forall_eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`
in `TauCeti.Analysis.InnerProductSpace.LyapunovForm.Hyperbolic`. The easy half needs no inner
product: it holds on a normed space for a symmetric bilinear form `B` with `B (A v) v > 0` for
`v ≠ 0`, here `B v w = ⟪S v, w⟫`
(`ContinuousLinearMap.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_forall_pos`).

## Main declarations

* `ContinuousLinearMap.HasLyapunovForm`: `A` has a Lyapunov form, unfolded by
  `ContinuousLinearMap.hasLyapunovForm_iff`.
* `ContinuousLinearMap.innerSL_comp_apply_swap_and_forall_pos`: a Lyapunov form `S` of `A` gives
  the symmetric bilinear form `B v w = ⟪S v, w⟫` with `B (A v) v > 0` for `v ≠ 0`.
* `ContinuousLinearMap.isSymmetric_neg_and_forall_le_inner_neg_apply_neg_apply`: `-S` is a
  Lyapunov form of `-A` whenever `S` is one of `A`, with the same constant;
  `ContinuousLinearMap.HasLyapunovForm.neg` is the corresponding statement for `HasLyapunovForm`.
* `ContinuousLinearMap.HasLyapunovForm.of_comp_eq`: having a Lyapunov form is invariant under
  conjugation by a continuous linear equivalence.
* `ContinuousLinearMap.hasLyapunovForm_of_isSymmetric`: a symmetric operator bounded below has a
  Lyapunov form; `ContinuousLinearMap.hasLyapunovForm_of_isSymmetric_of_injective` applies this to
  an injective symmetric operator on a finite-dimensional space,
  `ContinuousLinearMap.hasLyapunovForm_of_tendsto_of_isSymmetric` to a limit of symmetric operators,
  and `ContinuousLinearMap.hasLyapunovForm_sub_smul_id_of_isSymmetric` to the shifts `A - c • id` of
  a symmetric operator with `|c|` below the bound.
* `ContinuousLinearMap.hasLyapunovForm_comp_of_isSymmetric`: more generally `S = H` is a Lyapunov
  form of `K ∘ H` when `K` has a coercive quadratic form and `H` is symmetric and bounded below,
  with the inequality itself in `ContinuousLinearMap.mul_sq_mul_norm_sq_le_inner_apply_comp_apply`.
* `ContinuousLinearMap.HasLyapunovForm.exists_eventually_nhds`: one Lyapunov form serves every
  operator close enough to `A`; `ContinuousLinearMap.isOpen_setOf_hasLyapunovForm` is the
  corresponding openness statement.
* `ContinuousLinearMap.mul_norm_le_opNorm_mul_norm_apply_of_forall_le_inner`: a symmetric Lyapunov
  form `S` of `A` satisfies `c ‖v‖ ≤ ‖A‖ ‖S v‖`, so it is bounded below
  (`ContinuousLinearMap.exists_pos_forall_mul_norm_le_norm_apply_of_forall_le_inner`).
* `ContinuousLinearMap.hasLyapunovForm_one_sub_smul_add_smul`: a symmetric Lyapunov form `S` of
  `A` is a Lyapunov form of every `(1 - t) A + t S` with `0 ≤ t ≤ 1`, which joins `A` to the
  bounded-below symmetric operator `S` through operators with Lyapunov forms.
* `ContinuousLinearMap.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_forall_pos`: an operator
  `A` on a normed space with a symmetric bilinear form `B` such that `B (A v) v > 0` for `v ≠ 0` has
  no purely imaginary eigenvalue.
* `ContinuousLinearMap.HasLyapunovForm.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul`: `A` has no
  purely imaginary eigenvalue, and in particular is injective.
* `ContinuousLinearMap.HasLyapunovForm.neg_adjoint`: in finite dimensions, `-A†` has a Lyapunov
  form whenever `A` does. The formal adjoint of `d/ds + A` is `-d/ds + A†`; multiplying it by `-1`
  gives `d/ds - A†`, whose coefficient is `-A†`.
* `ContinuousLinearMap.HasLyapunovForm.adjoint`: in finite dimensions, `A†` has a Lyapunov form.

## References

* A. Ostrowski and H. Schneider, *Some theorems on the inertia of general matrices*, J. Math. Anal.
  Appl. **4** (1962), 72–84.
* R. A. Horn and C. R. Johnson, *Topics in Matrix Analysis*, Cambridge University Press, 1991,
  §2.4 (the inertia theorem).
-/

public section

open Filter
open scoped InnerProductSpace Topology

namespace ContinuousLinearMap

/-- **An operator with a bilinear Lyapunov form has no purely imaginary eigenvalue.** If `B` is
symmetric, `B (A v) v > 0` for `v ≠ 0`, and `A v = -θ • w` and `A w = θ • v`, so that
`A (v + i w) = i θ (v + i w)` in the complexification, then `v = 0` and `w = 0`. -/
theorem eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_forall_pos {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {A : E →L[ℝ] E} {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hB : ∀ v w, B v w = B w v) (hAB : ∀ v, v ≠ 0 → 0 < B (A v) v) {θ : ℝ} {v w : E}
    (hv : A v = -θ • w) (hw : A w = θ • v) : v = 0 ∧ w = 0 := by
  have hsum : B (A v) v + B (A w) w = 0 := by simp [hv, hw, hB w v]
  have hnonneg (u : E) : 0 ≤ B (A u) u := by
    rcases eq_or_ne u 0 with rfl | hu
    exacts [by simp, (hAB u hu).le]
  constructor <;> by_contra h
  · linarith [hAB v h, hnonneg w]
  · linarith [hAB w h, hnonneg v]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {A : E →L[ℝ] E}

/-- A bounded operator `A` has a *Lyapunov form* if there are a symmetric operator `S` and a
constant `c > 0` with `c ‖v‖² ≤ ⟪S (A v), v⟫` for every `v`: the matrix inequality
`S A + Aᵀ S ≥ 2c`. In finite dimensions this characterizes hyperbolic operators. -/
def HasLyapunovForm (A : E →L[ℝ] E) : Prop :=
  ∃ S : E →L[ℝ] E, (S : E →ₗ[ℝ] E).IsSymmetric ∧ ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ

/-- Unfolding `ContinuousLinearMap.HasLyapunovForm`. -/
theorem hasLyapunovForm_iff : A.HasLyapunovForm ↔
    ∃ S : E →L[ℝ] E, (S : E →ₗ[ℝ] E).IsSymmetric ∧ ∃ c > 0, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ :=
  Iff.rfl

/-- **A Lyapunov form as a bilinear form.** If `S` is symmetric and `c ‖v‖² ≤ ⟪S (A v), v⟫` with
`c > 0`, then the bilinear form `B v w = ⟪S v, w⟫` is symmetric and `B (A v) v > 0` for `v ≠ 0`. -/
theorem innerSL_comp_apply_swap_and_forall_pos {S : E →L[ℝ] E} {c : ℝ}
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hc : 0 < c) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) :
    (∀ v w, (innerSL ℝ).comp S v w = (innerSL ℝ).comp S w v) ∧
      ∀ v, v ≠ 0 → 0 < (innerSL ℝ).comp S (A v) v := by
  simp only [comp_apply, innerSL_apply_apply]
  exact ⟨fun v w ↦ by rw [hS.apply_clm, real_inner_comm],
    fun v hv ↦ (by positivity : 0 < c * ‖v‖ ^ 2).trans_le (hcS v)⟩

/-- **Negating a Lyapunov form.** If `S` is a Lyapunov form of `A` with constant `c`, then `-S`
is one of `-A` with the same constant. Along the flow of `A` this reverses time. -/
theorem isSymmetric_neg_and_forall_le_inner_neg_apply_neg_apply {S : E →L[ℝ] E} {c : ℝ}
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) (hcS : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) :
    ((-S : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric ∧ ∀ v, c * ‖v‖ ^ 2 ≤ ⟪(-S) ((-A) v), v⟫_ℝ := by
  refine ⟨?_, fun v ↦ by simpa only [neg_apply, map_neg, neg_neg] using hcS v⟩
  rw [toLinearMap_neg]
  exact hS.neg

/-- If `A` has a Lyapunov form, then so does `-A`. -/
theorem HasLyapunovForm.neg (h : A.HasLyapunovForm) : (-A).HasLyapunovForm := by
  obtain ⟨S, hS, c, hc, hcS⟩ := h
  obtain ⟨hS', hcS'⟩ := isSymmetric_neg_and_forall_le_inner_neg_apply_neg_apply hS hcS
  exact ⟨-S, hS', c, hc, hcS'⟩

/-- **Lyapunov forms of conjugate operators.** If a continuous linear equivalence `e` intertwines
`A` with `B` and `B` has a Lyapunov form `S`, then `e† S e` is a Lyapunov form of `A`. -/
theorem HasLyapunovForm.of_comp_eq [CompleteSpace E] {F : Type*} [NormedAddCommGroup F]
    [InnerProductSpace ℝ F] [CompleteSpace F] {B : F →L[ℝ] F} (hB : B.HasLyapunovForm)
    (e : E ≃L[ℝ] F) (h : (e : E →L[ℝ] F) ∘L A = B ∘L (e : E →L[ℝ] F)) : A.HasLyapunovForm := by
  obtain ⟨S, hS, c, hc, hcS⟩ := hB
  have : 0 < ‖(e.symm : F →L[ℝ] E)‖ + 1 := by positivity
  refine ⟨adjoint (e : E →L[ℝ] F) ∘L S ∘L (e : E →L[ℝ] F), fun v w ↦ ?_,
    c / (‖(e.symm : F →L[ℝ] E)‖ + 1) ^ 2, by positivity, fun v ↦ ?_⟩
  · simpa [adjoint_inner_left, adjoint_inner_right] using hS (e v) (e w)
  · have hv : ‖v‖ ≤ (‖(e.symm : F →L[ℝ] E)‖ + 1) * ‖e v‖ := by
      calc ‖v‖ = ‖(e.symm : F →L[ℝ] E) (e v)‖ := by simp
        _ ≤ ‖(e.symm : F →L[ℝ] E)‖ * ‖e v‖ := le_opNorm _ _
        _ ≤ _ := by gcongr; linarith
    have hAv : e (A v) = B (e v) := DFunLike.congr_fun h v
    calc c / (‖(e.symm : F →L[ℝ] E)‖ + 1) ^ 2 * ‖v‖ ^ 2
        ≤ c / (‖(e.symm : F →L[ℝ] E)‖ + 1) ^ 2 *
          ((‖(e.symm : F →L[ℝ] E)‖ + 1) * ‖e v‖) ^ 2 := by gcongr
      _ = c * ‖e v‖ ^ 2 := by field_simp
      _ ≤ ⟪S (B (e v)), e v⟫_ℝ := hcS (e v)
      _ = _ := by simp [adjoint_inner_left, hAv]

/-- **The Lyapunov inequality for a composite `K ∘ H`.** If the quadratic form of `K` is bounded
below by `κ ‖w‖²` with `κ ≥ 0`, and `H` is symmetric with `α ‖v‖ ≤ ‖H v‖` for some `α ≥ 0`, then
`κ α² ‖v‖² ≤ ⟪H (K (H v)), v⟫`, because the right side is `⟪K (H v), H v⟫ ≥ κ ‖H v‖²`. So `H` is
a Lyapunov form of `K ∘ H` as soon as `κ` and `α` are positive. No symmetry of `K` is needed. -/
theorem mul_sq_mul_norm_sq_le_inner_apply_comp_apply {K H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {κ α : ℝ} (hκ : 0 ≤ κ)
    (hK : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪K w, w⟫_ℝ) (hα : 0 ≤ α) (hgap : ∀ v, α * ‖v‖ ≤ ‖H v‖) (v : E) :
    κ * α ^ 2 * ‖v‖ ^ 2 ≤ ⟪H ((K ∘L H) v), v⟫_ℝ := by
  calc κ * α ^ 2 * ‖v‖ ^ 2 = κ * (α * ‖v‖) ^ 2 := by ring
    _ ≤ κ * ‖H v‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (hgap v) 2) hκ
    _ ≤ ⟪K (H v), H v⟫_ℝ := hK (H v)
    _ = ⟪H ((K ∘L H) v), v⟫_ℝ := by rw [comp_apply, hH.apply_clm]

/-- **A coercive operator composed with a symmetric operator bounded below has a Lyapunov
form**, namely `S = H` with `c = κ α²`. For `K` the inverse of a Riemannian metric in coordinates
and `H` the Hessian at a nondegenerate critical point, `-(K ∘ H)` is the linearization of the
negative gradient vector field of that metric. -/
theorem hasLyapunovForm_comp_of_isSymmetric {K H : E →L[ℝ] E}
    (hH : (H : E →ₗ[ℝ] E).IsSymmetric) {κ α : ℝ} (hκ : 0 < κ)
    (hK : ∀ w, κ * ‖w‖ ^ 2 ≤ ⟪K w, w⟫_ℝ) (hα : 0 < α) (hgap : ∀ v, α * ‖v‖ ≤ ‖H v‖) :
    (K ∘L H).HasLyapunovForm :=
  ⟨H, hH, κ * α ^ 2, by positivity,
    mul_sq_mul_norm_sq_le_inner_apply_comp_apply hH hκ.le hK hα.le hgap⟩

/-- **A symmetric operator bounded below has a Lyapunov form**, namely `S = A` with `c = α²`. This
is `ContinuousLinearMap.hasLyapunovForm_comp_of_isSymmetric` with `K = id`. -/
theorem hasLyapunovForm_of_isSymmetric (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {α : ℝ} (hα : 0 < α)
    (hgap : ∀ v, α * ‖v‖ ≤ ‖A v‖) : A.HasLyapunovForm := by
  simpa using hasLyapunovForm_comp_of_isSymmetric (K := .id ℝ E) hA one_pos
    (fun w ↦ by rw [one_mul, id_apply, real_inner_self_eq_norm_sq]) hα hgap

/-- **An injective symmetric operator on a finite-dimensional space has a Lyapunov form**: it is
bounded below, so `ContinuousLinearMap.hasLyapunovForm_of_isSymmetric` applies. -/
theorem hasLyapunovForm_of_isSymmetric_of_injective [FiniteDimensional ℝ E]
    (hA : (A : E →ₗ[ℝ] E).IsSymmetric) (hinj : Function.Injective A) : A.HasLyapunovForm := by
  obtain ⟨K, hK, hAK⟩ := (A : E →ₗ[ℝ] E).exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hinj)
  have hK' : (0 : ℝ) < K := hK
  refine hasLyapunovForm_of_isSymmetric hA (inv_pos.2 hK') fun v ↦ ?_
  rw [inv_mul_le_iff₀ hK']
  exact A.bound_of_antilipschitz hAK v

/-- **A limit of symmetric operators bounded below has a Lyapunov form.** If symmetric operators
`F i` tend to `A` and `α ‖v‖ ≤ ‖A v‖` with `α > 0`, then `A` is symmetric, so it has the Lyapunov
form `S = A`. -/
theorem hasLyapunovForm_of_tendsto_of_isSymmetric {ι : Type*} {l : Filter ι} [l.NeBot]
    {F : ι → E →L[ℝ] E} (hF : ∀ i, (F i : E →ₗ[ℝ] E).IsSymmetric) (hlim : Tendsto F l (𝓝 A))
    {α : ℝ} (hα : 0 < α) (hgap : ∀ v, α * ‖v‖ ≤ ‖A v‖) : A.HasLyapunovForm :=
  hasLyapunovForm_of_isSymmetric (isClosed_setOf_isSymmetric.mem_of_tendsto hlim (.of_forall hF))
    hα hgap

/-- **A symmetric operator bounded below keeps a Lyapunov form under small shifts.** If `A` is
symmetric with `α ‖v‖ ≤ ‖A v‖` and `|c| < α`, then `A - c • id` is symmetric with
`(α - |c|) ‖v‖ ≤ ‖(A - c • id) v‖`, so it has a Lyapunov form. -/
theorem hasLyapunovForm_sub_smul_id_of_isSymmetric (hA : (A : E →ₗ[ℝ] E).IsSymmetric) {α c : ℝ}
    (hgap : ∀ v, α * ‖v‖ ≤ ‖A v‖) (hc : |c| < α) :
    (A - c • ContinuousLinearMap.id ℝ E).HasLyapunovForm := by
  refine hasLyapunovForm_of_isSymmetric (fun x y ↦ ?_) (sub_pos.2 hc) fun v ↦ ?_
  · simp [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      hA.apply_clm x y]
  · calc (α - |c|) * ‖v‖ = α * ‖v‖ - ‖c • v‖ := by rw [norm_smul, Real.norm_eq_abs]; ring
      _ ≤ ‖A v‖ - ‖c • v‖ := by linarith [hgap v]
      _ ≤ ‖(A - c • ContinuousLinearMap.id ℝ E) v‖ := by simpa using norm_sub_norm_le (A v) (c • v)

/-- **A Lyapunov form survives small perturbations.** If `A` has a Lyapunov form, then a single
symmetric `S` and a single constant `c > 0` satisfy `c ‖v‖² ≤ ⟪S (B v), v⟫` for every `B`
close enough to `A`. -/
theorem HasLyapunovForm.exists_eventually_nhds (h : A.HasLyapunovForm) :
    ∃ S : E →L[ℝ] E, (S : E →ₗ[ℝ] E).IsSymmetric ∧ ∃ c > 0,
      ∀ᶠ B in 𝓝 A, ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (B v), v⟫_ℝ := by
  obtain ⟨S, hS, c, hc, hcS⟩ := h
  refine ⟨S, hS, c / 2, by positivity, ?_⟩
  have hδ : 0 < c / (2 * (‖S‖ + 1)) := by positivity
  filter_upwards [Metric.ball_mem_nhds A hδ] with B hB v
  rw [Metric.mem_ball, dist_eq_norm] at hB
  have hSB : ‖S‖ * ‖B - A‖ ≤ c / 2 := by
    calc ‖S‖ * ‖B - A‖ ≤ (‖S‖ + 1) * (c / (2 * (‖S‖ + 1))) := by
          gcongr
          linarith
      _ = c / 2 := by field_simp
  have := inner_apply_apply_sub_le S A B v
  nlinarith [hcS v, sq_nonneg ‖v‖]

/-- The operators with a Lyapunov form are an open set. -/
theorem isOpen_setOf_hasLyapunovForm : IsOpen {A : E →L[ℝ] E | A.HasLyapunovForm} := by
  refine isOpen_iff_mem_nhds.mpr fun A hA ↦ ?_
  obtain ⟨S, hS, c, hc, hB⟩ := hA.exists_eventually_nhds
  filter_upwards [hB] with B hB using ⟨S, hS, c, hc, hB⟩

/-- **An operator with a Lyapunov form has no purely imaginary eigenvalue.** If `A v = -ω • w`
and `A w = ω • v`, so that `v + i w` is an eigenvector of the complexification of `A` with
eigenvalue `i ω`, then `v = 0` and `w = 0`. -/
theorem HasLyapunovForm.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul (h : A.HasLyapunovForm)
    {ω : ℝ} {v w : E} (hv : A v = -ω • w) (hw : A w = ω • v) : v = 0 ∧ w = 0 := by
  obtain ⟨S, hS, c, hc, hcS⟩ := h
  obtain ⟨hB, hAB⟩ := innerSL_comp_apply_swap_and_forall_pos hS hc hcS
  exact eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul_of_forall_pos hB hAB hv hw

/-- **The norm estimate for a Lyapunov form.** If `S` is symmetric and `c ‖v‖² ≤ ⟪S (A v), v⟫` for
every `v`, then `c ‖v‖ ≤ ‖A‖ ‖S v‖`. -/
theorem mul_norm_le_opNorm_mul_norm_apply_of_forall_le_inner {S : E →L[ℝ] E}
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) {c : ℝ} (h : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) (v : E) :
    c * ‖v‖ ≤ ‖A‖ * ‖S v‖ := by
  rcases (norm_nonneg v).eq_or_lt with hv | hv
  · rw [← hv, mul_zero]
    positivity
  have h₁ : ⟪S (A v), v⟫_ℝ ≤ ‖A‖ * ‖S v‖ * ‖v‖ := by
    rw [hS.apply_clm]
    calc ⟪A v, S v⟫_ℝ ≤ ‖A v‖ * ‖S v‖ := real_inner_le_norm _ _
      _ ≤ ‖A‖ * ‖v‖ * ‖S v‖ := by gcongr; exact A.le_opNorm v
      _ = ‖A‖ * ‖S v‖ * ‖v‖ := by ring
  have h₂ : c * ‖v‖ * ‖v‖ ≤ ‖A‖ * ‖S v‖ * ‖v‖ := by nlinarith [h v]
  exact le_of_mul_le_mul_right h₂ hv

/-- A symmetric Lyapunov form `S` of `A`, with `c ‖v‖² ≤ ⟪S (A v), v⟫` and `c > 0`, is bounded
below by a positive constant: `α ‖v‖ ≤ ‖S v‖`. -/
theorem exists_pos_forall_mul_norm_le_norm_apply_of_forall_le_inner {S : E →L[ℝ] E}
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) : ∃ α > 0, ∀ v, α * ‖v‖ ≤ ‖S v‖ := by
  refine ⟨c / (‖A‖ + 1), by positivity, fun v ↦ ?_⟩
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_norm_le_opNorm_mul_norm_apply_of_forall_le_inner hS h v, norm_nonneg (S v)]

/-- **A Lyapunov form is a Lyapunov form along the segment to itself.** If `S` is a symmetric
Lyapunov form of `A`, with `c ‖v‖² ≤ ⟪S (A v), v⟫` and `c > 0`, then for `0 ≤ t ≤ 1` the operator
`(1 - t) A + t S` has the Lyapunov form `S`, since `⟪S (S v), v⟫ = ‖S v‖²`. So every operator with
a symmetric Lyapunov form is joined to a bounded-below symmetric operator through operators with
Lyapunov forms. -/
theorem hasLyapunovForm_one_sub_smul_add_smul {S : E →L[ℝ] E}
    (hS : (S : E →ₗ[ℝ] E).IsSymmetric) {c : ℝ} (hc : 0 < c)
    (h : ∀ v, c * ‖v‖ ^ 2 ≤ ⟪S (A v), v⟫_ℝ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ((1 - t) • A + t • S).HasLyapunovForm := by
  obtain ⟨α, hα, hgap⟩ := exists_pos_forall_mul_norm_le_norm_apply_of_forall_le_inner hS hc h
  refine ⟨S, hS, min c (α ^ 2), lt_min hc (by positivity), fun v ↦ ?_⟩
  have hform : ⟪S (((1 - t) • A + t • S) v), v⟫_ℝ =
      (1 - t) * ⟪S (A v), v⟫_ℝ + t * ‖S v‖ ^ 2 := by
    simp only [add_apply, smul_apply, map_add, map_smul, inner_add_left, real_inner_smul_left,
      hS.apply_clm (S v), real_inner_self_eq_norm_sq]
  have hSv : α ^ 2 * ‖v‖ ^ 2 ≤ ‖S v‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (hgap v) 2
  rw [hform]
  have hm₁ := min_le_left c (α ^ 2)
  have hm₂ := min_le_right c (α ^ 2)
  have hv := sq_nonneg ‖v‖
  have h₁ : (1 - t) * (min c (α ^ 2) * ‖v‖ ^ 2) ≤ (1 - t) * ⟪S (A v), v⟫_ℝ :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hm₁ hv).trans (h v)) (by linarith)
  have h₂ : t * (min c (α ^ 2) * ‖v‖ ^ 2) ≤ t * ‖S v‖ ^ 2 :=
    mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hm₂ hv).trans hSv) ht₀
  linarith

/-- An operator with a Lyapunov form is injective. -/
theorem HasLyapunovForm.injective (h : A.HasLyapunovForm) : Function.Injective A := by
  refine (injective_iff_map_eq_zero A).mpr fun v hv ↦ ?_
  exact (h.eq_zero_of_apply_eq_neg_smul_of_apply_eq_smul (ω := 0) (w := 0) (by simp [hv])
    (by simp)).1

/-- **The negated adjoint has a Lyapunov form.** In finite dimensions, if `A` has the Lyapunov
form `S`, then `-A†` has the Lyapunov form `-S⁻¹`. The operator `-A†` is the coefficient of
`d/ds - A†`, the negative of the formal adjoint `-d/ds + A†` of `d/ds + A`. -/
theorem HasLyapunovForm.neg_adjoint [FiniteDimensional ℝ E] (h : A.HasLyapunovForm) :
    (-adjoint A).HasLyapunovForm := by
  obtain ⟨S, hS, c, hc, hcS⟩ := h
  -- `S` is injective, hence invertible since `E` is finite dimensional.
  have hinj : Function.Injective (S : E →ₗ[ℝ] E) := by
    refine (injective_iff_map_eq_zero (S : E →ₗ[ℝ] E)).mpr fun x hx ↦ ?_
    have hx' : S x = 0 := by rwa [coe_coe] at hx
    have h₁ := hcS x
    rw [hS.apply_clm, hx', inner_zero_right] at h₁
    have : ‖x‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖x‖]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp this)
  obtain ⟨e, he⟩ : ∃ e : E ≃ₗ[ℝ] E, ∀ x, e x = S x :=
    ⟨LinearEquiv.ofInjectiveEndo (S : E →ₗ[ℝ] E) hinj, fun x ↦ by
      rw [LinearEquiv.coe_ofInjectiveEndo, coe_coe]⟩
  set T : E →L[ℝ] E := LinearMap.toContinuousLinearMap e.symm.toLinearMap with hT
  have hST (w : E) : S (T w) = w := by
    rw [← he, hT, LinearMap.coe_toContinuousLinearMap', LinearEquiv.coe_toLinearMap,
      LinearEquiv.apply_symm_apply]
  have hTsym : (T : E →ₗ[ℝ] E).IsSymmetric := fun a b ↦ by
    simp only [coe_coe]
    conv_lhs => rw [← hST b]
    conv_rhs => rw [← hST a]
    rw [← hS.apply_clm]
  have hnegT : ((-T : E →L[ℝ] E) : E →ₗ[ℝ] E).IsSymmetric := fun a b ↦ by
    simp only [coe_coe, neg_apply, inner_neg_left, inner_neg_right, hTsym.apply_clm]
  refine ⟨-T, hnegT, c / (‖S‖ ^ 2 + 1), by positivity, fun w ↦ ?_⟩
  set x := T w
  have hwx : S x = w := hST w
  -- The quadratic form of `-T` against `-A†` at `w = S x` is that of `S` against `A` at `x`.
  have hform : ⟪(-T) ((-adjoint A) w), w⟫_ℝ = ⟪S (A x), x⟫_ℝ := by
    simp only [neg_apply, map_neg, neg_neg]
    conv_lhs => rw [← hwx]
    rw [← hS.apply_clm, hST, adjoint_inner_left, hS.apply_clm, real_inner_comm]
  rw [hform]
  have hnorm : ‖w‖ ^ 2 ≤ (‖S‖ ^ 2 + 1) * ‖x‖ ^ 2 := by
    rw [← hwx]
    calc ‖S x‖ ^ 2 ≤ (‖S‖ * ‖x‖) ^ 2 := by gcongr; exact S.le_opNorm x
      _ ≤ (‖S‖ ^ 2 + 1) * ‖x‖ ^ 2 := by nlinarith [sq_nonneg ‖x‖]
  calc c / (‖S‖ ^ 2 + 1) * ‖w‖ ^ 2 ≤ c / (‖S‖ ^ 2 + 1) * ((‖S‖ ^ 2 + 1) * ‖x‖ ^ 2) := by
        gcongr
    _ = c * ‖x‖ ^ 2 := by field_simp
    _ ≤ ⟪S (A x), x⟫_ℝ := hcS x

/-- **The adjoint has a Lyapunov form.** In finite dimensions, if `A` has a Lyapunov form, then so
does `A†`. So the reversed coefficient `s ↦ A(-s)†` of a trajectory operator has hyperbolic limits
whenever `A` does. -/
theorem HasLyapunovForm.adjoint [FiniteDimensional ℝ E] (h : A.HasLyapunovForm) :
    (adjoint A).HasLyapunovForm := by
  simpa using h.neg_adjoint.neg

end ContinuousLinearMap

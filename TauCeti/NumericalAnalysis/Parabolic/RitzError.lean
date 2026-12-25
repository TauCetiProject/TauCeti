/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.NumericalAnalysis.Parabolic.Projection
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Analysis.Sobolev.W1p.ConnectedComponents

/-!
# The Ritz projection error for the Dirichlet form

On an open set `Ω ⊆ ℝᵈ`, the Dirichlet form `a(u, v) = ∫_Ω ∇u · ∇v` on `H¹₀(Ω)` is the energy
form of `-Δ`. A family of subspaces `S h ⊆ H¹₀(Ω)`, `0 < h < 1`, has approximation order `r` with
constant `C` when every `w ∈ H¹₀(Ω) ∩ H^s(Ω)`, `1 ≤ s ≤ r`, has some `χ ∈ S h` with
`‖w - χ‖ + h ‖∇(w - χ)‖ ≤ C h^s |w|_{H^s}`. Under `H²` regularity of the Dirichlet problem and
approximation order `r ≥ 2`, the Ritz projection `R w` of `w` onto `S h` satisfies

`‖R w - w‖ + h ‖∇(R w - w)‖ ≤ C' h^s |w|_{H^s}`, `1 ≤ s ≤ r`.

The gradient bound is Céa's lemma with constant `1`, since the Dirichlet form is the inner product
of the gradients; the `L²` bound is the Aubin–Nitsche duality argument with the dual solution
approximated at order `2`. No bound on `Ω` is needed, because only seminorms appear.

## Main definitions

* `TauCeti.dirichletFormH1L0 Ω`: the Dirichlet form on `H¹₀(Ω)`.
* `TauCeti.HasApproximationOrder Ω r C S`: the family `S` has approximation order `r`.

## Main results

* `TauCeti.dirichletFormH1L0_apply`: the Dirichlet form is the energy form with coefficient matrix
  `1` and no lower-order terms.
* `TauCeti.dirichletFormH1L0_apply_eq_inner`: `a(u, v) = ⟪∇u, ∇v⟫`; hence `a` is symmetric
  (`TauCeti.dirichletFormH1L0_comm`, `TauCeti.isSymm_dirichletFormH1L0`), `a(u, u) = ‖∇u‖²`
  (`TauCeti.dirichletFormH1L0_self`) and `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖`
  (`TauCeti.abs_dirichletFormH1L0_le`).
* `TauCeti.dirichletFormH1L0_self_nonneg`, `TauCeti.dirichletFormH1L0_self_eq_zero_iff`,
  `TauCeti.dirichletFormH1L0_self_pos`: `a(u, u) ≥ 0`, with equality only for `u = 0` when `d ≥ 1`;
  under `H²` regularity this holds in every dimension
  (`TauCeti.dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity`).
* `TauCeti.HasApproximationOrder.mono_const`, `.mono_order`, `.mono_submodule`: approximation order
  passes to larger constants, to smaller orders and to larger trial spaces; its gradient part is
  `TauCeti.HasApproximationOrder.exists_mul_norm_gradient_sub_le`.
* `TauCeti.IsRitzProjection.norm_gradient_sub_le`: Céa's lemma for the Dirichlet form,
  `‖∇(R w - w)‖ ≤ ‖∇(w - χ)‖` for every `χ ∈ S`.
* `TauCeti.exists_ritz_error_le`: the Ritz projection error estimate.
* `TauCeti.exists_continuousLinearMap_isRitzProjection_eNorm_sub_le`: Ritz projections onto
  finite-dimensional `S h` exist as a continuous linear map, with `L²` error of order `h^r`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  (1.5), p. 2, Theorem 1.1, p. 5, and Lemma 1.1, p. 8.

The duality step for the Ritz projection is adapted from the one for Galerkin solutions,
`TauCeti.IsGalerkinSolution.norm_value_sub_sq_le`.
-/

public section

open MeasureTheory TopologicalSpace Set TauCeti.PDE
open scoped InnerProductSpace

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

variable (Ω) in
/-- The **Dirichlet form** `a(u, v) = ∫_Ω ∇u · ∇v` on `H¹₀(Ω)`: the energy form with coefficient
matrix `1` and no lower-order terms, the weak form of `-Δ`. -/
noncomputable def dirichletFormH1L0 :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0) (c := 0)
    (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ)))

/-- The Dirichlet form is the energy form on `H¹₀(Ω)` with coefficient matrix `1`. -/
theorem dirichletFormH1L0_def :
    dirichletFormH1L0 Ω = energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0)
      (c := 0) (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ))) :=
  (rfl)

/-- The Dirichlet form is the energy form of `-Δ` on the underlying Sobolev functions. -/
theorem dirichletFormH1L0_apply (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v = energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (u : W1p volume Ω 2) (v : W1p volume Ω 2) :=
  energyFormH1L0_apply _ u v

/-- The Dirichlet form is the `L²` inner product of the gradients: `a(u, v) = ⟪∇u, ∇v⟫`. -/
theorem dirichletFormH1L0_apply_eq_inner (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  rw [dirichletFormH1L0_apply, energyFormH1_one_zero_zero_eq_inner]

/-- The Dirichlet form is symmetric. -/
theorem dirichletFormH1L0_comm (u v : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u v = dirichletFormH1L0 Ω v u := by
  rw [dirichletFormH1L0_apply, dirichletFormH1L0_apply, energyFormH1_one_zero_zero_comm]

/-- The Dirichlet form, as an algebraic bilinear form, is symmetric. -/
theorem isSymm_dirichletFormH1L0 :
    LinearMap.BilinForm.IsSymm (dirichletFormH1L0 Ω).toLinearMap₁₂ :=
  ⟨fun u v ↦ dirichletFormH1L0_comm u v⟩

/-- The Dirichlet form is bounded by the gradients: `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖`. -/
theorem abs_dirichletFormH1L0_le (u v : W1p0 volume Ω 2) :
    |dirichletFormH1L0 Ω u v| ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ * ‖W1p.gradient (v : W1p volume Ω 2)‖ := by
  rw [dirichletFormH1L0_apply_eq_inner]
  exact abs_real_inner_le_norm _ _

/-- The Dirichlet form of `u` with itself is the squared `L²` norm of the gradient of `u`. -/
@[simp]
theorem dirichletFormH1L0_self (u : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u u = ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  rw [dirichletFormH1L0_apply_eq_inner, real_inner_self_eq_norm_sq]

/-- The Dirichlet form is nonnegative on the diagonal: `0 ≤ a(u, u)`. -/
theorem dirichletFormH1L0_self_nonneg (u : W1p0 volume Ω 2) : 0 ≤ dirichletFormH1L0 Ω u u := by
  rw [dirichletFormH1L0_self]
  positivity

/-- **The Dirichlet form is positive definite** on `H¹₀(Ω)` in dimension at least one:
`a(u, u) = 0` only for `u = 0`, since an element of `H¹₀(Ω)` with zero gradient vanishes. -/
theorem dirichletFormH1L0_self_eq_zero_iff [NeZero d] (u : W1p0 volume Ω 2) :
    dirichletFormH1L0 Ω u u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ W1p0.eq_zero_of_gradient_eq_zero ENNReal.ofNat_ne_top ?_, fun h ↦ by simp [h]⟩
  rwa [dirichletFormH1L0_self, sq_eq_zero_iff, norm_eq_zero] at h

/-- Under `H²` regularity of the Dirichlet problem **the Dirichlet form is positive definite** on
`H¹₀(Ω)`, in every dimension. Regularity includes solvability for every right side, and the weak
equation with right side `u`, tested with `u`, reads `⟪∇z, ∇u⟫ = ‖u‖²`; so `∇u = 0` forces
`u = 0`. -/
theorem dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity {Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    (u : W1p0 volume Ω 2) : dirichletFormH1L0 Ω u u = 0 ↔ u = 0 := by
  refine ⟨fun hgrad ↦ ?_, fun h ↦ by simp [h]⟩
  obtain ⟨z, hz, -⟩ := hasAdjointH2Regularity_iff.1 hreg (W1p0.valueL u)
  simp only [Matrix.transpose_one] at hz
  have hzu := hz.inner_gradient_eq u
  rw [dirichletFormH1L0_self, sq_eq_zero_iff, norm_eq_zero] at hgrad
  rw [hgrad, inner_zero_right, W1p0.valueL_apply, eq_comm, inner_self_eq_zero] at hzu
  exact W1p0.valueL_injective (by rw [W1p0.valueL_apply, hzu, map_zero])

/-- The Dirichlet form is positive on the nonzero elements of `H¹₀(Ω)`, in dimension at least
one. -/
theorem dirichletFormH1L0_self_pos [NeZero d] {u : W1p0 volume Ω 2} (hu : u ≠ 0) :
    0 < dirichletFormH1L0 Ω u u :=
  (dirichletFormH1L0_self_nonneg u).lt_of_ne' ((dirichletFormH1L0_self_eq_zero_iff u).not.2 hu)

variable (Ω) in
/-- The family `S h ⊆ H¹₀(Ω)`, `0 < h < 1`, has **approximation order** `r` with constant `C`:
every `w ∈ H¹₀(Ω)` whose value is that of some `ws ∈ H^s(Ω)`, `1 ≤ s ≤ r`, has `χ ∈ S h` with
`‖w - χ‖ + h ‖∇(w - χ)‖ ≤ C h^s |ws|_{H^s}`. -/
def HasApproximationOrder (r : ℕ) (C : ℝ) (S : ℝ → Submodule ℝ (W1p0 volume Ω 2)) : Prop :=
  ∀ h ∈ Ioo (0 : ℝ) 1, ∀ s, 1 ≤ s → s ≤ r → ∀ (w : W1p0 volume Ω 2) (ws : Wkp volume Ω 2 s),
    Wkp.value s ws = W1p.value (w : W1p volume Ω 2) →
      ∃ χ ∈ S h, ‖W1p.value ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ +
          h * ‖W1p.gradient ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ ≤
        C * h ^ s * Wkp.seminorm s s le_rfl ws

/-- Approximation order `r`, written out. -/
theorem hasApproximationOrder_iff {r : ℕ} {C : ℝ} {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} :
    HasApproximationOrder Ω r C S ↔
      ∀ h ∈ Ioo (0 : ℝ) 1, ∀ s, 1 ≤ s → s ≤ r → ∀ (w : W1p0 volume Ω 2)
        (ws : Wkp volume Ω 2 s), Wkp.value s ws = W1p.value (w : W1p volume Ω 2) →
        ∃ χ ∈ S h, ‖W1p.value ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ +
            h * ‖W1p.gradient ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ ≤
          C * h ^ s * Wkp.seminorm s s le_rfl ws :=
  Iff.rfl

/-- Approximation order is monotone in the constant: order `r` with constant `C` gives order `r`
with every larger constant `C'`. -/
theorem HasApproximationOrder.mono_const {r : ℕ} {C C' : ℝ}
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S) (hC : C ≤ C') :
    HasApproximationOrder Ω r C' S := by
  intro h hh s hs1 hsr w ws hws
  obtain ⟨χ, hχ, hb⟩ := hS h hh s hs1 hsr w ws hws
  exact ⟨χ, hχ, hb.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC (pow_nonneg hh.1.le s)) (apply_nonneg _ _))⟩

/-- Approximation order is antitone in the order: order `r` gives every order `r' ≤ r`. -/
theorem HasApproximationOrder.mono_order {r r' : ℕ} {C : ℝ}
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S) (hr : r' ≤ r) :
    HasApproximationOrder Ω r' C S :=
  fun h hh s hs1 hsr ↦ hS h hh s hs1 (hsr.trans hr)

/-- Approximation order is monotone in the trial spaces: it passes from `S` to any family `S'`
with `S h ≤ S' h` for `0 < h < 1`. -/
theorem HasApproximationOrder.mono_submodule {r : ℕ} {C : ℝ}
    {S S' : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S)
    (hSS' : ∀ h ∈ Ioo (0 : ℝ) 1, S h ≤ S' h) : HasApproximationOrder Ω r C S' := by
  intro h hh s hs1 hsr w ws hws
  obtain ⟨χ, hχ, hb⟩ := hS h hh s hs1 hsr w ws hws
  exact ⟨χ, hSS' h hh hχ, hb⟩

/-- The gradient part of approximation order `r`: `h ‖∇(w - χ)‖ ≤ C h^s |ws|_{H^s}` for some
`χ ∈ S h`. -/
theorem HasApproximationOrder.exists_mul_norm_gradient_sub_le {r : ℕ} {C : ℝ}
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) (s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) (w : W1p0 volume Ω 2)
    (ws : Wkp volume Ω 2 s) (hws : Wkp.value s ws = W1p.value (w : W1p volume Ω 2)) :
    ∃ χ ∈ S h, h * ‖W1p.gradient ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ ≤
      C * h ^ s * Wkp.seminorm s s le_rfl ws := by
  obtain ⟨χ, hχ, hb⟩ := hS h hh s hs1 hsr w ws hws
  exact ⟨χ, hχ, (le_add_of_nonneg_left (norm_nonneg _)).trans hb⟩

/-- **Céa's lemma for the Dirichlet form.** The gradient of the Ritz projection error is at most
that of `w - χ`, for every `χ` in the trial space: `‖∇(R w - w)‖ ≤ ‖∇(w - χ)‖`. This is
`LinearMap.norm_map_sub_le_div_mul_norm_map_sub` with the error measured through the gradient. -/
theorem IsRitzProjection.norm_gradient_sub_le {S : Submodule ℝ (W1p0 volume Ω 2)}
    {w r : W1p0 volume Ω 2} (hr : IsRitzProjection (dirichletFormH1L0 Ω) S w r)
    {χ : W1p0 volume Ω 2} (hχ : χ ∈ S) :
    ‖W1p.gradient ((r : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ ≤
      ‖W1p.gradient ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ := by
  have h := (dirichletFormH1L0 Ω).toLinearMap₁₂.norm_map_sub_le_div_mul_norm_map_sub
    (fun x : W1p0 volume Ω 2 ↦ W1p.gradient (x : W1p volume Ω 2)) one_pos (M := 1)
    (fun x ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, dirichletFormH1L0_self, one_mul, sq])
    (fun x y ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, one_mul]
      exact (le_abs_self _).trans (abs_dirichletFormH1L0_le x y))
    hr.mem hχ
    -- Ritz orthogonality: `a(w - r, y) = 0` for `y ∈ S`.
    (fun y hy ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ← neg_sub r w, map_neg,
        neg_apply, hr.apply_sub_eq_zero hy, neg_zero])
  rw [← neg_sub (w : W1p volume Ω 2), map_neg, norm_neg]
  simpa only [div_one, one_mul, Submodule.coe_sub] using h

/-- **Ritz projection error.** Under `H²` regularity of the Dirichlet problem and approximation
order `r ≥ 2`, there is `C'` such that for `0 < h < 1` and `1 ≤ s ≤ r` the Ritz projection `R w`
onto `S h` of every `w ∈ H¹₀(Ω)` whose value is that of some `ws ∈ H^s(Ω)` satisfies
`‖R w - w‖ + h ‖∇(R w - w)‖ ≤ C' h^s |ws|_{H^s}`. Thomée, Theorem 1.1 and Lemma 1.1. -/
theorem exists_ritz_error_le {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1, ∀ s, 1 ≤ s → s ≤ r →
      ∀ (w : W1p0 volume Ω 2) (ws : Wkp volume Ω 2 s),
        Wkp.value s ws = W1p.value (w : W1p volume Ω 2) → ∀ Rw : W1p0 volume Ω 2,
        IsRitzProjection (dirichletFormH1L0 Ω) (S h) w Rw →
        ‖W1p.value ((Rw : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ +
            h * ‖W1p.gradient ((Rw : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ ≤
          C' * h ^ s * Wkp.seminorm s s le_rfl ws := by
  set Cp := max C 0
  set K := max Creg 0
  refine ⟨(Cp * K + 1) * Cp, by positivity, fun h hh s hs1 hsr w ws hws Rw hR => ?_⟩
  have hh0 : 0 < h := hh.1
  have happrox := (hS.mono_const (le_max_left C 0)).exists_mul_norm_gradient_sub_le hh
  set e : W1p volume Ω 2 := (Rw : W1p volume Ω 2) - (w : W1p volume Ω 2) with he_def
  -- The gradient bound: Céa's lemma and approximation at order `s`.
  obtain ⟨χ, hχ, hχb⟩ := happrox s hs1 hsr w ws hws
  have hgrad : h * ‖W1p.gradient e‖ ≤ Cp * h ^ s * Wkp.seminorm s s le_rfl ws :=
    (mul_le_mul_of_nonneg_left (hR.norm_gradient_sub_le hχ) hh0.le).trans hχb
  -- The `L²` bound: duality with the dual solution approximated at order `2`.
  have hL2 : ‖W1p.value e‖ ≤ 1 * (Cp * h * K) * ‖W1p.gradient e‖ := by
    have he : e = ((Rw - w : W1p0 volume Ω 2) : W1p volume Ω 2) :=
      he_def.trans (Submodule.coe_sub _ Rw w).symm
    rw [he]
    refine (hreg.mono (le_max_left Creg 0)).norm_value_le (Vh := S h) (e := Rw - w) zero_le_one
      (memLp_energyIntegrand_const_zero_zero 1) (fun x hx ↦
        (uniformlyEllipticOn_const_one_one (Ω : Set (EuclideanSpace ℝ (Fin d)))).upper_bound hx)
      (fun v hv ↦ (dirichletFormH1L0_apply _ _).symm.trans (hR.apply_sub_eq_zero hv))
      (by positivity) fun ws2 z hz ↦ ?_
    obtain ⟨v, hv, hb⟩ := happrox 2 one_le_two hr z ws2 (by rw [← hz, Wkp.value_firstOrder])
    refine ⟨v, hv, le_of_mul_le_mul_left (hb.trans_eq ?_) hh0⟩
    ring
  calc ‖W1p.value e‖ + h * ‖W1p.gradient e‖
      ≤ (Cp * K + 1) * (h * ‖W1p.gradient e‖) := by linarith
    _ ≤ (Cp * K + 1) * (Cp * h ^ s * Wkp.seminorm s s le_rfl ws) := by gcongr
    _ = (Cp * K + 1) * Cp * h ^ s * Wkp.seminorm s s le_rfl ws := by ring

/-- **Ritz projections of order `h^r`.** Under `H²` regularity of the Dirichlet problem and
approximation order `r ≥ 2` there is `C'` such that, for `0 < h < 1` and `S h` finite-dimensional,
the Ritz projections onto `S h` form a continuous linear map `R` on `H¹₀(Ω)`, and
`‖R w - w‖ ≤ C' h^r |ws|_{H^r}` whenever the value of `w` is that of `ws ∈ H^r(Ω)`. -/
theorem exists_continuousLinearMap_isRitzProjection_eNorm_sub_le {r : ℕ} (hr : 2 ≤ r) {C Creg : ℝ}
    (hreg : HasAdjointH2Regularity volume Ω (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) Creg)
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ h ∈ Ioo (0 : ℝ) 1, FiniteDimensional ℝ (S h) →
      ∃ R : W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2,
        (∀ w, IsRitzProjection (dirichletFormH1L0 Ω) (S h) w (R w)) ∧
        ∀ (w : W1p0 volume Ω 2) (ws : Wkp volume Ω 2 r),
          Wkp.value r ws = W1p.value (w : W1p volume Ω 2) →
          ‖W1p0.valueL (R w - w)‖ₑ ≤
            ENNReal.ofReal (C' * h ^ r) * ENNReal.ofReal (Wkp.seminorm r r le_rfl ws) := by
  obtain ⟨C', hC', hC⟩ := exists_ritz_error_le hr hreg hS
  refine ⟨C', hC', fun h hh _ ↦ ?_⟩
  obtain ⟨R, hR⟩ := exists_continuousLinearMap_isRitzProjection (dirichletFormH1L0 Ω) (S h)
    fun v hv h0 ↦ (dirichletFormH1L0_self_eq_zero_iff_of_hasAdjointH2Regularity hreg v).1 (h0 v hv)
  refine ⟨R, hR, fun w ws hws ↦ ?_⟩
  rw [← ENNReal.ofReal_mul (mul_nonneg hC' (pow_nonneg hh.1.le r)), ← ofReal_norm,
    W1p0.valueL_apply, Submodule.coe_sub]
  exact ENNReal.ofReal_le_ofReal ((le_add_of_nonneg_right
    (mul_nonneg hh.1.le (norm_nonneg _))).trans
      (hC h hh r (one_le_two.trans hr) le_rfl w ws hws (R w) (hR w)))

end TauCeti

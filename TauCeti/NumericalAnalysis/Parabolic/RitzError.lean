/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.Galerkin.DirichletProblem
public import TauCeti.NumericalAnalysis.Parabolic.Projection
import TauCeti.Analysis.Normed.Operator.Coercive
import TauCeti.Analysis.PDE.MaximumPrinciple.Drift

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

* `TauCeti.dirichletForm Ω`: the Dirichlet form on `H¹₀(Ω)`.
* `TauCeti.HasApproximationOrder Ω r C S`: the family `S` has approximation order `r`.

## Main results

* `TauCeti.dirichletForm_apply`: the Dirichlet form is the energy form with coefficient matrix
  `1` and no lower-order terms.
* `TauCeti.dirichletForm_apply_eq_inner`: `a(u, v) = ⟪∇u, ∇v⟫`; hence `a` is symmetric
  (`TauCeti.dirichletForm_comm`), `a(u, u) = ‖∇u‖²` (`TauCeti.dirichletForm_self`) and
  `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖` (`TauCeti.abs_dirichletForm_le`).
* `TauCeti.IsRitzProjection.norm_gradient_sub_le`: Céa's lemma for the Dirichlet form,
  `‖∇(R w - w)‖ ≤ ‖∇(w - χ)‖` for every `χ ∈ S`.
* `TauCeti.IsRitzProjection.norm_value_sub_sq_le`: the duality step for the energy form of
  `-div(A ∇·)` with `A` bounded by `Λ`, `‖R w - w‖² ≤ Λ ‖∇(R w - w)‖ ‖∇(z - χ)‖` for a solution
  `z` of the adjoint problem `-div(Aᵀ ∇z) = R w - w`;
  `TauCeti.IsRitzProjection.norm_value_sub_sq_le_of_dirichletForm`: the case of the Dirichlet
  form, with `-Δz = R w - w` and `Λ = 1`.
* `TauCeti.exists_ritz_error_le`: the Ritz projection error estimate.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  (1.5), p. 2, Theorem 1.1, p. 5, and Lemma 1.1, p. 8.

The duality step for the Ritz projection is adapted from the one for Galerkin solutions,
`TauCeti.IsGalerkinSolution.norm_value_sub_sq_le`.
-/

public section

open MeasureTheory TopologicalSpace Set TauCeti.PDE
open scoped InnerProductSpace Matrix

namespace TauCeti

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

variable (Ω) in
/-- The **Dirichlet form** `a(u, v) = ∫_Ω ∇u · ∇v` on `H¹₀(Ω)`: the energy form with coefficient
matrix `1` and no lower-order terms, the weak form of `-Δ`. -/
noncomputable def dirichletForm :
    W1p0 volume Ω 2 →L[ℝ] W1p0 volume Ω 2 →L[ℝ] ℝ :=
  energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0) (c := 0)
    (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
      (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ)))

/-- The Dirichlet form is the energy form on `H¹₀(Ω)` with coefficient matrix `1`. -/
theorem dirichletForm_def :
    dirichletForm Ω = energyFormH1L0 (a := fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) (b := 0)
      (c := 0) (memLp_top_const (μ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))))
        (energyIntegrand (1 : Matrix (Fin d) (Fin d) ℝ) (0 : EuclideanSpace ℝ (Fin d)) (0 : ℝ))) :=
  (rfl)

/-- The Dirichlet form is the energy form of `-Δ` on the underlying Sobolev functions. -/
theorem dirichletForm_apply (u v : W1p0 volume Ω 2) :
    dirichletForm Ω u v = energyFormH1 (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (u : W1p volume Ω 2) (v : W1p volume Ω 2) :=
  energyFormH1L0_apply _ u v

/-- The Dirichlet form is the `L²` inner product of the gradients: `a(u, v) = ⟪∇u, ∇v⟫`. -/
theorem dirichletForm_apply_eq_inner (u v : W1p0 volume Ω 2) :
    dirichletForm Ω u v =
      ⟪W1p.gradient (u : W1p volume Ω 2), W1p.gradient (v : W1p volume Ω 2)⟫_ℝ := by
  rw [dirichletForm_apply, energyFormH1_one_zero_zero_eq_inner]

/-- The Dirichlet form is symmetric. -/
theorem dirichletForm_comm (u v : W1p0 volume Ω 2) : dirichletForm Ω u v = dirichletForm Ω v u := by
  rw [dirichletForm_apply, dirichletForm_apply, energyFormH1_one_zero_zero_comm]

/-- The Dirichlet form is bounded by the gradients: `|a(u, v)| ≤ ‖∇u‖ ‖∇v‖`. -/
theorem abs_dirichletForm_le (u v : W1p0 volume Ω 2) :
    |dirichletForm Ω u v| ≤
      ‖W1p.gradient (u : W1p volume Ω 2)‖ * ‖W1p.gradient (v : W1p volume Ω 2)‖ := by
  rw [dirichletForm_apply_eq_inner]
  exact abs_real_inner_le_norm _ _

/-- The Dirichlet form of `u` with itself is the squared `L²` norm of the gradient of `u`. -/
@[simp]
theorem dirichletForm_self (u : W1p0 volume Ω 2) :
    dirichletForm Ω u u = ‖W1p.gradient (u : W1p volume Ω 2)‖ ^ 2 := by
  rw [dirichletForm_apply_eq_inner, real_inner_self_eq_norm_sq]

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

/-- The gradient part of approximation order `r`, with the nonnegative constant `max C 0`:
`h ‖∇(w - χ)‖ ≤ max C 0 · h^s |ws|_{H^s}` for some `χ ∈ S h`. -/
theorem HasApproximationOrder.exists_mul_norm_gradient_sub_le {r : ℕ} {C : ℝ}
    {S : ℝ → Submodule ℝ (W1p0 volume Ω 2)} (hS : HasApproximationOrder Ω r C S) {h : ℝ}
    (hh : h ∈ Ioo (0 : ℝ) 1) (s : ℕ) (hs1 : 1 ≤ s) (hsr : s ≤ r) (w : W1p0 volume Ω 2)
    (ws : Wkp volume Ω 2 s) (hws : Wkp.value s ws = W1p.value (w : W1p volume Ω 2)) :
    ∃ χ ∈ S h, h * ‖W1p.gradient ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ ≤
      max C 0 * h ^ s * Wkp.seminorm s s le_rfl ws := by
  obtain ⟨χ, hχ, hb⟩ := hS h hh s hs1 hsr w ws hws
  refine ⟨χ, hχ, ?_⟩
  have h0 := norm_nonneg (W1p.value ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2)))
  have h1 : C * h ^ s * Wkp.seminorm s s le_rfl ws ≤
      max C 0 * h ^ s * Wkp.seminorm s s le_rfl ws :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left C 0) (pow_nonneg hh.1.le s)) (apply_nonneg _ _)
  linarith

/-- **Céa's lemma for the Dirichlet form.** The gradient of the Ritz projection error is at most
that of `w - χ`, for every `χ` in the trial space: `‖∇(R w - w)‖ ≤ ‖∇(w - χ)‖`. This is
`LinearMap.norm_map_sub_le_div_mul_norm_map_sub` with the error measured through the gradient. -/
theorem IsRitzProjection.norm_gradient_sub_le {S : Submodule ℝ (W1p0 volume Ω 2)}
    {w r : W1p0 volume Ω 2} (hr : IsRitzProjection (dirichletForm Ω) S w r) {χ : W1p0 volume Ω 2}
    (hχ : χ ∈ S) :
    ‖W1p.gradient ((r : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ ≤
      ‖W1p.gradient ((w : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ := by
  have h := (dirichletForm Ω).toLinearMap₁₂.norm_map_sub_le_div_mul_norm_map_sub
    (fun x : W1p0 volume Ω 2 ↦ W1p.gradient (x : W1p volume Ω 2)) one_pos (M := 1)
    (fun x ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, dirichletForm_self, one_mul, sq])
    (fun x y ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, one_mul]
      exact (le_abs_self _).trans (abs_dirichletForm_le x y))
    hr.mem hχ
    -- Ritz orthogonality: `a(w - r, y) = 0` for `y ∈ S`.
    (fun y hy ↦ by
      rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, ← neg_sub r w, map_neg,
        neg_apply, hr.apply_sub_eq_zero hy, neg_zero])
  rw [← neg_sub (w : W1p volume Ω 2), map_neg, norm_neg]
  simpa only [div_one, one_mul, Submodule.coe_sub] using h

section Duality

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {A : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

/-- **Duality for the Ritz projection.** Let `|ηᵀ A(x) ξ| ≤ Λ ‖η‖ ‖ξ‖` on the open set `Omega`, and
let `R w` be the Ritz projection of `w ∈ H¹₀(Omega)` onto `S` for the energy form of
`-div(A ∇·)`. If `z ∈ H¹₀(Omega)` solves the adjoint problem `-div(Aᵀ ∇z) = R w - w` weakly, then
`‖R w - w‖² ≤ Λ ‖∇(R w - w)‖ ‖∇(z - χ)‖` for every `χ ∈ S`. Adapted from
`TauCeti.IsGalerkinSolution.norm_value_sub_sq_le`, with Ritz orthogonality in place of Galerkin
orthogonality. -/
theorem IsRitzProjection.norm_value_sub_sq_le {Lam : ℝ} (hLam : 0 ≤ Lam)
    {hcoeff : MemLp (fun x ↦ energyIntegrand (A x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega)}
    (hbound : ∀ x ∈ (Omega : Set (EuclideanSpace ℝ ι)), ∀ eta xi : EuclideanSpace ℝ ι,
      |eta ⬝ᵥ (A x *ᵥ xi)| ≤ Lam * ‖eta‖ * ‖xi‖)
    {S : Submodule ℝ (W1p0 mu Omega 2)} {w r : W1p0 mu Omega 2}
    (hr : IsRitzProjection (energyFormH1L0 hcoeff) S w r) {z : W1p0 mu Omega 2}
    (hz : IsWeakSolutionDirichlet (fun x ↦ (A x)ᵀ) 0 0
      (W1p.value ((r : W1p mu Omega 2) - (w : W1p mu Omega 2))) z)
    {χ : W1p0 mu Omega 2} (hχ : χ ∈ S) :
    ‖W1p.value ((r : W1p mu Omega 2) - (w : W1p mu Omega 2))‖ ^ 2 ≤
      Lam * (‖W1p.gradient ((r : W1p mu Omega 2) - (w : W1p mu Omega 2))‖ *
        ‖W1p.gradient ((z : W1p mu Omega 2) - (χ : W1p mu Omega 2))‖) := by
  simp only [← Submodule.coe_sub] at hz ⊢
  exact hz.norm_value_sq_le_of_energyFormH1_eq_zero hLam hcoeff hbound
    ((energyFormH1L0_apply hcoeff _ _).symm.trans (hr.apply_sub_eq_zero hχ))

end Duality

/-- **Duality for the Ritz projection of the Dirichlet form.** If `z ∈ H¹₀(Ω)` solves
`-Δz = R w - w` weakly, then `‖R w - w‖² ≤ ‖∇(R w - w)‖ ‖∇(z - χ)‖` for every `χ` in the trial
space. -/
theorem IsRitzProjection.norm_value_sub_sq_le_of_dirichletForm
    {S : Submodule ℝ (W1p0 volume Ω 2)} {w r : W1p0 volume Ω 2}
    (hr : IsRitzProjection (dirichletForm Ω) S w r) {z : W1p0 volume Ω 2}
    (hz : IsWeakSolutionDirichlet (fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℝ)) 0 0
      (W1p.value ((r : W1p volume Ω 2) - (w : W1p volume Ω 2))) z)
    {χ : W1p0 volume Ω 2} (hχ : χ ∈ S) :
    ‖W1p.value ((r : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ ^ 2 ≤
      ‖W1p.gradient ((r : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ *
        ‖W1p.gradient ((z : W1p volume Ω 2) - (χ : W1p volume Ω 2))‖ := by
  rw [dirichletForm_def] at hr
  rw [← one_mul (_ * _)]
  exact hr.norm_value_sub_sq_le zero_le_one
    (fun x hx ↦
      (uniformlyEllipticOn_const_one_one (Ω : Set (EuclideanSpace ℝ (Fin d)))).upper_bound hx)
    (by simpa only [Matrix.transpose_one] using hz) hχ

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
        IsRitzProjection (dirichletForm Ω) (S h) w Rw →
        ‖W1p.value ((Rw : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ +
            h * ‖W1p.gradient ((Rw : W1p volume Ω 2) - (w : W1p volume Ω 2))‖ ≤
          C' * h ^ s * Wkp.seminorm s s le_rfl ws := by
  set Cp := max C 0
  set K := max Creg 0
  refine ⟨(Cp * K + 1) * Cp, by positivity, fun h hh s hs1 hsr w ws hws Rw hR => ?_⟩
  have hh0 : 0 < h := hh.1
  have happrox := hS.exists_mul_norm_gradient_sub_le hh
  set e : W1p volume Ω 2 := (Rw : W1p volume Ω 2) - (w : W1p volume Ω 2)
  -- The gradient bound: Céa's lemma and approximation at order `s`.
  obtain ⟨χ, hχ, hχb⟩ := happrox s hs1 hsr w ws hws
  have hgrad : h * ‖W1p.gradient e‖ ≤ Cp * h ^ s * Wkp.seminorm s s le_rfl ws :=
    (mul_le_mul_of_nonneg_left (hR.norm_gradient_sub_le hχ) hh0.le).trans hχb
  -- The `L²` bound: duality with the dual solution approximated at order `2`.
  obtain ⟨z, hz, ws2, hwz, hws2⟩ :=
    hasAdjointH2Regularity_iff.1 (hreg.mono (le_max_left Creg 0)) (W1p.value e)
  obtain ⟨χ', hχ', hχ'b⟩ := happrox 2 one_le_two hr z ws2 (by rw [← hwz, Wkp.value_firstOrder])
  have hz' : ‖W1p.gradient ((z : W1p volume Ω 2) - (χ' : W1p volume Ω 2))‖ ≤
      Cp * h * (K * ‖W1p.value e‖) := by
    refine le_of_mul_le_mul_left ?_ hh0
    calc h * ‖W1p.gradient ((z : W1p volume Ω 2) - (χ' : W1p volume Ω 2))‖
        ≤ Cp * h ^ 2 * Wkp.seminorm 2 2 le_rfl ws2 := hχ'b
      _ ≤ Cp * h ^ 2 * (K * ‖W1p.value e‖) := by gcongr
      _ = h * (Cp * h * (K * ‖W1p.value e‖)) := by ring
  -- `H²` regularity is stated with the transposed coefficient matrix, here `1ᵀ = 1`.
  simp only [Matrix.transpose_one] at hz
  have hsq := (hR.norm_value_sub_sq_le_of_dirichletForm hz hχ').trans
    (mul_le_mul_of_nonneg_left hz' (norm_nonneg _))
  have hL2 : ‖W1p.value e‖ ≤ Cp * K * (h * ‖W1p.gradient e‖) := by
    have h0 : 0 ≤ Cp * K * (h * ‖W1p.gradient e‖) := by positivity
    nlinarith
  calc ‖W1p.value e‖ + h * ‖W1p.gradient e‖
      ≤ (Cp * K + 1) * (h * ‖W1p.gradient e‖) := by linarith
    _ ≤ (Cp * K + 1) * (Cp * h ^ s * Wkp.seminorm s s le_rfl ws) := by gcongr
    _ = (Cp * K + 1) * Cp * h ^ s * Wkp.seminorm s s le_rfl ws := by ring

end TauCeti

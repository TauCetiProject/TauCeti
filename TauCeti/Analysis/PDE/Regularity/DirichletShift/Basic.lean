/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.DirichletProblem
public import TauCeti.Analysis.Sobolev.Wkp.Seminorm

/-!
# Elliptic regularity of order `r` for the Dirichlet problem

For an open set `Ω` and a coefficient matrix `a`, **regularity of order `r`** of the Dirichlet
problem `-div(a ∇z) = g` in `Ω`, `z = 0` on `∂Ω`, is the family of shift estimates

`|z|_{H^s(Ω)} ≤ C ‖g‖_{H^{s-2}(Ω)}`, `2 ≤ s ≤ r`,

for the seminorm `|·|_{H^s}` of the derivatives of order `s`. It is a property of `Ω` and `a`:
error estimates of order `h^r` for finite element methods take it as a hypothesis. It holds on
bounded open sets with `C^r` boundary when `a` is uniformly elliptic with entries of class `C^{r-1}`
on a neighbourhood of the closure of `Ω`, see
`TauCeti.Analysis.PDE.Regularity.DirichletShift.SmoothBoundary`.

## Main definitions

* `TauCeti.PDE.HasDirichletRegularity mu Ω a r C`: the shift estimates up to order `r`.

## Main results

* `TauCeti.PDE.HasDirichletRegularity.exists_norm_le`: for a coercive energy form the shift
  estimates bound the full norm, `‖z‖_{H^s} ≤ K ‖g‖_{H^{s-2}}`.

## References

* V. Thomée, *Galerkin Finite Element Methods for Parabolic Problems*, 2nd ed., Springer, 2006,
  Chapter 3, p. 40.
-/

public section

open MeasureTheory Set TopologicalSpace
open scoped ENNReal InnerProductSpace

namespace TauCeti.PDE

variable {ι : Type*} [Fintype ι] {mu : Measure (EuclideanSpace ℝ ι)} [mu.IsAddHaarMeasure]
  {Omega : Opens (EuclideanSpace ℝ ι)} {a : EuclideanSpace ℝ ι → Matrix ι ι ℝ}

variable (mu Omega a) in
/-- **Regularity of order `r` of the Dirichlet problem** with constant `C`: for every `s` with
`s + 2 ≤ r` and every `g ∈ H^s(Ω)` the problem `-div(a ∇z) = g` has a weak solution `z ∈ H¹₀(Ω)`
that is the first-order part of some `w ∈ H^{s+2}(Ω)` with `|w|_{H^{s+2}} ≤ C ‖g‖_{H^s}`, where
`|·|_{H^{s+2}}` is the `L²` norm of the weak derivative of order `s + 2`. -/
def HasDirichletRegularity (r : ℕ) (C : ℝ) : Prop :=
  ∀ s, s + 2 ≤ r → ∀ g : Wkp mu Omega 2 s, ∃ z : W1p0 mu Omega 2,
    IsWeakSolutionDirichlet a 0 0 (Wkp.value s g) z ∧
      ∃ w : Wkp mu Omega 2 (s + 2), Wkp.firstOrder (s + 1) w = (z : W1p mu Omega 2) ∧
        Wkp.seminorm (s + 2) (s + 2) le_rfl w ≤ C * ‖g‖

/-- Regularity of order `r` of the Dirichlet problem, written out. -/
theorem hasDirichletRegularity_iff {r : ℕ} {C : ℝ} :
    HasDirichletRegularity mu Omega a r C ↔
      ∀ s, s + 2 ≤ r → ∀ g : Wkp mu Omega 2 s, ∃ z : W1p0 mu Omega 2,
        IsWeakSolutionDirichlet a 0 0 (Wkp.value s g) z ∧
          ∃ w : Wkp mu Omega 2 (s + 2), Wkp.firstOrder (s + 1) w = (z : W1p mu Omega 2) ∧
            Wkp.seminorm (s + 2) (s + 2) le_rfl w ≤ C * ‖g‖ :=
  Iff.rfl

/-- Regularity of order `r` with constant `C` holds with every larger constant. -/
theorem HasDirichletRegularity.mono_const {r : ℕ} {C C' : ℝ}
    (h : HasDirichletRegularity mu Omega a r C) (hC : C ≤ C') :
    HasDirichletRegularity mu Omega a r C' := fun s hs g ↦ by
  obtain ⟨z, hz, w, hwz, hw⟩ := h s hs g
  exact ⟨z, hz, w, hwz, hw.trans (mul_le_mul_of_nonneg_right hC (norm_nonneg g))⟩

/-- Regularity of order `r` gives regularity of every order `r' ≤ r`. -/
theorem HasDirichletRegularity.mono_order {r r' : ℕ} {C : ℝ}
    (h : HasDirichletRegularity mu Omega a r C) (hr : r' ≤ r) :
    HasDirichletRegularity mu Omega a r' C :=
  fun s hs ↦ h s (hs.trans hr)

/-- **The full-norm shift estimate.** For a coercive energy form, regularity of order `r` bounds the
whole Sobolev norm of a weak solution: there is `K` such that for `s + 2 ≤ r` every weak solution
`z ∈ H¹₀(Ω)` of `-div(a ∇z) = g`, `g ∈ H^s(Ω)`, is the first-order part of some `w ∈ H^{s+2}(Ω)`
with `‖w‖_{H^{s+2}} ≤ K ‖g‖_{H^s}`. -/
theorem HasDirichletRegularity.exists_norm_le {r : ℕ} {C : ℝ}
    (h : HasDirichletRegularity mu Omega a r C)
    {hcoeff : MemLp (fun x ↦ energyIntegrand (a x)
      ((0 : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) x) ((0 : EuclideanSpace ℝ ι → ℝ) x)) ⊤
      (mu.restrict Omega)} (hcoercive : IsCoercive (energyFormH1L0 hcoeff)) :
    ∃ K, 0 ≤ K ∧ ∀ s, s + 2 ≤ r → ∀ (g : Wkp mu Omega 2 s) (z : W1p0 mu Omega 2),
      IsWeakSolutionDirichlet a 0 0 (Wkp.value s g) z →
        ∃ w : Wkp mu Omega 2 (s + 2), Wkp.firstOrder (s + 1) w = (z : W1p mu Omega 2) ∧
          ‖w‖ ≤ K * ‖g‖ := by
  obtain ⟨α, hα, hcoer⟩ := id hcoercive
  have huniq {g : Lp ℝ 2 (mu.restrict Omega)} {z z' : W1p0 mu Omega 2}
      (hz : IsWeakSolutionDirichlet a 0 0 g z) (hz' : IsWeakSolutionDirichlet a 0 0 g z') :
      z' = z := (existsUnique_isWeakSolutionDirichlet hcoeff hcoercive g).unique hz' hz
  set M := max α⁻¹ C
  have hM : 0 ≤ M := (inv_pos.2 hα).le.trans (le_max_left _ _)
  refine ⟨(r + 1) * M, by positivity, fun s hs g z hz ↦ ?_⟩
  obtain ⟨z', hz', w, hwz, -⟩ := h s hs g
  obtain rfl := huniq hz hz'
  have hz1 : ‖(z' : W1p mu Omega 2)‖ ≤ M * ‖g‖ := by
    refine (norm_le_of_isWeakSolutionDirichlet hα (fun v ↦ ?_) hz).trans ?_
    · simpa only [energyFormH1L0_apply, pow_two, mul_assoc] using hcoer v
    · rw [div_eq_inv_mul]
      exact mul_le_mul (le_max_left _ _) (Wkp.norm_value_le s g) (norm_nonneg _) hM
  have hsemi : ∀ j (hj : j ≤ s + 2), Wkp.seminorm (s + 2) j hj w ≤ M * ‖g‖
    | 0, _ => by
      rw [Wkp.seminorm_zero_apply, ← Wkp.value_firstOrder, hwz]
      exact (W1p.norm_value_le _).trans hz1
    | 1, _ => by
      rw [Wkp.seminorm_one_apply, hwz]
      exact (W1p.norm_gradient_le _).trans hz1
    | j + 2, hj => by
      -- The derivatives of order `j + 2` are bounded by regularity at that order.
      obtain ⟨z'', hz'', w', hwz', hw'⟩ := h j (hj.trans hs) (Wkp.toOrderL (by omega : j ≤ s) g)
      rw [Wkp.value_toOrderL] at hz''
      obtain rfl := huniq hz hz''
      have hww : Wkp.toOrderL hj w = w' := Wkp.ext (j + 2) (by
        rw [Wkp.value_toOrderL, ← Wkp.value_firstOrder, hwz, ← hwz', Wkp.value_firstOrder])
      rw [← Wkp.seminorm_toOrderL le_rfl hj, hww]
      exact hw'.trans (mul_le_mul (le_max_right _ _) (Wkp.norm_toOrderL_le _ g)
        (norm_nonneg _) hM)
  refine ⟨w, hwz, (Wkp.norm_le_of_forall_pow_mul_seminorm_le w one_pos
    fun j hj ↦ by simpa only [one_pow, one_mul] using hsemi j hj).trans ?_⟩
  simp only [inv_one, max_self, one_pow, mul_one, ← mul_assoc]
  gcongr

end TauCeti.PDE

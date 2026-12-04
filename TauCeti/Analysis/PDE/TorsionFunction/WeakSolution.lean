/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.ClassicalSolution
public import TauCeti.Analysis.PDE.EnergyForm.Sobolev
public import TauCeti.Analysis.PDE.TorsionFunction.Ball
public import TauCeti.MeasureTheory.Function.PreciseRepresentative
import TauCeti.Analysis.PDE.WeakLaplacian
import TauCeti.Analysis.Sobolev.W1p.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian
import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.NormRpow

/-!
# The torsion function of the unit ball as a weak solution

Let `B` be the unit ball of `ℝⁿ`, `n ≥ 1`, and `v(x) = (1 - ‖x‖²) / (2n)` its torsion function
(`TauCeti.PDE.ballTorsionFunction`), which solves `-Δv = 1`. This file identifies `v` with the
Lax–Milgram solution of the Dirichlet problem `-Δu = 1` in `B`, `u = 0` on `∂B`, computes its norms
in `H¹(B)`, and records the `H¹` facts about it that its weak formulation needs:

* an element `u ∈ H¹₀(B)` is the weak solution of `-Δu = 1` exactly when it equals `v` almost
  everywhere (`TauCeti.PDE.isWeakSolutionDirichlet_iff_value_ae_eq_ballTorsionFunction`);
* if `u ∈ H¹(B)` equals `v`, then `‖∇u‖²_{L²} = |B| / (n (n + 2))`
  (`TauCeti.PDE.norm_gradient_sq_of_value_ae_eq_ballTorsionFunction`) and
  `‖u‖²_{L²} = 2 |B| / (n² (n + 2) (n + 4))`
  (`TauCeti.PDE.norm_value_sq_of_value_ae_eq_ballTorsionFunction`);
* on every bounded open set, `v` is represented by an element of `H¹` whose weak gradient is its
  classical gradient `-x / n` (`TauCeti.PDE.exists_w1p_value_ae_eq_ballTorsionFunction`);
* the precise representative of the gradient of such an element is `-x / n`
  (`TauCeti.PDE.eqOn_preciseRepresentative_gradient_ballTorsionFunction`);
* on every open set, such an element solves `-Δu = 1` weakly with a scalar datum:
  `∫_Ω ∇u · ∇φ = ∫_Ω φ` for every test function `φ`
  (`energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction`).

In the first three statements the domain is any `Ω : Opens ℝⁿ` whose underlying set is the unit
ball, so they apply to whichever bundling of the ball a caller uses. The norms are radial integrals,
computed from the moments `∫_B ‖x‖^s = n / (n + s) |B|` (`TauCeti.integral_norm_rpow_ball`). Their
sum is `‖u‖²_{H¹}`, the left side of the a priori bound `‖u‖_{H¹} ≤ ‖f‖_{L²} / C` for a coercivity
constant `C` of the energy form on `H¹₀(B)`.

## References

* L. C. Evans, *Partial Differential Equations*, 2nd ed., Section 6.1.2 (the weak formulation) and
  §6.2.1–§6.2.2.
* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 8.2.
-/

public section

noncomputable section

open InnerProductSpace Laplacian MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped Distributions Gradient

namespace TauCeti

namespace PDE

section Ball

variable {n : ℕ} {Omega : Opens (EuclideanSpace ℝ (Fin (n + 1)))}

/-- The radial moments `∫_B ‖x‖^s = (n + 1) |B| / (n + 1 + s)` of the unit ball `B` of `ℝ^{n+1}`,
for `s ≥ 0`. -/
private theorem integral_ball_norm_rpow {s : ℝ} (hs : 0 ≤ s) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1, ‖x‖ ^ s =
      (n + 1) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) / (n + 1 + s) := by
  rw [integral_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
    zero_le_one, finrank_euclideanSpace_fin, Real.one_rpow]
  push_cast
  ring

/-- **The weak solution of `-Δu = 1` on the unit ball is the torsion function.** On the unit ball
`B` of `ℝ^{n+1}`, an element `u ∈ H¹₀(B)` solves `-Δu = 1` in `B`, `u = 0` on `∂B`, weakly
exactly when it equals `(1 - ‖x‖²) / (2(n + 1))` almost everywhere. -/
theorem isWeakSolutionDirichlet_iff_value_ae_eq_ballTorsionFunction
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1)
    {f : Lp ℝ 2 (volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))))}
    (hf : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))] fun _ => 1)
    (u : W1p0 volume Omega 2) :
    IsWeakSolutionDirichlet (fun _ => 1) 0 0 f u ↔
      W1p.value (u : W1p volume Omega 2)
        =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
          ballTorsionFunction (Fin (n + 1)) := by
  have hw : ContDiff ℝ 2 (ballTorsionFunction (Fin (n + 1))) := contDiff_ballTorsionFunction
  have hw0 : ∀ x ∈ frontier (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      ballTorsionFunction (Fin (n + 1)) x = 0 := fun x hx => by
    rw [hΩ, frontier_ball 0 one_ne_zero] at hx
    exact ballTorsionFunction_eq_zero_of_mem_sphere hx
  have hfΔ : f =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      -Δ (ballTorsionFunction (Fin (n + 1))) := by
    filter_upwards [hf] with x hx
    rw [hx, Pi.neg_apply, laplacian_ballTorsionFunction, neg_neg]
  -- Every weak solution is the classical solution `v`.
  have key {v : W1p0 volume Omega 2} (hv : IsWeakSolutionDirichlet (fun _ => 1) 0 0 f v) :=
    hv.value_ae_eq_of_contDiffOn hΩ.le hw.contDiffOn hw.continuous.continuousOn hw0 hfΔ
  refine ⟨key, fun hu => ?_⟩
  -- Conversely, `u` has the value of the Lax–Milgram solution, so it is that solution.
  obtain ⟨u₀, hu₀, -⟩ := existsUnique_isWeakSolutionDirichlet_laplacian_of_subset_ball hΩ.le f
  have huu₀ : u = u₀ := Subtype.ext (W1p.ext_value (Lp.ext (hu.trans (key hu₀).symm)))
  exact huu₀ ▸ hu₀

/-- **The Dirichlet energy of the torsion function of the unit ball.** If `u ∈ H¹(B)` equals the
torsion function `(1 - ‖x‖²) / (2(n + 1))` of the unit ball `B` of `ℝ^{n+1}`, then
`‖∇u‖²_{L²(B)} = |B| / ((n + 1)(n + 3))`. -/
theorem norm_gradient_sq_of_value_ae_eq_ballTorsionFunction
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1) {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      ballTorsionFunction (Fin (n + 1))) :
    ‖W1p.gradient u‖ ^ 2 =
      volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) / ((n + 1) * (n + 3)) := by
  rw [Lp.norm_sq_eq_integral_of_ae_eq
    (W1p.gradient_ae_eq_of_contDiffOn u contDiff_ballTorsionFunction.contDiffOn hu), hΩ]
  simp_rw [gradient_ballTorsionFunction, norm_smul, mul_pow]
  rw [integral_const_mul]
  simp_rw [← Real.rpow_two ‖_‖]
  rw [integral_ball_norm_rpow zero_le_two]
  simp only [norm_neg, norm_inv, Fintype.card_fin, Nat.cast_add, Nat.cast_one, Real.norm_eq_abs,
    Real.rpow_two]
  rw [abs_of_pos (by positivity)]
  field_simp
  ring

/-- **The `L²` norm of the torsion function of the unit ball.** If `u ∈ H¹(B)` equals the torsion
function `(1 - ‖x‖²) / (2(n + 1))` of the unit ball `B` of `ℝ^{n+1}`, then
`‖u‖²_{L²(B)} = 2 |B| / ((n + 1)² (n + 3)(n + 5))`. -/
theorem norm_value_sq_of_value_ae_eq_ballTorsionFunction
    (hΩ : (Omega : Set (EuclideanSpace ℝ (Fin (n + 1)))) = ball 0 1) {u : W1p volume Omega 2}
    (hu : W1p.value u =ᵐ[volume.restrict (Omega : Set (EuclideanSpace ℝ (Fin (n + 1))))]
      ballTorsionFunction (Fin (n + 1))) :
    ‖W1p.value u‖ ^ 2 = 2 * volume.real (ball (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) /
      ((n + 1) ^ 2 * (n + 3) * (n + 5)) := by
  have hint {r : ℝ} (hr : 0 ≤ r) :
      Integrable (fun x : EuclideanSpace ℝ (Fin (n + 1)) => ‖x‖ ^ r) (volume.restrict (ball 0 1)) :=
    integrableOn_norm_rpow_ball (by rw [finrank_euclideanSpace_fin]; push_cast; linarith)
  -- The square of the torsion function is a combination of the radial moments of order `0, 2, 4`.
  have hsq (x : EuclideanSpace ℝ (Fin (n + 1))) : ‖ballTorsionFunction (Fin (n + 1)) x‖ ^ 2 =
      (4 * ((n : ℝ) + 1) ^ 2)⁻¹ * (‖x‖ ^ (0 : ℝ) - 2 * ‖x‖ ^ (2 : ℝ) + ‖x‖ ^ (4 : ℝ)) := by
    rw [Real.norm_eq_abs, sq_abs, ballTorsionFunction_apply, Fintype.card_fin, Real.rpow_zero,
      Real.rpow_ofNat, Real.rpow_ofNat]
    push_cast
    field_simp
    ring
  rw [Lp.norm_sq_eq_integral_of_ae_eq hu, hΩ]
  simp_rw [hsq]
  rw [integral_const_mul,
    integral_add (f := fun x => ‖x‖ ^ (0 : ℝ) - 2 * ‖x‖ ^ (2 : ℝ))
      ((hint le_rfl).sub ((hint zero_le_two).const_mul 2)) (hint zero_le_four),
    integral_sub (hint le_rfl) ((hint zero_le_two).const_mul 2), integral_const_mul]
  rw [integral_ball_norm_rpow le_rfl, integral_ball_norm_rpow zero_le_two,
    integral_ball_norm_rpow zero_le_four]
  field_simp
  ring

end Ball

section Fintype

variable {ι : Type*} [Fintype ι]

/-- On a bounded open set, the torsion function of the unit ball is represented by an element of
`H¹(Ω)` whose weak gradient is its classical gradient `-x / n`. -/
theorem exists_w1p_value_ae_eq_ballTorsionFunction {Ω : Opens (EuclideanSpace ℝ ι)}
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ ι))) :
    ∃ u : W1p volume Ω 2, W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction ι ∧
      W1p.gradient u =ᵐ[volume.restrict Ω] fun x => -(Fintype.card ι : ℝ)⁻¹ • x := by
  simpa [gradient_ballTorsionFunction_eq] using
    W1p.exists_value_gradient_ae_eq_of_contDiffOn_of_isCompact (mu := volume) (p := 2) isOpen_univ
      contDiff_ballTorsionFunction.contDiffOn hΩ.isCompact_closure subset_closure (subset_univ _)

/-- The precise representative of the gradient of the torsion function is its classical gradient
`-x / n` on the open set. -/
theorem eqOn_preciseRepresentative_gradient_ballTorsionFunction
    {Ω : Opens (EuclideanSpace ℝ ι)} {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction ι) :
    EqOn (preciseRepresentative volume (W1p.gradient u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι))
      (fun x => -(Fintype.card ι : ℝ)⁻¹ • x) Ω := by
  refine eqOn_preciseRepresentative_of_continuousOn Ω.isOpen
    ((Lp.memLp (W1p.gradient u)).locallyIntegrableOn (by norm_num)) ?_
    (continuous_const_smul _).continuousOn
  simpa [gradient_ballTorsionFunction_eq] using
    W1p.gradient_ae_eq_of_contDiffOn u contDiff_ballTorsionFunction.contDiffOn hu

/-- **The torsion function solves `-Δu = 1` weakly, with a scalar datum.** In dimension `n ≥ 1`,
on every open set `Ω`, an element of `H¹(Ω)` equal to the torsion function satisfies
`∫_Ω ∇u · ∇φ = ∫_Ω φ` for every test function `φ`. -/
theorem energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_setIntegral_of_ae_eq_ballTorsionFunction
    [Nonempty ι] [DecidableEq ι] {Ω : Opens (EuclideanSpace ℝ ι)} {u : W1p volume Ω 2}
    (hu : W1p.value u =ᵐ[volume.restrict Ω] ballTorsionFunction ι)
    (φ : 𝓓(Ω, ℝ)) :
    energyFormH1 (fun _ => 1) 0 0 u (W1p.ofTestFunctionₗ volume Ω 2 φ) = ∫ x in Ω, φ x := by
  rw [energyFormH1_one_zero_zero_ofTestFunctionₗ_eq_neg_integral_laplacian_smul hu,
    contDiff_ballTorsionFunction.contDiffOn.integral_laplacian_smul_eq_integral_smul_laplacian φ,
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => φ.zero_on_compl hx]
  simp [← integral_neg]

end Fintype

end PDE

end TauCeti

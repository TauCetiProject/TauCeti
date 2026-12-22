/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.Incompressible.Convective.Strong
public import TauCeti.Analysis.PDE.Incompressible.StrongSolution
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import TauCeti.Analysis.PDE.HeatKernel.WeakHessian
import TauCeti.Analysis.PDE.Incompressible.Convective.Planar
import TauCeti.Analysis.PDE.Incompressible.StokesSemigroup
import TauCeti.Analysis.Sobolev.WeakDeriv.Divergence.HessianEnergy
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.RestrictIoo

/-!
# The enstrophy of strong solutions

Let `E` be a real inner product space of dimension two or three with Lebesgue measure and let
`ν > 0`. This file proves the `H¹` energy identity of a strong solution `u` of the Navier–Stokes
equations with no force and initial value in `H¹_σ(E)`, in dimensions three and two. In dimension
three it reads

`‖∇u(t)‖₂² + 2ν ∫ₛᵗ ‖Δu‖₂² = ‖∇u(s)‖₂² + 2 ∫ₛᵗ ∫ ⟪(u · ∇) u, Δu⟫`,

(`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_eq`), and
with it the differential inequality for the enstrophy `y = ‖∇u‖₂²`,

`d/dt y + ν ‖Δu‖₂² ≤ C ν⁻³ y³`, `C = 162 c⁶`,

in integrated form
(`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_le`),
where `c = TauCeti.sobolevConst 3 2` is the constant of Sobolev's inequality `‖u‖₆ ≤ c ‖∇u‖₂`. Here
`‖∇u‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal, with pointwise Hilbert–Schmidt
norms, and the solution is taken in its representative continuous with values in `H¹_σ(E)`. We
write `‖Du‖₂` for the norm in `L²` of the weak derivative `TauCeti.SolenoidalW1p.weakFDerivL` with
pointwise operator norms; `‖Du‖₂² ≤ ‖∇u‖₂²`
(`TauCeti.SolenoidalW1p.norm_weakFDerivL_sq_le_gradientForm`).

In dimension two the convective term is orthogonal to the Laplacian, `∫ ⟪(u · ∇) u, Δu⟫ = 0`, and
the identity becomes

`‖∇u(t)‖₂² + 2ν ∫ₛᵗ ‖Δu‖₂² = ‖∇u(s)‖₂²`

(`exists_continuousOn_and_gradientForm_add_integral_eq_of_finrank_eq_two`, in the namespace
`TauCeti.IsNavierStokesStrongSolution`). In the plane `‖∇u‖₂` is the `L²` norm of the scalar
vorticity (`TauCeti.SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_integral_sq`), so
the enstrophy decreases. With the energy equality
`2ν ∫ₐᵗ ‖∇u‖₂² ≤ ‖u(a)‖₂²` it gives the decay `‖∇u(t)‖₂² ≤ ‖u(a)‖₂² / (2ν (t - a))`
(`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two`).

## The argument

A field `u ∈ H¹_σ(E)` whose weak Laplacian `L` lies in `L²` satisfies `∫ ⟪∇u, ∇v⟫ = -⟪L, v⟫` for
every `v ∈ H¹_σ(E)` (`TauCeti.SolenoidalW1p.gradientForm_eq_neg_inner_of_mem_graph`). Such a field
has a Hessian `V ∈ L²` whose trace is `L`
(`TauCeti.HasWeakFDerivOn.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp`).

In dimension three the convective term `(u · ∇) u` of a strong solution then lies in `L²` with
`‖(u · ∇) u‖₂² ≤ 9 c³ ‖Du‖₂³ ‖Δu‖₂` (`TauCeti.eLpNorm_apply_le_of_finrank_eq_three`), so in
`L²(a, b; L²)`. Its Leray projection is measurable in time because the Gelfand embedding of
`L²_σ(E)` into the dual of `H¹_σ(E)` is a measurable embedding, and its image there is the
convective form `B(u, u)`. So `u` solves the linear Stokes system with the force `-ℙ (u · ∇) u`,
and maximal regularity (`TauCeti.IsLinearStokesSolution.exists_memLp_hasWeakLineDerivOn`) gives the
second energy identity `ν ‖∇u(t)‖₂² - ν ‖∇u(s)‖₂² = 2 ∫ₛᵗ ⟪ℙf - ∂ₜu, ∂ₜu⟫` with
`∂ₜu = νΔu + ℙf`, which is the `H¹` energy identity. The convective term against the Laplacian is
absorbed into the dissipation by `TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_three`.

In dimension two the same argument applies, with `‖(u · ∇) u‖₂² ≤ 4 ‖u‖₂ ‖Du‖₂² ‖Δu‖₂` from
Ladyzhenskaya's inequality (`TauCeti.eLpNorm_apply_sq_le_of_finrank_eq_two`), and the convective
term against the Laplacian vanishes
(`TauCeti.IsSolenoidalOn.integral_inner_apply_sum_apply_apply_eq_zero_of_finrank_eq_two`).

## Main declarations

* `TauCeti.SolenoidalW1p.memLp_apply_and_sq_le_of_mem_graph`: in dimension three, the convective
  term of a field of `H¹_σ(E)` with Laplacian `L ∈ L²` lies in `L²`, with
  `‖(u · ∇) u‖₂² ≤ 9 c³ ‖Du‖₂³ ‖L‖₂`.
* `TauCeti.SolenoidalW1p.two_mul_integral_inner_le_of_mem_graph`: in dimension three,
  `2 ∫ ⟪(u · ∇) u, Δu⟫ ≤ ν ‖Δu‖₂² + 162 c⁶ ν⁻³ ‖Du‖₂⁶`.
* `TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_eq`: the
  `H¹` energy identity of strong solutions in dimension three.
* `TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_le`: in
  dimension three, the differential inequality `d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ 162 c⁶ ν⁻³ ‖∇u‖₂⁶`,
  integrated.
* `TauCeti.SolenoidalW1p.memLp_apply_and_sq_le_of_mem_graph_of_finrank_eq_two`: in dimension two,
  `‖(u · ∇) u‖₂² ≤ 4 ‖u‖₂ ‖Du‖₂² ‖L‖₂`.
* `TauCeti.SolenoidalW1p.integral_inner_eq_zero_of_mem_graph_of_finrank_eq_two`: in dimension two,
  `∫ ⟪(u · ∇) u, Δu⟫ = 0`.
* `exists_continuousOn_and_gradientForm_add_integral_eq_of_finrank_eq_two`, in the namespace
  `TauCeti.IsNavierStokesStrongSolution`: the `H¹` energy identity of strong solutions in the
  plane.
* `TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_le_of_finrank_eq_two`:
  the decay `‖∇u(t)‖₂² ≤ ‖u(a)‖₂² / (2ν (t - a))` in the plane.

## References

* W. S. Ozanski, B. C. Pooley, *Leray's fundamental work on the Navier–Stokes equations: a modern
  review of "Sur le mouvement d'un liquide visqueux emplissant l'espace"*, arXiv:1708.09787,
  Section 3 (strong solutions and the differential inequality for `‖∇u‖₂²`).
* J. C. Robinson, J. L. Rodrigo, W. Sadowski, *The Three-Dimensional Navier–Stokes Equations*,
  Cambridge University Press, 2016, Chapter 6.
* J. Bedrossian, V. Vicol, *The Mathematical Analysis of the Incompressible Euler and Navier–Stokes
  Equations*, American Mathematical Society, 2022, Section 4.1 (the vorticity energy identity and
  the decay of `‖∇u‖₂` in two dimensions).
-/

public section

noncomputable section

namespace TauCeti

open MeasureTheory Module Set Filter Topology TopologicalSpace SolenoidalW1p ContinuousLinearMap
open scoped ENNReal NNReal InnerProductSpace Interval

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-! ### Fields with a Laplacian in `L²` -/

namespace SolenoidalW1p

variable {u : SolenoidalW1p E 2 (volume : Measure E)} {L : Lp E 2 (volume : Measure E)}

/-- A field of `H¹_σ(E)` with Laplacian `L ∈ L²` has a Hessian `V ∈ L²` whose trace in the standard
orthonormal basis is `L`
(`TauCeti.HasWeakFDerivOn.exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp`). -/
private theorem exists_hessian_of_mem_graph
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) :
    ∃ V : E → E →L[ℝ] E →L[ℝ] E, MemLp V 2 volume ∧
      HasWeakFDerivOn volume ⊤ (weakFDerivL E 2 volume u) V ∧
      (fun x ↦ ∑ i, V x (stdOrthonormalBasis ℝ E i) (stdOrthonormalBasis ℝ E i)) =ᵐ[volume] L := by
  obtain ⟨V, hV, hV₂, htr⟩ :=
    (hasWeakFDerivOn u).exists_hasWeakFDerivOn_of_mem_graph_weakLaplacianLp (ae_eq_refl _) hL
  exact ⟨V, hV₂, hV, htr (stdOrthonormalBasis ℝ E)⟩

/-- **The convective term of a field with a Laplacian in `L²`**, in dimension three. If
`u ∈ H¹_σ(E)` has weak Laplacian `L ∈ L²`, then `(u · ∇) u ∈ L²` with
`‖(u · ∇) u‖₂² ≤ 9 c³ ‖Du‖₂³ ‖L‖₂`, where `c = TauCeti.sobolevConst 3 2` and `‖Du‖₂` is the norm
of `TauCeti.SolenoidalW1p.weakFDerivL` in `L²`, with pointwise operator norms; it is at most
`√(gradientForm u u)` (`TauCeti.SolenoidalW1p.norm_weakFDerivL_sq_le_gradientForm`). -/
theorem memLp_apply_and_sq_le_of_mem_graph (hE : finrank ℝ E = 3)
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) :
    MemLp (fun x ↦ weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x)) 2 volume ∧
      (eLpNorm (fun x ↦ weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x)) 2
        volume).toReal ^ 2 ≤
        9 * (sobolevConst 3 2 : ℝ) ^ 3 * ‖weakFDerivL E 2 volume u‖ ^ 3 * ‖L‖ := by
  obtain ⟨V, hV₂, hV, hΔ⟩ := exists_hessian_of_mem_graph hL
  set U := weakFDerivL E 2 volume u
  set w := (toLpL E 2 volume u : Lp E 2 (volume : Measure E))
  have hB := eLpNorm_apply_le_of_finrank_eq_three hE (hasWeakFDerivOn u) (Lp.memLp w)
    (Lp.memLp U) hV (Lp.memLp U) hV₂
  -- The Hessian is controlled by the Laplacian.
  have hVL := (hasWeakFDerivOn u).eLpNorm_le_eLpNorm_sum_apply_apply hV (Lp.memLp U) hV₂
    (stdOrthonormalBasis ℝ E)
  rw [eLpNorm_congr_ae hΔ] at hVL
  have hfin : 3 * (sobolevConst 3 2 : ℝ≥0∞) ^ (3 / 2 : ℝ) * eLpNorm U 2 volume *
      eLpNorm U 2 volume ^ (1 / 2 : ℝ) * eLpNorm V 2 volume ^ (1 / 2 : ℝ) ≠ ∞ := by
    have := (Lp.memLp U).eLpNorm_ne_top
    have := hV₂.eLpNorm_ne_top
    finiteness
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2 (hB.trans_lt hfin.lt_top), ?_⟩
  have hN := ENNReal.toReal_mono hfin hB
  simp only [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ENNReal.coe_toReal,
    ENNReal.toReal_ofNat] at hN
  have hc := ENNReal.toReal_mono (Lp.memLp L).eLpNorm_ne_top hVL
  rw [← Lp.norm_def] at hc
  rw [← Lp.norm_def] at hN
  have hK : 0 ≤ (sobolevConst 3 2 : ℝ) := NNReal.coe_nonneg _
  have hV0 : 0 ≤ (eLpNorm V 2 volume).toReal := ENNReal.toReal_nonneg
  have hk : ((sobolevConst 3 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 = (sobolevConst 3 2 : ℝ) ^ 3 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hK]
    norm_num
  have hs : (‖U‖ ^ (1 / 2 : ℝ)) ^ 2 = ‖U‖ := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt (norm_nonneg _)]
  have hq : ((eLpNorm V 2 volume).toReal ^ (1 / 2 : ℝ)) ^ 2 = (eLpNorm V 2 volume).toReal := by
    rw [← Real.sqrt_eq_rpow, Real.sq_sqrt hV0]
  calc (eLpNorm (fun x ↦ U x (w x)) 2 volume).toReal ^ 2
      ≤ (3 * (sobolevConst 3 2 : ℝ) ^ (3 / 2 : ℝ) * ‖U‖ * ‖U‖ ^ (1 / 2 : ℝ) *
          (eLpNorm V 2 volume).toReal ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ ENNReal.toReal_nonneg hN 2
    _ = 9 * ((sobolevConst 3 2 : ℝ) ^ (3 / 2 : ℝ)) ^ 2 * ‖U‖ ^ 2 * (‖U‖ ^ (1 / 2 : ℝ)) ^ 2 *
          ((eLpNorm V 2 volume).toReal ^ (1 / 2 : ℝ)) ^ 2 := by ring
    _ = 9 * (sobolevConst 3 2 : ℝ) ^ 3 * ‖U‖ ^ 3 * (eLpNorm V 2 volume).toReal := by
        rw [hk, hs, hq]
        ring
    _ ≤ 9 * (sobolevConst 3 2 : ℝ) ^ 3 * ‖U‖ ^ 3 * ‖L‖ := by gcongr

/-- **The convective term against the Laplacian**, in dimension three. If `u ∈ H¹_σ(E)` has weak
Laplacian `L ∈ L²`, then for every `ν > 0`

`2 ∫ ⟪(u · ∇) u, L⟫ ≤ ν ‖L‖₂² + 162 c⁶ ν⁻³ ‖Du‖₂⁶`,

where `c = TauCeti.sobolevConst 3 2` and `‖Du‖₂` is the norm of
`TauCeti.SolenoidalW1p.weakFDerivL` in `L²`, with pointwise operator norms; it is at most
`√(gradientForm u u)` (`TauCeti.SolenoidalW1p.norm_weakFDerivL_sq_le_gradientForm`)
(`TauCeti.two_mul_abs_integral_inner_apply_le_of_finrank_eq_three` with the Hessian of `u`). -/
theorem two_mul_integral_inner_le_of_mem_graph (hE : finrank ℝ E = 3)
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) {ν : ℝ} (hν : 0 < ν) :
    2 * ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x), L x⟫_ℝ ≤
      ν * ‖L‖ ^ 2 + 162 * (sobolevConst 3 2 : ℝ) ^ 6 / ν ^ 3 * ‖weakFDerivL E 2 volume u‖ ^ 6 := by
  obtain ⟨V, hV₂, hV, hΔ⟩ := exists_hessian_of_mem_graph hL
  set b := stdOrthonormalBasis ℝ E
  have key := two_mul_abs_integral_inner_apply_le_of_finrank_eq_three hE hν (hasWeakFDerivOn u)
    hV (Lp.memLp _) (Lp.memLp _) hV₂ b
  rw [eLpNorm_congr_ae hΔ, ← Lp.norm_def, ← Lp.norm_def] at key
  have hI : ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x), L x⟫_ℝ =
      ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x),
        ∑ i, V x (b i) (b i)⟫_ℝ :=
    integral_congr_ae (by filter_upwards [hΔ] with x hx; rw [← hx])
  rw [hI]
  exact (mul_le_mul_of_nonneg_left (le_abs_self _) zero_le_two).trans key

/-- **The convective term of a field with a Laplacian in `L²`**, in dimension two. If
`u ∈ H¹_σ(E)` has weak Laplacian `L ∈ L²`, then `(u · ∇) u ∈ L²` with
`‖(u · ∇) u‖₂² ≤ 4 ‖u‖₂ ‖Du‖₂² ‖L‖₂`, where `‖Du‖₂` is the norm of
`TauCeti.SolenoidalW1p.weakFDerivL` in `L²`, with pointwise operator norms; it is at most
`√(gradientForm u u)` (`TauCeti.SolenoidalW1p.norm_weakFDerivL_sq_le_gradientForm`). -/
theorem memLp_apply_and_sq_le_of_mem_graph_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) :
    MemLp (fun x ↦ weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x)) 2 volume ∧
      (eLpNorm (fun x ↦ weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x)) 2
        volume).toReal ^ 2 ≤
        4 * ‖(toLpL E 2 volume u : Lp E 2 (volume : Measure E))‖ *
          ‖weakFDerivL E 2 volume u‖ ^ 2 * ‖L‖ := by
  obtain ⟨V, hV₂, hV, hΔ⟩ := exists_hessian_of_mem_graph hL
  set U := weakFDerivL E 2 volume u
  set w := (toLpL E 2 volume u : Lp E 2 (volume : Measure E))
  -- `‖(u · ∇) u‖₂² ≤ 4 ‖u‖₄² ‖Du‖₂ ‖V‖₂`, with Ladyzhenskaya's `‖u‖₄² ≤ ‖u‖₂ ‖Du‖₂` and
  -- `‖V‖₂ ≤ ‖L‖₂`.
  have hB := eLpNorm_apply_sq_le_of_finrank_eq_two hE hV (Lp.memLp U) hV₂
    (Lp.memLp w).aestronglyMeasurable
  have h4 := (hasWeakFDerivOn u).eLpNorm_four_sq_le_of_finrank_eq_two hE (Lp.memLp w) (Lp.memLp U)
  have hVL := (hasWeakFDerivOn u).eLpNorm_le_eLpNorm_sum_apply_apply hV (Lp.memLp U) hV₂
    (stdOrthonormalBasis ℝ E)
  rw [eLpNorm_congr_ae hΔ] at hVL
  have hle : eLpNorm (fun x ↦ U x (w x)) 2 volume ^ 2 ≤
      4 * eLpNorm w 2 volume * eLpNorm U 2 volume ^ 2 * eLpNorm L 2 volume := by
    refine hB.trans ?_
    calc 4 * eLpNorm w 4 volume ^ 2 * (eLpNorm U 2 volume * eLpNorm V 2 volume)
        ≤ 4 * (eLpNorm w 2 volume * eLpNorm U 2 volume) *
            (eLpNorm U 2 volume * eLpNorm L 2 volume) := by gcongr
      _ = _ := by ring
  have hfin : 4 * eLpNorm w 2 volume * eLpNorm U 2 volume ^ 2 * eLpNorm L 2 volume ≠ ∞ := by
    have := (Lp.memLp w).eLpNorm_ne_top
    have := (Lp.memLp U).eLpNorm_ne_top
    have := (Lp.memLp L).eLpNorm_ne_top
    finiteness
  refine ⟨(memLp_iff_eLpNorm_of_ne_zero (by norm_num)).2
    ((ENNReal.pow_lt_top_iff.1 (hle.trans_lt hfin.lt_top)).resolve_right two_ne_zero), ?_⟩
  have hN := ENNReal.toReal_mono hfin hle
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofNat, ← Lp.norm_def]
    using hN

/-- **The convective term is orthogonal to the Laplacian**, in dimension two. If `u ∈ H¹_σ(E)` has
weak Laplacian `L ∈ L²`, then `∫ ⟪(u · ∇) u, L⟫ = 0`
(`TauCeti.IsSolenoidalOn.integral_inner_apply_sum_apply_apply_eq_zero_of_finrank_eq_two` with the
Hessian of `u`). -/
theorem integral_inner_eq_zero_of_mem_graph_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) :
    ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 volume) x), L x⟫_ℝ = 0 := by
  obtain ⟨V, hV₂, hV, hΔ⟩ := exists_hessian_of_mem_graph hL
  have hdiv : IsSolenoidalOn volume ⊤ (toLpL E 2 volume u : Lp E 2 (volume : Measure E)) := by
    rw [coe_toLpL_apply, WeakDerivStep.coeFn_topBaseL, ContinuousLinearMap.id_apply]
    exact isSolenoidalOn u
  rw [← hdiv.integral_inner_apply_sum_apply_apply_eq_zero_of_finrank_eq_two hE
    (hasWeakFDerivOn u) hV (Lp.memLp _) (Lp.memLp _) hV₂ (stdOrthonormalBasis ℝ E)]
  exact integral_congr_ae (by filter_upwards [hΔ] with x hx; rw [hx])

/-- If `Δu = L ∈ L²` and `c` represents `(u · ∇) u`, then `∫ ⟪(u · ∇) u, L⟫ = -⟪L, ℙ(-c)⟫`. -/
private theorem integral_inner_eq_neg_inner_lerayProjection
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) {c : Lp E 2 (volume : Measure E)}
    (hc : c =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume u x
      ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)) :
    ∫ x, ⟪weakFDerivL E 2 volume u x ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x),
      L x⟫_ℝ = -⟪L, lerayProjection volume (-c)⟫_ℝ := by
  have hLs := mem_solenoidalLp_of_mem_graph ENNReal.ofNat_ne_top hL
  rw [← inner_lerayProjection_left_eq_right, lerayProjection_eq_self_iff.2 hLs, inner_neg_right,
    neg_neg, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hc] with x hx
  rw [hx, real_inner_comm]

/-- If `c` represents `(u · ∇) u`, the image of `ℙ(-c)` in the dual of `H¹_σ(E)` is `-B(u, u)`. -/
private theorem gelfandDual_solenoidalProjection_neg_eq (hd : finrank ℝ E ∈ Icc 2 4)
    {c : Lp E 2 (volume : Measure E)}
    (hc : c =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume u x
      ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x)) :
    (toLpL E 2 (volume : Measure E)).gelfandDual (solenoidalProjection volume (-c)) =
      -convectiveFormL hd u u := by
  ext v'
  rw [gelfandDual_toLpL_solenoidalProjection_apply, inner_neg_left, L2.inner_def, neg_apply,
    convectiveFormL_apply_apply_apply]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hc] with x hx
  rw [hx]

/-- If `Δu = L ∈ L²`, `c` represents `(u · ∇) u`, and `d ∈ L²_σ` satisfies
`ν ∫ ⟪∇u, ∇v⟫ = ⟪ℙ(ℙ(-c)) - d, v⟫` for every `v ∈ H¹_σ`, then `d = ℙ(-c) + ν L`, so
`⟪ℙ(ℙ(-c)) - d, d⟫ = ν ∫ ⟪(u · ∇) u, L⟫ - ν² ‖L‖₂²`. -/
private theorem inner_sub_eq_of_forall_gradientForm_eq {ν : ℝ}
    (hL : ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)), L) ∈
      (weakLaplacianLp E E 2).graph) {c : Lp E 2 (volume : Measure E)}
    (hc : c =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume u x
      ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x))
    {d : (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hD : ∀ v' : SolenoidalW1p E 2 (volume : Measure E), ν * gradientForm volume u v' =
      ⟪solenoidalProjection volume
        ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) - d,
          toLpL E 2 volume v'⟫_ℝ) :
    ⟪solenoidalProjection volume
        ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) - d, d⟫_ℝ =
      ν * (∫ x, ⟪weakFDerivL E 2 volume u x
        ((toLpL E 2 volume u : Lp E 2 (volume : Measure E)) x), L x⟫_ℝ) - ν ^ 2 * ‖L‖ ^ 2 := by
  have hLs := mem_solenoidalLp_of_mem_graph ENNReal.ofNat_ne_top hL
  set D : (solenoidalLp E 2 (volume : Measure E)).toSubmodule := solenoidalProjection volume
    ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) - d with hDdef
  -- `D + ν L` is orthogonal to the dense subspace `H¹_σ` of `L²_σ`, so `D = -ν L`.
  set Y : Lp E 2 (volume : Measure E) := (D : Lp E 2 (volume : Measure E)) + ν • L with hYdef
  have hY : Y ∈ (solenoidalLp E 2 (volume : Measure E)).toSubmodule :=
    add_mem D.property (Submodule.smul_mem _ ν hLs)
  have hY0 (v' : SolenoidalW1p E 2 (volume : Measure E)) :
      ⟪Y, (toLpL E 2 volume v' : Lp E 2 (volume : Measure E))⟫_ℝ = 0 := by
    have h₁' : ν * gradientForm volume u v' =
        ⟪(D : Lp E 2 (volume : Measure E)),
          (toLpL E 2 volume v' : Lp E 2 (volume : Measure E))⟫_ℝ := by
      rw [← Submodule.coe_inner]
      exact hD v'
    rw [hYdef, inner_add_left, ← h₁', real_inner_smul_left,
      gradientForm_eq_neg_inner_of_mem_graph hL v']
    ring
  have hfun : (fun y : (solenoidalLp E 2 (volume : Measure E)).toSubmodule ↦
      ⟪Y, (y : Lp E 2 (volume : Measure E))⟫_ℝ) = fun _ ↦ (0 : ℝ) :=
    (denseRange_toLpL (E := E) (μ := (volume : Measure E)) (p := 2)
      ENNReal.ofNat_ne_top).equalizer (continuous_const.inner continuous_subtypeVal)
      continuous_const (funext hY0)
  have hX : (D : Lp E 2 (volume : Measure E)) = -(ν • L) :=
    eq_neg_of_add_eq_zero_left (inner_self_eq_zero.1 (congr_fun hfun ⟨Y, hY⟩))
  have hP : ((solenoidalProjection volume
      ((solenoidalProjection volume (-c) : Lp E 2 (volume : Measure E))) :
        (solenoidalLp E 2 (volume : Measure E)).toSubmodule) : Lp E 2 (volume : Measure E)) =
      lerayProjection volume (-c) := by
    rw [coe_solenoidalProjection,
      lerayProjection_eq_self_iff.2 (solenoidalProjection volume (-c)).property,
      coe_solenoidalProjection]
  have hdt : (d : Lp E 2 (volume : Measure E)) = lerayProjection volume (-c) + ν • L := by
    rw [hDdef, Submodule.coe_sub, hP] at hX
    rw [← sub_neg_eq_add, ← hX, sub_sub_cancel]
  rw [Submodule.coe_inner, hX, hdt, inner_neg_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq,
    neg_eq_iff_eq_neg.1 (integral_inner_eq_neg_inner_lerayProjection hL hc).symm]
  ring

end SolenoidalW1p

/-! ### Measurability in time -/

/-- A function of time with values in `L²_σ(E)` is almost everywhere strongly measurable if its
image in the dual of `H¹_σ(E)` is: the Gelfand embedding is continuous and injective, so it is a
measurable embedding of the Polish space `L²_σ(E)`. -/
private theorem aestronglyMeasurable_of_gelfandDual {μ : Measure ℝ}
    {g : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule}
    (hg : AEStronglyMeasurable (fun t ↦ (toLpL E 2 (volume : Measure E)).gelfandDual (g t)) μ) :
    AEStronglyMeasurable g μ := by
  have : SeparableSpace (solenoidalLp E 2 (volume : Measure E)).toSubmodule :=
    (denseRange_toLpL (p := 2) ENNReal.ofNat_ne_top).separableSpace (toLpL E 2 volume).continuous
  let : MeasurableSpace (solenoidalLp E 2 (volume : Measure E)).toSubmodule := borel _
  have : BorelSpace (solenoidalLp E 2 (volume : Measure E)).toSubmodule := ⟨rfl⟩
  let : MeasurableSpace (StrongDual ℝ (SolenoidalW1p E 2 (volume : Measure E))) := borel _
  have : BorelSpace (StrongDual ℝ (SolenoidalW1p E 2 (volume : Measure E))) := ⟨rfl⟩
  have hι : MeasurableEmbedding (toLpL E 2 (volume : Measure E)).gelfandDual :=
    (toLpL E 2 (volume : Measure E)).gelfandDual.continuous.measurableEmbedding
      gelfandDual_toLpL_injective
  exact (hι.aemeasurable_comp_iff.1 hg.aemeasurable).aestronglyMeasurable

/-! ### The `H¹` energy identity -/

namespace IsNavierStokesStrongSolution

variable {ν a b : ℝ} {v₀ : SolenoidalW1p E 2 (volume : Measure E)}
  {u : ℝ → SolenoidalW1p E 2 (volume : Measure E)} {L : ℝ → Lp E 2 (volume : Measure E)}

/-- If the convective term `(u · ∇) u` lies in `L²` with `‖(u · ∇) u‖₂² ≤ C ‖L‖₂` at almost every
time, it is represented by a path `c` in `L²`. -/
private theorem exists_convective_and_norm_sq_le {C : ℝ}
    (hC : ∀ᵐ t ∂volume.restrict (Ioo a b), MemLp (fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) 2 volume ∧
      (eLpNorm (fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) 2 volume).toReal ^ 2 ≤
        C * ‖L t‖) :
    ∃ c : ℝ → Lp E 2 (volume : Measure E), ∀ᵐ t ∂volume.restrict (Ioo a b),
      (c t =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) ∧ ‖c t‖ ^ 2 ≤ C * ‖L t‖ := by
  classical
  refine ⟨fun t ↦ if hm : MemLp (fun x ↦ weakFDerivL E 2 volume (u t) x
    ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) 2 volume then hm.toLp _ else 0,
    ?_⟩
  filter_upwards [hC] with t ⟨hm, hle⟩
  simp only [dite_eq_left hm]
  exact ⟨hm.coeFn_toLp, by rwa [Lp.norm_def, eLpNorm_congr_ae hm.coeFn_toLp]⟩

/-- With the force `ℙ f`, `f = -(u · ∇) u ∈ L²(a, b; L²)`, a strong solution solves the linear
Stokes system. -/
private theorem memLp_and_isLinearStokesSolution (hd : finrank ℝ E ∈ Icc 2 4)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL2 : MemLp L 2 (volume.restrict (Ioo a b))) {c : ℝ → Lp E 2 (volume : Measure E)} {C : ℝ}
    (hc : ∀ᵐ t ∂volume.restrict (Ioo a b), (c t =ᵐ[volume] fun x ↦ weakFDerivL E 2 volume (u t) x
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) ∧ ‖c t‖ ^ 2 ≤ C * ‖L t‖) :
    MemLp (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))) 2
        (volume.restrict (Ioo a b)) ∧
      IsLinearStokesSolution ν
        (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))) 0 a b u := by
  have : IsFiniteMeasure (volume.restrict (Ioo a b)) :=
    isFiniteMeasure_restrict.2 measure_Ioo_lt_top.ne
  -- The image of `ℙ f` in the dual of `H¹_σ` is `-B(u, u)`, which is measurable in time.
  have hgd : ∀ᵐ t ∂volume.restrict (Ioo a b),
      (toLpL E 2 (volume : Measure E)).gelfandDual (solenoidalProjection volume (-c t)) =
        -convectiveFormL hd (u t) (u t) :=
    hc.mono fun t ht ↦ SolenoidalW1p.gelfandDual_solenoidalProjection_neg_eq hd ht.1
  have hgm : AEStronglyMeasurable (fun t ↦ solenoidalProjection volume (-c t))
      (volume.restrict (Ioo a b)) :=
    aestronglyMeasurable_of_gelfandDual
      ((h.toIsNavierStokesWeakSolution.memLp_convectiveFormL hd).aestronglyMeasurable.neg.congr
        (hgd.mono fun t ht ↦ ht.symm))
  have hfm : AEStronglyMeasurable
      (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E)))
      (volume.restrict (Ioo a b)) :=
    continuous_subtypeVal.comp_aestronglyMeasurable hgm
  have hf : MemLp (fun t ↦ (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E)))
      2 (volume.restrict (Ioo a b)) := by
    refine (memLp_two_iff_integrable_sq_norm hfm).2 (((hL2.integrable one_le_two).norm.const_mul
      C).mono' (hfm.norm.pow 2) ?_)
    filter_upwards [hc] with t ht
    rw [Real.norm_of_nonneg (by positivity)]
    refine le_trans ?_ ht.2
    gcongr
    rw [coe_solenoidalProjection, ← norm_neg (c t)]
    exact norm_lerayProjection_apply_le _
  refine ⟨hf, h.memLp, fun v' ↦ ?_⟩
  refine (((h.toIsNavierStokesWeakSolution.hasWeakLineDerivOn_gelfandDual hd
    integrableOn_zero).clm_comp (apply ℝ ℝ v')).congr_ae
    (.of_forall fun t ↦ ?_)).congr_ae_deriv ?_
  · simp only [apply_apply, gelfandDual_apply, Submodule.coe_inner]
  filter_upwards [hgd] with t ht
  have key := congr($ht v')
  simp only [gelfandDual_apply, Submodule.coe_inner, neg_apply] at key
  simp only [apply_apply, add_apply, sub_apply, neg_apply, smul_apply, smul_eq_mul,
    Pi.zero_apply, map_zero, zero_apply]
  linarith

/-- The `H¹` energy identity, with the integrability of its terms, for a strong solution in a
dimension `d ∈ {2, 3, 4}` whose convective term satisfies `‖(u · ∇) u‖₂² ≤ C ‖L‖₂` at almost
every time, given its continuous representative `w` in `L²_σ`. -/
private theorem exists_continuousOn_and_integrableOn_and_eq (hd : finrank ℝ E ∈ Icc 2 4)
    (hν : 0 < ν) (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) {C : ℝ}
    (hC : ∀ᵐ t ∂volume.restrict (Ioo a b), MemLp (fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) 2 volume ∧
      (eLpNorm (fun x ↦ weakFDerivL E 2 volume (u t) x
        ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x)) 2 volume).toReal ^ 2 ≤
        C * ‖L t‖)
    {w : ℝ → (solenoidalLp E 2 (volume : Measure E)).toSubmodule} (hw : ContinuousOn w (Icc a b))
    (huw : (fun t ↦ toLpL E 2 volume (u t)) =ᵐ[volume.restrict (Ioo a b)] w)
    (hw₀ : w a = toLpL E 2 volume v₀) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧ IntegrableOn (fun r ↦ ‖L r‖ ^ 2) (Ioo a b) ∧
      IntegrableOn (fun r ↦ ∫ x, ⟪weakFDerivL E 2 volume (u r) x
        ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ) (Ioo a b) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        gradientForm volume (v t) (v t) + 2 * ν * ∫ r in s..t, ‖L r‖ ^ 2 =
          gradientForm volume (v s) (v s) + 2 * ∫ r in s..t, ∫ x, ⟪weakFDerivL E 2 volume (u r) x
            ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ := by
  -- `L` lies in `L²(a, b; L²)`.
  have hL2 : MemLp L 2 (volume.restrict (Ioo a b)) := by
    obtain ⟨L', hL'2, hL'⟩ := h.exists_memLp_laplacian
    refine hL'2.ae_eq ?_
    filter_upwards [hL, hL'] with t h₁ h₂
    exact (weakLaplacianLp E E 2).mem_graph_snd_inj h₂ h₁ rfl
  have hLsq : IntegrableOn (fun t ↦ ‖L t‖ ^ 2) (Ioo a b) :=
    (memLp_two_iff_integrable_sq_norm hL2.aestronglyMeasurable).1 hL2
  -- `u` solves the linear Stokes system with the force `ℙ(-(u · ∇) u)`; maximal regularity.
  obtain ⟨c, hc⟩ := exists_convective_and_norm_sq_le hC
  obtain ⟨hf, hS⟩ := memLp_and_isLinearStokesSolution hd h hL2 hc
  obtain ⟨d, v, -, -, heq, hv, huv, hva, hid, -⟩ :=
    hS.exists_memLp_hasWeakLineDerivOn hν hf hw huw hw₀
  have hint : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ⟪solenoidalProjection volume
          ((solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))) - d t, d t⟫_ℝ =
        ν * (∫ x, ⟪weakFDerivL E 2 volume (u t) x
          ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x), L t x⟫_ℝ) -
          ν ^ 2 * ‖L t‖ ^ 2 := by
    filter_upwards [heq, hL, hc] with t h₁ h₂ h₃
    exact SolenoidalW1p.inner_sub_eq_of_forall_gradientForm_eq h₂ h₃.1 h₁
  -- `∫ ⟪(u · ∇) u, L⟫ = -⟪L, ℙ f⟫` at almost every time, so it is integrable in time.
  have hIf : ∀ᵐ t ∂volume.restrict (Ioo a b), ∫ x, ⟪weakFDerivL E 2 volume (u t) x
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)) x), L t x⟫_ℝ =
      -⟪L t, (solenoidalProjection volume (-c t) : Lp E 2 (volume : Measure E))⟫_ℝ := by
    filter_upwards [hL, hc] with t h₂ h₃
    rw [coe_solenoidalProjection]
    exact SolenoidalW1p.integral_inner_eq_neg_inner_lerayProjection h₂ h₃.1
  have hcI : IntegrableOn (fun r ↦ ∫ x, ⟪weakFDerivL E 2 volume (u r) x
      ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ) (Ioo a b) :=
    (L2.integrable_inner (𝕜 := ℝ) (hL2.toLp _) (hf.toLp _)).neg.congr (by
      filter_upwards [hL2.coeFn_toLp, hf.coeFn_toLp, hIf] with t h₁ h₂ h₃
      exact (congrArg (fun z ↦ -z) (congrArg₂ (fun x y ↦ ⟪x, y⟫_ℝ) h₁ h₂)).trans h₃.symm)
  refine ⟨v, hv, huv, hva, hLsq, hcI, fun s hs t ht ↦ ?_⟩
  have h1 := hid s hs t ht
  rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_uIoc_of_ae_restrict_Ioo hs ht hint),
    intervalIntegral.integral_sub
      ((hcI.intervalIntegrable_of_mem_Icc hs ht).const_mul ν)
      ((hLsq.intervalIntegrable_of_mem_Icc hs ht).const_mul (ν ^ 2)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h1
  refine mul_left_cancel₀ hν.ne' ?_
  linear_combination h1

/-- The hypotheses of the `H¹` energy identity in dimension three. -/
private theorem exists_continuousOn_and_integrableOn_and_eq_of_finrank_eq_three
    (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧ IntegrableOn (fun r ↦ ‖L r‖ ^ 2) (Ioo a b) ∧
      IntegrableOn (fun r ↦ ∫ x, ⟪weakFDerivL E 2 volume (u r) x
        ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ) (Ioo a b) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        gradientForm volume (v t) (v t) + 2 * ν * ∫ r in s..t, ‖L r‖ ^ 2 =
          gradientForm volume (v s) (v s) + 2 * ∫ r in s..t, ∫ x, ⟪weakFDerivL E 2 volume (u r) x
            ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ := by
  have hd : finrank ℝ E ∈ Icc 2 4 := by rw [hE]; norm_num
  -- The continuous representative in `L²_σ`, which starts at `v₀`.
  obtain ⟨W, hW, hWu⟩ := h.exists_memLp_four_six hE
  have hW' : MemLp W ((4 : ℝ≥0) : ℝ≥0∞) (volume.restrict (Ioo a b)) := by simpa using hW
  obtain ⟨w, hw, huw, hw₀⟩ := h.toIsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_memLp
    hd integrableOn_zero (by rw [hE]; norm_num) (by rw [hE]; norm_num) hW' hWu
  -- `‖(u · ∇) u‖₂² ≤ 9 c³ M³ ‖L‖₂`, with `M` a bound for `‖Du‖₂`.
  refine exists_continuousOn_and_integrableOn_and_eq hd hν h hL
    (C := 9 * (sobolevConst 3 2 : ℝ) ^ 3 *
      lpNorm (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo a b)) ^ 3)
    ?_ hw huw hw₀
  filter_upwards [hL, ae_le_lpNorm_exponent_top h.memLp_weakFDerivL_top] with t ht htM
  obtain ⟨hm, hle⟩ := SolenoidalW1p.memLp_apply_and_sq_le_of_mem_graph hE ht
  exact ⟨hm, hle.trans (by gcongr)⟩

/-- **The `H¹` energy identity of strong solutions.** Let `E` have dimension three, `ν > 0`, and
let `u` be a strong solution of the Navier–Stokes equations on `(a, b)` with no force and initial
value `v₀ ∈ H¹_σ(E)`, with weak Laplacian `L` at almost every time. Then `u` agrees almost
everywhere on `(a, b)` with a path `v` continuous on `[a, b]` with values in `H¹_σ(E)`, `v a = v₀`,
and for all `s, t ∈ [a, b]`

`‖∇v(t)‖₂² + 2ν ∫ₛᵗ ‖L‖₂² = ‖∇v(s)‖₂² + 2 ∫ₛᵗ ∫ ⟪(u · ∇) u, L⟫`,

where `‖∇v‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. -/
theorem exists_continuousOn_and_gradientForm_add_integral_eq (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        gradientForm volume (v t) (v t) + 2 * ν * ∫ r in s..t, ‖L r‖ ^ 2 =
          gradientForm volume (v s) (v s) + 2 * ∫ r in s..t, ∫ x, ⟪weakFDerivL E 2 volume (u r) x
            ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ := by
  obtain ⟨v, hv, huv, hva, -, -, hid⟩ :=
    exists_continuousOn_and_integrableOn_and_eq_of_finrank_eq_three hE hν h hL
  exact ⟨v, hv, huv, hva, hid⟩

/-- **The differential inequality for the enstrophy.** Let `E` have dimension three, `ν > 0`, and
let `u` be a strong solution of the Navier–Stokes equations on `(a, b)` with no force and initial
value `v₀ ∈ H¹_σ(E)`, with weak Laplacian `L` at almost every time. Then `u` agrees almost
everywhere on `(a, b)` with a path `v` continuous on `[a, b]` with values in `H¹_σ(E)`, `v a = v₀`,
and the enstrophy `y = ‖∇v‖₂²` satisfies, for `a ≤ s ≤ t ≤ b`,

`y(t) + ν ∫ₛᵗ ‖L‖₂² ≤ y(s) + 162 c⁶ ν⁻³ ∫ₛᵗ y³`,

the integrated form of `d/dt ‖∇u‖₂² + ν ‖Δu‖₂² ≤ C ν⁻³ ‖∇u‖₂⁶`, with the absolute constant
`C = 162 c⁶`, `c = TauCeti.sobolevConst 3 2`. -/
theorem exists_continuousOn_and_gradientForm_add_integral_le (hE : finrank ℝ E = 3) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        gradientForm volume (v t) (v t) + ν * ∫ r in s..t, ‖L r‖ ^ 2 ≤
          gradientForm volume (v s) (v s) + 162 * (sobolevConst 3 2 : ℝ) ^ 6 / ν ^ 3 *
            ∫ r in s..t, gradientForm volume (v r) (v r) ^ 3 := by
  obtain ⟨v, hv, huv, hva, hLsq, hcI, hid⟩ :=
    exists_continuousOn_and_integrableOn_and_eq_of_finrank_eq_three hE hν h hL
  refine ⟨v, hv, huv, hva, fun s hs t ht ↦ ?_⟩
  have hts : t ∈ Icc a b := ⟨hs.1.trans ht.1, ht.2⟩
  have h1 := hid s hs t hts
  -- The enstrophy is continuous on `[a, b]`.
  have hy : ContinuousOn (fun r ↦ gradientForm volume (v r) (v r) ^ 3) (Icc a b) :=
    ((gradientForm (volume : Measure E)).isBoundedBilinearMap.continuous.comp_continuousOn
      (hv.prodMk hv)).pow 3
  have hyi : IntervalIntegrable (fun r ↦ gradientForm volume (v r) (v r) ^ 3) volume s t :=
    (hy.mono (Icc_subset_Icc hs.1 ht.2)).intervalIntegrable_of_Icc ht.1
  -- At almost every time, `2 ∫ ⟪(u · ∇) u, L⟫ ≤ ν ‖L‖₂² + 162 c⁶ ν⁻³ y³`.
  have hle : ∀ᵐ r ∂volume.restrict (Ioo a b),
      2 * ∫ x, ⟪weakFDerivL E 2 volume (u r) x
        ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ ≤
        ν * ‖L r‖ ^ 2 + 162 * (sobolevConst 3 2 : ℝ) ^ 6 / ν ^ 3 *
          gradientForm volume (v r) (v r) ^ 3 := by
    filter_upwards [hL, huv] with r h₁ h₂
    refine (two_mul_integral_inner_le_of_mem_graph hE h₁ hν).trans ?_
    gcongr
    rw [← h₂]
    calc ‖weakFDerivL E 2 volume (u r)‖ ^ 6 = (‖weakFDerivL E 2 volume (u r)‖ ^ 2) ^ 3 := by ring
      _ ≤ gradientForm volume (u r) (u r) ^ 3 := by
          gcongr
          exact norm_weakFDerivL_sq_le_gradientForm _
  have hmono := intervalIntegral.integral_mono_ae_restrict ht.1
    ((hcI.intervalIntegrable_of_mem_Icc hs hts).const_mul 2)
    (((hLsq.intervalIntegrable_of_mem_Icc hs hts).const_mul ν).add (hyi.const_mul _))
    (by
      rw [Measure.restrict_congr_set Ioo_ae_eq_Icc] at hle
      exact ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc hs.1 ht.2) hle)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      ((hLsq.intervalIntegrable_of_mem_Icc hs hts).const_mul ν) (hyi.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  linarith

/-- The hypotheses of the `H¹` energy identity in dimension two. -/
private theorem exists_continuousOn_and_integrableOn_and_eq_of_finrank_eq_two
    (hE : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧ IntegrableOn (fun r ↦ ‖L r‖ ^ 2) (Ioo a b) ∧
      IntegrableOn (fun r ↦ ∫ x, ⟪weakFDerivL E 2 volume (u r) x
        ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ) (Ioo a b) ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        gradientForm volume (v t) (v t) + 2 * ν * ∫ r in s..t, ‖L r‖ ^ 2 =
          gradientForm volume (v s) (v s) + 2 * ∫ r in s..t, ∫ x, ⟪weakFDerivL E 2 volume (u r) x
            ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ := by
  have hd : finrank ℝ E ∈ Icc 2 4 := by rw [hE]; norm_num
  obtain ⟨w, hw, huw, hw₀⟩ :=
    h.toIsNavierStokesWeakSolution.exists_continuousOn_ae_eq_of_finrank_eq_two hE integrableOn_zero
  -- `‖(u · ∇) u‖₂² ≤ 4 N M² ‖L‖₂`, with `N` and `M` bounds for `‖u‖₂` and `‖Du‖₂`.
  refine exists_continuousOn_and_integrableOn_and_eq hd hν h hL
    (C := 4 * lpNorm (fun t ↦ (toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E))) ∞
      (volume.restrict (Ioo a b)) *
      lpNorm (fun t ↦ weakFDerivL E 2 volume (u t)) ∞ (volume.restrict (Ioo a b)) ^ 2)
    ?_ hw huw hw₀
  filter_upwards [hL, ae_le_lpNorm_exponent_top h.memLp_top,
    ae_le_lpNorm_exponent_top h.memLp_weakFDerivL_top] with t ht htN htM
  obtain ⟨hm, hle⟩ := SolenoidalW1p.memLp_apply_and_sq_le_of_mem_graph_of_finrank_eq_two hE ht
  exact ⟨hm, hle.trans (by gcongr; exact mul_nonneg four_pos.le lpNorm_nonneg)⟩

/-- **The `H¹` energy identity of strong solutions in the plane.** Let `E` have dimension two,
`ν > 0`, and let `u` be a strong solution of the Navier–Stokes equations on `(a, b)` with no force
and initial value `v₀ ∈ H¹_σ(E)`, with weak Laplacian `L` at almost every time. Then `u` agrees
almost everywhere on `(a, b)` with a path `v` continuous on `[a, b]` with values in `H¹_σ(E)`,
`v a = v₀`, and for all `s, t ∈ [a, b]`

`‖∇v(t)‖₂² + 2ν ∫ₛᵗ ‖L‖₂² = ‖∇v(s)‖₂²`,

where `‖∇v‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal. In the plane the convective
term is orthogonal to the Laplacian
(`TauCeti.SolenoidalW1p.integral_inner_eq_zero_of_mem_graph_of_finrank_eq_two`), so the nonlinear
term of the identity in dimension three
(`TauCeti.IsNavierStokesStrongSolution.exists_continuousOn_and_gradientForm_add_integral_eq`)
vanishes. Since `‖∇v‖₂` is the `L²` norm of the scalar vorticity of `v`
(`TauCeti.SolenoidalW1p.integral_sq_hilbertSchmidtNorm_weakFDeriv_eq_integral_sq`), the enstrophy
`‖∇v(t)‖₂²` decreases in time. -/
theorem exists_continuousOn_and_gradientForm_add_integral_eq_of_finrank_eq_two
    (hE : finrank ℝ E = 2) (hν : 0 < ν)
    (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u)
    (hL : ∀ᵐ t ∂volume.restrict (Ioo a b),
      ((toLpL E 2 volume (u t) : Lp E 2 (volume : Measure E)), L t) ∈
        (weakLaplacianLp E E 2).graph) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b,
        gradientForm volume (v t) (v t) + 2 * ν * ∫ r in s..t, ‖L r‖ ^ 2 =
          gradientForm volume (v s) (v s) := by
  obtain ⟨v, hv, huv, hva, -, -, hid⟩ :=
    exists_continuousOn_and_integrableOn_and_eq_of_finrank_eq_two hE hν h hL
  refine ⟨v, hv, huv, hva, fun s hs t ht ↦ ?_⟩
  have h0 : ∀ᵐ r ∂volume.restrict (Ioo a b), ∫ x, ⟪weakFDerivL E 2 volume (u r) x
      ((toLpL E 2 volume (u r) : Lp E 2 (volume : Measure E)) x), L r x⟫_ℝ = 0 :=
    hL.mono fun r hr ↦ SolenoidalW1p.integral_inner_eq_zero_of_mem_graph_of_finrank_eq_two hE hr
  rw [hid s hs t ht, intervalIntegral.integral_congr_ae_restrict
    (ae_restrict_uIoc_of_ae_restrict_Ioo hs ht h0), intervalIntegral.integral_zero, mul_zero,
    add_zero]

/-- **Decay of the enstrophy in the plane.** Let `E` have dimension two, `ν > 0`, and let `u` be a
strong solution of the Navier–Stokes equations on `(a, b)` with no force and initial value
`v₀ ∈ H¹_σ(E)`. Then `u` agrees almost everywhere on `(a, b)` with a path `v` continuous on
`[a, b]` with values in `H¹_σ(E)`, `v a = v₀`, and for every `t ∈ (a, b]`

`‖∇v(t)‖₂² ≤ ‖v₀‖₂² / (2ν (t - a))`,

where `‖∇v‖₂²` is `TauCeti.SolenoidalW1p.gradientForm` on the diagonal: the energy equality bounds
`2ν ∫ₐᵗ ‖∇v‖₂²` by `‖v₀‖₂²`, and `‖∇v‖₂²` decreases in time by the `H¹` energy identity in
the plane, `exists_continuousOn_and_gradientForm_add_integral_eq_of_finrank_eq_two`, so
`(t - a) ‖∇v(t)‖₂² ≤ ∫ₐᵗ ‖∇v‖₂²`. The bound depends on `v₀` only through its `L²` norm. -/
theorem exists_continuousOn_and_gradientForm_le_of_finrank_eq_two (hE : finrank ℝ E = 2)
    (hν : 0 < ν) (h : IsNavierStokesStrongSolution ν 0 (toLpL E 2 volume v₀) a b u) :
    ∃ v : ℝ → SolenoidalW1p E 2 (volume : Measure E), ContinuousOn v (Icc a b) ∧
      u =ᵐ[volume.restrict (Ioo a b)] v ∧ v a = v₀ ∧
      ∀ t ∈ Ioc a b, gradientForm volume (v t) (v t) ≤
        ‖toLpL E 2 volume v₀‖ ^ 2 / (2 * ν * (t - a)) := by
  obtain ⟨L, -, hL⟩ := h.exists_memLp_laplacian
  obtain ⟨v, hv, huv, hva, hid⟩ :=
    exists_continuousOn_and_gradientForm_add_integral_eq_of_finrank_eq_two hE hν h hL
  refine ⟨v, hv, huv, hva, fun t ht ↦ ?_⟩
  have hat : a ≤ t := ht.1.le
  have htI : t ∈ Icc a b := Ioc_subset_Icc_self ht
  -- The enstrophy decreases: `‖∇v(t)‖₂² ≤ ‖∇v(r)‖₂²` for `r ∈ [a, t]`.
  have hmono (r : ℝ) (hr : r ∈ Icc a t) :
      gradientForm volume (v t) (v t) ≤ gradientForm volume (v r) (v r) := by
    have := hid r ⟨hr.1, hr.2.trans htI.2⟩ t htI
    have : 0 ≤ ∫ s in r..t, ‖L s‖ ^ 2 :=
      intervalIntegral.integral_nonneg hr.2 fun _ _ ↦ sq_nonneg _
    nlinarith
  -- The energy equality of the continuous representative `toLpL ∘ v` in `L²_σ`.
  have hw : ContinuousOn (fun r ↦ toLpL E 2 volume (v r)) (Icc a b) :=
    (toLpL E 2 volume).continuous.comp_continuousOn hv
  have hen := h.toIsNavierStokesWeakSolution.norm_sq_add_two_mul_integral_eq_of_finrank_eq_two hE
    integrableOn_zero hw (huv.mono fun r hr ↦ by simp only [hr])
    (left_mem_Icc.2 (hat.trans htI.2)) htI
  simp only [Pi.zero_apply, inner_zero_left, intervalIntegral.integral_zero, mul_zero, add_zero,
    hva] at hen
  -- `(t - a) ‖∇v(t)‖₂² ≤ ∫ₐᵗ ‖∇u‖₂²`.
  have hy : ContinuousOn (fun r ↦ gradientForm volume (v r) (v r)) (Icc a t) :=
    ((gradientForm (volume : Measure E)).isBoundedBilinearMap.continuous.comp_continuousOn
      ((hv.prodMk hv).mono (Icc_subset_Icc_right htI.2)))
  have hint : (t - a) * gradientForm volume (v t) (v t) ≤
      ∫ r in a..t, gradientForm volume (u r) (u r) := by
    have hae : ∀ᵐ r ∂volume.restrict (Ioo a b),
        gradientForm volume (u r) (u r) = gradientForm volume (v r) (v r) :=
      huv.mono fun r hr ↦ by simp only [hr]
    rw [intervalIntegral.integral_congr_ae_restrict (ae_restrict_uIoc_of_ae_restrict_Ioo
      (left_mem_Icc.2 (hat.trans htI.2)) htI hae), ← smul_eq_mul,
      ← intervalIntegral.integral_const]
    exact intervalIntegral.integral_mono_on hat intervalIntegrable_const
      (hy.intervalIntegrable_of_Icc hat) hmono
  have hpos : 0 < 2 * ν * (t - a) := by have := sub_pos.2 ht.1; positivity
  rw [le_div_iff₀ hpos]
  nlinarith [sq_nonneg ‖toLpL E 2 volume (v t)‖]

end IsNavierStokesStrongSolution

end TauCeti

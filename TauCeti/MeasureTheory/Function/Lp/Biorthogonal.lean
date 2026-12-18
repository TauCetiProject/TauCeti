/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.Lp.Dual
public import TauCeti.MeasureTheory.Function.Lp.Exponent
public import TauCeti.MeasureTheory.Function.Lp.Star
import Mathlib.Analysis.Normed.Module.HahnBanach

/-!
# Bounded biorthogonal tests for finite scalar families

A finite linearly independent family in scalar `L¹` on a σ-finite measure space admits
biorthogonal tests in `L∞`. On a finite measure space this characterizes linear independence
in every `Lᵖ`, for `1 ≤ p ≤ ∞`. The moment convention is `∫ aᵢ conj(bⱼ) = δᵢⱼ`.
The coordinates may be dependent, noncentered, or have different distributions.

These tests recover each coefficient of a finite scalar sum by integration. They also
permit correction of finitely many moment errors by bounded functions, including when
the original coordinates are unbounded.

The construction extends the coordinate functionals on the finite-dimensional span by
Hahn–Banach, then uses `MeasureTheory.Lp.dualEquiv` to represent them by bounded densities.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces II*,
  Springer, 2017, Proposition 6.3.4 and its proof, pp. 29–33.
-/

public section

open MeasureTheory
open scoped ENNReal

variable {Ω ι 𝕜 : Type*} [MeasurableSpace Ω] [Finite ι] [DecidableEq ι] [RCLike 𝕜]
  {μ : Measure Ω}

namespace LinearIndependent

/-- A finite linearly independent family in scalar `L¹` has bounded biorthogonal tests.
No independence or centering of the scalar coordinates is required. -/
theorem exists_bounded_biorthogonal [SigmaFinite μ] {a : ι → Lp 𝕜 1 μ}
    (ha : LinearIndependent 𝕜 a) :
    ∃ b : ι → Lp 𝕜 ∞ μ, ∀ i j,
      (∫ ω, a i ω * star (b j ω) ∂μ) = if i = j then 1 else 0 := by
  classical
  let := Fintype.ofFinite ι
  let B := Module.Basis.span ha
  have : FiniteDimensional 𝕜 (Submodule.span 𝕜 (Set.range a)) :=
    B.finiteDimensional_of_finite
  have hcoord (j : ι) : ∃ f : StrongDual 𝕜 (Lp 𝕜 1 μ),
      ∀ i, f (a i) = if i = j then 1 else 0 := by
    obtain ⟨f, hf, -⟩ := exists_extension_norm_eq _ (B.coord j).toContinuousLinearMap
    refine ⟨f, fun i ↦ ?_⟩
    simpa [B, Module.Basis.coord_apply, Finsupp.single_apply, eq_comm] using hf (B i)
  choose f hf using hcoord
  let g (j : ι) := (Lp.dualEquiv 𝕜 μ ∞ 1 (by simp)).symm (f j)
  refine ⟨fun j ↦ star (g j), fun i j ↦ ?_⟩
  calc
    (∫ ω, a i ω * star ((star (g j) : Lp 𝕜 ∞ μ) ω) ∂μ) =
        ∫ ω, g j ω * a i ω ∂μ := by
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_star (g j)] with ω hω
      simp [hω, mul_comm]
    _ = f j (a i) := Lp.integral_dualEquiv_symm_mul (by simp) _ _
    _ = _ := hf j i

end LinearIndependent

namespace TauCeti

/-- On a finite measure space, finite scalar `Lᵖ` families, for `1 ≤ p ≤ ∞`, are linearly
independent exactly when they admit bounded biorthogonal tests. The tests pair against the
original representatives and can therefore be used at every conjugate exponent. -/
theorem linearIndependent_iff_bounded_biorthogonal [IsFiniteMeasure μ]
    {p : ℝ≥0∞} [Fact (1 ≤ p)] (a : ι → Lp 𝕜 p μ) :
    LinearIndependent 𝕜 a ↔ ∃ b : ι → Lp 𝕜 ∞ μ, ∀ i j,
      (∫ ω, a i ω * star (b j ω) ∂μ) = if i = j then 1 else 0 := by
  classical
  let := Fintype.ofFinite ι
  let T := Lp.ofExponentLEL 𝕜 𝕜 (Fact.out : 1 ≤ p) (ν := μ)
  constructor
  · intro ha
    have hi : LinearIndependent 𝕜 (T ∘ a) :=
      ha.map_injOn T.toLinearMap (Lp.ofExponentLEL_injective _).injOn
    simpa [T, Function.comp_def] using hi.exists_bounded_biorthogonal
  · rintro ⟨b, hb⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    let f := Lp.toDual 𝕜 μ ∞ 1 (star (b j))
    have heval (i : ι) : f (T (a i)) = if i = j then 1 else 0 := by
      rw [Lp.toDual_apply]
      convert hb i j using 1
      apply integral_congr_ae
      filter_upwards [Lp.coeFn_star (b j)] with ω hω
      simp [T, hω, mul_comm]
    have h := congrArg (fun u ↦ f (T u)) hc
    simpa [map_sum, map_smul, heval] using h

end TauCeti

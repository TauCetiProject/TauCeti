/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Subordination
import TauCeti.Analysis.Normed.Module.UMD.Burkholder.LowerBound
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Sharpness of Hilbert-space differential subordination

The coefficient `max p (Real.conjExponent p) - 1` is optimal for differential
subordination between any two nonzero real Hilbert spaces. Already zero-start binary
paths with equal jump norms rule out every smaller coefficient. The lower witnesses
in fact take values in real lines in arbitrary normed spaces, with no completeness
assumption. The Hilbert cube upper estimate therefore gives an exact characterization
of all admissible coefficients, even when the two Hilbert spaces differ.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.5, pp. 344–347.
* D. L. Burkholder, *Boundary value problems and sharp inequalities for martingale
  transforms*, Ann. Probab. 12 (1984), §§14–15.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti

/-- Every coefficient below the larger conjugate exponent minus one fails on a
zero-start binary pair with identical amplitude norms in any two real normed spaces
with nonzero seminorm. Thus even equality of jump norms does not improve the universal
subordination coefficient. The spaces need not be complete or Hilbert. -/
theorem exists_paleyWalshCube_lt_of_lt_subordination_coeff
    (H K : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H] [NontrivialTopology H]
    [SeminormedAddCommGroup K] [NormedSpace ℝ K] [NontrivialTopology K]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0} (hC : (C : ℝ) < max p (Real.conjExponent p) - 1) :
    ∃ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → H)
      (w : (k : ℕ) → (Fin k → Bool) → K),
      (∀ k e, ‖w k e‖ = ‖v k e‖) ∧
      C * eLpNorm (paleyWalshCube 0 v n) (.ofReal p) (uniformOn Set.univ) <
        eLpNorm (paleyWalshCube 0 w n) (.ofReal p) (uniformOn Set.univ) := by
  have hnot : ¬ UMD.CubeBound ℝ ℝ (.ofReal p) C :=
    fun h ↦ (not_le_of_gt hC) (h.max_conjExponent_sub_one_le hp)
  rw [UMD.cubeBound_iff] at hnot
  push Not at hnot
  obtain ⟨n, a, c, hc, hlt⟩ := hnot
  obtain ⟨x, hx⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨y, hy⟩ := exists_norm_eq K (zero_le_one : (0 : ℝ) ≤ 1)
  let T := LinearIsometry.toSpanSingleton ℝ H hx
  let S := LinearIsometry.toSpanSingleton ℝ K hy
  refine ⟨n, fun k e ↦ T (a k e), fun k e ↦ S (c k • a k e), ?_, ?_⟩
  · intro k e
    simp [hc k]
  · have hleft := T.eLpNorm_comp (paleyWalshCube 0 a n)
      (.ofReal p) (uniformOn Set.univ)
    have hright := S.eLpNorm_comp (paleyWalshCube 0 (fun k e ↦ c k • a k e) n)
      (.ofReal p) (uniformOn Set.univ)
    simp only [map_paleyWalshCube, map_zero] at hleft hright
    rwa [hleft, hright]

/-- On any realization of independent fair bits, every coefficient below the sharp
subordination coefficient fails for a pair of finite-range, zero-start martingales
with equal jump norms. The two fibres may be different Banach spaces; no Hilbert
structure is needed for these lower witnesses. -/
theorem exists_martingale_lt_of_lt_subordination_coeff
    (H K : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [Nontrivial K]
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}
    (hr : ∀ i, Measurable (r i)) (hind : iIndepFun r μ)
    (hfair : ∀ i b, μ (r i ⁻¹' {b}) = 2⁻¹)
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0} (hC : (C : ℝ) < max p (Real.conjExponent p) - 1) :
    ∃ (n : ℕ) (f : ℤ → Ω → H) (g : ℤ → Ω → K),
      Martingale f (binaryFiltration hr) μ ∧ Martingale g (binaryFiltration hr) μ ∧
      (∀ j, (Set.range (f j)).Finite) ∧ (∀ j, (Set.range (g j)).Finite) ∧
      (∀ ω, f 0 ω = 0 ∧ g 0 ω = 0) ∧
      (∀ (j : ℕ) ω, ‖g (j + 1) ω - g j ω‖ = ‖f (j + 1) ω - f j ω‖) ∧
      C * eLpNorm (f n) (.ofReal p) μ < eLpNorm (g n) (.ofReal p) μ := by
  obtain ⟨n, v, w, hvw, hlt⟩ :=
    exists_paleyWalshCube_lt_of_lt_subordination_coeff H K hp hC
  refine ⟨n, paleyWalshProcess r 0 v, paleyWalshProcess r 0 w,
    martingale_paleyWalshProcess hr hind hfair 0 v,
    martingale_paleyWalshProcess hr hind hfair 0 w,
    finite_range_paleyWalshProcess r 0 v, finite_range_paleyWalshProcess r 0 w,
    ?_, ?_, ?_⟩
  · intro ω
    exact ⟨paleyWalshProcess_of_nonpos le_rfl ω, paleyWalshProcess_of_nonpos le_rfl ω⟩
  · intro j ω
    simp only [paleyWalshProcess_natCast_add_one, add_sub_cancel_left]
    split <;> simpa using hvw j (bitPrefix r j ω)
  · rwa [eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair,
      eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair]

/-- The admissible subordination coefficients on binary paths in two real Hilbert
spaces with nonzero seminorm are exactly those at least the larger conjugate exponent
minus one. Initial values and amplitudes may differ, with the second norm bounded by
the first. Completeness is unnecessary. -/
theorem paleyWalshCube_subordination_bound_iff
    (H K : Type*) [SeminormedAddCommGroup H] [InnerProductSpace ℝ H] [NontrivialTopology H]
    [SeminormedAddCommGroup K] [InnerProductSpace ℝ K] [NontrivialTopology K]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0} :
    (∀ (n : ℕ) (x : H) (y : K)
      (v : (k : ℕ) → (Fin k → Bool) → H) (w : (k : ℕ) → (Fin k → Bool) → K),
      ‖y‖ ≤ ‖x‖ → (∀ k < n, ∀ e, ‖w k e‖ ≤ ‖v k e‖) →
      eLpNorm (paleyWalshCube y w n) (.ofReal p) (uniformOn Set.univ) ≤
        C * eLpNorm (paleyWalshCube x v n) (.ofReal p) (uniformOn Set.univ)) ↔
      max p (Real.conjExponent p) - 1 ≤ C := by
  refine ⟨fun h ↦ ?_, fun h n x y v w hxy hvw ↦ ?_⟩
  · by_contra hC
    obtain ⟨n, v, w, hvw, hlt⟩ :=
      exists_paleyWalshCube_lt_of_lt_subordination_coeff H K hp (lt_of_not_ge hC)
    exact (not_le_of_gt hlt) (h n 0 0 v w (by simp) (fun k _ e ↦ (hvw k e).le))
  · exact (eLpNorm_paleyWalshCube_le_of_norm_le hp n hxy hvw).trans
      (mul_le_mul_left (ENNReal.ofReal_le_coe.mpr h) _)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Probability.Martingale.PaleyWalsh.Subordination.Basic
public import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Analysis.Normed.Module.UMD.Burkholder.LowerBound
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Sharpness of Hilbert-space differential subordination

For `p > 1`, the coefficient `max p (Real.conjExponent p) - 1` is optimal on
uniform binary cubes in any two real inner product spaces with nonzero induced seminorm.
Zero-start cube paths with equal amplitude norms rule out every smaller coefficient,
even in real seminormed spaces with nonzero seminorm and without completeness. Finite
independent fair bits realize these paths as stopped martingales in two nontrivial real
Banach spaces, with equal jump norms.

The scalar obstruction is `UMD.CubeBound.max_conjExponent_sub_one_le`. The realization
uses `martingale_paleyWalshProcess_min` and `eLpNorm_paleyWalshProcess_eq_cube`, with the
finite prefix law; sufficiency is `eLpNorm_paleyWalshCube_le_of_norm_le`.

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

/-- Every coefficient below the scalar sharp bound fails on unit scalar lines in any
two real or complex seminormed spaces with nonzero seminorm. The witnesses retain the
scalar amplitudes and unit phases, so their line realizations can also be represented
by rank-one operator transforms. Completeness is unnecessary. -/
theorem exists_mul_eLpNorm_paleyWalshCube_smul_lt_of_lt_max_conjExponent_sub_one
    (𝕜 H K : Type*) [RCLike 𝕜]
    [SeminormedAddCommGroup H] [NormedSpace 𝕜 H] [NontrivialTopology H]
    [SeminormedAddCommGroup K] [NormedSpace 𝕜 K] [NontrivialTopology K]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0} (hC : (C : ℝ) < max p (Real.conjExponent p) - 1) :
    ∃ (n : ℕ) (x : H) (y : K) (a : (k : ℕ) → (Fin k → Bool) → 𝕜) (c : ℕ → 𝕜),
      ‖x‖ = 1 ∧ ‖y‖ = 1 ∧ (∀ k, ‖c k‖ = 1) ∧
      C * eLpNorm (paleyWalshCube 0 (fun k e ↦ a k e • x) n)
          (.ofReal p) (uniformOn Set.univ) <
        eLpNorm (paleyWalshCube 0 (fun k e ↦ (c k • a k e) • y) n)
          (.ofReal p) (uniformOn Set.univ) := by
  let : NormedSpace ℝ H := NormedSpace.restrictScalars ℝ 𝕜 H
  let : NormedSpace ℝ K := NormedSpace.restrictScalars ℝ 𝕜 K
  have hnot : ¬ UMD.CubeBound 𝕜 𝕜 (.ofReal p) C :=
    fun h ↦ (not_le_of_gt hC) (h.max_conjExponent_sub_one_le hp)
  rw [UMD.cubeBound_iff] at hnot
  push Not at hnot
  obtain ⟨n, a, c, hc, hlt⟩ := hnot
  obtain ⟨x, hx⟩ := exists_norm_eq H (zero_le_one : (0 : ℝ) ≤ 1)
  obtain ⟨y, hy⟩ := exists_norm_eq K (zero_le_one : (0 : ℝ) ≤ 1)
  let A := LinearIsometry.toSpanSingleton 𝕜 H hx
  let B := LinearIsometry.toSpanSingleton 𝕜 K hy
  refine ⟨n, x, y, a, c, hx, hy, hc, ?_⟩
  have hleft := A.eLpNorm_comp (paleyWalshCube 0 a n) (.ofReal p) (uniformOn Set.univ)
  have hright := B.eLpNorm_comp (paleyWalshCube 0 (fun k e ↦ c k • a k e) n)
    (.ofReal p) (uniformOn Set.univ)
  simp only [map_paleyWalshCube, map_zero, A, B, LinearIsometry.toSpanSingleton_apply]
    at hleft hright
  rwa [hleft, hright]

/-- For `p > 1`, every coefficient below `max p (Real.conjExponent p) - 1` fails
on a zero-start uniform binary cube pair with identical amplitude norms in any two real
seminormed spaces with nonzero seminorm. Thus even equality of jump norms does not
improve the universal subordination coefficient. Completeness is unnecessary. -/
theorem exists_mul_eLpNorm_paleyWalshCube_lt_of_lt_max_conjExponent_sub_one
    (H K : Type*) [SeminormedAddCommGroup H] [NormedSpace ℝ H] [NontrivialTopology H]
    [SeminormedAddCommGroup K] [NormedSpace ℝ K] [NontrivialTopology K]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0} (hC : (C : ℝ) < max p (Real.conjExponent p) - 1) :
    ∃ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → H)
      (w : (k : ℕ) → (Fin k → Bool) → K),
      (∀ k e, ‖w k e‖ = ‖v k e‖) ∧
      C * eLpNorm (paleyWalshCube 0 v n) (.ofReal p) (uniformOn Set.univ) <
        eLpNorm (paleyWalshCube 0 w n) (.ofReal p) (uniformOn Set.univ) := by
  obtain ⟨n, x, y, a, c, hx, hy, hc, hlt⟩ :=
    exists_mul_eLpNorm_paleyWalshCube_smul_lt_of_lt_max_conjExponent_sub_one ℝ H K hp hC
  exact ⟨n, fun k e ↦ a k e • x, fun k e ↦ (c k • a k e) • y,
    fun k e ↦ by simp [norm_smul, hc k, hx, hy], hlt⟩

/-- For `p > 1` and two nontrivial real Banach fibres, a finite depth suffices to
violate every coefficient below `max p (Real.conjExponent p) - 1`. Any realization of
that many independent fair bits gives finite-range, zero-start martingales for the
natural-time filtration generated by the bits, stopped at that depth, with equal jump
norms. Later bits need only be measurable; in particular this applies to finite Boolean
cubes by extending their coordinates with constant bits. -/
theorem exists_martingale_mul_eLpNorm_lt_of_lt_max_conjExponent_sub_one
    (H K : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H] [Nontrivial H]
    [NormedAddCommGroup K] [NormedSpace ℝ K] [CompleteSpace K] [Nontrivial K]
    {p : ℝ} (hp : 1 < p) {C : ℝ≥0} (hC : (C : ℝ) < max p (Real.conjExponent p) - 1) :
    ∃ n : ℕ, ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {r : ℕ → Ω → Bool} (hr : ∀ i, Measurable (r i)),
      iIndepFun (fun i : Fin n ↦ r i) μ →
      (∀ i < n, ∀ b, μ (r i ⁻¹' {b}) = 2⁻¹) →
      ∃ (f : ℕ → Ω → H) (g : ℕ → Ω → K),
        Martingale f ((binaryFiltration hr).comp Nat.mono_cast) μ ∧
        Martingale g ((binaryFiltration hr).comp Nat.mono_cast) μ ∧
        (∀ j, (Set.range (f j)).Finite) ∧ (∀ j, (Set.range (g j)).Finite) ∧
        (∀ ω, f 0 ω = 0 ∧ g 0 ω = 0) ∧
        (∀ j, n ≤ j → f j = f n ∧ g j = g n) ∧
        (∀ j ω, ‖g (j + 1) ω - g j ω‖ = ‖f (j + 1) ω - f j ω‖) ∧
        C * eLpNorm (f n) (.ofReal p) μ < eLpNorm (g n) (.ofReal p) μ := by
  obtain ⟨n, v, w, hvw, hlt⟩ :=
    exists_mul_eLpNorm_paleyWalshCube_lt_of_lt_max_conjExponent_sub_one H K hp hC
  refine ⟨n, fun {Ω} _ {μ} _ {r} hr hind hfair ↦ ?_⟩
  refine ⟨fun j ↦ paleyWalshProcess r 0 v (min j n : ℕ),
    fun j ↦ paleyWalshProcess r 0 w (min j n : ℕ),
    martingale_paleyWalshProcess_min hr hind hfair 0 v,
    martingale_paleyWalshProcess_min hr hind hfair 0 w,
    fun j ↦ finite_range_paleyWalshProcess r 0 v _,
    fun j ↦ finite_range_paleyWalshProcess r 0 w _, ?_, ?_, ?_, ?_⟩
  · simp
  · intro j hj
    simp [Nat.min_eq_right hj]
  · intro j ω
    by_cases hj : j < n
    · simpa only [Nat.min_eq_left hj.le, Nat.min_eq_left (Nat.succ_le_of_lt hj),
        Nat.cast_succ, norm_paleyWalshProcess_sub] using hvw j (bitPrefix r j ω)
    · simp [Nat.min_eq_right (Nat.le_of_not_gt hj),
        Nat.min_eq_right (by omega : n ≤ j + 1)]
  · have hlaw := map_bitPrefix_eq_uniformOn_of_measure_preimage_singleton (n := n)
      (fun i ↦ (hr i).aemeasurable)
      (measure_bitPrefix_preimage_singleton hind hfair (N := n) le_rfl)
    simp only [Nat.min_self]
    rw [eLpNorm_paleyWalshProcess_eq_cube 0 v n (.ofReal p)
        (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable hlaw,
      eLpNorm_paleyWalshProcess_eq_cube 0 w n (.ofReal p)
        (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable hlaw]
    exact hlt

/-- For `p > 1`, the admissible subordination coefficients on uniform binary cubes
in two real inner product spaces with nonzero induced seminorm are exactly those at least
`max p (Real.conjExponent p) - 1`. Initial values and amplitudes may differ, with the
second norm bounded by the first. Completeness is unnecessary. -/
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
      exists_mul_eLpNorm_paleyWalshCube_lt_of_lt_max_conjExponent_sub_one H K hp (lt_of_not_ge hC)
    exact (not_le_of_gt hlt) (h n 0 0 v w (by simp) (fun k _ e ↦ (hvw k e).le))
  · exact (eLpNorm_paleyWalshCube_le_of_norm_le hp n hxy hvw).trans
      (mul_le_mul_left (ENNReal.ofReal_le_coe.mpr h) _)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
import TauCeti.Probability.Martingale.PaleyWalsh.Contraction
import TauCeti.Probability.Martingale.Burkholder.PaleyWalsh
import TauCeti.Probability.Martingale.PaleyWalsh.FiniteFiltration
import TauCeti.Probability.Martingale.PaleyWalsh.InitialValue
import TauCeti.Probability.Independence.FairBits

/-!
# Predictable contractions on finite Paley–Walsh paths

The deterministic cube bound controls predictable phase transforms with exactly the same
constant. For real or complex scalars and exponents at least one, it also controls predictable
coefficients in the closed scalar unit disk. Each coefficient can depend on all preceding
bits, independently at every node of the finite tree. These binary predictable estimates
are the finite tests used for predictable martingale transforms.

The phase estimate uses the finite-tree Burkholder envelope and conditional Jensen along
Paley–Walsh paths. Contractive coefficients follow by finite phase contraction, with one
summand for each tree node. No completeness assumption on the fibre is needed. The initial
value can be transformed as well, and both forms characterize the same admissible constants.
The estimates transfer to any realization with the same finite
uniform prefix law.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §§4.2 and 4.5, pp. 281–285, 300–301, 332–336.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

variable {𝕜 E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {p : ℝ≥0∞} {C : ℝ≥0}

section Phases

variable [NormedField 𝕜] [NormedSpace 𝕜 E]

/-- A deterministic cube bound controls every predictable unimodular transform on the cube,
with no change in constant. Only coefficients before the terminal depth are constrained.
The exponent is finite, including zero, and the fibre need not be complete. -/
theorem CubeBound.eLpNorm_cube_predictable_phase_le (hC : CubeBound 𝕜 E p C)
    (hptop : p ≠ ∞) (n : ℕ)
    (v : (k : ℕ) → (Fin k → Bool) → E)
    (c : (k : ℕ) → (Fin k → Bool) → 𝕜)
    (hc : ∀ k < n, ∀ e, ‖c k e‖ = 1) :
    eLpNorm (paleyWalshCube 0 (fun k e ↦ c k e • v k e) n) p (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) := by
  by_cases hp : p = 0
  · subst p
    simp [eLpNorm_exponent_zero .of_discrete]
  have hp' : 0 < p.toReal := ENNReal.toReal_pos hp hptop
  have hC' : CubeBound 𝕜 E (.ofReal p.toReal) C := by
    rwa [ENNReal.ofReal_toReal hptop]
  have h := (hC'.zigzagConcave_burkholderEnvelope hp').eLpNorm_paleyWalshProcess_le
    hptop C (hC'.le_burkholderEnvelope hp') (by rw [hC'.burkholderEnvelope_zero hp'])
    (r := finiteWordBits n) (fun _ ↦ .of_discrete) (iIndepFun_finiteWordBits n)
    (fun i ↦ uniformOn_finiteWordBits_preimage_singleton i.isLt) v c hc
  simpa only [paleyWalshProcess_finiteWordBits] using h

end Phases

section Contractions

variable [RCLike 𝕜] [NormedSpace 𝕜 E]

/-- Predictable coefficients in the closed scalar unit disk have the deterministic cube
bound, over either real or complex scalars. The constant is unchanged and arbitrary nodes
may be suppressed. Only coefficients before the terminal depth are constrained. -/
theorem CubeBound.eLpNorm_cube_predictable_le (hC : CubeBound 𝕜 E p C)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ)
    (v : (k : ℕ) → (Fin k → Bool) → E)
    (a : (k : ℕ) → (Fin k → Bool) → 𝕜)
    (ha : ∀ k < n, ∀ e, ‖a k e‖ ≤ 1) :
    eLpNorm (paleyWalshCube 0 (fun k e ↦ a k e • v k e) n) p (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) := by
  rw [← paleyWalshProcess_finiteWordBits, ← paleyWalshProcess_finiteWordBits]
  exact eLpNorm_paleyWalshProcess_le_of_forall_norm_eq_one (fun _ ↦ id) hp v n
    (fun _ _ ↦ .of_discrete)
    (fun c hc ↦ by
      simpa only [paleyWalshProcess_finiteWordBits, id_eq] using
        hC.eLpNorm_cube_predictable_phase_le hptop n v c (fun k _ e ↦ hc k e)) ha

/-- Predictable contractive cube tests characterize the same admissible constants as
deterministic phase tests, for every finite exponent at least one. -/
theorem cubeBound_iff_predictable (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    CubeBound 𝕜 E p C ↔
      ∀ (n : ℕ) (v : (k : ℕ) → (Fin k → Bool) → E)
        (a : (k : ℕ) → (Fin k → Bool) → 𝕜),
        (∀ k < n, ∀ e, ‖a k e‖ ≤ 1) →
        eLpNorm (paleyWalshCube 0 (fun k e ↦ a k e • v k e) n) p (uniformOn Set.univ) ≤
          C * eLpNorm (paleyWalshCube 0 v n) p (uniformOn Set.univ) :=
  ⟨fun h ↦ h.eLpNorm_cube_predictable_le hp hptop, fun h ↦
    cubeBound_iff.mpr fun n v c hc ↦ h n v (fun k _ ↦ c k) (fun k _ _ ↦ (hc k).le)⟩

/-- A uniform finite prefix law transports the predictable contraction estimate from the
cube to any realization of the bits. Independence outside the tested prefix is unnecessary. -/
theorem CubeBound.eLpNorm_paleyWalshProcess_predictable_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ)
    (v : (k : ℕ) → (Fin k → Bool) → E)
    (a : (k : ℕ) → (Fin k → Bool) → 𝕜) (ha : ∀ k < n, ∀ e, ‖a k e‖ ≤ 1)
    (hr : AEMeasurable (bitPrefix r n) μ)
    (hlaw : μ.map (bitPrefix r n) = uniformOn Set.univ) :
    eLpNorm (paleyWalshProcess r 0 (fun k e ↦ a k e • v k e) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r 0 v n) p μ := by
  rw [eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ hr hlaw,
    eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ hr hlaw]
  exact hC.eLpNorm_cube_predictable_le hp hptop n v a ha

/-- Predictable contractions also transform the initial value with the same cube bound.
The initial multiplier is constant and each later multiplier sees only preceding bits.
The fibre need not be complete, and every finite exponent at least one is allowed. -/
theorem CubeBound.eLpNorm_cube_predictable_with_initial_le (hC : CubeBound 𝕜 E p C)
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ) (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) {a₀ : 𝕜} (ha₀ : ‖a₀‖ ≤ 1)
    (a : (k : ℕ) → (Fin k → Bool) → 𝕜) (ha : ∀ k < n, ∀ e, ‖a k e‖ ≤ 1) :
    eLpNorm (paleyWalshCube (a₀ • x) (fun k e ↦ a k e • v k e) n)
        p (uniformOn Set.univ) ≤
      C * eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ) := by
  obtain ⟨Ω, m, μ, r, hr, hind, hfair, _⟩ := exists_independent_fair_bits ℕ
  let b : (k : ℕ) → (Fin k → Bool) → 𝕜
    | 0, _ => a₀
    | k + 1, e => a k (Fin.tail e)
  have hb : ∀ k < n + 1, ∀ e, ‖b k e‖ ≤ 1 := by
    intro k hk e
    cases k with
    | zero => exact ha₀
    | succ k => exact ha k (by omega) _
  have htest := hC.eLpNorm_paleyWalshProcess_predictable_le hp hptop (n + 1)
    (paleyWalshSymmetrizedAmplitudes x v) b hb
    (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable
    (map_bitPrefix_eq_uniformOn hr hind hfair (n + 1))
  have h := (paleyWalshProcess_transform_bound_symmetrized_iff x v n p C a₀ a
    (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable
    (identDistrib_bitPrefix_shift hr hind hfair n)).mp htest
  rwa [eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair,
    eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair] at h

/-- Including the initial value and allowing predictable contractions leaves the admissible
cube constants unchanged. -/
theorem cubeBound_iff_predictable_with_initial (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    CubeBound 𝕜 E p C ↔
      ∀ (n : ℕ) (x : E) (v : (k : ℕ) → (Fin k → Bool) → E)
        (a₀ : 𝕜), ‖a₀‖ ≤ 1 →
        ∀ a : (k : ℕ) → (Fin k → Bool) → 𝕜,
        (∀ k < n, ∀ e, ‖a k e‖ ≤ 1) →
        eLpNorm (paleyWalshCube (a₀ • x) (fun k e ↦ a k e • v k e) n)
            p (uniformOn Set.univ) ≤
          C * eLpNorm (paleyWalshCube x v n) p (uniformOn Set.univ) := by
  refine ⟨fun h n x v _ ha₀ a ha ↦
    h.eLpNorm_cube_predictable_with_initial_le hp hptop n x v ha₀ a ha, ?_⟩
  intro h
  refine cubeBound_iff.mpr fun n v c hc ↦ ?_
  simpa only [smul_zero] using
    h n 0 v 1 (by simp) (fun k _ ↦ c k) (fun k _ _ ↦ (hc k).le)

/-- The initial-value predictable contraction estimate holds on every realization of a
uniform finite sign cube. The bits outside that prefix need satisfy no law. -/
theorem CubeBound.eLpNorm_paleyWalshProcess_predictable_with_initial_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}
    (hC : CubeBound 𝕜 E p C) (hp : 1 ≤ p) (hptop : p ≠ ∞) (n : ℕ) (x : E)
    (v : (k : ℕ) → (Fin k → Bool) → E) {a₀ : 𝕜} (ha₀ : ‖a₀‖ ≤ 1)
    (a : (k : ℕ) → (Fin k → Bool) → 𝕜) (ha : ∀ k < n, ∀ e, ‖a k e‖ ≤ 1)
    (hr : AEMeasurable (bitPrefix r n) μ)
    (hlaw : μ.map (bitPrefix r n) = uniformOn Set.univ) :
    eLpNorm (paleyWalshProcess r (a₀ • x) (fun k e ↦ a k e • v k e) n) p μ ≤
      C * eLpNorm (paleyWalshProcess r x v n) p μ := by
  rw [eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ hr hlaw,
    eLpNorm_paleyWalshProcess_eq_cube _ _ _ _ hr hlaw]
  exact hC.eLpNorm_cube_predictable_with_initial_le hp hptop n x v ha₀ a ha

end Contractions

end TauCeti.UMD

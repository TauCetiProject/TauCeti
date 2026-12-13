/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Burkholder.Envelope
import TauCeti.MeasureTheory.Function.LpSeminorm.PhaseContraction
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
  classical
  let f (i : Σ k : Fin n, (Fin k → Bool)) : (Fin n → Bool) → E :=
    fun ω ↦ if bitPrefix (finiteWordBits n) i.1 ω = i.2 then
      paleyWalshIncrement (finiteWordBits n) v i.1 ω else 0
  -- Index phase contraction by tree nodes, so different parents have independent coefficients.
  have heq (b : (k : ℕ) → (Fin k → Bool) → 𝕜) :
      paleyWalshCube 0 (fun k e ↦ b k e • v k e) n =
        ∑ i : (Σ k : Fin n, (Fin k → Bool)), b i.1 i.2 • f i := by
    ext ω
    rw [← paleyWalshProcess_finiteWordBits]
    simp only [paleyWalshProcess_apply, Int.toNat_natCast, zero_add,
      ← Fin.sum_univ_eq_sum_range, Fintype.sum_sigma, Finset.sum_apply, Pi.smul_apply, f]
    apply Finset.sum_congr rfl
    intro k _
    simp only [smul_ite, smul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _)]
    simp only [paleyWalshIncrement_apply]
    split <;> simp [smul_neg]
  rw [heq]
  refine (eLpNorm_sum_const_smul_le_of_forall_norm_eq_one hp
    (f := f) (s := Finset.univ) (fun _ _ ↦ MemLp.of_discrete) (t := 1) ?_
    (fun i _ ↦ ha i.1 i.1.isLt i.2)).trans_eq (one_mul _)
  intro ε hε
  let c (k : ℕ) (e : Fin k → Bool) : 𝕜 :=
    if hk : k < n then ε ⟨⟨k, hk⟩, e⟩ else 1
  have hc : ∀ k < n, ∀ e, ‖c k e‖ = 1 := by
    intro k hk e
    simp only [c, dite_eq_left hk]
    exact hε _
  have h := hC.eLpNorm_cube_predictable_phase_le hptop n v c hc
  rw [heq] at h
  simpa only [c, dite_eq_left, Fin.is_lt] using h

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
  have hsym : paleyWalshSymmetrizedAmplitudes (a₀ • x) (fun k e ↦ a k e • v k e) =
      fun k e ↦ b k e • paleyWalshSymmetrizedAmplitudes x v k e := by
    funext k e
    cases k <;> simp only [paleyWalshSymmetrizedAmplitudes_zero,
      paleyWalshSymmetrizedAmplitudes_succ, b]
    split <;> simp [smul_neg]
  have hlaw : IdentDistrib (bitPrefix (fun k ↦ r (k + 1)) n) (bitPrefix r n) μ μ :=
    ⟨(measurable_bitPrefix (fun i ↦ hr (i + 1))).aemeasurable,
      (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable, by
        rw [map_bitPrefix_eq_uniformOn (fun k ↦ hr (k + 1))
          (hind.precomp Nat.succ_injective) (fun k ↦ hfair (k + 1)),
          map_bitPrefix_eq_uniformOn hr hind hfair]⟩
  have htest := hC.eLpNorm_paleyWalshProcess_predictable_le hp hptop (n + 1)
    (paleyWalshSymmetrizedAmplitudes x v) b hb
    (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable
    (map_bitPrefix_eq_uniformOn hr hind hfair (n + 1))
  rw [← hsym, Nat.cast_add_one,
    eLpNorm_paleyWalshProcess_symmetrized _ _ n p
      (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable hlaw,
    eLpNorm_paleyWalshProcess_symmetrized _ _ n p
      (measurable_bitPrefix (fun i ↦ hr i)).aemeasurable hlaw,
    eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair,
    eLpNorm_paleyWalshProcess_eq_cube_of_independent hr hind hfair] at htest
  exact htest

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

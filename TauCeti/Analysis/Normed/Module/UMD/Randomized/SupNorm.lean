/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Comparison
public import TauCeti.Analysis.Normed.Module.UMD.Randomized.Growth
public import Mathlib.Topology.ContinuousMap.ZeroAtInfty
public import Mathlib.Analysis.Normed.Lp.lpSpace
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Dual
import TauCeti.Analysis.RCLike.Pi
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.ExtendByZero

/-!
# One-sided randomized UMD constants of supremum spaces

For every finite exponent `p ≥ 1`, both randomized constants of a real or complex
supremum space grow at least as the square root of the binary logarithm of its dimension.
One positive coefficient works for both directions and all dimensions. The estimates use
the real binary tests of `TauCeti.Analysis.Normed.Module.UMD.Randomized.Growth` and the
one-sided comparison with tests on finite probability spaces of arbitrary atom masses.

In fact either randomized inequality alone rules out copies of arbitrarily large
finite supremum spaces with uniformly bounded distortion. In particular both constants
are infinite on `c₀` and `ℓ∞` on any infinite index set. Failure of deterministic
unconditionality alone would only imply that at least one of the two constants is infinite.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, Theorem 4.2.19 and §§4.2–4.3, pp. 294–309.
* The embeddings of finite blocks into `c₀` and of `c₀` into `ℓ∞` follow the deterministic
  argument in `TauCeti.Analysis.Normed.Module.UMD.NonUMD`.
-/

public noncomputable section

open scoped ENNReal NNReal ZeroAtInfty

namespace TauCeti.UMD

variable {upper : Bool}

section Finite

variable {p : ℝ}

/-- Either dyadic randomized bound forces a lower bound on the distortion of each
finite real supremum space in the fibre. The two comparison factors need not be equal. -/
theorem CubeRandomBound.sqrt_log_le_mul_of_pi {E ι : Type*} [SeminormedAddCommGroup E]
    [Fintype ι] {A B C : ℝ≥0} (h : CubeRandomBound E upper (.ofReal p) C)
    (hp : 1 ≤ p) (T : (ι → ℝ) →+ E)
    (hlo : ∀ x, ‖x‖ ≤ A * ‖T x‖) (hhi : ∀ x, ‖T x‖ ≤ B * ‖x‖) :
    Real.sqrt (Nat.log 2 (Fintype.card ι)) ≤
      max (2 * Real.sqrt 2) (2 ^ (1 / p) * kahaneConst 2 p + 1) * (A * C * B : ℝ≥0) := by
  have hT := (h.of_norm_bounds T hlo hhi).betaCubeRandom_le
  cases upper
  · have hl := ENNReal.ofReal_le_coe.mp
      ((sqrt_log_div_le_betaCubeRandom_sup_lower ι hp).trans hT)
    exact ((div_le_iff₀ (by positivity)).mp hl).trans
      (by rw [mul_comm]; gcongr; exact le_max_right _ _)
  · have hp' : 1 ≤ ENNReal.ofReal p := ENNReal.one_le_ofReal.mpr hp
    have hu := ENNReal.ofReal_le_coe.mp ((sqrt_log_le_betaCubeRandom_sup ι hp').trans hT)
    rw [Real.sqrt_div (by positivity), div_div] at hu
    exact ((div_le_iff₀ (by positivity)).mp hu).trans
      (by rw [mul_comm, mul_comm (Real.sqrt 2)]; gcongr; exact le_max_left _ _)

/-- A single positive coefficient depending only on the exponent gives square-root
logarithmic growth for both weighted randomized constants in every finite dimension,
over the real and complex scalar fields. -/
theorem exists_pos_mul_sqrt_log_le_betaRandom_pi (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (𝕜 : Type*) [RCLike 𝕜] (ι : Type*) [Fintype ι] (upper : Bool),
      ENNReal.ofReal (c * Real.sqrt (Nat.log 2 (Fintype.card ι))) ≤
        betaRandom (ι → 𝕜) upper (.ofReal p) := by
  let K := max (2 * Real.sqrt 2) (2 ^ (1 / p) * kahaneConst 2 p + 1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K⁻¹, by positivity, fun 𝕜 _ ι _ _ ↦ le_betaRandom_iff.mpr fun _ hC ↦ ?_⟩
  apply ENNReal.ofReal_le_coe.mpr
  rw [inv_mul_le_iff₀ hK]
  simpa only [one_mul, mul_one] using hC.cubeRandomBound.sqrt_log_le_mul_of_pi
    (A := 1) (B := 1) hp (piOfRealLI 𝕜 ι).toAddMonoidHom (by simp) (by simp)

end Finite

variable {p : ℝ≥0∞}

/-- Uniformly distorted copies of arbitrarily large finite real supremum spaces
force each dyadic randomized constant to be infinite. Only the product of the
comparison factors needs to be bounded independently of the dimension. -/
theorem betaCubeRandom_eq_top_of_linfty_blocks {E : Type*} [SeminormedAddCommGroup E]
    (hp : 1 ≤ p) (hptop : p ≠ ∞) (D : ℝ≥0)
    (h : ∀ n : ℕ, ∃ N ≥ n, ∃ (T : (Fin N → ℝ) →+ E) (A B : ℝ≥0), A * B ≤ D ∧
      (∀ x, ‖x‖ ≤ A * ‖T x‖) ∧ ∀ x, ‖T x‖ ≤ B * ‖x‖) :
    betaCubeRandom E upper p = ∞ := by
  by_contra hfin
  obtain ⟨C, hC⟩ := betaCubeRandom_ne_top_iff.mp hfin
  have hb : (⨆ n : ℕ, betaCubeRandom (Fin n → ℝ) upper p) ≤
      ((D * C : ℝ≥0) : ℝ≥0∞) := by
    refine iSup_le fun n ↦ ?_
    obtain ⟨N, hn, T, A, B, hAB, hlo, hhi⟩ := h n
    obtain ⟨S⟩ := nonempty_linearIsometry_pi_of_card_le (𝕜 := ℝ) (E := ℝ)
      (ι := Fin n) (ι' := Fin N) (by simpa using hn)
    refine (S.betaCubeRandom_le _ _).trans ((hC.of_norm_bounds T hlo hhi).mono ?_).betaCubeRandom_le
    rw [mul_right_comm]
    exact mul_le_mul_left hAB _
  apply ENNReal.not_top_le_coe (r := D * C)
  refine le_trans ?_ hb
  cases upper
  · have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    simpa only [ENNReal.ofReal_toReal hptop] using (iSup_betaCubeRandom_sup_lower_eq_top hp').ge
  · exact (iSup_betaCubeRandom_sup_eq_top hp).ge

variable {𝕜 ι : Type*} [RCLike 𝕜] [Infinite ι]

/-- On an infinite discrete index, both one-sided randomized constants of real or
complex `c₀` are infinite at every finite exponent at least one. -/
@[simp] theorem betaRandom_zeroAtInfty_eq_top [TopologicalSpace ι] [DiscreteTopology ι]
    (hp : 1 ≤ p) (hptop : p ≠ ∞) : betaRandom C₀(ι, 𝕜) upper p = ∞ := by
  apply top_unique
  refine le_trans ?_ (betaCubeRandom_le_betaRandom _ _)
  refine (betaCubeRandom_eq_top_of_linfty_blocks hp hptop 1 ?_).ge
  intro n
  let e : Fin n ↪ ι := Fin.valEmbedding.trans (Infinite.natEmbedding ι)
  have he : Topology.IsOpenEmbedding e :=
    .of_continuous_injective_isOpenMap continuous_of_discreteTopology e.injective
      (fun _ _ ↦ isOpen_discrete _)
  let T := (ZeroAtInftyContinuousMap.extendZeroₗᵢ ℝ he).comp
    ((ZeroAtInftyContinuousMap.equivFunOnFintype ℝ 𝕜).symm.toLinearIsometry.comp
      (piOfRealLI 𝕜 (Fin n)))
  exact ⟨n, le_rfl, T.toAddMonoidHom, 1, 1, by simp, by simp, by simp⟩

/-- Bounded real or complex families on an infinite index fail each one-sided
randomized martingale inequality at every finite exponent at least one. -/
@[simp] theorem betaRandom_lp_top_eq_top (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    betaRandom (lp (fun _ : ι ↦ 𝕜) ∞) upper p = ∞ := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact top_unique ((betaRandom_zeroAtInfty_eq_top (𝕜 := 𝕜) (ι := ι) hp hptop).symm.trans_le
    ((ZeroAtInftyContinuousMap.toLpInfty ℝ).finitelyRepresentable.betaRandom_le _ _))

end TauCeti.UMD

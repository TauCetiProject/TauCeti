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

/-!
# One-sided randomized UMD constants of supremum spaces

For every finite exponent `p ≥ 1`, both randomized constants of a finite supremum product
grow at least as the square root of the binary logarithm of the number of coordinates.
One positive coefficient works for both directions, all finite index sets and every
nontrivial real Banach space as fibre. The estimates use
the real binary tests of `TauCeti.Analysis.Normed.Module.UMD.Randomized.Growth` and the
one-sided comparison with tests on finite probability spaces of arbitrary atom masses.

In fact either randomized inequality alone rules out copies of arbitrarily large
finite supremum spaces with uniformly bounded distortion. In particular both constants
are infinite on vector-valued `c₀` and `ℓ∞` on any infinite index set. Failure of deterministic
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

/-- A single positive coefficient depending only on the exponent gives square-root
logarithmic growth for both weighted randomized constants on finite supremum products
of any nontrivial real Banach space. -/
theorem exists_pos_mul_sqrt_log_le_betaRandom_pi {p : ℝ} (hp : 1 ≤ p) :
    ∃ c : ℝ, 0 < c ∧ ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
      [CompleteSpace E] [Nontrivial E] (ι : Type*) [Fintype ι] (upper : Bool),
      ENNReal.ofReal (c * Real.sqrt (Nat.log 2 (Fintype.card ι))) ≤
        betaRandom (ι → E) upper (.ofReal p) := by
  let K := max (2 * Real.sqrt 2) (2 ^ (1 / p) * kahaneConst 2 p + 1)
  have hK : 0 < K := by unfold K; positivity
  refine ⟨K⁻¹, by positivity, fun E _ _ _ _ ι _ _ ↦ le_betaRandom_iff.mpr fun _ hC ↦ ?_⟩
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  let L := LinearIsometry.toSpanSingleton ℝ E hv
  let T : (ι → ℝ) →ₗᵢ[ℝ] (ι → E) :=
    { LinearMap.piMap (fun _ ↦ L.toLinearMap) with
      norm_map' x := by simp [Pi.norm_def] }
  apply ENNReal.ofReal_le_coe.mpr
  rw [inv_mul_le_iff₀ hK]
  simpa only [one_mul, mul_one] using hC.cubeRandomBound.sqrt_log_le_mul_of_pi
    (A := 1) (B := 1) hp T.toAddMonoidHom (by simp) (by simp)

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [Nontrivial E] [Infinite ι] {upper : Bool} {p : ℝ≥0∞}

/-- On an infinite discrete index, both one-sided randomized constants of `E`-valued
`c₀` are infinite at every finite exponent at least one. -/
@[simp] theorem betaRandom_zeroAtInfty_eq_top [TopologicalSpace ι] [DiscreteTopology ι]
    (hp : 1 ≤ p) (hptop : p ≠ ∞) : betaRandom C₀(ι, E) upper p = ∞ := by
  have hp' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  obtain ⟨c, hc, h⟩ := exists_pos_mul_sqrt_log_le_betaRandom_pi hp'
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨n, hn⟩ := exists_nat_ge (((r : ℝ) / c) ^ 2)
  obtain ⟨T⟩ := ZeroAtInftyContinuousMap.nonempty_linearIsometry_pi
    (R := ℝ) (E := E) (I := ι) (α := Fin (2 ^ n))
  rw [← ENNReal.ofReal_toReal hptop]
  refine le_trans ?_ ((h E _ upper).trans (T.finitelyRepresentable.betaRandom_le _ _))
  rw [Fintype.card_fin, Nat.log_pow one_lt_two, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal ((div_le_iff₀' hc).mp (Real.le_sqrt_of_sq_le hn))

/-- Bounded `E`-valued families on an infinite index fail each one-sided
randomized martingale inequality at every finite exponent at least one. -/
@[simp] theorem betaRandom_lp_top_eq_top (hp : 1 ≤ p) (hptop : p ≠ ∞) :
    betaRandom (lp (fun _ : ι ↦ E) ∞) upper p = ∞ := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  exact top_unique ((betaRandom_zeroAtInfty_eq_top (E := E) (ι := ι) hp hptop).symm.trans_le
    ((ZeroAtInftyContinuousMap.toLpInfty ℝ).finitelyRepresentable.betaRandom_le _ _))

end TauCeti.UMD

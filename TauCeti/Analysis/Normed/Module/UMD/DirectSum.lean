/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.UMD.Basic
public import TauCeti.MeasureTheory.Function.LpSeminorm.DirectSum
import TauCeti.Analysis.Normed.Lp.Basic
import TauCeti.Analysis.Normed.Lp.Reindex
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Optimal UMD constants of ℓᵖ direct sums

At the matching finite exponent, an ℓᵖ direct sum admits a cube bound precisely when every
coordinate space admits that same bound. Consequently its optimal constant is the supremum
of the coordinate constants. The index set is arbitrary, including the empty set, and the
supremum may be infinite. No completeness assumption on the coordinate spaces is required.

These identities allow uniform component estimates to pass to an infinite direct sum and
allow a family of unbounded component constants to obstruct unconditionality of the sum.
The scalar phases are those of `CubeBound`, so the statements apply to both real signs and
complex phases. At any testing exponent, cube bounds on a finite-exponent sequence space
can also be tested on its countable coordinate subspaces.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  Springer, 2016, §4.2, pp. 291–294.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace TauCeti.UMD

/-- A cube bound on a finite-exponent sequence space can be tested on its countable
coordinate subspaces. No restriction is imposed on the testing exponent. -/
theorem cubeBound_lp_iff_countable {ι 𝕜 E : Type*} [NormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] {p q : ℝ≥0∞} [Fact (1 ≤ q)]
    (hq : q ≠ ∞) {C : ℝ≥0} :
    CubeBound 𝕜 (lp (fun _ : ι ↦ E) q) p C ↔
      ∀ s : Set ι, s.Countable → CubeBound 𝕜 (lp (fun _ : s ↦ E) q) p C := by
  classical
  constructor
  · intro h s _
    exact h.of_linearIsometry
      (LinearIsometry.lpExtendByZero q 𝕜 E ⟨Subtype.val, Subtype.val_injective⟩)
  · intro h
    refine cubeBound_iff.mpr fun n v c hc ↦ ?_
    let s : Set ι := ⋃ k, ⋃ a, {i | v k a i ≠ 0}
    have hs : s.Countable := Set.countable_iUnion fun k ↦
      Set.countable_iUnion fun a ↦ (v k a).countable_dsupport hq
    let w (k : ℕ) (a : Fin k → Bool) : lp (fun _ : s ↦ E) q :=
      ⟨fun i ↦ v k a i, (lp.memℓp (v k a)).comp_injective Subtype.val_injective⟩
    let J := LinearIsometry.lpExtendByZero q 𝕜 E
      (⟨Subtype.val, Subtype.val_injective⟩ : s ↪ ι)
    have hw (k : ℕ) (a : Fin k → Bool) : J (w k a) = v k a := by
      ext i
      by_cases hi : i ∈ s
      · exact LinearIsometry.lpExtendByZero_apply q 𝕜 E _ (w k a) ⟨i, hi⟩
      · have hv : v k a i = 0 := by
          by_contra hv
          exact hi (Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨a, hv⟩⟩)
        exact (LinearIsometry.lpExtendByZero_apply_eq_zero q 𝕜 E _ (w k a)
          (j := i) (by simpa using hi)).trans hv.symm
    have hmap (z : (k : ℕ) → (Fin k → Bool) → lp (fun _ : s ↦ E) q) :
        paleyWalshCube 0 (fun k a ↦ J (z k a)) n = fun a ↦ J (paleyWalshCube 0 z n a) := by
      funext a
      simp only [map_paleyWalshCube, map_zero]
    have hb := cubeBound_iff.mp (h s hs) n w c hc
    rw [← J.eLpNorm_comp (paleyWalshCube 0 (fun k a ↦ c k • w k a) n) p _,
      ← J.eLpNorm_comp (paleyWalshCube 0 w n) p _, ← hmap, ← hmap] at hb
    simpa only [J.map_smul, hw] using hb

variable {𝕜 ι : Type*} [NormedField 𝕜] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace 𝕜 (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At the matching finite exponent, a constant is admissible on an arbitrary ℓᵖ direct sum
exactly when it is admissible on each coordinate space. -/
@[simp]
theorem cubeBound_lp_iff (hp : p ≠ ∞) {C : ℝ≥0} :
    CubeBound 𝕜 (lp E p) p C ↔ ∀ i, CubeBound 𝕜 (E i) p C := by
  classical
  constructor
  · intro h i
    let T : E i →ₗᵢ[𝕜] lp E p :=
      { toLinearMap := lp.lsingle p i
        norm_map' := lp.norm_single (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) i }
    exact h.of_linearIsometry T
  · intro h
    rw [cubeBound_iff]
    intro n v c hc
    have hcoord (w : (k : ℕ) → (Fin k → Bool) → lp E p) (i : ι) :
        (fun a ↦ paleyWalshCube (0 : lp E p) w n a i) =
          paleyWalshCube 0 (fun k a ↦ w k a i) n := by
      funext a
      simpa only [map_zero, lp.evalₗ_apply] using
        map_paleyWalshCube (lp.evalₗ (𝕜 := 𝕜) E p i) 0 w n a
    exact eLpNorm_lp_le_mul_of_forall_coordinate _ _ hp fun i ↦ by
      simpa only [hcoord, FunLike.coe_smul, Pi.smul_apply] using
        cubeBound_iff.mp (h i) n (fun k a ↦ v k a i) c hc

/-- The optimal cube constant of an arbitrary ℓᵖ direct sum, at the matching finite exponent,
is the supremum of its coordinate constants. This includes infinite constants and empty
index sets. -/
@[simp]
theorem beta_lp (hp : p ≠ ∞) : beta 𝕜 (lp E p) p = ⨆ i, beta 𝕜 (E i) p := by
  refine le_antisymm ?_ (le_beta_iff.mpr fun C h ↦ ?_)
  · by_cases htop : (⨆ i, beta 𝕜 (E i) p) = ∞
    · simp [htop]
    have hbound : CubeBound 𝕜 (lp E p) p (⨆ i, beta 𝕜 (E i) p).toNNReal := by
      apply (cubeBound_lp_iff hp).mpr
      intro i
      apply cubeBound_iff_beta_le.mpr
      rw [ENNReal.coe_toNNReal htop]
      exact le_iSup (fun i ↦ beta 𝕜 (E i) p) i
    simpa only [ENNReal.coe_toNNReal htop] using hbound.beta_le
  · exact iSup_le fun i ↦ ((cubeBound_lp_iff hp).mp h i).beta_le

end TauCeti.UMD

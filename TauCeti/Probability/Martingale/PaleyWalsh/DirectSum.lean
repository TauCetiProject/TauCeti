/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Function.LpSeminorm.DirectSum
public import TauCeti.Probability.Martingale.PaleyWalsh.Basic
import TauCeti.MeasureTheory.Function.LpSeminorm.Comp

/-!
# Paley–Walsh transform bounds on ℓᵖ direct sums

At the matching finite exponent, a finite deterministic Paley–Walsh transform has a given
bound on an ℓᵖ direct sum exactly when it has that bound on every coordinate space. The
coordinate spaces and their index set are arbitrary. The transform may act on the initial
value as well as the differences, and its coefficients need not be signs or contractions.

The forward norm estimate sums the pth powers of the coordinate estimates. Conversely,
each coordinate embeds isometrically by a single-coordinate vector. Only the finite observed
bit prefix needs to be a.e. measurable; independence and fairness of the bits are unnecessary.
In particular, these results apply to the uniform cubes used to test unconditional
martingale difference bounds.

## References

* T. Hytönen, J. van Neerven, M. Veraar and L. Weis, *Analysis in Banach Spaces I*,
  §4.2, pp. 291–294.
-/

open MeasureTheory
open scoped ENNReal

public section

namespace TauCeti

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {r : ℕ → Ω → Bool}
  {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- At the matching finite exponent, the pth power of a terminal Paley–Walsh seminorm in an
arbitrary ℓᵖ direct sum is the sum of the coordinate pth powers. -/
theorem eLpNorm_paleyWalshProcess_lp_rpow_eq_tsum (hp : p ≠ ∞)
    (x : lp E p) (v : (k : ℕ) → (Fin k → Bool) → lp E p) (n : ℕ)
    (hr : AEMeasurable (bitPrefix r n) μ) :
    eLpNorm (paleyWalshProcess r x v n) p μ ^ p.toReal =
      ∑' i, eLpNorm (paleyWalshProcess r (x i) (fun k e ↦ v k e i) n) p μ ^ p.toReal := by
  obtain ⟨f, hf⟩ := exists_paleyWalshProcess_natCast_eq_comp_bitPrefix r x v n
  have hcoord (i : ι) : paleyWalshProcess r (x i) (fun k e ↦ v k e i) n =
      (fun a ↦ f a i) ∘ bitPrefix r n := by
    ext ω
    simp only [Function.comp_apply]
    have hω := congrFun hf ω
    simp only [Function.comp_apply] at hω
    rw [← hω]
    simp only [paleyWalshProcess_apply, FunLike.coe_add, Pi.add_apply, FunLike.coe_sum,
      Finset.sum_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    simp only [paleyWalshIncrement_apply]
    split <;> simp only [FunLike.coe_neg, Pi.neg_apply]
  simp_rw [hf, hcoord, ← eLpNorm_map_measure .of_discrete hr]
  exact eLpNorm_lp_rpow_eq_tsum hp f

variable {𝕜 : Type*} [NormedRing 𝕜] [∀ i, Module 𝕜 (E i)]
  [∀ i, IsBoundedSMul 𝕜 (E i)]

/-- A fixed finite deterministic Paley–Walsh transform has bound `C` on an ℓᵖ direct sum
if and only if it has bound `C` on each coordinate space. The initial value has its own
coefficient, and all coefficients are arbitrary. The bits may have any joint law. -/
theorem paleyWalshProcess_transform_bound_iff_forall_coordinate (hp : p ≠ ∞)
    (n : ℕ) (hr : AEMeasurable (bitPrefix r n) μ) (c₀ : 𝕜) (c : ℕ → 𝕜) (C : ℝ≥0∞) :
    (∀ (x : lp E p) (v : (k : ℕ) → (Fin k → Bool) → lp E p),
      eLpNorm (paleyWalshProcess r (c₀ • x) (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r x v n) p μ) ↔
    ∀ (i : ι) (x : E i) (v : (k : ℕ) → (Fin k → Bool) → E i),
      eLpNorm (paleyWalshProcess r (c₀ • x) (fun k e ↦ c k • v k e) n) p μ ≤
        C * eLpNorm (paleyWalshProcess r x v n) p μ := by
  classical
  constructor
  · intro h i x v
    let L := lp.lsingle (𝕜 := 𝕜) (E := E) p i
    have hmap (z : E i) (w : (k : ℕ) → (Fin k → Bool) → E i) :
        paleyWalshProcess r (L z) (fun k e ↦ L (w k e)) n =
          L ∘ paleyWalshProcess r z w n := by
      funext ω
      simp only [Function.comp_apply, paleyWalshProcess_apply, map_add, map_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro k _
      simp only [paleyWalshIncrement_apply]
      split <;> simp
    have hnorm (z : E i) (w : (k : ℕ) → (Fin k → Bool) → E i) :
        eLpNorm (paleyWalshProcess r (L z) (fun k e ↦ L (w k e)) n) p μ =
          eLpNorm (paleyWalshProcess r z w n) p μ := by
      rw [hmap]
      simpa only [Function.comp_def, L, lp.lsingle_apply] using
        (lp.isometry_single (E := E) (p := p) i).eLpNorm_comp_of_map_zero
          (lp.single_zero p i) (paleyWalshProcess r z w n) p μ
    simpa only [← map_smul, hnorm] using h (L x) (fun k e ↦ L (v k e))
  · intro h x v
    have hr' : 0 < p.toReal := ENNReal.toReal_pos
      (zero_lt_one.trans_le (Fact.out : 1 ≤ p)).ne' hp
    rw [← ENNReal.rpow_le_rpow_iff hr', ENNReal.mul_rpow_of_nonneg _ _ hr'.le,
      eLpNorm_paleyWalshProcess_lp_rpow_eq_tsum hp _ _ n hr,
      eLpNorm_paleyWalshProcess_lp_rpow_eq_tsum hp _ _ n hr,
      ← ENNReal.tsum_mul_left]
    exact tsum_le_tsum fun i ↦ by
      rw [← ENNReal.mul_rpow_of_nonneg _ _ hr'.le]
      simpa only [FunLike.coe_smul, Pi.smul_apply] using
        ENNReal.rpow_le_rpow (h i (x i) (fun k e ↦ v k e i)) hr'.le

end TauCeti

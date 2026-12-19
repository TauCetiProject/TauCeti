/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.GaussMap.Transfer
public import TauCeti.Dynamics.Ergodic.GaussMap
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Integration against the Gauss transfer

The inverse branches tile the initial interval by disjoint half-open strips. A substitution
on each strip gives the duality between Lebesgue density transfer and composition with the
Gauss map. We use open intervals when identifying the inverse, since the map terminates at
reciprocal endpoints.
-/

@[expose] public section

open Set Filter Topology MeasureTheory

namespace TauCeti.Gauss

/-- Integrals over the half-open Gauss inverse-branch intervals sum to the
integral over (0,1]. Each reciprocal endpoint belongs to the branch on its left. -/
theorem hasSum_integral_branches (g : ℝ → ℝ) (hg : IntegrableOn g (Ioc 0 1)) :
    HasSum (fun n : ℕ ↦ ∫ y in Ioc (1 / ((n : ℝ)+2)) (1 / ((n : ℝ)+1)), g y)
      (∫ y in Ioc 0 1, g y) := by
  let S (n : ℕ) := Ioc (1 / ((n : ℝ)+2)) (1 / ((n : ℝ)+1))
  have hdis {i j : ℕ} (hij : i < j) : Disjoint (S i) (S j) := by
    apply Set.disjoint_left.mpr
    intro y hi hj
    have hden : (i : ℝ) + 2 ≤ (j : ℝ) + 1 := by exact_mod_cast (show i + 2 ≤ j + 1 by omega)
    have hle := one_div_le_one_div_of_le (by positivity : 0 < (i : ℝ)+2) hden
    exact (not_lt_of_ge (hj.2.trans hle)) hi.1
  have hunion : (⋃ n, S n) = Ioc 0 1 := by
    ext y
    constructor
    · intro hy
      obtain ⟨n, hn⟩ := mem_iUnion.mp hy
      exact ⟨lt_trans (by positivity) hn.1, hn.2.trans ((div_le_one (by positivity)).mpr
        (by linarith [Nat.cast_nonneg (α := ℝ) n]))⟩
    · intro hy
      have h1 : 1 ≤ ⌊1 / y⌋₊ := Nat.le_floor (by simpa using (one_le_div hy.1).mpr hy.2)
      let n := ⌊1 / y⌋₊ - 1
      have hn : n + 1 = ⌊1 / y⌋₊ := by dsimp [n]; omega
      have he : (n : ℝ) + 1 = (⌊1 / y⌋₊ : ℝ) := by exact_mod_cast hn
      refine mem_iUnion.mpr ⟨n, ?_⟩
      constructor
      · apply (one_div_lt (by positivity) hy.1).mpr
        linarith [Nat.lt_floor_add_one (1 / y)]
      · apply (le_one_div hy.1 (by positivity)).mpr
        rw [he]
        exact Nat.floor_le (one_div_nonneg.mpr hy.1.le)
  have hd : Pairwise (fun i j ↦ Disjoint (S i) (S j)) :=
    fun _ _ h ↦ h.lt_or_gt.elim (fun hlt ↦ hdis hlt) (fun hgt ↦ (hdis hgt).symm)
  have h := hasSum_integral_iUnion (fun n : ℕ ↦ (measurableSet_Ioc : MeasurableSet (S n))) hd
    (show IntegrableOn g (⋃ n, S n) by rwa [hunion])
  rw [← hunion]
  exact h

/-- Substitution on a decreasing inverse branch of the Gauss map, with the positive Jacobian.
Lebesgue measure ignores both endpoints, so either branch uses the same half-open convention. -/
theorem integral_branch_change (n : ℕ) (g : ℝ → ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, g (v n x) / ((n : ℝ) + 1 + x) ^ 2) =
      ∫ y in Ioc (1 / ((n : ℝ) + 2)) (1 / ((n : ℝ) + 1)), g y := by
  have hd (x : ℝ) (hx : 0 ≤ x) :
      HasDerivAt (v n) (-1 / ((n : ℝ) + 1 + x) ^ 2) x := by
    have hlin : HasDerivAt (fun z : ℝ ↦ (n : ℝ) + 1 + z) 1 x := by
      exact (hasDerivAt_id' x).const_add ((n : ℝ)+1)
    have hp : 0 < (n : ℝ) + 1 + x := by positivity
    unfold v
    simp only [one_div]
    exact hlin.inv hp.ne'
  have h := integral_Icc_deriv_smul_of_deriv_nonpos (f := v n)
    (f' := fun x ↦ -1 / ((n : ℝ) + 1 + x) ^ 2) (g := g)
    (fun x hx ↦ (hd x hx.1).continuousAt.continuousWithinAt)
    (fun x hx ↦ hd x hx.1.le)
    (fun x _ ↦ div_nonpos_of_nonpos_of_nonneg (by norm_num) (sq_nonneg _))
    (show (0 : ℝ) ≤ 1 by norm_num)
  have hneg (x : ℝ) :
      (-1 / ((n : ℝ) + 1 + x) ^ 2) • g (v n x) = -(g (v n x) / ((n : ℝ) + 1 + x) ^ 2) := by
    rw [smul_eq_mul, div_eq_mul_inv, div_eq_mul_inv]
    ring
  simp_rw [hneg] at h
  rw [integral_neg, neg_inj] at h
  have h1 : v n 1 = 1 / ((n : ℝ) + 2) := by unfold v; ring_nf
  have h0 : v n 0 = 1 / ((n : ℝ) + 1) := by simp [v]
  simpa only [integral_Icc_eq_integral_Ioc, h1, h0] using h

private theorem dual_branch (n : ℕ) (f ψ : ℝ → ℝ) :
    (∫ x in Ioc (0 : ℝ) 1, ψ x * branch f n x) =
      ∫ y in Ioc (1 / ((n : ℝ)+2)) (1 / ((n : ℝ)+1)), ψ (gaussMap y) * f y := by
  rw [← integral_branch_change n (fun y ↦ ψ (gaussMap y) * f y)]
  rw [← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1)),
    ← setIntegral_congr_set (Ioo_ae_eq_Ioc (μ := volume) (a := (0 : ℝ)) (b := 1))]
  apply setIntegral_congr_fun measurableSet_Ioo
  intro x hx
  have he : gaussMap (v n x) = x := by
    simpa [v, one_div] using gaussMap_inv_intCast_add ((n:ℤ)+1)
      (show x ∈ Ico (0 : ℝ) 1 from ⟨hx.1.le, hx.2⟩)
  dsimp only
  rw [he, branch, mul_div_assoc]

private theorem dual_hasSum {f ψ : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hψ : Measurable ψ)
    {C : ℝ} (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖ψ x‖ ≤ C) :
    HasSum (fun n ↦ ∫ x in Ioc (0 : ℝ) 1, ψ x * branch f n x)
      (∫ x in Ioc (0 : ℝ) 1, ψ x * gaussDensityTransfer f x) := by
  obtain ⟨B, hB, h⟩ := branch_bound hf
  have hc : 0 ≤ C := (norm_nonneg _).trans (hb 0 (by simp))
  refine hasSum_integral_of_dominated_convergence (F := fun n x ↦ ψ x * branch f n x)
    (fun n _ ↦ C * B n) ?_ ?_ (Eventually.of_forall fun _ ↦ hB.mul_left C)
    (integrable_const _) ?_
  · intro n
    exact hψ.aestronglyMeasurable.mul
      (((continuousOn_branch hf n).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    rw [norm_mul]
    exact mul_le_mul (hb x (Ioc_subset_Icc_self hx)) (h n x (Ioc_subset_Icc_self hx))
      (norm_nonneg _) hc
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    exact (summable_branch hf (Ioc_subset_Icc_self hx)).hasSum.mul_left (ψ x)

/-- Integrating a bounded Borel observable after one step equals integrating it against the
transferred density. -/
theorem density_duality {f ψ : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1)) (hψ : Measurable ψ)
    {C : ℝ} (hb : ∀ x ∈ Icc (0 : ℝ) 1, ‖ψ x‖ ≤ C) :
    (∫ x in Ioc (0 : ℝ) 1, ψ x * gaussDensityTransfer f x) =
      ∫ y in Ioc (0 : ℝ) 1, ψ (gaussMap y) * f y := by
  have h := dual_hasSum hf hψ hb
  simp_rw [dual_branch] at h
  apply h.unique
  apply hasSum_integral_branches
  have hi : IntegrableOn f (Ioc 0 1) := hf.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  refine (hi.norm.const_mul C).mono' ((hψ.comp measurable_gaussMap).aestronglyMeasurable.mul
    hi.aestronglyMeasurable) ?_
  exact Eventually.of_forall fun x ↦ by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hb _ (Ico_subset_Icc_self (gaussMap_mem_Ico x)))
      (norm_nonneg _)

end TauCeti.Gauss

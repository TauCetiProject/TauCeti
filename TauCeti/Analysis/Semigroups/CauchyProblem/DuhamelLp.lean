/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Analysis.Semigroups.CauchyProblem.Inhomogeneous
public import TauCeti.MeasureTheory.Function.Lp.Norm
import TauCeti.Topology.MetricSpace.Pseudo.Basic

/-!
# Lp forcing for strongly continuous semigroups

The Duhamel integral is uniformly Lipschitz in the time-`Lp` forcing on a fixed
finite interval, with constant given by the operator bound on that interval times the
finite-measure Hölder factor. In `L²` the latter is the square root of the interval length.
-/

public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace TauCeti.Semigroups

variable {T : ℝ}

/-- The difference of two Duhamel responses to `Lp` forces on a finite interval is bounded
by the `Lp` norm of the forcing difference times the operator bound and Hölder factor. -/
theorem StronglyContinuousSemigroup.norm_duhamel_sub_le {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : StronglyContinuousSemigroup E)
    {M : ℝ} (hM : ∀ τ ∈ Icc 0 T, ‖S.realOperator τ‖ ≤ M) {q : ℝ≥0∞} [Fact (1 ≤ q)]
    (F G : Lp E q (volume.restrict (Ioc 0 T))) {t : ℝ} (ht : t ∈ Icc 0 T) :
    ‖S.duhamel F t - S.duhamel G t‖ ≤ M * T ^ (1 - 1 / q.toReal) * ‖F - G‖ := by
  have hT := ht.1.trans ht.2
  have hM₀ := (norm_nonneg (S.realOperator 0)).trans (hM 0 ⟨le_rfl, hT⟩)
  have hsub : Ioc (0 : ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc le_rfl ht.2
  have hF : IntegrableOn F (Ioc 0 T) := (Lp.memLp F).integrable Fact.out
  have hG : IntegrableOn G (Ioc 0 T) := (Lp.memLp G).integrable Fact.out
  have hD : IntegrableOn (F - G : Lp E q (volume.restrict (Ioc 0 T))) (Ioc 0 T) :=
    (Lp.memLp (F - G)).integrable Fact.out
  have hEq : S.duhamel (F - G : Lp E q (volume.restrict (Ioc 0 T))) t =
      S.duhamel F t - S.duhamel G t := by
    rw [← S.duhamel_sub (hF.mono_set hsub) (hG.mono_set hsub)]
    exact S.duhamel_congr_ae (ae_restrict_of_ae_restrict_of_subset hsub (Lp.coeFn_sub F G))
  rw [← hEq]
  calc
    _ ≤ M * ∫ s in Ioc 0 t, ‖(F - G : Lp E q (volume.restrict (Ioc 0 T))) s‖ :=
      S.norm_duhamel_le (fun τ hτ ↦ hM τ ⟨hτ.1, hτ.2.trans ht.2⟩) (hD.mono_set hsub)
    _ ≤ M * ∫ s in Ioc 0 T, ‖(F - G : Lp E q (volume.restrict (Ioc 0 T))) s‖ :=
      mul_le_mul_of_nonneg_left (integral_mono_measure (Measure.restrict_mono hsub le_rfl)
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hD.norm) hM₀
    _ ≤ M * T ^ (1 - 1 / q.toReal) * ‖F - G‖ := by
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ hM₀
      simpa only [Measure.restrict_apply_univ, Real.volume_Ioc, sub_zero, ← ENNReal.toReal_rpow,
        ENNReal.toReal_ofReal hT] using Lp.integral_norm_le_mul_norm (F - G)

/-- Convergence of `Lp` forcing for a semigroup bounded on the time interval implies uniform
convergence of the Duhamel paths on the closed time interval. -/
theorem StronglyContinuousSemigroup.tendstoUniformlyOn_duhamel_of_tendsto {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (S : StronglyContinuousSemigroup E)
    {M : ℝ} (hM : ∀ τ ∈ Icc 0 T, ‖S.realOperator τ‖ ≤ M)
    {q : ℝ≥0∞} [Fact (1 ≤ q)] {J : Type*} {l : Filter J}
    {F : Lp E q (volume.restrict (Ioc 0 T))} {G : J → Lp E q (volume.restrict (Ioc 0 T))}
    (hG : Tendsto G l (𝓝 F)) : TendstoUniformlyOn
      (fun n ↦ S.duhamel (G n)) (S.duhamel F) l (Icc 0 T) := by
  have h := (hG.sub_const F).norm.const_mul (M * T ^ (1 - 1 / q.toReal))
  have hz : Tendsto (fun n ↦ M * T ^ (1 - 1 / q.toReal) * ‖G n - F‖) l (𝓝 0) := by
    simpa only [sub_self, norm_zero, mul_zero, Function.comp_def] using h
  exact TauCeti.tendstoUniformlyOn_of_dist_le hz (.of_forall fun n t ht ↦ by
    rw [dist_eq_norm]
    exact S.norm_duhamel_sub_le hM (G n) F ht)

end TauCeti.Semigroups

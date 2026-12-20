/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import Mathlib.Topology.UniformSpace.UniformConvergence
import Mathlib.Analysis.LocallyConvex.WeakSpace
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.MeasureTheory.Function.Lp.Restriction
import TauCeti.MeasureTheory.Integral.IntervalIntegral.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.CauchySchwarz
import TauCeti.Topology.ContinuousMap.Ascoli

/-!
# Weak limits of square-integrable interval primitives

Testing weak velocity convergence against interval indicators identifies the primitive
of its limit, provided the positions converge pointwise. On a compact target constraint,
if the restricted `L²` velocity space is reflexive, a square-integrable velocity bound gives
a common subsequence with uniform convergence of positions and weak convergence of velocities.

## References

* J. Morgan and G. Tian, *Ricci Flow and the Poincaré Conjecture*, proof of Lemma 7.2.
* The reduced-action developments in `frenzymath/lean-eval-submissions` and
  `frenzymath/PoincareConjecture`.
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- If the primitives of weakly convergent `L²` velocities converge pointwise, the limit is
the primitive of the weak limit, based at the limiting left endpoint. -/
theorem eq_add_intervalIntegral_of_weak_velocity_limit
    {a b : ℝ} {u : ℕ → ℝ → E} {g : ℝ → E}
    {v : ℕ → Lp E 2 (volume.restrict (Icc a b))}
    {w : Lp E 2 (volume.restrict (Icc a b))}
    (hprimitive : ∀ n t, t ∈ Icc a b → u n t = u n a + ∫ s in a..t, v n s)
    (hpoint : ∀ t ∈ Icc a b, Tendsto (fun n ↦ u n t) atTop (𝓝 (g t)))
    (hweak : ∀ l : Lp E 2 (volume.restrict (Icc a b)) →L[ℝ] ℝ,
      Tendsto (fun n ↦ l (v n)) atTop (𝓝 (l w)))
    {t : ℝ} (ht : t ∈ Icc a b) : g t = g a + ∫ s in a..t, w s := by
  refine (SeparatingDual.eq_iff_forall_dual_eq (R := ℝ)).2 fun l ↦ ?_
  let test : Lp E 2 (volume.restrict (Icc a b)) →L[ℝ] E :=
    Set.setIntegralLp (Icc a t) (measure_lt_top _ _)
  have htest (q : Lp E 2 (volume.restrict (Icc a b))) :
      test q = ∫ s in a..t, q s := by
    dsimp only [test]
    rw [Set.setIntegralLp_apply,
      Measure.restrict_restrict_of_subset (Icc_subset_Icc_right ht.2),
      integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le ht.1]
  have hw := hweak (l.comp test)
  simp only [ContinuousLinearMap.comp_apply, htest] at hw
  have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
  have hsum := (l.continuous.continuousAt.tendsto.comp (hpoint a ha)).add hw
  have hsum' : Tendsto (fun n ↦ l (u n t)) atTop (𝓝 (l (g a + ∫ s in a..t, w s))) := by
    simpa only [Function.comp_apply, map_add, hprimitive _ _ ht] using hsum
  exact tendsto_nhds_unique (l.continuous.continuousAt.tendsto.comp (hpoint t ht)) hsum'

/-- Square-integrable integral paths in a fixed compact set, with uniformly bounded
velocities, have a common subsequence converging uniformly in position and weakly in velocity
when the velocity space is reflexive. -/
theorem exists_tendstoUniformlyOn_subseq_toWeakSpace_of_bounded_velocity
    {a b : ℝ} (hab : a ≤ b)
    (hreflexive : Function.Surjective
      (NormedSpace.inclusionInDoubleDual ℝ (Lp E 2 (volume.restrict (Icc a b)))))
    {K : Set E} (hK : IsCompact K)
    {u : ℕ → ℝ → E} {v : ℕ → Lp E 2 (volume.restrict (Icc a b))}
    (hu : ∀ n, MapsTo (u n) (Icc a b) K) (hbound : Bornology.IsBounded (range v))
    (hprimitive : ∀ n t, t ∈ Icc a b → u n t = u n a + ∫ s in a..t, v n s) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ (g : ℝ → E) (w : Lp E 2 (volume.restrict (Icc a b))),
      ContinuousOn g (Icc a b) ∧ MapsTo g (Icc a b) K ∧
      TendstoUniformlyOn (fun n ↦ u (φ n)) g atTop (Icc a b) ∧
      Tendsto (fun n ↦ toWeakSpace ℝ _ (v (φ n))) atTop (𝓝 (toWeakSpace ℝ _ w)) ∧
      ∀ t ∈ Icc a b, g t = g a + ∫ s in a..t, w s := by
  obtain ⟨C, hC⟩ := hbound.exists_norm_le
  have hmod (n : ℕ) (s : ℝ) (hs : s ∈ Icc a b) (t : ℝ) (ht : t ∈ Icc a b) (hst : s ≤ t) :
      dist (u n t) (u n s) ≤ Real.sqrt (t - s) * C := by
    have hv := MemLp.intervalIntegrable_of_Icc (Lp.memLp (v n)) (by norm_num) hab
    have hstint : IntervalIntegrable (v n) volume s t :=
      hv.mono_set (by simpa only [uIcc_of_le hst, uIcc_of_le hab] using Icc_subset_Icc hs.1 ht.2)
    have has : IntervalIntegrable (v n) volume a s :=
      hv.mono_set (by simpa only [uIcc_of_le hs.1, uIcc_of_le hab] using Icc_subset_Icc_right hs.2)
    rw [dist_eq_norm, hprimitive n t ht, hprimitive n s hs,
      ← intervalIntegral.integral_add_adjacent_intervals has hstint]
    simpa only [← add_assoc, add_sub_cancel_left] using
      (Lp.norm_intervalIntegral_le_sqrt_mul_norm (v n) hs ht hst).trans
        (mul_le_mul_of_nonneg_left (hC _ (mem_range_self n)) (Real.sqrt_nonneg _))
  have hρ : Tendsto (fun r : ℝ ↦ Real.sqrt r * C) (𝓝 0) (𝓝 0) := by
    simpa using (Real.continuous_sqrt.continuousAt (x := 0)).tendsto.mul_const C
  obtain ⟨ψ, hψ, g, hg, hlim⟩ :=
    exists_tendstoUniformlyOn_Icc_subseq_of_modulus hK hu hρ hmod
  have hbounded : Bornology.IsBounded (range (v ∘ ψ)) :=
    hbound.subset (range_comp_subset_range ψ v)
  obtain ⟨w, θ, hθ, hweak⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (𝕜 := ℝ) hreflexive hbounded
  have hgK : MapsTo g (Icc a b) K := fun t ht ↦
    hK.isClosed.mem_of_tendsto (hlim.tendsto_at ht) (Eventually.of_forall fun n ↦ hu (ψ n) ht)
  have hlim' : TendstoUniformlyOn (fun n ↦ u (ψ (θ n))) g atTop (Icc a b) :=
    fun U hU ↦ hθ.tendsto_atTop.eventually (hlim U hU)
  refine ⟨ψ ∘ θ, hψ.comp hθ, g, w, hg, hgK, hlim', hweak, fun t ht ↦ ?_⟩
  apply eq_add_intervalIntegral_of_weak_velocity_limit
    (fun n r hr ↦ hprimitive (ψ (θ n)) r hr) (fun r hr ↦ hlim'.tendsto_at hr) _ ht
  intro l
  simpa only [Function.comp_def, WeakSpace.pairing_apply_toWeakSpace_apply] using
    ((LinearMap.IsWeak.continuous_eval (WeakSpace.pairing ℝ _) l).continuousAt.tendsto.comp hweak)

end TauCeti

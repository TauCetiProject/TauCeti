/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
public import TauCeti.Topology.Semicontinuity.Sequences
import Mathlib.Analysis.InnerProductSpace.LinearMap
import TauCeti.Analysis.Convex.Uniform.Basic
import TauCeti.Analysis.InnerProductSpace.Continuous
import TauCeti.Analysis.LocallyConvex.WeakSpace.Norm
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Operator.DunfordPettis.Basic

/-!
# Minimizers of half the squared norm plus a weakly lower semicontinuous term

On a real or complex Hilbert space `E`, consider the functional `I h = ‖h‖ ^ 2 / 2 + Ψ h`, where
`Ψ : E → ℝ` is sequentially lower semicontinuous for the weak topology and satisfies
`M - ε * ‖h‖ ^ 2 ≤ Ψ h` for some `ε < 1 / 2`. Then `I` attains its infimum, and every minimizing
sequence has a subsequence that converges in norm to a minimizer.

The hypothesis on `Ψ` holds for `Ψ = Φ ∘ J` with `J` a compact operator into a seminormed space
and `Φ` lower semicontinuous, since `J` maps weakly convergent sequences to convergent ones. This
case contains the functional whose minimizers are the maximum a posteriori (MAP) estimators of a
Bayesian inverse problem with a Gaussian prior and potential `Φ`: there `E` is the Cameron–Martin
space of the prior and `J` its compact embedding or, for a centred Gaussian prior with covariance
`C` on a Hilbert space `H`, `E = H` and `J` is the square root of `C`.

The minimizer need not be unique, and the limit of a minimizing subsequence need not be a
minimizer given in advance.

## Main results

* `TauCeti.tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_sq_div_two_add`: weak convergence
  together with convergence of the values of `I` implies convergence in norm.
* `TauCeti.exists_subseq_tendsto_norm_sq_div_two_add_eq`: a minimizing sequence of `I` has a
  subsequence converging in norm to a minimizer.
* `TauCeti.exists_forall_norm_sq_div_two_add_le`: `I` attains its infimum.
* `TauCeti.exists_minimizer_mapFunctional`: both statements for `Ψ = Φ ∘ J`, with `J` compact and
  `Φ` lower semicontinuous.

## References

* A. M. Stuart, Inverse problems: a Bayesian perspective, *Acta Numerica* 19 (2010), 451–559,
  (5.3), p. 510, and Theorem 5.4, p. 514.
-/

public section

open Filter Topology
open scoped InnerProductSpace

namespace TauCeti

variable {𝕜 E : Type*} [RCLike 𝕜]

/-- Suppose that `u` converges weakly to `x` in a seminormed inner product space, that `Ψ (u i)`
eventually exceeds every `c < Ψ x`, and that `‖u i‖ ^ 2 / 2 + Ψ (u i)` tends to
`‖x‖ ^ 2 / 2 + Ψ x`. Then `u` converges to `x` in norm. -/
theorem tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_sq_div_two_add
    [SeminormedAddCommGroup E] [InnerProductSpace 𝕜 E] {ι : Type*} {l : Filter ι} {u : ι → E}
    {x : E} {Ψ : E → ℝ}
    (hu : Tendsto (fun i ↦ toWeakSpace 𝕜 E (u i)) l (𝓝 (toWeakSpace 𝕜 E x)))
    (hΨ : ∀ c < Ψ x, ∀ᶠ i in l, c < Ψ (u i))
    (hI : Tendsto (fun i ↦ ‖u i‖ ^ 2 / 2 + Ψ (u i)) l (𝓝 (‖x‖ ^ 2 / 2 + Ψ x))) :
    Tendsto u l (𝓝 x) := by
  have hinner : Tendsto (fun i ↦ RCLike.re ⟪x, u i⟫_𝕜) l (𝓝 (‖x‖ ^ 2)) := by
    rw [← inner_self_eq_norm_sq (𝕜 := 𝕜)]
    exact (RCLike.continuous_re.tendsto _).comp
      (tendsto_toWeakSpace_iff_forall_eval_tendsto.1 hu (innerSL 𝕜 x))
  -- `‖u i - x‖ ^ 2 = ‖u i‖ ^ 2 - 2 re ⟪x, u i⟫ + ‖x‖ ^ 2` is eventually below every `δ ^ 2 > 0`.
  refine Metric.tendsto_nhds.2 fun δ hδ ↦ ?_
  have hδ' : 0 < δ ^ 2 := by positivity
  filter_upwards [hΨ (Ψ x - δ ^ 2 / 8) (by linarith),
    hI.eventually_lt_const (show _ < ‖x‖ ^ 2 / 2 + Ψ x + δ ^ 2 / 8 by linarith),
    hinner.eventually_const_lt (show ‖x‖ ^ 2 - δ ^ 2 / 8 < _ by linarith)] with i h₁ h₂ h₃
  refine lt_of_pow_lt_pow_left₀ 2 hδ.le ?_
  rw [dist_eq_norm, norm_sub_sq (𝕜 := 𝕜), inner_re_symm]
  linarith

section Hilbert

variable [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]

/-- **Minimizing sequences subconverge in norm.** Let `Ψ` be a function on a Hilbert space that is
weakly sequentially lower semicontinuous, with `M - ε * ‖h‖ ^ 2 ≤ Ψ h` for some `ε < 1 / 2`. If
`m` is a lower bound of `‖h‖ ^ 2 / 2 + Ψ h` and the values along `v` tend to `m`, then a
subsequence of `v` converges in norm to a point where the value `m` is attained. -/
theorem exists_subseq_tendsto_norm_sq_div_two_add_eq {Ψ : E → ℝ}
    (hΨ : SeqLowerSemicontinuous fun w : WeakSpace 𝕜 E ↦ Ψ ((toWeakSpace 𝕜 E).symm w))
    {ε M : ℝ} (hε : ε < 1 / 2) (hlow : ∀ h, M - ε * ‖h‖ ^ 2 ≤ Ψ h) {m : ℝ}
    (hm : ∀ h, m ≤ ‖h‖ ^ 2 / 2 + Ψ h) {v : ℕ → E}
    (hv : Tendsto (fun n ↦ ‖v n‖ ^ 2 / 2 + Ψ (v n)) atTop (𝓝 m)) :
    ∃ (φ : ℕ → ℕ) (h : E), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 h) ∧
      ‖h‖ ^ 2 / 2 + Ψ h = m := by
  -- The lower bound on `Ψ` makes `v` bounded, so a subsequence converges weakly.
  have hbdd : Bornology.IsBounded (Set.range v) := by
    obtain ⟨B, hB⟩ := hv.bddAbove_range
    refine (isBounded_iff_forall_norm_le).2 ⟨√((B - M) / (1 / 2 - ε)), ?_⟩
    rintro _ ⟨n, rfl⟩
    refine Real.le_sqrt_of_sq_le ((le_div_iff₀ (by linarith)).2 ?_)
    linarith [hB ⟨n, rfl⟩, hlow (v n)]
  obtain ⟨h, φ, hφ, hlim⟩ := tendsto_subseq_toWeakSpace_of_isBounded
    (surjective_inclusionInDoubleDual_of_innerProductSpace (𝕜 := 𝕜)) hbdd
  have hval := hv.comp hφ.tendsto_atTop
  -- The functional is weakly sequentially lower semicontinuous, so the weak limit attains `m`.
  have hlsc := ((ContinuousLinearMap.id 𝕜 E).lowerSemicontinuous_comp_norm_comp_toWeakSpace_symm
    (g := fun r ↦ r ^ 2 / 2) (fun a ha b _ hab ↦
      div_le_div_of_nonneg_right (pow_le_pow_left₀ ha hab 2) zero_le_two)
    (by fun_prop : Continuous fun r : ℝ ↦ r ^ 2 / 2).lowerSemicontinuous).seqLowerSemicontinuous
  have heq : ‖h‖ ^ 2 / 2 + Ψ h = m := by
    refine le_antisymm ?_ (hm h)
    simpa using (hlsc.add hΨ).le_of_tendsto hlim (by simpa [Function.comp_def] using hval)
  refine ⟨φ, h, hφ, ?_, heq⟩
  refine tendsto_of_tendsto_toWeakSpace_of_tendsto_norm_sq_div_two_add (𝕜 := 𝕜) (Ψ := Ψ) hlim
    (fun c hc ↦ ?_) (heq ▸ hval)
  simpa using hΨ.eventually_lt hlim (y := c) (by simpa using hc)

/-- **Existence of a minimizer.** Let `Ψ` be a function on a Hilbert space that is weakly
sequentially lower semicontinuous, with `M - ε * ‖h‖ ^ 2 ≤ Ψ h` for some `ε < 1 / 2`. Then
`‖h‖ ^ 2 / 2 + Ψ h` attains its infimum. -/
theorem exists_forall_norm_sq_div_two_add_le {Ψ : E → ℝ}
    (hΨ : SeqLowerSemicontinuous fun w : WeakSpace 𝕜 E ↦ Ψ ((toWeakSpace 𝕜 E).symm w))
    {ε M : ℝ} (hε : ε < 1 / 2) (hlow : ∀ h, M - ε * ‖h‖ ^ 2 ≤ Ψ h) :
    ∃ h, ∀ k, ‖h‖ ^ 2 / 2 + Ψ h ≤ ‖k‖ ^ 2 / 2 + Ψ k := by
  have hbdd : BddBelow (Set.range fun h ↦ ‖h‖ ^ 2 / 2 + Ψ h) := by
    refine ⟨M, ?_⟩
    rintro _ ⟨h, rfl⟩
    have := mul_nonneg (sub_nonneg.2 hε.le) (sq_nonneg ‖h‖)
    linarith [hlow h]
  obtain ⟨a, -, ha, hmem⟩ := exists_seq_tendsto_sInf (Set.range_nonempty _) hbdd
  choose v hv using hmem
  obtain ⟨-, h, -, -, heq⟩ := exists_subseq_tendsto_norm_sq_div_two_add_eq hΨ hε hlow
    (fun h ↦ csInf_le hbdd ⟨h, rfl⟩) (v := v) (by simpa only [hv] using ha)
  exact ⟨h, fun k ↦ heq.trans_le (csInf_le hbdd ⟨k, rfl⟩)⟩

/-- **The MAP functional has a minimizer, and minimizing sequences subconverge.** Let `J` be a
compact operator from a Hilbert space to a seminormed space and `Φ` a lower semicontinuous function
with `M - ε * ‖x‖ ^ 2 ≤ Φ x` for some `ε` such that `ε * ‖J‖ ^ 2 < 1 / 2`. Then
`‖h‖ ^ 2 / 2 + Φ (J h)` attains its infimum, and every sequence along which it tends to its minimum
has a subsequence that converges in norm to a minimizer, not necessarily the given one. -/
theorem exists_minimizer_mapFunctional {X : Type*} [SeminormedAddCommGroup X] [NormedSpace 𝕜 X]
    (J : E →L[𝕜] X) (hJ : IsCompactOperator J) (Φ : X → ℝ) (hΦ : LowerSemicontinuous Φ)
    (hlow : ∃ ε M : ℝ, ε * ‖J‖ ^ 2 < 1 / 2 ∧ ∀ x, M - ε * ‖x‖ ^ 2 ≤ Φ x) :
    (∃ h : E, ∀ k, ‖h‖ ^ 2 / 2 + Φ (J h) ≤ ‖k‖ ^ 2 / 2 + Φ (J k)) ∧
      ∀ h₀ : E, (∀ k, ‖h₀‖ ^ 2 / 2 + Φ (J h₀) ≤ ‖k‖ ^ 2 / 2 + Φ (J k)) →
        ∀ v : ℕ → E, Tendsto (fun n ↦ ‖v n‖ ^ 2 / 2 + Φ (J (v n))) atTop
            (𝓝 (‖h₀‖ ^ 2 / 2 + Φ (J h₀))) →
          ∃ (φ : ℕ → ℕ) (h : E), StrictMono φ ∧ Tendsto (v ∘ φ) atTop (𝓝 h) ∧
            ∀ k, ‖h‖ ^ 2 / 2 + Φ (J h) ≤ ‖k‖ ^ 2 / 2 + Φ (J k) := by
  obtain ⟨ε, M, hε, hM⟩ := hlow
  -- `J` maps weakly convergent sequences to convergent ones. The theorem used for this needs a
  -- normed target, so we pass through the separation quotient of `X`.
  have hseq : SeqContinuous fun w : WeakSpace 𝕜 E ↦ J ((toWeakSpace 𝕜 E).symm w) := by
    intro u w hu
    have hJ' : IsCompactOperator (SeparationQuotient.mkCLM 𝕜 X ∘L J) :=
      hJ.clm_comp (SeparationQuotient.mkCLM 𝕜 X)
    exact SeparationQuotient.isInducing_mk.tendsto_nhds_iff.2
      (ContinuousLinearMap.isDunfordPettis_def.1 hJ'.isDunfordPettis
        (x := fun n ↦ (toWeakSpace 𝕜 E).symm (u n)) (by simpa using hu))
  have hΨ : SeqLowerSemicontinuous fun w : WeakSpace 𝕜 E ↦ Φ (J ((toWeakSpace 𝕜 E).symm w)) :=
    hΦ.seqLowerSemicontinuous.comp_seqContinuous hseq
  have hε' : max ε 0 * ‖J‖ ^ 2 < 1 / 2 := by
    rcases max_cases ε 0 with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact hε
    · norm_num
  have hlow' (h : E) : M - max ε 0 * ‖J‖ ^ 2 * ‖h‖ ^ 2 ≤ Φ (J h) := by
    refine le_trans ?_ (hM (J h))
    rw [mul_assoc, ← mul_pow]
    gcongr
    · exact le_max_left _ _
    · exact J.le_opNorm h
  refine ⟨exists_forall_norm_sq_div_two_add_le (𝕜 := 𝕜) hΨ hε' hlow', fun h₀ hh₀ v hv ↦ ?_⟩
  obtain ⟨φ, h, hφ, hlim, heq⟩ :=
    exists_subseq_tendsto_norm_sq_div_two_add_eq (𝕜 := 𝕜) hΨ hε' hlow' hh₀ hv
  exact ⟨φ, h, hφ, hlim, fun k ↦ heq.trans_le (hh₀ k)⟩

end Hilbert

end TauCeti

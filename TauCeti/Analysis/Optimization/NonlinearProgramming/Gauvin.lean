/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.NonlinearProgramming.KKTMultiplier
public import TauCeti.Analysis.Optimization.NonlinearProgramming.FritzJohn

/-!
# Gauvin's theorem and uniqueness of the multiplier under LICQ

For a nonlinear program with objective `f`, finitely many inequality constraints `g i ≤ 0` and
equality constraints `h j = 0` in a real normed space, this file relates the
Karush–Kuhn–Tucker multiplier set `kktMultipliers f g h x` to the Mangasarian–Fromovitz and the
linear independence constraint qualifications.

*Gauvin's theorem* says that at a local minimizer, with the inactive inequality constraints
continuous and the equality constraints strictly differentiable, the multiplier set is nonempty
and compact exactly when the Mangasarian–Fromovitz condition holds. Its two directions have
different natures.

* Under the Mangasarian–Fromovitz condition, the multiplier set is bounded at every point, by
  stationarity along the Mangasarian–Fromovitz direction and the linear independence of the
  derivatives of the equality constraints; it is nonempty at a local minimizer, because a Fritz
  John multiplier (`IsLocalMinOn.exists_fritzJohn`) whose coefficient of `fderiv ℝ f x` vanished
  would be a relation excluded by the dual form of the condition
  (`TauCeti.NonlinearProgramming.MFCQ.eq_zero_of_sum_smul_fderiv_eq_zero`).
* Conversely, when the condition fails, its dual form gives a nonzero relation among the
  derivatives of the constraints, nonnegative on the inequality constraints and supported on the
  active ones, and adding any nonnegative multiple of it to a multiplier gives a multiplier. So a
  nonempty multiplier set is then unbounded. This direction holds at every point.

Under the linear independence constraint qualification, two multipliers vanish on the inactive
constraints and differ by a relation among linearly independent derivatives, so there is at most
one multiplier; at a local minimizer there is exactly one.

As elsewhere in this directory, the statements use `fderiv`, which is `0` at a point of
non-differentiability, and no differentiability of `f` or of the inequality constraints is
assumed.

## Main statements

* `TauCeti.NonlinearProgramming.MFCQ.isCompact_kktMultipliers`: under the Mangasarian–Fromovitz
  condition the multiplier set is compact.
* `TauCeti.NonlinearProgramming.mfcq_of_kktMultipliers_nonempty_of_isBounded`: a nonempty bounded
  multiplier set forces the Mangasarian–Fromovitz condition.
* `IsLocalMinOn.kktMultipliers_nonempty_of_mfcq`: at a local minimizer the Mangasarian–Fromovitz
  condition gives a multiplier.
* `IsLocalMinOn.mfcq_iff_kktMultipliers_nonempty_and_isCompact`: Gauvin's theorem.
* `TauCeti.NonlinearProgramming.LICQ.kktMultipliers_subsingleton`: under LICQ there is at most one
  multiplier.
* `IsLocalMinOn.existsUnique_isKKTMultiplier_of_licq`: at a local minimizer satisfying LICQ there
  is exactly one multiplier.

## References

* F. Pacaud, *Sensitivity analysis for parametric nonlinear programming: a tutorial*,
  arXiv:2504.15851, Theorem 2.6, p. 6.
* D. P. Bertsekas and A. E. Ozdaglar, Pseudonormality and a Lagrange multiplier theory for
  constrained optimization, *J. Optim. Theory Appl.* 114 (2002), 287–343, pp. 317–318.
* A. Nemirovski, *Optimization II: Numerical Methods for Nonlinear Continuous Optimization*,
  lecture notes, Technion, 1999, Theorem 8.2.6, p. 166 (uniqueness under LICQ).
* J. Gauvin, A necessary and sufficient regularity condition to have bounded multipliers in
  nonconvex programming, *Math. Programming* 12 (1977), 136–138.
-/

public section

open Set

namespace TauCeti.NonlinearProgramming

variable {E ι κ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι] [Fintype κ]
  {f : E → ℝ} {g : ι → E → ℝ} {h : κ → E → ℝ} {x : E}

/-- Under the Mangasarian–Fromovitz condition, every multiplier of an inequality constraint is
bounded: by stationarity along a Mangasarian–Fromovitz direction `d`, the multiplier of an active
constraint `g i` is at most `fderiv ℝ f x d / -fderiv ℝ (g i) x d`, and the multiplier of an
inactive one is `0`. -/
private theorem MFCQ.exists_forall_mem_kktMultipliers_fst_mem_Icc (hm : MFCQ g h x) :
    ∃ B : ι → ℝ, ∀ p ∈ kktMultipliers f g h x, p.1 ∈ Icc 0 B := by
  classical
  obtain ⟨-, d, hdg, hdh⟩ := hm
  refine ⟨fun i ↦ if g i x = 0 then fderiv ℝ f x d / -fderiv ℝ (g i) x d else 0, ?_⟩
  rintro ⟨μ, ν⟩ hp
  simp only [mem_kktMultipliers] at hp
  have hst := fderiv_add_sum_add_sum_eq_zero_iff_forall.1 hp.fderiv_add_sum_add_sum_eq_zero d
  simp only [hdh, mul_zero, Finset.sum_const_zero, add_zero] at hst
  -- Every term `μ k * fderiv ℝ (g k) x d` is nonpositive, and their sum is `-fderiv ℝ f x d`.
  have hnonneg (k : ι) : 0 ≤ -(μ k * fderiv ℝ (g k) x d) := by
    by_cases hk : g k x = 0
    · exact neg_nonneg.2 (mul_nonpos_of_nonneg_of_nonpos (hp.nonneg k) (hdg k hk).le)
    · simp [hp.eq_zero_of_ne_zero hk]
  refine ⟨hp.nonneg, fun i ↦ ?_⟩
  by_cases hi : g i x = 0
  · have hle := Finset.single_le_sum (fun k _ ↦ hnonneg k) (Finset.mem_univ i)
    rw [Finset.sum_neg_distrib] at hle
    simp only [hi, ite_true]
    rw [le_div_iff₀ (neg_pos.2 (hdg i hi))]
    linarith
  · simp [hi, hp.eq_zero_of_ne_zero hi]

/-- **Under the Mangasarian–Fromovitz condition the multiplier set is bounded.** -/
theorem MFCQ.isBounded_kktMultipliers (hm : MFCQ g h x) :
    Bornology.IsBounded (kktMultipliers f g h x) := by
  obtain ⟨B, hB⟩ := hm.exists_forall_mem_kktMultipliers_fst_mem_Icc (f := f)
  -- The multipliers lie in the preimage of a bounded set under the linear map
  -- `(μ, ν) ↦ (μ, ∑ i, μ i • fderiv ℝ (g i) x + ∑ j, ν j • fderiv ℝ (h j) x)`, which is injective
  -- by the linear independence of the `fderiv ℝ (h j) x`, hence antilipschitz.
  let Φ : (ι → ℝ) × (κ → ℝ) →ₗ[ℝ] (ι → ℝ) × StrongDual ℝ E :=
    (LinearMap.fst ℝ _ _).prod
      (Fintype.linearCombination ℝ (fun i ↦ fderiv ℝ (g i) x) ∘ₗ LinearMap.fst ℝ _ _ +
        Fintype.linearCombination ℝ (fun j ↦ fderiv ℝ (h j) x) ∘ₗ LinearMap.snd ℝ _ _)
  have hΦ (p : (ι → ℝ) × (κ → ℝ)) :
      Φ p = (p.1, ∑ i, p.1 i • fderiv ℝ (g i) x + ∑ j, p.2 j • fderiv ℝ (h j) x) := by
    simp [Φ, Fintype.linearCombination_apply]
  have hker : LinearMap.ker Φ = ⊥ := by
    refine LinearMap.ker_eq_bot'.2 fun p hp ↦ ?_
    rw [hΦ, Prod.mk_eq_zero] at hp
    obtain ⟨h₁, h₂⟩ := hp
    refine Prod.ext h₁ (funext fun j ↦ ?_)
    exact Fintype.linearIndependent_iff.1 hm.linearIndependent p.2 (by simpa [h₁] using h₂) j
  obtain ⟨K, -, hK⟩ := Φ.exists_antilipschitzWith hker
  refine (hK.isBounded_preimage ((Metric.isBounded_Icc 0 B).prod
    (Bornology.isBounded_singleton (x := -fderiv ℝ f x)))).subset fun p hp ↦ ?_
  have hst := (mem_kktMultipliers.1 hp).fderiv_add_sum_add_sum_eq_zero
  simp only [mem_preimage, hΦ, mem_prod, mem_singleton_iff]
  exact ⟨hB p hp, by linear_combination (norm := module) hst⟩

/-- **Under the Mangasarian–Fromovitz condition the multiplier set is compact.** -/
theorem MFCQ.isCompact_kktMultipliers (hm : MFCQ g h x) : IsCompact (kktMultipliers f g h x) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_kktMultipliers f g h x)
    hm.isBounded_kktMultipliers

/-- **A nonempty bounded multiplier set forces the Mangasarian–Fromovitz condition.** If the set
of Karush–Kuhn–Tucker multipliers at `x` is nonempty and bounded, the Mangasarian–Fromovitz
condition holds at `x`. No differentiability and no local minimality is assumed. -/
theorem mfcq_of_kktMultipliers_nonempty_of_isBounded (hne : (kktMultipliers f g h x).Nonempty)
    (hb : Bornology.IsBounded (kktMultipliers f g h x)) : MFCQ g h x := by
  obtain ⟨p, hp⟩ := hne
  rw [mem_kktMultipliers] at hp
  refine mfcq_iff_forall_eq_zero_of_sum_smul_fderiv_eq_zero.2 fun μ ν hμ hμg hsum ↦ ?_
  have hmem (t : ℝ) (ht : 0 ≤ t) : p + t • (μ, ν) ∈ kktMultipliers f g h x := by
    refine mem_kktMultipliers.2 ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
    · simpa using add_nonneg (hp.nonneg i) (mul_nonneg ht (hμ i))
    · by_cases hi : g i x = 0
      · simp [hi]
      · simp [hμg i hi, hp.mul_eq_zero i]
    · have hst := hp.fderiv_add_sum_add_sum_eq_zero
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_mk, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]
      linear_combination (norm := module) hst + t • hsum
  -- In a bounded set, `‖t • (μ, ν)‖` stays bounded as `t → ∞`, so `(μ, ν) = 0`.
  obtain ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall p).1 hb
  have hle (t : ℝ) (ht : 0 ≤ t) : t * ‖(μ, ν)‖ ≤ r := by
    have := hr (hmem t ht)
    rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg ht] at this
  by_contra hne
  have hpos : 0 < ‖(μ, ν)‖ := norm_pos_iff.2 fun h0 ↦ hne (Prod.mk_eq_zero.1 h0)
  have := hle ((|r| + 1) / ‖(μ, ν)‖) (by positivity)
  rw [div_mul_cancel₀ _ hpos.ne'] at this
  linarith [le_abs_self r]

/-- **Uniqueness of the multiplier under LICQ.** Under the linear independence constraint
qualification there is at most one Karush–Kuhn–Tucker multiplier. -/
theorem LICQ.kktMultipliers_subsingleton (hl : LICQ g h x) :
    (kktMultipliers f g h x).Subsingleton := by
  classical
  rintro ⟨μ, ν⟩ hp ⟨μ', ν'⟩ hq
  simp only [mem_kktMultipliers] at hp hq
  -- Both multipliers vanish on the inactive constraints, so their difference is a relation in
  -- the family of LICQ.
  have hz (i : ι) (hi : g i x ≠ 0) : μ i - μ' i = 0 := by
    simp [hp.eq_zero_of_ne_zero hi, hq.eq_zero_of_ne_zero hi]
  have hrel : ∑ i, (μ i - μ' i) • fderiv ℝ (g i) x + ∑ j, (ν j - ν' j) • fderiv ℝ (h j) x = 0 := by
    have h₁ := hp.fderiv_add_sum_add_sum_eq_zero
    have h₂ := hq.fderiv_add_sum_add_sum_eq_zero
    simp only [sub_smul, Finset.sum_sub_distrib]
    linear_combination (norm := module) h₁ - h₂
  rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ g i x = 0),
    Fintype.sum_eq_zero (fun i : {i // ¬g i x = 0} ↦ (μ i - μ' i) • fderiv ℝ (g i) x)
      fun i ↦ by rw [hz i i.property, zero_smul], add_zero] at hrel
  have hc := Fintype.linearIndependent_iff.1 (licq_iff.1 hl)
    (Sum.elim (fun i : {i // g i x = 0} ↦ μ i - μ' i) fun j ↦ ν j - ν' j)
    (by simpa [Fintype.sum_sum_type] using hrel)
  refine Prod.ext (funext fun i ↦ ?_) (funext fun j ↦ ?_)
  · by_cases hi : g i x = 0
    · exact sub_eq_zero.1 (hc (Sum.inl ⟨i, hi⟩))
    · exact sub_eq_zero.1 (hz i hi)
  · exact sub_eq_zero.1 (hc (Sum.inr j))

section LocalMin

variable [CompleteSpace E]

/-- **Multipliers under the Mangasarian–Fromovitz condition.** At a local minimizer of `f` on the
feasible set, with every inactive inequality constraint continuous at `x` and every equality
constraint strictly differentiable at `x`, the Mangasarian–Fromovitz condition gives a
Karush–Kuhn–Tucker multiplier. -/
theorem _root_.IsLocalMinOn.kktMultipliers_nonempty_of_mfcq
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x) (hm : MFCQ g h x) :
    (kktMultipliers f g h x).Nonempty := by
  obtain ⟨μ₀, μ, ν, hμ₀, hμ, hne, hμg, hsum⟩ := hmin.exists_fritzJohn hx hgc hh
  -- A Fritz John multiplier with `μ₀ = 0` is a relation excluded by the dual form of MFCQ.
  have hμ₀' : μ₀ ≠ 0 := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := hm.eq_zero_of_sum_smul_fderiv_eq_zero hμ
      (fun i hi ↦ (mul_eq_zero.1 (hμg i)).resolve_right hi) (by simpa using hsum)
    exact hne rfl
  refine ⟨(μ₀⁻¹ • μ, μ₀⁻¹ • ν), mem_kktMultipliers.2 ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩⟩
  · simpa using mul_nonneg (inv_nonneg.2 hμ₀) (hμ i)
  · simp [mul_assoc, hμg i]
  · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum]
    rw [← inv_smul_smul₀ hμ₀' (fderiv ℝ f x), ← smul_add, ← smul_add, hsum, smul_zero]

/-- **Gauvin's theorem.** At a local minimizer of `f` on the feasible set, with every inactive
inequality constraint continuous at `x` and every equality constraint strictly differentiable at
`x`, the Mangasarian–Fromovitz condition holds if and only if the set of Karush–Kuhn–Tucker
multipliers is nonempty and compact. -/
theorem _root_.IsLocalMinOn.mfcq_iff_kktMultipliers_nonempty_and_isCompact
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x) :
    MFCQ g h x ↔ (kktMultipliers f g h x).Nonempty ∧ IsCompact (kktMultipliers f g h x) :=
  ⟨fun hm ↦ ⟨hmin.kktMultipliers_nonempty_of_mfcq hx hgc hh hm, hm.isCompact_kktMultipliers⟩,
    fun ⟨hne, hc⟩ ↦ mfcq_of_kktMultipliers_nonempty_of_isBounded hne hc.isBounded⟩

/-- **The multiplier under LICQ.** At a local minimizer of `f` on the feasible set, with every
inactive inequality constraint continuous at `x`, every equality constraint strictly
differentiable at `x`, and the linear independence constraint qualification at `x`, there is
exactly one Karush–Kuhn–Tucker multiplier. -/
theorem _root_.IsLocalMinOn.existsUnique_isKKTMultiplier_of_licq
    (hmin : IsLocalMinOn f (feasibleSet g h) x) (hx : x ∈ feasibleSet g h)
    (hgc : ∀ i, g i x ≠ 0 → ContinuousAt (g i) x)
    (hh : ∀ j, HasStrictFDerivAt (h j) (fderiv ℝ (h j) x) x) (hl : LICQ g h x) :
    ∃! p : (ι → ℝ) × (κ → ℝ), IsKKTMultiplier f g h x p.1 p.2 := by
  obtain ⟨p, hp⟩ := hmin.kktMultipliers_nonempty_of_mfcq hx hgc hh hl.mfcq
  exact ⟨p, mem_kktMultipliers.1 hp, fun q hq ↦
    hl.kktMultipliers_subsingleton (mem_kktMultipliers.2 hq) hp⟩

end LocalMin

end TauCeti.NonlinearProgramming

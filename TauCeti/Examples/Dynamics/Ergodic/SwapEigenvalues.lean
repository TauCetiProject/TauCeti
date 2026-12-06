/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Ergodic.Eigenfunction
public import TauCeti.Dynamics.Ergodic.IsomorphicModNull

/-!
# Checks: Koopman eigenvalues of the swap and of the identity on two points

Checks for the eigenvalues of the Koopman operator of an ergodic map
(`TauCeti/Dynamics/Ergodic/Eigenfunction.lean`), on two points of equal mass
(`Measure.count` on `Bool`).

* **The swap.** The swap `not` is ergodic (`TauCeti.ergodic_not_count`). The function equal to `1`
  at `true` and to `-1` at `false` changes sign under the swap, so `-1` is an eigenvalue, and since
  the swap is an involution every eigenvalue squares to `1`. Its eigenvalue group is therefore
  `{1, -1}` (`koopmanEigenvalues_not_count`), and each eigenvalue is simple by
  `Ergodic.finrank_eigenspace_eq_one`.
* **The identity.** The identity is not ergodic (`TauCeti.not_ergodic_id_count`), and the
  conclusion `Ergodic.eigenspace_one_eq_span_const` fails for it: the indicator of `{true}` is
  fixed but is not constant, so the eigenvalue `1` is not simple
  (`eigenspace_one_id_count_ne_span_const`).
-/

public section

noncomputable section

open MeasureTheory Module.End
open scoped ENNReal

namespace TauCeti.Examples.SwapEigenvalues

variable {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The function `1` at `true` and `-1` at `false`, which the swap changes into its negative. -/
def signFun (b : Bool) : ℂ := if b then 1 else -1

/-- `-1` is an eigenvalue of the Koopman operator of the swap of two points of equal mass, with
eigenfunction `signFun`. -/
theorem neg_one_mem_koopmanEigenvalues_not_count :
    (-1 : Circle) ∈ ergodic_not_count.koopmanEigenvalues p := by
  rw [Ergodic.mem_koopmanEigenvalues_iff, Circle.coe_neg, Circle.coe_one]
  have hmem : MemLp signFun p Measure.count := MemLp.of_bound (by fun_prop) 1
    (Filter.Eventually.of_forall fun b ↦ by cases b <;> simp [signFun])
  refine hasEigenvalue_of_hasEigenvector (x := hmem.toLp _) (hasEigenvector_iff.2 ⟨?_, fun h0 ↦ ?_⟩)
  · refine (Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).2 ?_
    filter_upwards [ergodic_not_count.quasiMeasurePreserving.ae_eq_comp hmem.coeFn_toLp,
      hmem.coeFn_toLp] with b h₁ h₂
    simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
    rw [h₁, h₂]
    cases b <;> simp [signFun]
  · have h := Measure.ae_count_iff.1 (hmem.coeFn_toLp.symm.trans
      ((Lp.ext_iff.1 h0).trans (Lp.coeFn_zero ℂ p _))) true
    simp [signFun] at h

/-- **The eigenvalues of the swap.** The Koopman eigenvalues of the swap of two points of equal
mass are `1` and `-1`. -/
theorem koopmanEigenvalues_not_count :
    (ergodic_not_count.koopmanEigenvalues p : Set Circle) = {1, -1} := by
  refine Set.Subset.antisymm (fun z hz ↦ ?_) (Set.insert_subset_iff.2
    ⟨Subgroup.one_mem _, Set.singleton_subset_iff.2 neg_one_mem_koopmanEigenvalues_not_count⟩)
  obtain ⟨f, hf⟩ := HasEigenvalue.exists_hasEigenvector
    ((Ergodic.mem_koopmanEigenvalues_iff _).1 hz)
  -- For the counting measure the eigenfunction equation holds at every point.
  have heq : ∀ b, f (!b) = z * f b := Measure.ae_count_iff.1
    ((Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).1 (hasEigenvector_iff.1 hf).1)
  obtain ⟨b, hb⟩ : ∃ b, f b ≠ 0 := by
    by_contra! hzero
    exact (hasEigenvector_iff.1 hf).2 (Lp.ext (Measure.ae_count_iff.2 fun b ↦ by
      rw [hzero b, Measure.ae_count_iff.1 (Lp.coeFn_zero ℂ p _) b, Pi.zero_apply]))
  -- The swap is an involution, so `z ^ 2 = 1`.
  have hsq : (z : ℂ) ^ 2 = 1 := by
    have h := heq (!b)
    rw [Bool.not_not, heq b, ← mul_assoc, ← sq] at h
    exact (mul_eq_right₀ hb).1 h.symm
  rcases mul_self_eq_one_iff.1 ((sq _).symm.trans hsq) with h | h
  · exact .inl (Circle.ext (by simpa using h))
  · exact .inr (Circle.ext (by simpa using h))

/-- **The identity is not simple at `1`.** For the identity of two points of equal mass, which is
not ergodic, the fixed vectors of the Koopman operator are not only the constants: the indicator
of `{true}` is fixed. -/
theorem eigenspace_one_id_count_ne_span_const :
    eigenspace (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ id
      (MeasurePreserving.id Measure.count)).toLinearMap 1 ≠
      Submodule.span ℂ {Lp.const p (Measure.count : Measure Bool) (1 : ℂ)} := by
  intro h
  set e := indicatorConstLp p (measurableSet_singleton true)
    (measure_ne_top (Measure.count : Measure Bool) _) (1 : ℂ)
  have he : e ∈ eigenspace (Lp.compMeasurePreservingₗᵢ (E := ℂ) (p := p) ℂ id
      (MeasurePreserving.id Measure.count)).toLinearMap 1 :=
    (Lp.mem_eigenspace_compMeasurePreservingₗᵢ_iff _).2 (by simp)
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (h ▸ he)
  -- Evaluate `a • 1 = 1_{true}` at both points.
  have hval : ∀ b, a = ({true} : Set Bool).indicator (fun _ ↦ (1 : ℂ)) b := by
    refine Measure.ae_count_iff.1 ?_
    filter_upwards [Lp.coeFn_smul a (Lp.const p Measure.count (1 : ℂ)),
      Lp.coeFn_const p Measure.count (1 : ℂ), Lp.ext_iff.1 ha,
      (indicatorConstLp_coeFn : ⇑e =ᵐ[_] _)] with b h₁ h₂ h₃ h₄
    rw [← h₄, ← h₃, h₁, Pi.smul_apply, h₂, Function.const_apply, smul_eq_mul, mul_one]
  have h₁ := hval true
  have h₂ := hval false
  simp only [Set.indicator_of_mem (Set.mem_singleton true)] at h₁
  simp [h₁] at h₂

end TauCeti.Examples.SwapEigenvalues

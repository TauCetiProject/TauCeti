/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Calculus.HermiteInterpolation
import TauCeti.MeasureTheory.Integral.IntegrableOn
import TauCeti.MeasureTheory.Integral.MeanValue

/-!
# The error of quadrature rules from Hermite interpolation

Let `μ` be a finite measure concentrated on `[a, b]`, and consider a quadrature rule
`∑ i, w i * f (v i)` with nodes in `[a, b]`. Give every node `v i` a multiplicity `m i ≥ 1` and put
`N = ∑ i, m i`. If the rule is exact on the polynomials of degree less than `N`, and the polynomial
`∏ i, (x - v i) ^ m i` keeps one sign on `[a, b]` up to a `μ`-null set, then for every `f` of class
`C^N` on `[a, b]` the error of the rule is
`∫ f dμ - ∑ i, w i * f (v i) = f⁽ᴺ⁾(ξ) / N! * ∫ ∏ i, (x - v i) ^ m i dμ(x)` for some `ξ ∈ [a, b]`
(`TauCeti.exists_quadrature_remainder_of_exact`).

The one-sign condition holds when the nodes of odd multiplicity are endpoints of `[a, b]`. Double
interior nodes together with none, one or both of the endpoints as simple nodes are the cases of
the Gauss, Gauss-Radau and Gauss-Lobatto rules.

## Main results

* `TauCeti.exists_quadrature_remainder_of_exact`: the mean value form of the quadrature error.

## References

* W. Gautschi, *Orthogonal Polynomials: Computation and Approximation*, Oxford University Press,
  2004, §1.4.2.
* The proof has the same outline as that of `NASC.exists_gauss_remainder` in B. Braams, `lean-NASC`,
  <https://github.com/bjbraams/lean-NASC> (`NASC/Quadrature/Errors.lean`), which treats the Gauss
  rule.
-/

public section

open MeasureTheory Polynomial Set
open scoped Nat

namespace TauCeti

/-- **The error of a quadrature rule in mean value form.** Let `μ` be a finite measure concentrated
on `[a, b]`, let `v i ∈ [a, b]` be nodes with multiplicities `m i ≠ 0`, and let `N = ∑ i, m i`.
Suppose that the rule with weights `w i` integrates every polynomial of degree less than `N`
exactly, and that `∏ i, (x - v i) ^ m i` is almost everywhere nonnegative or almost everywhere
nonpositive. Then for `f` of class `C^N` on `[a, b]` there is `ξ ∈ [a, b]` with
`∫ f dμ - ∑ i, w i * f (v i) = f⁽ᴺ⁾(ξ) / N! * ∫ ∏ i, (x - v i) ^ m i dμ(x)`, the derivative being
taken within `[a, b]`. -/
theorem exists_quadrature_remainder_of_exact {ι : Type*} [Fintype ι] {μ : Measure ℝ}
    [IsFiniteMeasure μ] {a b : ℝ} (hle : a ≤ b) (hab : ∀ᵐ x ∂μ, x ∈ Icc a b) {v : ι → ℝ}
    (hv : ∀ i, v i ∈ Icc a b) {m : ι → ℕ} (hm : ∀ i, m i ≠ 0) {w : ι → ℝ}
    (hexact : ∀ q : ℝ[X], q.natDegree < ∑ i, m i →
      ∫ x, q.eval x ∂μ = ∑ i, w i * q.eval (v i))
    (hsign : (0 ≤ᵐ[μ] fun x ↦ ∏ i, (x - v i) ^ m i) ∨ (fun x ↦ ∏ i, (x - v i) ^ m i) ≤ᵐ[μ] 0)
    {f : ℝ → ℝ} (hf : ContDiffOn ℝ (∑ i, m i : ℕ) f (Icc a b)) :
    ∃ ξ ∈ Icc a b, (∫ x, f x ∂μ) - ∑ i, w i * f (v i) =
      iteratedDerivWithin (∑ i, m i) f (Icc a b) ξ / (∑ i, m i)! *
        ∫ x, ∏ i, (x - v i) ^ m i ∂μ := by
  -- the Hermite interpolant `p` of `f` agrees with `f` at the nodes, and the rule is exact on `p`
  obtain ⟨p, hp, hfit, hfp⟩ :=
    exists_hermite_interpolation_forall_exists_sub_eval_eq Finset.univ m (fun i _ ↦ hv i) hf
  have hnode (i : ι) : f (v i) = p.eval (v i) := by
    simpa using hfit i (Finset.mem_univ i) 0 (Nat.pos_of_ne_zero (hm i))
  have hpi : Integrable (fun x ↦ p.eval x) μ :=
    integrable_of_continuousOn_of_measure_compl_eq_zero isCompact_Icc (mem_ae_iff.1 hab)
      p.continuous.continuousOn
  have hfi : Integrable f μ :=
    integrable_of_continuousOn_of_measure_compl_eq_zero isCompact_Icc (mem_ae_iff.1 hab)
      hf.continuousOn
  have hpe : ∫ x, p.eval x ∂μ = ∑ i, w i * p.eval (v i) := by
    rcases eq_or_ne p 0 with rfl | hp0
    · simp
    · exact hexact p ((natDegree_lt_iff_degree_lt hp0).2 hp)
  simp_rw [hnode]
  rw [← hpe, ← integral_sub hfi hpi]
  -- the values of `f⁽ᴺ⁾ / N!` on `[a, b]` form an interval
  set D : ℝ → ℝ := fun z ↦ iteratedDerivWithin (∑ i, m i) f (Icc a b) z / (∑ i, m i)!
  have hD : ContinuousOn D (Icc a b) := by
    rcases hle.eq_or_lt with rfl | hlt
    · exact (by simp : (Icc a a).Subsingleton).continuousOn D
    · exact (hf.continuousOn_iteratedDerivWithin le_rfl (uniqueDiffOn_Icc hlt)).div_const _
  have hS : (D '' Icc a b).OrdConnected := (isPreconnected_Icc.image D hD).ordConnected
  have hne : (D '' Icc a b).Nonempty := (nonempty_Icc.2 hle).image D
  have hW : Integrable (fun x ↦ ∏ i, (x - v i) ^ m i) μ :=
    integrable_of_continuousOn_of_measure_compl_eq_zero isCompact_Icc (mem_ae_iff.1 hab)
      (by fun_prop)
  have hrep : ∀ᵐ x ∂μ, ∃ c ∈ D '' Icc a b, f x - p.eval x = c * ∏ i, (x - v i) ^ m i :=
    hab.mono fun x hx ↦ by simpa only [exists_mem_image] using hfp x hx
  obtain ⟨_, ⟨ξ, hξ, rfl⟩, h⟩ := hsign.elim
    (fun h0 ↦ hS.exists_integral_eq_mul_integral hne (hfi.sub hpi) hW h0 hrep)
    (fun h0 ↦ hS.exists_integral_eq_mul_integral_of_nonpos hne (hfi.sub hpi) hW h0 hrep)
  exact ⟨ξ, hξ, h⟩

end TauCeti

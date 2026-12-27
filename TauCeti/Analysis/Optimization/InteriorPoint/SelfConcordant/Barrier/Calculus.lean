/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.InteriorPoint.CentralPath
public import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Barrier.Basic
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Affine
import TauCeti.Analysis.Optimization.InteriorPoint.SelfConcordant.Sum

/-!
# Calculus of self-concordant barriers

Self-concordant barriers are closed under sums, with addition of the parameters, and under affine
substitution, with the same parameter. Since `-log` is a `1`-self-concordant barrier for `(0, ∞)`,
it follows that the logarithmic barrier `x ↦ -∑ i, log (b i - a i x)` of `m` strict linear
inequalities `a i x < b i` is an `m`-self-concordant barrier for their solution set. It also tends
to infinity at every frontier point of that set.

For the sum, if `p ^ 2 ≤ ν₁ * A` and `q ^ 2 ≤ ν₂ * B` with nonnegative `ν₁, ν₂, A, B`, then
`(p + q) ^ 2 ≤ (ν₁ + ν₂) * (A + B)` by the Cauchy–Schwarz inequality. The hypotheses `0 ≤ ν₁` and
`0 ≤ ν₂` are needed: the constant `0` on `ℝ` is a barrier with parameter `-1`, while `0 + (-log)` is
not a barrier with parameter `0`.

## Main results

* `TauCeti.IsSelfConcordantBarrier.add`: if `F₁` is a `ν₁`-barrier for `U₁` and `F₂` is a
  `ν₂`-barrier for `U₂`, with `0 ≤ ν₁` and `0 ≤ ν₂`, then `F₁ + F₂` is a `(ν₁ + ν₂)`-barrier for
  `U₁ ∩ U₂`.
* `TauCeti.IsSelfConcordantBarrier.sum`: the same for finite sums.
* `TauCeti.IsSelfConcordantBarrier.comp_affine`: if `F` is a `ν`-barrier for `U`, then
  `y ↦ F (A y + b)` is a `ν`-barrier for `{y | A y + b ∈ U}`.
* `TauCeti.isSelfConcordantBarrier_logBarrier`: the logarithmic barrier of `m` strict linear
  inequalities is an `m`-barrier for their solution set.
* `TauCeti.logBarrier_linear`: the same barrier is self-concordant on the solution set and tends to
  infinity at its frontier.

## References

* Yu. Nesterov, *Lectures on Convex Optimization*, 2nd ed., Springer Optimization and Its
  Applications 137, Springer, 2018: Example 5.3.1, p. 370, and Theorems 5.3.2 and 5.3.3, p. 371.
* A. Nemirovski, *Interior Point Polynomial Time Methods in Convex Programming*, lecture notes,
  1996: Corollary 2.1.1, p. 19, where a self-concordant function tends to infinity at the boundary
  of its domain by definition (Definition 2.0.1, p. 17).
-/

public section

open Filter Set
open scoped Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace IsSelfConcordantBarrier

/-- **Sums of barriers** (Nesterov, Theorem 5.3.2): the parameters add. The sum of a
`ν₁`-self-concordant barrier for `U₁` and a `ν₂`-self-concordant barrier for `U₂`, with `0 ≤ ν₁` and
`0 ≤ ν₂`, is a `(ν₁ + ν₂)`-self-concordant barrier for `U₁ ∩ U₂`. -/
theorem add {F₁ F₂ : E → ℝ} {U₁ U₂ : Set E} {ν₁ ν₂ : ℝ} (h₁ : IsSelfConcordantBarrier F₁ U₁ ν₁)
    (h₂ : IsSelfConcordantBarrier F₂ U₂ ν₂) (hν₁ : 0 ≤ ν₁) (hν₂ : 0 ≤ ν₂) :
    IsSelfConcordantBarrier (fun x ↦ F₁ x + F₂ x) (U₁ ∩ U₂) (ν₁ + ν₂) := by
  refine ⟨h₁.toSelfConcordantOn.add h₂.toSelfConcordantOn, fun x hx v ↦ ?_⟩
  have hF₁ := h₁.contDiffOn.contDiffAt (h₁.isOpen.mem_nhds hx.1)
  have hF₂ := h₂.contDiffOn.contDiffAt (h₂.isOpen.mem_nhds hx.2)
  have hA := h₁.fderiv_fderiv_self_nonneg hx.1 v
  have hB := h₂.fderiv_fderiv_self_nonneg hx.2 v
  rw [← Pi.add_def, fderiv_add (hF₁.differentiableAt (by norm_num))
      (hF₂.differentiableAt (by norm_num)),
    fderiv_fderiv_add (hF₁.of_le (by norm_num)) (hF₂.of_le (by norm_num))]
  simp only [add_apply]
  -- Cauchy–Schwarz in the form `(p + q) ^ 2 ≤ (ν₁ + ν₂) * (A + B)`.
  simpa using Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := ![fderiv ℝ F₁ x v, fderiv ℝ F₂ x v]) (f := ![ν₁, ν₂])
    (g := ![fderiv ℝ (fderiv ℝ F₁) x v v, fderiv ℝ (fderiv ℝ F₂) x v v])
    (by simp [Fin.forall_fin_two, hν₁, hν₂]) (by simp [Fin.forall_fin_two, hA, hB])
    (by simp [Fin.forall_fin_two, h₁.sq_fderiv_le x hx.1 v, h₂.sq_fderiv_le x hx.2 v])

/-- **Finite sums of barriers**: if `F i` is a `ν i`-self-concordant barrier for `U i` and
`0 ≤ ν i` for every `i ∈ s`, then `x ↦ ∑ i ∈ s, F i x` is a `(∑ i ∈ s, ν i)`-self-concordant barrier
for `⋂ i ∈ s, U i`. For `s = ∅` this is the zero function on the whole space, with parameter
`0`. -/
theorem sum {κ : Type*} (s : Finset κ) {F : κ → E → ℝ} {U : κ → Set E} {ν : κ → ℝ}
    (hF : ∀ i ∈ s, IsSelfConcordantBarrier (F i) (U i) (ν i)) (hν : ∀ i ∈ s, 0 ≤ ν i) :
    IsSelfConcordantBarrier (fun x ↦ ∑ i ∈ s, F i x) (⋂ i ∈ s, U i) (∑ i ∈ s, ν i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 : SelfConcordantOn (fun _ : E ↦ (0 : ℝ)) univ := by
      simpa using (0 : E →L[ℝ] ℝ).selfConcordantOn_add_const 0 isOpen_univ convex_univ
    simpa using isSelfConcordantBarrier_iff.2 ⟨h0, fun x _ v ↦ by simp⟩
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi, Finset.set_biInter_insert]
    rw [Finset.forall_mem_insert] at hF hν
    exact hF.1.add (ih hF.2 hν.2) hν.1 (Finset.sum_nonneg hν.2)

/-- **Affine substitution** (Nesterov, Theorem 5.3.3): if `F` is a `ν`-self-concordant barrier for
`U`, then `y ↦ F (A y + b)` is a `ν`-self-concordant barrier for `{y | A y + b ∈ U}`. -/
theorem comp_affine {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {F : E → ℝ} {U : Set E}
    {ν : ℝ} (h : IsSelfConcordantBarrier F U ν) (A : G →L[ℝ] E) (b : E) :
    IsSelfConcordantBarrier (fun y ↦ F (A y + b)) {y | A y + b ∈ U} ν := by
  refine ⟨h.toSelfConcordantOn.comp_affine A b, fun y hy v ↦ ?_⟩
  have hF := h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)
  have hA : ContDiffAt ℝ 2 (fun y ↦ A y + b) y := A.contDiff.contDiffAt.add contDiffAt_const
  have hA' : fderiv ℝ (fun y ↦ A y + b) = fun _ ↦ A := by
    funext z
    rw [fderiv_add_const, A.fderiv]
  have h1 := fderiv_comp (f := fun y ↦ A y + b) y (hF.differentiableAt (by norm_num))
    (hA.differentiableAt (by norm_num))
  have h2 := fderiv_fderiv_comp_apply (φ := fun y ↦ A y + b) (hF.of_le (by norm_num)) hA v v
  rw [hA'] at h1 h2
  rw [← Function.comp_def F, h1, h2]
  simpa using h.sq_fderiv_le _ hy (A v)

end IsSelfConcordantBarrier

/-- **The logarithmic barrier of a polyhedron** (Nesterov, Example 5.3.1 with Theorems 5.3.2 and
5.3.3): the logarithmic barrier `x ↦ -∑ i, log (b i - a i x)` of `m` strict linear inequalities
`a i x < b i` is an `m`-self-concordant barrier for their solution set. For `m = 0` it is the zero
function on the whole space. -/
theorem isSelfConcordantBarrier_logBarrier {ι : Type*} [Fintype ι] (a : ι → E →L[ℝ] ℝ)
    (b : ι → ℝ) :
    IsSelfConcordantBarrier (logBarrier fun i x ↦ a i x - b i)
      (strictFeasibleSet univ fun i x ↦ a i x - b i) (Fintype.card ι) := by
  have h := IsSelfConcordantBarrier.sum Finset.univ
    (fun i _ ↦ isSelfConcordantBarrier_neg_log.comp_affine (-a i) (b i)) fun _ _ ↦ zero_le_one
  have hF : (logBarrier fun i x ↦ a i x - b i) = fun x ↦ ∑ i, -Real.log ((-a i) x + b i) := by
    funext x
    simp only [logBarrier_def, neg_sub, Finset.sum_neg_distrib, neg_apply, neg_add_eq_sub]
  have hU : (strictFeasibleSet univ fun i x ↦ a i x - b i) =
      ⋂ i ∈ Finset.univ, {x | (-a i) x + b i ∈ Ioi 0} := by
    ext x
    simp [neg_add_eq_sub]
  rw [hF, hU]
  simpa using h

/-- **The logarithmic barrier of a polyhedron, with its behaviour at the frontier** (Nemirovski,
Corollary 2.1.1): the logarithmic barrier `x ↦ -∑ i, log (b i - a i x)` of finitely many strict
linear inequalities `a i x < b i` is self-concordant on their solution set, and tends to infinity
along that set at every point of its frontier. -/
theorem logBarrier_linear {ι : Type*} [Fintype ι] (a : ι → E →L[ℝ] ℝ) (b : ι → ℝ) :
    SelfConcordantOn (logBarrier fun i x ↦ a i x - b i)
        (strictFeasibleSet univ fun i x ↦ a i x - b i) ∧
      ∀ y ∈ frontier (strictFeasibleSet univ fun i x ↦ a i x - b i),
        Tendsto (logBarrier fun i x ↦ a i x - b i)
          (𝓝[strictFeasibleSet univ fun i x ↦ a i x - b i] y) atTop :=
  ⟨(isSelfConcordantBarrier_logBarrier a b).toSelfConcordantOn, fun _ hy ↦
    tendsto_logBarrier_atTop_of_mem_frontier univ_mem (fun i ↦ by fun_prop) hy⟩

end TauCeti

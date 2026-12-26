/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Convex.MonotoneSet
public import TauCeti.Analysis.Convex.Subdifferential.Basic
public import TauCeti.MeasureTheory.OptimalTransport.CTransform.Rockafellar
import TauCeti.Analysis.Convex.CyclicallyMonotone
import TauCeti.Analysis.Convex.Subdifferential.Strong.ConvexMinimizer
import TauCeti.Analysis.InnerProductSpace.Minty

/-!
# Rockafellar's maximal monotonicity theorems

The graph `{(x, y) | y ∈ ∂f(x)}` of the subdifferential of any extended-real function is a
monotone set for every pairing (`TauCeti.isMonotoneSet_subdifferential`). On a real Hilbert space
`H`, with the inner product as pairing, the graph of the subdifferential of a proper lower
semicontinuous convex function `f : H → EReal` is maximal monotone; this is **Rockafellar's
maximal monotonicity theorem**. Following Minty, it suffices that every `z : H` splits as
`z = x + y` with `y ∈ ∂f(x)`, and `x` is the minimizer of the strongly convex function
`f + ‖· - z‖² / 2`, its proximal point, at which `z - x ∈ ∂f(x)`
(`TauCeti.sub_mem_subdifferential_of_forall_le`).

**Rockafellar's cyclic monotonicity theorem** identifies the maximal cyclically monotone sets
`Γ ⊆ H × H` with the graphs of the subdifferentials of proper lower semicontinuous convex
functions. A cyclically monotone set lies in the subdifferential graph of a Legendre–Fenchel
conjugate (`TauCeti.IsCyclicallyMonotone.exists_fenchelConjugate_subset_subdifferential`), which
is again cyclically monotone; conversely the subdifferential graph of a proper closed convex
function is maximal even among monotone sets.

On a real inner product space of dimension at most one, such as `ℝ`, monotone sets are cyclically
monotone, so the maximal monotone sets are exactly these subdifferential graphs. In the plane this
fails: the graph of the rotation by a right angle is maximal monotone and is the graph of no
subdifferential.

## Main results

* `TauCeti.maximal_isMonotoneSet_subdifferential`: **Rockafellar's maximal monotonicity
  theorem**.
* `TauCeti.maximal_isCyclicallyMonotone_iff`: **Rockafellar's cyclic monotonicity theorem**.
* `TauCeti.maximal_isMonotoneSet_iff_exists_subdifferential_of_rank_le_one`: in dimension at most
  one, the maximal monotone sets are the graphs of the subdifferentials of proper lower
  semicontinuous convex functions.

## References

* H. H. Bauschke and P. L. Combettes, *Convex Analysis and Monotone Operator Theory in Hilbert
  Spaces*, 2nd ed., CMS Books in Mathematics, Springer, 2017, Theorem 20.25, p. 354, Theorem
  22.18, p. 389, Proposition 22.14, p. 388, and Corollary 22.23, p. 391.
* J. M. Borwein and J. D. Vanderwerff, *Convex Functions: Constructions, Characterizations and
  Counterexamples*, Cambridge University Press, 2010, Theorem 6.1.5, p. 278.
* R. T. Rockafellar, On the maximal monotonicity of subdifferential mappings, *Pacific J. Math.*
  33 (1970), 209–216.
-/

public section

open Set
open scoped RealInnerProductSpace

namespace TauCeti

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {f : H → EReal}

/-- **Rockafellar's maximal monotonicity theorem.** On a real Hilbert space, the graph of the
subdifferential of a proper lower semicontinuous function with convex real epigraph is a maximal
monotone set for the inner product. -/
theorem maximal_isMonotoneSet_subdifferential (hf : Convex ℝ {p : H × ℝ | f p.1 ≤ p.2})
    (hbot : ∀ x, f x ≠ ⊥) (hdom : ∃ x, f x ≠ ⊤) (hlsc : LowerSemicontinuous f) :
    Maximal (IsMonotoneSet (innerₗ H)) {p : H × H | p.2 ∈ subdifferential (innerₗ H) f p.1} := by
  refine maximal_isMonotoneSet_of_forall_exists (isMonotoneSet_subdifferential _ f) fun z ↦ ?_
  -- The minimizer of `f + ‖· - z‖² / 2` exists and is the required point.
  have hc : Continuous fun w : H ↦ ((‖w - z‖ ^ 2 / 2 : ℝ) : EReal) :=
    continuous_coe_real_ereal.comp (by fun_prop)
  have hglsc : LowerSemicontinuous fun w ↦ f w + ((‖w - z‖ ^ 2 / 2 : ℝ) : EReal) :=
    hlsc.add' hc.lowerSemicontinuous fun w ↦
      EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))
  obtain ⟨x, hx⟩ := strongConvex_exists_forall_le (convex_epigraph_add_half_sq_norm_sub_sub hf z)
    hglsc one_pos
  obtain ⟨x₀, hx₀⟩ := hdom
  have hxt : f x ≠ ⊤ := fun h ↦ by
    have := hx x₀
    rw [h, EReal.top_add_coe, top_le_iff, EReal.add_coe_eq_top_iff] at this
    exact hx₀ this
  exact ⟨x, sub_mem_subdifferential_of_forall_le hf (hbot x) hxt hx⟩

/-- **Rockafellar's cyclic monotonicity theorem.** On a real Hilbert space, a set `Γ ⊆ H × H` is
maximal among the cyclically monotone sets for the inner product exactly when it is the graph of
the subdifferential of a proper lower semicontinuous function with convex real epigraph. -/
theorem maximal_isCyclicallyMonotone_iff (Γ : Set (H × H)) :
    Maximal (IsCyclicallyMonotone (pairingCost (innerₗ H))) Γ ↔
      ∃ f : H → EReal, Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ (∀ x, f x ≠ ⊥) ∧
        (∃ x, f x ≠ ⊤) ∧ LowerSemicontinuous f ∧
        Γ = {p : H × H | p.2 ∈ subdifferential (innerₗ H) f p.1} := by
  refine ⟨fun hΓ ↦ ?_, ?_⟩
  · -- `Γ` lies in the subdifferential graph of a conjugate, which is cyclically monotone.
    obtain ⟨g, hg⟩ := hΓ.prop.exists_fenchelConjugate_subset_subdifferential
    have heq := hΓ.eq_of_subset
      (isCyclicallyMonotone_pairingCost_subdifferential _ (fenchelConjugate (innerₗ H).flip g)) hg
    -- `Γ` is nonempty, since it is maximal and the graph of `∂0` contains `(0, 0)`.
    obtain ⟨p, hp⟩ : Γ.Nonempty := by
      rw [← ne_empty_iff_nonempty]
      rintro rfl
      have h0 : ((0 : H), (0 : H)) ∈
          {p : H × H | p.2 ∈ subdifferential (innerₗ H) (fun _ ↦ (0 : EReal)) p.1} := by
        simp
      rw [← hΓ.eq_of_subset (isCyclicallyMonotone_pairingCost_subdifferential _ _)
        (empty_subset _)] at h0
      exact h0
    have hp' := hg hp
    refine ⟨_, convex_epigraph_fenchelConjugate _ g, apply_ne_bot_of_mem_subdifferential _ hp',
      ⟨p.1, ne_top_of_mem_subdifferential _ hp'⟩,
      lowerSemicontinuous_fenchelConjugate _ (fun x ↦ ?_) g, heq⟩
    exact (innerSL ℝ x).continuous.congr fun y ↦ by simp
  · rintro ⟨f, hf, hbot, hdom, hlsc, rfl⟩
    refine ⟨isCyclicallyMonotone_pairingCost_subdifferential _ f, fun Γ' hΓ' hsub ↦ ?_⟩
    -- A larger cyclically monotone set lies in a subdifferential graph, which is monotone, and
    -- the graph of `∂f` is maximal monotone.
    obtain ⟨g, hg⟩ := hΓ'.exists_fenchelConjugate_subset_subdifferential
    exact hg.trans ((maximal_isMonotoneSet_subdifferential hf hbot hdom hlsc).eq_of_subset
      (isMonotoneSet_subdifferential _ _) (hsub.trans hg)).ge

omit [CompleteSpace H] in
/-- **Maximal monotone sets on a line are subdifferentials.** On a real inner product space of
dimension at most one, a set `Γ ⊆ H × H` is maximal monotone for the inner product exactly when it
is the graph of the subdifferential of a proper lower semicontinuous function with convex real
epigraph. For `H = ℝ` the hypothesis is `(Module.rank_self ℝ).le`. -/
theorem maximal_isMonotoneSet_iff_exists_subdifferential_of_rank_le_one
    (hH : Module.rank ℝ H ≤ 1) (Γ : Set (H × H)) :
    Maximal (IsMonotoneSet (innerₗ H)) Γ ↔
      ∃ f : H → EReal, Convex ℝ {p : H × ℝ | f p.1 ≤ p.2} ∧ (∀ x, f x ≠ ⊥) ∧
        (∃ x, f x ≠ ⊤) ∧ LowerSemicontinuous f ∧
        Γ = {p : H × H | p.2 ∈ subdifferential (innerₗ H) f p.1} := by
  have : FiniteDimensional ℝ H :=
    Module.rank_lt_aleph0_iff.1 (hH.trans_lt Cardinal.one_lt_aleph0)
  have : CompleteSpace H := FiniteDimensional.completeSpace ℝ H
  rw [← maximal_isCyclicallyMonotone_pairingCost_iff_maximal_isMonotoneSet
    ((innerₗ H).rank_le_domain.trans hH), maximal_isCyclicallyMonotone_iff]

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Basic
public import TauCeti.Analysis.Normed.Order.DualOrderContinuity
import TauCeti.Analysis.LocallyConvex.WeakSpace.Basic
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Order.PointwiseLimit

/-!
# Grothendieck normed lattices

The dual norm of a Grothendieck normed lattice is order continuous. A decreasing sequence of
positive functionals that is weak-star null is weakly null by the Grothendieck property. Every
convex combination of its terms dominates a later term on the positive cone, so has at least the
norm of that term. The closed convex hull of the sequence is weakly closed and contains zero, so
the norms of the terms tend to zero.

Consequently every norm-bounded disjoint sequence in a Grothendieck normed lattice is weakly
null. This is the necessary condition that Kühn's characterization of Grothendieck Banach lattices
with the countable interpolation property makes sufficient, together with a condition on disjoint
weak-star null sequences of positive functionals.

## Main results

* `TauCeti.IsGrothendieck.hasSequentiallyOrderContinuousDualNorm`: decreasing weak-star null
  sequences of positive functionals are norm null.
* `TauCeti.IsGrothendieck.hasOrderContinuousDualNorm`: the dual norm is order continuous.
* `TauCeti.IsGrothendieck.tendsto_toWeakSpace_zero_of_disjoint`: norm-bounded disjoint sequences
  are weakly null.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  TU Delft master's thesis, 2019, Proposition 2.22.
* P. Meyer-Nieberg, *Banach Lattices*, Springer, 1991, Theorem 5.3.13.
-/

public section

open Filter Topology Set

namespace TauCeti

namespace IsGrothendieck

universe v

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- The functionals dominating some term of `f` on the positive cone. -/
private def dominatingSet (f : ℕ → StrongDual ℝ E) : Set (StrongDual ℝ E) :=
  {g | ∃ m, ∀ x, 0 ≤ x → f m x ≤ g x}

omit [IsOrderedAddMonoid E] [HasSolidNorm E] in
/-- For a sequence decreasing on the positive cone, the dominating functionals form a convex set. -/
private theorem convex_dominatingSet {f : ℕ → StrongDual ℝ E}
    (hdec : ∀ n x, 0 ≤ x → f (n + 1) x ≤ f n x) : Convex ℝ (dominatingSet f) := by
  have hdom {m n : ℕ} (hmn : m ≤ n) (x : E) (hx : 0 ≤ x) : f n x ≤ f m x :=
    antitone_nat_of_succ_le (f := fun n ↦ f n x) (fun n ↦ hdec n x hx) hmn
  rintro g ⟨m, hm⟩ h ⟨l, hl⟩ a b ha hb hab
  refine ⟨max m l, fun x hx ↦ ?_⟩
  have h₁ := (hdom (le_max_left m l) x hx).trans (hm x hx)
  have h₂ := (hdom (le_max_right m l) x hx).trans (hl x hx)
  calc f (max m l) x = a * f (max m l) x + b * f (max m l) x := by
        rw [← add_mul, hab, one_mul]
    _ ≤ a * g x + b * h x := by gcongr
    _ = (a • g + b • h) x := by simp

/-- For positive functionals, the closure of the dominating set lies outside the open ball whose
radius is the infimum of the norms of the terms. -/
private theorem iInf_norm_le_of_mem_closure_dominatingSet {f : ℕ → StrongDual ℝ E}
    (hpos : ∀ n, Monotone (f n)) {g : StrongDual ℝ E} (hg : g ∈ closure (dominatingSet f)) :
    ⨅ n, ‖f n‖ ≤ ‖g‖ := by
  refine closure_minimal ?_ (isClosed_le continuous_const continuous_norm) hg
  rintro g ⟨m, hm⟩
  exact (ciInf_le ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩ m).trans
    ((f m).opNorm_le_opNorm_of_monotone_of_le_of_nonneg (hpos m) hm)

/-- **Proposition 2.22.** In a Grothendieck normed lattice, decreasing weak-star null sequences
of positive functionals are norm null. -/
theorem hasSequentiallyOrderContinuousDualNorm (hE : IsGrothendieck ℝ E) :
    HasSequentiallyOrderContinuousDualNorm E := by
  intro f hpos hdec hlim
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (f n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) 0)) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ by
      simpa using isGrothendieck_iff_forall_eval_tendsto_zero.1 hE f (fun x ↦ by
        simpa using tendsto_apply_of_tendsto_apply_nonneg f (fun _ ↦ 0) hlim x) φ
  -- The weak limit `0` of the sequence lies in the weakly closed set `closure (dominatingSet f)`.
  obtain ⟨g, hg, hg0⟩ := ((convex_dominatingSet hdec).closure.isClosed_toWeakSpace_image ℝ
    isClosed_closure).mem_of_tendsto hweak
    (.of_forall fun n ↦ ⟨f n, subset_closure ⟨n, fun _ _ ↦ le_rfl⟩, rfl⟩)
  rw [(toWeakSpace ℝ (StrongDual ℝ E)).injective hg0] at hg
  have hanti : Antitone fun n ↦ ‖f n‖ := antitone_nat_of_succ_le fun n ↦
    (f (n + 1)).opNorm_le_opNorm_of_monotone_of_le_of_nonneg (hpos (n + 1)) (hdec n)
  have hinf : ⨅ n, ‖f n‖ = 0 :=
    le_antisymm (by simpa using iInf_norm_le_of_mem_closure_dominatingSet hpos hg)
      (le_ciInf fun n ↦ norm_nonneg _)
  simpa only [hinf] using tendsto_atTop_ciInf hanti ⟨0, by rintro _ ⟨n, rfl⟩; exact norm_nonneg _⟩

/-- The dual norm of a Grothendieck normed lattice is order continuous. -/
theorem hasOrderContinuousDualNorm (hE : IsGrothendieck ℝ E) :
    HasOrderContinuousDualNorm.{v} E :=
  hasOrderContinuousDualNorm_of_hasSequentiallyOrderContinuousDualNorm
    hE.hasSequentiallyOrderContinuousDualNorm

/-- In a Grothendieck normed lattice, every norm-bounded disjoint sequence is weakly null. -/
theorem tendsto_toWeakSpace_zero_of_disjoint (hE : IsGrothendieck ℝ E) {u : ℕ → E}
    (hu : Bornology.IsBounded (range u)) (hdisj : Pairwise fun i j ↦ |u i| ⊓ |u j| = 0) :
    Tendsto (fun n ↦ toWeakSpace ℝ E (u n)) atTop (𝓝 0) :=
  tendsto_toWeakSpace_zero_of_hasSequentiallyOrderContinuousDualNorm
    hE.hasSequentiallyOrderContinuousDualNorm hu hdisj

end IsGrothendieck

end TauCeti

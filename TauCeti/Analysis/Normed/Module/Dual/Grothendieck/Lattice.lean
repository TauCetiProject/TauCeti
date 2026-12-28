/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Module.Dual.Grothendieck.Basic
public import TauCeti.Analysis.Normed.Order.DualOrderContinuity
import TauCeti.Analysis.Normed.Order.Lattice.Dini
import TauCeti.Analysis.Normed.Order.Lattice.Dual
import TauCeti.Topology.Algebra.Module.WeakSpace.Basic
import TauCeti.Topology.Order.PointwiseLimit

/-!
# Grothendieck normed lattices

The dual norm of a Grothendieck normed lattice is order continuous. A decreasing sequence of
positive functionals that is weak-star null is weakly null by the Grothendieck property. In
the dual lattice this sequence is antitone, so Dini's theorem gives norm convergence to zero.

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

/-- **Proposition 2.22.** In a Grothendieck normed lattice, decreasing weak-star null sequences
of positive functionals are norm null. -/
theorem hasSequentiallyOrderContinuousDualNorm (hE : IsGrothendieck ℝ E) :
    HasSequentiallyOrderContinuousDualNorm E := by
  intro f _ hdec hlim
  have hweak : Tendsto (fun n ↦ toWeakSpace ℝ (StrongDual ℝ E) (f n)) atTop
      (𝓝 (toWeakSpace ℝ (StrongDual ℝ E) 0)) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun φ ↦ by
      simpa using isGrothendieck_iff_forall_eval_tendsto_zero.1 hE f (fun x ↦ by
        simpa using tendsto_apply_of_tendsto_apply_nonneg f (fun _ ↦ 0) hlim x) φ
  -- The sequence is antitone in the dual lattice, where Dini's theorem applies.
  let g (n : ℕ) : LatticeDual E := LatticeDual.toStrongDual.symm (f n)
  have hg : Antitone g := antitone_nat_of_succ_le fun n ↦ LatticeDual.le_def.2 fun x hx ↦ by
    simpa [g] using hdec n x hx
  have hgweak : Tendsto (fun n ↦ toWeakSpace ℝ (LatticeDual E) (g n)) atTop
      (𝓝 (toWeakSpace ℝ (LatticeDual E) 0)) := by
    let L : StrongDual ℝ E →L[ℝ] LatticeDual E :=
      LatticeDual.toStrongDual.symm.toContinuousLinearEquiv.toContinuousLinearMap
    simpa [L, g] using L.tendsto_toWeakSpace_comp hweak
  simpa [g] using (hg.tendsto_of_tendsto_toWeakSpace hgweak).norm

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

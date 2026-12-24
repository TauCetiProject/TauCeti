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
# Grothendieck lattices have an order continuous dual norm

In a normed lattice with the Grothendieck property, a decreasing sequence of positive functionals
that tends to zero at every nonnegative vector is weak-star null, hence weakly null. Dini's theorem
in the dual lattice turns weak convergence of this decreasing sequence into norm convergence. The
dual norm is therefore order continuous along sequences, and then along nets.

## Main results

* `TauCeti.IsGrothendieck.hasSequentiallyOrderContinuousDualNorm`: the statement for decreasing
  weak-star null sequences.
* `TauCeti.IsGrothendieck.hasOrderContinuousDualNorm`: the statement for decreasing nets with
  infimum zero.

## References

* P. van den Bosch, *The Grothendieck property of Weak Lp spaces and Marcinkiewicz spaces*,
  master's thesis, TU Delft, 2019, Lemma 2.4 and Proposition 2.22.
  <https://resolver.tudelft.nl/uuid:fbb37593-56dd-46ce-af07-92689af74d77>
* P. van den Bosch, the corresponding Apache-2.0 Lean formalization.
  <https://github.com/pascalvdbosch/GrothendieckMarcinkiewicz/blob/d21e468561467f1c8944006c718fea52ce016e4b/GrothendieckMarcinkiewicz/Lattice/Dini.lean>
-/

public section

open Filter Topology

namespace TauCeti

universe v

variable {E : Type*} [NormedAddCommGroup E] [Lattice E] [IsOrderedAddMonoid E] [HasSolidNorm E]
  [NormedSpace ℝ E]

/-- In a normed lattice with the Grothendieck property, every decreasing sequence of positive
functionals that tends to zero at each nonnegative vector is norm null. -/
theorem IsGrothendieck.hasSequentiallyOrderContinuousDualNorm (hE : IsGrothendieck ℝ E) :
    HasSequentiallyOrderContinuousDualNorm E := by
  intro f _ hdec hlim
  have hweak := isGrothendieck_iff_forall_eval_tendsto_zero.1 hE f fun x ↦ by
    simpa using tendsto_apply_of_tendsto_apply_nonneg f (fun _ ↦ 0) hlim x
  -- The sequence is antitone in the dual lattice, where Dini's theorem applies.
  let g (n : ℕ) : LatticeDual E := LatticeDual.toStrongDual.symm (f n)
  have hg : Antitone g := antitone_nat_of_succ_le fun n ↦ LatticeDual.le_def.2 fun x hx ↦ by
    simpa [g] using hdec n x hx
  have hgweak : Tendsto (fun n ↦ toWeakSpace ℝ (LatticeDual E) (g n)) atTop
      (𝓝 (toWeakSpace ℝ (LatticeDual E) 0)) :=
    tendsto_toWeakSpace_iff_forall_eval_tendsto.2 fun Φ ↦ by
      simpa [g] using hweak (Φ.comp
        LatticeDual.toStrongDual.symm.toContinuousLinearEquiv.toContinuousLinearMap)
  simpa [g] using (hg.tendsto_of_tendsto_toWeakSpace hgweak).norm

/-- A normed lattice with the Grothendieck property has an order continuous dual norm: every
decreasing net of positive functionals with infimum zero is norm null. -/
theorem IsGrothendieck.hasOrderContinuousDualNorm (hE : IsGrothendieck ℝ E) :
    HasOrderContinuousDualNorm.{v} E :=
  hasOrderContinuousDualNorm_of_hasSequentiallyOrderContinuousDualNorm
    hE.hasSequentiallyOrderContinuousDualNorm

end TauCeti

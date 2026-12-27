/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Combinatorics.Network.Coefficients.Basic
public import TauCeti.Combinatorics.Network.IntervalExcess

/-!
# Reflecting excess feasibility along coefficient embeddings

For data in a linearly ordered group, extending the coefficients cannot turn an infeasible
problem into a feasible one. A solution over the larger group gives the two cut inequalities
over the original group, where the interval-excess criterion produces a solution. Its image
need not be the given solution over the larger group.
-/

public section

namespace TauCeti

variable {V : Type*} {Q : V → V → Type*} {K L : Type*}
  [Fintype V] [∀ x y, Fintype (Q x y)]
  [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
  [AddCommGroup L] [Preorder L] [AddLeftMono L]
  {lo hi : Assignment Q K} {a b : V → K} {φ : K →+o L}

/-- A strictly monotone change of coefficients preserves and reflects the existence of an
assignment satisfying both arrow bounds and interval constraints on vertex excess. -/
theorem ExcessIntervalFlow.nonempty_map_iff (hφ : StrictMono φ) :
    Nonempty (ExcessIntervalFlow (lo.map φ) (hi.map φ) (φ ∘ a) (φ ∘ b)) ↔
      Nonempty (ExcessIntervalFlow lo hi a b) := by
  classical
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ⟨f.map φ⟩⟩
  have hlo : lo ≤ hi := fun x y e ↦
    hφ.le_iff_le.mp ((f.mem_Icc.1 x y e).trans (f.mem_Icc.2 x y e))
  have hab : a ≤ b := fun v ↦
    hφ.le_iff_le.mp ((f.excessAt_mem_Icc.1 v).trans (f.excessAt_mem_Icc.2 v))
  refine (ExcessIntervalFlow.nonempty_iff hlo hab).2 ⟨fun S ↦ ?_, fun S ↦ ?_⟩
  · apply hφ.le_iff_le.mp
    simpa only [map_sum, map_cutBound, Function.comp_apply] using
      (Finset.sum_le_sum fun v _ ↦ f.excessAt_mem_Icc.1 v).trans
        (sum_excessAt_le_cutBound_compl f.mem_Icc S)
  · apply hφ.le_iff_le.mp
    simpa only [map_sum, map_neg, map_cutBound, Function.comp_apply] using
      (neg_cutBound_le_sum_excessAt f.mem_Icc S).trans
        (Finset.sum_le_sum fun v _ ↦ f.excessAt_mem_Icc.2 v)

/-- A strictly monotone change of coefficients preserves and reflects feasibility for
prescribed vertex excess. -/
theorem ExcessFlow.nonempty_map_iff (hφ : StrictMono φ) :
    Nonempty (ExcessFlow (lo.map φ) (hi.map φ) (φ ∘ b)) ↔ Nonempty (ExcessFlow lo hi b) := by
  refine ⟨fun ⟨f⟩ ↦ ?_, fun ⟨f⟩ ↦ ⟨f.map φ⟩⟩
  -- Equality gives both bounds in a preorder. Only the source needs antisymmetry.
  have g : ExcessIntervalFlow (lo.map φ) (hi.map φ) (φ ∘ b) (φ ∘ b) :=
    ⟨f.val, f.mem_Icc, f.property.2.ge, f.property.2.le⟩
  exact (ExcessIntervalFlow.equivExcessFlow lo hi b).nonempty_congr.mp
    ((ExcessIntervalFlow.nonempty_map_iff hφ).mp ⟨g⟩)

end TauCeti

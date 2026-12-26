/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.NumberTheory.LocalField.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Every norm of a nonarchimedean local field is ultrametric

Let `K` be a nonarchimedean local field whose topology is given by a multiplicative norm, not
necessarily the normalized absolute value. The norm is bounded on the compact ring of integers,
which contains the powers of every natural number, so natural numbers have norm at most `1` and the
norm is ultrametric (`TauCeti.isUltrametricDist_of_isNonarchimedeanLocalField`).
-/

public section

open ValuativeRel Filter

namespace TauCeti

/-- A multiplicative norm defining the topology of a nonarchimedean local field is ultrametric. -/
theorem isUltrametricDist_of_isNonarchimedeanLocalField (K : Type*) [NormedField K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] : IsUltrametricDist K := by
  refine IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦ ?_
  obtain ⟨C, hC⟩ := (isCompact_iff_compactSpace.2
    (inferInstanceAs (CompactSpace 𝒪[K])) : IsCompact (𝒪[K] : Set K)).isBounded.exists_norm_le
  by_contra! hn
  obtain ⟨k, hk⟩ := ((tendsto_pow_atTop_atTop_of_one_lt hn).eventually_gt_atTop C).exists
  exact hk.not_ge (norm_pow (n : K) k ▸ hC _ (pow_mem (natCast_mem 𝒪[K] n) k))

end TauCeti

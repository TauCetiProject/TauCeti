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
import TauCeti.Topology.Algebra.ValuativeRel.Norm

/-!
# Every norm of a nonarchimedean local field is ultrametric

Let `K` be a nonarchimedean local field whose topology is given by a multiplicative norm, not
necessarily the normalized absolute value. The closed unit ball of the norm is the ring of integers
(`TauCeti.valuation_le_one_iff_norm_le_one`), which contains the natural numbers. So natural numbers
have norm at most `1`, and the norm is ultrametric
(`TauCeti.isUltrametricDist_of_isNonarchimedeanLocalField`).
-/

public section

open ValuativeRel

namespace TauCeti

/-- A multiplicative norm defining the topology of a nonarchimedean local field is ultrametric. -/
theorem isUltrametricDist_of_isNonarchimedeanLocalField (K : Type*) [NormedField K]
    [ValuativeRel K] [IsNonarchimedeanLocalField K] : IsUltrametricDist K :=
  IsUltrametricDist.isUltrametricDist_of_forall_norm_natCast_le_one fun n ↦
    valuation_le_one_iff_norm_le_one.1 (natCast_mem 𝒪[K] n)

end TauCeti

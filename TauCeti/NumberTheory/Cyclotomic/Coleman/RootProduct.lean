/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Coleman.Evaluation
public import TauCeti.RingTheory.PowerSeries.Frobenius.Roots
import Mathlib.Topology.Separation.Connected

/-!
# Coleman's product over the first integral cyclotomic level

For prime p, take compact totally disconnected topological coefficients with a
compatible uniformity, p-adically complete with regular p. In a Hausdorff uniform
domain with continuous addition and scalar action containing a primitive p-th root,
all p translates converge over the first integral level, including at p = 2.
See Coleman, *Division Values in Local Fields*, Theorems 4 and 11.
-/

public section

open PowerSeries
open scoped PowerSeries.WithPiTopology
namespace TauCeti.Coleman
variable (p : ℕ) [Fact p.Prime] (R Ω : Type*) [CommRing R] [CommRing Ω] [IsDomain Ω] [Algebra R Ω]
  [HasEnoughRootsOfUnity Ω p]
  [IsAdicComplete (Ideal.span {(p : R)}) R] (hp : IsSMulRegular R (p : R))
  [UniformSpace R] [IsTopologicalRing R] [CompactSpace R] [TotallyDisconnectedSpace R]
  [UniformSpace Ω] [ContinuousSMul R Ω] [T2Space Ω] [ContinuousAdd Ω]
local notation "S" => level p R Ω 0
local notation "incl" => algebraMap R S
include hp

/-- After Frobenius substitution and coefficient extension to the first integral level,
Coleman's norm of `f` equals the product of its `p` root translates. -/
theorem map_frobeniusSubst_norm_eq_prod (f : R⟦X⟧) :
    map incl (frobeniusSubst R p (@Algebra.norm R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f)) =
      ∏ i : Fin p, eval₂ (C.comp incl) (C (root p R Ω 0 ^ i.val) * (1 + X) - 1) f := by
  have hζ := isPrimitiveRoot_root_zero p R Ω (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω p)
  simpa only [cyclotomicTranslate_apply] using
    hζ.map_frobeniusSubst_norm_eq_prod_cyclotomicTranslate
      hp (continuous_algebraMap R S) (hasEval_root_zero_sub_one p R Ω) f

/-- After Frobenius substitution and coefficient extension to the first integral level,
the trace of `f` equals the sum of its `p` root translates. -/
theorem map_frobeniusSubst_trace_eq_sum (f : R⟦X⟧) :
    map incl (frobeniusSubst R p (@Algebra.trace R⟦X⟧ R⟦X⟧ _ _ (frobeniusAlgebra R p) f)) =
      ∑ i : Fin p, eval₂ (C.comp incl) (C (root p R Ω 0 ^ i.val) * (1 + X) - 1) f := by
  have hζ := isPrimitiveRoot_root_zero p R Ω (HasEnoughRootsOfUnity.exists_isPrimitiveRoot Ω p)
  simpa only [cyclotomicTranslate_apply] using
    hζ.map_frobeniusSubst_trace_eq_sum_cyclotomicTranslate
      hp (continuous_algebraMap R S) (hasEval_root_zero_sub_one p R Ω) f

end TauCeti.Coleman

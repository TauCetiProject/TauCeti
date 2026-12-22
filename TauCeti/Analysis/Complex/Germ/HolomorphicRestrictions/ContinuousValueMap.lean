/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Complex.Germ.HolomorphicRestrictions.Basic
public import TauCeti.Analysis.Complex.Germ.InductiveLimit
import Mathlib.Topology.ContinuousMap.LocallyConvex

/-!
# Continuous value map for holomorphic germs

`TauCeti.HolomorphicGermSpace.toContinuousMap` bundles `TauCeti.holomorphicGerms.toContinuousMap`
as a continuous map from the inductive-limit topology to the compact-open topology.
For compact `K`, the latter is the supremum-norm topology on `C(K, ℂ)`. Thus, in passing from
germ approximation to Runge approximation in `O(K)`, closure membership in the germ space
implies closure membership of the restrictions in `C(K, ℂ)` by
`image_closure_subset_closure_image`.
-/

public noncomputable section

namespace TauCeti.HolomorphicGermSpace

open BoundedContinuousFunction TopologicalSpace

variable {K : Set ℂ}

/-- The algebraic value map sends the germ of a bounded holomorphic function on an open
`U ⊇ K` to its values on `K`. -/
private theorem value_ofBounded {U : Opens ℂ} (h : K ⊆ U)
    (f : boundedHolomorphicFunctions ℂ U) (x : K) :
    holomorphicGerms.toContinuousMap K (equivHolomorphicGerms (ofBounded h f)) x =
      (f : U →ᵇ ℂ) (Set.inclusion h x) := by
  rw [equivHolomorphicGerms_ofBounded, holomorphicGerms.toContinuousMap_ofFun]
  exact BoundedHolomorphicFunctions.extend_apply f (Set.inclusion h x)

/-- Restrict a holomorphic germ near `K` to its values on `K`, continuously for the inductive-limit
and compact-open topologies. For compact `K`, this is the value map into the supremum-norm algebra
`C(K, ℂ)` of Rainer, *Advanced Complex Analysis*, §11. -/
def toContinuousMap {K : Set ℂ} : HolomorphicGermSpace K →A[ℂ] C(K, ℂ) where
  toAlgHom := (holomorphicGerms.toContinuousMap K).comp equivHolomorphicGerms.toAlgHom
  cont := (continuous_iff_continuous_comp_ofBounded
    ((holomorphicGerms.toContinuousMap K).comp equivHolomorphicGerms.toAlgHom).toLinearMap).2 <|
      fun U h => by
        have hEval : Continuous (fun p : boundedHolomorphicFunctions ℂ U × K =>
            (p.1 : U →ᵇ ℂ) (Set.inclusion h p.2)) :=
          continuous_eval.comp ((continuous_subtypeVal.comp continuous_fst).prodMk
            ((continuous_inclusion h).comp continuous_snd))
        exact ContinuousMap.continuous_of_continuous_uncurry _
          (hEval.congr fun ⟨f, x⟩ => (value_ofBounded h f x).symm)

/-- The underlying algebra homomorphism is the existing value map on `holomorphicGerms K`. -/
@[simp]
theorem coe_toContinuousMap :
    (toContinuousMap (K := K) : HolomorphicGermSpace K →ₐ[ℂ] C(K, ℂ)) =
      (holomorphicGerms.toContinuousMap K).comp equivHolomorphicGerms.toAlgHom := (rfl)

/-- On the germ of a bounded holomorphic function on an open `U ⊇ K`, restriction to `K`
gives the original function's values. -/
@[simp]
theorem toContinuousMap_ofBounded_apply {U : Opens ℂ} (h : K ⊆ U)
    (f : boundedHolomorphicFunctions ℂ U) (x : K) :
    toContinuousMap (ofBounded h f) x = (f : U →ᵇ ℂ) (Set.inclusion h x) :=
  value_ofBounded h f x

end TauCeti.HolomorphicGermSpace

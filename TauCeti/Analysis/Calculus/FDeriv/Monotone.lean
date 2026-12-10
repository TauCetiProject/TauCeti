/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Algebra.Order.Module.Defs
import Mathlib.Algebra.Order.Hom.Monoid
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Tactic.GCongr

/-!
# Derivatives of monotone functions on ordered spaces

A monotone real function on an ordered real normed space has a monotone derivative wherever it is
differentiable: along a nonnegative direction `v` the function `t ↦ f (x + t • v)` is monotone, so
its derivative `f' v` at `0` is nonnegative. This is the several-variable form of Mathlib's
`HasDerivAt.nonneg_of_monotone`.

## Main results

* `HasFDerivAt.monotone_of_monotone`: the derivative of a monotone function is monotone.
* `HasFDerivAt.monotone_of_monotoneOn`: the same for a function monotone on a neighbourhood of the
  point.
-/

public section

open Set Topology

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [PartialOrder F]
  [IsOrderedAddMonoid F] [PosSMulMono ℝ F] {f : F → ℝ} {f' : F →L[ℝ] ℝ} {x : F}

/-- The derivative of a monotone real function on an ordered real normed space is monotone. -/
theorem HasFDerivAt.monotone_of_monotone (hd : HasFDerivAt f f' x) (hf : Monotone f) :
    Monotone f' := by
  refine (monotone_iff_map_nonneg f').2 fun v hv ↦ ?_
  -- `HasLineDerivAt` is by definition the derivative of `t ↦ f (x + t • v)` at `0`.
  exact HasDerivAt.nonneg_of_monotone (hd.hasLineDerivAt v) fun s t hst ↦
    hf (by gcongr)

/-- The derivative at `x` of a real function on an ordered real normed space that is monotone on a
neighbourhood of `x` is monotone. -/
theorem HasFDerivAt.monotone_of_monotoneOn {s : Set F} (hd : HasFDerivAt f f' x)
    (hf : MonotoneOn f s) (hs : s ∈ 𝓝 x) : Monotone f' := by
  refine (monotone_iff_map_nonneg f').2 fun v hv ↦ ?_
  -- The line `t ↦ x + t • v` stays in `s` for `t` in an open interval around `0`.
  have hpre : (fun t : ℝ ↦ x + t • v) ⁻¹' s ∈ 𝓝 (0 : ℝ) :=
    (by fun_prop : Continuous fun t : ℝ ↦ x + t • v).continuousAt.preimage_mem_nhds
      (by simpa using hs)
  obtain ⟨a, b, ⟨ha, hb⟩, hab⟩ := mem_nhds_iff_exists_Ioo_subset.1 hpre
  have hmono : MonotoneOn (fun t : ℝ ↦ f (x + t • v)) (Ioo a b) := fun t ht t' ht' htt' ↦
    hf (hab ht) (hab ht') (add_le_add_right (smul_le_smul_of_nonneg_right htt' hv) x)
  refine (hd.hasLineDerivAt v).hasDerivWithinAt.nonneg_of_monotoneOn ?_ hmono
  -- `0` is an accumulation point of `(a, b)`, approached from the right.
  refine accPt_principal_iff_nhdsWithin.2 ((nhdsGT_neBot (0 : ℝ)).mono (nhdsWithin_le_of_mem ?_))
  filter_upwards [Ioo_mem_nhdsGT hb] with t ht
  exact ⟨⟨ha.trans ht.1, ht.2⟩, ht.1.ne'⟩

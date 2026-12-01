/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Holder.Inclusion
public import TauCeti.Analysis.Holder.OpenSet.Zero
import TauCeti.Analysis.Holder.OpenSet.Closure
import TauCeti.Analysis.Normed.Operator.Compact.Domination
import TauCeti.Topology.Algebra.Module.FiniteDimension

/-!
# Compactness of the Hölder inclusions on open sets

Let `Ω` be a totally bounded convex open set of a real normed space `E`, such as a bounded convex
open set of a finite-dimensional space, for instance the open unit disc. Let `F` be a proper normed
space, such as a finite-dimensional one, and `α < 1`. This file proves that the inclusion
`C^{1,α}(Ω, F) → C^{0,α}(Ω, F)` (`TauCeti.CkHolderSpaceOn.inclusionSuccL`) is a compact operator
(`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionSuccL`). It also proves that on a totally
bounded open set `Ω` the inclusion `C^{0,α}(Ω, F) → C^{0,β}(Ω, F)` of a smaller exponent `β < α`
is compact (`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`), by the Arzelà–Ascoli
compactness of the Hölder inclusion of bounded functions
(`TauCeti.HolderSpace.isCompactOperator_inclusionL_of_totallyBounded`). For `E` and `F`
finite-dimensional, `Ω` moreover convex and `α ≤ 1`, the inclusion
`C^{k,α}(Ω, F) → C^{k,β}(Ω, F)` is compact for every order `k`
(`TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL_of_convex`).

On a convex set an element `f` of `C^{1,α}(Ω)` is Lipschitz on `Ω` with constant `‖f‖`
(`TauCeti.CkHolderSpaceOn.lipschitzOnWith_extend`), so the inclusion factors through the space
`C^{0,1}(Ω)` of bounded Lipschitz functions on `Ω`. The inclusion `C^{0,1}(Ω) → C^{0,α}(Ω)` is
compact on the totally bounded space `Ω`
(`TauCeti.HolderSpace.isCompactOperator_inclusionL_of_totallyBounded`).

For the higher orders, every derivative field `D^i f`, `i ≤ k`, of an element `f` of `C^{k,α}(Ω)`
is `α`-Hölder on the convex set `Ω`, with constant `3 ‖f‖`
(`TauCeti.CkHolderSpaceOn.holderOnWith_iteratedFDeriv_of_le`). So `f ↦ D^i f` is a bounded map
into the Hölder space `C^{0,α}(Ω, E [×i]→L[ℝ] F)` of bounded functions, which is followed by the
compact inclusion into `C^{0,β}(Ω, E [×i]→L[ℝ] F)`; its codomain is proper because `E` and `F` are
finite-dimensional. The `C^{k,β}(Ω)` norm of `f` is at most twice the sum of the norms of these
`k + 1` compact images, so the inclusion is compact
(`IsCompactOperator.of_norm_le_mul_sum`). Convexity is used only for the fields below the top
order; across a slit the bound on `D^{i+1} f` does not control the oscillation of `D^i f`.

This is what makes a zero-order term a compact perturbation of a first-order operator in Hölder
spaces: multiplication by a coefficient `B ∈ C^{0,α}(Ω, F →L[ℝ] F)` is bounded on `C^{0,α}(Ω, F)`,
so `u ↦ B u` is compact from `C^{1,α}(Ω, F)` to `C^{0,α}(Ω, F)`, and adding it to a Fredholm
operator keeps the Fredholm property and the index.

The hypotheses on `Ω` and `F` cannot be dropped. For an infinite-dimensional `F` the constant maps
with values in the unit sphere of `F` form a bounded set of `C^{1,α}(Ω, F)`, whose distances in
`C^{0,α}(Ω, F)` are those of their values, so by Riesz's lemma it contains a sequence with no
convergent subsequence. On `Ω = ℝ` the translates of one bump function supported in `[0, 1]` by the
integers form a bounded set of `C^{1,α}(ℝ)` whose elements are at supremum distance at least the
height of the bump from each other.

## Main declarations

* `TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionSuccL`: the inclusion
  `C^{1,α}(Ω, F) → C^{0,α}(Ω, F)` is compact.
* `TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL`: on a totally bounded open set, the
  inclusion `C^{0,α}(Ω, F) → C^{0,β}(Ω, F)` is compact for `β < α`.
* `TauCeti.CkHolderSpaceOn.isCompactOperator_inclusionL_of_convex`: on a totally bounded convex
  open set of a finite-dimensional space, with finite-dimensional values and `α ≤ 1`, the
  inclusion `C^{k,α}(Ω, F) → C^{k,β}(Ω, F)` is compact for `β < α` and every `k`.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 6.33.
-/

public section

noncomputable section

namespace TauCeti.CkHolderSpaceOn

open Set TopologicalSpace
open scoped NNReal

variable {α : ℝ≥0} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Ω : Opens E}
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- On a convex open set, an element `f` of `C^{1,α}(Ω)` is `‖f‖`-Lipschitz as a function on `Ω`.
-/
private theorem lipschitzWith_toBoundedContinuousFunction (hconv : Convex ℝ (Ω : Set E))
    (f : CkHolderSpaceOn 1 α Ω F) : LipschitzWith ‖f‖₊ f.toBoundedContinuousFunction := by
  intro x y
  simpa using (f.lipschitzOnWith_extend hconv).to_restrict x y

/-- On a convex open set, an element of `C^{1,α}(Ω)` as a bounded Lipschitz function on `Ω`, an
element of `C^{0,1}(Ω)`. -/
private def toLipschitz (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F) :
    HolderSpace 1 Ω F :=
  HolderSpace.ofBoundedContinuousFunction f.toBoundedContinuousFunction
    (holderWith_one.2 (lipschitzWith_toBoundedContinuousFunction hconv f)).memHolder

private theorem toLipschitz_apply (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F)
    (x : Ω) : toLipschitz hconv f x = f x := by
  rw [toLipschitz, HolderSpace.ofBoundedContinuousFunction_apply, coe_toBoundedContinuousFunction]

/-- On a convex open set, the inclusion `C^{1,α}(Ω) → C^{0,1}(Ω)`, of norm at most `2`. -/
private def toLipschitzL (hconv : Convex ℝ (Ω : Set E)) :
    CkHolderSpaceOn 1 α Ω F →L[ℝ] HolderSpace 1 Ω F :=
  LinearMap.mkContinuous
    { toFun := toLipschitz hconv
      map_add' f g := HolderSpace.ext fun x ↦ by simp [toLipschitz_apply]
      map_smul' c f := HolderSpace.ext fun x ↦ by simp [toLipschitz_apply] } 2 fun f ↦ by
    have hK : HolderWith ‖f‖₊ 1 (toLipschitz hconv f) := fun x y ↦ by
      rw [toLipschitz_apply, toLipschitz_apply]
      simpa using holderWith_one.2 (lipschitzWith_toBoundedContinuousFunction hconv f) x y
    refine (HolderSpace.norm_le_of_norm_le_of_holderWith (norm_nonneg f) (fun x ↦ ?_) hK).trans_eq
      ?_
    · rw [toLipschitz_apply]
      exact f.norm_apply_le x
    · rw [coe_nnNorm]
      ring

/-- The inclusion `toLipschitzL` does not change values. -/
private theorem toLipschitzL_apply (hconv : Convex ℝ (Ω : Set E)) (f : CkHolderSpaceOn 1 α Ω F)
    (x : Ω) : toLipschitzL hconv f x = f x := by
  simp [toLipschitzL, toLipschitz_apply]

/-- **Compactness of `C^{1,α}(Ω) → C^{0,α}(Ω)`.** On a totally bounded convex open set `Ω`, with
values in a proper space and for `α < 1`, the inclusion `C^{1,α}(Ω, F) → C^{0,α}(Ω, F)` is a compact
operator. -/
theorem isCompactOperator_inclusionSuccL [ProperSpace F] (hΩ : TotallyBounded (Ω : Set E))
    (hconv : Convex ℝ (Ω : Set E)) (hα : α < 1) :
    IsCompactOperator (inclusionSuccL (k := 0) (F := F) hconv hα.le) := by
  have hΩ' : TotallyBounded (univ : Set Ω) := by
    have h := totallyBounded_preimage (isUniformInducing_val (Ω : Set E)) hΩ
    rwa [Subtype.coe_preimage_self] at h
  -- The inclusion is `C^{1,α}(Ω) → C^{0,1}(Ω) → C^{0,α}(Ω)`, read back in `C^{0,α}(Ω)`.
  have h : inclusionSuccL (k := 0) (F := F) hconv hα.le =
      (zeroEquivHolderSpace.symm.toLinearIsometry.toContinuousLinearMap ∘L
        HolderSpace.inclusionL (X := Ω) (Y := F) (show α ≤ 1 from hα.le) ∘L toLipschitzL hconv) :=
    ContinuousLinearMap.ext fun f ↦ ext fun x ↦ by simp [toLipschitzL_apply]
  rw [h, ContinuousLinearMap.coe_comp]
  exact ((HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hα).comp_clm
    (toLipschitzL hconv)).clm_comp _

/-- **Compactness of `C^{0,α}(Ω) → C^{0,β}(Ω)`.** On a totally bounded open set `Ω`, with values
in a proper space, the inclusion `C^{0,α}(Ω, F) → C^{0,β}(Ω, F)` is a compact operator for every
`β < α`. -/
theorem isCompactOperator_inclusionL [ProperSpace F] (hΩ : TotallyBounded (Ω : Set E))
    {β : ℝ≥0} (hβα : β < α) :
    IsCompactOperator (inclusionL (k := 0) (Ω := Ω) (F := F) hβα.le) := by
  have hΩ' : TotallyBounded (univ : Set Ω) := by
    have h := totallyBounded_preimage (isUniformInducing_val (Ω : Set E)) hΩ
    rwa [Subtype.coe_preimage_self] at h
  -- The inclusion is the Hölder inclusion of bounded functions on `Ω`, read in `C^{0,·}(Ω)`.
  have h : inclusionL (k := 0) (Ω := Ω) (F := F) hβα.le =
      (zeroEquivHolderSpace.symm.toLinearIsometry.toContinuousLinearMap ∘L
        HolderSpace.inclusionL (X := Ω) (Y := F) hβα.le ∘L
          zeroEquivHolderSpace.toLinearIsometry.toContinuousLinearMap) :=
    ContinuousLinearMap.ext fun f ↦ ext fun x ↦ by simp
  rw [h, ContinuousLinearMap.coe_comp]
  exact ((HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hβα).comp_clm _).clm_comp _

/-- On a convex open set and for `α ≤ 1`, the `i`-th derivative field of an element of
`C^{k,α}(Ω)`, as an element of the Hölder space `C^{0,α}(Ω)` of bounded functions, of norm at
most `4 ‖f‖`. -/
private def iteratedFDerivHolderOfLeL {k : ℕ} (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1)
    (i : Fin (k + 1)) : CkHolderSpaceOn k α Ω F →L[ℝ] HolderSpace α Ω (E [×i]→L[ℝ] F) :=
  LinearMap.mkContinuous
    { toFun f := HolderSpace.ofBoundedContinuousFunction (f.iteratedFDeriv i) <| by
        have h := (f.holderOnWith_iteratedFDeriv_of_le f.extend_apply hconv hα
          (Nat.lt_succ_iff.1 i.isLt)).holderWith
        rw [show (Ω : Set E).domRestrict (_root_.iteratedFDeriv ℝ i f.extend) =
          (f.iteratedFDeriv i : Ω → E [×i]→L[ℝ] F) from
            funext (f.iteratedFDeriv_extend i)] at h
        exact h.memHolder
      map_add' f g := HolderSpace.ext fun x ↦ by
        simp [HolderSpace.ofBoundedContinuousFunction_apply, iteratedFDeriv_add]
      map_smul' c f := HolderSpace.ext fun x ↦ by
        simp [HolderSpace.ofBoundedContinuousFunction_apply, iteratedFDeriv_smul] }
    4 fun f ↦ by
      refine (HolderSpace.norm_le_of_norm_le_of_holderWith (M := ‖f‖) (K := 3 * ‖f‖₊)
        (norm_nonneg f) (fun x ↦ ?_) ?_).trans_eq ?_
      · simpa [HolderSpace.ofBoundedContinuousFunction_apply] using
          ((f.iteratedFDeriv i).norm_coe_le_norm x).trans (f.norm_iteratedFDeriv_le i)
      · have h := (f.holderOnWith_iteratedFDeriv_of_le f.extend_apply hconv hα
          (Nat.lt_succ_iff.1 i.isLt)).holderWith
        refine fun x y ↦ ?_
        simpa [HolderSpace.ofBoundedContinuousFunction_apply, f.iteratedFDeriv_extend] using h x y
      · push_cast
        ring

private theorem iteratedFDerivHolderOfLeL_apply {k : ℕ} (hconv : Convex ℝ (Ω : Set E))
    (hα : α ≤ 1) (i : Fin (k + 1)) (f : CkHolderSpaceOn k α Ω F) (x : Ω) :
    iteratedFDerivHolderOfLeL hconv hα i f x = f.iteratedFDeriv i x := by
  simp [iteratedFDerivHolderOfLeL, HolderSpace.ofBoundedContinuousFunction_apply]

/-- **Compactness of `C^{k,α}(Ω) → C^{k,β}(Ω)`.** On a totally bounded convex open set `Ω` of a
finite-dimensional space, with values in a finite-dimensional space and for `α ≤ 1`, the inclusion
`C^{k,α}(Ω, F) → C^{k,β}(Ω, F)` is a compact operator for every `β < α` and every order `k`. -/
theorem isCompactOperator_inclusionL_of_convex [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    {k : ℕ} (hΩ : TotallyBounded (Ω : Set E)) (hconv : Convex ℝ (Ω : Set E)) (hα : α ≤ 1)
    {β : ℝ≥0} (hβα : β < α) :
    IsCompactOperator (inclusionL (k := k) (Ω := Ω) (F := F) hβα.le) := by
  have hΩ' : TotallyBounded (univ : Set Ω) := by
    have h := totallyBounded_preimage (isUniformInducing_val (Ω : Set E)) hΩ
    rwa [Subtype.coe_preimage_self] at h
  -- Each derivative field, read in the Hölder space of exponent `β`, is a compact operator.
  let K (i : Fin (k + 1)) : CkHolderSpaceOn k α Ω F →L[ℝ] HolderSpace β Ω (E [×i]→L[ℝ] F) :=
    HolderSpace.inclusionL hβα.le ∘L iteratedFDerivHolderOfLeL hconv hα i
  have hK (i : Fin (k + 1)) : IsCompactOperator (K i) :=
    (HolderSpace.isCompactOperator_inclusionL_of_totallyBounded hΩ' hβα).comp_clm _
  have hKf (i : Fin (k + 1)) (f : CkHolderSpaceOn k α Ω F) :
      (K i f).toBoundedContinuousFunction = (inclusionL hβα.le f).iteratedFDeriv i := by
    ext x
    simp [K, iteratedFDerivHolderOfLeL_apply]
  refine IsCompactOperator.of_norm_le_mul_sum (C := 2) (inclusionL hβα.le).toLinearMap K hK
    fun f ↦ ?_
  have hsup (i : Fin (k + 1)) : ‖(inclusionL hβα.le f).iteratedFDeriv i‖ ≤ ‖K i f‖ :=
    hKf i f ▸ (K i f).norm_toBoundedContinuousFunction_le
  have hlast : (nnHolderNorm β ((inclusionL hβα.le f).iteratedFDeriv (Fin.last k) :
      Ω → E [×k]→L[ℝ] F) : ℝ) ≤ ‖K (Fin.last k) f‖ :=
    hKf (Fin.last k) f ▸ (K (Fin.last k) f).nnHolderNorm_le
  rw [ContinuousLinearMap.coe_coe, norm_eq]
  calc ∑ i, ‖(inclusionL hβα.le f).iteratedFDeriv i‖ +
        (nnHolderNorm β ((inclusionL hβα.le f).iteratedFDeriv (Fin.last k) :
          Ω → E [×k]→L[ℝ] F) : ℝ)
      ≤ ∑ i, ‖K i f‖ + ∑ i, ‖K i f‖ :=
        add_le_add (Finset.sum_le_sum fun i _ ↦ hsup i) (hlast.trans
          (Finset.single_le_sum (fun i _ ↦ norm_nonneg (K i f)) (Finset.mem_univ _)))
    _ = 2 * ∑ i, ‖K i f‖ := by ring

end TauCeti.CkHolderSpaceOn

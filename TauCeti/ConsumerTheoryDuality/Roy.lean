/-
Copyright (c) 2026 Tau Ceti Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti Project
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import TauCeti.ConsumerTheoryDuality.IndirectUtility

/-!
# Roy's identity

Write `V (q, m') = v(q, m')` for the indirect utility as a function of prices and income
together. Roy's identity says that every bundle `x` in the Marshallian demand at `(p, m)`
satisfies `∂V/∂pⱼ + xⱼ ∂V/∂m = 0`, so that `xⱼ = −(∂V/∂pⱼ)/(∂V/∂m)` where `∂V/∂m ≠ 0`.

No semicontinuity or nonsatiation of `u` and no uniqueness of demand is assumed. Where `V` is
not differentiable, `fderiv` is `0` and both identities hold trivially. The partial derivative
in `pⱼ` is `fderiv` applied to `(Pi.single j 1, 0)`, and the partial derivative in `m` is
`fderiv` applied to `(0, 1)`.

## Implementation notes

The proof is the direct envelope argument. Along the compensated path
`q ↦ (q, m + (q - p) ⬝ᵥ x)` the bundle `x` stays affordable, so `V` stays at least `u x` near
`p` and has a local minimum at `p`, where it equals `u x`. Where `V` is differentiable it is
continuous, which keeps it away from the value `0` that `sSup` takes on a set unbounded above.

## References

* Kim C. Border, *Duality Approach to Demand Properties*, Caltech notes (2020), p. 1, and
  *A Traditional Derivation of Demand Properties*, Caltech notes, Roy's Law, p. 9; both under
  smoothness assumptions on `u` and with a unique interior demand.
-/

public section

namespace TauCeti.ConsumerTheoryDuality

variable {ι : Type*} [Fintype ι] {u : (ι → ℝ) → ℝ} {p x : ι → ℝ} {m : ℝ}

/-- Along the compensated path `q ↦ (q, m + (q - p) ⬝ᵥ x)` through a demanded bundle `x`, the
indirect utility has a local minimum at `p` whenever it is continuous at `(p, m)`. -/
private theorem isLocalMin_indirectUtility_compensated (hx : x ∈ marshallianDemand u p m)
    (hcont : ContinuousAt (Function.uncurry (indirectUtility u)) (p, m)) :
    IsLocalMin (fun q => indirectUtility u q (m + (q - p) ⬝ᵥ x)) p := by
  obtain ⟨hx₀, hxcost⟩ := mem_budgetSet_iff.mp (mem_marshallianDemand_iff.mp hx).1
  have hmem : ∀ q, x ∈ budgetSet q (m + (q - p) ⬝ᵥ x) := fun q =>
    mem_budgetSet_iff.mpr ⟨hx₀, by rw [sub_dotProduct]; linarith⟩
  have hpath : ContinuousAt (fun q : ι → ℝ => (q, m + (q - p) ⬝ᵥ x)) p :=
    (continuous_id.prodMk (continuous_const.add
      ((continuous_id.sub continuous_const).dotProduct continuous_const))).continuousAt
  have hg : ContinuousAt (fun q => indirectUtility u q (m + (q - p) ⬝ᵥ x)) p :=
    hcont.comp_of_eq hpath (by simp)
  have hgp : indirectUtility u p (m + (p - p) ⬝ᵥ x) = u x := by
    simpa using indirectUtility_eq_of_mem_marshallianDemand hx
  have key : ∀ᶠ q in nhds p, u x ≤ indirectUtility u q (m + (q - p) ⬝ᵥ x) := by
    rcases le_or_gt (u x) 0 with hux | hux
    · exact Filter.Eventually.of_forall fun q =>
        (le_indirectUtility_or_eq_zero (hmem q)).elim id fun h => h ▸ hux
    · -- Near `p` the indirect utility along the path is positive, so it is not the value `0`
      -- of an unbounded supremum.
      have hpos : 0 < indirectUtility u p (m + (p - p) ⬝ᵥ x) := hgp ▸ hux
      filter_upwards [hg.eventually_const_lt hpos] with q hq
      exact (le_indirectUtility_or_eq_zero (hmem q)).resolve_right hq.ne'
  exact key.mono fun q hq => hgp.trans_le hq

/-- **Roy's identity**, derivative form. If `V (q, m') = v(q, m')` has derivative `L` at
`(p, m)`, then `L (w, w ⬝ᵥ x) = 0` for every bundle `x` demanded at `(p, m)` and every price
direction `w`. -/
theorem roy_identity_of_hasFDerivAt (hx : x ∈ marshallianDemand u p m)
    {L : (ι → ℝ) × ℝ →L[ℝ] ℝ} (hL : HasFDerivAt (Function.uncurry (indirectUtility u)) L (p, m))
    (w : ι → ℝ) : L (w, w ⬝ᵥ x) = 0 := by
  let c : (ι → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap (dotProductBilin ℝ ℝ x)
  have hc : ∀ q, c q = q ⬝ᵥ x := fun q => by
    simp [c, dotProduct_comm]
  have hpath : HasFDerivAt (fun q : ι → ℝ => (q, m + (q - p) ⬝ᵥ x))
      ((ContinuousLinearMap.id ℝ (ι → ℝ)).prod c) p := by
    refine (hasFDerivAt_id p).prodMk ?_
    have := (c.hasFDerivAt.comp p ((hasFDerivAt_id p).sub_const p)).const_add m
    simpa [Function.comp_def, hc] using this
  have hpm : ((p, m + (p - p) ⬝ᵥ x) : (ι → ℝ) × ℝ) = (p, m) := by simp
  have hcomp := (hpm ▸ hL : HasFDerivAt _ L (p, m + (p - p) ⬝ᵥ x)).comp p hpath
  have hzero := (isLocalMin_indirectUtility_compensated hx hL.continuousAt).hasFDerivAt_eq_zero
    hcomp
  simpa [hc] using congrArg (fun f => f w) hzero

variable [DecidableEq ι]

/-- **Roy's identity**. For every bundle `x` demanded at `(p, m)` and every good `j`, the
partial derivatives of `V (q, m') = v(q, m')` at `(p, m)` satisfy
`∂V/∂pⱼ + xⱼ ∂V/∂m = 0`. -/
theorem roy_identity (hx : x ∈ marshallianDemand u p m) (j : ι) :
    fderiv ℝ (Function.uncurry (indirectUtility u)) (p, m) (Pi.single j 1, 0) +
      x j * fderiv ℝ (Function.uncurry (indirectUtility u)) (p, m) (0, 1) = 0 := by
  by_cases hd : DifferentiableAt ℝ (Function.uncurry (indirectUtility u)) (p, m)
  · have h := roy_identity_of_hasFDerivAt hx hd.hasFDerivAt (Pi.single j 1)
    have hsplit : ((Pi.single j 1, Pi.single j 1 ⬝ᵥ x) : (ι → ℝ) × ℝ) =
        (Pi.single j 1, 0) + x j • (0, 1) := by
      simp
    rwa [hsplit, map_add, map_smul, smul_eq_mul] at h
  · simp [fderiv_zero_of_not_differentiableAt hd]

/-- **Roy's identity**, quotient form. Where `∂V/∂m ≠ 0`, every bundle `x` demanded at
`(p, m)` has `xⱼ = −(∂V/∂pⱼ)/(∂V/∂m)`. -/
theorem roy_identity_apply_eq_neg_div (hx : x ∈ marshallianDemand u p m)
    (hm : fderiv ℝ (Function.uncurry (indirectUtility u)) (p, m) (0, 1) ≠ 0) (j : ι) :
    x j = -fderiv ℝ (Function.uncurry (indirectUtility u)) (p, m) (Pi.single j 1, 0) /
      fderiv ℝ (Function.uncurry (indirectUtility u)) (p, m) (0, 1) := by
  rw [eq_div_iff hm]
  linarith [roy_identity hx j]

end TauCeti.ConsumerTheoryDuality

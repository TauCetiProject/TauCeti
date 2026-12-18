/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import TauCeti.Analysis.Calculus.Clarke.Basic
import Mathlib.Data.Fintype.Order
import TauCeti.Analysis.Calculus.Clarke.SmoothConvex
import TauCeti.Analysis.Convex.DualHull
import TauCeti.Topology.Order.Lattice

/-!
# The max rule for Clarke's generalized gradient

Let `f i`, for `i` in a finite nonempty index type, be real functions on a real normed space, all
continuous at `x`, and let `F y = ⨆ i, f i y` be their pointwise maximum. Call `i` *active* at `x`
when `f i x = F x`. If every active `f i` is strictly differentiable at `x` with derivative
`f' i`, then Clarke's generalized directional derivative of `F` is the largest active derivative,

`F°(x; v) = max {f' i v | i active at x}`,

and Clarke's generalized gradient of `F` at `x` is the convex hull of the active derivatives
(F. Clarke, *Functional Analysis, Calculus of Variations and Optimal Control*, GTM 264, Springer
2013, Corollary 10.23, p. 206, for continuously differentiable `f i`). Inactive functions need not
be differentiable at `x`.

For the upper bound on `F°(x; v)`: near `x` only active indices attain the maximum, so for `y`
near `x` and an index `k` attaining the maximum at `y + t • v`,
`F (y + t • v) - F y ≤ f k (y + t • v) - f k y`, and the difference quotients of the active `f k`
tend to `f' k v` by strict differentiability. For the lower bound, along the base point `y = x`
the difference quotients of `F` dominate those of each active `f i`. The generalized gradient is
then the set of functionals dominated in every direction by some active derivative, which is
their convex hull (`Set.Finite.mem_convexHull_image_iff_forall_exists_apply_le`).

## Main results

* `TauCeti.clarkeDirDeriv_iSup_eq`: `F°(x; v)` is the largest value `f' i v` over the active `i`.
* `TauCeti.clarkeSubdiff_iSup_eq_convexHull`: the max rule, `∂F(x)` is the convex hull of the
  derivatives of the active functions.
-/

public section

noncomputable section

open Filter Topology Set

namespace TauCeti

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Finite ι] [Nonempty ι]
  {f : ι → E → ℝ} {f' : ι → StrongDual ℝ E} {x : E}

/-- **Clarke's derivative of a finite maximum.** If finitely many functions are continuous at `x`
and those active at `x` are strictly differentiable there, Clarke's generalized directional
derivative of their maximum is the largest directional derivative of an active function. -/
theorem clarkeDirDeriv_iSup_eq (hc : ∀ i, ContinuousAt (f i) x)
    (hf : ∀ i, f i x = ⨆ j, f j x → HasStrictFDerivAt (f i) (f' i) x) (v : E) :
    clarkeDirDeriv (fun y ↦ ⨆ i, f i y) x v =
      ⨆ i ∈ {i | f i x = ⨆ j, f j x}, ((f' i v : ℝ) : EReal) := by
  set F : E → ℝ := fun y ↦ ⨆ i, f i y
  refine le_antisymm (le_of_forall_gt_imp_ge_of_dense fun c hc' ↦ ?_)
    (iSup₂_le fun i hi ↦ ?_)
  · -- Eventually every active difference quotient lies below `c`, and so does that of `F`.
    have hlt : ∀ᶠ p in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ), ∀ i, f i x = ⨆ j, f j x →
        ((((f i (p.1 + p.2 • v) - f i p.1) / p.2 : ℝ)) : EReal) < c :=
      eventually_all.2 fun i ↦ by
        by_cases hi : f i x = ⨆ j, f j x
        · exact (((continuous_coe_real_ereal.tendsto _).comp
            ((hf i hi).tendsto_clarke_slope v)).eventually_lt_const
            ((le_iSup₂ (f := fun i (_ : i ∈ {i | f i x = ⨆ j, f j x}) ↦
              ((f' i v : ℝ) : EReal)) i hi).trans_lt hc')).mono fun _ h _ ↦ h
        · exact .of_forall fun _ h ↦ absurd h hi
    rw [clarkeDirDeriv_def]
    refine limsup_le_of_le (by isBoundedDefault) ?_
    filter_upwards [hlt, (tendsto_fst.comp (tendsto_add_smul_fst_nhds_prod_nhdsGT x v)).eventually
      (eventually_forall_eq_ciSup_imp_eq_ciSup hc), tendsto_snd.eventually self_mem_nhdsWithin]
      with p hp hact (ht : 0 < p.2)
    obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := fun j ↦ f j (p.1 + p.2 • v))
    refine le_of_lt (lt_of_le_of_lt (EReal.coe_le_coe_iff.2 ?_) (hp k (hact k hk)))
    refine div_le_div_of_nonneg_right ?_ ht.le
    have := le_ciSup (Finite.bddAbove_range fun j ↦ f j p.1) k
    simp only [F] at hk ⊢
    linarith
  · -- Along the base point `x`, the difference quotients of `F` dominate those of `f i`.
    have hφ : Tendsto (fun t : ℝ ↦ (x, t)) (𝓝[>] 0) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) :=
      tendsto_const_nhds.prodMk tendsto_id
    calc ((f' i v : ℝ) : EReal)
        = limsup (fun t : ℝ ↦ (((f i (x + t • v) - f i x) / t : ℝ) : EReal)) (𝓝[>] 0) :=
          (((continuous_coe_real_ereal.tendsto _).comp
            (((hf i hi).tendsto_clarke_slope v).comp hφ)).limsup_eq).symm
      _ ≤ limsup (fun t : ℝ ↦ (((F (x + t • v) - F x) / t : ℝ) : EReal)) (𝓝[>] 0) := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
          refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right ?_ ht.le)
          have := le_ciSup (Finite.bddAbove_range fun j ↦ f j (x + t • v)) i
          simp only [F]
          linarith [show f i x = ⨆ j, f j x from hi]
      _ ≤ clarkeDirDeriv F x v := by
          rw [clarkeDirDeriv_def]
          exact limsup_le_limsup_of_le
            (u := fun p : E × ℝ ↦ (((F (p.1 + p.2 • v) - F p.1) / p.2 : ℝ) : EReal)) hφ

/-- **The max rule** (Clarke, Corollary 10.23, p. 206). If finitely many functions are continuous
at `x` and those active at `x` are strictly differentiable there, the generalized gradient of
their maximum at `x` is the convex hull of the derivatives of the active functions. -/
theorem clarkeSubdiff_iSup_eq_convexHull (hc : ∀ i, ContinuousAt (f i) x)
    (hf : ∀ i, f i x = ⨆ j, f j x → HasStrictFDerivAt (f i) (f' i) x) :
    clarkeSubdiff (fun y ↦ ⨆ i, f i y) x = convexHull ℝ (f' '' {i | f i x = ⨆ j, f j x}) := by
  set A := {i | f i x = ⨆ j, f j x}
  have hA : A.Nonempty := exists_eq_ciSup_of_finite.imp fun _ h ↦ h
  -- Pass to linear functionals, where hulls of finite families are described by domination.
  let e := ContinuousLinearMap.coeLM (R := ℝ) ℝ (M := E) (N₃ := ℝ)
  ext ζ
  rw [mem_clarkeSubdiff_iff, ← (ContinuousLinearMap.coe_injective (R₁ := ℝ)).mem_set_image (f := e),
    e.image_convexHull, image_image,
    (Set.toFinite A).mem_convexHull_image_iff_forall_exists_apply_le]
  refine forall_congr' fun v ↦ ?_
  rw [clarkeDirDeriv_iSup_eq hc hf v]
  refine ⟨fun h ↦ ?_, fun ⟨i, hi, h⟩ ↦ le_iSup₂_of_le i hi (EReal.coe_le_coe_iff.2 h)⟩
  obtain ⟨i, hi, hmax⟩ := (Set.toFinite A).exists_maximalFor (fun i ↦ f' i v) A hA
  refine ⟨i, hi, EReal.coe_le_coe_iff.1 (h.trans (iSup₂_le fun j hj ↦ ?_))⟩
  exact EReal.coe_le_coe_iff.2 ((le_total (f' j v) (f' i v)).elim id (hmax hj))

end TauCeti

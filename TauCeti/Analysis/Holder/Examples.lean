/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Holder.LocalSpace
public import TauCeti.Analysis.Holder.OpenSet.Basic
public import TauCeti.MeasureTheory.Function.Campanato
public import Mathlib.Basic.Real.Sign
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import TauCeti.Analysis.Holder.CompLinear
import TauCeti.Analysis.Holder.MeanValue
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Analysis.SpecialFunctions.Integrability.Log
import TauCeti.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Analysis.SpecialFunctions.Pow.Regularity
import TauCeti.MeasureTheory.Function.BoundedMeanOscillation.Log
import TauCeti.MeasureTheory.Function.Campanato.BoundedMeanOscillation
import TauCeti.Topology.Instances.Real.Sign

/-!
# Examples of Hölder and Campanato spaces

This file computes the basic examples that calibrate the Hölder spaces `C^{k,α}(Ω)` on an open
set (`TauCeti.CkHolderSpaceOn`) and the Campanato spaces `𝓛^{p,λ}(Ω)`
(`TauCeti.MeasureTheory.campanatoSeminormPow`). They show what the definitions see and which
hypotheses of the general theorems are needed.

* **The cusp.** On `(-1, 1)` and for `0 < α ≤ 1`, the function `|x|^α` has `α`-Hölder seminorm
  exactly `1` (`TauCeti.holderOnWith_abs_rpow_Ioo_iff`); for `α = 1` this is the Lipschitz
  constant `1` of `|x|` (`TauCeti.lipschitzOnWith_abs_Ioo_iff`). It is `β`-Hölder for no
  `β > α` (`TauCeti.not_holderOnWith_abs_rpow_Ioo`), so the exponent of a Hölder space measures
  the sharp order of vanishing.
* **The seminorm is global.** On `Ω = (-1, 0) ∪ (0, 1)` the sign function is smooth with
  vanishing derivatives, and it lies in `C^{k,α}(Ω)` for every `k ≥ 1`
  (`TauCeti.exists_ckHolderSpaceOn_eq_sign`), since only the `k`-th derivative carries a
  Hölder condition. It does not lie in `C^{0,α}(Ω)` for `α > 0`
  (`TauCeti.not_exists_ckHolderSpaceOn_zero_eq_sign`): its Hölder quotient across the gap is
  unbounded. So the inclusion `C^{1,α}(Ω) ⊆ C^{0,α}(Ω)`, which holds on convex open sets
  (`TauCeti.CkHolderSpaceOn.inclusionSuccL`), fails on this non-convex set.
* **Boundedness.** `1/x` is smooth on `(0, 1)` but lies in no `C^{k,α}((0, 1))`, being unbounded
  (`TauCeti.not_exists_ckHolderSpaceOn_eq_inv`).
* **The local spaces do not see these obstructions.** The local space `C^{k,α}_loc(Ω)`
  (`TauCeti.CkHolderSpaceLoc`) only asks for Hölder bounds on compact subsets of `Ω`. On every open
  `Ω ⊆ ℝ` not containing `0`, the sign function lies in `C^{k,α}_loc(Ω)` for every `k` and every
  `α` (`TauCeti.exists_ckHolderSpaceLoc_eq_sign`), and `1/x` for every `k` and every `α ≤ 1`
  (`TauCeti.exists_ckHolderSpaceLoc_eq_inv`). Likewise `x²` lies in `C^{k,α}_loc(ℝ)` for every
  `k` and every `α ≤ 1` (`TauCeti.exists_ckHolderSpaceLoc_eq_sq`), but in no bounded space
  `C_b^{k,α}(ℝ)` (`TauCeti.CkHolderSpace.not_exists_coe_eq_sq`). So the global seminorm and the
  supremum bounds of `C^{k,α}(Ω)` are what exclude these functions.
* **The supremum bound makes the exponents comparable.** For `β ≤ α` the inclusion
  `C^{k,α} ⊆ C^{k,β}` holds for functions with bounded derivatives on every normed space
  (`TauCeti.CkHolderSpace.inclusionL`). Without the supremum bound it fails on the whole space:
  for `0 < α ≤ 1` and a nonzero continuous linear functional `ℓ`, the `k`-th derivative of
  `|ℓ x| ^ (k + α)` is `β`-Hölder on the whole space exactly for `β = α`
  (`ContinuousLinearMap.exists_holderWith_iteratedFDeriv_abs_apply_rpow_iff`). So on every
  nontrivial real normed space, for instance `ℝⁿ` with `n ≥ 1`, some `Cᵏ` function has `α`-Hölder
  `k`-th derivative and is `β`-Hölder for no other exponent
  (`TauCeti.exists_contDiff_and_forall_exists_holderWith_iteratedFDeriv_iff`): for `β < α` the
  Hölder bound fails at infinity, for `β > α` at the origin.
* **The dimension in Campanato's exponent.** For `n = 1` and `p = 2`, Campanato's
  characterization `𝓛^{p,n + p α} = C^{0,α}` predicts that `|x|^α` lies in `𝓛^{2,1+2α}((-1, 1))`
  (`TauCeti.campanatoSeminormPow_abs_rpow_Ioo_ne_top`) and not in `𝓛^{2,2+2α}((-1, 1))`
  (`TauCeti.campanatoSeminormPow_abs_rpow_Ioo_eq_top`), the space the two-dimensional value
  `n = 2` of the dimension would give. The second fact is read off from the characterization
  itself: membership in `𝓛^{2,2+2α}` would make `|x|^α` Hölder of exponent `α + 1/2`.
* **The endpoint `λ = n`.** On a space of dimension `n` with an additive Haar measure, the
  function `log ‖x‖` has the same rescaled mean oscillation
  `r^(-n) ∫_{closedBall 0 r} |u - u_{0,r}|` on every ball centred at the origin
  (`TauCeti.ofReal_rpow_neg_mul_setLIntegral_log_norm_sub_eq`), and it lies in the Campanato space
  `𝓛^{1,n}(Ω)` of every set `Ω` (`TauCeti.campanatoSeminormPow_log_norm_ne_top`, with the explicit
  bound `TauCeti.campanatoSeminormPow_log_norm_le`), because `𝓛^{1,n}` contains the functions of
  bounded mean oscillation. Yet on no neighbourhood of the origin does it agree almost everywhere
  with a Hölder function (`TauCeti.not_exists_holderOnWith_ae_eq_log_norm`), since it is
  unbounded there, and on the whole space it lies in no `𝓛^{1,n+α}` with `α > 0`
  (`TauCeti.campanatoSeminormPow_univ_log_norm_eq_top`). So Campanato's characterization
  `𝓛^{p,n + p α} = C^{0,α}` needs `α > 0`.

The exponents above one are treated in general beside the definitions: on a preconnected open
set a Hölder bound of exponent `r > 1` forces constancy (`HolderOnWith.eq_of_one_lt`), so
`C^{0,α}(Ω)` for `α > 1` consists of constants
(`TauCeti.CkHolderSpaceOn.apply_eq_apply_of_one_lt`) and so does `𝓛^{p,λ}(Ω)` for `λ > n + p`
(`TauCeti.MeasureTheory.exists_ae_eq_const_iff_campanatoSeminormPow_ne_top`).

## References

* D. Gilbarg and N. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Section 4.1.
* M. Giaquinta, L. Martinazzi, *An Introduction to the Regularity Theory for Elliptic Systems,
  Harmonic Maps and Minimal Graphs*, Section 5.1 and Theorem 5.5.
-/

public section

open Filter MeasureTheory Metric Set TopologicalSpace TauCeti.MeasureTheory
open scoped ENNReal NNReal Topology

namespace TauCeti

/-! ### The cusp `|x|^α` -/

/-- On `(-1, 1)`, for `0 < α ≤ 1`, the cusp `|x|^α` is `α`-Hölder with constant `C` exactly when
`C ≥ 1`: its `α`-Hölder seminorm on `(-1, 1)` is `1`, attained on the pair `0, 1/2`. -/
theorem holderOnWith_abs_rpow_Ioo_iff {α C : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    HolderOnWith C α (fun x : ℝ ↦ |x| ^ (α : ℝ)) (Ioo (-1) 1) ↔ 1 ≤ C := by
  constructor
  · intro h
    have h1 := h.dist_le (x := 1 / 2) (y := 0) ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩
    have hα0' : (α : ℝ) ≠ 0 := by exact_mod_cast hα0.ne'
    have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (α : ℝ) := by positivity
    simp only [Real.dist_eq, sub_zero, abs_zero, Real.zero_rpow hα0',
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hpos] at h1
    exact_mod_cast le_of_mul_le_mul_right (by linarith : 1 * (1 / 2 : ℝ) ^ (α : ℝ) ≤
      C * (1 / 2 : ℝ) ^ (α : ℝ)) hpos
  · intro hC
    have h := (holderWith_norm_rpow (E := ℝ) hα1).holderOnWith (Ioo (-1) 1)
    simp only [Real.norm_eq_abs] at h
    exact h.mono_const hC

/-- On `(-1, 1)` the absolute value is `C`-Lipschitz exactly when `C ≥ 1`: its Lipschitz constant
there is `1`. -/
theorem lipschitzOnWith_abs_Ioo_iff {C : ℝ≥0} :
    LipschitzOnWith C (fun x : ℝ ↦ |x|) (Ioo (-1) 1) ↔ 1 ≤ C := by
  have h := holderOnWith_abs_rpow_Ioo_iff (C := C) one_pos le_rfl
  simpa only [NNReal.coe_one, Real.rpow_one, holderOnWith_one] using h

/-- On `(-1, 1)`, for `0 < α < β`, the cusp `|x|^α` is not `β`-Hölder: the quotient
`|x|^α / |x|^β` is unbounded near `0`. -/
theorem not_holderOnWith_abs_rpow_Ioo {α β C : ℝ≥0} (hα : 0 < α) (hαβ : α < β) :
    ¬ HolderOnWith C β (fun x : ℝ ↦ |x| ^ (α : ℝ)) (Ioo (-1) 1) := by
  intro h
  have hβα : (0 : ℝ) < β - α := sub_pos.2 (by exact_mod_cast hαβ)
  obtain ⟨t, ht, hCt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
    (eventually_mul_rpow_lt_nhdsGT_zero hβα C one_pos)).exists
  have h1 := h.dist_le (x := t) (y := 0) ⟨by linarith [ht.1], ht.2⟩ ⟨by norm_num, by norm_num⟩
  have hα0 : (α : ℝ) ≠ 0 := by exact_mod_cast hα.ne'
  have hpos : 0 < t ^ (α : ℝ) := Real.rpow_pos_of_pos ht.1 _
  simp only [Real.dist_eq, sub_zero, abs_zero, Real.zero_rpow hα0, abs_of_pos ht.1,
    abs_of_pos hpos] at h1
  have hsplit : t ^ (β : ℝ) = t ^ ((β : ℝ) - α) * t ^ (α : ℝ) := by
    rw [← Real.rpow_add ht.1, sub_add_cancel]
  rw [hsplit, ← mul_assoc] at h1
  linarith [mul_lt_mul_of_pos_right hCt hpos]

/-! ### The sign function on `(-1, 0) ∪ (0, 1)` -/

section Sign

variable {Ω : Opens ℝ}

/-- The sign function is not in `C^{0,α}(Ω)` on `Ω = (-1, 0) ∪ (0, 1)` for `α > 0`, although it is
smooth on `Ω`: the `C^{0,α}(Ω)` seminorm is global on `Ω` and sees across the gap, where the
Hölder quotient `2 / (2 t)^α` of the sign function at the points `±t` is unbounded. -/
theorem not_exists_ckHolderSpaceOn_zero_eq_sign {α : ℝ≥0} (hα : 0 < α)
    (hΩ : (Ω : Set ℝ) = Ioo (-1) 0 ∪ Ioo 0 1) :
    ¬ ∃ f : CkHolderSpaceOn 0 α Ω ℝ, ∀ x : Ω, f x = Real.sign x := by
  rintro ⟨f, hf⟩
  set K := nnHolderNorm α (f.iteratedFDeriv (Fin.last 0) : Ω → ℝ [×0]→L[ℝ] ℝ)
  obtain ⟨t, ht, hKt⟩ := (Filter.Eventually.and (Ioo_mem_nhdsGT one_pos)
    (eventually_mul_rpow_lt_nhdsGT_zero (by exact_mod_cast hα) ((K : ℝ) * 2 ^ (α : ℝ))
      two_pos)).exists
  have htΩ : t ∈ (Ω : Set ℝ) := by
    rw [hΩ]
    exact Or.inr ht
  have hntΩ : -t ∈ (Ω : Set ℝ) := by
    rw [hΩ]
    exact Or.inl ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have h1 := f.holderOnWith_extend.dist_le htΩ hntΩ
  have hft : f.extend t = 1 := by
    rw [← Real.sign_of_pos ht.1, ← hf ⟨t, htΩ⟩]
    exact f.extend_apply ⟨t, htΩ⟩
  have hfnt : f.extend (-t) = -1 := by
    rw [← Real.sign_of_neg (by linarith [ht.1] : -t < 0), ← hf ⟨-t, hntΩ⟩]
    exact f.extend_apply ⟨-t, hntΩ⟩
  have hd1 : dist (1 : ℝ) (-1) = 2 := by norm_num [Real.dist_eq]
  have hdt : dist t (-t) = 2 * t := by
    rw [Real.dist_eq, sub_neg_eq_add, ← two_mul, abs_of_pos (by linarith [ht.1])]
  rw [hft, hfnt, hd1, hdt, Real.mul_rpow zero_le_two ht.1.le, ← mul_assoc] at h1
  exact lt_irrefl _ (h1.trans_lt hKt)

/-- For `k ≥ 1` and every `α`, the sign function lies in `C^{k,α}(Ω)` on `Ω = (-1, 0) ∪ (0, 1)`:
it is bounded by `1` and its derivatives vanish on `Ω`, so the Hölder condition on the `k`-th
derivative holds trivially. Together with `TauCeti.not_exists_ckHolderSpaceOn_zero_eq_sign`, this
shows that the inclusion `C^{1,α}(Ω) ⊆ C^{0,α}(Ω)` fails on this non-convex open set. -/
theorem exists_ckHolderSpaceOn_eq_sign {k : ℕ} (hk : 1 ≤ k) (α : ℝ≥0)
    (hΩ : (Ω : Set ℝ) = Ioo (-1) 0 ∪ Ioo 0 1) :
    ∃ f : CkHolderSpaceOn k α Ω ℝ, ∀ x : Ω, f x = Real.sign x := by
  -- The sign function is locally constant on `Ω`.
  have hloc : ∀ x ∈ (Ω : Set ℝ), Real.sign =ᶠ[𝓝 x] fun _ ↦ Real.sign x := by
    intro x hx
    rw [hΩ] at hx
    refine Real.eventually_sign_eq_nhds ?_
    rcases hx with hx | hx
    · exact hx.2.ne
    · exact hx.1.ne'
  have hcont : ContDiffOn ℝ k Real.sign Ω := fun x hx ↦
    (contDiffAt_const.congr_of_eventuallyEq (hloc x hx)).contDiffWithinAt
  have hderiv : ∀ i : ℕ, i ≠ 0 → ∀ x ∈ (Ω : Set ℝ), iteratedFDeriv ℝ i Real.sign x = 0 := by
    intro i hi x hx
    rw [((hloc x hx).iteratedFDeriv ℝ i).eq_of_nhds, iteratedFDeriv_const_of_ne hi, Pi.zero_apply]
  have hbdd : ∀ i ≤ k, ∃ C, ∀ x : Ω, ‖iteratedFDeriv ℝ i Real.sign x‖ ≤ C := fun i _ ↦
    ⟨1, fun x ↦ by
      rcases eq_or_ne i 0 with rfl | hi
      · rw [norm_iteratedFDeriv_zero, Real.norm_eq_abs]
        rcases Real.sign_apply_eq x with h | h | h <;> rw [h] <;> norm_num
      · rw [hderiv i hi x x.property, norm_zero]
        exact zero_le_one⟩
  have hholder : MemHolder α fun x : Ω ↦ iteratedFDeriv ℝ k Real.sign x := by
    have hzero : (fun x : Ω ↦ iteratedFDeriv ℝ k Real.sign x) = fun _ ↦ 0 :=
      funext fun x ↦ hderiv k (by omega) x x.property
    rw [hzero]
    exact (HolderWith.const (C := 0)).memHolder
  exact ⟨CkHolderSpaceOn.ofContDiffOn Real.sign hcont hbdd hholder,
    CkHolderSpaceOn.ofContDiffOn_apply _ _ _ _⟩

end Sign

/-- The function `1/x` lies in no `C^{k,α}((0, 1))`: it is smooth on `(0, 1)` but unbounded, and
the values of an element are bounded by its norm. -/
theorem not_exists_ckHolderSpaceOn_eq_inv {k : ℕ} {α : ℝ≥0} {Ω : Opens ℝ}
    (hΩ : (Ω : Set ℝ) = Ioo 0 1) :
    ¬ ∃ f : CkHolderSpaceOn k α Ω ℝ, ∀ x : Ω, f x = (x : ℝ)⁻¹ := by
  rintro ⟨f, hf⟩
  have hN : (1 : ℝ) < ‖f‖ + 2 := by linarith [norm_nonneg f]
  have ht : (‖f‖ + 2)⁻¹ ∈ (Ω : Set ℝ) := by
    rw [hΩ]
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ hN⟩
  have h := f.norm_apply_le ⟨_, ht⟩
  rw [hf, inv_inv, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  linarith

/-! ### The local spaces -/

section Local

variable {Ω : Opens ℝ}

/-- On every open `Ω ⊆ ℝ` not containing `0`, the sign function lies in `C^{k,α}_loc(Ω)` for every
`k` and every exponent `α`: it is constant near each point of `Ω`. For `Ω = (-1, 0) ∪ (0, 1)` it
lies in no `C^{0,α}(Ω)` with `α > 0` (`TauCeti.not_exists_ckHolderSpaceOn_zero_eq_sign`). -/
theorem exists_ckHolderSpaceLoc_eq_sign (k : ℕ) (α : ℝ≥0) (hΩ : (0 : ℝ) ∉ (Ω : Set ℝ)) :
    ∃ f : CkHolderSpaceLoc k α Ω ℝ, ∀ x : Ω, f x = Real.sign x := by
  have hloc : ∀ x ∈ (Ω : Set ℝ), Real.sign =ᶠ[𝓝 x] fun _ ↦ Real.sign x := fun x hx ↦
    Real.eventually_sign_eq_nhds fun h ↦ hΩ (h ▸ hx)
  -- Near each point of `Ω` every iterated derivative of the sign function is that of a constant.
  have hderiv : ∀ x ∈ (Ω : Set ℝ), iteratedFDeriv ℝ k Real.sign =ᶠ[𝓝 x]
      fun _ ↦ iteratedFDeriv ℝ k Real.sign x := by
    intro x hx
    have hconst : ∀ y, iteratedFDeriv ℝ k (fun _ : ℝ ↦ Real.sign x) y =
        iteratedFDeriv ℝ k (fun _ : ℝ ↦ Real.sign x) x := by
      rcases eq_or_ne k 0 with rfl | hk
      · simp [iteratedFDeriv_zero_eq_comp]
      · simp [iteratedFDeriv_const_of_ne hk]
    filter_upwards [(hloc x hx).eventuallyEq_nhds] with y hy
    rw [(hy.iteratedFDeriv ℝ k).eq_of_nhds, ((hloc x hx).iteratedFDeriv ℝ k).eq_of_nhds, hconst]
  obtain ⟨f, hf⟩ := CkHolderSpaceLoc.exists_eq_iff.2
    ⟨fun x hx ↦ (contDiffAt_const.congr_of_eventuallyEq (hloc x hx)).contDiffWithinAt,
      fun K hKΩ hK ↦ hK.exists_holderOnWith_of_forall_eventuallyEq
        (fun x hx ↦ hderiv x (hKΩ hx)) α⟩
  exact ⟨f, fun x ↦ (hf x).symm⟩

/-- On every open `Ω ⊆ ℝ` not containing `0`, the function `1/x` lies in `C^{k,α}_loc(Ω)` for every
`k` and every `α ≤ 1`, since it is smooth there. For `Ω = (0, 1)` it lies in no `C^{k,α}(Ω)`
(`TauCeti.not_exists_ckHolderSpaceOn_eq_inv`). -/
theorem exists_ckHolderSpaceLoc_eq_inv (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1)
    (hΩ : (0 : ℝ) ∉ (Ω : Set ℝ)) :
    ∃ f : CkHolderSpaceLoc k α Ω ℝ, ∀ x : Ω, f x = (x : ℝ)⁻¹ := by
  obtain ⟨f, hf⟩ := CkHolderSpaceLoc.exists_eq_of_contDiffOn
    ((contDiffOn_inv ℝ (𝕜' := ℝ)).mono fun x hx (h : x = 0) ↦ hΩ (h ▸ hx)) hα
  exact ⟨f, fun x ↦ (hf x).symm⟩

end Local

/-- The function `x²` lies in `C^{k,α}_loc(ℝ)` for every `k` and every `α ≤ 1`, since it is smooth,
but it lies in no bounded space `C_b^{k,α}(ℝ)` (`TauCeti.CkHolderSpace.not_exists_coe_eq_sq`). -/
theorem exists_ckHolderSpaceLoc_eq_sq (k : ℕ) {α : ℝ≥0} (hα : α ≤ 1) :
    ∃ f : CkHolderSpaceLoc k α (⊤ : Opens ℝ) ℝ, ∀ x : (⊤ : Opens ℝ), f x = (x : ℝ) ^ 2 := by
  obtain ⟨f, hf⟩ := CkHolderSpaceLoc.exists_eq_of_contDiffOn (Ω := ⊤)
    ((contDiff_id (𝕜 := ℝ) (E := ℝ)).pow 2).contDiffOn hα
  exact ⟨f, fun x ↦ (hf x).symm⟩

/-! ### The cusp in Campanato spaces -/

/-- The interval `(-1, 1)` has density at least `1/8` in every closed ball centred in it of radius
at most twice its diameter. -/
private theorem mul_volume_closedBall_le_volume_closedBall_inter_Ioo {x r : ℝ}
    (hx : x ∈ Ioo (-1 : ℝ) 1) (hr : 0 < r) (hr4 : ENNReal.ofReal r ≤ 2 * ediam (Ioo (-1 : ℝ) 1)) :
    ((8⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (closedBall x r) ≤ volume (closedBall x r ∩ Ioo (-1) 1) := by
  have hr4' : r ≤ 4 := by
    rw [Real.ediam_Ioo, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_mul zero_le_two,
      ENNReal.ofReal_le_ofReal_iff (by norm_num)] at hr4
    linarith
  set m := min r 1
  have hm : r / 4 ≤ m := le_min (by linarith) (by linarith)
  have hmr : m ≤ r := min_le_left r 1
  have hm1 : m ≤ 1 := min_le_right r 1
  -- An interval of length `m` next to `x`, on the side of `0`, lies in the ball and in `(-1, 1)`.
  obtain ⟨a, ha⟩ : ∃ a, Ioo a (a + m) ⊆ closedBall x r ∩ Ioo (-1) 1 := by
    rcases le_or_gt x 0 with h | h
    · refine ⟨x, fun y hy ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [hy.1, hy.2]
      · linarith [hx.1, hy.1]
      · linarith [hy.2]
    · refine ⟨x - m, fun y hy ↦ ⟨?_, ?_, ?_⟩⟩
      · rw [mem_closedBall, Real.dist_eq, abs_le]
        constructor <;> linarith [hy.1, hy.2]
      · linarith [hy.1]
      · linarith [hx.2, hy.2]
  calc ((8⁻¹ : ℝ≥0) : ℝ≥0∞) * volume (closedBall x r) = ENNReal.ofReal (r / 4) := by
        rw [Real.volume_closedBall, ← ENNReal.ofReal_coe_nnreal,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        push_cast
        ring
    _ ≤ ENNReal.ofReal m := ENNReal.ofReal_le_ofReal hm
    _ = volume (Ioo a (a + m)) := by rw [Real.volume_Ioo, add_sub_cancel_left]
    _ ≤ volume (closedBall x r ∩ Ioo (-1) 1) := measure_mono ha

/-- For `α ≤ 1` the cusp `|x|^α` lies in the Campanato space `𝓛^{2,1+2α}((-1, 1))`, as Campanato's
characterization `𝓛^{p,n + p α} = C^{0,α}` with `n = 1` and `p = 2` predicts. -/
theorem campanatoSeminormPow_abs_rpow_Ioo_ne_top {α : ℝ≥0} (hα : α ≤ 1) :
    campanatoSeminormPow volume (Ioo (-1 : ℝ) 1) 2 (1 + 2 * α) (fun x : ℝ ↦ |x| ^ (α : ℝ)) ≠
      ⊤ := by
  have hhol : HolderOnWith 1 α (fun x : ℝ ↦ |x| ^ (α : ℝ)) (Ioo (-1) 1) := by
    have h := (holderWith_norm_rpow (E := ℝ) hα).holderOnWith (Ioo (-1) 1)
    simpa only [Real.norm_eq_abs] using h
  have h := campanatoSeminormPow_le_of_holderOnWith (μ := volume) zero_le_two
    measurableSet_Ioo.nullMeasurableSet hhol
    (continuous_abs.rpow_const fun _ ↦ Or.inr α.property).aestronglyMeasurable
  rw [Module.finrank_self, Nat.cast_one] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    measure_closedBall_lt_top.ne) h

/-- For `α > 0` the cusp `|x|^α` does not lie in the Campanato space `𝓛^{2,2+2α}((-1, 1))`, the
space that the two-dimensional value `n = 2` in `λ = n + p α` would assign to the exponent `α`.
In dimension one, `𝓛^{2,2+2α}` is the space of exponent `α + 1/2`, and `|x|^α` is Hölder of no
exponent above `α`. So the dimension in the exponent is load-bearing. -/
theorem campanatoSeminormPow_abs_rpow_Ioo_eq_top {α : ℝ≥0} (hα : 0 < α) :
    campanatoSeminormPow volume (Ioo (-1 : ℝ) 1) 2 (2 + 2 * α) (fun x : ℝ ↦ |x| ^ (α : ℝ)) =
      ⊤ := by
  by_contra hfin
  have hcont : Continuous fun x : ℝ ↦ |x| ^ (α : ℝ) :=
    continuous_abs.rpow_const fun _ ↦ Or.inr α.property
  have hexp : (2 : ℝ) + 2 * α = (Module.finrank ℝ ℝ : ℝ) + 2 * ((α + 2⁻¹ : ℝ≥0) : ℝ) := by
    rw [Module.finrank_self]
    push_cast
    ring
  rw [hexp] at hfin
  obtain ⟨K, g, hg, hfg⟩ := (exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top
    (α := α + 2⁻¹) (c := 8⁻¹) (by positivity) one_le_two (by norm_num)
    measurableSet_Ioo.nullMeasurableSet
    (hcont.locallyIntegrable (μ := volume.restrict (Ioo (-1) 1)))
    fun x hx r hr hr4 ↦ mul_volume_closedBall_le_volume_closedBall_inter_Ioo hx hr hr4).2 hfin
  have heq : EqOn (fun x : ℝ ↦ |x| ^ (α : ℝ)) g (Ioo (-1) 1) :=
    Measure.eqOn_open_of_ae_eq hfg isOpen_Ioo hcont.continuousOn
      (hg.continuousOn (by positivity))
  refine not_holderOnWith_abs_rpow_Ioo (β := α + 2⁻¹) (C := K) hα
    (lt_add_of_pos_right α (by norm_num)) fun x hx y hy ↦ ?_
  rw [heq hx, heq hy]
  exact hg x hx y hy

/-! ### The logarithm at the endpoint `λ = n` -/

section LogNorm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- On a space of dimension `n` with an additive Haar measure, `log ‖x‖` lies in the Campanato
space `𝓛^{1,n}(Ω)` of every set `Ω`, since it has bounded mean oscillation. -/
theorem campanatoSeminormPow_log_norm_ne_top (Ω : Set E) :
    campanatoSeminormPow μ Ω 1 (Module.finrank ℝ E) (fun x : E ↦ Real.log ‖x‖) ≠ ⊤ :=
  memBMO_log_norm.campanatoSeminormPow_ne_top Ω

/-- **The logarithm lies in `𝓛^{1,n}`.** On a finite-dimensional real normed space of dimension
`n` with an additive Haar measure `μ`, the Campanato seminorm of `log ‖x‖` with exponents `p = 1`
and `λ = n` is at most `4 · 3ⁿ μ(B(0, 1))` on every set. -/
theorem campanatoSeminormPow_log_norm_le (Ω : Set E) :
    campanatoSeminormPow μ Ω 1 (Module.finrank ℝ E) (fun x ↦ Real.log ‖x‖) ≤
      4 * 3 ^ Module.finrank ℝ E * μ (ball 0 1) := by
  calc campanatoSeminormPow μ Ω 1 (Module.finrank ℝ E) (fun x ↦ Real.log ‖x‖)
      ≤ 2 ^ (1 : ℝ) *
          campanatoSeminormPow μ univ 1 (Module.finrank ℝ E) (fun x ↦ Real.log ‖x‖) :=
        campanatoSeminormPow_le_two_rpow_mul_of_subset le_rfl (subset_univ Ω)
    _ = 2 * (μ (ball 0 1) * bmoSeminorm (fun x : E ↦ Real.log ‖x‖) μ) := by
        rw [ENNReal.rpow_one, campanatoSeminormPow_univ_one_finrank_eq_mul_bmoSeminorm]
    _ ≤ 2 * (μ (ball 0 1) * (2 * 3 ^ Module.finrank ℝ E)) := by
        gcongr
        exact bmoSeminorm_log_norm_le
    _ = 4 * 3 ^ Module.finrank ℝ E * μ (ball 0 1) := by ring

/-- **The rescaled mean oscillation of the logarithm does not depend on the radius.** On a
finite-dimensional real normed space of dimension `n` with an additive Haar measure `μ`, the
quantity `r^(-n) ∫_{closedBall 0 r} |log ‖y‖ - (log ‖·‖)_{0,r}|` of the Campanato seminorm with
exponents `p = 1` and `λ = n` takes the same value for every radius `r > 0`. So it does not decay
as `r → 0`, unlike for the exponents `λ > n` of the Hölder functions. -/
theorem ofReal_rpow_neg_mul_setLIntegral_log_norm_sub_eq {r : ℝ} (hr : 0 < r) :
    ENNReal.ofReal (r ^ (-(Module.finrank ℝ E : ℝ))) * ∫⁻ y in closedBall (0 : E) r,
        ‖Real.log ‖y‖ - ⨍ z in closedBall (0 : E) r, Real.log ‖z‖ ∂μ‖ₑ ∂μ =
      ∫⁻ y in closedBall (0 : E) 1,
        ‖Real.log ‖y‖ - ⨍ z in closedBall (0 : E) 1, Real.log ‖z‖ ∂μ‖ₑ ∂μ := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h0 (y : E) : Real.log ‖y‖ = 0 := by
      rw [Subsingleton.elim y 0, norm_zero, Real.log_zero]
    simp [h0]
  have h1 := ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball (μ := μ)
    (fun y : E ↦ Real.log ‖y‖) 0 one_pos
  rw [Real.one_rpow, ENNReal.ofReal_one, one_mul] at h1
  rw [h1, ofReal_rpow_neg_mul_setLIntegral_closedBall_eq_mul_setLAverage_ball _ 0 hr,
    setLAverage_enorm_log_norm_sub_setAverage_ball_zero_eq hr]

omit [FiniteDimensional ℝ E] [BorelSpace E] [μ.IsAddHaarMeasure] in
/-- On a nontrivial real normed space, for a measure that is positive on nonempty open sets,
`log ‖x‖` does not agree almost everywhere on any neighbourhood `Ω` of the origin with a function
Hölder continuous on `Ω`, of any exponent: such a function is bounded near the origin, where
`log ‖x‖` tends to `-∞`. -/
theorem not_exists_holderOnWith_ae_eq_log_norm [Nontrivial E] [OpensMeasurableSpace E]
    [μ.IsOpenPosMeasure] {Ω : Set E} (hΩ : Ω ∈ 𝓝 0) :
    ¬ ∃ (K α : ℝ≥0) (g : E → ℝ), HolderOnWith K α g Ω ∧
      (fun x : E ↦ Real.log ‖x‖) =ᵐ[μ.restrict Ω] g := by
  rintro ⟨K, α, g, hg, hfg⟩
  -- On the bounded open neighbourhood `U = interior Ω ∩ B(0, 1)` of the origin, `g` is bounded.
  set U := interior Ω ∩ ball (0 : E) 1
  have hUΩ : U ⊆ Ω := inter_subset_left.trans interior_subset
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1
    ((hg.mono hUΩ).isBounded_image (isBounded_ball.subset inter_subset_right))
  have hfgU : (fun x : E ↦ Real.log ‖x‖) =ᵐ[μ.restrict U] g :=
    ae_mono (Measure.restrict_mono hUΩ le_rfl) hfg
  refine not_memLp_top_log_norm_restrict (μ := μ)
    (inter_mem (interior_mem_nhds.2 hΩ) (ball_mem_nhds 0 one_pos))
    (memLp_top_of_bound (measurable_norm.log.aestronglyMeasurable) C ?_)
  filter_upwards [hfgU, ae_restrict_mem (isOpen_interior.inter isOpen_ball).measurableSet]
    with y hy hyU
  rw [hy]
  exact hC _ (mem_image_of_mem g hyU)

/-- On a nontrivial finite-dimensional space with an additive Haar measure, `log ‖x‖` lies in no
Campanato space `𝓛^{1,n+α}` of the whole space with `α > 0`, where `n` is the dimension: by
Campanato's characterization it would agree almost everywhere with an `α`-Hölder function. -/
theorem campanatoSeminormPow_univ_log_norm_eq_top [Nontrivial E] {α : ℝ≥0} (hα : 0 < α) :
    campanatoSeminormPow μ univ 1 (Module.finrank ℝ E + α) (fun x : E ↦ Real.log ‖x‖) = ⊤ := by
  by_contra hfin
  rw [← one_mul (α : ℝ)] at hfin
  obtain ⟨K, g, hg, hfg⟩ := (exists_holderOnWith_ae_eq_iff_campanatoSeminormPow_ne_top
    (c := 1) hα le_rfl one_pos nullMeasurableSet_univ
    (by rw [Measure.restrict_univ]; exact locallyIntegrable_log_norm)
    fun x _ r _ _ ↦ by rw [inter_univ, ENNReal.coe_one, one_mul]).2 hfin
  exact not_exists_holderOnWith_ae_eq_log_norm univ_mem ⟨K, α, g, hg, hfg⟩

end LogNorm

end TauCeti

/-! ### Hölder bounds without a supremum bound -/

section Unbounded

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- For a nonzero continuous linear functional `ℓ`, `k : ℕ` and `0 < α ≤ 1`, the `k`-th derivative
of `x ↦ |ℓ x| ^ (k + α)` is `β`-Hölder on the whole space, with some constant, exactly when
`β = α`. Precomposition with `ℓ`, and with a linear section `t ↦ t • v` of `ℓ`, transfers Hölder
bounds on `k`-th derivatives both ways, so this is the case of the real line,
`TauCeti.exists_holderWith_iteratedFDeriv_abs_rpow_iff`. -/
theorem ContinuousLinearMap.exists_holderWith_iteratedFDeriv_abs_apply_rpow_iff
    (ℓ : E →L[ℝ] ℝ) (hℓ : ℓ ≠ 0) (k : ℕ) {α β : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    (∃ C, HolderWith C β (iteratedFDeriv ℝ k fun x ↦ |ℓ x| ^ ((k : ℝ) + α))) ↔ β = α := by
  have hg : ContDiff ℝ k fun t : ℝ ↦ |t| ^ ((k : ℝ) + α) :=
    TauCeti.contDiff_abs_rpow_of_lt (lt_add_of_pos_right (k : ℝ) (by positivity))
  rw [← TauCeti.exists_holderWith_iteratedFDeriv_abs_rpow_iff k (γ := β) hα0 hα1]
  obtain ⟨v, hv⟩ : ∃ v, ℓ v = 1 := by
    obtain ⟨x, hx⟩ := ℓ.exists_ne_zero hℓ
    exact ⟨(ℓ x)⁻¹ • x, by rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hx]⟩
  -- `s t = t • v` is a linear section of `ℓ`, so `|ℓ (s t)| ^ (k + α) = |t| ^ (k + α)`.
  let s : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v
  have hs : (fun x ↦ |ℓ x| ^ ((k : ℝ) + α)) ∘ s = fun t ↦ |t| ^ ((k : ℝ) + α) := by
    funext t
    simp [s, hv]
  constructor
  · rintro ⟨C, hC⟩
    exact ⟨_, hs ▸ s.holderWith_iteratedFDeriv_comp_right (hg.comp ℓ.contDiff) hC⟩
  · rintro ⟨C, hC⟩
    have h := ℓ.holderWith_iteratedFDeriv_comp_right hg hC
    simp only [Function.comp_def] at h
    exact ⟨_, h⟩

namespace TauCeti

/-- **Without a supremum bound, Hölder classes of different exponents are incomparable.** On every
nontrivial real normed space, for instance `ℝⁿ` with `n ≥ 1`, every `k : ℕ` and `0 < α ≤ 1`, there
is a `Cᵏ` function whose `k`-th derivative is `β`-Hölder on the whole space, with some constant,
exactly for `β = α`; for instance `x ↦ |ℓ x| ^ (k + α)` with `ℓ` a nonzero continuous linear
functional. So the inclusion `C^{k,α} ⊆ C^{k,β}`, `β < α`, which holds for functions with bounded
derivatives (`TauCeti.CkHolderSpace.inclusionL`), fails for the Hölder seminorm alone on an
unbounded space. -/
theorem exists_contDiff_and_forall_exists_holderWith_iteratedFDeriv_iff [Nontrivial E] (k : ℕ)
    {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α ≤ 1) :
    ∃ f : E → ℝ, ContDiff ℝ k f ∧
      ∀ β : ℝ≥0, (∃ C, HolderWith C β (iteratedFDeriv ℝ k f)) ↔ β = α := by
  obtain ⟨ℓ, hℓ⟩ := exists_ne (0 : E →L[ℝ] ℝ)
  have hg : ContDiff ℝ k fun t : ℝ ↦ |t| ^ ((k : ℝ) + α) :=
    contDiff_abs_rpow_of_lt (lt_add_of_pos_right (k : ℝ) (by positivity))
  exact ⟨fun x ↦ |ℓ x| ^ ((k : ℝ) + α), hg.comp ℓ.contDiff,
    fun β ↦ ℓ.exists_holderWith_iteratedFDeriv_abs_apply_rpow_iff hℓ k hα0 hα1⟩

end TauCeti

end Unbounded

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.RealTree.Unimodal

/-!
# Examples of coded segments and stars

* Times at which a unimodal function takes the same value are sent to the same point. So a flat
  maximum gives a single point.
* Every star tree with `k ≥ 1` arms is coded by the piecewise linear function with one tent for each
  arm, as high as the arm is long. The lengths of the arms are arbitrary, and may be `0`.
-/

public section

open Set unitInterval
open scoped NNReal

namespace TauCeti.Examples.CodedTree

/-- Two times at which a unimodal function takes the same value are sent to the same point. For the
largest value, this says that a flat maximum gives a single point of the tree. -/
example {g : C(I, ℝ)} {m s t : I} (hmono : MonotoneOn g (Iic m)) (hanti : AntitoneOn g (Ici m))
    (h : g s = g t) : CodedTree.proj g s = CodedTree.proj g t := by
  obtain ⟨e, he⟩ := hmono.exists_isometryEquiv_codedTree_Icc_of_antitoneOn hanti
  exact e.injective (Subtype.ext (by rw [he, he, h]))

/-- Let `k ≥ 1`, and let `g` be the function that vanishes at the times `i / k`, has the value `ℓ i`
in the middle of `[i / k, (i + 1) / k]`, and is linear between these times. Then `T_g` is isometric
to the star tree with `k` arms of lengths `ℓ i`, by an isometry that sends the root to the
centre. -/
example {k : ℕ} (hk : k ≠ 0) (ℓ : Fin k → ℝ≥0) {f : ℕ → ℝ} (hf₀ : ∀ i ≤ k, f (2 * i) = 0)
    (hf₁ : ∀ i : Fin k, f (2 * i + 1) = ℓ i) :
    ∃ e : CodedTree (interpolate (2 * k) f) ≃ᵢ StarTree ℓ,
      e (CodedTree.root _) = .center ℓ := by
  let τ (j : ℕ) : I := projIcc 0 1 zero_le_one ((j : ℝ) / (2 * k : ℕ))
  have hτ {j : ℕ} (hj : j ≤ 2 * k) : ((2 * k : ℕ) : ℝ) * τ j = j := natCast_mul_projIcc_div hj
  have hk' : (0 : ℝ) < (2 * k : ℕ) := by positivity
  have hle {s t : I} : s ≤ t ↔ ((2 * k : ℕ) : ℝ) * s ≤ (2 * k : ℕ) * t := by
    rw [mul_le_mul_iff_right₀ hk', Subtype.coe_le_coe]
  have hgrid {j : ℕ} (hj : j + 1 ≤ 2 * k) :
      Icc (τ j) (τ (j + 1)) ⊆ {s : I | ((2 * k : ℕ) : ℝ) * s ∈ Icc (j : ℝ) (j + 1)} := fun s hs ↦ by
    rw [mem_Icc, hle, hle, hτ hj, hτ (by omega)] at hs
    simpa using hs
  have hzero : interpolate (2 * k) f 0 = 0 := by
    rw [interpolate_apply_zero]
    exact hf₀ 0 k.zero_le
  have hsucc (i : Fin k) : 2 * (i.succ : ℕ) = 2 * i + 1 + 1 := by rw [Fin.val_succ]; ring
  refine (CodedTree.exists_isometryEquiv_starTree (r := fun i ↦ τ (2 * i))
    (m := fun i ↦ τ (2 * i + 1)) (by simp [τ]) (by simp [τ, hk]) (fun i ↦ ?_) (fun i ↦ ?_)
    (fun i ↦ ?_) (fun i ↦ ?_) fun i ↦ ?_).imp fun e he ↦ he.1
  · rw [hzero, interpolate_apply_of_mul_eq f (hτ (by omega)), hf₀ i (by omega)]
  · simp only [mem_Icc, hle, Fin.val_castSucc, Fin.val_succ]
    rw [hτ (by omega), hτ (by omega), hτ (by omega)]
    constructor <;> norm_cast <;> omega
  · rw [Fin.val_castSucc]
    refine (monotoneOn_interpolate f ?_).mono (hgrid (j := 2 * i) (by omega))
    rw [hf₀ i (by omega), hf₁]
    positivity
  · rw [hsucc]
    refine (antitoneOn_interpolate f ?_).mono (hgrid (j := 2 * i + 1) (by omega))
    rw [← hsucc, hf₀ i.succ (by omega), hf₁]
    positivity
  · rw [hzero, interpolate_apply_of_mul_eq f (hτ (by omega)), hf₁, sub_zero]

end TauCeti.Examples.CodedTree

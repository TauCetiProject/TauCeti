/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
import TauCeti.Analysis.Calculus.IteratedFDeriv.Parametric
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic
import TauCeti.Analysis.Calculus.MeanValue.Puncture

/-!
# Spatial jets across a joining time

A jointly continuous family of spatial derivatives is smooth across a joining time
when its time evolution preserves each finite order of joint regularity. The time
derivative at the joining time is recovered from the limits of the derivatives on
both sides.

## References

* John Morgan and Gang Tian, *Ricci Flow and the Poincaré Conjecture*,
  Clay Mathematics Monographs 3, 2007.
* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open Set Filter
open scoped ContDiff Topology

namespace TauCeti

universe u v

section

variable {E : Type u} {F : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Recover the time derivative at the joining point inside an open interval. -/
private theorem hasDerivAt_of_hasDerivAt_off_join {f g : ℝ → F} {a T b : ℝ}
    (haT : a < T) (hTb : T < b) (hf : ContinuousOn f (Ioo a b))
    (hg : ContinuousOn g (Ioo a b))
    (hd : ∀ t ∈ Ioo a b, t ≠ T → HasDerivAt f (g t) t)
    {t : ℝ} (ht : t ∈ Ioo a b) : HasDerivAt f (g t) t := by
  by_cases h : t = T
  · subst t
    apply hasDerivAt_of_eventually_hasDerivAt_of_ne _
      (hf.continuousAt (isOpen_Ioo.mem_nhds ⟨haT, hTb⟩))
      (hg.continuousAt (isOpen_Ioo.mem_nhds ⟨haT, hTb⟩))
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ⟨haT, hTb⟩),
      self_mem_nhdsWithin] with s hs hne
    exact hd s hs hne
  · exact hd t ht h

end

/-- Spatial jets and their evolution recover joint smoothness across a missing time. -/
theorem contDiffOn_iteratedFDeriv_of_hasDerivAt_iteratedFDeriv
    {E : Type u} {F : Type v} {ι : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {U : Set E} (hU : IsOpen U) {a T b : ℝ}
    (haT : a < T) (hTb : T < b)
    (f r : ι → ℝ → E → F)
    (hspatial : ∀ i t, t ∈ Ioo a b → ContDiffOn ℝ ∞ (f i t) U)
    (hjets : ∀ i q, ContinuousOn
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f i p.1) p.2)
      (Ioo a b ×ˢ U))
    (htime : ∀ i q t, t ∈ Ioo a b → t ≠ T → ∀ x ∈ U,
      HasDerivAt (fun s ↦ iteratedFDeriv ℝ q (f i s) x)
        (iteratedFDeriv ℝ q (r i t) x) t)
    (hr : ∀ k : ℕ,
      (∀ i q, ContDiffOn ℝ k
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f i p.1) p.2)
        (Ioo a b ×ˢ U)) →
      ∀ i q, ContDiffOn ℝ k
        (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (r i p.1) p.2)
        (Ioo a b ×ˢ U)) :
    (∀ i q, ContDiffOn ℝ ∞
      (fun p : ℝ × E ↦ iteratedFDeriv ℝ q (f i p.1) p.2)
      (Ioo a b ×ˢ U)) ∧
    (∀ i, ContDiffOn ℝ ∞ (Function.uncurry (f i)) (Ioo a b ×ˢ U)) ∧
    (∀ i x, x ∈ U → HasDerivAt (fun s ↦ f i s x) (r i T x) T) := by
  let W : Set (ℝ × E) := Ioo a b ×ˢ U
  let J := fun (i : ι) (q : ℕ) (p : ℝ × E) ↦ iteratedFDeriv ℝ q (f i p.1) p.2
  let Q := fun (i : ι) (q : ℕ) (p : ℝ × E) ↦ iteratedFDeriv ℝ q (r i p.1) p.2
  have hQT (i : ι) (q : ℕ) : ContinuousOn (Q i q) W :=
    (hr 0 (fun i q ↦ by simpa only [Nat.cast_zero] using contDiffOn_zero.mpr (hjets i q))
      i q).continuousOn
  -- Extend the time derivative through the join before increasing the joint regularity.
  have htimeFull (i : ι) (q : ℕ) (t : ℝ) (ht : t ∈ Ioo a b) (x : E) (hx : x ∈ U) :
      HasDerivAt (fun s ↦ J i q (s, x)) (Q i q (t, x)) t :=
    hasDerivAt_of_hasDerivAt_off_join haT hTb
      ((hjets i q).comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs ↦ ⟨hs, hx⟩))
      ((hQT i q).comp (continuousOn_id.prodMk continuousOn_const) (fun _ hs ↦ ⟨hs, hx⟩))
      (fun s hs hne ↦ htime i q s hs hne x hx) ht
  have hfinite (k : ℕ) : ∀ i q, ContDiffOn ℝ k (J i q) W := by
    induction k with
    | zero =>
      intro i q
      simpa only [Nat.cast_zero] using contDiffOn_zero.mpr (hjets i q)
    | succ k ih =>
      intro i q
      exact contDiffOn_iteratedFDeriv_succ_of_hasDerivAt hU isOpen_Ioo
        (fun t ht ↦ by
          simpa only [Nat.cast_add, Nat.cast_one] using
            contDiffOn_infty.mp (hspatial i t ht) (q + 1))
        (htimeFull i q) (hr k ih i q) (ih i (q + 1))
  have hinfty (i : ι) (q : ℕ) : ContDiffOn ℝ ∞ (J i q) W :=
    contDiffOn_infty.mpr (fun k ↦ hfinite k i q)
  -- At order zero, the curry equivalence returns the original family and velocity.
  refine ⟨hinfty, ?_, ?_⟩
  · intro i
    exact (hinfty i 0).of_iteratedFDeriv_zero
  · intro i x hx
    exact (htimeFull i 0 T ⟨haT, hTb⟩ x hx).of_iteratedFDeriv_zero

end TauCeti

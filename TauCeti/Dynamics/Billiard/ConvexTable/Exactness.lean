/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength
public import TauCeti.Dynamics.Billiard.ConvexTable.Exit
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Dynamics.Billiard.ConvexTable.Smooth

/-!
# Exactness of the billiard ball map of a convex table

Let `γ` be a convex table of perimeter `ℓ`, with billiard lift `F(s, δ) = (s₁, δ₁)`
(`TauCeti.ConvexTable.billiardLift`) and chord length `L(s, s₁) = |γ(s₁) − γ(s)|`
(`TauCeti.ConvexTable.chordLength`). Along the graph of the lift, the chord length is a primitive
of `cos δ₁ ds₁ − cos δ ds`:

* `∂_δ (L(s, F₁(s, δ))) = cos δ₁ ∂_δ F₁` (`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam`),
  for every table of class `C¹`;
* `∂_s (L(s, F₁(s, δ))) = cos δ₁ ∂_s F₁ − cos δ` whenever `F₁(·, δ)` is differentiable at `s`
  (`TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam_left`), in particular for every table of
  class `C²` (`TauCeti.ConvexTable.differentiableAt_exitParam_left`,
  `TauCeti.ConvexTable.hasDerivAt_chordLength_exitParam_left_of_two_le`).

Here `F₁(s, δ)` is the exit parameter `TauCeti.ConvexTable.exitParam s δ`, which is the first
coordinate of the lift on the strip `0 < δ < π` (`TauCeti.ConvexTable.billiardLift_fst`). In the
coordinates `(s, y)`, `y = −cos δ`, this says `F*(y ds) − y ds = −d(L ∘ (s, F₁))`: the generating
function of the billiard map is `−L`.

## References

* M. Bialy and A. E. Mironov, *The Birkhoff–Poritsky conjecture for centrally-symmetric billiard
  tables*, Ann. of Math. 196 (2022), Section 2.
-/

public section

noncomputable section

open Function Set Filter Topology

namespace TauCeti

namespace ConvexTable

attribute [local instance] Complex.finrank_real_complex_fact

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ)

omit [Fact (0 < ℓ)] in
/-- The domain `s < s₁ < s + ℓ` of the chord length is open. -/
theorem isOpen_setOf_mem_Ioo_add_period : IsOpen {p : ℝ × ℝ | p.2 ∈ Ioo p.1 (p.1 + ℓ)} :=
  (isOpen_lt continuous_fst continuous_snd).inter
    (isOpen_lt continuous_snd (continuous_fst.add continuous_const))

/-- The chord length is differentiable, as a function of both endpoints, at every chord
`(s, s₁)` with `s < s₁ < s + ℓ`. -/
theorem differentiableAt_chordLength {p : ℝ × ℝ} (hp : p.2 ∈ Ioo p.1 (p.1 + ℓ)) :
    DifferentiableAt ℝ (fun q : ℝ × ℝ => T.chordLength q.1 q.2) p :=
  (T.contDiffOn_chordLength.contDiffAt (isOpen_setOf_mem_Ioo_add_period.mem_nhds hp))
    |>.differentiableAt (by exact_mod_cast (zero_lt_one.trans_le T.one_le).ne')

/-- **Exactness in the angle.** `∂_δ (L(s, F₁(s, δ))) = cos δ₁ ∂_δ F₁` on the strip `0 < δ < π`,
for every table of class `C¹`. -/
theorem hasDerivAt_chordLength_exitParam {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun δ' => T.chordLength s (T.exitParam s δ'))
      (Real.cos (T.billiardLift (s, δ)).2 * deriv (T.exitParam s) δ) δ := by
  have hL := T.hasDerivAt_chordLength_right (s := s) hδ
  rw [T.billiardLift_fst hδ] at hL
  have h := hL.comp δ (T.hasDerivAt_exitParam hδ)
  rw [(T.hasDerivAt_exitParam hδ).deriv]
  exact h

/-- **Exactness in the base point.** If the exit parameter `F₁(·, δ)` has derivative `d` at `s`,
then `∂_s (L(s, F₁(s, δ))) = cos δ₁ d − cos δ`. -/
theorem hasDerivAt_chordLength_exitParam_left {s δ d : ℝ} (hδ : δ ∈ Ioo 0 Real.pi)
    (hd : HasDerivAt (fun s' => T.exitParam s' δ) d s) :
    HasDerivAt (fun s' => T.chordLength s' (T.exitParam s' δ))
      (Real.cos (T.billiardLift (s, δ)).2 * d - Real.cos δ) s := by
  set s₁ := T.exitParam s δ
  have hs₁ : (s, s₁).2 ∈ Ioo (s, s₁).1 ((s, s₁).1 + ℓ) := by
    simpa [s₁, T.billiardLift_fst hδ] using T.billiardLift_fst_mem_Ioo (s := s) hδ
  have hL := (T.differentiableAt_chordLength hs₁).hasFDerivAt
  set L' := fderiv ℝ (fun q : ℝ × ℝ => T.chordLength q.1 q.2) (s, s₁)
  -- The partial derivatives of `L` at `(s, s₁)` are `−cos δ` and `cos δ₁`.
  have h₁ : L' (1, 0) = -Real.cos δ := by
    have h := hL.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s s₁))
    have h' := T.hasDerivAt_chordLength_left (s := s) hδ
    rw [T.billiardLift_fst hδ] at h'
    exact h.unique h'
  have h₂ : L' (0, 1) = Real.cos (T.billiardLift (s, δ)).2 := by
    have h := hL.comp_hasDerivAt s₁ (HasDerivAt.prodMk (hasDerivAt_const s₁ s) (hasDerivAt_id s₁))
    have h' := T.hasDerivAt_chordLength_right (s := s) hδ
    rw [T.billiardLift_fst hδ] at h'
    exact h.unique h'
  have h := hL.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) hd)
  have hv : ((1 : ℝ), d) = (1, 0) + d • ((0 : ℝ), (1 : ℝ)) := by simp
  have hval : L' (1, d) = Real.cos (T.billiardLift (s, δ)).2 * d - Real.cos δ := by
    rw [hv, map_add, map_smul, h₁, h₂, smul_eq_mul]
    ring
  rw [← hval]
  exact h

/-- For a table of class `C²`, the exit parameter `F₁(·, δ)` is differentiable on the strip. -/
theorem differentiableAt_exitParam_left (hk : 2 ≤ k) {s δ : ℝ} (hδ : δ ∈ Ioo 0 Real.pi) :
    DifferentiableAt ℝ (fun s' => T.exitParam s' δ) s := by
  have hF : DifferentiableAt ℝ T.billiardLift (s, δ) :=
    ((T.contDiffOn_billiardLift (n := 1)
      (WithTop.coe_le_coe.2 (by simpa only [one_add_one_eq_two] using hk))).contDiffAt
      ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨mem_univ s, hδ⟩)).differentiableAt one_ne_zero
  have hg : DifferentiableAt ℝ (fun s' : ℝ => (s', δ)) s :=
    differentiableAt_id.prodMk (differentiableAt_const δ)
  have h := (hF.comp s hg).fst
  refine h.congr_of_eventuallyEq (.of_forall fun s' => ?_)
  simp [T.billiardLift_fst hδ]

/-- **Exactness in the base point for `C²` tables**:
`∂_s (L(s, F₁(s, δ))) = cos δ₁ ∂_s F₁ − cos δ`. -/
theorem hasDerivAt_chordLength_exitParam_left_of_two_le (hk : 2 ≤ k) {s δ : ℝ}
    (hδ : δ ∈ Ioo 0 Real.pi) :
    HasDerivAt (fun s' => T.chordLength s' (T.exitParam s' δ))
      (Real.cos (T.billiardLift (s, δ)).2 * deriv (fun s' => T.exitParam s' δ) s -
        Real.cos δ) s :=
  T.hasDerivAt_chordLength_exitParam_left hδ
    (T.differentiableAt_exitParam_left hk hδ).hasDerivAt

end ConvexTable

end TauCeti

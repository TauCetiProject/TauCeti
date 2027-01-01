/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Billiard.ConvexTable.ChordLength
import Mathlib.Analysis.Calculus.FDeriv.Extend
import TauCeti.Analysis.Calculus.DSlope.Continuous
import TauCeti.Analysis.Normed.Module.Normalize

/-!
# The chord length of a convex table up to the collapsed chords

Let `γ` be a convex table of perimeter `ℓ` with unit tangent `τ`, and let `L(s, t) = |γ(t) - γ(s)|`
be its chord length. On the open strip `s < t < s + ℓ` its differential is
`⟨τ(t), u⟩ dt - ⟨τ(s), u⟩ ds`, where `u` is the unit vector along the chord. The chord collapses to
a point on the two boundary lines `t = s` and `t = s + ℓ`, and there `L` is not differentiable on
`ℝ × ℝ`. But **`L` is continuously differentiable on the closed strip up to its boundary**:

* the direction `u` extends continuously to the closed strip, by `τ(s)` on the line `t = s` and by
  `-τ(s)` on the line `t = s + ℓ` (`TauCeti.ConvexTable.closedChordDir`,
  `TauCeti.ConvexTable.continuousOn_closedChordDir`);
* with this extension the formula for `dL` holds at every point of the closed strip, for the
  derivative within the closed strip (`TauCeti.ConvexTable.hasFDerivWithinAt_chordLength`).

Only one derivative of `γ` is used. These are the boundary values which a variational argument on
the space of possibly degenerate inscribed polygons needs.

## References

* A. Katok and B. Hasselblatt, *Introduction to the Modern Theory of Dynamical Systems*, Cambridge
  University Press, 1995, Section 9.3.
-/

public section

noncomputable section

open Function Set Filter Topology
open scoped RealInnerProductSpace

namespace TauCeti

namespace ConvexTable

variable {k : ℕ∞} {ℓ : ℝ} [Fact (0 < ℓ)] (T : ConvexTable k ℓ) {s t : ℝ}

/-- The direction of the chord from `γ(s)` to `γ(t)`, `s ≤ t ≤ s + ℓ`, **extended to collapsed
chords** by the limits of the directions of nearby chords: the tangent `τ(s)` for `t = s` and
`-τ(s)` for `t = s + ℓ`. -/
def closedChordDir (s t : ℝ) : ℂ :=
  if t = s then deriv T s else if t = s + ℓ then -deriv T s else T.chordDir s t

@[simp]
theorem closedChordDir_self (s : ℝ) : T.closedChordDir s s = deriv T s := by
  simp [closedChordDir]

@[simp]
theorem closedChordDir_self_add_period (s : ℝ) : T.closedChordDir s (s + ℓ) = -deriv T s := by
  simp [closedChordDir, (Fact.out : 0 < ℓ).ne']

/-- Between distinct points of the table the extended chord direction is the chord direction. -/
theorem closedChordDir_of_mem_Ioo (h : t ∈ Ioo s (s + ℓ)) :
    T.closedChordDir s t = T.chordDir s t := by
  simp [closedChordDir, h.1.ne', h.2.ne]

/-- The extended chord direction is a unit vector. -/
theorem norm_closedChordDir (h : t ∈ Icc s (s + ℓ)) : ‖T.closedChordDir s t‖ = 1 := by
  rcases h.1.eq_or_lt with rfl | h₁
  · rw [closedChordDir_self, T.norm_deriv]
  rcases h.2.eq_or_lt with rfl | h₂
  · rw [closedChordDir_self_add_period, norm_neg, T.norm_deriv]
  · rw [T.closedChordDir_of_mem_Ioo ⟨h₁, h₂⟩, T.norm_chordDir (T.apply_ne_of_mem_Ioo ⟨h₁, h₂⟩)]

/-- The extended chord direction is invariant under translating both ends by a multiple of the
period. -/
@[simp]
theorem closedChordDir_add_int_mul (s t : ℝ) (n : ℤ) :
    T.closedChordDir (s + n * ℓ) (t + n * ℓ) = T.closedChordDir s t := by
  simp only [closedChordDir, add_left_inj, add_right_comm s, chordDir_add_int_mul,
    T.periodic_deriv.int_mul n s]

/-- To the left of `t = s + ℓ`, the extended chord direction is the normalized divided difference
of `γ`. -/
private theorem closedChordDir_eq_normalize_dslope (h : t ∈ Ico s (s + ℓ)) :
    T.closedChordDir s t = NormedSpace.normalize (dslope T s t) := by
  rcases h.1.eq_or_lt with rfl | hst
  · rw [closedChordDir_self, dslope_same, NormedSpace.normalize_eq_self_of_norm_eq_one
      (T.norm_deriv s)]
  · rw [T.closedChordDir_of_mem_Ioo ⟨hst, h.2⟩, chordDir_def, dslope_of_ne _ hst.ne',
      slope_def_module, NormedSpace.normalize_smul_of_pos (inv_pos.2 (sub_pos.2 hst))]

/-- To the right of `t = s`, the extended chord direction is minus the normalized divided
difference of `γ` between `t` and `s + ℓ`. -/
private theorem closedChordDir_eq_neg_normalize_dslope (h : t ∈ Ioc s (s + ℓ)) :
    T.closedChordDir s t = -NormedSpace.normalize (dslope T (s + ℓ) t) := by
  rcases h.2.eq_or_lt with rfl | hst
  · rw [closedChordDir_self_add_period, dslope_same, T.periodic_deriv s,
      NormedSpace.normalize_eq_self_of_norm_eq_one (T.norm_deriv s)]
  · rw [T.closedChordDir_of_mem_Ioo ⟨h.1, hst⟩, chordDir_def, dslope_of_ne _ hst.ne,
      slope_def_module, NormedSpace.normalize_smul_of_neg (inv_lt_zero.2 (sub_neg.2 hst)), neg_neg,
      T.apply_add_period]

/-- **The chord direction extends continuously** to the closed strip `s ≤ t ≤ s + ℓ`. -/
theorem continuousOn_closedChordDir :
    ContinuousOn (fun p : ℝ × ℝ => T.closedChordDir p.1 p.2) {p | p.2 ∈ Icc p.1 (p.1 + ℓ)} := by
  have hℓ : 0 < ℓ := Fact.out
  have hT : ContDiff ℝ 1 T := T.contDiff.of_le (by exact_mod_cast T.one_le)
  have hD : Continuous fun p : ℝ × ℝ => dslope T p.1 p.2 := by
    simpa using continuousOn_dslope_prod isOpen_univ hT.contDiffOn
  rintro ⟨s, t⟩ hst
  simp only [mem_ofPred_eq] at hst
  rcases hst.2.lt_or_eq with ht | rfl
  · have hne : dslope T s t ≠ 0 := by
      rcases hst.1.eq_or_lt with rfl | h
      · simpa using T.deriv_ne_zero s
      · simpa [dslope_of_ne _ h.ne', slope_def_module, sub_eq_zero, h.ne'] using
          T.apply_ne_of_mem_Ioo ⟨h, ht⟩
    have h : ContinuousAt (fun p : ℝ × ℝ => NormedSpace.normalize (dslope T p.1 p.2)) (s, t) :=
      hD.continuousAt.tendsto.normalize hne
    refine h.continuousWithinAt.congr_of_eventuallyEq ?_
      (T.closedChordDir_eq_normalize_dslope ⟨hst.1, ht⟩)
    have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, t), p.2 < p.1 + ℓ :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds ht
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with p hp hp'
    exact T.closedChordDir_eq_normalize_dslope ⟨hp.1, hp'⟩
  · have hne : dslope T (s + ℓ) (s + ℓ) ≠ 0 := by simpa using T.deriv_ne_zero (s + ℓ)
    have hD' : Continuous fun p : ℝ × ℝ => dslope T (p.1 + ℓ) p.2 :=
      hD.comp (f := fun p : ℝ × ℝ => (p.1 + ℓ, p.2)) (by fun_prop)
    have h : ContinuousAt (fun p : ℝ × ℝ => -NormedSpace.normalize (dslope T (p.1 + ℓ) p.2))
        (s, s + ℓ) := (hD'.continuousAt.tendsto.normalize hne).neg
    refine h.continuousWithinAt.congr_of_eventuallyEq ?_
      (T.closedChordDir_eq_neg_normalize_dslope ⟨by linarith, le_rfl⟩)
    have hlt : ∀ᶠ p : ℝ × ℝ in 𝓝 (s, s + ℓ), p.1 < p.2 :=
      (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (show s < s + ℓ by linarith)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds hlt] with p hp hp'
    exact T.closedChordDir_eq_neg_normalize_dslope ⟨hp', hp.2⟩

/-- **The differential of the chord length on the closed strip** `s ≤ t ≤ s + ℓ`, collapsed chords
included: `dL = ⟨τ(t), u⟩ dt - ⟨τ(s), u⟩ ds`, with `u` the extended chord direction. At a collapsed
chord this is a derivative within the closed strip only. -/
theorem hasFDerivWithinAt_chordLength (h : t ∈ Icc s (s + ℓ)) :
    HasFDerivWithinAt (fun p : ℝ × ℝ => T.chordLength p.1 p.2)
      (⟪deriv T t, T.closedChordDir s t⟫ • ContinuousLinearMap.snd ℝ ℝ ℝ -
        ⟪deriv T s, T.closedChordDir s t⟫ • ContinuousLinearMap.fst ℝ ℝ ℝ)
      {p | p.2 ∈ Icc p.1 (p.1 + ℓ)} (s, t) := by
  have hℓ : 0 < ℓ := Fact.out
  set U : Set (ℝ × ℝ) := {p | p.2 ∈ Ioo p.1 (p.1 + ℓ)}
  -- The open strip is the preimage of `(0, ℓ)` under `(s, t) ↦ t - s`.
  let g : ℝ × ℝ →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ - ContinuousLinearMap.fst ℝ ℝ ℝ
  have hU : U = g ⁻¹' Ioo 0 ℓ := by
    ext p
    simp [U, g, sub_lt_iff_lt_add']
  have hcl : closure U = {p | p.2 ∈ Icc p.1 (p.1 + ℓ)} := by
    have hg : IsOpenMap g := g.isOpenMap fun x => ⟨(0, x), by simp [g]⟩
    rw [hU, ← hg.preimage_closure_eq_closure_preimage g.continuous, closure_Ioo hℓ.ne]
    ext p
    simp [g, add_comm ℓ]
  have hUcl : U ⊆ {p | p.2 ∈ Icc p.1 (p.1 + ℓ)} := hcl ▸ subset_closure
  rw [← hcl]
  refine hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun p hp => (T.differentiableAt_chordLength hp).differentiableWithinAt)
    (hU ▸ (convex_Ioo 0 ℓ).linear_preimage g.toLinearMap)
    (hU ▸ isOpen_Ioo.preimage g.continuous)
    (fun p _ => T.continuous_chordLength.continuousWithinAt) ?_
  have hu : Tendsto (fun p : ℝ × ℝ => T.closedChordDir p.1 p.2) (𝓝[U] (s, t))
      (𝓝 (T.closedChordDir s t)) :=
    (T.continuousOn_closedChordDir (s, t) h).mono hUcl
  have h₁ : Tendsto (fun p : ℝ × ℝ => deriv T p.1) (𝓝[U] (s, t)) (𝓝 (deriv T s)) :=
    (T.continuous_deriv.comp continuous_fst).continuousWithinAt
  have h₂ : Tendsto (fun p : ℝ × ℝ => deriv T p.2) (𝓝[U] (s, t)) (𝓝 (deriv T t)) :=
    (T.continuous_deriv.comp continuous_snd).continuousWithinAt
  refine (((h₂.inner hu).smul_const _).sub ((h₁.inner hu).smul_const _)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p hp
  rw [T.closedChordDir_of_mem_Ioo hp]
  exact (T.hasFDerivAt_chordLength (T.apply_ne_of_mem_Ioo hp)).fderiv.symm

end ConvexTable

end TauCeti

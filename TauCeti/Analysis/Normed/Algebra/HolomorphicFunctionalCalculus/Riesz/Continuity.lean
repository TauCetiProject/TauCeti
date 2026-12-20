/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz.Basic
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Normed.Operator.IdempotentRange
import TauCeti.Algebra.Algebra.Resolvent
import TauCeti.Analysis.Normed.Algebra.Spectrum
import TauCeti.MeasureTheory.Integral.Circle.Integral

/-!
# Continuity of Riesz idempotents

Let `a` be an element of a complex Banach algebra `A` and let the circle `|z - μ| = r` miss the
spectrum `σ(a)`. Then the part of `σ(a)` inside the circle is a clopen part of the spectrum,
`TauCeti.spectrumBallClopens a μ r`, and its Riesz idempotent is the contour integral
`(2πi)⁻¹ ∮_{|z - μ| = r} (z1 - a)⁻¹ dz` (`TauCeti.rieszIdempotent_spectrumBallClopens`).

The circle also misses the spectra of all elements near `a`, and on it their resolvents converge
uniformly to that of `a` (`IsCompact.tendstoUniformlyOn_resolvent`). Integrating, the Riesz
idempotent of the part of the spectrum inside a fixed circle depends continuously on the element
(`TauCeti.continuousAt_rieszIdempotent_spectrumBallClopens`). For operators on a complex Banach
space, nearby idempotents have isomorphic ranges, so the spectral subspace of the part of the
spectrum inside the circle keeps its isomorphism type, and in particular its dimension, under small
perturbations in operator norm.

This is the mechanism behind the spectral approximation theory of compact operators: if `T_n → T`
in norm and the circle isolates a nonzero eigenvalue `μ` of a compact operator `T`, then for large
`n` the spectral subspace of `T_n` for the disc has dimension `finrank (maxGenEigenspace T μ)`;
this corollary is proved in `TauCeti.Analysis.Normed.Operator.Compact.SpectralProjection`.

## Main results

* `TauCeti.spectrumBallClopens`: the part of the spectrum inside a circle missing it.
* `TauCeti.image_coe_spectrumBallClopens`: as a subset of `ℂ`, this part is the set of spectral
  values in the open disc.
* `TauCeti.disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton` and
  `TauCeti.mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton`: if `μ` is the only
  spectral value in the closed disc, the circle misses the spectrum and the part inside it is `{μ}`.
* `TauCeti.rieszIdempotent_spectrumBallClopens`: its Riesz idempotent is a circle integral of the
  resolvent.
* `TauCeti.continuousAt_rieszIdempotent_spectrumBallClopens`: continuity of the Riesz idempotent
  of the part of the spectrum inside a fixed circle.
* `TauCeti.exists_eventually_norm_rieszIdempotent_sub_mul_le`: on an element `p` commuting with
  `a`, the two idempotents differ by at most a constant times `‖(a - b) * p‖`.
* `TauCeti.eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumBallClopens`
  and `TauCeti.eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq`: for operators,
  the ranges of these idempotents are isomorphic for all nearby operators.

## References

* T. Kato, *Perturbation Theory for Linear Operators*, Springer, Chapter IV, §3.4.
* D. Boffi, *Finite element approximation of eigenvalue problems*, Acta Numerica 19 (2010),
  Theorem 9.1.
-/

public noncomputable section

open Complex Metric Set Filter Topology TopologicalSpace
open TauCeti.Contour TauCeti.Contour.Cycle

open scoped Real

namespace TauCeti

section Clopens

variable {A : Type*} [Ring A] [Algebra ℂ A]

open Classical in
/-- The part of the spectrum of `a` inside the circle `sphere μ r`, as a clopen subset of the
spectrum. It is the set of spectral values `x` with `dist x μ < r` whenever the circle misses the
spectrum (`TauCeti.mem_spectrumBallClopens`), and `⊥` otherwise. -/
def spectrumBallClopens (a : A) (μ : ℂ) (r : ℝ) : Clopens (spectrum ℂ a) :=
  if h : Disjoint (sphere μ r) (spectrum ℂ a) then
    ⟨Subtype.val ⁻¹' ball μ r, isClopen_preimage_val isOpen_ball
      (h.mono_left frontier_ball_subset_sphere)⟩
  else ⊥

@[simp]
theorem mem_spectrumBallClopens {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) {x : spectrum ℂ a} :
    x ∈ spectrumBallClopens a μ r ↔ dist (x : ℂ) μ < r := by
  rw [spectrumBallClopens, dite_eq_left h, ← SetLike.mem_coe, Clopens.coe_mk, mem_preimage,
    mem_ball]

@[simp]
theorem spectrumBallClopens_eq_bot_of_not_disjoint {a : A} {μ : ℂ} {r : ℝ}
    (h : ¬Disjoint (sphere μ r) (spectrum ℂ a)) : spectrumBallClopens a μ r = ⊥ := by
  rw [spectrumBallClopens, dite_eq_right h]

/-- For a negative radius the disc is empty, and so is the part of the spectrum inside it. -/
theorem spectrumBallClopens_of_neg (a : A) (μ : ℂ) {r : ℝ} (hr : r < 0) :
    spectrumBallClopens a μ r = ⊥ := by
  have hd : Disjoint (sphere μ r) (spectrum ℂ a) := by
    rw [sphere_eq_empty_of_neg hr]
    exact Set.empty_disjoint _
  refine Clopens.ext ?_
  rw [Clopens.coe_bot]
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  have := (mem_spectrumBallClopens hd).1 hx
  linarith [dist_nonneg (x := (x : ℂ)) (y := μ)]

/-- When the circle `sphere μ r` misses the spectrum of `a`, the part of the spectrum inside it,
viewed in `ℂ`, is the set of spectral values in the open disc `ball μ r`. -/
theorem image_coe_spectrumBallClopens {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    ((↑) '' (spectrumBallClopens a μ r : Set (spectrum ℂ a)) : Set ℂ) =
      spectrum ℂ a ∩ ball μ r := by
  ext z
  simp [mem_spectrumBallClopens h, and_comm]

/-- If `μ` is the only spectral value of `a` in the closed disc `closedBall μ r` with `0 < r`, the
circle `sphere μ r` misses the spectrum. -/
theorem disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton {a : A} {μ : ℂ} {r : ℝ}
    (hr : 0 < r) (hiso : spectrum ℂ a ∩ closedBall μ r = {μ}) :
    Disjoint (sphere μ r) (spectrum ℂ a) := Set.disjoint_left.2 fun z hz hσ ↦ by
  have hz' : z ∈ spectrum ℂ a ∩ closedBall μ r := ⟨hσ, sphere_subset_closedBall hz⟩
  rw [hiso, mem_singleton_iff] at hz'
  rw [hz', mem_sphere, dist_self] at hz
  exact hr.ne hz

/-- If `μ` is the only spectral value of `a` in the closed disc `closedBall μ r` with `0 < r`, the
part of the spectrum inside the circle `sphere μ r` is `{μ}`. -/
theorem mem_spectrumBallClopens_iff_eq_of_inter_closedBall_eq_singleton {a : A} {μ : ℂ} {r : ℝ}
    (hr : 0 < r) (hiso : spectrum ℂ a ∩ closedBall μ r = {μ}) {x : spectrum ℂ a} :
    x ∈ spectrumBallClopens a μ r ↔ (x : ℂ) = μ := by
  rw [mem_spectrumBallClopens (disjoint_sphere_spectrum_of_inter_closedBall_eq_singleton hr hiso)]
  refine ⟨fun hx ↦ ?_, fun hx ↦ by rwa [hx, dist_self]⟩
  have hx' : (x : ℂ) ∈ spectrum ℂ a ∩ closedBall μ r := ⟨x.property, mem_closedBall.2 hx.le⟩
  rwa [hiso, mem_singleton_iff] at hx'

end Clopens

section Circles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- The cycle `C(μ, r) + C(μ, R) - C(μ, ρ)` winds once around the points inside the circle of
radius `r`. -/
private theorem windingNumber_circleCycle_add_sub_of_dist_lt {μ w : ℂ} {r ρ R : ℝ}
    (hr : dist w μ < r) (hρ : dist w μ < ρ) (hR : dist w μ < R) :
    windingNumber w (circleCycle μ r + circleCycle μ R - circleCycle μ ρ) = 1 := by
  rw [map_sub, map_add, windingNumber_circleCycle_eq_one_of_dist_lt hr,
    windingNumber_circleCycle_eq_one_of_dist_lt hR,
    windingNumber_circleCycle_eq_one_of_dist_lt hρ]
  simp

/-- The cycle `C(μ, r) + C(μ, R) - C(μ, ρ)` does not wind around the points of the annulus
`r < |z - μ| < ρ`. -/
private theorem windingNumber_circleCycle_add_sub_of_lt_dist_of_dist_lt {μ w : ℂ} {r ρ R : ℝ}
    (hr₀ : 0 ≤ r) (hr : r < dist w μ) (hρ : dist w μ < ρ) (hR : dist w μ < R) :
    windingNumber w (circleCycle μ r + circleCycle μ R - circleCycle μ ρ) = 0 := by
  rw [map_sub, map_add, windingNumber_circleCycle_eq_zero_of_lt_dist hr₀ hr,
    windingNumber_circleCycle_eq_one_of_dist_lt hR,
    windingNumber_circleCycle_eq_one_of_dist_lt hρ]
  simp

/-- The cycle `C(μ, r) + C(μ, R) - C(μ, ρ)` winds once around the points of the annulus
`ρ < |z - μ| < R`. -/
private theorem windingNumber_circleCycle_add_sub_of_lt_dist {μ w : ℂ} {r ρ R : ℝ}
    (hr₀ : 0 ≤ r) (hρ₀ : 0 ≤ ρ) (hrρ : r ≤ ρ) (hρ : ρ < dist w μ) (hR : dist w μ < R) :
    windingNumber w (circleCycle μ r + circleCycle μ R - circleCycle μ ρ) = 1 := by
  rw [map_sub, map_add, windingNumber_circleCycle_eq_zero_of_lt_dist hr₀ (hrρ.trans_lt hρ),
    windingNumber_circleCycle_eq_one_of_dist_lt hR,
    windingNumber_circleCycle_eq_zero_of_lt_dist hρ₀ hρ]
  simp

/-- The integral over `C(μ, r) + C(μ, R) - C(μ, ρ)` of a function vanishing on the two outer
circles is its integral over the circle of radius `r`. -/
private theorem integral_circleCycle_add_sub {μ : ℂ} {r ρ R : ℝ} (hρ : 0 ≤ ρ) (hR : 0 ≤ R)
    {f : ℂ → E} (hfρ : ∀ z ∈ sphere μ ρ, f z = 0) (hfR : ∀ z ∈ sphere μ R, f z = 0) :
    integral f (circleCycle μ r + circleCycle μ R - circleCycle μ ρ) = ∮ z in C(μ, r), f z := by
  have hzero : ∀ {s : ℝ}, 0 ≤ s → (∀ z ∈ sphere μ s, f z = 0) → integral f (circleCycle μ s) = 0 :=
    fun hs hf ↦ by
      rw [integral_congr (g := fun z ↦ (0 : ℂ) • f z), integral_smul, zero_smul]
      intro z hz
      rw [trace_circleCycle, abs_of_nonneg hs] at hz
      simp [hf z hz]
  rw [map_sub, map_add, hzero hρ hfρ, hzero hR hfR, add_zero, sub_zero, integral_circleCycle]

end Circles

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

omit [CompleteSpace A] in
/-- In the configuration of the circle-integral formula below, the cycle
`C(μ, r) + C(μ, R) - C(μ, ρ₃)` lies in the neighbourhood `ball μ ρ₁ ∪ (closedBall μ ρ₂)ᶜ` of the
spectrum and misses the spectrum. -/
private theorem isIn_circleCycle_add_sub {a : A} {μ : ℂ} {r ρ₁ ρ₂ ρ₃ R : ℝ}
    (hr : 0 ≤ r) (h₁ : r < ρ₁) (h₂ : ρ₁ < ρ₂) (h₃ : ρ₂ < ρ₃) (h₄ : ρ₃ < R)
    (hσ : ∀ z ∈ spectrum ℂ a, dist z μ < r ∨ ρ₃ < dist z μ ∧ dist z μ < R)
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    IsIn (circleCycle μ r + circleCycle μ R - circleCycle μ ρ₃)
      ((ball μ ρ₁ ∪ (closedBall μ ρ₂)ᶜ) \ spectrum ℂ a) := by
  have hout : ∀ {ρ : ℝ}, ρ₂ < ρ → ∀ z, dist z μ = ρ → z ∈ ball μ ρ₁ ∪ (closedBall μ ρ₂)ᶜ :=
    fun hρ z hz ↦ Or.inr fun h' ↦ by linarith [mem_closedBall.1 h']
  refine (IsIn.add ((isIn_circleCycle_iff hr).2 fun z hz ↦ ?_) ((isIn_circleCycle_iff
    (by linarith)).2 fun z hz ↦ ?_)).sub ((isIn_circleCycle_iff (by linarith)).2 fun z hz ↦ ?_)
  rotate_left
  · rw [mem_sphere] at hz
    exact ⟨hout (by linarith) z hz, fun hσz ↦ (hσ z hσz).elim (fun h' ↦ by linarith)
      fun h' ↦ by linarith [h'.2]⟩
  · rw [mem_sphere] at hz
    exact ⟨hout h₃ z hz, fun hσz ↦ (hσ z hσz).elim (fun h' ↦ by linarith)
      fun h' ↦ by linarith [h'.1]⟩
  · exact ⟨Or.inl (mem_ball.2 (by linarith [mem_sphere.1 hz])), h.notMem_of_mem_left hz⟩

/-- The circle-integral formula for the Riesz idempotent of the part of the spectrum inside the
circle of radius `r`, given radii `r < ρ₁ < ρ₂ < ρ₃ < R` such that every point of the spectrum lies
inside the circle of radius `r` or in the annulus `ρ₃ < |z - μ| < R`. -/
private theorem rieszIdempotent_spectrumBallClopens_of_lt {a : A} {μ : ℂ} {r ρ₁ ρ₂ ρ₃ R : ℝ}
    (hr : 0 ≤ r) (h₁ : r < ρ₁) (h₂ : ρ₁ < ρ₂) (h₃ : ρ₂ < ρ₃) (h₄ : ρ₃ < R)
    (hσ : ∀ z ∈ spectrum ℂ a, dist z μ < r ∨ ρ₃ < dist z μ ∧ dist z μ < R)
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    rieszIdempotent a (spectrumBallClopens a μ r) =
      (2 * π * I)⁻¹ • ∮ z in C(μ, r), resolvent a z := by
  -- The cutoff `χ` is `1` inside `ρ₁` and `0` outside `ρ₂`, and the cycle
  -- `C(μ, r) + C(μ, R) - C(μ, ρ₃)` winds once around the spectrum.
  set U : Set ℂ := ball μ ρ₁ ∪ (closedBall μ ρ₂)ᶜ
  set χ : ℂ → ℂ := fun z ↦ if dist z μ < ρ₁ then 1 else 0
  have hσU : spectrum ℂ a ⊆ U := fun z hz ↦ (hσ z hz).elim
    (fun h' ↦ Or.inl (mem_ball.2 (by linarith)))
    fun h' ↦ Or.inr fun h'' ↦ by linarith [mem_closedBall.1 h'']
  have hidem : ∀ z ∈ U, IsIdempotentElem (χ z) := fun z _ ↦ by
    by_cases h' : dist z μ < ρ₁ <;> simp [χ, h', IsIdempotentElem]
  have hK : ∀ (x : ℂ) (hx : x ∈ spectrum ℂ a),
      χ x = 1 ↔ (⟨x, hx⟩ : spectrum ℂ a) ∈ spectrumBallClopens a μ r := fun x hx ↦ by
    rw [mem_spectrumBallClopens h]
    simp only [χ]
    split_ifs with h'
    · simpa only [true_iff] using (hσ x hx).resolve_right fun h'' ↦ by linarith
    · simp only [zero_ne_one, false_iff, not_lt]
      linarith
  have hχ : DifferentiableOn ℂ χ U :=
    ((differentiableOn_const 1).congr fun z hz ↦ by simp [χ, mem_ball.1 hz]).union_of_isOpen
      ((differentiableOn_const 0).congr fun z hz ↦ by
        have : ¬dist z μ < ρ₁ := fun h' ↦ hz (mem_closedBall.2 (by linarith))
        simp [χ, this])
      isOpen_ball isClosed_closedBall.isOpen_compl
  have hn : IsNullHomologous (circleCycle μ r + circleCycle μ R - circleCycle μ ρ₃) U := by
    refine isNullHomologous_iff.2 fun w hw ↦ ?_
    simp only [U, mem_union, mem_ball, mem_compl_iff, mem_closedBall, not_or, not_lt,
      not_not] at hw
    exact windingNumber_circleCycle_add_sub_of_lt_dist_of_dist_lt hr (by linarith) (by linarith)
      (by linarith)
  have hw : ∀ z ∈ spectrum ℂ a,
      windingNumber z (circleCycle μ r + circleCycle μ R - circleCycle μ ρ₃) = 1 := fun z hz ↦ by
    rcases hσ z hz with h' | h'
    · exact windingNumber_circleCycle_add_sub_of_dist_lt h' (by linarith) (by linarith)
    · exact windingNumber_circleCycle_add_sub_of_lt_dist hr (by linarith) (by linarith) h'.1 h'.2
  rw [rieszIdempotent_eq_integral a _ (isOpen_ball.union isClosed_closedBall.isOpen_compl) hσU hχ
    hidem hK _ (isIn_circleCycle_add_sub hr h₁ h₂ h₃ h₄ hσ h) hn hw,
    integral_circleCycle_add_sub (by linarith) (by linarith), circleIntegral.integral_congr hr]
  -- The cutoff is `1` on the circle of radius `r` and `0` on the other two circles.
  · intro z hz
    simp [χ, show dist z μ < ρ₁ by linarith [mem_sphere.1 hz]]
  all_goals
    intro z hz
    simp [χ, not_lt.2 (show ρ₁ ≤ dist z μ by linarith [mem_sphere.1 hz])]

/-- **The Riesz idempotent of the part of the spectrum inside a circle.** If the circle
`sphere μ r` misses the spectrum of `a`, the Riesz idempotent of the part of the spectrum inside
it is `(2πi)⁻¹ ∮_{|z - μ| = r} (z1 - a)⁻¹ dz`. -/
theorem rieszIdempotent_spectrumBallClopens {a : A} {μ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    rieszIdempotent a (spectrumBallClopens a μ r) =
      (2 * π * I)⁻¹ • ∮ z in C(μ, r), resolvent a z := by
  -- The spectrum avoids an annulus `r - δ < |z - μ| < r + δ`, in which we place the radii
  -- `ρ₁ < ρ₂ < ρ₃`, and lies in the disc of radius `R = r + δ + ‖a‖ + ‖μ‖`.
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ > 0, ∀ z ∈ spectrum ℂ a, δ ≤ |dist z μ - r| := by
    have hD : IsClosed ((fun z ↦ dist z μ) '' spectrum ℂ a) :=
      ((spectrum.isCompact ℂ a).image (continuous_id.dist continuous_const)).isClosed
    have hr' : r ∈ ((fun z ↦ dist z μ) '' spectrum ℂ a)ᶜ := by
      rintro ⟨z, hz, rfl⟩
      exact h.notMem_of_mem_left (mem_sphere.2 rfl) hz
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hD.isOpen_compl r hr'
    refine ⟨δ, hδ, fun z hz ↦ not_lt.1 fun hlt ↦ hball ?_ ⟨z, hz, rfl⟩⟩
    rwa [mem_ball, Real.dist_eq]
  refine rieszIdempotent_spectrumBallClopens_of_lt (ρ₁ := r + δ / 4) (ρ₂ := r + δ / 2)
    (ρ₃ := r + 3 * δ / 4) (R := r + δ + ‖a‖ + ‖μ‖) hr (by linarith) (by linarith) (by linarith)
    (by linarith [norm_nonneg a, norm_nonneg μ]) (fun z hz ↦ ?_) h
  have hR : dist z μ < r + δ + ‖a‖ + ‖μ‖ := by
    have := mem_closedBall_zero_iff.1 (spectrum.subset_closedBall_norm a hz)
    linarith [dist_le_norm_add_norm z μ]
  rcases le_abs'.1 (hgap z hz) with h' | h'
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, hR⟩

/-- **Continuity of Riesz idempotents.** If the circle `sphere μ r` misses the spectrum of `a`, the
Riesz idempotent of the part of the spectrum inside the circle depends continuously on the
element, at `a`. -/
theorem continuousAt_rieszIdempotent_spectrumBallClopens {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    ContinuousAt (fun b ↦ rieszIdempotent b (spectrumBallClopens b μ r)) a := by
  rcases lt_or_ge r 0 with hr | hr
  · simp_rw [spectrumBallClopens_of_neg _ μ hr, rieszIdempotent_bot]
    exact continuousAt_const
  have hsub : sphere μ r ⊆ resolventSet ℂ a := fun z hz ↦
    spectrum.notMem_iff.1 (h.notMem_of_mem_left hz)
  have hev : ∀ᶠ b in 𝓝 a, Disjoint (sphere μ r) (spectrum ℂ b) :=
    spectrum.eventually_disjoint_of_isClosed isClosed_sphere h
  have hint : Tendsto (fun b ↦ (2 * π * I)⁻¹ • ∮ z in C(μ, r), resolvent b z) (𝓝 a)
      (𝓝 ((2 * π * I)⁻¹ • ∮ z in C(μ, r), resolvent a z)) := by
    refine Tendsto.const_smul ?_ _
    refine (IsCompact.tendstoUniformlyOn_resolvent (isCompact_sphere μ r) hsub
      ).tendsto_circleIntegral_of_continuousOn hr ?_
    filter_upwards [hev] with b hb
    exact (spectrum.differentiableOn_resolvent b).continuousOn.mono fun z hz ↦
      spectrum.notMem_iff.1 (hb.notMem_of_mem_left hz)
  rw [ContinuousAt, rieszIdempotent_spectrumBallClopens hr h]
  refine hint.congr' ?_
  filter_upwards [hev] with b hb
  exact (rieszIdempotent_spectrumBallClopens hr hb).symm

/-- On an element `p` commuting with `a`, the difference of the Riesz idempotents for the disc is
the circle integral of `R_b(z) (a - b) p R_a(z)`, which gives the bound by the suprema of the
resolvents on the circle. -/
private theorem norm_rieszIdempotent_sub_mul_le {a b p : A} {μ : ℂ} {r C D : ℝ} (hr : 0 ≤ r)
    (ha : Disjoint (sphere μ r) (spectrum ℂ a)) (hb : Disjoint (sphere μ r) (spectrum ℂ b))
    (hp : Commute a p) (hC : ∀ z ∈ sphere μ r, ‖resolvent a z‖ ≤ C)
    (hD : ∀ z ∈ sphere μ r, ‖resolvent b z‖ ≤ D) :
    ‖(rieszIdempotent a (spectrumBallClopens a μ r) -
        rieszIdempotent b (spectrumBallClopens b μ r)) * p‖ ≤ r * (D * C) * ‖(a - b) * p‖ := by
  have hcont {c : A} (hc : Disjoint (sphere μ r) (spectrum ℂ c)) :
      CircleIntegrable (resolvent c) μ r :=
    ((spectrum.differentiableOn_resolvent c).continuousOn.mono fun z hz ↦
      spectrum.notMem_iff.1 (hc.notMem_of_mem_left hz)).circleIntegrable hr
  have hint := (hcont ha).sub (hcont hb)
  have hmul : (∮ z in C(μ, r), (resolvent a z - resolvent b z)) * p =
      ∮ z in C(μ, r), (resolvent a z - resolvent b z) * p := by
    simpa [sub_mul] using
      (((ContinuousLinearMap.mul ℂ A).flip p).circleIntegral_comp_comm hint).symm
  rw [rieszIdempotent_spectrumBallClopens hr ha, rieszIdempotent_spectrumBallClopens hr hb,
    ← smul_sub, ← circleIntegral.integral_sub (hcont ha) (hcont hb), smul_mul_assoc, hmul,
    mul_assoc r]
  refine circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hr fun z hz ↦ ?_
  have haz := spectrum.notMem_iff.1 (ha.notMem_of_mem_left hz)
  have hbz := spectrum.notMem_iff.1 (hb.notMem_of_mem_left hz)
  have hres : (resolvent a z - resolvent b z) * p =
      resolvent b z * ((a - b) * p) * resolvent a z := by
    rw [← neg_sub, spectrum.resolvent_sub_resolvent hbz haz, ← neg_sub a b]
    simp only [mul_neg, neg_mul, neg_neg, mul_assoc, (hp.symm.resolvent_right z).eq]
  calc ‖(resolvent a z - resolvent b z) * p‖
      ≤ ‖resolvent b z‖ * ‖(a - b) * p‖ * ‖resolvent a z‖ := hres ▸ norm_mul₃_le
    _ ≤ D * ‖(a - b) * p‖ * C := by
      have := (norm_nonneg _).trans (hD z hz)
      gcongr
      exacts [hD z hz, hC z hz]
    _ = D * C * ‖(a - b) * p‖ := by ring

/-- **First-order bound for Riesz idempotents.** Let the circle `sphere μ r` miss the spectrum of
`a`, and let `P a` be the Riesz idempotent of the part of the spectrum of `a` inside the circle.
There is a constant `c` such that for every `b` near `a` and every `p` commuting with `a`,
`‖(P a - P b) * p‖ ≤ c * ‖(a - b) * p‖`. For `p = 1` this is a Lipschitz bound at `a`. For `p = P a`
only the values of `a - b` on the spectral subspace enter. -/
theorem exists_eventually_norm_rieszIdempotent_sub_mul_le {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    ∃ c : ℝ, ∀ᶠ b in 𝓝 a, ∀ p : A, Commute a p →
      ‖(rieszIdempotent a (spectrumBallClopens a μ r) -
        rieszIdempotent b (spectrumBallClopens b μ r)) * p‖ ≤ c * ‖(a - b) * p‖ := by
  rcases lt_or_ge r 0 with hr | hr
  · exact ⟨0, .of_forall fun b p _ ↦ by simp [spectrumBallClopens_of_neg _ μ hr]⟩
  have hsub : sphere μ r ⊆ resolventSet ℂ a := fun z hz ↦
    spectrum.notMem_iff.1 (h.notMem_of_mem_left hz)
  obtain ⟨C, hC⟩ := (isCompact_sphere μ r).exists_bound_of_continuousOn
    ((spectrum.differentiableOn_resolvent a).continuousOn.mono hsub)
  refine ⟨r * ((C + 1) * C), ?_⟩
  filter_upwards [spectrum.eventually_disjoint_of_isClosed isClosed_sphere h,
    Metric.tendstoUniformlyOn_iff.1
      (IsCompact.tendstoUniformlyOn_resolvent (isCompact_sphere μ r) hsub) 1 one_pos] with b hb hab
  refine fun p hp ↦ norm_rieszIdempotent_sub_mul_le hr h hb hp hC fun z hz ↦ ?_
  have hlt := hab z hz
  rw [dist_comm, dist_eq_norm] at hlt
  linarith [hC z hz, norm_le_norm_add_norm_sub' (resolvent b z) (resolvent a z)]

end Algebra

section Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Stability of spectral subspaces.** If the circle `sphere μ r` misses the spectrum of an
operator `T`, then for every operator `S` near `T` in norm the range of the Riesz idempotent of the
part of the spectrum of `S` inside the circle is isomorphic to that of `T`. -/
theorem eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumBallClopens
    {T : E →L[ℂ] E} {μ : ℂ} {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T)) :
    ∀ᶠ S in 𝓝 T, Nonempty ((rieszIdempotent T (spectrumBallClopens T μ r)).range ≃L[ℂ]
      (rieszIdempotent S (spectrumBallClopens S μ r)).range) := by
  -- View the Riesz idempotents as a continuous path in the space of idempotent operators, on
  -- which the rank is locally constant.
  let P : (E →L[ℂ] E) → {p : E →L[ℂ] E // IsIdempotentElem p} := fun S ↦
    ⟨rieszIdempotent S (spectrumBallClopens S μ r), isIdempotentElem_rieszIdempotent _ _⟩
  have hP : Tendsto P (𝓝 T) (𝓝 (P T)) :=
    tendsto_subtype_rng.2 (continuousAt_rieszIdempotent_spectrumBallClopens h)
  exact hP.eventually (eventually_nonempty_continuousLinearEquiv_range continuous_subtypeVal
    (fun p ↦ p.property) (P T))

/-- The dimension of the spectral subspace of the part of the spectrum inside a circle missing the
spectrum of `T` is the same for all operators near `T` in norm. -/
theorem eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq
    {T : E →L[ℂ] E} {μ : ℂ} {r : ℝ} (h : Disjoint (sphere μ r) (spectrum ℂ T)) :
    ∀ᶠ S in 𝓝 T, Module.finrank ℂ (rieszIdempotent S (spectrumBallClopens S μ r)).range =
      Module.finrank ℂ (rieszIdempotent T (spectrumBallClopens T μ r)).range :=
  (eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumBallClopens h).mono
    fun _ ⟨e⟩ ↦ e.toLinearEquiv.finrank_eq.symm

end Operator

end TauCeti

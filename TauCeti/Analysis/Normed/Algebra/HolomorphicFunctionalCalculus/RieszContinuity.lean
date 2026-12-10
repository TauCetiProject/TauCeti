/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Algebra.HolomorphicFunctionalCalculus.Riesz
public import TauCeti.Analysis.Contour.Cycle.Circle
public import TauCeti.Analysis.Normed.Operator.IdempotentRange
public import TauCeti.Analysis.Normed.Operator.Compact.SpectralProjection
import TauCeti.Analysis.Normed.Algebra.Spectrum

/-!
# Continuity of Riesz idempotents

Let `a` be an element of a complex Banach algebra `A` and let the circle `|z - μ| = r` miss the
spectrum `σ(a)`. Then the part of `σ(a)` inside the circle is a clopen part of the spectrum,
`TauCeti.spectrumBallClopens a μ r`, and its Riesz idempotent is the contour integral
`(2πi)⁻¹ ∮_{|z - μ| = r} (z1 - a)⁻¹ dz` (`TauCeti.rieszIdempotent_spectrumBallClopens`).

The circle also misses the spectra of all elements near `a`, and on it their resolvents converge
uniformly to that of `a` (`TauCeti.tendstoUniformlyOn_resolvent`). Integrating, the Riesz
idempotent of the part of the spectrum inside a fixed circle depends continuously on the element
(`TauCeti.continuousAt_rieszIdempotent_spectrumBallClopens`). For operators on a complex Banach
space, nearby idempotents have isomorphic ranges, so the spectral subspace of the part of the
spectrum inside the circle keeps its isomorphism type, and in particular its dimension, under small
perturbations in operator norm.

This is the mechanism behind the spectral approximation theory of compact operators: if `T_n → T`
in norm, the eigenvalues of `T_n` inside a circle around an isolated eigenvalue of `T` carry, for
large `n`, a total algebraic multiplicity equal to that of the eigenvalue.

## Main results

* `TauCeti.spectrumBallClopens`: the part of the spectrum inside a circle missing it.
* `TauCeti.rieszIdempotent_spectrumBallClopens`: its Riesz idempotent is a circle integral of the
  resolvent.
* `TauCeti.tendstoUniformlyOn_resolvent`: resolvents of nearby elements converge uniformly on
  compact subsets of the resolvent set.
* `TauCeti.continuousAt_rieszIdempotent_spectrumBallClopens`: continuity of the Riesz idempotent
  of the part of the spectrum inside a fixed circle.
* `TauCeti.eventually_nonempty_continuousLinearEquiv_range_rieszIdempotent_spectrumBallClopens`
  and `TauCeti.eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq`: for operators,
  the ranges of these idempotents are isomorphic for all nearby operators.
* `IsCompactOperator.eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq`: around an
  isolated nonzero eigenvalue `μ` of a compact operator, the spectral projections of all nearby
  operators have rank equal to the algebraic multiplicity of `μ`.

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

/-- If the circle `sphere μ r` misses the spectrum, the points of the spectrum inside it form a
clopen subset of the spectrum. -/
private theorem isClopen_preimage_ball {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    IsClopen (Subtype.val ⁻¹' ball μ r : Set (spectrum ℂ a)) := by
  have hball : (Subtype.val ⁻¹' ball μ r : Set (spectrum ℂ a)) =
      Subtype.val ⁻¹' closedBall μ r := by
    ext x
    have hx : dist (x : ℂ) μ ≠ r := fun hx ↦ h.notMem_of_mem_left (mem_sphere.2 hx) x.property
    simp [le_iff_lt_or_eq, hx]
  refine ⟨?_, isOpen_ball.preimage continuous_subtypeVal⟩
  rw [hball]
  exact isClosed_closedBall.preimage continuous_subtypeVal

open Classical in
/-- The part of the spectrum of `a` inside the circle `sphere μ r`, as a clopen subset of the
spectrum. It is the set of spectral values `x` with `dist x μ < r` whenever the circle misses the
spectrum (`TauCeti.mem_spectrumBallClopens`), and `⊥` otherwise. -/
def spectrumBallClopens (a : A) (μ : ℂ) (r : ℝ) : Clopens (spectrum ℂ a) :=
  if h : Disjoint (sphere μ r) (spectrum ℂ a) then
    ⟨Subtype.val ⁻¹' ball μ r, isClopen_preimage_ball h⟩
  else ⊥

theorem mem_spectrumBallClopens {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) {x : spectrum ℂ a} :
    x ∈ spectrumBallClopens a μ r ↔ dist (x : ℂ) μ < r := by
  rw [spectrumBallClopens, dite_eq_left h, ← SetLike.mem_coe, Clopens.coe_mk, mem_preimage,
    mem_ball]

theorem spectrumBallClopens_of_not_disjoint {a : A} {μ : ℂ} {r : ℝ}
    (h : ¬Disjoint (sphere μ r) (spectrum ℂ a)) : spectrumBallClopens a μ r = ⊥ := by
  rw [spectrumBallClopens, dite_eq_right h]

end Clopens

section Circles

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- A function equal to `1` inside the circle of radius `ρ₁` and `0` outside it is holomorphic off
the closed annulus `ρ₁ ≤ |z - μ| ≤ ρ₂`. -/
private theorem differentiableOn_ite_dist_lt {μ : ℂ} {ρ₁ ρ₂ : ℝ} (h : ρ₁ ≤ ρ₂) :
    DifferentiableOn ℂ (fun z ↦ if dist z μ < ρ₁ then (1 : ℂ) else 0)
      (ball μ ρ₁ ∪ (closedBall μ ρ₂)ᶜ) := by
  rintro z (hz | hz)
  · refine ((differentiableAt_const (1 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [mem_ball.1 hw]
  · refine ((differentiableAt_const (0 : ℂ)).congr_of_eventuallyEq ?_).differentiableWithinAt
    filter_upwards [isClosed_closedBall.isOpen_compl.mem_nhds hz] with w hw
    have : ¬dist w μ < ρ₁ := fun h' ↦ hw (mem_closedBall.2 (by linarith))
    simp [this]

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

/-- A circle of nonnegative radius lies in every set containing its points. -/
private theorem isIn_circleCycle {μ : ℂ} {ρ : ℝ} {Ω : Set ℂ} (hρ : 0 ≤ ρ)
    (h : ∀ z, dist z μ = ρ → z ∈ Ω) : IsIn (circleCycle μ ρ) Ω := by
  rw [isIn_iff, trace_circleCycle, abs_of_nonneg hρ]
  exact fun z hz ↦ h z (mem_sphere.1 hz)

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

/-- If the circle `sphere μ r` misses the spectrum, so does a whole annulus around it. -/
private theorem exists_forall_le_abs_dist_sub {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    ∃ δ > 0, ∀ z ∈ spectrum ℂ a, δ ≤ |dist z μ - r| := by
  have hD : IsClosed ((fun z ↦ dist z μ) '' spectrum ℂ a) :=
    ((spectrum.isCompact ℂ a).image (continuous_id.dist continuous_const)).isClosed
  have hr : r ∈ ((fun z ↦ dist z μ) '' spectrum ℂ a)ᶜ := by
    rintro ⟨z, hz, rfl⟩
    exact h.notMem_of_mem_left (mem_sphere.2 rfl) hz
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hD.isOpen_compl r hr
  refine ⟨δ, hδ, fun z hz ↦ not_lt.1 fun hlt ↦ hball ?_ ⟨z, hz, rfl⟩⟩
  rwa [mem_ball, Real.dist_eq]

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
    simp only [χ]
    split_ifs
    exacts [.one, .zero]
  have hK : ∀ (x : ℂ) (hx : x ∈ spectrum ℂ a),
      χ x = 1 ↔ (⟨x, hx⟩ : spectrum ℂ a) ∈ spectrumBallClopens a μ r := fun x hx ↦ by
    rw [mem_spectrumBallClopens h]
    simp only [χ]
    split_ifs with h'
    · simpa only [true_iff] using (hσ x hx).resolve_right fun h'' ↦ by linarith
    · simp only [zero_ne_one, false_iff, not_lt]
      linarith
  have hout : ∀ {ρ : ℝ}, ρ₂ < ρ → ∀ z, dist z μ = ρ → z ∈ U := fun hρ z hz ↦
    Or.inr fun h' ↦ by linarith [mem_closedBall.1 h']
  have hΓ : IsIn (circleCycle μ r + circleCycle μ R - circleCycle μ ρ₃) (U \ spectrum ℂ a) := by
    refine (IsIn.add (isIn_circleCycle hr fun z hz ↦ ?_) (isIn_circleCycle (by linarith)
      fun z hz ↦ ?_)).sub (isIn_circleCycle (by linarith) fun z hz ↦ ?_)
    rotate_left
    · exact ⟨hout (by linarith) z hz, fun hσz ↦ (hσ z hσz).elim (fun h' ↦ by linarith)
        fun h' ↦ by linarith [h'.2]⟩
    · exact ⟨hout h₃ z hz, fun hσz ↦ (hσ z hσz).elim (fun h' ↦ by linarith)
        fun h' ↦ by linarith [h'.1]⟩
    · exact ⟨Or.inl (mem_ball.2 (by linarith)), h.notMem_of_mem_left (mem_sphere.2 hz)⟩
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
  rw [rieszIdempotent_eq_integral a _ (isOpen_ball.union isClosed_closedBall.isOpen_compl) hσU
    (differentiableOn_ite_dist_lt h₂.le) hidem hK _ hΓ hn hw,
    integral_circleCycle_add_sub (by linarith) (by linarith), circleIntegral.integral_congr hr]
  -- The cutoff is `1` on the circle of radius `r` and `0` on the other two circles.
  · intro z hz
    have : dist z μ < ρ₁ := by linarith [mem_sphere.1 hz]
    simp [this]
  all_goals
    intro z hz
    have : ¬dist z μ < ρ₁ := by linarith [mem_sphere.1 hz]
    simp [this]

/-- **The Riesz idempotent of the part of the spectrum inside a circle.** If the circle
`sphere μ r` misses the spectrum of `a`, the Riesz idempotent of the part of the spectrum inside
it is `(2πi)⁻¹ ∮_{|z - μ| = r} (z1 - a)⁻¹ dz`. -/
theorem rieszIdempotent_spectrumBallClopens {a : A} {μ : ℂ} {r : ℝ} (hr : 0 ≤ r)
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    rieszIdempotent a (spectrumBallClopens a μ r) =
      (2 * π * I)⁻¹ • ∮ z in C(μ, r), resolvent a z := by
  -- The spectrum avoids an annulus `r - δ < |z - μ| < r + δ`, in which we place the radii
  -- `ρ₁ < ρ₂ < ρ₃`, and lies in the disc of radius `R = r + δ + ‖a‖ + ‖μ‖`.
  obtain ⟨δ, hδ, hgap⟩ := exists_forall_le_abs_dist_sub h
  refine rieszIdempotent_spectrumBallClopens_of_lt (ρ₁ := r + δ / 4) (ρ₂ := r + δ / 2)
    (ρ₃ := r + 3 * δ / 4) (R := r + δ + ‖a‖ + ‖μ‖) hr (by linarith) (by linarith) (by linarith)
    (by linarith [norm_nonneg a, norm_nonneg μ]) (fun z hz ↦ ?_) h
  have hR : dist z μ < r + δ + ‖a‖ + ‖μ‖ := by
    have := mem_closedBall_zero_iff.1 (spectrum.subset_closedBall_norm a hz)
    linarith [dist_le_norm_add_norm z μ]
  rcases le_abs'.1 (hgap z hz) with h' | h'
  · exact Or.inl (by linarith)
  · exact Or.inr ⟨by linarith, hR⟩

end Algebra

section UniformConvergence

variable {𝕜 A : Type*} [NormedField 𝕜] [NormedRing A] [NormedAlgebra 𝕜 A]
  [HasSummableGeomSeries A]

/-- **Uniform convergence of resolvents.** On a compact subset `K` of the resolvent set of `a`, the
resolvents of elements near `a` are defined and converge uniformly to the resolvent of `a`. -/
theorem tendstoUniformlyOn_resolvent {a : A} {K : Set 𝕜} (hK : IsCompact K)
    (h : K ⊆ resolventSet 𝕜 a) :
    TendstoUniformlyOn (fun b : A ↦ resolvent b) (resolvent a) (𝓝 a) K := by
  set s := {b : A | K ⊆ resolventSet 𝕜 b}
  have hs : s ∈ 𝓝 a := spectrum.eventually_subset_resolventSet hK h
  have hcont : ContinuousOn (fun p : A × 𝕜 ↦ resolvent p.1 p.2) (s ×ˢ K) := by
    rintro ⟨b, z⟩ ⟨hb, hz⟩
    have hu := spectrum.mem_resolventSet_iff.1 (hb hz)
    refine ContinuousAt.continuousWithinAt ?_
    exact (NormedRing.inverse_continuousAt hu.unit).comp_of_eq (by fun_prop) hu.unit_spec.symm
  intro u hu
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod (f := fun b z ↦ resolvent b z) hcont
    (mem_of_mem_nhds hs) (symm_le_uniformity hu)
  rw [nhdsWithin_eq_nhds.2 hs] at hv
  exact Filter.mem_of_superset hv fun b hb z hz ↦ hvu b hb z hz

end UniformConvergence

section Algebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]

/-- **Continuity of Riesz idempotents.** If the circle `sphere μ r` misses the spectrum of `a`, the
Riesz idempotent of the part of the spectrum inside the circle depends continuously on the
element, at `a`. -/
theorem continuousAt_rieszIdempotent_spectrumBallClopens {a : A} {μ : ℂ} {r : ℝ}
    (h : Disjoint (sphere μ r) (spectrum ℂ a)) :
    ContinuousAt (fun b ↦ rieszIdempotent b (spectrumBallClopens b μ r)) a := by
  rcases lt_or_ge r 0 with hr | hr
  · -- For a negative radius the disc is empty, and so is the part of every spectrum inside it.
    have hbot : ∀ b : A, spectrumBallClopens b μ r = ⊥ := fun b ↦ by
      have hd : Disjoint (sphere μ r) (spectrum ℂ b) := by
        rw [sphere_eq_empty_of_neg hr]
        exact Set.empty_disjoint _
      refine Clopens.ext ?_
      rw [Clopens.coe_bot]
      refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
      have := (mem_spectrumBallClopens hd).1 hx
      linarith [dist_nonneg (x := (x : ℂ)) (y := μ)]
    simp_rw [hbot, rieszIdempotent_bot]
    exact continuousAt_const
  have hsub : sphere μ r ⊆ resolventSet ℂ a := fun z hz ↦
    spectrum.notMem_iff.1 (h.notMem_of_mem_left hz)
  have hev : ∀ᶠ b in 𝓝 a, Disjoint (sphere μ r) (spectrum ℂ b) :=
    spectrum.eventually_disjoint_of_isClosed isClosed_sphere h
  have hint : Tendsto (fun b ↦ (2 * π * I)⁻¹ • ∮ z in C(μ, r), resolvent b z) (𝓝 a)
      (𝓝 ((2 * π * I)⁻¹ • ∮ z in C(μ, r), resolvent a z)) := by
    refine Tendsto.const_smul ?_ _
    refine (tendstoUniformlyOn_resolvent (isCompact_sphere μ r) hsub
      ).tendsto_circleIntegral_of_continuousOn hr ?_
    filter_upwards [hev] with b hb
    exact (spectrum.differentiableOn_resolvent b).continuousOn.mono fun z hz ↦
      spectrum.notMem_iff.1 (hb.notMem_of_mem_left hz)
  rw [ContinuousAt, rieszIdempotent_spectrumBallClopens hr h]
  refine hint.congr' ?_
  filter_upwards [hev] with b hb
  exact (rieszIdempotent_spectrumBallClopens hr hb).symm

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

open TauCeti

namespace IsCompactOperator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- **Conservation of the rank of the spectral projection.** Let `μ ≠ 0` be the only point of the
spectrum of a compact operator `T` in the closed disc `closedBall μ r`. For every operator `S` near
`T` in norm, the range of the Riesz idempotent of the part of the spectrum of `S` in the open disc
`ball μ r` has the dimension of the algebraic eigenspace `maxGenEigenspace T μ`. -/
theorem eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq {T : E →L[ℂ] E}
    (hT : IsCompactOperator T) {μ : ℂ} (hμ : μ ≠ 0) {r : ℝ} (hr : 0 < r)
    (hiso : spectrum ℂ T ∩ closedBall μ r = {μ}) :
    ∀ᶠ S in 𝓝 T, Module.finrank ℂ (rieszIdempotent S (spectrumBallClopens S μ r)).range =
      Module.finrank ℂ (Module.End.maxGenEigenspace (T : E →ₗ[ℂ] E) μ) := by
  have hball : ∀ z ∈ spectrum ℂ T, dist z μ ≤ r → z = μ := fun z hz hzr ↦ by
    have : z ∈ spectrum ℂ T ∩ closedBall μ r := ⟨hz, mem_closedBall.2 hzr⟩
    rwa [hiso, mem_singleton_iff] at this
  have h : Disjoint (sphere μ r) (spectrum ℂ T) := Set.disjoint_left.2 fun z hz hσ ↦ by
    have hz' := mem_sphere.1 hz
    rw [hball z hσ hz'.le, dist_self] at hz'
    exact hr.ne hz'
  have hK : ∀ x : spectrum ℂ T, x ∈ spectrumBallClopens T μ r ↔ (x : ℂ) = μ := fun x ↦ by
    rw [mem_spectrumBallClopens h]
    exact ⟨fun hx ↦ hball x x.property hx.le, fun hx ↦ by rwa [hx, dist_self]⟩
  rw [← hT.range_rieszIdempotent_eq_maxGenEigenspace hμ hK]
  exact TauCeti.eventually_finrank_range_rieszIdempotent_spectrumBallClopens_eq h

end IsCompactOperator

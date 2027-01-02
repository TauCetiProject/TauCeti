/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Sobolev.QuasilinearSection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Sobolev.QuasilinearSection.Smooth
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Linfty.Superposition

/-!
# Small solutions of a quasilinear first-order equation as the zeros of a section

Let `X` be a space of `Lᵖ(μ)` jets `x = (ξ, ξ_s, ξ_t)` on the plane whose values `ξ` have bounded
continuous representatives `e x`, as in `TauCeti.Analysis.Sobolev.QuasilinearSection`. This file
considers the equation

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) = 0`, with `G(z, 0) = 0`,

near the solution `ξ = 0`, when the coefficients are given only for values of `ξ` in a ball
`B(0, r)`, as happens when the unknown is a map into a manifold read in a chart along a reference
map.

* `TauCeti.exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq`: for coefficients uniformly `C^n` on
  the ball, with `n ≥ 1`, there is a map `S : X → Lᵖ`, strictly differentiable and of class `C^n`
  at `0`, which is the left-hand side of the equation, with its linearization as derivative, on the
  `x` with small values.
* `TauCeti.exists_hasStrictFDerivAt_forall_eq_zero_iff_ae`: for uniformly `C¹` coefficients, the
  small solutions are the zeros of a map `X → Lᵖ` which is strictly differentiable at `0`, with the
  linearization `D h = h_s + A(z, 0) h_t + ∂_y G(z, 0) h` as its derivative.

**Proof.** Composing the coefficients with a cutoff in the fibre
(`TauCeti.IsUniformlyC1On.comp_right`) makes them defined and uniformly `C¹` for all values, without
changing them near `ξ = 0`. The sections of `TauCeti.Analysis.Sobolev.QuasilinearSection` are then
strictly differentiable. Their derivatives are built from the superposition operators of `A`,
`∂_y A` and `∂_y G` with values in `L^∞`, which are `C^(n-1)` near `ξ = 0`
(`MeasureTheory.Lp.contDiffOn_superpositionTop`), so the sections are `C^n` at `ξ = 0`
(`TauCeti.contDiffAt_quasilinearLinearization`).
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open BoundedContinuousFunction (coeFn_toLpTop toLpTop)
open scoped BoundedContinuousFunction ENNReal NNReal

namespace TauCeti

section Coefficients

variable {X V Y : Type*} [TopologicalSpace X] [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A family uniformly `C¹` on `B(0, r)`, composed with a cutoff in the fibre and extended by zero
to the parameters outside `U`, together with its fibre derivative: the bounds needed for the
quasilinear section hold everywhere, and nothing changes on the ball `B(0, δ)` where the cutoff is
the identity. -/
private theorem IsUniformlyC1On.exists_forall_eq_of_mem_ball {U : Set X} {r δ : ℝ}
    {H : X → V → Y} (h : IsUniformlyC1On U (ball 0 r) H) {κ : V → V} (hκ : ContDiff ℝ 1 κ)
    (hκc : HasCompactSupport κ) (hκr : ∀ y, κ y ∈ ball 0 r) (hκδ : ∀ y ∈ ball 0 δ, κ y = y) :
    ∃ (G : X → V → Y) (G' : X → V → V →L[ℝ] Y),
      (∀ z ∈ U, ∀ y ∈ ball 0 δ, G z y = H z y ∧ G' z y = fderiv ℝ (H z) y) ∧
      ContinuousOn (uncurry G) (U ×ˢ univ) ∧ ContinuousOn (uncurry G') (U ×ˢ univ) ∧
      (∀ z y, HasFDerivAt (G z) (G' z y) y) ∧ (∃ K : ℝ≥0, ∀ z y, ‖G' z y‖ ≤ K) ∧
      UniformEquicontinuous G' ∧
      ∀ C, 0 ≤ C → (∀ z ∈ U, ∀ y ∈ ball 0 r, ‖H z y‖ ≤ C) → ∀ z y, ‖G z y‖ ≤ C := by
  classical
  have hc := h.comp_right hκ hκc hκr
  set G : X → V → Y := U.indicator fun z y ↦ H z (κ y)
  have hG {z : X} (hz : z ∈ U) : G z = fun y ↦ H z (κ y) := indicator_of_mem hz _
  have hG0 {z : X} (hz : z ∉ U) : G z = 0 := indicator_of_notMem hz _
  have hGc : IsUniformlyC1On U univ G := hc.congr isOpen_univ fun z hz y _ ↦ congrFun (hG hz) y
  obtain ⟨hd, hK, hu⟩ :=
    hGc.forall_hasFDerivAt_and_exists_norm_fderiv_le_and_uniformEquicontinuous fun z ↦ hG0
  refine ⟨G, fun z ↦ fderiv ℝ (G z), fun z hz y hy ↦ ?_, hGc.continuousOn, hGc.continuousOn_fderiv,
    hd, hK, hu, fun C hC hHC z y ↦ ?_⟩
  · have hev : (fun y ↦ H z (κ y)) =ᶠ[𝓝 y] H z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      rw [hκδ y' hy']
    simp [hG hz, hκδ y hy, hev.fderiv_eq]
  · by_cases hz : z ∈ U
    · simpa [hG hz] using hHC z hz _ (hκr y)
    · simpa [hG0 hz] using hC

end Coefficients

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {r C : ℝ} {m n : ℕ}

/-- **The linearization is a `C^m` function of the solution.** Let `A` and `G` be uniformly
`C^(m+1)` on the ball `B(0, δ)`, and let `A₁`, `A₁'` and `G₁'` be globally defined coefficients that
agree there with `A`, `∂_y A` and `∂_y G`. Then the linearization of the quasilinear section, with
these coefficients, is `C^m` at `0`.

The coefficients along `x` near `0` are superposition operators with values in `L^∞`, which are
`C^m` by `MeasureTheory.Lp.contDiffOn_superpositionTop`. -/
private theorem contDiffAt_linearization (hU : ∀ᵐ z ∂μ, z ∈ U) {δ : ℝ} (hδ : 0 < δ)
    (hA : IsUniformlyContDiffOn (m + 1) U (ball 0 δ) A) (hG : IsUniformlyContDiffOn (m + 1) U
      (ball 0 δ) G) {A₁ : ℝ × ℝ → V → V →L[ℝ] V} {A₁' : ℝ × ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G₁' : ℝ × ℝ → V → V →L[ℝ] V} (hA₁c : ContinuousOn (uncurry A₁) (U ×ˢ univ))
    (hA₁'c : ContinuousOn (uncurry A₁') (U ×ˢ univ))
    (hG₁'c : ContinuousOn (uncurry G₁') (U ×ˢ univ)) {K L : ℝ≥0} (hAC : ∀ z y, ‖A₁ z y‖ ≤ C)
    (hA'K : ∀ z y, ‖A₁' z y‖ ≤ K) (hG'K : ∀ z y, ‖G₁' z y‖ ≤ L)
    (hA₁ : ∀ z ∈ U, ∀ y ∈ ball 0 δ, A₁ z y = A z y ∧ A₁' z y = fderiv ℝ (A z) y)
    (hG₁ : ∀ z ∈ U, ∀ y ∈ ball 0 δ, G₁' z y = fderiv ℝ (G z) y) :
    ContDiffAt ℝ m (quasilinearLinearization e A₁ A₁' G₁' 0 0) 0 := by
  obtain ⟨hA₂, hA'⟩ := isUniformlyContDiffOn_succ_iff.1 hA
  obtain ⟨hG₂, hG'⟩ := isUniformlyContDiffOn_succ_iff.1 hG
  have hAC' : ∀ z ∈ U, ∀ y ∈ ball 0 δ, ‖A z y‖ ≤ C := fun z hz y hy ↦ (hA₁ z hz y hy).1 ▸ hAC z y
  have hA'K' : ∀ z ∈ U, ∀ y ∈ ball 0 δ, ‖fderiv ℝ (A z) y‖ ≤ K := fun z hz y hy ↦
    (hA₁ z hz y hy).2 ▸ hA'K z y
  have hG'K' : ∀ z ∈ U, ∀ y ∈ ball 0 δ, ‖fderiv ℝ (G z) y‖ ≤ L := fun z hz y hy ↦
    hG₁ z hz y hy ▸ hG'K z y
  -- The coefficients along `x`, as `C^m` functions of `x` with values in `L^∞`.
  have h0 : (MemLp.zero : MemLp (0 : ℝ × ℝ → V) ∞ μ).toLp 0 + toLpTop μ ℝ (e 0) ∈ ball 0 δ := by
    simpa using hδ
  obtain ⟨hΨA, hΨAe⟩ := Lp.contDiffAt_superpositionTop_add_toLpTop e .zero hU hA₂.continuousOn hAC'
    (hA₂.uniformEquicontinuousOn (convex_ball 0 δ)) (hA.of_le m.le_succ) h0
  obtain ⟨hΨA', hΨA'e⟩ := Lp.contDiffAt_superpositionTop_add_toLpTop e .zero hU
    hA₂.continuousOn_fderiv hA'K' hA₂.uniformEquicontinuousOn_fderiv hA' h0
  obtain ⟨hΨG', hΨG'e⟩ := Lp.contDiffAt_superpositionTop_add_toLpTop e .zero hU
    hG₂.continuousOn_fderiv hG'K' hG₂.uniformEquicontinuousOn_fderiv hG' h0
  set ΨA' := fun x ↦ Lp.superpositionTop (fun z ↦ fderiv ℝ (A z))
    ((MemLp.zero : MemLp (0 : ℝ × ℝ → V) ∞ μ).toLp 0 + toLpTop μ ℝ (e x))
  change ∀ᶠ x in 𝓝 0, ΨA' x =ᵐ[μ] _ at hΨA'e
  have hv : ∀ᶠ x in 𝓝 (0 : X), ∀ z, e x z ∈ ball 0 δ := by
    filter_upwards [e.continuous.continuousAt.preimage_mem_nhds
      (by simpa using ball_mem_nhds _ hδ : ball 0 δ ∈ 𝓝 (e 0))] with x hx z
    exact mem_ball_zero_iff.2 (((e x).norm_coe_le_norm z).trans_lt (mem_ball_zero_iff.1 hx))
  have hM : ContDiff ℝ m (Lp.operatorMultiplication (𝕜 := ℝ) (E := V) (F := V →L[ℝ] V) (μ := μ)
      ∞) := ContinuousLinearMap.contDiff _
  refine contDiffAt_quasilinearLinearization (b := 0) (ΨB := 0)
    (ΨA' := fun x ↦ Lp.operatorMultiplication ∞ (ΨA' x) ∘L toLpTop μ ℝ ∘L e) hU hA₁c hA₁'c hG₁'c
    aestronglyMeasurable_zero aestronglyMeasurable_zero (B := 0) (by simp) hAC hA'K hG'K
    ?_ ?_ ?_ ?_ hΨA contDiffAt_const hΨG' ((hM.contDiffAt.comp 0 hΨA').clm_comp contDiffAt_const)
  · filter_upwards [hv, hΨAe] with x hx h
    filter_upwards [hU, h] with z hz h
    exact h.trans (by simp [(hA₁ z hz _ (hx z)).1])
  · refine .of_forall fun x ↦ ?_
    filter_upwards [Lp.coeFn_zero (V →L[ℝ] V) ∞ μ] with z hz
    simpa using hz
  · filter_upwards [hv, hΨG'e] with x hx h
    filter_upwards [hU, h] with z hz h
    exact h.trans (by simp [hG₁ z hz _ (hx z)])
  · filter_upwards [hv, hΨA'e] with x hx h k
    filter_upwards [hU, h, Lp.operatorMultiplication_ae (ΨA' x) (toLpTop μ ℝ (e k)),
      coeFn_toLpTop (𝕜 := ℝ) μ (e k)] with z hz h h₁ h₂
    simp [h₁, h₂, h, (hA₁ z hz _ (hx z)).2]

/-- The quasilinear section of coefficients uniformly `C^n` on a ball in the fibre, for a given
cutoff `κ`: a strictly differentiable map `S`, of class `C^n` at `0`, with `S 0 = 0` which, on the
`x` with values in the ball `B(0, δ)` where the cutoff is the identity, is
`ξ_s + A(z, ξ) ξ_t + G(z, ξ) - G(z, 0)`, and whose derivative there is the linearization of this
expression. -/
private theorem exists_section_of_cutoff
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hn : n ≠ 0) (hA : IsUniformlyContDiffOn n U (ball 0 r) A)
    (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyContDiffOn n U (ball 0 r) G) {κ : V → V}
    {δ : ℝ} (hκ : ContDiff ℝ 1 κ) (hκc : HasCompactSupport κ) (hκr : ∀ y, κ y ∈ ball 0 r)
    (hκδ : ∀ y ∈ ball 0 δ, κ y = y) (hδ : 0 < δ) :
    ∃ (S : X → Lp V p μ) (S' : X → X →L[ℝ] Lp V p μ), (∀ x, HasStrictFDerivAt S (S' x) x) ∧
      ContDiffAt ℝ n S 0 ∧ S 0 = 0 ∧ ∀ x, (∀ z, ‖e x z‖ < δ) →
        (S x =ᵐ[μ] fun z ↦ ((x : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + (G z (e x z) - G z 0)) ∧
        ∀ h, S' x h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((h : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (A z) (e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (G z) (e x z) (e h z) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  have hAs := hA.isUniformlyC1On hn
  obtain ⟨C', hAC'⟩ := hAs.exists_norm_le hAC
  obtain ⟨A₁, A₁', hA₁, hA₁c, hA₁'c, hA₁d, ⟨KA, hKA⟩, hA₁u, hA₁C⟩ :=
    hAs.exists_forall_eq_of_mem_ball hκ hκc hκr hκδ
  have hA₁C := hA₁C (max C' 0) (le_max_right _ _)
    fun z hz y hy ↦ (hAC' z hz y hy).trans (le_max_left _ _)
  obtain ⟨G₁, G₁', hG₁, hG₁c, hG₁'c, hG₁d, ⟨KG, hKG⟩, hG₁u, -⟩ :=
    (hG.isUniformlyC1On hn).exists_forall_eq_of_mem_ball hκ hκc hκr hκδ
  have hz : AEStronglyMeasurable (0 : ℝ × ℝ → V) μ := aestronglyMeasurable_zero
  have hB (z : ℝ × ℝ) : ‖(0 : ℝ × ℝ → V) z‖ ≤ 0 := by simp
  have hS := hasStrictFDerivAt_quasilinearSection he hU hA₁c hG₁c hA₁'c hG₁'c hz hz hB hA₁C hA₁d hKA
    hA₁u hG₁d hKG hG₁u
  have hδr : ball (0 : V) δ ⊆ ball 0 r := fun y hy ↦ hκδ y hy ▸ hκr y
  refine ⟨quasilinearSection e A₁ G₁ 0 0, quasilinearLinearization e A₁ A₁' G₁' 0 0, hS,
    contDiffAt_succ_iff_hasFDerivAt.2 ⟨_, ⟨univ, univ_mem, fun x _ ↦ (hS x).hasFDerivAt⟩,
      contDiffAt_linearization hU hδ (hA.mono hδr) (hG.mono hδr) hA₁c hA₁'c hG₁'c hA₁C hKA hKG hA₁
        fun z hz y hy ↦ (hG₁ z hz y hy).2⟩, quasilinearSection_zero, fun x hx ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · filter_upwards [hU, quasilinearSection_apply_ae he hU hA₁c hG₁c hz hz hB hA₁C
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hA₁d z) (hKA z))
      (fun z ↦ lipschitzWith_of_norm_hasFDerivAt_le (hG₁d z) (hKG z)) x] with z hzU h
    have hxz := mem_ball_zero_iff.2 (hx z)
    simpa [(hA₁ z hzU _ hxz).1, (hG₁ z hzU _ hxz).1, (hG₁ z hzU _ (mem_ball_self hδ)).1] using h
  · filter_upwards [hU, he h, quasilinearLinearization_apply_ae hU hA₁c hA₁'c hG₁'c hz hz hB hA₁C
      hKA hKG x h] with z hzU hh h
    have hxz := mem_ball_zero_iff.2 (hx z)
    rw [h, hh]
    simp only [Pi.zero_apply, zero_add, map_zero, add_zero, (hA₁ z hzU _ hxz).1,
      (hA₁ z hzU _ hxz).2, (hG₁ z hzU _ hxz).2]
    abel

/-- **The quasilinear section of coefficients given on a ball.** Let the coefficients `A` and `G` be
uniformly `C^n` on the ball `B(0, r)` in the fibre for `z ∈ U`, with `n ≥ 1` and `A(z, 0)` bounded.
There is a map `S : X → Lᵖ`, strictly differentiable at every point with derivative `S'`, of class
`C^n` at `0`, with `S 0 = 0`, which, on the `x` with values in a smaller ball `B(0, δ)`, is
`ξ_s + A(z, ξ) ξ_t + G(z, ξ) - G(z, 0)`, and whose derivative there is the linearization of this
expression. In particular its derivative at `0` is the operator
`D h = h_s + A(z, 0) h_t + ∂_y G(z, 0) h`. -/
theorem exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq [FiniteDimensional ℝ V]
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hr : 0 < r) (hn : n ≠ 0) (hA : IsUniformlyContDiffOn n U (ball 0 r) A)
    (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C) (hG : IsUniformlyContDiffOn n U (ball 0 r) G) :
    ∃ (S : X → Lp V p μ) (S' : X → X →L[ℝ] Lp V p μ), (∀ x, HasStrictFDerivAt S (S' x) x) ∧
      ContDiffAt ℝ n S 0 ∧ S 0 = 0 ∧
      (∀ D : X →L[ℝ] Lp V p μ, (∀ h : X, D h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
        A z 0 ((h : Lp (V × V × V) p μ) z).2.2 +
          fderiv ℝ (G z) 0 ((h : Lp (V × V × V) p μ) z).1) → S' 0 = D) ∧
      ∃ δ > 0, δ ≤ r ∧ ∀ x, (∀ z, ‖e x z‖ < δ) →
        (S x =ᵐ[μ] fun z ↦ ((x : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + (G z (e x z) - G z 0)) ∧
        ∀ h, S' x h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((h : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (A z) (e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (G z) (e x z) (e h z) := by
  -- Cut the coefficients off in the fibre, keeping them on a small ball `ball 0 δ`.
  obtain ⟨κ, hκ, hκ1, hκr, hκs⟩ := exists_contDiff_eventuallyEq_id_forall_mem_ball (E := V) hr
  have hκc : HasCompactSupport κ := (isCompact_closedBall 0 r).of_isClosed_subset
    (isClosed_tsupport κ) hκs
  obtain ⟨δ, hδ, hκδ⟩ := Metric.eventually_nhds_iff_ball.1 hκ1
  obtain ⟨S, S', hS, hSn, hS0, hSx⟩ := exists_section_of_cutoff he hU hn hA hAC hG
    (hκ.of_le (m := 1) (by simp)) hκc hκr hκδ hδ
  refine ⟨S, S', hS, hSn, hS0, fun D hD ↦ ContinuousLinearMap.ext fun h ↦ Lp.ext ?_, min δ r,
    lt_min hδ hr, min_le_right _ _, fun x hx ↦ hSx x fun z ↦ (hx z).trans_le (min_le_left _ _)⟩
  filter_upwards [hD h, (hSx 0 (by simpa using hδ)).2 h, he h, Lp.coeFn_zero (V × V × V) p μ]
    with z h₁ h₂ h₃ h₄
  rw [Submodule.coe_zero, h₄] at h₂
  simp [h₁, h₂, h₃]

/-- **Small solutions of a quasilinear first-order equation are the zeros of a section.** Let the
coefficients `A` and `G` be uniformly `C¹` on the ball `B(0, r)` for `z ∈ U`, with `A(z, 0)` bounded
and `G(z, 0) = 0`, and let `D h = h_s + A(z, 0) h_t + ∂_y G(z, 0) h` be the linearization at `0` of
the equation `ξ_s + A(z, ξ) ξ_t + G(z, ξ) = 0`. There are a map `S : X → Lᵖ` with `S 0 = 0`,
strictly differentiable at `0` with derivative `D`, and `0 < δ ≤ r` such that the `x ∈ X` with
values in `B(0, δ)` solve the equation almost everywhere exactly when `S x = 0`. -/
theorem exists_hasStrictFDerivAt_forall_eq_zero_iff_ae [FiniteDimensional ℝ V]
    {D : X →L[ℝ] Lp V p μ}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hr : 0 < r) (hA : IsUniformlyC1On U (ball 0 r) A) (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyC1On U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hD : ∀ h : X, D h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
      A z 0 ((h : Lp (V × V × V) p μ) z).2.2 + fderiv ℝ (G z) 0 ((h : Lp (V × V × V) p μ) z).1) :
    ∃ S : X → Lp V p μ, S 0 = 0 ∧ HasStrictFDerivAt S D 0 ∧ ∃ δ > 0, δ ≤ r ∧
      ∀ x, (∀ z, ‖e x z‖ < δ) → (S x = 0 ↔ ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).2.1 +
        A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + G z (e x z) = 0) := by
  obtain ⟨S, S', hS, -, hS0, hSD, δ, hδ, hδr, hSx⟩ :=
    exists_hasStrictFDerivAt_contDiffAt_forall_ae_eq he hU hr one_ne_zero
    (isUniformlyContDiffOn_one_iff.2 hA) hAC (isUniformlyContDiffOn_one_iff.2 hG)
  refine ⟨S, hS0, hSD D hD ▸ hS 0, δ, hδ, hδr, fun x hx ↦ ?_⟩
  rw [Lp.eq_zero_iff_ae_eq_zero]
  refine eventually_congr ?_
  filter_upwards [(hSx x hx).1, hU] with z h hzU
  rw [h, hG0 z hzU, sub_zero, Pi.zero_apply]

end TauCeti

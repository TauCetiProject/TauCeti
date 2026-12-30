/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Calculus.ContDiff.UniformFamily
public import TauCeti.Analysis.Fredholm.Basic
public import TauCeti.Analysis.Sobolev.QuasilinearSection
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import TauCeti.Analysis.Calculus.BumpFunction.Basic
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Fredholm.LevelSet.Parametric
import TauCeti.Analysis.Sobolev.QuasilinearSection.Smooth
import TauCeti.MeasureTheory.Function.Lp.Basic
import TauCeti.MeasureTheory.Function.Lp.BoundedContinuous
import TauCeti.MeasureTheory.Function.Lp.Linfty.Superposition
import TauCeti.Topology.UniformSpace.Equicontinuity

/-!
# Local parametric transversality for quasilinear first-order equations

Let `X` be a space of `Lᵖ(μ)` jets `x = (ξ, ξ_s, ξ_t)` on the plane whose values `ξ` have bounded
continuous representatives `e x`, as in `TauCeti.Analysis.Sobolev.QuasilinearSection`. This file
considers the equations

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) + ∑ cᵢ gᵢ(z, ξ) = 0`, with `G(z, 0) = 0`,

depending on finitely many real parameters `cᵢ`, near the solution `ξ = 0`, `c = 0`. The
coefficients are given only for values of `ξ` in a ball `B(0, r)`, as happens when the unknown is a
map into a manifold read in a chart along a reference map.

`TauCeti.exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq` says the following. Let
the coefficients and the `gᵢ` be uniformly `C^n` in the fibre, with `A(z, 0)` bounded, let the
linearization `D` at `ξ = 0`, `c = 0` be Fredholm of index less than `n`, where `n ≥ 1`, and let the
functions `gᵢ(z, 0)` span its cokernel. Then for `c` outside a nowhere dense set, every solution
`(ξ, c)` near `(0, 0)` is *regular*: the linearized equation at `ξ` can be solved for every
right-hand side in `Lᵖ`. The equation and its linearization are stated almost everywhere, in terms
of the coefficients themselves.

**Proof.** Composing the coefficients with a cutoff in the fibre
(`TauCeti.IsUniformlyC1On.comp_right`) makes them defined and uniformly `C¹` for all values, without
changing them near `ξ = 0`. The sections of `TauCeti.Analysis.Sobolev.QuasilinearSection` are then
strictly differentiable. Their derivatives are built from the superposition operators of `A`,
`∂_y A` and `∂_y G` with values in `L^∞`, which are `C^(n-1)` near `ξ = 0`
(`MeasureTheory.Lp.contDiffOn_superpositionTop`), so the sections are `C^n` at `ξ = 0`
(`TauCeti.contDiffAt_quasilinearLinearization`). This is the regularity that the local form of the
Sard-Smale theorem (`TauCeti.exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_add_sum_smul`)
needs for index less than `n`; for index at most `0`, `C¹` is enough.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.2 and Appendix A.5 (the Sard-Smale theorem).
* S. Smale, *An infinite dimensional version of Sard's theorem*, Amer. J. Math. 87 (1965), 861–866.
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
  obtain ⟨K, hK⟩ := hc.exists_norm_fderiv_le
  refine ⟨U.indicator fun z y ↦ H z (κ y), U.indicator fun z ↦ fderiv ℝ (fun y ↦ H z (κ y)),
    fun z hz y hy ↦ ?_,
    hc.continuousOn.congr fun q hq ↦ by simp [uncurry, hq.1],
    hc.continuousOn_fderiv.congr fun q hq ↦ by simp [uncurry, hq.1], fun z y ↦ ?_,
    ⟨K, fun z y ↦ ?_⟩,
    ((uniformEquicontinuousOn_univ _).1 hc.uniformEquicontinuousOn_fderiv).indicator,
    fun C hC hHC z y ↦ ?_⟩
  · have hev : (fun y ↦ H z (κ y)) =ᶠ[𝓝 y] H z := by
      filter_upwards [isOpen_ball.mem_nhds hy] with y' hy'
      rw [hκδ y' hy']
    simp [hz, hκδ y hy, hev.fderiv_eq]
  · by_cases hz : z ∈ U
    · simpa [hz] using (hc.differentiableAt z hz y (mem_univ y)).hasFDerivAt
    · simpa [hz] using hasFDerivAt_zero (𝕜 := ℝ) (F := Y) y
  · by_cases hz : z ∈ U
    · simpa [hz] using hK z hz y (mem_univ y)
    · simp [hz]
  · by_cases hz : z ∈ U
    · simpa [hz] using hHC z hz _ (hκr y)
    · simpa [hz] using hC

end Coefficients

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {μ : Measure (ℝ × ℝ)} {X : Submodule ℝ (Lp (V × V × V) p μ)} {e : X →L[ℝ] (ℝ × ℝ →ᵇ V)}
  {U : Set (ℝ × ℝ)} {A : ℝ × ℝ → V → V →L[ℝ] V} {G : ℝ × ℝ → V → V} {r C : ℝ} {m n : ℕ}

/-- A family `H` uniformly `C^m` on the ball `B(0, δ)`, read along the values `e x` of `x ∈ X`, is a
`C^m` function of `x` near `0`, with values in `L^∞`. -/
private theorem exists_contDiffAt_superposition {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] (e : X →L[ℝ] (ℝ × ℝ →ᵇ V)) (hU : ∀ᵐ z ∂μ, z ∈ U) {δ : ℝ} (hδ : 0 < δ)
    {H : ℝ × ℝ → V → W} (hc : ContinuousOn (uncurry H) (U ×ˢ ball 0 δ))
    (hC : ∀ z ∈ U, ∀ y ∈ ball 0 δ, ‖H z y‖ ≤ C)
    (hu : UniformEquicontinuousOn (fun z : U ↦ H z) (ball 0 δ))
    (hH : IsUniformlyContDiffOn m U (ball 0 δ) H) :
    ∃ Ψ : X → Lp W ∞ μ, ContDiffAt ℝ m Ψ 0 ∧ ∀ᶠ x in 𝓝 0, Ψ x =ᵐ[μ] fun z ↦ H z (e x z) := by
  let E : X →L[ℝ] Lp V ∞ μ := toLpTop μ ℝ ∘L e
  have hE0 : ball 0 δ ∈ 𝓝 (E 0) := by simpa using ball_mem_nhds _ hδ
  refine ⟨fun x ↦ Lp.superpositionTop H (E x),
    ((Lp.contDiffOn_superpositionTop hU hc hu hH).contDiffAt hE0).comp 0
      E.contDiff.contDiffAt, ?_⟩
  filter_upwards [E.continuous.continuousAt.preimage_mem_nhds hE0] with x hx
  filter_upwards [Lp.coeFn_superpositionTop (Lp.memLp_top_superposition hU hc hC hx),
    coeFn_toLpTop (𝕜 := ℝ) μ (e x)] with z h₁ h₂
  rw [h₁]
  simp only [E, ContinuousLinearMap.comp_apply, h₂]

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
  obtain ⟨ΨA, hΨA, hΨAe⟩ := exists_contDiffAt_superposition e hU hδ hA₂.continuousOn hAC'
    (hA₂.uniformEquicontinuousOn (convex_ball 0 δ)) (hA.of_le m.le_succ)
  obtain ⟨ΨA', hΨA', hΨA'e⟩ := exists_contDiffAt_superposition e hU hδ hA₂.continuousOn_fderiv hA'K'
    hA₂.uniformEquicontinuousOn_fderiv hA'
  obtain ⟨ΨG', hΨG', hΨG'e⟩ := exists_contDiffAt_superposition e hU hδ hG₂.continuousOn_fderiv hG'K'
    hG₂.uniformEquicontinuousOn_fderiv hG'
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
    simp [h, (hA₁ z hz _ (hx z)).1]
  · refine .of_forall fun x ↦ ?_
    filter_upwards [Lp.coeFn_zero (V →L[ℝ] V) ∞ μ] with z hz
    simpa using hz
  · filter_upwards [hv, hΨG'e] with x hx h
    filter_upwards [hU, h] with z hz h
    simp [h, hG₁ z hz _ (hx z)]
  · filter_upwards [hv, hΨA'e] with x hx h k
    filter_upwards [hU, h, Lp.operatorMultiplication_ae (ΨA' x) (toLpTop μ ℝ (e k)),
      coeFn_toLpTop (𝕜 := ℝ) μ (e k)] with z hz h h₁ h₂
    simp [h₁, h₂, h, (hA₁ z hz _ (hx z)).2]

/-- The quasilinear section of coefficients uniformly `C^n` on a ball in the fibre: a strictly
differentiable map `S`, of class `C^n` at `0`, with `S 0 = 0` which, on the `x` with values in the
ball `B(0, δ)` where the cutoff is the identity, is `ξ_s + A(z, ξ) ξ_t + G(z, ξ) - G(z, 0)`, and
whose derivative there is the linearization of this expression. -/
private theorem exists_section (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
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

/-- The superposition section of a variation `g` uniformly `C^n` on a ball in the fibre: a strictly
differentiable map `N`, of class `C^n` at `0`, with `N 0 = d`, the class of `g(z, 0)`, which on the
`x` with values in the ball `B(0, δ)` where the cutoff is the identity is `g(z, ξ)`, with derivative
`h ↦ ∂_y g(z, ξ) h`.

It is a difference of two sections of the form in `exists_section`, which cancels `ξ_s`. -/
private theorem exists_variation (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z)
    (hU : ∀ᵐ z ∂μ, z ∈ U) (hn : n ≠ 0) {g : ℝ × ℝ → V → V}
    (hg : IsUniformlyContDiffOn n U (ball 0 r) g)
    {d : Lp V p μ} (hd : d =ᵐ[μ] fun z ↦ g z 0) {κ : V → V} {δ : ℝ} (hκ : ContDiff ℝ 1 κ)
    (hκc : HasCompactSupport κ) (hκr : ∀ y, κ y ∈ ball 0 r) (hκδ : ∀ y ∈ ball 0 δ, κ y = y)
    (hδ : 0 < δ) :
    ∃ (N : X → Lp V p μ) (N' : X → X →L[ℝ] Lp V p μ), (∀ x, HasStrictFDerivAt N (N' x) x) ∧
      ContDiffAt ℝ n N 0 ∧ N 0 = d ∧ ∀ x, (∀ z, ‖e x z‖ < δ) → (N x =ᵐ[μ] fun z ↦ g z (e x z)) ∧
        ∀ h, N' x h =ᵐ[μ] fun z ↦ fderiv ℝ (g z) (e x z) (e h z) := by
  have h0 := IsUniformlyContDiffOn.const (V := V) n U (ball 0 r) (0 : V →L[ℝ] V)
  obtain ⟨S₀, S₀', hS₀, hS₀n, hS₀0, hS₀x⟩ := exists_section he hU hn h0 (C := 0) (by simp)
    (.const n U (ball 0 r) (0 : V)) hκ hκc hκr hκδ hδ
  obtain ⟨T, T', hT, hTn, hT0, hTx⟩ := exists_section he hU hn h0 (C := 0) (by simp) hg hκ hκc hκr
    hκδ hδ
  refine ⟨fun x ↦ T x - S₀ x + d, fun x ↦ T' x - S₀' x, fun x ↦ ((hT x).sub (hS₀ x)).add_const _,
    (hTn.sub hS₀n).add contDiffAt_const, by simp [hT0, hS₀0], fun x hx ↦ ⟨?_, fun h ↦ ?_⟩⟩
  · filter_upwards [(hTx x hx).1, (hS₀x x hx).1, Lp.coeFn_sub (T x) (S₀ x),
      Lp.coeFn_add (T x - S₀ x) d, hd] with z h₁ h₂ h₃ h₄ h₅
    rw [h₄, Pi.add_apply, h₃, Pi.sub_apply, h₁, h₂, h₅]
    simp
  · filter_upwards [(hTx x hx).2 h, (hS₀x x hx).2 h, Lp.coeFn_sub (T' x h) (S₀' x h)]
      with z h₁ h₂ h₃
    rw [sub_apply, h₃, Pi.sub_apply, h₁, h₂]
    simp

/-- **Local parametric transversality for quasilinear first-order equations.** Let the coefficients
`A`, `G` and the variations `gᵢ` be uniformly `C^n` on the ball `B(0, r)` for `z ∈ U`, with
`A(z, 0)` bounded and `G(z, 0) = 0`, so that `ξ = 0` solves the equation with `c = 0`. Let the
linearization `D h = h_s + A(z, 0) h_t + ∂_y G(z, 0) h` be Fredholm of index less than `n`, where
`n ≥ 1`, and let its range together with the classes `dᵢ` of `gᵢ(z, 0)` span `Lᵖ`. Then there are a
neighbourhood `U'` of `(0, 0)` and a nowhere dense set `N` of parameters such that every
`(x, c) ∈ U'` takes values in `B(0, r)`, and if `x` solves

`ξ_s + A(z, ξ) ξ_t + G(z, ξ) + ∑ cᵢ gᵢ(z, ξ) = 0`

almost everywhere and `c ∉ N`, then the linearization of this equation at `x` is onto `Lᵖ`. -/
theorem exists_mem_nhds_isNowhereDense_forall_exists_ae_linearization_eq [FiniteDimensional ℝ V]
    [CompleteSpace X] {ι : Type*} [Fintype ι] {g : ι → ℝ × ℝ → V → V} {D : X →L[ℝ] Lp V p μ}
    {d : ι → Lp V p μ}
    (he : ∀ x : X, ∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).1 = e x z) (hU : ∀ᵐ z ∂μ, z ∈ U)
    (hr : 0 < r) (hA : IsUniformlyContDiffOn n U (ball 0 r) A) (hAC : ∀ z ∈ U, ‖A z 0‖ ≤ C)
    (hG : IsUniformlyContDiffOn n U (ball 0 r) G) (hG0 : ∀ z ∈ U, G z 0 = 0)
    (hg : ∀ i, IsUniformlyContDiffOn n U (ball 0 r) (g i)) (hd : ∀ i, d i =ᵐ[μ] fun z ↦ g i z 0)
    (hD : ∀ h : X, D h =ᵐ[μ] fun z ↦ ((h : Lp (V × V × V) p μ) z).2.1 +
      A z 0 ((h : Lp (V × V × V) p μ) z).2.2 + fderiv ℝ (G z) 0 ((h : Lp (V × V × V) p μ) z).1)
    (hDF : D.IsFredholm) (hind : D.index.toNat < n)
    (hspan : D.range ⊔ Submodule.span ℝ (range d) = ⊤) :
    ∃ U' ∈ 𝓝 (0 : X × (ι → ℝ)), ∃ N : Set (ι → ℝ), IsNowhereDense N ∧ ∀ x c, (x, c) ∈ U' →
      (∀ z, ‖e x z‖ < r) ∧
      ((∀ᵐ z ∂μ, ((x : Lp (V × V × V) p μ) z).2.1 +
          A z (e x z) ((x : Lp (V × V × V) p μ) z).2.2 + G z (e x z) +
            ∑ i, c i • g i z (e x z) = 0) →
        c ∉ N → ∀ φ : Lp V p μ, ∃ h : X, ∀ᵐ z ∂μ,
          ((h : Lp (V × V × V) p μ) z).2.1 + A z (e x z) ((h : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (A z) (e x z) (e h z) ((x : Lp (V × V × V) p μ) z).2.2 +
            fderiv ℝ (G z) (e x z) (e h z) + ∑ i, c i • fderiv ℝ (g i z) (e x z) (e h z) =
              φ z) := by
  -- Cut the coefficients off in the fibre, keeping them on a small ball `ball 0 δ`.
  obtain ⟨κ, hκ, hκ1, hκr, hκs⟩ := exists_contDiff_eventuallyEq_id_forall_mem_ball (E := V) hr
  have hκc : HasCompactSupport κ := (isCompact_closedBall 0 r).of_isClosed_subset
    (isClosed_tsupport κ) hκs
  obtain ⟨δ, hδ, hκδ⟩ := Metric.eventually_nhds_iff_ball.1 hκ1
  replace hκ := hκ.of_le (m := 1) (by simp)
  -- The sections of the equation and of the variations.
  have hn : n ≠ 0 := Nat.ne_zero_of_lt hind
  obtain ⟨S, S', hS, hSn, hS0, hSx⟩ := exists_section he hU hn hA hAC hG hκ hκc hκr hκδ hδ
  choose N N' hN hNn hN0 hNx using fun i ↦
    exists_variation he hU hn (hg i) (hd i) hκ hκc hκr hκδ hδ
  have hSD : S' 0 = D := by
    refine ContinuousLinearMap.ext fun h ↦ Lp.ext ?_
    filter_upwards [hD h, (hSx 0 (by simpa using hδ)).2 h, he h, Lp.coeFn_zero (V × V × V) p μ]
      with z h₁ h₂ h₃ h₄
    rw [Submodule.coe_zero, h₄] at h₂
    simp [h₁, h₂, h₃]
  have hS' (x : X) := (hS x).hasFDerivAt.fderiv
  have hN' (i : ι) (x : X) := (hN i x).hasFDerivAt.fderiv
  obtain ⟨U₁, hU₁, Z, hZ, hreg⟩ :=
    exists_mem_nhds_isNowhereDense_forall_surjective_fderiv_add_sum_smul (n := n) (x₀ := 0)
      (c₀ := 0) (y := 0) hSn hNn (by simp [hS0])
      (by simpa [hS', hSD] using hDF) (by simpa [hS', hSD, hN0] using hspan)
      (by simpa [hS', hSD] using hind)
  simp only [hS', hN'] at hreg
  have hVo : ∀ᶠ q : X × (ι → ℝ) in 𝓝 0, ‖e q.1‖ < δ :=
    ((e.continuous.comp continuous_fst).norm.tendsto' 0 0 (by simp)).eventually_lt_const hδ
  refine ⟨_, inter_mem hU₁ hVo, Z, hZ, fun x c hxc ↦ ?_⟩
  have hx (z : ℝ × ℝ) : ‖e x z‖ < δ := ((e x).norm_coe_le_norm z).trans_lt hxc.2
  refine ⟨fun z ↦ by simpa [hκδ _ (mem_ball_zero_iff.2 (hx z))] using hκr (e x z),
    fun hsol hcN φ ↦ ?_⟩
  -- A solution of the equation is a zero of the perturbed section, hence regular.
  have hzero : S x + ∑ i, c i • N i x = 0 := by
    refine Lp.eq_zero_iff_ae_eq_zero.2 ?_
    filter_upwards [Lp.coeFn_add (S x) (∑ i, c i • N i x),
      Lp.coeFn_finsetSum_smul Finset.univ c (N · x), (hSx x hx).1,
      ae_all_iff.2 fun i ↦ (hNx i x hx).1, hsol, hU] with z h₁ h₂ h₃ h₄ h₅ hzU
    simp only [h₁, Pi.add_apply, h₂, h₃, h₄, hG0 z hzU, sub_zero, Pi.zero_apply, h₅]
  obtain ⟨h, rfl⟩ := hreg x c hxc.1 hzero hcN φ
  refine ⟨h, ?_⟩
  simp only [add_apply, sum_apply, smul_apply]
  filter_upwards [Lp.coeFn_add (S' x h) (∑ i, c i • N' i x h),
    Lp.coeFn_finsetSum_smul Finset.univ c (N' · x h), (hSx x hx).2 h,
    ae_all_iff.2 fun i ↦ (hNx i x hx).2 h] with z h₁ h₂ h₃ h₄
  simp only [h₁, Pi.add_apply, h₂, h₃, h₄]

end TauCeti

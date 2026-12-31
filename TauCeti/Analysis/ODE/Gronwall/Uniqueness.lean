/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Operator.Bilinear
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.Deriv.AffineMap
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.RestrictScalars
import TauCeti.Analysis.Convex.Topology
import TauCeti.Analysis.ODE.Gronwall.Segment
import TauCeti.Topology.Algebra.Module.Matrix
import TauCeti.Topology.Connected.Basic

/-!
# Grönwall uniqueness for differential equations on convex and preconnected domains

Let `𝕜` be a nontrivially normed `ℝ`-algebra field, such as `ℝ` or `ℂ`, and `E` a normed `𝕜`-space.
Two solutions of `y' = f (t, y)`, for `t` in a set of times in `𝕜`, whose values at each time `t`
lie in a set `s t` on which `f (t, ·)` is Lipschitz, with a constant locally uniform in `t`, and
which agree at one time of their domain agree throughout the domain whenever the domain is convex
over `ℝ` (`Convex.eqOn_of_hasDerivWithinAt_of_lipschitzOnWith`) or open and preconnected
(`IsOpen.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith`). Neither completeness of `E` nor
any regularity of `f` in time is required. The convex statement is Grönwall's inequality along
segments (`TauCeti.norm_le_norm_mul_exp_of_hasFDerivWithinAt_segment`) applied to the difference of
the solutions; on an open preconnected domain, agreement at a time spreads to a ball around it and
then to the whole domain (`IsPreconnected.eqOn_const_of_eventually_eq`).

A linear differential system `v' = A(z) v` for a continuous operator family `A : 𝕜 → E →L[𝕜] E`
satisfies the Lipschitz hypothesis on the whole of `E`, which gives
`Convex.eqOn_of_hasDerivWithinAt_clm_apply` and `IsOpen.eqOn_of_hasDerivAt_clm_apply`. The latter
generalizes the real-line uniqueness theorem `Continuous.eq_of_hasDerivAt_clm_apply`.

Bundling finite matrices via `Matrix.mulVecCLM` specializes both linear results to linear matrix
differential systems `v' = M(z) *ᵥ v` with entrywise continuous coefficients
(`Convex.eqOn_of_hasDerivWithinAt_mulVec`, `IsOpen.eqOn_of_hasDerivAt_mulVec`).

The convex linear statement extends to first-order systems in several real variables: on a convex
set `s` of a real normed space `E`, two solutions of `dv_z(e) = B(z)(e)(v z)` within `s`, for a
family `B : E → E →L[ℝ] F →L[ℝ] F` continuous on `s`, that agree at one point of `s` agree
throughout `s` (`Convex.eqOn_of_hasFDerivWithinAt_clm_apply`). Restricted to a segment of `s`, such
a system is a linear ordinary differential equation.

## Main declarations

* `Convex.eqOn_of_hasDerivWithinAt_of_lipschitzOnWith`: uniqueness of solutions to `y' = f (t, y)`
  within a real-convex set of times in `𝕜`.
* `IsOpen.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith`: uniqueness of solutions to
  `y' = f (t, y)` on an open preconnected set of times in `𝕜`.
* `Convex.eqOn_of_hasDerivWithinAt_clm_apply`: uniqueness of solutions to `v' = A(z) v` within a
  real-convex set `s ⊆ 𝕜`.
* `IsOpen.eqOn_of_hasDerivAt_clm_apply`: uniqueness of solutions to `v' = A(z) v` on an open
  preconnected set `s ⊆ 𝕜`.
* `Convex.eqOn_of_hasDerivWithinAt_mulVec`, `IsOpen.eqOn_of_hasDerivAt_mulVec`: the corresponding
  uniqueness theorems for linear matrix systems `v' = M(z) *ᵥ v`.
* `Convex.eqOn_of_hasFDerivWithinAt_clm_apply`: uniqueness of solutions to the linear system
  `dv_z(e) = B(z)(e)(v z)` within a convex set of a real normed space.

## References

* Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, §2.4 and §4.2.
-/

public section

open Filter Function Metric Set Topology
open scoped NNReal Matrix

/-- **Uniqueness for differential equations on convex sets.** Let `D` be a set of times in a
nontrivially normed real-algebra field `𝕜`, convex over `ℝ`, and let `f (t, ·)` be Lipschitz on a
set `s t` for every `t ∈ D`, with a constant that is locally uniform in `t`. Two solutions `y` and
`z` of `y' = f (t, y)` within `D`, with values in `s t` at each time `t`, which agree at one time
of `D` agree throughout `D`. -/
theorem Convex.eqOn_of_hasDerivWithinAt_of_lipschitzOnWith
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {D : Set 𝕜} (hD : Convex ℝ D) {f : 𝕜 × E → E} {s : 𝕜 → Set E}
    (hL : ∀ t ∈ D, ∃ L : ℝ≥0, ∀ᶠ t' in 𝓝[D] t, LipschitzOnWith L (fun x ↦ f (t', x)) (s t'))
    {y z : 𝕜 → E} (hy : ∀ t ∈ D, HasDerivWithinAt y (f (t, y t)) D t ∧ y t ∈ s t)
    (hz : ∀ t ∈ D, HasDerivWithinAt z (f (t, z t)) D t ∧ z t ∈ s t)
    {t₀ : 𝕜} (ht₀ : t₀ ∈ D) (h₀ : y t₀ = z t₀) : EqOn y z D := by
  let : NormedSpace ℝ E := .restrictScalars ℝ 𝕜 E
  intro t ht
  have hseg := hD.segment_subset ht₀ ht
  -- The segment from `t₀` to `t` is compact, so one Lipschitz constant serves all its times.
  obtain ⟨L, hL⟩ : ∃ L : ℝ≥0, ∀ x ∈ segment ℝ t₀ t, LipschitzOnWith L (fun u ↦ f (x, u)) (s x) :=
    (TauCeti.isCompact_segment ℝ t₀ t).induction_on
      (p := fun T ↦ ∃ L : ℝ≥0, ∀ x ∈ T, LipschitzOnWith L (fun u ↦ f (x, u)) (s x))
      ⟨0, by simp⟩ (fun _ _ hT ⟨L, hL⟩ ↦ ⟨L, fun x hx ↦ hL x (hT hx)⟩)
      (fun _ _ ⟨L, hL⟩ ⟨L', hL'⟩ ↦ ⟨max L L', fun x hx ↦ hx.elim
        (fun hx ↦ (hL x hx).weaken (le_max_left _ _))
        fun hx ↦ (hL' x hx).weaken (le_max_right _ _)⟩)
      fun x hx ↦ let ⟨L, hL⟩ := hL x (hseg hx)
        ⟨_, nhdsWithin_mono x hseg hL, L, fun _ h ↦ h⟩
  have key := TauCeti.norm_le_norm_mul_exp_of_hasFDerivWithinAt_segment (f := y - z) (K := L)
    (fun x hx ↦ (((hy x (hseg hx)).1.sub (hz x (hseg hx)).1).mono
      hseg).hasFDerivWithinAt.restrictScalars ℝ) fun x hx ↦ by
        simpa using (hL x hx).norm_sub_le (hy x (hseg hx)).2 (hz x (hseg hx)).2
  simpa [h₀, sub_eq_zero] using key

/-- **Uniqueness for differential equations on open preconnected sets.** Let `U` be a preconnected
open set of times in a nontrivially normed real-algebra field `𝕜`, and let `f (t, ·)` be Lipschitz
on a set `s t` for every `t ∈ U`, with a constant that is locally uniform in `t`. Two solutions `y`
and `z` of `y' = f (t, y)` on `U`, with values in `s t` at each time `t`, which agree at one time
of `U` agree on `U`. -/
theorem IsOpen.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {U : Set 𝕜} (hU : IsOpen U) (hUc : IsPreconnected U) {f : 𝕜 × E → E} {s : 𝕜 → Set E}
    (hL : ∀ t ∈ U, ∃ L : ℝ≥0, ∀ᶠ t' in 𝓝 t, LipschitzOnWith L (fun x ↦ f (t', x)) (s t'))
    {y z : 𝕜 → E} (hy : ∀ t ∈ U, HasDerivAt y (f (t, y t)) t ∧ y t ∈ s t)
    (hz : ∀ t ∈ U, HasDerivAt z (f (t, z t)) t ∧ z t ∈ s t)
    {t₁ : 𝕜} (ht₁ : t₁ ∈ U) (h₁ : y t₁ = z t₁) : EqOn y z U := by
  have h := hUc.eqOn_const_of_eventually_eq (f := y - z) ht₁
    (fun t ht ↦ ((hy t ht).1.sub (hz t ht).1).continuousAt) fun t ht hyz ↦ ?_
  · exact fun t ht ↦ sub_eq_zero.1 (by simpa [h₁] using h ht)
  -- Solutions agreeing at a time of `U` agree near it, on a ball inside `U`.
  · obtain ⟨ε, hε, hεU⟩ := Metric.isOpen_iff.1 hU t ht
    filter_upwards [ball_mem_nhds t hε] with x hx
    have := (convex_ball t ε).eqOn_of_hasDerivWithinAt_of_lipschitzOnWith
      (fun x hx ↦ (hL x (hεU hx)).imp fun _ h ↦ h.filter_mono nhdsWithin_le_nhds)
      (fun x hx ↦ (hy x (hεU hx)).imp_left HasDerivAt.hasDerivWithinAt)
      (fun x hx ↦ (hz x (hεU hx)).imp_left HasDerivAt.hasDerivWithinAt)
      (mem_ball_self hε) (sub_eq_zero.1 (by simpa [h₁] using hyz)) hx
    simp [h₁, this]

/-- A continuous family of operators is Lipschitz with a constant that is locally uniform in the
parameter. -/
private theorem ContinuousWithinAt.exists_eventually_lipschitzOnWith_clm_apply
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set 𝕜} {A : 𝕜 → E →L[𝕜] E} {t : 𝕜} (hA : ContinuousWithinAt A s t) :
    ∃ L : ℝ≥0, ∀ᶠ t' in 𝓝[s] t, LipschitzOnWith L (fun x ↦ A t' x) univ :=
  ⟨‖A t‖₊ + 1, (hA.nnNorm.eventually_lt_const (lt_add_one _)).mono fun t' ht' ↦
    ((A t').lipschitzWith.weaken ht'.le).lipschitzOnWith⟩

/-- **Uniqueness for linear differential equations on convex sets.** Over any nontrivially normed
real-algebra field `𝕜`, two solutions of `v' = A(z) v` within a convex set `s` for a continuous
operator family `A` that agree at one point of `s` agree throughout `s`. -/
theorem Convex.eqOn_of_hasDerivWithinAt_clm_apply
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set 𝕜} (hs : Convex ℝ s) {A : 𝕜 → E →L[𝕜] E} (hA : ContinuousOn A s)
    {v w : 𝕜 → E} (hv : ∀ z ∈ s, HasDerivWithinAt v (A z (v z)) s z)
    (hw : ∀ z ∈ s, HasDerivWithinAt w (A z (w z)) s z)
    {z₀ : 𝕜} (hz₀ : z₀ ∈ s) (h : v z₀ = w z₀) : EqOn v w s :=
  hs.eqOn_of_hasDerivWithinAt_of_lipschitzOnWith (f := fun p ↦ A p.1 p.2) (s := fun _ ↦ univ)
    (fun z hz ↦ (hA z hz).exists_eventually_lipschitzOnWith_clm_apply)
    (fun z hz ↦ ⟨hv z hz, mem_univ _⟩) (fun z hz ↦ ⟨hw z hz, mem_univ _⟩) hz₀ h

/-- **Uniqueness for linear differential equations on open preconnected domains.** Two solutions of
`v' = A(z) v` on an open preconnected set `s` for a continuous operator family `A` that agree at
one point of `s` agree throughout `s`. -/
theorem IsOpen.eqOn_of_hasDerivAt_clm_apply
    {𝕜 E : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {s : Set 𝕜} (hs : IsOpen s) (hs' : IsPreconnected s)
    {A : 𝕜 → E →L[𝕜] E} (hA : ContinuousOn A s)
    {v w : 𝕜 → E} (hv : ∀ z ∈ s, HasDerivAt v (A z (v z)) z)
    (hw : ∀ z ∈ s, HasDerivAt w (A z (w z)) z)
    {z₀ : 𝕜} (hz₀ : z₀ ∈ s) (h : v z₀ = w z₀) : EqOn v w s :=
  hs.eqOn_of_isPreconnected_of_hasDerivAt_of_lipschitzOnWith hs' (f := fun p ↦ A p.1 p.2)
    (s := fun _ ↦ univ)
    (fun z hz ↦ hs.nhdsWithin_eq hz ▸ (hA z hz).exists_eventually_lipschitzOnWith_clm_apply)
    (fun z hz ↦ ⟨hv z hz, mem_univ _⟩) (fun z hz ↦ ⟨hw z hz, mem_univ _⟩) hz₀ h

/-- **Uniqueness for linear matrix differential systems on convex sets.** -/
theorem Convex.eqOn_of_hasDerivWithinAt_mulVec
    {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Fintype ι]
    {s : Set 𝕜} (hs : Convex ℝ s) {M : 𝕜 → Matrix ι ι 𝕜}
    (hM : ∀ i j, ContinuousOn (fun z ↦ M z i j) s)
    {v w : 𝕜 → ι → 𝕜} (hv : ∀ z ∈ s, HasDerivWithinAt v (M z *ᵥ v z) s z)
    (hw : ∀ z ∈ s, HasDerivWithinAt w (M z *ᵥ w z) s z)
    {z₀ : 𝕜} (hz₀ : z₀ ∈ s) (h : v z₀ = w z₀) : EqOn v w s :=
  hs.eqOn_of_hasDerivWithinAt_clm_apply (Matrix.continuousOn_mulVecCLM hM)
    (fun z hz ↦ by simpa using hv z hz) (fun z hz ↦ by simpa using hw z hz) hz₀ h

/-- **Uniqueness for linear matrix differential systems on open preconnected domains.** -/
theorem IsOpen.eqOn_of_hasDerivAt_mulVec
    {𝕜 ι : Type*} [NontriviallyNormedField 𝕜] [NormedAlgebra ℝ 𝕜] [Fintype ι]
    {s : Set 𝕜} (hs : IsOpen s) (hs' : IsPreconnected s) {M : 𝕜 → Matrix ι ι 𝕜}
    (hM : ∀ i j, ContinuousOn (fun z ↦ M z i j) s)
    {v w : 𝕜 → ι → 𝕜} (hv : ∀ z ∈ s, HasDerivAt v (M z *ᵥ v z) z)
    (hw : ∀ z ∈ s, HasDerivAt w (M z *ᵥ w z) z)
    {z₀ : 𝕜} (hz₀ : z₀ ∈ s) (h : v z₀ = w z₀) : EqOn v w s :=
  hs.eqOn_of_hasDerivAt_clm_apply hs' (Matrix.continuousOn_mulVecCLM hM)
    (fun z hz ↦ by simpa using hv z hz) (fun z hz ↦ by simpa using hw z hz) hz₀ h

/-- **Uniqueness for linear first-order systems on convex sets.** Let `s` be a convex set of a
real normed space `E` and `B : E → E →L[ℝ] F →L[ℝ] F` continuous on `s`. Two solutions `v`, `w`
of the linear system `dv_z(e) = B(z)(e)(v z)` within `s` that agree at one point of `s` agree
throughout `s`. -/
theorem Convex.eqOn_of_hasFDerivWithinAt_clm_apply
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] {s : Set E} (hs : Convex ℝ s) {B : E → E →L[ℝ] F →L[ℝ] F}
    (hB : ContinuousOn B s) {v w : E → F}
    (hv : ∀ z ∈ s, HasFDerivWithinAt v ((B z).flip (v z)) s z)
    (hw : ∀ z ∈ s, HasFDerivWithinAt w ((B z).flip (w z)) s z)
    {z₀ : E} (hz₀ : z₀ ∈ s) (h : v z₀ = w z₀) : EqOn v w s := by
  intro z hz
  -- Along the segment `γ` from `z₀` to `z`, both solutions solve the linear equation
  -- `u' = B(γ t)(z - z₀) u` on `[0, 1]`.
  set γ : ℝ → E := ⇑(AffineMap.lineMap (k := ℝ) z₀ z)
  have hγ : MapsTo γ (Icc 0 1) s := hs.mapsTo_lineMap hz₀ hz
  have hchain {u : E → F} (hu : ∀ p ∈ s, HasFDerivWithinAt u ((B p).flip (u p)) s p) :
      ∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (u ∘ γ) (B (γ t) (z - z₀) (u (γ t))) (Icc 0 1) t :=
    fun t ht ↦ by
      simpa using (hu (γ t) (hγ ht)).comp_hasDerivWithinAt t
        (AffineMap.hasDerivWithinAt_lineMap (𝕜 := ℝ)) hγ
  have hA : ContinuousOn (fun t ↦ B (γ t) (z - z₀)) (Icc 0 1) :=
    (ContinuousLinearMap.apply ℝ (F →L[ℝ] F) (z - z₀)).continuous.comp_continuousOn
      (hB.comp (AffineMap.lineMap_continuous (R := ℝ)).continuousOn hγ)
  have h1 := (convex_Icc (0 : ℝ) 1).eqOn_of_hasDerivWithinAt_clm_apply hA (hchain hv)
    (hchain hw) (left_mem_Icc.2 zero_le_one) (by simpa [γ] using h) (right_mem_Icc.2 zero_le_one)
  simpa [γ] using h1

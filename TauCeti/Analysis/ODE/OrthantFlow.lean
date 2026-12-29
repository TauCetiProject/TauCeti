/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import TauCeti.Analysis.Calculus.ContDiff.OrthantExtension
import TauCeti.Analysis.ODE.Gronwall.TwoSided
import TauCeti.Analysis.ODE.InitialCondition

/-!
# Flows of vector fields tangent to the faces of an orthant

Let `v` be a vector field, of class `C^(n+1)` with `n` finite, on the part of a neighbourhood of a
point `a` in the orthant `Q = {z | ∀ i ∈ S, 0 ≤ z i}` of `ℝ^ι`, and suppose that `v` is tangent to
the faces of `Q`: the coordinate `v z i`, `i ∈ S`, vanishes where `z i` does. Then the integral
curves of `v` through the points of `Q` near `a` exist for a uniform time in both directions, stay
in `Q`, and depend in a `C^(n+1)` way on the initial point and time. Each of them stays in every
face which contains one of its points and off every other face. The point `a` may be a corner of
`Q`.

This is the coordinate form of the statement for manifolds with corners. For comparison, a field
pointing strictly inward along a face has a local flow in forward time only
(`TauCeti.ODE.exists_contDiffOn_localFlow_upperHalfSpace`).

The field is extended to a compactly supported `C^(n+1)` field `W` on `ℝ^ι` which is tangent to the
whole hyperplanes `{z | z i = 0}`, `i ∈ S` (`exists_contDiff_eqOn_orthant`). Since `W` is Lipschitz,
`|W z i| ≤ K |z i|`, and by Grönwall's inequality a coordinate `i ∈ S` of an integral curve of `W`
vanishes always or never.

## Main results

* `IsIntegralCurveOn.apply_eq_zero_iff`: a linear map `ℓ` with `‖ℓ (W z)‖ ≤ K ‖ℓ z‖` vanishes
  always or never along an integral curve of `W`.
* `TauCeti.ODE.exists_contDiff_eventually_eq_orthant`: the extended field.
* `TauCeti.ODE.exists_contDiff_localFlow_orthant`: the local flow.
-/

public section

open Filter Set Topology
open scoped ContDiff NNReal

section Invariance

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {W : E → E} {K : ℝ} {γ : ℝ → E} {s : Set ℝ} {t₀ t : ℝ}

/-- **Invariance of the kernel of a linear map.** If `‖ℓ (W z)‖ ≤ K ‖ℓ z‖` for all `z`, then along
an integral curve of `W` on a preconnected set of times `ℓ` vanishes either always or never. -/
theorem IsIntegralCurveOn.apply_eq_zero_iff (hγ : IsIntegralCurveOn γ (fun _ ↦ W) s)
    (hs : IsPreconnected s) (ℓ : E →L[ℝ] F) (hW : ∀ z, ‖ℓ (W z)‖ ≤ K * ‖ℓ z‖) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) : ℓ (γ t) = 0 ↔ ℓ (γ t₀) = 0 := by
  have key {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (h : ℓ (γ a) = 0) : ℓ (γ b) = 0 := by
    have hsub : uIcc a b ⊆ s := hs.ordConnected.uIcc_subset ha hb
    have := TauCeti.norm_le_gronwallBound_of_norm_derivWithin_le (f := ℓ ∘ γ) (δ := 0) (ε := 0)
      left_mem_uIcc (fun r hr ↦ ℓ.hasFDerivAt.comp_hasDerivWithinAt r
        ((hγ r (hsub hr)).mono hsub)) (by simp [h]) (fun r _ ↦ by simpa using hW (γ r))
      b right_mem_uIcc
    simpa [gronwallBound_ε0_δ0] using this
  exact ⟨key ht ht₀, key ht₀ ht⟩

/-- **Invariance of a half-space.** If `|ℓ (W z)| ≤ K |ℓ z|` for all `z`, for a linear form `ℓ`,
then the sign of `ℓ` does not change along an integral curve of `W` on a preconnected set of
times. -/
theorem IsIntegralCurveOn.apply_nonneg (hγ : IsIntegralCurveOn γ (fun _ ↦ W) s)
    (hs : IsPreconnected s) (ℓ : E →L[ℝ] ℝ) (hW : ∀ z, ‖ℓ (W z)‖ ≤ K * ‖ℓ z‖) (ht₀ : t₀ ∈ s)
    (ht : t ∈ s) (h₀ : 0 ≤ ℓ (γ t₀)) : 0 ≤ ℓ (γ t) := by
  by_contra! h
  -- Otherwise `ℓ` vanishes somewhere in between, hence always.
  obtain ⟨r, hr, hr0⟩ := hs.intermediate_value ht ht₀
    (ℓ.continuous.comp_continuousOn hγ.continuousOn) ⟨h.le, h₀⟩
  exact h.ne ((hγ.apply_eq_zero_iff hs ℓ hW hr ht).2 hr0)

end Invariance

namespace TauCeti.ODE

variable {ι : Type*} [Fintype ι] {n : ℕ} {S : Set ι} {a : EuclideanSpace ℝ ι}
  {s : Set (EuclideanSpace ℝ ι)} {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}

/-- **Extension of a field tangent to the faces of an orthant.** Let `v` be a field which is
`C^(n+1)` on the part in the orthant `{z | ∀ i ∈ S, 0 ≤ z i}` of a neighbourhood `s` of `a`, and
tangent there to the faces of the orthant. Then `v` agrees on the orthant near `a` with a `C^(n+1)`
field `W` on the whole space which is `K`-Lipschitz and satisfies `|W z i| ≤ K |z i|` for `i ∈ S`;
in particular `W` is tangent to the hyperplanes `z i = 0`, `i ∈ S`. -/
theorem exists_contDiff_eventually_eq_orthant
    (hv : ContDiffOn ℝ (n + 1) v (s ∩ {z | ∀ i ∈ S, 0 ≤ z i})) (hs : s ∈ 𝓝 a)
    (hvS : ∀ z ∈ s, (∀ i ∈ S, 0 ≤ z i) → ∀ i ∈ S, z i = 0 → v z i = 0) :
    ∃ (W : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) (K : ℝ≥0), ContDiff ℝ (n + 1) W ∧
      LipschitzWith K W ∧ (∀ᶠ z in 𝓝 a, (∀ i ∈ S, 0 ≤ z i) → W z = v z) ∧
      ∀ z, ∀ i ∈ S, |W z i| ≤ K * |z i| := by
  classical
  -- Cut the field off near `a`, extend it from the orthant, and cut the extension off.
  obtain ⟨r, hr, hrs⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hs
  let b : ContDiffBump a := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hbs {z : EuclideanSpace ℝ ι} (hz : z ∈ tsupport b) : s ∈ 𝓝 z := by
    rw [b.tsupport_eq, Metric.mem_closedBall] at hz
    exact mem_of_superset (Metric.closedBall_mem_nhds_of_mem
      (Metric.mem_ball.2 (hz.trans_lt (half_lt_self hr)))) hrs
  have hf : ContDiffOn ℝ (n + 1 : ℕ) (fun z ↦ b z • v z) {z | ∀ i ∈ S, 0 ≤ z i} := by
    intro z hz
    by_cases hzb : z ∈ tsupport b
    · refine b.contDiff.contDiffWithinAt.smul ((contDiffWithinAt_inter (hbs hzb)).1 ?_)
      rw [inter_comm]
      exact_mod_cast hv z ⟨mem_of_mem_nhds (hbs hzb), hz⟩
    · refine (contDiffAt_const (c := (0 : EuclideanSpace ℝ ι))).congr_of_eventuallyEq ?_
        |>.contDiffWithinAt
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hzb] with y hy
      simp only [hy, Pi.zero_apply, zero_smul]
  obtain ⟨g, hg, hgf, hgs⟩ := exists_contDiff_eqOn_orthant hf
  have hW : ContDiff ℝ (n + 1 : ℕ) fun z ↦ b z • g z := b.contDiff.smul hg
  have hWc : HasCompactSupport fun z ↦ b z • g z := b.hasCompactSupport.smul_right
  obtain ⟨K, hK⟩ := hW.lipschitzWith_of_hasCompactSupport hWc (by simp)
  have hW0 (z : EuclideanSpace ℝ ι) (i : ι) (hi : i ∈ S) (hz : z i = 0) : (b z • g z) i = 0 := by
    -- All the values of the cut off field that enter `g z` are tangent to the hyperplane.
    have h : Submodule.span ℝ ((fun z ↦ b z • v z) '' {y | (∀ i ∈ S, 0 ≤ y i) ∧
        ∀ i, z i = 0 → y i = 0}) ≤ (EuclideanSpace.proj i : EuclideanSpace ℝ ι →L[ℝ] ℝ).ker := by
      rw [Submodule.span_le]
      rintro _ ⟨y, ⟨hy, hyz⟩, rfl⟩
      by_cases hyb : y ∈ tsupport b
      · simp [hvS y (mem_of_mem_nhds (hbs hyb)) hy i hi (hyz i hz)]
      · simp [image_eq_zero_of_notMem_tsupport hyb]
    have h' : g z i = 0 := h (hgs z)
    simp [h']
  refine ⟨_, K, by exact_mod_cast hW, hK, ?_, fun z i hi ↦ ?_⟩
  · filter_upwards [b.eventuallyEq_one] with z hz hzS
    simp only [hz, Pi.one_apply, one_smul, hgf hzS]
  · -- Compare with the point of the hyperplane below `z`.
    have h := hK.norm_sub_le z (z - EuclideanSpace.single i (z i))
    have h₀ := hW0 (z - EuclideanSpace.single i (z i)) i hi (by simp)
    rw [sub_sub_cancel, PiLp.norm_single, Real.norm_eq_abs] at h
    refine le_trans ?_ h
    simpa [h₀] using PiLp.norm_apply_le (b z • g z - b (z - EuclideanSpace.single i (z i)) •
      g (z - EuclideanSpace.single i (z i))) i

/-- **Local flows of fields tangent to the faces of an orthant.** Let `v` be a field which is
`C^(n+1)` on the part in the orthant `{z | ∀ i ∈ S, 0 ≤ z i}` of a neighbourhood `s` of `a`, and
tangent there to the faces of the orthant. Then there is a `C^(n+1)` flow `Φ x t` on the whole space
which preserves the orthant and each of its faces, in both directions of time, and which solves
`x' = v x` for the points `x` of the orthant near `a` and small times `t`. -/
theorem exists_contDiff_localFlow_orthant
    (hv : ContDiffOn ℝ (n + 1) v (s ∩ {z | ∀ i ∈ S, 0 ≤ z i})) (hs : s ∈ 𝓝 a)
    (hvS : ∀ z ∈ s, (∀ i ∈ S, 0 ≤ z i) → ∀ i ∈ S, z i = 0 → v z i = 0) :
    ∃ Φ : EuclideanSpace ℝ ι → ℝ → EuclideanSpace ℝ ι,
      ContDiff ℝ (n + 1) (fun p : EuclideanSpace ℝ ι × ℝ ↦ Φ p.1 p.2) ∧
      (∀ x, Φ x 0 = x) ∧ (∀ x t u, Φ x (t + u) = Φ (Φ x t) u) ∧
      (∀ x t, ∀ i ∈ S, Φ x t i = 0 ↔ x i = 0) ∧ (∀ x t, ∀ i ∈ S, 0 ≤ Φ x t i ↔ 0 ≤ x i) ∧
      ∀ᶠ p in 𝓝 ((a, 0) : EuclideanSpace ℝ ι × ℝ), (∀ i ∈ S, 0 ≤ p.1 i) →
        HasDerivAt (Φ p.1) (v (Φ p.1 p.2)) p.2 := by
  obtain ⟨W, K, hW, hK, hWv, hWS⟩ := exists_contDiff_eventually_eq_orthant hv hs hvS
  have hcurve (x : EuclideanSpace ℝ ι) :
      IsIntegralCurveOn (_root_.ODE.globalSolution W hK x) (fun _ ↦ W) univ :=
    (_root_.ODE.isIntegralCurve_globalSolution W hK x).isIntegralCurveOn _
  have hnonneg (x : EuclideanSpace ℝ ι) (t u : ℝ) (i : ι) (hi : i ∈ S)
      (h : 0 ≤ _root_.ODE.globalSolution W hK x t i) :
      0 ≤ _root_.ODE.globalSolution W hK x u i :=
    (hcurve x).apply_nonneg isPreconnected_univ (EuclideanSpace.proj i) (hWS · i hi)
      (mem_univ t) (mem_univ u) h
  have hΦ := _root_.ODE.contDiff_globalSolution (n := n) W hK (by exact_mod_cast hW)
  refine ⟨_root_.ODE.globalSolution W hK, by exact_mod_cast hΦ,
    _root_.ODE.globalSolution_zero W hK, _root_.ODE.globalSolution_add W hK,
    fun x t i hi ↦ ?_, fun x t i hi ↦ ?_, ?_⟩
  · simpa [_root_.ODE.globalSolution_zero] using (hcurve x).apply_eq_zero_iff isPreconnected_univ
      (EuclideanSpace.proj i) (hWS · i hi) (mem_univ 0) (mem_univ t)
  · constructor
    · simpa [_root_.ODE.globalSolution_zero] using hnonneg x t 0 i hi
    · simpa [_root_.ODE.globalSolution_zero] using hnonneg x 0 t i hi
  · have htends : Tendsto (fun p : EuclideanSpace ℝ ι × ℝ ↦ _root_.ODE.globalSolution W hK p.1 p.2)
        (𝓝 (a, 0)) (𝓝 a) := by
      simpa [ContinuousAt, _root_.ODE.globalSolution_zero] using
        hΦ.continuous.continuousAt (x := (a, 0))
    filter_upwards [htends.eventually hWv] with p hp hpS
    rw [← hp fun i hi ↦ ?_]
    · exact _root_.ODE.hasDerivAt_globalSolution W hK p.1 p.2
    · exact hnonneg p.1 0 p.2 i hi (by simpa [_root_.ODE.globalSolution_zero] using hpS i hi)

end TauCeti.ODE

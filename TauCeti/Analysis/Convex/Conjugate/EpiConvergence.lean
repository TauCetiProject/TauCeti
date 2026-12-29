/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Analysis.Convex.Conjugate.Basic
public import TauCeti.Topology.Semicontinuity.EpiConvergence
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Subdifferential.BrondstedRockafellar
import TauCeti.Analysis.Convex.Subdifferential.EpiConvergence
import TauCeti.Analysis.Convex.Subdifferential.InnerProduct
import TauCeti.Topology.Instances.EReal

/-!
# Wijsman's theorem

Conjugation is continuous for epi-convergence: closed proper convex functions `F n` on a
finite-dimensional real inner product space epi-converge to a closed proper convex function `g`
exactly when the Legendre–Fenchel conjugates `F n⋆` epi-converge to `g⋆`. This is **Wijsman's
theorem**.

One of the two inequalities behind it needs no convexity and holds for every pairing `B` of
first-countable spaces that is jointly continuous: if the upper Γ-limit of `F n` is at most `g`,
then the lower Γ-limit of `F n⋆` is at least `g⋆`, by the Fenchel–Young inequality along recovery
sequences. For the other, let `x ∈ ∂g⋆(y)`, so that `y ∈ ∂g(x)`. Epi-convergence provides
subgradients `w n ∈ ∂F n (u n)` with `(u n, w n) → (x, y)` and `F n (u n) → g x`, and equality in
the Fenchel–Young inequality gives `F n⋆ (w n) → g⋆ y`. The points `y` at which `g⋆` has a
subgradient approximate every point together with its value, and an upper Γ-limit is lower
semicontinuous.

## Main results

* `TauCeti.fenchelConjugate_le_gammaLiminf`: the lower Γ-limit of the conjugates is at least the
  conjugate of an upper bound of the upper Γ-limit.
* `TauCeti.EpiTendsto.fenchelConjugate_innerₗ`: the conjugates of epi-convergent closed proper
  convex functions epi-converge.
* `TauCeti.epiTendsto_fenchelConjugate_iff`: **Wijsman's theorem**.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Theorem 11.34 (p. 500).
* R. A. Wijsman, *Convergence of sequences of convex sets, cones and functions II*, Trans. Amer.
  Math. Soc. 123 (1966), 32–45.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **The Fenchel–Young inequality for Γ-limits.** Let `B` be a jointly continuous pairing of
first-countable spaces. If the upper Γ-limit of `F n` is at most `g`, then `g⋆` is at most the lower
Γ-limit of the conjugates `F n⋆`. No convexity is needed. -/
theorem fenchelConjugate_le_gammaLiminf {E E' : Type*} [AddCommMonoid E] [Module ℝ E]
    [TopologicalSpace E] [FirstCountableTopology E] [AddCommMonoid E'] [Module ℝ E']
    [TopologicalSpace E'] [FirstCountableTopology E'] {B : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ}
    (hB : Continuous fun p : E × E' ↦ B p.1 p.2) {F : ℕ → E → EReal} {g : E → EReal}
    (h : gammaLimsup F ≤ g) :
    fenchelConjugate B g ≤ gammaLiminf fun n ↦ fenchelConjugate B (F n) := by
  refine le_gammaLiminf_iff.2 fun y w hw ↦ fenchelConjugate_le B fun x ↦ ?_
  obtain ⟨u, hu, hle⟩ := gammaLimsup_le_iff.1 h x
  have hpair : Tendsto (fun n ↦ (B (u n) (w n) : EReal)) atTop (𝓝 (B x y : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp ((hB.tendsto (x, y)).comp (hu.prodMk_nhds hw))
  calc (B x y : EReal) - g x
      ≤ liminf (fun n ↦ (B (u n) (w n) : EReal)) atTop + liminf (-fun n ↦ F n (u n)) atTop := by
        rw [hpair.liminf_eq, EReal.liminf_neg, sub_eq_add_neg]
        exact add_le_add_right (EReal.neg_le_neg_iff.2 hle) _
    _ ≤ liminf (fun n ↦ (B (u n) (w n) : EReal) - F n (u n)) atTop := EReal.le_liminf_add
    _ ≤ liminf (fun n ↦ fenchelConjugate B (F n) (w n)) atTop :=
        liminf_le_liminf (.of_forall fun n ↦ sub_le_fenchelConjugate B (F n) (u n) (w n))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : ℕ → H → EReal} {g : H → EReal}

/-- At a point where `g⋆` has a subgradient, the upper Γ-limit of the conjugates is at most
`g⋆`. -/
private theorem gammaLimsup_fenchelConjugate_le_of_mem_subdifferential (h : EpiTendsto F g)
    (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n)) {x y : H}
    (hy : y ∈ subdifferential (innerₗ H) g x) :
    gammaLimsup (fun n ↦ fenchelConjugate (innerₗ H) (F n)) y ≤
      fenchelConjugate (innerₗ H) g y := by
  obtain ⟨u, w, hw, hu, hwy, hval⟩ := h.exists_tendsto_mem_subdifferential hF hy
  have hpair : Tendsto (fun n ↦ (innerₗ H (u n) (w n) : EReal)) atTop
      (𝓝 (innerₗ H x y : EReal)) := (continuous_coe_real_ereal.tendsto _).comp (hu.inner hwy)
  have hlim := EReal.Tendsto.add hpair (continuous_neg.tendsto _ |>.comp hval)
    (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
  refine (gammaLimsup_le_limsup hwy).trans_eq ?_
  rw [fenchelConjugate_eq_of_mem_subdifferential _ hy, sub_eq_add_neg, ← hlim.limsup_eq]
  exact limsup_congr (hw.mono fun n hn ↦ fenchelConjugate_eq_of_mem_subdifferential _ hn)

/-- **Conjugation preserves epi-convergence.** If eventually closed proper convex functions `F n` on
a finite-dimensional real inner product space epi-converge to a closed proper convex function `g`,
their conjugates epi-converge to the conjugate of `g`. -/
theorem EpiTendsto.fenchelConjugate_innerₗ (h : EpiTendsto F g)
    (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n)) (hg : ClosedProperConvex g) :
    EpiTendsto (fun n ↦ fenchelConjugate (innerₗ H) (F n)) (fenchelConjugate (innerₗ H) g) := by
  have hlow := fenchelConjugate_le_gammaLiminf (B := innerₗ H) continuous_inner
    (epiTendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq.1 h).2.le
  have hup : gammaLimsup (fun n ↦ fenchelConjugate (innerₗ H) (F n)) ≤
      fenchelConjugate (innerₗ H) g := by
    intro y
    have hg' := hg.fenchelConjugate_innerₗ
    rcases eq_or_ne (fenchelConjugate (innerₗ H) g y) ⊤ with hy | hy
    · exact hy ▸ le_top
    by_contra! hlt
    -- Near `y` the upper Γ-limit exceeds a real `c > g⋆ y`, but `g⋆` has subgradients at points
    -- arbitrarily close to `y` where its value is below `c`.
    obtain ⟨m, hm⟩ : ∃ m : ℝ, fenchelConjugate (innerₗ H) g y = m :=
      ⟨_, (EReal.coe_toReal hy (hg'.ne_bot y)).symm⟩
    obtain ⟨c, hyc, hc⟩ := EReal.lt_iff_exists_real_btwn.1 hlt
    rw [hm, EReal.coe_lt_coe_iff] at hyc
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1
      (lowerSemicontinuous_gammaLimsup _ y _ hc)
    obtain ⟨y', s, hs, hy'y, hle, -⟩ := hg'.convex_epigraph.exists_mem_subdifferential_le_add
      hg'.lowerSemicontinuous (hg'.ne_bot y) hy (lt_min (half_pos hδ) (sub_pos.2 hyc))
    rw [subdifferential_topDualPairing_flip_eq_image_toDual] at hs
    obtain ⟨x, hx, -⟩ := hs
    rw [mem_subdifferential_fenchelConjugate_innerₗ_iff hg.convex_epigraph hg.lowerSemicontinuous
      hg.ne_bot] at hx
    have hy'c : fenchelConjugate (innerₗ H) g y' ≤ c := hle.trans <| by
      rw [hm, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [min_le_right (δ / 2) (c - m)]
    have hdist : dist y' y < δ := by
      rw [dist_eq_norm]
      exact (hy'y.trans (min_le_left _ _)).trans_lt (half_lt_self hδ)
    exact (hball hdist).not_ge
      ((gammaLimsup_fenchelConjugate_le_of_mem_subdifferential h hF hx).trans hy'c)
  exact epiTendsto_iff.2 ⟨le_gammaLiminf_iff.1 hlow, gammaLimsup_le_iff.1 hup⟩

/-- **Wijsman's theorem.** On a finite-dimensional real inner product space, eventually closed
proper convex functions `F n` epi-converge to a closed proper convex function `g` exactly when their
conjugates epi-converge to the conjugate of `g`. -/
theorem epiTendsto_fenchelConjugate_iff (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n))
    (hg : ClosedProperConvex g) :
    EpiTendsto (fun n ↦ fenchelConjugate (innerₗ H) (F n)) (fenchelConjugate (innerₗ H) g) ↔
      EpiTendsto F g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.fenchelConjugate_innerₗ hF hg⟩
  have hbi {f : H → EReal} (hf : ClosedProperConvex f) :=
    fenchelConjugate_innerₗ_fenchelConjugate_innerₗ hf.convex_epigraph hf.lowerSemicontinuous
      hf.ne_bot
  have h' := h.fenchelConjugate_innerₗ (hF.mono fun _ hn ↦ hn.fenchelConjugate_innerₗ)
    hg.fenchelConjugate_innerₗ
  rw [hbi hg] at h'
  exact h'.congr' (hF.mono fun _ hn ↦ hbi hn)

end TauCeti

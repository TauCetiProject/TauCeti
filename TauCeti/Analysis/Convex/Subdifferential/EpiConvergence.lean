/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Optimization.ProximalMap.EpiConvergence
import TauCeti.Analysis.Convex.Subdifferential.MaximalMonotone
import TauCeti.Analysis.Convex.Subdifferential.Uniqueness
import TauCeti.Analysis.InnerProductSpace.GraphConvergence
import TauCeti.Topology.Instances.EReal

/-!
# Attouch's theorem

Let `F n` and `g` be closed proper convex functions on a finite-dimensional real inner product
space. **Attouch's theorem** says that `F n` epi-converges to `g` exactly when the graphs of the
subdifferentials `∂F n` converge to the graph of `∂g` in the sense of Painlevé and Kuratowski and
the values converge along one convergent sequence of graph points. The value condition fixes the
additive constant, which the subdifferentials do not see. In terms of proximal maps, for any
`η > 0`, `F n` epi-converges to `g` exactly when `prox (F n) η` converges to `prox g η` pointwise
and the Moreau–Yosida approximations with parameter `η` converge along one convergent sequence of
base points.

If `F n` epi-converges to `g`, the proximal points of `F n` converge to those of `g`, and they
parametrize the graphs of the subdifferentials: `w ∈ ∂f(u)` exactly when `u` is the proximal point
of `u + w`. Conversely, every subsequence of `F n` has an epi-convergent subsequence, whose limit
`f` is closed proper convex because of the convergent sequence of graph points. By the first
implication `f` has the same subdifferential as `g`, so `f` and `g` differ by a constant, which is
zero because of the values.

## Main results

* `TauCeti.EpiTendsto.closedProperConvex_of_mem_subdifferential`: an epi-limit of convex functions
  that has a subgradient at some point is closed proper convex.
* `TauCeti.EpiTendsto.exists_tendsto_mem_subdifferential`: every point of the graph of `∂g` is the
  limit of points of the graphs of `∂F n` along which the values converge.
* `TauCeti.isKuratowskiLimit_subdifferential_iff_tendsto_prox`: the graphs of the subdifferentials
  converge exactly when the proximal maps converge pointwise, on every real Hilbert space.
* `TauCeti.EpiTendsto.isKuratowskiLimit_subdifferential`: epi-convergence implies convergence of
  the graphs of the subdifferentials.
* `TauCeti.EpiTendsto.eq_and_mem_subdifferential_of_tendsto`: limits of subgradients along which the
  values converge are subgradients of the epi-limit.
* `TauCeti.epiTendsto_iff_isKuratowskiLimit_subdifferential_and_exists_tendsto`:
  **Attouch's theorem**.
* `TauCeti.epiTendsto_iff_tendsto_prox_and_exists_tendsto_moreauYosida`: epi-convergence through
  proximal maps and Moreau envelopes.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer, 1998,
  Theorem 12.35 (p. 552).
* H. Attouch, *Variational Convergence for Functions and Operators*, Pitman, 1984.
-/

public section

open Filter Set Topology

namespace TauCeti

/-- **An epi-limit with a subgradient is closed proper convex.** If eventually convex functions
`F n` epi-converge to `f`, and `f` has a subgradient at some point for some pairing, then `f` is
closed proper convex. -/
theorem EpiTendsto.closedProperConvex_of_mem_subdifferential {E E' : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousAdd E] [ContinuousConstSMul ℝ E]
    [AddCommMonoid E'] [Module ℝ E'] {B : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ} {F : ℕ → E → EReal} {f : E → EReal}
    (h : EpiTendsto F f) (hF : ∀ᶠ n in atTop, Convex ℝ {p : E × ℝ | F n p.1 ≤ p.2}) {x : E}
    {v : E'} (hv : v ∈ subdifferential B f x) : ClosedProperConvex f where
  convex_epigraph := h.convex_epigraph hF
  lowerSemicontinuous := h.lowerSemicontinuous
  ne_bot := apply_ne_bot_of_mem_subdifferential B hv
  exists_ne_top := ⟨x, ne_top_of_mem_subdifferential B hv⟩

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  {F : ℕ → H → EReal} {g : H → EReal}

namespace EpiTendsto

/-- **Approximation of subgradients under epi-convergence.** If eventually closed proper convex
functions `F n` epi-converge to `g` on a finite-dimensional real inner product space and
`v ∈ ∂g(x)`, there are points `u n → x` and `w n → v` with `F n (u n) → g x` and eventually
`w n ∈ ∂F n (u n)`. -/
theorem exists_tendsto_mem_subdifferential (h : EpiTendsto F g)
    (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n)) {x v : H}
    (hv : v ∈ subdifferential (innerₗ H) g x) :
    ∃ u w : ℕ → H, (∀ᶠ n in atTop, w n ∈ subdifferential (innerₗ H) (F n) (u n)) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto w atTop (𝓝 v) ∧
      Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (g x)) := by
  have hg := h.closedProperConvex_of_mem_subdifferential (hF.mono fun _ hn ↦ hn.convex_epigraph) hv
  -- `x` is the proximal point of `x + v`, so take the proximal points of `F n` there.
  have hx : prox g 1 (x + v) = x := prox_eq_of_mem_subdifferential one_pos (by simpa using hv)
  have hu := h.tendsto_prox hF hg one_pos (tendsto_const_nhds (x := x + v))
  have hval := h.tendsto_apply_prox hF hg one_pos (tendsto_const_nhds (x := x + v))
  rw [hx] at hu hval
  refine ⟨fun n ↦ prox (F n) 1 (x + v), fun n ↦ x + v - prox (F n) 1 (x + v),
    hF.mono fun n hn ↦ ?_, hu, ?_, hval⟩
  · simpa using inv_smul_sub_prox_mem_subdifferential hn one_pos (x + v)
  · simpa using hu.const_sub (x + v)

end EpiTendsto

/-- **Graphical convergence of subdifferentials and proximal maps.** For eventually closed proper
convex functions `F i` and a closed proper convex function `g` on a real Hilbert space, and `η > 0`,
the graphs of the subdifferentials `∂F i` converge to the graph of `∂g` exactly when `prox (F i) η`
converges to `prox g η` pointwise. -/
theorem isKuratowskiLimit_subdifferential_iff_tendsto_prox {ι E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {l : Filter ι} {F : ι → E → EReal} {g : E → EReal}
    {η : ℝ} (hF : ∀ᶠ i in l, ClosedProperConvex (F i)) (hg : ClosedProperConvex g) (hη : 0 < η) :
    IsKuratowskiLimit l (fun i ↦ {p : E × E | p.2 ∈ subdifferential (innerₗ E) (F i) p.1})
        {p : E × E | p.2 ∈ subdifferential (innerₗ E) g p.1} ↔
      ∀ z, Tendsto (fun i ↦ prox (F i) η z) l (𝓝 (prox g η z)) := by
  have hmax {f : E → EReal} (hf : ClosedProperConvex f) :=
    maximal_isMonotoneSet_subdifferential hf.convex_epigraph hf.ne_bot hf.exists_ne_top
      hf.lowerSemicontinuous
  classical
  -- Replace the functions that are not closed proper convex by `g`.
  let G : ι → E → EReal := fun i ↦ if ClosedProperConvex (F i) then F i else g
  have hG (i : ι) : ClosedProperConvex (G i) := by
    unfold G
    split_ifs with hi
    exacts [hi, hg]
  have hGF : G =ᶠ[l] F := hF.mono fun i hi ↦ ite_eq_left hi
  have h := isKuratowskiLimit_iff_tendsto_resolvent (l := l) (fun i ↦ hmax (hG i)) (hmax hg) hη
  simp only [resolvent_subdifferential_eq_prox (hG _) hη,
    resolvent_subdifferential_eq_prox hg hη] at h
  refine Iff.trans ⟨fun hK ↦ hK.congr' ?_, fun hK ↦ hK.congr' ?_⟩ <| h.trans <|
    forall_congr' fun z ↦ tendsto_congr' (hGF.mono fun i hi ↦ by simp only [hi])
  · exact hGF.symm.mono fun i hi ↦ by simp only [hi]
  · exact hGF.mono fun i hi ↦ by simp only [hi]

/-- **Epi-convergence implies graphical convergence of subdifferentials.** If eventually
closed proper convex functions `F n` epi-converge to a closed proper convex function `g` on a
finite-dimensional real inner product space, the graphs of the subdifferentials `∂F n` converge to
the graph of `∂g`. -/
theorem EpiTendsto.isKuratowskiLimit_subdifferential (h : EpiTendsto F g)
    (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n)) (hg : ClosedProperConvex g) :
    IsKuratowskiLimit atTop (fun n ↦ {p : H × H | p.2 ∈ subdifferential (innerₗ H) (F n) p.1})
      {p : H × H | p.2 ∈ subdifferential (innerₗ H) g p.1} :=
  (isKuratowskiLimit_subdifferential_iff_tendsto_prox hF hg one_pos).2 fun _ ↦
    h.tendsto_prox hF hg one_pos tendsto_const_nhds

/-- **Limits of subgradients are subgradients of the epi-limit.** Let the pairing `B` be jointly
continuous, let `F n` epi-converge to `f`, and let `w n ∈ ∂F n (u n)` with `u n → x`, `w n → v` and
`F n (u n) → r` for a real `r`. Then `f x = r` and `v ∈ ∂f(x)`. No convexity is needed. -/
theorem EpiTendsto.eq_and_mem_subdifferential_of_tendsto {E E' : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousSub E] [FirstCountableTopology E]
    [AddCommMonoid E'] [Module ℝ E'] [TopologicalSpace E'] {B : E →ₗ[ℝ] E' →ₗ[ℝ] ℝ}
    (hB : Continuous fun p : E × E' ↦ B p.1 p.2) {F : ℕ → E → EReal} {f : E → EReal}
    (h : EpiTendsto F f) {x : E} {v : E'} {r : ℝ} {u : ℕ → E} {w : ℕ → E'}
    (hw : ∀ᶠ n in atTop, w n ∈ subdifferential B (F n) (u n))
    (hux : Tendsto u atTop (𝓝 x)) (hwv : Tendsto w atTop (𝓝 v))
    (hval : Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (r : EReal))) :
    f x = r ∧ v ∈ subdifferential B f x := by
  have hΓ := epiTendsto_iff.1 h
  -- Pass to the limit in the subgradient inequality along a recovery sequence of `y`.
  have hle (y : E) : ((r + B (y - x) v : ℝ) : EReal) ≤ f y := by
    obtain ⟨y', hy', hy'le⟩ := hΓ.exists_tendsto_limsup_le y
    have hin : Tendsto (fun n ↦ (B (y' n - u n) (w n) : EReal)) atTop
        (𝓝 (B (y - x) v : EReal)) := (continuous_coe_real_ereal.tendsto _).comp
      ((hB.tendsto (y - x, v)).comp ((hy'.sub hux).prodMk_nhds hwv))
    have hlim := EReal.Tendsto.add hval hin (.inl (EReal.coe_ne_top _)) (.inl (EReal.coe_ne_bot _))
    refine le_trans ?_ hy'le
    rw [EReal.coe_add, ← hlim.limsup_eq]
    exact limsup_le_limsup (hw.mono fun n hn ↦ add_le_of_mem_subdifferential _ hn (y' n))
  have hx : f x = r := le_antisymm ((hΓ.le_liminf hux).trans_eq hval.liminf_eq)
    (by simpa using hle x)
  exact ⟨hx, (mem_subdifferential_iff _).2 ⟨hx ▸ EReal.coe_ne_bot r, hx ▸ EReal.coe_ne_top r,
    fun y ↦ by rw [hx, ← EReal.coe_add]; exact hle y⟩⟩

/-- **Attouch's theorem.** On a finite-dimensional real inner product space, eventually closed
proper convex functions `F n` epi-converge to a closed proper convex function `g` exactly when the
graphs of the subdifferentials `∂F n` converge to the graph of `∂g` in the sense of Painlevé and
Kuratowski, and for some `v ∈ ∂g(x)` there are `u n → x` and `w n → v` with `F n (u n) → g x` and
eventually `w n ∈ ∂F n (u n)`. -/
theorem epiTendsto_iff_isKuratowskiLimit_subdifferential_and_exists_tendsto
    (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n)) (hg : ClosedProperConvex g) :
    EpiTendsto F g ↔
      IsKuratowskiLimit atTop (fun n ↦ {p : H × H | p.2 ∈ subdifferential (innerₗ H) (F n) p.1})
        {p : H × H | p.2 ∈ subdifferential (innerₗ H) g p.1} ∧
      ∃ (x v : H) (u w : ℕ → H), v ∈ subdifferential (innerₗ H) g x ∧
        (∀ᶠ n in atTop, w n ∈ subdifferential (innerₗ H) (F n) (u n)) ∧ Tendsto u atTop (𝓝 x) ∧
        Tendsto w atTop (𝓝 v) ∧ Tendsto (fun n ↦ F n (u n)) atTop (𝓝 (g x)) := by
  refine ⟨fun h ↦ ⟨h.isKuratowskiLimit_subdifferential hF hg, ?_⟩, ?_⟩
  · have hv := inv_smul_sub_prox_mem_subdifferential hg one_pos 0
    exact ⟨_, _, (h.exists_tendsto_mem_subdifferential hF hv).imp fun u ⟨w, huw⟩ ↦ ⟨w, hv, huw⟩⟩
  rintro ⟨hgraph, x, v, u, w, hv, hw, hux, hwv, hval⟩
  obtain ⟨r, hr⟩ : ∃ r : ℝ, g x = r := ⟨_, (EReal.coe_toReal (ne_top_of_mem_subdifferential _ hv)
    (hg.ne_bot x)).symm⟩
  rw [hr] at hval
  refine epiTendsto_def.2 (isKuratowskiLimit_of_forall_subseq fun φ hφ ↦ ?_)
  obtain ⟨ψ, hψ, f, hf⟩ := exists_strictMono_epiTendsto fun k ↦ F (φ k)
  have hφψ : Tendsto (φ ∘ ψ) atTop atTop := (hφ.comp hψ).tendsto_atTop
  have hF' : ∀ᶠ k in atTop, ClosedProperConvex (F (φ (ψ k))) := hφψ.eventually hF
  obtain ⟨hfx, hfv⟩ := hf.eq_and_mem_subdifferential_of_tendsto (B := innerₗ H) continuous_inner
    (hφψ.eventually hw) (hux.comp hφψ) (hwv.comp hφψ) (hval.comp hφψ)
  have hfc := hf.closedProperConvex_of_mem_subdifferential
    (hF'.mono fun _ hk ↦ hk.convex_epigraph) hfv
  -- The limits of the graphs along the subsequence identify `∂f` with `∂g`, so `f = g + c`.
  have hsub := (hf.isKuratowskiLimit_subdifferential hF' hfc).unique (hgraph.comp hφψ)
  obtain ⟨c, hc⟩ := hfc.convex_epigraph.exists_eq_add_const_of_subdifferential_innerₗ_subset
    hfc.ne_bot hfc.exists_ne_top hfc.lowerSemicontinuous hg.lowerSemicontinuous
    fun y s hs ↦ (Set.ext_iff.1 hsub (y, s)).1 hs
  -- The values at `x` agree, so `c = 0`.
  obtain rfl : c = 0 := by
    have hcx := hc x
    rw [hfx, hr, ← EReal.coe_add, EReal.coe_eq_coe_iff] at hcx
    linarith
  obtain rfl : f = g := funext fun y ↦ by simpa using hc y
  exact ⟨ψ, hψ.tendsto_atTop, epiTendsto_def.1 hf⟩

/-- **Epi-convergence through proximal maps.** On a finite-dimensional real inner product space,
let `F n` be eventually closed proper convex functions, `g` a closed proper convex function and
`η > 0`. Then `F n` epi-converges to `g` exactly when `prox (F n) η` converges to `prox g η`
pointwise and, for some convergent sequence `z n → z₀`, the Moreau–Yosida approximations (Moreau
envelopes) with parameter `η` of `F n` at `z n` converge to that of `g` at `z₀`. In this case they
converge along every convergent sequence: `TauCeti.EpiTendsto.tendsto_moreauYosida`. -/
theorem epiTendsto_iff_tendsto_prox_and_exists_tendsto_moreauYosida {η : ℝ}
    (hF : ∀ᶠ n in atTop, ClosedProperConvex (F n)) (hg : ClosedProperConvex g) (hη : 0 < η) :
    EpiTendsto F g ↔
      (∀ z, Tendsto (fun n ↦ prox (F n) η z) atTop (𝓝 (prox g η z))) ∧
      ∃ (z : ℕ → H) (z₀ : H), Tendsto z atTop (𝓝 z₀) ∧
        Tendsto (fun n ↦ moreauYosida (F n) η.toNNReal (z n)) atTop
          (𝓝 (moreauYosida g η.toNNReal z₀)) := by
  refine ⟨fun h ↦ ⟨fun z ↦ h.tendsto_prox hF hg hη tendsto_const_nhds, 0, 0, tendsto_const_nhds,
    h.tendsto_moreauYosida hF hg hη tendsto_const_nhds⟩, fun ⟨hprox, z, z₀, hz, henv⟩ ↦ ?_⟩
  -- The proximal maps are nonexpansive, so they also converge along `z n → z₀`.
  have hu : Tendsto (fun n ↦ prox (F n) η (z n)) atTop (𝓝 (prox g η z₀)) := by
    refine tendsto_of_tendsto_of_dist (hprox z₀) (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
      (hF.mono fun n hn ↦ ?_) (tendsto_iff_dist_tendsto_zero.1 hz))
    simpa only [NNReal.coe_one, one_mul, dist_comm z₀] using
      (lipschitzWith_prox hn hη).dist_le_mul z₀ (z n)
  -- Apply Attouch's theorem to the graph points given by the proximal points of the `z n`.
  exact (epiTendsto_iff_isKuratowskiLimit_subdifferential_and_exists_tendsto hF hg).2
    ⟨(isKuratowskiLimit_subdifferential_iff_tendsto_prox hF hg hη).2 hprox, prox g η z₀,
      η⁻¹ • (z₀ - prox g η z₀), fun n ↦ prox (F n) η (z n),
      fun n ↦ η⁻¹ • (z n - prox (F n) η (z n)), inv_smul_sub_prox_mem_subdifferential hg hη z₀,
      hF.mono fun n hn ↦ inv_smul_sub_prox_mem_subdifferential hn hη (z n), hu,
      (hz.sub hu).const_smul η⁻¹,
      (tendsto_moreauYosida_iff_tendsto_apply_prox hF hg hη hz hu).1 henv⟩

end TauCeti

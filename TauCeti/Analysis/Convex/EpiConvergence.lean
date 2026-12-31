/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import TauCeti.Topology.Semicontinuity.EpiConvergence
import TauCeti.Analysis.Convex.EffectiveDomain.Basic
import TauCeti.Analysis.Convex.GammaConvergence
import TauCeti.Analysis.Convex.LocalUpperBound
import TauCeti.Topology.Algebra.Affine.Segment

/-!
# Epi-convergence of convex functions

On a finite-dimensional real normed space `E`, let `f n : E → EReal` eventually have convex real
epigraphs and let `g : E → EReal` have convex real epigraph, be lower semicontinuous, and have
effective domain `{x | g x ≠ ⊤}` with nonempty interior. Then `f n` epi-converges to `g` iff
`f n x → g x` for every `x` of some dense set. The value `⊥` is allowed for all functions; a
lower semicontinuous `g` of this kind that takes the value `⊥` is `⊥` on the closure of its
domain and `⊤` elsewhere, and the equivalence covers that case too.

If the upper epi-limit is below `⊤` at each vertex of a full-dimensional simplex, recovery
points approaching each vertex have eventually bounded values from above, even when the upper
epi-limit is `⊥`. Convexity then gives a uniform upper bound on a fixed ball inside the simplex
for all large `n`. This turns recovery sequences into pointwise convergence on the interior of
the domain of the epi-limit, and pointwise convergence on a dense set into the liminf inequality
everywhere.

## Main results

* `TauCeti.EpiTendsto.tendsto_of_mem_interior`: an epi-convergent sequence of eventually convex
  functions converges pointwise on the interior of the effective domain of the limit.
* `TauCeti.EpiTendsto.exists_dense_tendsto`: such a sequence converges pointwise on a dense
  set, even when the domain has empty interior.
* `TauCeti.epiTendsto_of_dense_tendsto` and `TauCeti.epiTendsto_iff_exists_dense_tendsto`:
  epi-convergence to a convex lower semicontinuous function whose domain has nonempty interior is
  pointwise convergence on a dense set.

## References

* R. T. Rockafellar and R. J.-B. Wets, *Variational Analysis*, Grundlehren 317, Springer,
  1998, Theorem 7.17 (pp. 252–253).
-/

public section

open Filter Set Topology

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {f : ℕ → E → EReal} {g : E → EReal} {x : E}

/-- An epi-convergent sequence of functions on a finite-dimensional real normed space
whose real epigraphs are eventually convex converges pointwise at every interior point of the
effective domain of the limit. -/
theorem EpiTendsto.tendsto_of_mem_interior (h : EpiTendsto f g)
    (hf : ∀ᶠ n in atTop, Convex ℝ {p : E × ℝ | f n p.1 ≤ p.2}) (hx : x ∈ interior {y | g y ≠ ⊤}) :
    Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  have hγ := epiTendsto_iff.1 h
  have hsup := (epiTendsto_iff_gammaLiminf_eq_and_gammaLimsup_eq.1 h).2
  obtain ⟨U, hU, M, hM⟩ := exists_mem_nhds_eventually_forall_le_of_mem_interior_gammaLimsup_lt_top
    (hf.mono fun _ hn ↦ hn.quasiconvexOn_of_convex_epigraph)
    (by simpa only [hsup, lt_top_iff_ne_top] using hx)
  obtain ⟨u, hu, hlim⟩ := hγ.exists_tendsto_limsup_le x
  refine tendsto_of_le_liminf_of_limsup_le (hγ.le_liminf tendsto_const_nhds)
    (EReal.le_of_forall_lt_iff_le.1 fun c hc ↦ ?_)
  obtain ⟨r, hxr, hrc⟩ := EReal.exists_between_coe_real hc
  obtain ⟨T, hT⟩ :=
    (eventually_forall_apply_add_lt_of_convex_epigraph (V := E) (M := M) hrc).exists
  -- `x` lies between the recovery point `u n` and the point `u n + T • (x - u n)` near `x`.
  have hw : Tendsto (fun n ↦ u n + T • (x - u n)) atTop (𝓝 x) := by
    simpa using hu.add (((tendsto_const_nhds (x := x)).sub hu).const_smul T)
  refine limsup_le_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_lt_of_limsup_lt (hlim.trans_lt hxr), hw.eventually_mem hU, hM, hf]
    with n hn hwn hMn hfn
  simpa only [add_sub_cancel] using (hT (f n) hfn (u n) (x - u n) hn.le (hMn _ hwn)).le

/-- An epi-convergent sequence on a finite-dimensional real normed space with eventually
convex real epigraphs converges pointwise to its epi-limit on a dense set. -/
theorem EpiTendsto.exists_dense_tendsto (h : EpiTendsto f g)
    (hf : ∀ᶠ n in atTop, Convex ℝ {p : E × ℝ | f n p.1 ≤ p.2}) :
    ∃ D : Set E, Dense D ∧ ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  refine ⟨interior {x | g x ≠ ⊤} ∪ {x | g x ≠ ⊤}ᶜ, fun x ↦ ?_, ?_⟩
  · rw [closure_union, closure_compl]
    by_cases hx : x ∈ interior {y | g y ≠ ⊤}
    · exact Or.inl (subset_closure hx)
    · exact Or.inr hx
  · rintro x (hx | hx)
    · exact h.tendsto_of_mem_interior hf hx
    · -- Where `g x = ⊤`, the liminf inequality along the constant sequence gives `f n x → ⊤`.
      rw [mem_compl_iff, mem_ofPred_eq, not_not] at hx
      rw [hx]
      refine tendsto_of_le_liminf_of_limsup_le ?_ le_top
      simpa only [hx] using (epiTendsto_iff.1 h).le_liminf (tendsto_const_nhds (x := x))

/-- Functions on a finite-dimensional real normed space with eventually convex real epigraphs
that converge on a dense set to a lower semicontinuous function `g` with convex real epigraph,
whose effective domain has nonempty interior, epi-converge to `g`. -/
theorem epiTendsto_of_dense_tendsto (hf : ∀ᶠ n in atTop, Convex ℝ {p : E × ℝ | f n p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgl : LowerSemicontinuous g)
    (hint : (interior {x | g x ≠ ⊤}).Nonempty) {D : Set E} (hD : Dense D)
    (hfD : ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x))) : EpiTendsto f g := by
  obtain ⟨x₀, hx₀⟩ := hint
  obtain ⟨B, hB⟩ := hg.exists_eventually_le_real_of_mem_interior hx₀
  have hsup := hg.gammaLimsup_le_of_dense_limsup_le (f := f) hB hD
    (fun x hx ↦ (hfD x hx).limsup_eq.le)
  obtain ⟨V, hV, M, hM⟩ := exists_mem_nhds_eventually_forall_le_of_mem_interior_gammaLimsup_lt_top
    (hf.mono fun _ hn ↦ hn.quasiconvexOn_of_convex_epigraph)
    (interior_mono (fun y hy ↦ (hsup y).trans_lt (lt_top_iff_ne_top.2 hy)) hx₀)
  refine epiTendsto_iff.2 ⟨fun x u hu ↦ ?_, gammaLimsup_le_iff.1 hsup⟩
  refine EReal.ge_of_forall_gt_iff_ge.1 fun c hc ↦ le_liminf_of_le (by isBoundedDefault) ?_
  obtain ⟨c₂, hc₂, hc₂x⟩ := EReal.exists_between_coe_real hc
  -- Pick `T` and a point `d` of `D` near `x + T⁻¹ • (x₀ - x)` with `c₂ < g d`, so that
  -- the homothety centred at `u n` eventually sends `d` into the bounded region near `x₀`.
  obtain ⟨T, hT, hTx, hcont⟩ := ((eventually_forall_apply_add_lt_of_convex_epigraph (V := E)
    (M := M) hc₂).and (eventually_mem_nhds_and_tendsto_homothety x₀ (hgl x c₂ hc₂x))).exists
  obtain ⟨d, hdD, hdg, hdV⟩ := hD.inter_nhds_nonempty
    (inter_mem hTx (hcont.eventually_mem (interior_mem_nhds.2 hV)))
  have hw : Tendsto (fun n ↦ u n + T • (d - u n)) atTop (𝓝 (x + T • (d - x))) :=
    hu.add ((tendsto_const_nhds.sub hu).const_smul T)
  filter_upwards [(hfD d hdD).eventually_const_lt hdg,
    hw.eventually_mem (isOpen_interior.mem_nhds hdV), hM, hf] with n hn hwn hMn hfn
  by_contra! hlt
  have := hT (f n) hfn (u n) (d - u n) hlt.le (hMn _ (interior_subset hwn))
  rw [add_sub_cancel] at this
  exact hn.not_gt this

/-- **Epi-convergence of convex functions is pointwise convergence on a dense set.** On a
finite-dimensional real normed space, let `f n` eventually have convex real epigraphs and let `g` be
lower semicontinuous with convex real epigraph and effective domain of nonempty interior. Then `f n`
epi-converges to `g` exactly when `f n x → g x` for every `x` of some dense set. -/
theorem epiTendsto_iff_exists_dense_tendsto
    (hf : ∀ᶠ n in atTop, Convex ℝ {p : E × ℝ | f n p.1 ≤ p.2})
    (hg : Convex ℝ {p : E × ℝ | g p.1 ≤ p.2}) (hgl : LowerSemicontinuous g)
    (hint : (interior {x | g x ≠ ⊤}).Nonempty) :
    EpiTendsto f g ↔
      ∃ D : Set E, Dense D ∧ ∀ x ∈ D, Tendsto (fun n ↦ f n x) atTop (𝓝 (g x)) := by
  exact ⟨fun h ↦ h.exists_dense_tendsto hf,
    fun ⟨D, hD, hfD⟩ ↦ epiTendsto_of_dense_tendsto hf hg hgl hint hD hfD⟩

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.Geometry.Manifold.SymmetricPower.Diagonal
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Topology.Covering.PowerSubstitution

/-!
# Puiseux parametrization of holomorphic curves in a symmetric power across the diagonal

Let `α` be a Hausdorff complex curve and `f : ℂ → Sym α n` a holomorphic curve in its symmetric
power. The *incidence correspondence* `{(t, z) | z ∈ f t}` of `f` is the pullback of the universal
divisor of `Sym α n × α`. Near a parameter `t₀` at which `f t₀` has no repeated point it is the
disjoint union of `n` holomorphic graphs (`TauCeti.exists_isOpen_mdifferentiableOn_ofFn_eq`). At a
parameter `w` where `f` meets the diagonal this description fails: points of `f t` collide at
`t = w`, and continuing them around `w` can permute them.

A cyclic substitution `t = w + τ ^ N` resolves this. Suppose that `f` meets the diagonal at no
parameter `t ≠ w` near `w`. This holds at every parameter for a curve on a preconnected set that
leaves the diagonal somewhere (`TauCeti.eventually_nodup_of_isPreconnected`). Then for `N = n!`
there are holomorphic maps `σ₀, …, σₙ₋₁` from a disc around `0` to `α` with

`f (w + τ ^ N) = {σ₀ τ, …, σₙ₋₁ τ}`,

counted with multiplicity, and pairwise distinct for `τ ≠ 0`
(`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial`). Thus the maps
`τ ↦ (w + τ ^ N, σₖ τ)` cover the incidence correspondence over a neighbourhood of `w` by
holomorphic discs, including its fibre over `w` itself. These discs are the local input for
normalizing the pulled-back universal divisor across the diagonal: near `w` its normalization is
the quotient of their disjoint union by the substitutions `τ ↦ ζ τ` with `ζ ^ N = 1`, which is
not constructed here. This normalization is the inverse construction in Lipshitz's
identification of holomorphic disks in `Sym^g(Σ)` with branched holomorphic curves in
`Σ × [0, 1] × ℝ`. For a holomorphic curve on an open preconnected set that leaves the diagonal
somewhere, the discs exist at every parameter
(`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial_of_isPreconnected`); its chart
coordinates are analytic there (`TauCeti.analyticAt_symChartAt_of_mdifferentiableOn`).

The proof reads `f` in the elementary-symmetric chart at `f w`. Each block of its coordinates is
the vector of lower coefficients of a monic polynomial, whose roots are the coordinates of the
points of `f t` in one of the disjoint patches around the distinct points of `f w`. Conversely, a
factorization of these block polynomials into linear factors recovers the tuple
(`TauCeti.eq_ofFn_of_monicOfCoeff_symOpenPartialHomeomorph_eq_prod`). The block polynomials have
analytic coefficients and, for `t ≠ w`, simple roots, so the Puiseux factorization after a power
substitution (`TauCeti.Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow`) splits
each of them into analytic linear factors on a full disc. A block has degree at most `n`, so the
single exponent `n!` serves all blocks.

## Main results

* `TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial`: the Puiseux parametrization at
  a parameter where the curve meets the diagonal only there.
* `TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial_of_isPreconnected`: the Puiseux
  parametrization at every parameter of a holomorphic curve on an open preconnected set that leaves
  the diagonal somewhere.

## References

* R. Lipshitz, *A cylindrical reformulation of Heegaard Floer homology*, Geom. Topol. **10**
  (2006), 955–1097, §13 (the tautological correspondence between holomorphic disks in `Sym^g(Σ)`
  and holomorphic curves in `Σ × [0, 1] × ℝ`).
* S. McCallum, A. Parusiński, L. Paunescu, *Validity proof of Lazard's method for CAD
  construction*, J. Symbolic Comput. **92** (2019), 52–69, §4 (Puiseux factorization with
  parameters).
-/

public section

open Filter Function Metric Polynomial Set
open scoped Manifold Topology

namespace TauCeti

/-! ### Holomorphic curves across the diagonal -/

section Curve

variable {α : Type*} [TopologicalSpace α] [T2Space α] [ChartedSpace ℂ α] [IsManifold 𝓘(ℂ) 1 α]
  {n : ℕ} {f : ℂ → Sym α n}

/-- **Puiseux parametrization across the diagonal.** Let `f` be a curve in the symmetric power of a
Hausdorff complex curve `α`, continuous at `w` and with analytic coordinates at `w` in the chart
at `f w`. Suppose that `f t` has no repeated point for `t ≠ w` near `w`. Then there are `r > 0`
and holomorphic maps `σ k` from the disc of radius `r` around `0` to `α` such that, for every `τ`
in the disc, `f (w + τ ^ n!)` consists of the points `σ k τ`, counted with multiplicity, and these
points are pairwise distinct when `τ ≠ 0`. -/
theorem exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnd : ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup) :
    ∃ r > 0, ∃ σ : Fin n → ℂ → α, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (σ k) (ball 0 r)) ∧
      ∀ τ ∈ ball (0 : ℂ) r, Sym.ofFn (fun k => σ k τ) = f (w + τ ^ n.factorial) ∧
        (τ ≠ 0 → Injective fun k => σ k τ) := by
  obtain ⟨V, m, hm, hVo, hVsub, hVdisj, e, hp, hΦ⟩ := symChartAt_spec (K := ℂ) (f w)
  have hws := mem_symChartAt_source (K := ℂ) (f w)
  rw [hΦ] at ha hws
  set Φ := symOpenPartialHomeomorph (fun i : ↥(symChartSupport (f w)) => chartAt ℂ (i : α))
    V m hm hVo hVsub hVdisj e hp
  -- a disc around `w` on which `f` stays in the chart, has analytic coordinates and meets the
  -- diagonal at most at `w`
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hf.eventually_mem (Φ.open_source.mem_nhds hws)).and
      (ha.eventually_analyticAt.and (eventually_nhdsWithin_iff.1 hnd)))
  have hshift (x : ℂ) (hx : x ∈ ball (0 : ℂ) R) : w + x ∈ ball w R := by
    simpa [mem_ball, dist_eq_norm] using hx
  -- a substituted radius that fits the exponent `n!`
  set N := n.factorial
  set R' := min R 1 / 2 with hR'def
  have hR' : 0 < R' := by positivity
  have hfit : R' ^ N ≤ R :=
    (pow_le_of_le_one hR'.le (by linarith [min_le_right R 1]) n.factorial_ne_zero).trans
      (by linarith [min_le_left R 1])
  have hpow : MapsTo (· ^ N) (ball (0 : ℂ) R') (ball 0 R) :=
    mapsTo_pow_ball_zero n.factorial_ne_zero hfit
  -- each block polynomial splits into analytic linear factors after the substitution
  have hblock (i : ↥(symChartSupport (f w))) :=
    Polynomial.exists_analyticOnNhd_prod_X_sub_C_add_pow
      (F := fun t => Polynomial.monicOfCoeff fun k : Fin (m i) => Φ (f t) (e ⟨i, k⟩))
      (fun j hj t ht => by
        simpa only [Polynomial.coeff_monicOfCoeff _ ⟨j, hj⟩] using
          analyticAt_pi_iff.1 (hball t ht).2.1 _)
      (fun _ _ => Polynomial.monic_monicOfCoeff _) (fun _ _ => Polynomial.natDegree_monicOfCoeff _)
      (fun t ht hne => by
        -- off `w` the tuple has no repeated point, so each block polynomial is separable
        have hnodup := (hball t ht).2.2 hne
        rw [nodup_iff_prod_discr_monicOfCoeff_symOpenPartialHomeomorph_ne_zero _ V m hm hVo hVsub
          hVdisj e hp (hball t ht).1] at hnodup
        exact (Polynomial.monic_monicOfCoeff _).discr_ne_zero_iff.1
          (Finset.prod_ne_zero_iff.1 hnodup i (Finset.mem_univ i)))
      n.factorial_ne_zero hfit (Nat.factorial_dvd_factorial
        (hm ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)))
  choose r hr hfac _ using hblock
  -- the factors read the tuple off as points of the patches
  have hread (τ : ℂ) (hτ : τ ∈ ball (0 : ℂ) R') :=
    eq_ofFn_of_monicOfCoeff_symOpenPartialHomeomorph_eq_prod _ V m hm hVo hVsub hVdisj e hp
      (hball _ (hshift _ (hpow hτ))).1 (fun i j => r i j τ) (fun i => hfac i τ hτ)
  refine ⟨R', hR', fun k τ => (chartAt ℂ ((e.symm k).1 : α)).symm
      (r (e.symm k).1 (e.symm k).2 τ), fun k => ?_,
    fun τ hτ => ⟨(hread τ hτ).2.symm, fun hτ0 => ?_⟩⟩
  · refine (mdifferentiableOn_atlas_symm (chart_mem_atlas ℂ _)).comp
      (mdifferentiableOn_iff_differentiableOn.2 (hr _ _).differentiableOn)
      fun τ hτ => ?_
    obtain ⟨x, hx, hxr⟩ := (hread τ hτ).1 (e.symm k).1 (e.symm k).2
    rw [mem_preimage, ← hxr]
    exact (chartAt ℂ _).map_source (hVsub _ hx)
  · have hne : w + τ ^ N ≠ w := fun h => pow_ne_zero N hτ0 (by simpa using h)
    have hnodup := (hball _ (hshift _ (hpow hτ))).2.2 hne
    rw [(hread τ hτ).2] at hnodup
    exact Sym.nodup_coe_ofFn_iff.1 hnodup

/-- **Puiseux parametrization of a holomorphic curve leaving the diagonal.** Let `f` be
holomorphic on an open preconnected set `U` for the elementary-symmetric charts of `Sym α n`, with
`f t` free of repeated points for some `t ∈ U`. Then at every `w ∈ U` there are `r > 0` and
holomorphic maps `σ k` from the disc of radius `r` around `0` to `α` such that, for every `τ` in
the disc, `f (w + τ ^ n!)` consists of the points `σ k τ`, counted with multiplicity, pairwise
distinct when `τ ≠ 0`. -/
theorem exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial_of_isPreconnected {U : Set ℂ}
    (hUo : IsOpen U) (hU : IsPreconnected U)
    (hf : letI := symChartedSpace (K := ℂ) (α := α) (n := n)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (hnodup : ∃ t ∈ U, (f t : Multiset α).Nodup) {w : ℂ} (hw : w ∈ U) :
    ∃ r > 0, ∃ σ : Fin n → ℂ → α, (∀ k, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (σ k) (ball 0 r)) ∧
      ∀ τ ∈ ball (0 : ℂ) r, Sym.ofFn (fun k => σ k τ) = f (w + τ ^ n.factorial) ∧
        (τ ≠ 0 → Injective fun k => σ k τ) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have hcont (t : ℂ) (ht : t ∈ U) : ContinuousAt f t :=
    hf.continuousOn.continuousAt (hUo.mem_nhds ht)
  have han (t : ℂ) (ht : t ∈ U) := analyticAt_symChartAt_of_mdifferentiableOn hUo hf ht
  exact exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial (hcont w hw) (han w hw)
    (eventually_nodup_of_isPreconnected hU hcont (fun t ht _ => han t ht) hnodup hw)

end Curve

end TauCeti

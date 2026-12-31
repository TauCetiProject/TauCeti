/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.BumpFunction.Basic
public import TauCeti.Analysis.PDE.Viscosity.SecondOrder
public import TauCeti.Topology.Semicontinuity.RelaxedLimit
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.LocalExtr.StrictContact
import TauCeti.Analysis.Calculus.SecondDerivative

/-!
# Half-relaxed limits of monotone schemes

A *scheme* for the equation `F(x, u, Du, D²u) = 0` on a set `K` is a family of functions
`S i x r w` of a point `x ∈ K`, a value `r` at `x` and a function `w`, with approximate solutions
`w i` given by `S i x (w i x) (w i) = 0` on `K`, or approximate subsolutions, with `≤`, and
supersolutions, with `≥`. The index `i` runs along a nontrivial filter `l`. For step size `h`
this is `𝓝[>] 0`. Barles and Souganidis showed that the half-relaxed limits of the `w i` are a
viscosity subsolution and a viscosity supersolution of the equation if the scheme is

* *monotone*: `S i x r w` is nonincreasing in `w`;
* *stable*: the `w i` are bounded on `K`, uniformly in `i`;
* *consistent*: for smooth `φ`, the numbers `S i y (φ y + ξ) (φ + ξ)` have, as `y → x` in `K` and
  `ξ → 0`, a lower limit that is at least `F(x, φ, Dφ, D²φ)` at `x`, for the subsolution, and an
  upper limit that is at most `F(x, φ, Dφ, D²φ)`, for the supersolution. The two halves may be used
  with different operators, for example the lower and upper semicontinuous envelopes of a
  discontinuous operator.

The `w i` are functions on `K` rather than on a finite grid, and they are not assumed to be
continuous, so `w i - φ` need not attain its supremum. Approximate maxima serve instead, for which
one assumes that, for each sufficiently late `i`, the maps `r ↦ S i x r (w i)` indexed by `x ∈ K`
are equicontinuous. A common Lipschitz bound for each such `i` suffices.

The set `K` is locally compact, for instance compact, open or closed in a finite-dimensional
space, and the space `E` has smooth bump functions, as finite-dimensional and inner product spaces
do. Bounds and semicontinuity of the half-relaxed limits are in
`TauCeti.Topology.Semicontinuity.RelaxedLimit`.

## Main statements

* `Filter.Eventually.isViscositySubsolutionOn_upperRelaxedLimit` gives the viscosity
  subsolution property of the upper half-relaxed limit.
* `Filter.Eventually.isViscositySupersolutionOn_lowerRelaxedLimit` gives the viscosity
  supersolution property of the lower half-relaxed limit.

## Provenance

The statements and the outline of the proof follow `NASC/ViscositySolutions/MonotoneSchemes.lean` of
B. Braams, `lean-NASC` (<https://github.com/bjbraams/lean-NASC>), Apache-2.0, which treats
continuous solutions on compact sets by sequences. Approximate maxima, general filters and general
normed spaces are not in that source.

## References

* G. Barles and P. E. Souganidis, *Convergence of approximation schemes for fully nonlinear second
  order equations*, Asymptotic Analysis 4 (1991), 271–283, Theorem 2.1.
* M. Neilan, A. J. Salgado and W. Zhang, *Numerical analysis of strongly nonlinear PDEs*, Acta
  Numerica 26 (2017), Theorem 3.7.
-/

public section

open Filter Metric Set TopologicalSpace
open scoped ContDiff Topology

open TauCeti

namespace Filter.Eventually

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {F : E → ℝ → (E →L[ℝ] ℝ) → (E →L[ℝ] E →L[ℝ] ℝ) → ℝ} {K : Set E}

variable {ι : Type*} {l : Filter ι} {S : ι → E → ℝ → (E → ℝ) → ℝ} {w : ι → E → ℝ} {C : ℝ}

/-- **The upper half-relaxed limit of a monotone scheme is a subsolution** (Barles–Souganidis). Let
`w i` be subsolutions, uniformly bounded on a locally compact set `K`, of a monotone scheme `S i`
that is equicontinuous in the value at `w i`. If the lower limit of the scheme on smooth
functions is at least `F`, then the upper half-relaxed limit of the `w i` is a viscosity subsolution
of `F(x, u, Du, D²u) = 0` on `K`. Here `l` is nontrivial and the real normed
space `E` admits smooth bump functions. -/
theorem isViscositySubsolutionOn_upperRelaxedLimit [HasContDiffBump E]
    [WeaklyLocallyCompactSpace K] [l.NeBot]
    (hmono : ∀ᶠ i in l, ∀ x ∈ K, ∀ (r : ℝ) (v w : E → ℝ), (∀ y ∈ K, v y ≤ w y) →
      S i x r w ≤ S i x r v)
    (hequi : ∀ᶠ i in l, Equicontinuous fun (x : K) (r : ℝ) ↦ S i x r (w i))
    (hsub : ∀ᶠ i in l, ∀ x ∈ K, S i x (w i x) (w i) ≤ 0)
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, |w i x| ≤ C)
    (hcons : ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      ∀ c < F x (φ x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x),
        ∀ᶠ p in l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ)),
          c < S p.1 p.2.1 (φ p.2.1 + p.2.2) fun y ↦ φ y + p.2.2) :
    IsViscositySubsolutionOn F K (upperRelaxedLimit l w K) := by
  refine ⟨fun x₀ hx₀ φ hφ hmax ↦ ?_⟩
  obtain ⟨ψ, hψc, hψx, hψ', hψ'', t, _, htc, hψt, hψlt⟩ :=
    hmax.exists_contDiff_strictContact hx₀ hφ (C + 1)
  rw [← hψx, ← hψ', ← hψ'']
  by_contra! hpos
  obtain ⟨c, hc, hcF⟩ := exists_between hpos
  -- For `i` along `l`, `x` near `x₀` and small `ξ`, the scheme at `ψ + ξ` is at least `c > 0`.
  obtain ⟨p, hp, q, hq, hpq⟩ := eventually_prod_iff.1 (hcons x₀ hx₀ ψ hψc c hcF)
  obtain ⟨a, ha, b, hb, hab⟩ := eventually_prod_iff.1 hq
  obtain ⟨η, hη, hηb⟩ := Metric.eventually_nhds_iff.1 hb
  obtain ⟨i, ⟨ξ, hξ, hdom, happrox⟩, hpi, hmi, hei, hsi, hbi⟩ :=
    ((hψc.continuous.continuousOn.frequently_exists_approx_max_of_upperRelaxedLimit
      hx₀ hbound hψx htc hψt hψlt ha hη).and_eventually
      (hp.and (hmono.and (hequi.and (hsub.and hbound))))).exists
  -- Both values lie in a fixed compact interval if the approximation error is below one.
  let I := Icc (-C - 1) (C + 1)
  have hu := CompactSpace.uniformEquicontinuous_of_equicontinuous
    ((equicontinuous_restrict_iff _).2 (hei.equicontinuousOn I))
  obtain ⟨δ, hδ, hS⟩ := Metric.uniformEquicontinuous_iff.1 hu c hc
  obtain ⟨x, ⟨hx, hxO⟩, hxδ⟩ := happrox (min δ 1) (lt_min hδ one_pos)
  obtain ⟨hd, h1⟩ := lt_min_iff.mp hxδ
  have hw := abs_le.mp (hbi x hx)
  have hwI : w i x ∈ I := ⟨by linarith, by linarith⟩
  have hψI : ψ x + ξ ∈ I := by
    obtain ⟨hl, hr⟩ := abs_lt.mp h1
    exact ⟨by linarith, by linarith⟩
  have h₁ := hpq hpi (hab hxO (hηb (by simpa using hξ)))
  have h₂ := hmi x hx (ψ x + ξ) (w i) (fun y ↦ ψ y + ξ) hdom
  have h₃ : dist (S i x (ψ x + ξ) (w i)) (S i x (w i x) (w i)) < c :=
    hS ⟨_, hψI⟩ ⟨_, hwI⟩ (by simpa only [Subtype.dist_eq, Real.dist_eq] using hd) ⟨x, hx⟩
  rw [Real.dist_eq] at h₃
  linarith [(abs_lt.1 h₃).2, hsi x hx]

/-- **The lower half-relaxed limit of a monotone scheme is a supersolution** (Barles–Souganidis).
Let `w i` be supersolutions, uniformly bounded on a locally compact set `K`, of a monotone scheme
`S i` that is equicontinuous in the value at `w i`. If the upper limit of the scheme on smooth
functions is at most `F`, then the lower half-relaxed limit of the `w i` is a viscosity
supersolution of `F(x, u, Du, D²u) = 0` on `K`. Here `l` is nontrivial and the real normed
space `E` admits smooth bump functions. -/
theorem isViscositySupersolutionOn_lowerRelaxedLimit [HasContDiffBump E]
    [WeaklyLocallyCompactSpace K] [l.NeBot]
    (hmono : ∀ᶠ i in l, ∀ x ∈ K, ∀ (r : ℝ) (v w : E → ℝ), (∀ y ∈ K, v y ≤ w y) →
      S i x r w ≤ S i x r v)
    (hequi : ∀ᶠ i in l, Equicontinuous fun (x : K) (r : ℝ) ↦ S i x r (w i))
    (hsup : ∀ᶠ i in l, ∀ x ∈ K, 0 ≤ S i x (w i x) (w i))
    (hbound : ∀ᶠ i in l, ∀ x ∈ K, |w i x| ≤ C)
    (hcons : ∀ x ∈ K, ∀ φ : E → ℝ, ContDiff ℝ ∞ φ →
      ∀ c > F x (φ x) (fderiv ℝ φ x) (fderiv ℝ (fderiv ℝ φ) x),
        ∀ᶠ p in l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ)),
          S p.1 p.2.1 (φ p.2.1 + p.2.2) (fun y ↦ φ y + p.2.2) < c) :
    IsViscositySupersolutionOn F K (lowerRelaxedLimit l w K) := by
  rw [← isViscositySubsolutionOn_neg_iff]
  simp only [← upperRelaxedLimit_neg]
  -- The functions `-w i` solve the scheme `-S i x (-r) (-v)`, which is consistent with
  -- `-F x (-r) (-p) (-X)`.
  refine isViscositySubsolutionOn_upperRelaxedLimit (C := C)
    (S := fun i x r v ↦ -S i x (-r) (fun y ↦ -v y)) ?_ ?_ ?_ ?_ fun x hx φ hφ c hc ↦ ?_
  · filter_upwards [hmono] with i hi x hx r v v' hv
    exact neg_le_neg (hi x hx _ _ _ fun y hy ↦ neg_le_neg (hv y hy))
  · filter_upwards [hequi] with i hi r
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := Metric.equicontinuousAt_iff.mp (hi (-r)) ε hε
    refine ⟨δ, hδ, fun r' hr x ↦ ?_⟩
    simpa only [neg_neg, dist_neg_neg] using h (-r') (by rwa [dist_neg_neg]) x
  · filter_upwards [hsup] with i hi x hx
    simpa using hi x hx
  · simpa only [abs_neg] using hbound
  · have h := hcons x hx (-φ) hφ.neg (-c)
      (by simpa only [Pi.neg_apply, fderiv_fderiv_neg, fderiv_neg] using lt_neg.1 hc)
    have hneg : Tendsto (fun p : ι × E × ℝ ↦ (p.1, p.2.1, -p.2.2))
        (l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ))) (l ×ˢ (𝓝[K] x ×ˢ 𝓝 (0 : ℝ))) :=
      tendsto_id.prodMap (tendsto_id.prodMap (by simpa using tendsto_neg (0 : ℝ)))
    filter_upwards [hneg.eventually h] with p hp
    simpa only [Pi.neg_apply, neg_add] using lt_neg.1 hp

end Filter.Eventually

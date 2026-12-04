/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.SymmetricPower.Manifold
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import TauCeti.Analysis.Complex.RootsOfUnity.Branches
import TauCeti.Analysis.Polynomial.Puiseux.Monic
import TauCeti.Geometry.Manifold.SymmetricPower.Diagonal
import TauCeti.Geometry.Manifold.SymmetricPower.Incidence
import TauCeti.Topology.Covering.PowerSubstitution

/-!
# Puiseux parametrization and normalization of holomorphic curves in a symmetric power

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
holomorphic discs, including its fibre over `w` itself. For a holomorphic curve on an open
preconnected set that leaves the diagonal somewhere, the discs exist at every parameter
(`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial_of_isPreconnected`); its chart
coordinates are analytic there (`TauCeti.analyticAt_symChartAt_of_mdifferentiableOn`).

**Normalization.** These discs overlap: the rotation `τ ↦ c τ` by `c = e^(2πi/N)` fixes
`w + τ ^ N`, so it permutes the maps, `σ_(π k) τ = σ_k (c τ)` for a permutation `π` of the labels
(`TauCeti.exists_perm_pow_apply_eq_of_map_eq`). A cycle of `π` of length `k` gives one branch of
the normalization of the pulled-back universal divisor at `w`: its maps are invariant under the
`(N / k)`-th roots of unity, so they descend through `τ ↦ τ ^ (N / k)` to one holomorphic map `v`
on a disc (`TauCeti.mdifferentiableOn_descendPow`), and `τ ↦ (w + τ ^ k, v τ)` is injective. The
branches of distinct cycles meet only over `w`, and the ramification orders `k` sum to `n`
(`TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots`). So near `w` the normalization
of the incidence correspondence is a disjoint union of discs, mapped to it by these branches.
This normalization is the inverse construction in Lipshitz's identification of holomorphic disks
in `Sym^g(Σ)` with branched holomorphic curves in `Σ × [0, 1] × ℝ`.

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
* `TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots`: the local normalization of the
  incidence correspondence at a parameter where the curve meets the diagonal only there, by
  injective holomorphic branches with ramification orders summing to `n`.
* `TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots_of_isPreconnected`: the same at
  every parameter of a holomorphic curve on an open preconnected set that leaves the diagonal
  somewhere.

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

/-- The setting of the normalization branches: for `N = n!` there are holomorphic maps `u i` on a
disc `ball 0 ρ`, `0 < ρ ≤ 1`, listing the points of `f (w + ζ ^ N)`, distinct off the centre, and a
permutation `σ` of their labels through which the rotation `ζ ↦ c ζ` by a primitive `N`-th root of
unity `c` acts: `u_(σʲ i)(ζ) = u_i(cʲ ζ)`. -/
private theorem exists_perm_mdifferentiableOn_branches {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnd : ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup) :
    ∃ ρ > 0, ρ ≤ 1 ∧ ∃ c : ℂ, IsPrimitiveRoot c n.factorial ∧
      ∃ (u : Fin n → ℂ → α) (σ : Equiv.Perm (Fin n)),
      (∀ i, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (u i) (ball 0 ρ)) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ,
        (f (w + ζ ^ n.factorial) : Multiset α) = Finset.univ.val.map fun i => u i ζ) ∧
      (∀ ζ ∈ ball (0 : ℂ) ρ, ζ ≠ 0 → Injective fun i => u i ζ) ∧
      ∀ j i, ∀ ζ ∈ ball (0 : ℂ) ρ, u ((σ ^ j) i) ζ = u i (c ^ j * ζ) := by
  obtain ⟨r, hr, u, hud, hu⟩ := exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial hf ha hnd
  set N := n.factorial
  have hN : N ≠ 0 := n.factorial_ne_zero
  set ρ := min r 1
  have hρ : 0 < ρ := lt_min hr one_pos
  have hρr : ball (0 : ℂ) ρ ⊆ ball 0 r := ball_subset_ball (min_le_left _ _)
  have hroots (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) :
      (f (w + ζ ^ N) : Multiset α) = Finset.univ.val.map fun i => u i ζ := by
    rw [← (hu ζ (hρr hζ)).1, Sym.coe_ofFn, Fin.univ_val_map]
  have hinj (ζ : ℂ) (hζ : ζ ∈ ball (0 : ℂ) ρ) (hζ0 : ζ ≠ 0) : Injective fun i => u i ζ :=
    (hu ζ (hρr hζ)).2 hζ0
  -- the `N`-th power of `c ζ` is that of `ζ`, so rotation by `c` does not change `f (w + ζ ^ N)`
  have hc := Complex.isPrimitiveRoot_exp N hN
  have hcn : ‖Complex.exp (2 * Real.pi * Complex.I / N)‖ = 1 := hc.norm'_eq_one hN
  obtain ⟨σ, hσ⟩ := exists_perm_pow_apply_eq_of_map_eq hρ hcn
    (fun i => (hud i).continuousOn.mono hρr) hinj fun ζ hζ => by
      rw [← hroots ζ hζ, ← hroots _ (by simpa [hcn] using hζ), mul_pow, hc.pow_eq_one, one_mul]
  exact ⟨ρ, hρ, min_le_right _ _, _, hc, u, σ, fun i => (hud i).mono hρr, hroots, hinj, hσ⟩

/-- **Local normalization of the incidence correspondence across the diagonal.** Let `f` be a
curve in the symmetric power of a Hausdorff complex curve `α`, continuous at `w` and with analytic
coordinates at `w` in the chart at `f w`, such that `f t` has no repeated point for `t ≠ w` near
`w`. Then near `w` the incidence correspondence `{(t, z) | z ∈ f t}` is parametrized by finitely
many holomorphic branches `τ ↦ (w + τ ^ kₐ, vₐ τ)` on a disc `ball 0 δ`, with ramification orders
`kₐ ≥ 1` summing to `n`:

* for `s` in a disc `ball 0 ε`, `f (w + s)` consists, with multiplicity, of the values `vₐ τ` at
  the `kₐ`-th roots `τ` of `s`, over all branches `a`, and these roots lie in `ball 0 δ`;
* each `vₐ` is holomorphic on `ball 0 δ`, and `vₐ τ` is a point of `f (w + τ ^ kₐ)`;
* each branch `τ ↦ (τ ^ kₐ, vₐ τ)` is injective on `ball 0 δ`, and the branches of distinct `a`
  meet only over `s = 0`.

So the disjoint union of the discs, mapped by `τ ↦ (w + τ ^ kₐ, vₐ τ)`, is the normalization of
the incidence correspondence over a neighbourhood of `w`, and `kₐ` is the number of points of
`f t` that come together at `t = w` along the branch `a`. The branches are the cycles of the
rotation `τ ↦ e^(2πi/n!) τ` on the `n` maps of
`TauCeti.exists_pos_mdifferentiableOn_ofFn_eq_add_pow_factorial`. -/
theorem exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots {w : ℂ} (hf : ContinuousAt f w)
    (ha : AnalyticAt ℂ (fun t => symChartAt (K := ℂ) (f w) (f t)) w)
    (hnd : ∀ᶠ t in 𝓝[≠] w, (f t : Multiset α).Nodup) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (v : ι → ℂ → α), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ ∑ a, k a = n ∧
      (∀ s ∈ ball (0 : ℂ) ε, (f (w + s) : Multiset α) = ∑ a, (nthRoots (k a) s).map (v a)) ∧
      (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ τ ∈ nthRoots (k a) s, τ ∈ ball (0 : ℂ) δ) ∧
      (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v a) (ball 0 δ)) ∧
      (∀ a, ∀ τ ∈ ball (0 : ℂ) δ, v a τ ∈ f (w + τ ^ k a)) ∧
      (∀ a, InjOn (fun τ => (τ ^ k a, v a τ)) (ball 0 δ)) ∧
      (∀ a a', a ≠ a' → ∀ τ ∈ ball (0 : ℂ) δ, ∀ τ' ∈ ball (0 : ℂ) δ, τ ≠ 0 →
        (τ ^ k a, v a τ) ≠ (τ' ^ k a', v a' τ')) := by
  classical
  set N := n.factorial
  have hN : N ≠ 0 := n.factorial_ne_zero
  have : NeZero N := ⟨hN⟩
  obtain ⟨ρ, hρ, hρ1, c, hc, u, σ, hud, hroots, hinj, hσ⟩ :=
    exists_perm_mdifferentiableOn_branches hf ha hnd
  -- the branches of the normalization are the descents of the `u i` along the cycles of `σ`
  have hper (i : Fin n) := minimalPeriod_dvd_and_pos_and_div_ne_zero hρ hc hN hσ hinj i
  have (i : Fin n) : NeZero (N / minimalPeriod σ i) := ⟨(hper i).2.2⟩
  set δ := ρ ^ N
  have hδ : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ hρ.le hρ1
  refine ⟨Quotient (Equiv.Perm.SameCycle.setoid σ), inferInstance,
    fun q => minimalPeriod σ q.out, fun q => descendPow (N / minimalPeriod σ q.out) (u q.out),
    δ ^ (n + 1), by positivity, δ, hδ, fun q => (hper q.out).2.1, ?_, fun s hs => ?_,
    fun q s hs τ hτ => ?_, fun q => ?_, fun q τ hτ => ?_, fun q => ?_,
    fun q q' hqq' τ hτ τ' hτ' hτ0 => ?_⟩
  · -- the ramification orders are the lengths of the cycles of `σ`, which partition the labels
    simpa using σ.sum_quotient_sameCycle_sum_range fun _ => (1 : ℕ)
  · -- each `s` near `0` is `ζ ^ N` for some `ζ ∈ ball 0 ρ`
    have hs' : s ∈ (· ^ N) '' ball (0 : ℂ) ρ := by
      rw [image_pow_ball hρ.le]
      exact ball_subset_ball (pow_le_of_le_one hδ.le hδ1 (Nat.succ_ne_zero n)) hs
    obtain ⟨ζ, hζ, rfl⟩ := hs'
    rw [hroots ζ hζ]
    exact map_univ_eq_sum_map_nthRoots_descendPow hρ hc hN hσ hinj hζ
  · -- a `k`-th root of `s ∈ ball 0 δ ^ (n + 1)`, `k ≤ n`, lies in `ball 0 δ`
    have hk0 := (hper q.out).2.1
    rw [mem_nthRoots hk0] at hτ
    rw [mem_ball_zero_iff] at hs ⊢
    rw [← hτ, norm_pow] at hs
    exact (pow_lt_pow_iff_left₀ (norm_nonneg τ) hδ.le hk0.ne').1
      (hs.trans_le (pow_le_pow_of_le_one hδ.le hδ1
        (minimalPeriod_le_card.trans_eq (Fintype.card_fin n) |>.trans n.le_succ)))
  · -- the descent of a holomorphic invariant branch is holomorphic
    have h := mdifferentiableOn_descendPow isOpen_ball (hud q.out)
      fun ζ hζ ξ => apply_rootsOfUnity_smul_eq_of_apply_pow_eq hρ hc hN hσ hinj q.out hζ ξ
    rw [image_pow_ball hρ.le] at h
    exact h.mono (ball_subset_ball (pow_le_pow_of_le_one hρ.le hρ1 (Nat.div_le_self N _)))
  · obtain ⟨ζ, hζ, -, hτk, hvζ⟩ := exists_pow_eq_and_descendPow_eq hρ hρ1 hc hN hσ hinj q.out hτ
    dsimp only
    rw [hvζ, hτk, ← Sym.mem_coe, hroots ζ hζ]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ_val _)
  · -- injectivity of a single branch, and disjointness of distinct branches off the centre
    exact injOn_pow_descendPow hρ hρ1 hc hN hσ hinj q.out
  · exact pow_descendPow_ne_of_not_sameCycle hρ hρ1 hc hN hσ hinj
      (fun h => hqq' (Quotient.out_equiv_out.1 h.symm)) hτ hτ' hτ0

/-- **Local normalization of a holomorphic curve leaving the diagonal.** Let `f` be holomorphic on
an open preconnected set `U` for the elementary-symmetric charts of `Sym α n`, with `f t` free of
repeated points for some `t ∈ U`. Then at every `w ∈ U` the incidence correspondence of `f` is
parametrized near `w` by the normalization branches of
`TauCeti.exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots`. -/
theorem exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots_of_isPreconnected {U : Set ℂ}
    (hUo : IsOpen U) (hU : IsPreconnected U)
    (hf : letI := symChartedSpace (K := ℂ) (α := α) (n := n)
      MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ, Fin n → ℂ) f U)
    (hnodup : ∃ t ∈ U, (f t : Multiset α).Nodup) {w : ℂ} (hw : w ∈ U) :
    ∃ (ι : Type) (_ : Fintype ι) (k : ι → ℕ) (v : ι → ℂ → α), ∃ ε > 0, ∃ δ > 0,
      (∀ a, 0 < k a) ∧ ∑ a, k a = n ∧
      (∀ s ∈ ball (0 : ℂ) ε, (f (w + s) : Multiset α) = ∑ a, (nthRoots (k a) s).map (v a)) ∧
      (∀ a, ∀ s ∈ ball (0 : ℂ) ε, ∀ τ ∈ nthRoots (k a) s, τ ∈ ball (0 : ℂ) δ) ∧
      (∀ a, MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) (v a) (ball 0 δ)) ∧
      (∀ a, ∀ τ ∈ ball (0 : ℂ) δ, v a τ ∈ f (w + τ ^ k a)) ∧
      (∀ a, InjOn (fun τ => (τ ^ k a, v a τ)) (ball 0 δ)) ∧
      (∀ a a', a ≠ a' → ∀ τ ∈ ball (0 : ℂ) δ, ∀ τ' ∈ ball (0 : ℂ) δ, τ ≠ 0 →
        (τ ^ k a, v a τ) ≠ (τ' ^ k a', v a' τ')) := by
  let := symChartedSpace (K := ℂ) (α := α) (n := n)
  have hcont (t : ℂ) (ht : t ∈ U) : ContinuousAt f t :=
    hf.continuousOn.continuousAt (hUo.mem_nhds ht)
  have han (t : ℂ) (ht : t ∈ U) := analyticAt_symChartAt_of_mdifferentiableOn hUo hf ht
  exact exists_mdifferentiableOn_coe_add_eq_sum_map_nthRoots (hcont w hw) (han w hw)
    (eventually_nodup_of_isPreconnected hU hcont (fun t ht _ => han t ht) hnodup hw)

end Curve

end TauCeti

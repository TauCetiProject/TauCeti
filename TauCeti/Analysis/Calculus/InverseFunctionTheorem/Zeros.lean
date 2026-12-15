/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UniformSpace.HeineCantor
public import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
public import TauCeti.Analysis.Calculus.InverseFunctionTheorem.Family
public import TauCeti.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Data.Set.Card
import TauCeti.Data.Set.Pairwise

/-!
# Persistence and count of nondegenerate zeros

This file proves the stability of nondegenerate zeros, and of their number in a compact set, in
two settings: under a single `C¹`-small perturbation, quantitatively, and along families of maps
converging in `C¹` along a filter.

## `C¹`-small perturbations

Let `f : E → F` be a map between Banach spaces and `K ⊆ E` compact. Call a zero `x` of `f` in `K`
*nondegenerate* if `x` is an interior point of `K` and the derivative of `f` at `x` is invertible.
If every zero of a map continuous on `K` has invertible derivative, there are only finitely many
zeros in `K` (`IsCompact.finite_inter_preimage_of_isInvertible_fderiv`). If `f` is continuous on
`K`, all its zeros in `K` are nondegenerate and its derivative is continuous at each of them, then
these zeros persist under perturbations that are small in `C¹` on `K`: every such perturbation `g`
again has only nondegenerate zeros in `K`, and they correspond bijectively to those of `f`, each
moving by an arbitrarily small distance. In particular the number of zeros in `K` does not change.

This is how a count of transverse intersection points is shown to be locally constant along a
family of maps. For instance, near an intersection point of a map `u` with a codimension-two
submanifold `D` cut out near that point as `{φ = 0}` by a submersion `φ`, the nearby intersection
points of `u` with `D` are the zeros of `φ ∘ u`, and transversality of `u` to `D` makes them
nondegenerate. For a continuous family of maps whose derivatives also vary continuously, the
number of nondegenerate zeros in `K` is locally constant in the parameter, hence constant over a
connected parameter space, as long as every member of the family has only nondegenerate zeros in
`K`.

The local step is a quantitative inverse function theorem
(`ContinuousLinearMap.IsInvertible.exists_eq_zero_perturbation`, applied to `D := fderiv 𝕜 f`):
near a point where the derivative of `f` is continuous and invertible, a map whose derivative
stays close to that of `f` on a small closed ball, and which is small at the centre, has exactly
one zero in the ball, and that zero is nondegenerate, at distance from the centre linearly
controlled by the value there. It rests on Mathlib's local surjectivity and injectivity of maps
approximating a linear equivalence, through
`ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le`. The persistence of a nondegenerate
critical point, `TauCeti.IsNondegenerateCriticalPoint.exists_criticalPoint_perturbation`, is the
case `D := fderiv ℝ (fderiv ℝ h)`. Away from the zeros of `f`, the norm of `f` is bounded below on
the compact remainder of `K`, so a uniformly close `g` has no zeros there.

## Converging families

A solution `x₀` of `Φ₀ x = y` for a `C¹` map `Φ₀ : E → F` is *nondegenerate* when the derivative
`D Φ₀ (x₀)` is invertible; the main case is a nondegenerate zero, `y = 0`. Nondegenerate solutions
are stable: if `Φ i → Φ₀` in `C¹` along a filter `l`, every map `Φ i` close enough to the limit
has exactly one solution of `Φ i x = y` near `x₀`, this solution is again nondegenerate, and it
converges to `x₀` along `l`
(`TauCeti.exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt`). This is the
inverse function theorem for converging families
(`TauCeti.exists_openPartialHomeomorph_tendstoContDiffAt_symm`) applied at the value `y`: the maps
`Φ i` restrict to partial homeomorphisms with one common source around `x₀` whose targets all
contain one neighbourhood of `y`, and their inverses converge.

On a compact set `K` whose solutions of `Φ₀ x = y` are all nondegenerate and lie in the interior of
`K`, these solutions are moreover isolated, hence finitely many
(`IsCompact.finite_inter_preimage_of_isInvertible_fderiv`), and they persist as a
whole: eventually along `l` the solutions of `Φ i x = y` in `K` are in bijection with those of
`Φ₀ x = y`, through a bijection under which each perturbed solution converges along `l` to the
solution of `Φ₀ x = y` it comes from, and they are all nondegenerate
(`TauCeti.exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt`). Away from the
solutions for `Φ₀`, the maps `Φ i` do not take the value `y` on `K` for `i` close to the limit, by
compactness of `K` and continuous convergence of the values
(`IsCompact.eventually_forall_mem_of_tendsto_prod_nhds`). In particular the number of solutions in
`K` is eventually constant
(`TauCeti.eventually_ncard_inter_preimage_singleton_eq_of_tendstoContDiffAt`). The hypothesis that
the solutions for `Φ₀` lie in the interior of `K` cannot be dropped: solutions for nearby maps may
leave `K` through its boundary.

A typical application is local, to the transverse preimage `u⁻¹(D)` of a codimension-two
submanifold `D` under a map `u` of a surface. In a chart where `D = g⁻¹(0)`, the points of `u⁻¹(D)`
are the zeros of `g ∘ u`, and transverse intersection points are nondegenerate zeros. So in a
compact set of the chart whose zeros are interior, along a `C¹`-converging family of maps the
number of these points is eventually constant and they converge to the original intersection
points. This local count is one ingredient of a stabilization of unstable sphere components by the
full preimage of a transverse cut; the results here are stated only for maps between Banach spaces
on a single compact set.

## Main results

* `IsCompact.exists_pos_forall_exists_equiv_sep_eq_zero`: a `C¹`-small perturbation of `f` on `K`
  has only nondegenerate zeros in `K`, in a bijection with those of `f` moving each by at most
  any prescribed `ε > 0`.
* `IsCompact.exists_pos_forall_ncard_sep_eq_zero_eq`: hence it has as many zeros in `K` as `f`.
* `IsCompact.eventually_exists_equiv_sep_eq_zero`: along a family of maps continuous together
  with their derivatives, near a member with only nondegenerate zeros in `K` the zeros of the
  nearby members are nondegenerate and in a bijection with those of that member moving each by at
  most any prescribed `ε > 0`.
* `IsCompact.eventually_ncard_sep_eq_zero_eq`: hence the number of zeros in `K` is locally
  constant near such a member.
* `IsCompact.ncard_sep_eq_zero_eq_of_isPreconnected`: it is constant over a preconnected set of
  parameters at which all zeros in `K` are nondegenerate.
* `IsCompact.eventually_encard_inter_preimage_singleton_eq`: for `f` continuous on `K`, the number
  of solutions of `f x = v` in a part `S` of `K` is locally constant in `v` near a level `y`,
  provided `f` is strictly differentiable with invertible derivative at each solution of `f x = y`
  in `S`, and `S` contains or misses a neighbourhood of each solution in `K`.
* `IsCompact.eventually_encard_sep_eq_and_mem_eq`: the same for the solutions `x` in `K` whose mark
  `g x` lies in a set `B`, for a mark `g` continuous on `K` that takes no solution of `f x = y` in
  `K` to the frontier of `B`.
* `TauCeti.exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt`: a
  nondegenerate solution persists, uniquely near the original solution, and converges to it
  along `l`.
* `TauCeti.exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt`: the solutions in a
  compact set persist as a whole.
* `TauCeti.eventually_ncard_inter_preimage_singleton_eq_of_tendstoContDiffAt`: the number of
  solutions in a compact set is eventually constant.

## References

* V. Guillemin and A. Pollack, *Differential topology*, Prentice-Hall, 1974, Chapter 1, §6
  (stability of transversality) and Chapter 2, §4 (intersection numbers mod 2 are invariant under
  homotopy).
* J. Milnor, *Topology from the differentiable viewpoint*, University Press of Virginia, 1965,
  §1 (the number of preimages of a regular value is locally constant).
* K. Cieliebak and K. Mohnke, *Symplectic hypersurfaces and transversality in Gromov–Witten
  theory*, J. Symplectic Geom. 5 (2007), 281–356, Section 6 (stabilization of domains by
  transverse preimages of a hypersurface).
-/

public section

section SmallPerturbations

open Filter Metric Set
open scoped NNReal Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [IsRCLikeNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {K : Set E}

namespace TauCeti

/-- Around an interior point `z` of `K` at which `fderiv 𝕜 f` is continuous and invertible, small
closed balls lie in the interior of `K` and carry the conclusion of
`ContinuousLinearMap.IsInvertible.exists_eq_zero_perturbation` for `D := fderiv 𝕜 f`. -/
private theorem eventually_closedBall_subset_interior_and_zero_perturbation {z : E}
    (hzK : z ∈ interior K) (hc : ContinuousAt (fderiv 𝕜 f) z)
    (hz : (fderiv 𝕜 f z).IsInvertible) :
    ∀ᶠ r in 𝓝[>] 0, closedBall z r ⊆ interior K ∧ ∃ δ > 0, ∀ g : E → F,
      (∀ y ∈ closedBall z r, DifferentiableAt 𝕜 g y) → ‖g z‖ ≤ δ →
      (∀ y ∈ closedBall z r, ‖fderiv 𝕜 g y - fderiv 𝕜 f y‖ ≤ δ) →
      ∃ a ∈ closedBall z r, g a = 0 ∧ (fderiv 𝕜 g a).IsInvertible ∧
        ∀ y ∈ closedBall z r, g y = 0 → y = a := by
  obtain ⟨_, _, h⟩ := hz.exists_eq_zero_perturbation hc
  filter_upwards [(eventually_closedBall_subset (isOpen_interior.mem_nhds hzK)).filter_mono
    nhdsWithin_le_nhds, h] with r hr hpert
  obtain ⟨δ, hδ, hpert⟩ := hpert
  exact ⟨hr, δ, hδ, fun g hg hgz hgf ↦ (hpert g hg hgf hgz).2.imp
    fun _ ⟨ha, ha0, hinv, _, hu⟩ ↦ ⟨ha, ha0, hinv, hu⟩⟩

end TauCeti

namespace IsCompact

omit [IsRCLikeNormedField 𝕜] [CompleteSpace E] in
/-- The zeros of `g` in `K` once each zero `z` of `f` in `K` has a unique zero `a z` of `g` in the
ball of radius `r` around it, these balls lie in the interior of `K` and are pairwise disjoint,
and every zero of `g` in `K` lies in one of them. -/
private theorem nondegenerate_and_exists_equiv_of_closedBall {g : E → F} {r : ℝ}
    (hsep : ∀ z ∈ {x ∈ K | f x = 0}, ∀ z' ∈ {x ∈ K | f x = 0}, z ≠ z' → r + r < dist z z')
    (hball : ∀ z ∈ {x ∈ K | f x = 0}, closedBall z r ⊆ interior K)
    (hloc : ∀ z ∈ {x ∈ K | f x = 0}, ∃ a ∈ closedBall z r, g a = 0 ∧
      (fderiv 𝕜 g a).IsInvertible ∧ ∀ y ∈ closedBall z r, g y = 0 → y = a)
    (hcover : ∀ y ∈ K, g y = 0 → ∃ z ∈ {x ∈ K | f x = 0}, y ∈ closedBall z r) :
    (∀ x ∈ K, g x = 0 → x ∈ interior K ∧ (fderiv 𝕜 g x).IsInvertible) ∧
      ∃ e : {x ∈ K | f x = 0} ≃ {x ∈ K | g x = 0}, ∀ x, dist (e x : E) x ≤ r := by
  choose! a ha ha0 hainv huniq using hloc
  refine ⟨fun y hy hy0 ↦ ?_, ?_⟩
  · obtain ⟨z, hz, hyz⟩ := hcover y hy hy0
    rw [huniq z hz y hyz hy0]
    exact ⟨hball z hz (ha z hz), hainv z hz⟩
  -- The balls are disjoint and cover the zeros of `g`, so `z ↦ a z` is a bijection.
  have hbij : BijOn a {x ∈ K | f x = 0} {x ∈ K | g x = 0} :=
    PairwiseDisjoint.bijOn (U := fun z ↦ closedBall z r)
      (fun z hz z' hz' hne ↦ closedBall_disjoint_closedBall (hsep z hz z' hz' hne))
      (fun z hz ↦ ⟨interior_subset (hball z hz (ha z hz)), ha0 z hz⟩) ha
      (fun z hz y hy hyz ↦ huniq z hz y hyz hy.2) fun y hy ↦ hcover y hy.1 hy.2
  refine ⟨hbij.equiv a, fun z ↦ ?_⟩
  rw [BijOn.equiv, Equiv.ofBijective_apply, MapsTo.val_restrict_apply]
  exact mem_closedBall.1 (ha z z.property)

/-- **Nondegenerate zeros persist, in bijection, under `C¹`-small perturbations.**

Let `f` be continuous on the compact set `K`, and let every zero of `f` in `K` be an interior point
of `K` at which the derivative of `f` is continuous and invertible. Then for every `ε > 0` there
is `δ > 0` such that every `g` differentiable on `K` with `‖g x - f x‖ ≤ δ` and
`‖fderiv 𝕜 g x - fderiv 𝕜 f x‖ ≤ δ` on `K` again has only zeros in the interior of `K` at which
the derivative of `g` is invertible, and there is a bijection between the zeros of `f` and those
of `g` in `K` moving each zero by at most `ε`. -/
theorem exists_pos_forall_exists_equiv_sep_eq_zero (hK : IsCompact K) (hf : ContinuousOn f K)
    (hz : ∀ x ∈ K, f x = 0 →
      x ∈ interior K ∧ ContinuousAt (fderiv 𝕜 f) x ∧ (fderiv 𝕜 f x).IsInvertible)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ g : E → F, (∀ x ∈ K, DifferentiableAt 𝕜 g x) → (∀ x ∈ K, ‖g x - f x‖ ≤ δ) →
      (∀ x ∈ K, ‖fderiv 𝕜 g x - fderiv 𝕜 f x‖ ≤ δ) →
      (∀ x ∈ K, g x = 0 → x ∈ interior K ∧ (fderiv 𝕜 g x).IsInvertible) ∧
      ∃ e : {x ∈ K | f x = 0} ≃ {x ∈ K | g x = 0}, ∀ x, dist (e x : E) x ≤ ε := by
  set Z := {x ∈ K | f x = 0}
  have hZ : Z.Finite :=
    hK.finite_inter_preimage_of_isInvertible_fderiv (y := 0) hf fun x hx ↦ (hz x hx.1 hx.2).2.2
  -- One radius `r < ε` for which the balls of radius `r` around the zeros of `f` are pairwise
  -- disjoint, lie in the interior of `K` and carry the local perturbation statement.
  have hsep (p) (_ : p ∈ Z ×ˢ Z) : ∀ᶠ r in 𝓝[>] (0 : ℝ), p.1 ≠ p.2 → r + r < dist p.1 p.2 := by
    by_cases hp : p.1 = p.2
    · exact Eventually.of_forall fun _ h ↦ absurd hp h
    · have h0 : Tendsto (fun r : ℝ ↦ r + r) (𝓝 0) (𝓝 0) := by
        simpa using (tendsto_id (x := 𝓝 (0 : ℝ))).add tendsto_id
      exact ((h0.eventually (eventually_lt_nhds (dist_pos.2 hp))).filter_mono
        nhdsWithin_le_nhds).mono fun _ h _ ↦ h
  obtain ⟨r, ⟨hrZ, hrsep⟩, hr⟩ := ((hZ.eventually_all.2 fun z hzZ ↦
      TauCeti.eventually_closedBall_subset_interior_and_zero_perturbation (hz z hzZ.1 hzZ.2).1
        (hz z hzZ.1 hzZ.2).2.1 (hz z hzZ.1 hzZ.2).2.2).and
      ((hZ.prod hZ).eventually_all.2 hsep)).and (Ioo_mem_nhdsGT hε) |>.exists
  choose! δ hδ hpert using fun z hz ↦ (hrZ z hz).2
  -- Off the balls, `‖f‖` is bounded below by some `m > 0`.
  set K' := K \ ⋃ z ∈ Z, ball z r
  obtain ⟨m, hm, hmf⟩ := (hK.diff (isOpen_biUnion fun _ _ ↦ isOpen_ball)).exists_forall_le'
    (hf.norm.mono sdiff_subset) (a := 0) fun x (hx : x ∈ K') ↦ norm_pos_iff.2 fun h0 ↦
      hx.2 (mem_biUnion (x := x) ⟨hx.1, h0⟩ (mem_ball_self hr.1))
  -- A common `δ` below `m` and below the radius-`r` thresholds of all zeros of `f`.
  have hev : ∀ᶠ δ₀ in 𝓝[>] (0 : ℝ), (δ₀ < m ∧ ∀ z ∈ Z, δ₀ < δ z) ∧ δ₀ ∈ Ioi 0 :=
    ((((eventually_lt_nhds hm).and (hZ.eventually_all.2 fun z hz ↦
      eventually_lt_nhds (hδ z hz))).filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
  obtain ⟨δ₀, ⟨hδm, hδZ⟩, hδ₀⟩ := hev.exists
  refine ⟨δ₀, hδ₀, fun g hg hgf hgf' ↦ ?_⟩
  -- Each zero `z` of `f` has a unique zero of `g` in its ball.
  have hloc (z) (hz : z ∈ Z) : ∃ a ∈ closedBall z r, g a = 0 ∧ (fderiv 𝕜 g a).IsInvertible ∧
      ∀ y ∈ closedBall z r, g y = 0 → y = a := by
    have hsub : closedBall z r ⊆ K := (hrZ z hz).1.trans interior_subset
    refine hpert z hz g (fun y hy ↦ hg y (hsub hy)) ?_
      (fun y hy ↦ (hgf' y (hsub hy)).trans (hδZ z hz).le)
    simpa [hz.2] using (hgf z hz.1).trans (hδZ z hz).le
  -- Every zero of `g` in `K` lies in one of the balls, since `‖f‖ ≥ m > δ₀` off them.
  have hcover (y) (hy : y ∈ K) (hy0 : g y = 0) : ∃ z ∈ Z, y ∈ closedBall z r := by
    by_contra! hcon
    have hyK' : y ∈ K' := ⟨hy, by
      simp only [mem_iUnion, not_exists]
      exact fun z hz hyz ↦ hcon z hz (ball_subset_closedBall hyz)⟩
    have hfy : ‖f y‖ ≤ δ₀ := by simpa [hy0] using hgf y hy
    linarith [hmf y hyK']
  obtain ⟨hnd, e, he⟩ := nondegenerate_and_exists_equiv_of_closedBall
    (fun z hz z' hz' hne ↦ hrsep (z, z') ⟨hz, hz'⟩ hne) (fun z hz ↦ (hrZ z hz).1) hloc hcover
  exact ⟨hnd, e, fun x ↦ (he x).trans hr.2.le⟩

/-- **The number of nondegenerate zeros is stable under `C¹`-small perturbations.** Under the
hypotheses of `IsCompact.exists_pos_forall_exists_equiv_sep_eq_zero`, every `g` differentiable on
`K` and `δ`-close to `f` in `C¹` on `K`, for a suitable `δ > 0`, has as many zeros in `K` as
`f`. -/
theorem exists_pos_forall_ncard_sep_eq_zero_eq (hK : IsCompact K) (hf : ContinuousOn f K)
    (hz : ∀ x ∈ K, f x = 0 →
      x ∈ interior K ∧ ContinuousAt (fderiv 𝕜 f) x ∧ (fderiv 𝕜 f x).IsInvertible) :
    ∃ δ > 0, ∀ g : E → F, (∀ x ∈ K, DifferentiableAt 𝕜 g x) → (∀ x ∈ K, ‖g x - f x‖ ≤ δ) →
      (∀ x ∈ K, ‖fderiv 𝕜 g x - fderiv 𝕜 f x‖ ≤ δ) →
      {x ∈ K | g x = 0}.ncard = {x ∈ K | f x = 0}.ncard := by
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_exists_equiv_sep_eq_zero hf hz one_pos
  refine ⟨δ, hδ, fun g hg hgf hgf' ↦ ?_⟩
  obtain ⟨-, e, -⟩ := h g hg hgf hgf'
  exact (Set.ncard_congr' e).symm

variable {P : Type*} [TopologicalSpace P] {u : P → E → F} {s : Set P}

/-- **Nondegenerate zeros persist, in bijection, along a continuous family.** Let `u p` be
differentiable on the compact set `K` for every parameter `p ∈ s`, with `u p x` and
`fderiv 𝕜 (u p) x` continuous in `(p, x)` on `s ×ˢ K`. If every zero of `u p₀` in `K` is an
interior point of `K` at which the derivative of `u p₀` is invertible, then for every `ε > 0` and
every `p ∈ s` near `p₀` the zeros of `u p` in `K` are again interior points of `K` at which the
derivative of `u p` is invertible, and there is a bijection between the zeros of `u p₀` and those
of `u p` in `K` moving each zero by at most `ε`. -/
theorem eventually_exists_equiv_sep_eq_zero (hK : IsCompact K)
    (hd : ∀ p ∈ s, ∀ x ∈ K, DifferentiableAt 𝕜 (u p) x)
    (hu : ContinuousOn (Function.uncurry u) (s ×ˢ K))
    (hu' : ContinuousOn (fun q : P × E ↦ fderiv 𝕜 (u q.1) q.2) (s ×ˢ K)) {p₀ : P}
    (hp₀ : p₀ ∈ s)
    (hz : ∀ x ∈ K, u p₀ x = 0 → x ∈ interior K ∧ (fderiv 𝕜 (u p₀) x).IsInvertible)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝[s] p₀, (∀ x ∈ K, u p x = 0 → x ∈ interior K ∧ (fderiv 𝕜 (u p) x).IsInvertible) ∧
      ∃ e : {x ∈ K | u p₀ x = 0} ≃ {x ∈ K | u p x = 0}, ∀ x, dist (e x : E) x ≤ ε := by
  have hslice : MapsTo (fun x ↦ (p₀, x)) K (s ×ˢ K) := fun x hx ↦ ⟨hp₀, hx⟩
  have hc : ContinuousOn (fderiv 𝕜 (u p₀)) K :=
    hu'.comp (continuousOn_const.prodMk continuousOn_id) hslice
  obtain ⟨δ, hδ, h⟩ := hK.exists_pos_forall_exists_equiv_sep_eq_zero
    (hu.comp (continuousOn_const.prodMk continuousOn_id) hslice) (fun x hx hx0 ↦
      ⟨(hz x hx hx0).1, hc.continuousAt (mem_interior_iff_mem_nhds.1 (hz x hx hx0).1),
        (hz x hx hx0).2⟩) hε
  -- The pair `(u p x, fderiv 𝕜 (u p) x)` is uniformly close to its value at `p₀` over `K`.
  obtain ⟨v, hv, hvK⟩ := hK.mem_uniformity_of_prod
    (f := fun p x ↦ (u p x, fderiv 𝕜 (u p) x)) (hu.prodMk hu') hp₀ (dist_mem_uniformity hδ)
  filter_upwards [hv, self_mem_nhdsWithin] with p hp hps
  have hpx (x) (hx : x ∈ K) :
      max ‖u p x - u p₀ x‖ ‖fderiv 𝕜 (u p) x - fderiv 𝕜 (u p₀) x‖ < δ := by
    have hpx : dist (u p x, fderiv 𝕜 (u p) x) (u p₀ x, fderiv 𝕜 (u p₀) x) < δ := hvK p hp x hx
    rwa [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hpx
  exact h (u p) (hd p hps) (fun x hx ↦ (le_max_left _ _).trans (hpx x hx).le)
    fun x hx ↦ (le_max_right _ _).trans (hpx x hx).le

/-- **The number of nondegenerate zeros is locally constant along a continuous family.** Let
`u p` be differentiable on the compact set `K` for every parameter `p ∈ s`, with `u p x` and
`fderiv 𝕜 (u p) x` continuous in `(p, x)` on `s ×ˢ K`. If every zero of `u p₀` in `K` is an
interior point of `K` at which the derivative of `u p₀` is invertible, then for `p ∈ s` near `p₀`
the map `u p` has as many zeros in `K` as `u p₀`. -/
theorem eventually_ncard_sep_eq_zero_eq (hK : IsCompact K)
    (hd : ∀ p ∈ s, ∀ x ∈ K, DifferentiableAt 𝕜 (u p) x)
    (hu : ContinuousOn (Function.uncurry u) (s ×ˢ K))
    (hu' : ContinuousOn (fun q : P × E ↦ fderiv 𝕜 (u q.1) q.2) (s ×ˢ K)) {p₀ : P}
    (hp₀ : p₀ ∈ s)
    (hz : ∀ x ∈ K, u p₀ x = 0 → x ∈ interior K ∧ (fderiv 𝕜 (u p₀) x).IsInvertible) :
    ∀ᶠ p in 𝓝[s] p₀, {x ∈ K | u p x = 0}.ncard = {x ∈ K | u p₀ x = 0}.ncard :=
  (hK.eventually_exists_equiv_sep_eq_zero hd hu hu' hp₀ hz one_pos).mono
    fun _ ⟨_, e, _⟩ ↦ (Set.ncard_congr' e).symm

/-- **The number of nondegenerate zeros is constant along a connected family.** Let `u p` be
differentiable on the compact set `K` for every parameter `p` in a preconnected set `s`, with
`u p x` and `fderiv 𝕜 (u p) x` continuous in `(p, x)` on `s ×ˢ K`. If for every `p ∈ s` every zero
of `u p` in `K` is an interior point of `K` at which the derivative of `u p` is invertible, then
all `u p`, `p ∈ s`, have the same number of zeros in `K`. -/
theorem ncard_sep_eq_zero_eq_of_isPreconnected (hK : IsCompact K) (hs : IsPreconnected s)
    (hd : ∀ p ∈ s, ∀ x ∈ K, DifferentiableAt 𝕜 (u p) x)
    (hu : ContinuousOn (Function.uncurry u) (s ×ˢ K))
    (hu' : ContinuousOn (fun q : P × E ↦ fderiv 𝕜 (u q.1) q.2) (s ×ˢ K))
    (hz : ∀ p ∈ s, ∀ x ∈ K, u p x = 0 → x ∈ interior K ∧ (fderiv 𝕜 (u p) x).IsInvertible)
    {p q : P} (hp : p ∈ s) (hq : q ∈ s) :
    {x ∈ K | u p x = 0}.ncard = {x ∈ K | u q x = 0}.ncard :=
  hs.constant (f := fun p ↦ {x ∈ K | u p x = 0}.ncard) (fun p₀ hp₀ ↦ by
    rw [ContinuousWithinAt, nhds_discrete, tendsto_pure]
    exact hK.eventually_ncard_sep_eq_zero_eq hd hu hu' hp₀ (hz p₀ hp₀)) hp hq

end IsCompact

end SmallPerturbations

section ConvergingFamilies

open Set Filter Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : Type*} {l : Filter ι} {Φ : ι → E → F} {Φ₀ : E → F} {s K : Set E} {y : F}

/-- **Persistence of a nondegenerate solution.** Let `Φ i → Φ₀` in `C¹` at every point of an open
set `s`, with the maps `Φ i` eventually `C¹` on `s`, and let `x₀ ∈ s` be a solution of
`Φ₀ x₀ = y` at which `D Φ₀ (x₀)` is invertible. Then there is an open neighbourhood `U ⊆ s` of `x₀`
in which `x₀` is the only solution of `Φ₀ x = y`, and points `z i` converging to `x₀` along `l`
such that eventually along `l` the point `z i` is the only solution of `Φ i x = y` in `U`, and
`D Φ i (z i)` is invertible. -/
theorem exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt {x₀ : E}
    (hs : IsOpen s) (hx₀ : x₀ ∈ s) (hΦ : ∀ᶠ i in l, ContDiffOn 𝕜 1 (Φ i) s)
    (hΦ₀ : ContDiffOn 𝕜 1 Φ₀ s) (hconv : ∀ x ∈ s, TendstoContDiffAt 𝕜 1 Φ Φ₀ l x)
    (hy : Φ₀ x₀ = y) (hinv : (fderiv 𝕜 Φ₀ x₀).IsInvertible) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ s ∧ U ∩ Φ₀ ⁻¹' {y} = {x₀} ∧
      ∃ z : ι → E, Tendsto z l (𝓝 x₀) ∧
        ∀ᶠ i in l, U ∩ Φ i ⁻¹' {y} = {z i} ∧ (fderiv 𝕜 (Φ i) (z i)).IsInvertible := by
  obtain ⟨e₀, e, T, -, hT, he₀, hx₀e, hes, hTe, -, hev, hsymm⟩ :=
    exists_openPartialHomeomorph_tendstoContDiffAt_symm hs hx₀ le_rfl hΦ hΦ₀ hconv hinv
  rw [hy] at hT
  have hsymm₀ : e₀.symm y = x₀ := by rw [← hy, ← he₀, e₀.left_inv hx₀e]
  refine ⟨e₀.source, e₀.open_source, hx₀e, hes, ?_, fun i ↦ (e i).symm y, ?_, ?_⟩
  · -- `Φ₀ = e₀` is injective on its source.
    refine eq_singleton_iff_unique_mem.2 ⟨⟨hx₀e, hy⟩, fun x ⟨hx, hxy⟩ ↦ ?_⟩
    refine e₀.injOn hx hx₀e ?_
    simp only [he₀, mem_preimage, mem_singleton_iff] at hxy ⊢
    rw [hxy, hy]
  · -- The inverses converge continuously at `y`.
    have h := (hsymm y hT).tendsto.comp (tendsto_id.prodMk (tendsto_const_nhds (x := y)))
    rwa [hsymm₀] at h
  · filter_upwards [hev, hΦ] with i ⟨hei, hsrc, hT', hsymmc⟩ hΦi
    have hyT : y ∈ (e i).target := hT' hT
    have hz : (e i).symm y ∈ (e i).source := (e i).map_target hyT
    have hzU : (e i).symm y ∈ e₀.source := hsrc ▸ hz
    have hΦz : Φ i ((e i).symm y) = y := by rw [← hei, (e i).right_inv hyT]
    refine ⟨eq_singleton_iff_unique_mem.2 ⟨⟨hzU, hΦz⟩, fun x ⟨hx, hxy⟩ ↦ ?_⟩, ?_⟩
    · -- `Φ i = e i` is injective on the common source.
      refine (e i).injOn (hsrc ▸ hx) hz ?_
      simp only [hei, mem_preimage, mem_singleton_iff] at hxy ⊢
      rw [hxy, hΦz]
    · -- The inverse of `e i` is differentiable at `y`, so the derivative at `z i` is invertible.
      have hd : DifferentiableAt 𝕜 (e i) ((e i).symm y) := by
        rw [hei]
        exact (hΦi.contDiffAt (hs.mem_nhds (hes hzU))).differentiableAt one_ne_zero
      have hds : DifferentiableAt 𝕜 (e i).symm (e i ((e i).symm y)) := by
        rw [(e i).right_inv hyT]
        exact (hsymmc.contDiffAt ((e i).open_target.mem_nhds hyT)).differentiableAt one_ne_zero
      simpa only [hei] using (e i).isInvertible_fderiv hz hd hds

/-- **Persistence of the solutions in a compact set.** Let `Φ i → Φ₀` in `C¹` at every point of an
open set `s`, with the maps `Φ i` eventually `C¹` on `s`, and let `K ⊆ s` be compact. Suppose that
every solution of `Φ₀ x = y` in `K` lies in the interior of `K` and is nondegenerate. Then there are
points `z i x`, converging to `x` along `l` for every solution `x` of `Φ₀ x = y` in `K`, such that
eventually along `l` the map `x ↦ z i x` is a bijection from the solutions of `Φ₀ x = y` in `K`
onto the solutions of `Φ i x = y` in `K`, and `D Φ i` is invertible at each of the latter. -/
theorem exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt (hs : IsOpen s)
    (hK : IsCompact K) (hKs : K ⊆ s) (hΦ : ∀ᶠ i in l, ContDiffOn 𝕜 1 (Φ i) s)
    (hΦ₀ : ContDiffOn 𝕜 1 Φ₀ s) (hconv : ∀ x ∈ s, TendstoContDiffAt 𝕜 1 Φ Φ₀ l x)
    (hint : K ∩ Φ₀ ⁻¹' {y} ⊆ interior K)
    (hinv : ∀ x ∈ K ∩ Φ₀ ⁻¹' {y}, (fderiv 𝕜 Φ₀ x).IsInvertible) :
    ∃ z : ι → E → E, (∀ x ∈ K ∩ Φ₀ ⁻¹' {y}, Tendsto (fun i ↦ z i x) l (𝓝 x)) ∧
      ∀ᶠ i in l, BijOn (z i) (K ∩ Φ₀ ⁻¹' {y}) (K ∩ Φ i ⁻¹' {y}) ∧
        ∀ x ∈ K ∩ Φ i ⁻¹' {y}, (fderiv 𝕜 (Φ i) x).IsInvertible := by
  set Z := K ∩ Φ₀ ⁻¹' {y}
  have hZfin : Z.Finite := hK.finite_inter_preimage_of_isInvertible_fderiv
    (hΦ₀.continuousOn.mono hKs) hinv
  -- Disjoint open neighbourhoods `V x` of the finitely many solutions for `Φ₀`.
  obtain ⟨V, hV, hVdisj⟩ := hZfin.t2_separation
  -- Around each solution, it persists uniquely in a neighbourhood `U x ⊆ V x ∩ interior K`.
  have hloc : ∀ x ∈ Z, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ s ∩ interior K ∩ V x ∧
      ∃ w : ι → E, Tendsto w l (𝓝 x) ∧
        ∀ᶠ i in l, U ∩ Φ i ⁻¹' {y} = {w i} ∧ (fderiv 𝕜 (Φ i) (w i)).IsInvertible := by
    intro x hx
    have hs' : IsOpen (s ∩ interior K ∩ V x) := (hs.inter isOpen_interior).inter (hV x).2
    have hxs' : x ∈ s ∩ interior K ∩ V x := ⟨⟨hKs hx.1, hint hx⟩, (hV x).1⟩
    obtain ⟨U, hU, hxU, hUs, -, w, hw, hev⟩ :=
      exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt hs' hxs'
        (hΦ.mono fun i hi ↦ hi.mono fun y hy ↦ hy.1.1) (hΦ₀.mono fun y hy ↦ hy.1.1)
        (fun y hy ↦ hconv y hy.1.1) hx.2 (hinv x hx)
    exact ⟨U, hU, hxU, hUs, w, hw, hev⟩
  choose! U hU hxU hUs w hw hev using hloc
  -- Off the neighbourhoods `U x`, the maps `Φ i` eventually do not take the value `y` on `K`.
  have haway : ∀ᶠ i in l, ∀ a ∈ K \ ⋃ x ∈ Z, U x, Φ i a ∈ ({y}ᶜ : Set F) :=
    (hK.diff (isOpen_biUnion fun x hx ↦ hU x hx)).eventually_forall_mem_of_tendsto_prod_nhds
      isOpen_compl_singleton (fun a ha ↦ (hconv a (hKs ha.1)).tendsto)
      fun a ha hay ↦ ha.2 (mem_biUnion ⟨ha.1, hay⟩ (hxU a ⟨ha.1, hay⟩))
  refine ⟨fun i x ↦ w x i, fun x hx ↦ hw x hx, ?_⟩
  filter_upwards [haway, (hZfin.eventually_all (p := fun x i ↦ U x ∩ Φ i ⁻¹' {y} = {w x i} ∧
    (fderiv 𝕜 (Φ i) (w x i)).IsInvertible)).2 hev] with i hi hall
  -- The solution `w x i` of `Φ i x = y` is the only one in `U x`.
  have hmem (x : E) (hx : x ∈ Z) : w x i ∈ U x ∩ Φ i ⁻¹' {y} := by
    rw [(hall x hx).1]
    exact mem_singleton _
  have huniq (x : E) (hx : x ∈ Z) (a : E) (ha : a ∈ K ∩ Φ i ⁻¹' {y}) (hax : a ∈ U x) :
      a = w x i := by
    have h : a ∈ U x ∩ Φ i ⁻¹' {y} := ⟨hax, ha.2⟩
    rwa [(hall x hx).1] at h
  -- The sets `U x` are disjoint, since `U x ⊆ V x`, and cover the solutions of `Φ i x = y` in `K`.
  have hbij : BijOn (fun x ↦ w x i) Z (K ∩ Φ i ⁻¹' {y}) :=
    PairwiseDisjoint.bijOn (hVdisj.mono_on fun x hx ↦ (hUs x hx).trans inter_subset_right)
      (fun x hx ↦ ⟨interior_subset (hUs x hx (hmem x hx).1).1.2, (hmem x hx).2⟩)
      (fun x hx ↦ (hmem x hx).1) huniq fun a ha ↦ by
        by_contra h
        exact hi a ⟨ha.1, fun haU ↦ h (by simpa only [mem_iUnion, exists_prop] using haU)⟩ ha.2
  refine ⟨hbij, fun y' hy' ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy'
  exact (hall x hx).2

/-- **The number of solutions in a compact set is eventually constant.** Under the hypotheses of
`TauCeti.exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt`, eventually along `l`
the equation `Φ i x = y` has as many solutions in `K` as `Φ₀ x = y`. -/
theorem eventually_ncard_inter_preimage_singleton_eq_of_tendstoContDiffAt (hs : IsOpen s)
    (hK : IsCompact K) (hKs : K ⊆ s) (hΦ : ∀ᶠ i in l, ContDiffOn 𝕜 1 (Φ i) s)
    (hΦ₀ : ContDiffOn 𝕜 1 Φ₀ s) (hconv : ∀ x ∈ s, TendstoContDiffAt 𝕜 1 Φ Φ₀ l x)
    (hint : K ∩ Φ₀ ⁻¹' {y} ⊆ interior K)
    (hinv : ∀ x ∈ K ∩ Φ₀ ⁻¹' {y}, (fderiv 𝕜 Φ₀ x).IsInvertible) :
    ∀ᶠ i in l, (K ∩ Φ i ⁻¹' {y}).ncard = (K ∩ Φ₀ ⁻¹' {y}).ncard := by
  obtain ⟨z, -, hev⟩ := exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt
    hs hK hKs hΦ hΦ₀ hconv hint hinv
  filter_upwards [hev] with i hi
  rw [← hi.1.image_eq, hi.1.injOn.ncard_image]

end TauCeti

end ConvergingFamilies

section MarkedPreimages

open Filter Set
open scoped Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E F : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] {f : E → F} {K S : Set E} {y : F}

namespace IsCompact

/-- **The number of preimages in a marked part of a compact set is locally constant near a regular
level.**
Let `f` be continuous on the compact set `K` and let `S ⊆ K`. Suppose that every solution `x` of
`f x = y` in `K` is either an interior point of `S` or an interior point of its complement, and
that at the solutions in `S` the map `f` is strictly differentiable with invertible derivative.
Then for `v` near `y` the equation `f x = v` has as many solutions in `S` as `f x = y`, counted
in `ℕ∞`. -/
theorem eventually_encard_inter_preimage_singleton_eq (hK : IsCompact K) (hf : ContinuousOn f K)
    (hSK : S ⊆ K) (hS : ∀ x ∈ K ∩ f ⁻¹' {y}, S ∈ 𝓝 x ∨ Sᶜ ∈ 𝓝 x)
    (hd : ∀ x ∈ S ∩ f ⁻¹' {y},
      HasStrictFDerivAt f (fderiv 𝕜 f x) x ∧ (fderiv 𝕜 f x).IsInvertible) :
    ∀ᶠ v in 𝓝 y, (S ∩ f ⁻¹' {v}).encard = (S ∩ f ⁻¹' {y}).encard := by
  set Z := S ∩ f ⁻¹' {y}
  have hSn (x : E) (hx : x ∈ Z) : S ∈ 𝓝 x :=
    (hS x ⟨hSK hx.1, hx.2⟩).resolve_right fun h ↦ mem_of_mem_nhds h hx.1
  -- The solutions in `S` are those in the compact set `K \ interior Sᶜ`, hence finitely many.
  have hZK : Z = (K \ interior Sᶜ) ∩ f ⁻¹' {y} := by
    ext x
    refine ⟨fun hx ↦ ⟨⟨hSK hx.1, fun h ↦ interior_subset h hx.1⟩, hx.2⟩, fun hx ↦ ⟨?_, hx.2⟩⟩
    exact by_contra fun hxS ↦ hx.1.2 (mem_interior_iff_mem_nhds.2
      ((hS x ⟨hx.1.1, hx.2⟩).resolve_left fun h ↦ hxS (mem_of_mem_nhds h)))
  have hZ : Z.Finite := by
    rw [hZK]
    exact (hK.diff isOpen_interior).finite_inter_preimage_of_isInvertible_fderiv
      (hf.mono sdiff_subset) fun x hx ↦ (hd x (hZK ▸ hx)).2
  -- Around each solution in `S`, `f` is injective and maps neighbourhoods onto neighbourhoods
  -- of `y` (inverse function theorem; the space is complete, being locally compact there).
  have hW : ∀ x ∈ Z, ∃ W ∈ 𝓝 x, W ⊆ S ∧ InjOn f W ∧ ∀ W' ∈ 𝓝 x, f '' W' ∈ 𝓝 y := by
    intro x hx
    obtain ⟨hs, ⟨M, hM⟩⟩ := hd x hx
    rw [← hM] at hs
    have : LocallyCompactSpace E :=
      hK.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_of_superset (hSn x hx) hSK)
    have : ProperSpace E := .of_locallyCompactSpace 𝕜
    obtain ⟨W, hW, hinj⟩ := hs.exists_mem_nhds_injOn
    refine ⟨W ∩ S, inter_mem hW (hSn x hx), inter_subset_right, hinj.mono inter_subset_left,
      fun W' hW' ↦ ?_⟩
    rw [← mem_singleton_iff.1 hx.2, ← hs.map_nhds_eq_of_equiv]
    exact image_mem_map hW'
  choose! W hWn hWS hWi hWim using hW
  -- Shrink these neighbourhoods to pairwise disjoint open sets `U x`.
  obtain ⟨V, hV, hVd⟩ := hZ.t2_separation
  set U : E → Set E := fun x ↦ interior (W x) ∩ V x
  have hWU (x : E) : U x ⊆ W x := inter_subset_left.trans interior_subset
  have hUn (x : E) (hx : x ∈ Z) : U x ∈ 𝓝 x :=
    inter_mem (interior_mem_nhds.2 (hWn x hx)) ((hV x).2.mem_nhds (hV x).1)
  -- Off the sets `U x` and the interior of `Sᶜ`, the compact rest of `K` is mapped away from `y`.
  have hK' : (f '' (K \ (interior Sᶜ ∪ ⋃ x ∈ Z, U x)))ᶜ ∈ 𝓝 y :=
    ((hK.diff (isOpen_interior.union (isOpen_biUnion fun x _ ↦
      isOpen_interior.inter (hV x).2))).image_of_continuousOn
        (hf.mono sdiff_subset)).isClosed.compl_mem_nhds fun ⟨t, ⟨htK, htU⟩, hft⟩ ↦ htU <|
          (hS t ⟨htK, hft⟩).elim (fun h ↦ .inr (mem_biUnion ⟨mem_of_mem_nhds h, hft⟩
            (mem_of_mem_nhds (hUn t ⟨mem_of_mem_nhds h, hft⟩))))
            fun h ↦ .inl (mem_interior_iff_mem_nhds.2 h)
  filter_upwards [hK', hZ.eventually_all.2 fun x hx ↦ hWim x hx _ (hUn x hx)] with v hvK hvU
  refine Set.encard_inter_preimage_singleton_eq_of_cover (fun x hx ↦ (hWU x).trans (hWS x hx))
    (fun x hx ↦ (hWi x hx).mono (hWU x)) (hVd.mono fun x ↦ inter_subset_right) hvU
    fun t htS htv ↦ by_contra fun h ↦ hvK ⟨t, ⟨hSK htS, fun h' ↦ h'.elim
      (fun hi ↦ interior_subset hi htS) fun hU ↦ h ?_⟩, htv⟩
  simpa only [mem_iUnion, exists_prop] using hU

/-- **The number of marked solutions is locally constant near a regular level.** Let `f` and the
mark `g` be continuous on the compact set `K`, and let `B` be a set of marks. Suppose that no
solution `x` of `f x = y` in `K` has its mark `g x` on the frontier of `B`, and that every solution
with mark in `B` is an interior point of `K` at which `f` is strictly differentiable with
invertible derivative. Then for `v` near `y` the equation `f x = v` has as many solutions in `K`
with mark in `B` as `f x = y`, counted in `ℕ∞`. -/
theorem eventually_encard_sep_eq_and_mem_eq {Y : Type*} [TopologicalSpace Y] {g : E → Y}
    {B : Set Y} (hK : IsCompact K) (hf : ContinuousOn f K) (hg : ContinuousOn g K)
    (hfr : ∀ x ∈ K, f x = y → g x ∉ frontier B)
    (hd : ∀ x ∈ K, f x = y → g x ∈ B →
      x ∈ interior K ∧ HasStrictFDerivAt f (fderiv 𝕜 f x) x ∧ (fderiv 𝕜 f x).IsInvertible) :
    ∀ᶠ v in 𝓝 y, {x ∈ K | f x = v ∧ g x ∈ B}.encard = {x ∈ K | f x = y ∧ g x ∈ B}.encard := by
  have hset (v : F) : {x ∈ K | f x = v ∧ g x ∈ B} = K ∩ g ⁻¹' B ∩ f ⁻¹' {v} := by
    ext x
    simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage, mem_singleton_iff]
    tauto
  simp only [hset]
  refine hK.eventually_encard_inter_preimage_singleton_eq hf inter_subset_left
    (fun x ⟨hxK, hxy⟩ ↦ ?_) fun x hx ↦ (hd x hx.1.1 hx.2 hx.1.2).2
  have hx : g x ∈ interior B ∪ interior Bᶜ := by
    rw [← compl_frontier_eq_union_interior]
    exact hfr x hxK hxy
  rcases hx with hx | hx
  · have hK' := mem_interior_iff_mem_nhds.1 (hd x hxK hxy (interior_subset hx)).1
    exact .inl (inter_mem hK' ((hg.continuousAt hK').preimage_mem_nhds
      (mem_interior_iff_mem_nhds.1 hx)))
  · have h := (hg x hxK).preimage_mem_nhdsWithin (mem_interior_iff_mem_nhds.1 hx)
    refine .inr ?_
    filter_upwards [mem_nhdsWithin_iff_eventually.1 h] with z hz hzS using hz hzS.1 hzS.2

end IsCompact

end MarkedPreimages

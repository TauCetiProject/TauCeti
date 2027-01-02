/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Topology.UniformSpace.HeineCantor
public import TauCeti.Analysis.Calculus.ApproximatesLinearOn.Basic
public import TauCeti.Analysis.Calculus.ContDiff.TendstoAt
public import TauCeti.Topology.Compactness.Compact
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.Calculus.InverseFunctionTheorem
import TauCeti.Data.Set.Card
import TauCeti.Data.Set.Pairwise
import TauCeti.Logic.Equiv.Set
import TauCeti.Topology.ContinuousOn.JointLimit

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

A solution `x₀` of `Φ₀ x = y` for a map `Φ₀ : E → F` is *nondegenerate* when the derivative
`D Φ₀ (x₀)` is invertible; the main case is a nondegenerate zero, `y = 0`. Nondegenerate solutions
are stable: if `Φ i → Φ₀` in `C¹` along a filter `l`, every map `Φ i` close enough to the limit
has exactly one solution of `Φ i x = y` near `x₀`, this solution is again nondegenerate, and it
converges to `x₀` along `l`
(`TauCeti.exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt`). On one fixed
ball around `x₀` all these maps approximate the linear map `D Φ₀ (x₀)` with the same small constant,
so the quantitative inverse function theorem
`ApproximatesLinearOn.exists_eq_zero_of_two_mul_norm_le` applies to each `Φ i - y`. Only convergence
in `C¹` at `x₀` is used: the maps need not be `C¹`, since a map with invertible derivative at a
point is differentiable there.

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
* `TauCeti.exists_tendsto_encard_Ioo_inter_preimage_singleton_eq_of_tendstoContDiffAt`: for real
  functions on the line, the `k`th solution after a point `a` converges to the `k`th solution of
  the limit equation after `a`.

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
  rw [BijOn.equiv_apply]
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

open Set Filter Metric Topology

namespace TauCeti

variable {𝕜 : Type*} [RCLike 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [CompleteSpace E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : Type*} {l : Filter ι} {Φ : ι → E → F} {Φ₀ : E → F} {s K : Set E} {y : F}

/-- **Persistence of a nondegenerate solution.** Let `Φ₀ x₀ = y` with `D Φ₀ (x₀)` invertible, and
let `Φ i → Φ₀` in `C¹` at `x₀`. Then every neighbourhood `s` of `x₀` contains an open neighbourhood
`U` of `x₀` in which `x₀` is the only solution of `Φ₀ x = y`, and there are points `z i` converging
to `x₀` along `l` such that eventually along `l` the point `z i` is the only solution of `Φ i x = y`
in `U`, and `D Φ i (z i)` is invertible. -/
theorem exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt {x₀ : E}
    (hs : s ∈ 𝓝 x₀) (hconv : TendstoContDiffAt 𝕜 1 Φ Φ₀ l x₀) (hy : Φ₀ x₀ = y)
    (hinv : (fderiv 𝕜 Φ₀ x₀).IsInvertible) :
    ∃ U, IsOpen U ∧ x₀ ∈ U ∧ U ⊆ s ∧ U ∩ Φ₀ ⁻¹' {y} = {x₀} ∧
      ∃ z : ι → E, Tendsto z l (𝓝 x₀) ∧
        ∀ᶠ i in l, U ∩ Φ i ⁻¹' {y} = {z i} ∧ (fderiv 𝕜 (Φ i) (z i)).IsInvertible := by
  obtain ⟨L, hL⟩ := id hinv
  -- `C` bounds the inverse of `L = D Φ₀ (x₀)` and is positive even on the zero space.
  set C : ℝ := ‖(L.symm : F →L[𝕜] E)‖ + 1
  have hC : 0 < C := by positivity
  have hκ : 0 < (2 * C)⁻¹ := inv_pos.2 (mul_pos two_pos hC)
  -- Near `(l, x₀)` the derivative of `Φ i` is invertible and `(2 C)⁻¹`-close to `L`.
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := eventually_prod_iff.1 <|
    (hconv.tendsto_fderiv le_rfl).eventually
      (hinv.eventually_nhds.and (closedBall_mem_nhds _ hκ))
  have hne : ∀ᶠ x in 𝓝 x₀, Φ₀ x = y → x = x₀ := by
    have hd := (differentiableAt_of_isInvertible_fderiv hinv).hasFDerivAt
    rw [← hL] at hd
    exact (eventually_nhdsWithin_iff.1 (hd.eventually_ne ⟨_, L.antilipschitzWith⟩)).mono
      fun x hx hxy ↦ not_not.1 fun h ↦ hx h hxy
  obtain ⟨r, hr, hrs⟩ := nhds_basis_closedBall.mem_iff.1 (inter_mem (inter_mem hs hQ) hne)
  have hΦx₀ : Tendsto (fun i ↦ 2 * C * ‖Φ i x₀ - y‖) l (𝓝 0) := by
    simpa [hy] using ((hconv.tendsto_apply.sub_const y).norm).const_mul (2 * C)
  -- So `Φ i x = y` has at most one solution in the ball of radius `r`, and one close to `x₀`.
  have hex : ∀ᶠ i in l, ∃ a ∈ closedBall x₀ (2 * C * ‖Φ i x₀ - y‖), Φ i a = y ∧
      ∀ x ∈ closedBall x₀ r, Φ i x = y → x = a := by
    filter_upwards [hP, hΦx₀.eventually_lt_const hr] with i hi hir
    have happ : ApproximatesLinearOn (fun x ↦ Φ i x - y) (L : E →L[𝕜] F) (closedBall x₀ r)
        ⟨(2 * C)⁻¹, hκ.le⟩ := by
      let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
      refine (convex_closedBall x₀ r).approximatesLinearOn_of_nnnorm_fderiv_sub_le
        (fun x hx ↦ (differentiableAt_of_isInvertible_fderiv
          (hPQ hi (hrs hx).1.2).1).sub_const y) fun x hx ↦ ?_
      rw [fderiv_sub_const, hL]
      exact mem_closedBall_iff_norm.1 (hPQ hi (hrs hx).1.2).2
    simpa only [sub_eq_zero] using happ.exists_eq_zero_of_two_mul_norm_le
      (le_add_of_nonneg_right zero_le_one) (mul_inv_cancel₀ (by positivity)).le hir.le
  obtain ⟨S, hS, hex⟩ := eventually_iff_exists_mem.1 hex
  choose! z hz using hex
  refine ⟨ball x₀ r, isOpen_ball, mem_ball_self hr,
    fun x hx ↦ (hrs (ball_subset_closedBall hx)).1.1,
    eq_singleton_iff_unique_mem.2 ⟨⟨mem_ball_self hr, hy⟩, fun x hx ↦
      (hrs (ball_subset_closedBall hx.1)).2 hx.2⟩, z, ?_, ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ ↦ dist_nonneg)
      (mem_of_superset hS fun i hi ↦ mem_closedBall.1 (hz i hi).1) hΦx₀)
  · filter_upwards [hS, hP, hΦx₀.eventually_lt_const hr] with i hi hPi hir
    obtain ⟨hzi, hzy, huniq⟩ := hz i hi
    have hzr : z i ∈ ball x₀ r := closedBall_subset_ball hir hzi
    exact ⟨eq_singleton_iff_unique_mem.2 ⟨⟨hzr, hzy⟩, fun x hx ↦
      huniq x (ball_subset_closedBall hx.1) hx.2⟩,
      (hPQ hPi (hrs (ball_subset_closedBall hzr)).1.2).1⟩

omit [CompleteSpace E] in
/-- The persistence of a nondegenerate solution in the interior of a compact set `K`: there `E` need
not be assumed complete, as it is locally compact. -/
private theorem exists_tendsto_inter_preimage_eq_of_isCompact {W : Set E} {x : E}
    (hK : IsCompact K) (hx : x ∈ interior K) (hW : IsOpen W) (hxW : x ∈ W)
    (hconv : TendstoContDiffAt 𝕜 1 Φ Φ₀ l x) (hy : Φ₀ x = y)
    (hinv : (fderiv 𝕜 Φ₀ x).IsInvertible) :
    ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ interior K ∩ W ∧ U ∩ Φ₀ ⁻¹' {y} = {x} ∧
      ∃ w : ι → E, Tendsto w l (𝓝 x) ∧
        ∀ᶠ i in l, U ∩ Φ i ⁻¹' {y} = {w i} ∧ (fderiv 𝕜 (Φ i) (w i)).IsInvertible := by
  have := hK.locallyCompactSpace_of_mem_nhds_of_addGroup (mem_interior_iff_mem_nhds.1 hx)
  have := IsRightUniformAddGroup.completeSpace_of_weaklyLocallyCompactSpace E
  exact exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt
    ((isOpen_interior.inter hW).mem_nhds ⟨hx, hxW⟩) hconv hy hinv

omit [CompleteSpace E] in
/-- **Persistence of the solutions in a compact set.** Let `Φ i → Φ₀` in `C¹` at every point of a
compact set `K`. Suppose that every solution of `Φ₀ x = y` in `K` lies in the interior of `K` and is
nondegenerate. Then there are points `z i x`, converging to `x` along `l` for every solution `x` of
`Φ₀ x = y` in `K`, such that eventually along `l` the map `x ↦ z i x` is a bijection from the
solutions of `Φ₀ x = y` in `K` onto the solutions of `Φ i x = y` in `K`, and `D Φ i` is invertible
at each of the latter. -/
theorem exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt (hK : IsCompact K)
    (hconv : ∀ x ∈ K, TendstoContDiffAt 𝕜 1 Φ Φ₀ l x)
    (hint : K ∩ Φ₀ ⁻¹' {y} ⊆ interior K)
    (hinv : ∀ x ∈ K ∩ Φ₀ ⁻¹' {y}, (fderiv 𝕜 Φ₀ x).IsInvertible) :
    ∃ z : ι → E → E, (∀ x ∈ K ∩ Φ₀ ⁻¹' {y}, Tendsto (fun i ↦ z i x) l (𝓝 x)) ∧
      ∀ᶠ i in l, BijOn (z i) (K ∩ Φ₀ ⁻¹' {y}) (K ∩ Φ i ⁻¹' {y}) ∧
        ∀ x ∈ K ∩ Φ i ⁻¹' {y}, (fderiv 𝕜 (Φ i) x).IsInvertible := by
  obtain rfl | hl := l.eq_or_neBot
  · exact ⟨fun _ x ↦ x, fun _ _ ↦ tendsto_bot, eventually_bot⟩
  set Z := K ∩ Φ₀ ⁻¹' {y}
  -- The limit is continuous on `K`, as a limit of values that converge jointly.
  have hZfin : Z.Finite := hK.finite_inter_preimage_of_isInvertible_fderiv
    (continuousOn_of_tendsto_prod fun x hx ↦
      (hconv x hx).tendsto.mono_left (prod_mono_right l nhdsWithin_le_nhds)) hinv
  -- Disjoint open neighbourhoods `V x` of the finitely many solutions for `Φ₀`.
  obtain ⟨V, hV, hVdisj⟩ := hZfin.t2_separation
  -- Around each solution, it persists uniquely in a neighbourhood `U x ⊆ V x ∩ interior K`.
  have hloc : ∀ x ∈ Z, ∃ U, IsOpen U ∧ x ∈ U ∧ U ⊆ interior K ∩ V x ∧
      ∃ w : ι → E, Tendsto w l (𝓝 x) ∧
        ∀ᶠ i in l, U ∩ Φ i ⁻¹' {y} = {w i} ∧ (fderiv 𝕜 (Φ i) (w i)).IsInvertible := by
    intro x hx
    obtain ⟨U, hU, hxU, hUs, -, w, hw, hev⟩ := exists_tendsto_inter_preimage_eq_of_isCompact hK
      (hint hx) (hV x).2 (hV x).1 (hconv x hx.1) hx.2 (hinv x hx)
    exact ⟨U, hU, hxU, hUs, w, hw, hev⟩
  choose! U hU hxU hUs w hw hev using hloc
  -- Off the neighbourhoods `U x`, the maps `Φ i` eventually do not take the value `y` on `K`.
  have haway : ∀ᶠ i in l, ∀ a ∈ K \ ⋃ x ∈ Z, U x, Φ i a ∈ ({y}ᶜ : Set F) :=
    (hK.diff (isOpen_biUnion fun x hx ↦ hU x hx)).eventually_forall_mem_of_tendsto_prod_nhds
      isOpen_compl_singleton (fun a ha ↦ (hconv a ha.1).tendsto)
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
      (fun x hx ↦ ⟨interior_subset (hUs x hx (hmem x hx).1).1, (hmem x hx).2⟩)
      (fun x hx ↦ (hmem x hx).1) huniq fun a ha ↦ by
        by_contra h
        exact hi a ⟨ha.1, fun haU ↦ h (by simpa only [mem_iUnion, exists_prop] using haU)⟩ ha.2
  refine ⟨hbij, fun y' hy' ↦ ?_⟩
  obtain ⟨x, hx, rfl⟩ := hbij.surjOn hy'
  exact (hall x hx).2

omit [CompleteSpace E] in
/-- **The number of solutions in a compact set is eventually constant.** Under the hypotheses of
`TauCeti.exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt`, eventually along `l`
the equation `Φ i x = y` has as many solutions in `K` as `Φ₀ x = y`. -/
theorem eventually_ncard_inter_preimage_singleton_eq_of_tendstoContDiffAt (hK : IsCompact K)
    (hconv : ∀ x ∈ K, TendstoContDiffAt 𝕜 1 Φ Φ₀ l x)
    (hint : K ∩ Φ₀ ⁻¹' {y} ⊆ interior K)
    (hinv : ∀ x ∈ K ∩ Φ₀ ⁻¹' {y}, (fderiv 𝕜 Φ₀ x).IsInvertible) :
    ∀ᶠ i in l, (K ∩ Φ i ⁻¹' {y}).ncard = (K ∩ Φ₀ ⁻¹' {y}).ncard := by
  obtain ⟨z, -, hev⟩ := exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt
    hK hconv hint hinv
  filter_upwards [hev] with i hi
  rw [← hi.1.image_eq, hi.1.injOn.ncard_image]

/-- **Persistence of a nondegenerate solution on the line, with its rank.** Let `a < x₀` and let
`Φ i → Φ₀` in `C¹` at every point of `[a, x₀]`, with `Φ₀ a ≠ y` and `Φ₀ x₀ = y`. If `deriv Φ₀` does
not vanish at the solutions of `Φ₀ x = y` in `(a, x₀]`, then there are points `z i` converging to
`x₀` along `l` such that eventually `z i > a` is a solution of `Φ i x = y`, with as many solutions
of `Φ i x = y` in `(a, z i)` as `Φ₀ x = y` has in `(a, x₀)`: the `k`th solution after `a` converges
to the `k`th. -/
theorem exists_tendsto_encard_Ioo_inter_preimage_singleton_eq_of_tendstoContDiffAt
    {Φ : ι → ℝ → ℝ} {Φ₀ : ℝ → ℝ} {a x₀ y : ℝ} (hax : a < x₀)
    (hconv : ∀ x ∈ Icc a x₀, TendstoContDiffAt ℝ 1 Φ Φ₀ l x) (ha : Φ₀ a ≠ y) (hy : Φ₀ x₀ = y)
    (hderiv : ∀ x ∈ Ioc a x₀, Φ₀ x = y → deriv Φ₀ x ≠ 0) :
    ∃ z : ι → ℝ, Tendsto z l (𝓝 x₀) ∧ ∀ᶠ i in l, a < z i ∧ Φ i (z i) = y ∧
      (Ioo a (z i) ∩ Φ i ⁻¹' {y}).encard = (Ioo a x₀ ∩ Φ₀ ⁻¹' {y}).encard := by
  have hinv {x : ℝ} (hx : x ∈ Ioc a x₀) (hxy : Φ₀ x = y) : (fderiv ℝ Φ₀ x).IsInvertible := by
    have hd := hderiv x hx hxy
    exact ⟨_, ((differentiableAt_of_deriv_ne_zero hd).hasDerivAt.hasFDerivAt_equiv
      hd).fderiv.symm⟩
  obtain ⟨U, hU, hxU, -, hUx, z, hz, hev⟩ :=
    exists_tendsto_inter_preimage_singleton_eq_singleton_of_tendstoContDiffAt univ_mem
      (hconv x₀ (right_mem_Icc.2 hax.le)) hy (hinv (right_mem_Ioc.2 hax) hy)
  -- In a neighbourhood `(c, d)` of `x₀` the only solutions are `x₀` and `z i`; take `b ∈ (c, x₀)`.
  obtain ⟨c, d, ⟨hcx, hxd⟩, hcd⟩ := mem_nhds_iff_exists_Ioo_subset.1
    (inter_mem (hU.mem_nhds hxU) (Ioi_mem_nhds hax))
  obtain ⟨b, hcb, hbx⟩ := exists_between hcx
  have hbd {t : ℝ} (ht : t ∈ Ico b d) : t ∈ U ∧ a < t := hcd ⟨hcb.trans_le ht.1, ht.2⟩
  have hab : a < b := (hbd ⟨le_rfl, hbx.trans hxd⟩).2
  have hrank {Ψ : ℝ → ℝ} {w : ℝ} (hΨ : U ∩ Ψ ⁻¹' {y} = {w}) (hw : w ∈ Ioo b d) (hΨa : Ψ a ≠ y) :
      Ioo a w ∩ Ψ ⁻¹' {y} = Icc a b ∩ Ψ ⁻¹' {y} := by
    ext t
    refine ⟨fun ⟨ht, hty⟩ => ⟨⟨ht.1.le, le_of_not_gt fun hbt => ht.2.ne ?_⟩, hty⟩,
      fun ⟨ht, hty⟩ => ⟨⟨ht.1.lt_of_ne fun h => hΨa (h ▸ hty), ht.2.trans_lt hw.1⟩, hty⟩⟩
    exact hΨ.subset ⟨(hbd ⟨hbt.le, ht.2.trans hw.2⟩).1, hty⟩
  have hby : Φ₀ b ≠ y := fun h =>
    hbx.ne (hUx.subset ⟨(hbd ⟨le_rfl, hbx.trans hxd⟩).1, h⟩)
  obtain ⟨e, -, he⟩ := exists_tendsto_bijOn_inter_preimage_singleton_of_tendstoContDiffAt
    (isCompact_Icc (a := a) (b := b)) (fun x hx ↦ hconv x (Icc_subset_Icc_right hbx.le hx))
    (y := y) (fun t ⟨ht, hty⟩ => by
      rw [interior_Icc]
      exact ⟨ht.1.lt_of_ne fun h => ha (h ▸ hty), ht.2.lt_of_ne fun h => hby (h ▸ hty)⟩)
    fun t ⟨ht, hty⟩ => hinv ⟨ht.1.lt_of_ne fun h => ha (h ▸ hty), ht.2.trans hbx.le⟩ hty
  refine ⟨z, hz, ?_⟩
  filter_upwards [hev, he, hz.eventually (Ioo_mem_nhds hbx hxd),
    (hconv a (left_mem_Icc.2 hax.le)).tendsto_apply.eventually_ne ha]
    with i ⟨hUi, _⟩ ⟨hbij, _⟩ hzi hai
  refine ⟨hab.trans hzi.1, (hUi.symm.subset (mem_singleton _)).2, ?_⟩
  rw [hrank hUi hzi hai, hrank hUx ⟨hbx, hxd⟩ ha, ← hbij.image_eq, hbij.injOn.encard_image]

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
  -- Solutions in `K` lie in `interior Sᶜ` or some `U x`; so do those of `f t = v`, `v` near `y`.
  have hcover (t : E) (htK : t ∈ K) (hft : f t = y) : t ∈ interior Sᶜ ∪ ⋃ x ∈ Z, U x := by
    rcases hS t ⟨htK, hft⟩ with h | h
    · have htZ : t ∈ Z := ⟨mem_of_mem_nhds h, hft⟩
      exact .inr (mem_biUnion htZ (mem_of_mem_nhds (hUn t htZ)))
    · exact .inl (mem_interior_iff_mem_nhds.2 h)
  obtain ⟨N, hN, hNU⟩ := hK.exists_mem_nhds_inter_preimage_subset_of_forall_eq hf
    (isOpen_interior.union (isOpen_biUnion fun x _ ↦ isOpen_interior.inter (hV x).2)) hcover
  filter_upwards [hN, hZ.eventually_all.2 fun x hx ↦ hWim x hx _ (hUn x hx)] with v hvN hvU
  refine Set.encard_inter_preimage_singleton_eq_of_cover (fun x hx ↦ (hWU x).trans (hWS x hx))
    (fun x hx ↦ (hWi x hx).mono (hWU x)) (hVd.mono fun x ↦ inter_subset_right) hvU
    fun t htS htv ↦ ?_
  simpa only [mem_iUnion, exists_prop] using
    (hNU ⟨hSK htS, mem_preimage.2 (htv ▸ hvN)⟩).resolve_left fun hi ↦ interior_subset hi htS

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

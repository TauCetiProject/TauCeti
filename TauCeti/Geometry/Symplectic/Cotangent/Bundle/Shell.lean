/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Cotangent.Bundle.Domain
import TauCeti.Topology.FiberBundle.Separation

/-!
# Shells of covectors: the outward direction on a disconnected boundary

Let `M` be a smooth Riemannian manifold without boundary, with cotangent bundle `T*M`, canonical
form `ω = -dλ` and radial field `Z = p ∂_p`, the Liouville field of the primitive `-λ`, whose flow
is the fibre dilation `ψ_t(p) = e^t p` (`TauCeti.flowOf_vectorBundleEulerField`). Every cosphere
bundle `{‖p‖ = c}`, `c > 0`, is transverse to `Z`, since the norm of covectors differentiates `Z`
to `‖p‖` (`TauCeti.CotangentBundle.mfderiv_norm_snd_vectorBundleEulerField`).

The graph construction in the proof of Corollary E of Barraud, Damian, Humilière and Oancea asks
that `Z` point out of a domain `U` along all of its boundary `Σ = ∂U`, so that `Ū` is a Liouville
domain. On a connected `Σ` transversality forces this
(`TauCeti.isLiouvilleDomain_setOf_le_of_isPreconnected`). This file shows on shells of covectors
that on a disconnected `Σ` it is a genuine hypothesis, and that a single inward component spoils
the outward ones too.

* **One shell.** For `0 < a < b` the closed shell `Ū = {a ≤ ‖p‖ ≤ b}` has as boundary the two
  cosphere bundles `{‖p‖ = a}` and `{‖p‖ = b}` (`TauCeti.CotangentBundle.frontier_shell`), both
  transverse to `Z`. Along the inner one `Z` points into the shell: its trajectories enter the
  open shell `{a < ‖p‖ < b}` for the times `0 < t < log (b / a)`
  (`TauCeti.CotangentBundle.flowOf_mem_shell_of_norm_snd_eq`, for the shell's own inner sphere).
  So the conclusion of
  `TauCeti.IsLiouvilleDomain.flowOf_notMem` fails, and so does that of
  `TauCeti.IsLiouvilleDomain.injOn_flowOf`: the flow-out `(z, t) ↦ ψ_t(z)` of the boundary is not
  injective, since the inner sphere reaches the outer one at time `log (b / a)`
  (`TauCeti.CotangentBundle.not_injOn_flowOf_frontier_shell`).
* **Two shells.** For `0 < a ≤ b < c ≤ d` let `Ū = {a ≤ ‖p‖ ≤ b} ∪ {c ≤ ‖p‖ ≤ d}`. The sphere
  `{‖p‖ = b}` lies on its boundary
  (`TauCeti.CotangentBundle.mem_frontier_shell_union_of_norm_snd_eq`), and `Z` points out of `Ū`
  along it: the trajectories leave `Ū` for the times `0 < t < log (c / b)`
  (`TauCeti.CotangentBundle.flowOf_notMem_shell_union_of_norm_snd_eq`). Yet they enter the outer
  shell `{c < ‖p‖ < d}` for the times `log (c / b) < t < log (d / b)`
  (`TauCeti.CotangentBundle.flowOf_mem_shell_of_norm_snd_eq`), against the conclusion of
  `TauCeti.IsLiouvilleDomain.flowOf_notMem` for this outward component.

Neither closed set is a Liouville domain for `-λ`, as no nonempty set of nonzero covectors is
(`TauCeti.CotangentBundle.not_isLiouvilleDomain_of_forall_snd_ne_zero`). For a compact `M` the
outer boundary component of a shell still bounds one: the closed codisc bundle `{‖p‖ ≤ b}` of
radius `b > 0`, which contains the zero section and has boundary `{‖p‖ = b}`
(`TauCeti.CotangentBundle.isLiouvilleDomain_setOf_norm_snd_le`,
`TauCeti.CotangentBundle.frontier_setOf_norm_snd_le`). This is how the conclusion of Corollary E
for a shell is reached through its outer component.

## Main results

* `TauCeti.CotangentBundle.frontier_shell`: the boundary of a shell is its two spheres.
* `TauCeti.CotangentBundle.not_injOn_flowOf_frontier_shell`: the radial flow-out of the boundary
  of a shell is not injective.
* `TauCeti.CotangentBundle.flowOf_mem_shell_of_norm_snd_eq`: the radial flow from a sphere
  crosses every shell further out; in particular it enters a shell through its inner sphere.
* `TauCeti.CotangentBundle.flowOf_notMem_shell_union_of_norm_snd_eq`: for two shells the radial
  flow leaves their union along the outer sphere of the inner shell, before it enters the outer
  shell.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Remark 1.3 and the proof of Corollary E.
-/

public section

open Bundle Set Filter
open scoped Manifold Topology

namespace TauCeti

namespace CotangentBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)]

/-! ### The radial flow -/

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- The radial flow line `t ↦ e^t p` of a covector is continuous, and passes through it at `0`. -/
private theorem tendsto_flowOf_nhds_zero (z : CotangentBundle I M) :
    Tendsto (fun t : ℝ ↦ flowOf (vectorBundleEulerField I) t z) (𝓝 0) (𝓝 z) := by
  simp_rw [flowOf_vectorBundleEulerField]
  have hc : Continuous fun t : ℝ ↦ (⟨z.proj, Real.exp t • z.snd⟩ : CotangentBundle I M) :=
    (FiberBundle.continuous_totalSpaceMk _ _ z.proj).comp
      (Real.continuous_exp.smul continuous_const)
  simpa using hc.tendsto 0

omit [FiniteDimensional ℝ E] [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- A point of a set whose radial flow line leaves the set at times arbitrarily close to `0` lies
on the boundary of the set. -/
private theorem mem_frontier_of_eventually_flowOf_notMem {W : Set (CotangentBundle I M)}
    {z : CotangentBundle I M} (hz : z ∈ W) {l : Filter ℝ} [l.NeBot] (hl : l ≤ 𝓝 0)
    (h : ∀ᶠ t in l, flowOf (vectorBundleEulerField I) t z ∉ W) : z ∈ frontier W := by
  refine ⟨subset_closure hz, fun hint ↦ ?_⟩
  have hin : ∀ᶠ t in l, flowOf (vectorBundleEulerField I) t z ∈ W :=
    ((tendsto_flowOf_nhds_zero z).eventually (mem_interior_iff_mem_nhds.1 hint)).filter_mono hl
  exact (h.and hin).exists.elim fun _ ht ↦ ht.1 ht.2

/-! ### One shell -/

/-- **The boundary of a shell of covectors is its two spheres.** For `0 < a ≤ b`, the boundary of
the shell `{a ≤ ‖p‖ ≤ b}` is the union of the cosphere bundles `{‖p‖ = a}` and `{‖p‖ = b}`: the
radial flow leaves the shell through the inner sphere backwards in time, and through the outer
one forwards. -/
theorem frontier_shell {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    frontier {z : CotangentBundle I M | a ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ b} =
      {z | ‖z.snd‖ = a} ∪ {z | ‖z.snd‖ = b} := by
  ext z
  constructor
  · -- A point of the shell off both spheres lies in the open shell, which is open.
    intro hz
    have hzW := ((isClosed_le continuous_const continuous_norm_snd).inter
      (isClosed_le continuous_norm_snd continuous_const)).frontier_subset hz
    by_contra hne
    simp only [mem_union, mem_ofPred_eq, not_or] at hne
    have hopen : IsOpen {z : CotangentBundle I M | a < ‖z.snd‖ ∧ ‖z.snd‖ < b} :=
      (isOpen_lt continuous_const continuous_norm_snd).inter
        (isOpen_lt continuous_norm_snd continuous_const)
    have hsub : {y : CotangentBundle I M | a < ‖y.snd‖ ∧ ‖y.snd‖ < b} ⊆
        interior {y : CotangentBundle I M | a ≤ ‖y.snd‖ ∧ ‖y.snd‖ ≤ b} :=
      hopen.subset_interior_iff.2 fun y hy ↦ ⟨hy.1.le, hy.2.le⟩
    exact hz.2 (hsub ⟨hzW.1.lt_of_ne' hne.1, hzW.2.lt_of_ne hne.2⟩)
  · rintro (hz | hz)
    · refine mem_frontier_of_eventually_flowOf_notMem ⟨hz.ge, hz ▸ hab⟩ (l := 𝓝[<] 0)
        nhdsWithin_le_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with t ht hW
      rw [norm_snd_flowOf_vectorBundleEulerField, hz] at hW
      exact (mul_lt_of_lt_one_left ha (Real.exp_lt_one_iff.2 ht)).not_ge hW.1
    · refine mem_frontier_of_eventually_flowOf_notMem ⟨hz ▸ hab, hz.le⟩ (l := 𝓝[>] 0)
        nhdsWithin_le_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with t ht hW
      rw [norm_snd_flowOf_vectorBundleEulerField, hz] at hW
      exact (lt_mul_of_one_lt_left (ha.trans_le hab) (Real.one_lt_exp_iff.2 ht)).not_ge hW.2

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- **The radial flow from a sphere crosses every shell further out.** For a covector of norm
`b > 0` and `0 < c`, `0 < d`, the radial flow lies in the open shell `{c < ‖p‖ < d}` at the times
`log (c / b) < t < log (d / b)`.

For `c = b` this says that along the inner sphere of the shell `{b ≤ ‖p‖ ≤ d}` the radial field
points into it, for the times `0 < t < log (d / b)`. With two shells `{a ≤ ‖p‖ ≤ b}` and
`{c ≤ ‖p‖ ≤ d}`, `b < c`, the radial field points out of their union along the outer sphere
`{‖p‖ = b}` of the inner one
(`TauCeti.CotangentBundle.flowOf_notMem_shell_union_of_norm_snd_eq`), and yet the flow from this
boundary component enters the outer shell: one inward boundary component spoils the outward ones
too. A Liouville domain is never entered by the Liouville flow through its boundary
(`TauCeti.IsLiouvilleDomain.flowOf_notMem`). -/
theorem flowOf_mem_shell_of_norm_snd_eq {b c d t : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {z : CotangentBundle I M} (hz : ‖z.snd‖ = b) (hct : Real.log (c / b) < t)
    (htd : t < Real.log (d / b)) :
    c < ‖(flowOf (vectorBundleEulerField I) t z).snd‖ ∧
      ‖(flowOf (vectorBundleEulerField I) t z).snd‖ < d := by
  rw [norm_snd_flowOf_vectorBundleEulerField, hz, ← div_lt_iff₀ hb, ← lt_div_iff₀ hb]
  exact ⟨(Real.log_lt_iff_lt_exp (div_pos hc hb)).1 hct,
    (Real.lt_log_iff_exp_lt (div_pos hd hb)).1 htd⟩

/-- **The radial flow-out of the boundary of a shell is not injective.** On a nonempty manifold of
positive dimension, for `0 < a < b`, the map `(z, t) ↦ e^t z` is not injective on the product of
the boundary of the shell `{a ≤ ‖p‖ ≤ b}` with `ℝ`: a covector `z` of norm `a` and the covector
`(b / a) z` of norm `b` reach `(b / a) z` at the times `log (b / a)` and `0`. The Liouville
trajectories through the boundary of a Liouville domain are disjoint
(`TauCeti.IsLiouvilleDomain.injOn_flowOf`). -/
theorem not_injOn_flowOf_frontier_shell [Nonempty M] [Nontrivial E] {a b : ℝ} (ha : 0 < a)
    (hab : a < b) :
    ¬ InjOn (fun p : CotangentBundle I M × ℝ ↦ flowOf (vectorBundleEulerField I) p.2 p.1)
      (frontier {z : CotangentBundle I M | a ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ b} ×ˢ univ) := by
  intro hinj
  obtain ⟨z, hz⟩ := exists_norm_snd_eq (I := I) (M := M) ha.le
  have ht : 0 < Real.log (b / a) := Real.log_pos ((one_lt_div ha).2 hab)
  set w := flowOf (vectorBundleEulerField I) (Real.log (b / a)) z
  have hw : ‖w.snd‖ = b := by
    rw [norm_snd_flowOf_vectorBundleEulerField, Real.exp_log (div_pos (ha.trans hab) ha), hz,
      div_mul_cancel₀ _ ha.ne']
  have := hinj (x₁ := (z, Real.log (b / a))) (x₂ := (w, 0))
    ⟨by rw [frontier_shell ha hab.le]; exact Or.inl hz, mem_univ _⟩
    ⟨by rw [frontier_shell ha hab.le]; exact Or.inr hw, mem_univ _⟩
    (flowOf_zero _ w).symm
  exact ht.ne' (congrArg Prod.snd this)

/-! ### Two shells -/

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- **Along the outer sphere of the inner of two shells the radial field points outwards.** For
`0 < b < c` and a covector of norm `b`, the radial flow avoids the union of the shells
`{a ≤ ‖p‖ ≤ b}` and `{c ≤ ‖p‖ ≤ d}` at the times `0 < t < log (c / b)`. -/
theorem flowOf_notMem_shell_union_of_norm_snd_eq {a b c d t : ℝ} (hb : 0 < b) (hbc : b < c)
    {z : CotangentBundle I M} (hz : ‖z.snd‖ = b) (ht₀ : 0 < t) (ht : t < Real.log (c / b)) :
    flowOf (vectorBundleEulerField I) t z ∉
      {z : CotangentBundle I M | a ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ b} ∪
        {z | c ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ d} := by
  have h := flowOf_mem_shell_of_norm_snd_eq hb hb (hb.trans hbc) hz
    (by rwa [div_self hb.ne', Real.log_one]) ht
  rintro (hW | hW)
  · exact h.1.not_ge hW.2
  · exact h.2.not_ge hW.1

omit [FiniteDimensional ℝ E]
  [IsContMDiffRiemannianBundle I (⊤ : ℕ∞) E (fun x : M ↦ TangentSpace I x)] in
/-- **The outer sphere of the inner of two shells lies on the boundary of their union.** For
`a ≤ b < c` with `0 < b`, a covector of norm `b` is a boundary point of the union of the shells
`{a ≤ ‖p‖ ≤ b}` and `{c ≤ ‖p‖ ≤ d}`. -/
theorem mem_frontier_shell_union_of_norm_snd_eq {a b c d : ℝ} (hb : 0 < b) (hab : a ≤ b)
    (hbc : b < c) {z : CotangentBundle I M} (hz : ‖z.snd‖ = b) :
    z ∈ frontier ({z : CotangentBundle I M | a ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ b} ∪
      {z | c ≤ ‖z.snd‖ ∧ ‖z.snd‖ ≤ d}) := by
  refine mem_frontier_of_eventually_flowOf_notMem (Or.inl ⟨hz ▸ hab, hz.le⟩) (l := 𝓝[>] 0)
    nhdsWithin_le_nhds ?_
  filter_upwards [Ioo_mem_nhdsGT (Real.log_pos ((one_lt_div hb).2 hbc))] with t ht
  exact flowOf_notMem_shell_union_of_norm_snd_eq hb hbc hz ht.1 ht.2

end CotangentBundle

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.ReturnDerivative
public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
import TauCeti.Dynamics.Flow.PeriodBound
import TauCeti.Geometry.Manifold.Flow.LeastPeriod
import TauCeti.Geometry.Manifold.Flow.RestPoint

/-!
# Nondegenerate closed orbits are isolated

Let `v` be a `C¹` vector field on a boundaryless Banach manifold `M`, and let `p` be a
point returning to itself at time `T₀`. Choose a `C¹` function `g` with `dg_p (v p) ≠ 0`, so the
level `{g = g p}` is transverse to `v`, and let `P = flowTransition v g T₀ p` be
the return branch of this section. The closed orbit through `p` is *nondegenerate* (at return time
`T₀`) when `1` is not an eigenvalue of the linearized return map
`TauCeti.returnDerivative v g T₀ p`. By `TauCeti.hasEigenvalue_returnDerivative_iff` this does
not depend on the section or on the base point, and by
`TauCeti.hasEigenvalue_normalReturnDerivative_iff` it is the same as asking that `1` is not an
eigenvalue of the normal return derivative.

The closed-orbit equation `Φ_t(z) = z` is underdetermined in the unknowns `(t, z)`: every point of
a closed orbit solves it, with the same period. Restricting `z` to the section removes this time
translation, and turns the equation into the fixed-point equation `P y = y` of the return branch,
whose unknown and target both have the dimension of the section. Nondegeneracy says exactly that
`p` is a nondegenerate fixed point of `P` in the sense of `TauCeti.IsNondegenerateFixedPt`
(`TauCeti.isNondegenerateFixedPt_flowTransition_iff`). The linearized return map vanishes on
`v p` and maps into `ker dg_p`, so `DP_p - 1` is injective on all of `T_pM` as soon as its
restriction to `ker dg_p` is.

The fixed-point criterion works for arbitrary level functions, even in the constant-time case.
The isolation and finiteness results assume finite dimension. In this setting nondegenerate
fixed points are isolated, so `p` is the only fixed point of `P` near `p`
(`TauCeti.eventually_eq_of_isFixedPt_flowTransition`). For a transverse section, flowing a nearby
closed orbit into the section shows that nondegenerate closed orbits are isolated
together with their periods (`TauCeti.eventually_fst_eq_and_exists_flowOf_eq_snd`): if `z` is
close to `p`, `t` is close to `T₀` and `Φ_t(z) = z`, then `t = T₀` and `z` lies on the trajectory
of `p`. The same holds near `k T₀` when the `k`-th power of the linearized return map has no
eigenvalue `1` (`TauCeti.eventually_fst_eq_natCast_mul_and_exists_flowOf_eq_snd`), the
nondegeneracy of the `k`-fold cover of the orbit.

A compact set `S` of pairs `(t, z)` in the flow domain all of whose closed-orbit solutions are
nondegenerate, typically `S = [a, b] × K` for a compact window `K` of a complete field or of a
compact manifold, contains only finitely many
closed orbits: there are finitely many representatives `(t, y)` such that every solution in `S`
has one of these periods and lies on the corresponding trajectory
(`TauCeti.exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd`), and in particular finitely many
periods occur (`TauCeti.finite_image_fst_setOf_flowOf_eq`). Equilibria solve `Φ_t(z) = z` for
every `t` and have no transverse section, so the hypothesis excludes zeros of `v` from `S`.
For a compact set `K` all of whose returns at times in `(0, A]` are nondegenerate, these return
times are bounded away from `0`, so the closed orbits through `K` of period at most `A` are those of
a compact window `[ε, A] × K`. They are finitely many, and can be listed by points of `K` on
pairwise distinct orbits together with their least periods
(`TauCeti.exists_finset_forall_flowOf_eq_of_isCompact`).

**Closed orbits of bounded period near a trajectory.** Let the trajectory of `p` be defined on
`[0, B]`, and suppose that every return of `p` to itself at a time `t ∈ (0, B]` is nondegenerate.
Then every closed orbit of period at most `B` through a point near `p` is the closed orbit of `p`
itself, and there is none if `p` does not return before the time `B`: if `z` is close to `p` and
returns to itself at a time `t ∈ (0, B]`, then `p` returns to itself at time `t` and `z` lies on
the trajectory of `p`
(`TauCeti.eventually_forall_mem_Ioc_flowOf_eq_and_exists_flowOf_eq`). Hence every such return of
`z` is nondegenerate, for every section transverse to `v` at `z`
(`TauCeti.eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative`). The hypothesis excludes
zeros of `v`, which return at every time. The proof covers the compact interval of times `[0, B]`
by three kinds of neighbourhoods: near the time `0` the positive return times are bounded away from
zero, since `v p ≠ 0` (`TauCeti.exists_pos_period_le_nhds_flowOf`); near a time at which `p` does
not return to itself, nearby points do not return either, by continuity of the flow; and near a
return time of `p` the isolation of nondegenerate closed orbits applies. When `p` has least period
`T₀`, its returns are at the multiples `k T₀`, so the hypothesis asks that the covers of the orbit
of period at most `B` be nondegenerate, a condition on the powers of one linearized return map.

Isolation and finiteness of nondegenerate closed orbits are the fixed-field statements of the
Kupka–Smale theorem, whose perturbation arguments treat the closed orbits of bounded period in a
compact window one at a time.

## Main results

* `TauCeti.isNondegenerateFixedPt_flowTransition_iff`: the return branch has a nondegenerate fixed
  point at `p` exactly when the linearized return map has no eigenvalue `1`.
* `TauCeti.eventually_eq_of_isFixedPt_flowTransition`: then `p` is the only fixed point of the
  return branch near `p`.
* `TauCeti.eventually_fst_eq_and_exists_flowOf_eq_snd`: a nondegenerate closed orbit is isolated,
  and its period is locally unique.
* `TauCeti.eventually_fst_eq_natCast_mul_and_exists_flowOf_eq_snd`: the same for an iterate.
* `TauCeti.exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd`,
  `TauCeti.finite_image_fst_setOf_flowOf_eq`: a compact set of nondegenerate closed-orbit solutions
  in the flow domain meets finitely many closed orbits, with finitely many periods.
* `TauCeti.exists_finset_forall_flowOf_eq_of_isCompact`: the closed orbits of bounded period
  through a compact set are finitely many, listed by representatives with their least periods.
* `TauCeti.eventually_forall_mem_Ioc_flowOf_eq_and_exists_flowOf_eq`: if the returns of `p` up
  to time `B` are nondegenerate, the closed orbits of period at most `B` near `p` are that of `p`.
* `TauCeti.eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative`: and they are
  nondegenerate.
* `TauCeti.exists_not_hasEigenvalue_returnDerivative_flowOf`: nondegeneracy of a closed orbit
  does not depend on the point of the orbit.

## References

* J. Palis, W. de Melo, *Geometric Theory of Dynamical Systems*, Springer 1982, Chapter 3
  (hyperbolic closed orbits and the Kupka–Smale theorem).
* M. M. Peixoto, *On an approximation theorem of Kupka and Smale*, J. Differential Equations 3
  (1967), 214–227, §2.
-/

public section

open Function Manifold Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {v : (x : M) → TangentSpace I x} {g : M → ℝ} {T₀ : ℝ} {p : M}

variable (hv : CMDiff 1 (fun y ↦ (⟨y, v y⟩ : TangentBundle I M)))
include hv

section Local

variable (hP : (T₀, p) ∈ flowDomain v) (hp : flowOf v T₀ p = p)
include hP hp

/-- **Nondegenerate return branches.** If `p` returns to itself at time `T₀`, the transition for
any level function has a nondegenerate fixed point at `p` exactly when `1` is not an eigenvalue
of its derivative. -/
theorem isNondegenerateFixedPt_flowTransition_iff [CompleteSpace E] :
    IsNondegenerateFixedPt I (flowTransition v g T₀ p) p ↔
      ¬(returnDerivative v g T₀ p).HasEigenvalue 1 := by
  have hfix : IsFixedPt (flowTransition v g T₀ p) p := by
    rw [IsFixedPt, flowTransition_self, hp]
  have hdiff : MDifferentiableAt I I (flowTransition v g T₀ p) p :=
    mdifferentiableAt_flowTransition hv hP
  rw [isNondegenerateFixedPt_iff]
  constructor
  · rintro ⟨-, -, h⟩ h1
    obtain ⟨w, hw⟩ := h1.exists_hasEigenvector
    have hw1 := hw.apply_eq_smul
    rw [one_smul, returnDerivative_apply] at hw1
    exact hw.2 (h w hw1)
  · refine fun h1 ↦ ⟨hfix, hdiff, fun w hw ↦ by_contra fun hw0 ↦ h1 ?_⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hw0⟩
    rw [one_smul, returnDerivative_apply]
    exact hw

/-- At a nonstationary return, absence of the eigenvalue one forces a transverse hit.
In the constant-time case the return derivative fixes the nonzero velocity. -/
theorem transverse_of_not_hasEigenvalue_returnDerivative [CompleteSpace E] (hvp : v p ≠ 0)
    (hnd : ¬(returnDerivative v g T₀ p).HasEigenvalue 1) :
    ContMDiffAt I 𝓘(ℝ) 1 g p ∧ mvfderiv I g p (v p) ≠ 0 := by
  rcases flowHittingTime_eq_const_or_transverse (v := v) (g := g) (T := T₀) (p := p) with
    ht | ⟨-, -, hg⟩
  · have he : flowTransition v g T₀ p = flowOf v T₀ := by
      ext z
      rw [flowTransition_apply, ht]
    refine False.elim (hnd (Module.End.hasEigenvalue_of_hasEigenvector (x := v p)
      ⟨Module.End.mem_eigenspace_iff.2 ?_, hvp⟩))
    rw [returnDerivative_apply, he, one_smul]
    exact (mfderiv_flowOf_apply_self hv hP).trans (congrArg v hp)
  rwa [hp] at hg

variable [FiniteDimensional ℝ E]

/-- **The fixed point of a nondegenerate return branch is isolated.** If `1` is not an eigenvalue
of the linearized return map, then `p` is the only fixed point of the return branch near `p`. -/
theorem eventually_eq_of_isFixedPt_flowTransition
    (hnd : ¬(returnDerivative v g T₀ p).HasEigenvalue 1) :
    ∀ᶠ y in 𝓝 p, IsFixedPt (flowTransition v g T₀ p) y → y = p := by
  have h := ((isNondegenerateFixedPt_flowTransition_iff (g := g) hv hP hp).2
    hnd).eventually_not_isFixedPt
  rw [eventually_nhdsWithin_iff] at h
  filter_upwards [h] with y hy hfix
  by_contra hne
  exact hy (mem_compl_singleton_iff.2 hne) hfix

variable (hvp : v p ≠ 0)
include hvp

/-- **Nondegenerate closed orbits are isolated.** Let `p` be a nonstationary return at
time `T₀` and suppose the linearized return map has no eigenvalue `1`.
If `(t, z)` is close to `(T₀, p)` and `z` returns to itself at time `t`, then `t = T₀` and `z`
lies on the trajectory of `p`. -/
theorem eventually_fst_eq_and_exists_flowOf_eq_snd
    (hnd : ¬(returnDerivative v g T₀ p).HasEigenvalue 1) :
    ∀ᶠ x in 𝓝 (T₀, p), flowOf v x.1 x.2 = x.2 →
      x.1 = T₀ ∧ ∃ s, (s, p) ∈ flowDomain v ∧ flowOf v s p = x.2 := by
  obtain ⟨hg, hgv⟩ := transverse_of_not_hasEigenvalue_returnDerivative hv hP hp hvp hnd
  have h0 : ((0 : ℝ), p) ∈ flowDomain v := mem_flowDomain_zero (hv p)
  have hp0 : flowOf v 0 p = p := flowOf_zero v p
  have hg0 : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v 0 p) := by rwa [hp0]
  have hgv0 : mvfderiv I g (flowOf v 0 p) (v (flowOf v 0 p)) ≠ 0 := by rwa [hp0]
  have hgP : ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v T₀ p) := by rwa [hp]
  have hgvP : mvfderiv I g (flowOf v T₀ p) (v (flowOf v T₀ p)) ≠ 0 := by rwa [hp]
  -- The time-`0` transition `π` flows each point near `p` for a short time into the section
  -- `{g = g p}`; it fixes `p`.
  set π := flowTransition v g 0 p
  have hπ : Tendsto π (𝓝 p) (𝓝 p) := by
    have h := (continuousAt_flowTransition (g := g) hv h0).tendsto
    rwa [flowTransition_self, hp0] at h
  have hsnd : Tendsto Prod.snd (𝓝 (T₀, p)) (𝓝 p) := continuousAt_snd.tendsto
  have hlift : Tendsto (fun x : ℝ × M ↦ (x.1, π x.2)) (𝓝 (T₀, p)) (𝓝 (T₀, p)) :=
    continuousAt_fst.tendsto.prodMk_nhds (hπ.comp hsnd)
  filter_upwards [hsnd.eventually (eventually_flowHittingTime hv h0 hg0 hgv0),
    hlift.eventually (eventually_eq_flowHittingTime_iff hv hP hgP hgvP),
    (hπ.comp hsnd).eventually (eventually_eq_of_isFixedPt_flowTransition hv hP hp hnd),
    (isOpen_flowDomain hv).mem_nhds hP]
    with ⟨t, z⟩ ⟨hτ, hτg⟩ hiff hfix hx hper
  dsimp only [comp_apply] at hτ hτg hiff hfix hx hper ⊢
  -- The point `π z` of the section returns to itself at time `t`, so `t` is its hitting time of
  -- the section and `π z` is a fixed point of the return branch, hence `π z = p`.
  have hπz : π z = flowOf v (flowHittingTime v g 0 p z) z := flowTransition_apply v g 0 p z
  obtain ⟨-, hπper⟩ := flowOf_flowOf_of_flowOf_eq hv hx hper
  rw [← hπz] at hπper
  have hlevel : g (flowOf v t (π z)) = g (flowOf v T₀ p) := by
    rw [hπper, hπz, hτg, hp0, hp]
  have ht := hiff.1 hlevel
  have hπp : π z = p := hfix (by rw [IsFixedPt, flowTransition_apply, ← ht, hπper])
  refine ⟨by rw [ht, hπp, flowHittingTime_self], -flowHittingTime v g 0 p z, ?_, ?_⟩
  · have h := neg_mem_flowDomain_flowOf hv hτ
    rwa [← hπz, hπp] at h
  · have h := flowOf_neg_flowOf hv hτ
    rwa [← hπz, hπp] at h

/-- **Nondegenerate iterates of closed orbits are isolated.** Let `p` be a nonstationary return
at time `T₀` and suppose the `k`-th power of the linearized return map has no eigenvalue `1`.
This forces `k ≠ 0`. If `(t, z)` is close to `(k T₀, p)` and `z`
returns to itself at time `t`, then `t = k T₀` and `z` lies on the trajectory of `p`. -/
theorem eventually_fst_eq_natCast_mul_and_exists_flowOf_eq_snd {k : ℕ}
    (hnd : ¬(returnDerivative v g T₀ p ^ k).HasEigenvalue 1) :
    ∀ᶠ x in 𝓝 ((k : ℝ) * T₀, p), flowOf v x.1 x.2 = x.2 →
      x.1 = k * T₀ ∧ ∃ s, (s, p) ∈ flowDomain v ∧ flowOf v s p = x.2 := by
  have hk : k ≠ 0 := by
    rintro rfl
    exact hnd (Module.End.hasEigenvalue_of_hasEigenvector (x := v p)
      ⟨Module.End.mem_eigenspace_iff.2 (by simp), hvp⟩)
  obtain ⟨hkP, hkp⟩ := flowOf_natCast_mul_of_flowOf_eq hv hP hp k
  rw [← returnDerivative_natCast_mul hv hP hp hk] at hnd
  exact eventually_fst_eq_and_exists_flowOf_eq_snd hv hkP hkp hvp hnd

end Local

variable [FiniteDimensional ℝ E]

section Compact

variable {S : Set (ℝ × M)} (hS : IsCompact S) (hSD : S ⊆ flowDomain v)
  (hnd : ∀ x ∈ S, flowOf v x.1 x.2 = x.2 → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
    mvfderiv I g x.2 (v x.2) ≠ 0 ∧ ¬(returnDerivative v g x.1 x.2).HasEigenvalue 1)
include hS hSD hnd

/-- **Finitely many nondegenerate closed orbits in a compact window.** Let `S` be a compact
subset of the flow domain, a set of pairs `(t, z)` such that whenever `z` returns to itself at
time `t`, the closed orbit through `z` is nondegenerate at return time `t` for some transverse
section. Then there are finitely many such pairs `(t, y)` in `S` such that every pair `(t', z)`
in `S` with `z` returning to itself at time `t'` has `t' = t` and `z` on the trajectory of `y` for
one of them. -/
theorem exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd :
    ∃ F : Finset (ℝ × M), (∀ y ∈ F, y ∈ S ∧ flowOf v y.1 y.2 = y.2) ∧
      ∀ x ∈ S, flowOf v x.1 x.2 = x.2 → ∃ y ∈ F, x.1 = y.1 ∧
        ∃ s, (s, y.2) ∈ flowDomain v ∧ flowOf v s y.2 = x.2 := by
  have hcont : ContinuousOn (fun x : ℝ × M ↦ (flowOf v x.1 x.2, x.2)) S :=
    ((contMDiffOn_flowOf le_rfl hv).continuousOn.mono hSD).prodMk continuous_snd.continuousOn
  set C := {x ∈ S | flowOf v x.1 x.2 = x.2}
  have hC : IsCompact C :=
    hS.of_isClosed_subset (hcont.preimage_isClosed_of_isClosed hS.isClosed isClosed_diagonal)
      fun _ hx ↦ hx.1
  -- Around each solution, the other solutions share its period and lie on its trajectory.
  obtain ⟨F, hF⟩ := hC.elim_nhds_subcover' (fun y _ ↦ {x : ℝ × M |
      flowOf v x.1 x.2 = x.2 → x.1 = y.1 ∧ ∃ s, (s, y.2) ∈ flowDomain v ∧ flowOf v s y.2 = x.2})
    fun y hy ↦ by
      obtain ⟨g, -, hgv, hndy⟩ := hnd y hy.1 hy.2
      exact eventually_fst_eq_and_exists_flowOf_eq_snd hv (hSD hy.1) hy.2
        (fun h ↦ hgv (by rw [h, map_zero])) hndy
  refine ⟨F.map (Embedding.subtype _), fun y hy ↦ ?_, fun x hxS hx ↦ ?_⟩
  · obtain ⟨y, -, rfl⟩ := Finset.mem_map.1 hy
    exact y.property
  · obtain ⟨y, hyF, hxy⟩ := mem_iUnion₂.1 (hF ⟨hxS, hx⟩)
    exact ⟨y, Finset.mem_map_of_mem _ hyF, hxy hx⟩

/-- **Finitely many periods of nondegenerate closed orbits in a compact window.** Under the
hypotheses of `TauCeti.exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd`, only finitely many
return times `t` occur among the pairs `(t, z)` in `S` with `z` returning to itself at time `t`. -/
theorem finite_image_fst_setOf_flowOf_eq :
    (Prod.fst '' {x ∈ S | flowOf v x.1 x.2 = x.2}).Finite := by
  obtain ⟨F, -, hF⟩ := exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd hv hS hSD hnd
  refine (F.finite_toSet.image Prod.fst).subset ?_
  rintro _ ⟨x, ⟨hxS, hx⟩, rfl⟩
  obtain ⟨y, hyF, hfst, -⟩ := hF x hxS hx
  exact ⟨y, hyF, hfst.symm⟩

end Compact

section CompactWindow

/-- **Finitely many closed orbits of bounded period through a compact set.** If every return of a
point of the compact set `K` to itself at a time in `(0, A]` is nondegenerate, there are finitely
many points `p` of `K` with least periods `T ∈ (0, A]`, on pairwise distinct orbits, such that
every point of `K` returning to itself at a time in `(0, A]` lies on one of their orbits. -/
theorem exists_finset_forall_flowOf_eq_of_isCompact {K : Set M} (hK : IsCompact K) {A : ℝ}
    (hdom : ∀ x ∈ K, ∀ t ∈ Icc 0 A, (t, x) ∈ flowDomain v)
    (hnd : ∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x ∧
      mvfderiv I g x (v x) ≠ 0 ∧ ¬(returnDerivative v g t x).HasEigenvalue 1) :
    ∃ F : Finset (ℝ × M), (∀ y ∈ F, y.1 ∈ Ioc 0 A ∧ y.2 ∈ K ∧ flowOf v y.1 y.2 = y.2 ∧
      ∀ t ∈ Ioo 0 y.1, flowOf v t y.2 ≠ y.2) ∧
      (∀ y ∈ F, ∀ y' ∈ F, y ≠ y' → ∀ s, flowOf v s y.2 ≠ y'.2) ∧
      ∀ x ∈ K, ∀ t ∈ Ioc 0 A, flowOf v t x = x → ∃ y ∈ F, ∃ r, flowOf v r y.2 = x := by
  classical
  rcases le_or_gt A 0 with hA | hA
  · exact ⟨∅, by simp, by simp, fun x _ t ht ↦ absurd (ht.1.trans_le ht.2) hA.not_gt⟩
  -- A zero of `v` returns to itself at every time, with no transverse section.
  have hK0 : ∀ x ∈ K, v x ≠ 0 := fun x hx h0 ↦ by
    obtain ⟨g, -, hgv, -⟩ := hnd x hx A ⟨hA, le_rfl⟩ (flowOf_eq_self_of_eq_zero hv h0 A)
    exact hgv (by rw [h0, map_zero])
  -- The return times through `K` are at least some `ε > 0`, so the closed orbits through `K` of
  -- period at most `A` are those of the compact window `[ε, A] × K`, where they are finitely many.
  obtain ⟨ε, hε, hεK⟩ := exists_pos_eventually_period_le_of_isCompact_of_locally hK
    (P := fun x T ↦ flowOf v T x = x) fun x hx ↦ exists_pos_period_le_nhds_flowOf hv (hK0 x hx)
  have hSD : Icc ε A ×ˢ K ⊆ flowDomain v := fun z hz ↦
    hdom z.2 hz.2 z.1 ⟨hε.le.trans hz.1.1, hz.1.2⟩
  obtain ⟨F, hFS, hF⟩ := exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd hv
    (isCompact_Icc.prod hK) hSD fun z hz hzz ↦ hnd z.2 hz.2 z.1 ⟨hε.trans_le hz.1.1, hz.1.2⟩ hzz
  -- Choose one representative, with its least period, for each orbit image.
  have hrep (y : ℝ × M) (hy : y ∈ F) : ∃ T ∈ Ioc 0 A, flowOf v T y.2 = y.2 ∧
      ∀ t ∈ Ioo 0 T, flowOf v t y.2 ≠ y.2 := by
    obtain ⟨T, hT, hTy, hmin⟩ := exists_mem_Ioc_flowOf_eq_and_forall_mem_Ioo_flowOf_ne hv
      (hε.trans_le (hFS y hy).1.1.1) (hSD (hFS y hy).1) (hFS y hy).2 (hK0 _ (hFS y hy).1.2)
    exact ⟨T, ⟨hT.1, hT.2.trans (hFS y hy).1.1.2⟩, hTy, hmin⟩
  let ι := ↥(F.image fun y : ℝ × M ↦ range fun r ↦ flowOf v r y.2)
  choose y hyF hyo using fun o : ι ↦ Finset.mem_image.1 o.property
  choose T hT hTp hTmin using fun o ↦ hrep (y o) (hyF o)
  refine ⟨Finset.univ.image fun o ↦ (T o, (y o).2), ?_, ?_, fun x hx t ht hxx ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ o rfl
    exact ⟨hT o, (hFS _ (hyF o)).1.2, hTp o, hTmin o⟩
  · simp only [Finset.mem_image, Finset.mem_univ, true_and, forall_exists_index]
    rintro _ o rfl _ o' rfl hoo' s hs
    refine hoo' (congrArg (fun o : ι ↦ (T o, (y o).2)) (Subtype.ext ?_))
    exact (hyo o).symm.trans ((range_flowOf_eq_of_flowOf_eq hv (hSD (hFS _ (hyF o)).1)
      (hFS _ (hyF o)).2 (hε.trans_le (hFS _ (hyF o)).1.1.1).ne' hs).symm.trans (hyo o'))
  · obtain ⟨y', hy'F, -, s, -, hsx⟩ := hF (t, x)
      ⟨⟨hεK.self_of_nhdsSet x hx t ht.1 hxx, ht.2⟩, hx⟩ hxx
    let o : ι := ⟨_, Finset.mem_image_of_mem _ hy'F⟩
    have hxo : x ∈ range fun r ↦ flowOf v r (y o).2 := by
      rw [hyo o]
      exact ⟨s, hsx⟩
    obtain ⟨r, hr⟩ := hxo
    exact ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ o), r, hr⟩

end CompactWindow

section BoundedPeriod

variable {B : ℝ} (hdom : ∀ t ∈ Icc 0 B, (t, p) ∈ flowDomain v)
  (hnd : ∀ t ∈ Ioc 0 B, flowOf v t p = p → ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g p ∧
    mvfderiv I g p (v p) ≠ 0 ∧ ¬(returnDerivative v g t p).HasEigenvalue 1)
include hdom hnd

/-- **Closed orbits of bounded period near a trajectory.** Let the trajectory of `p` be defined on
`[0, B]`, and suppose that every return of `p` to itself at a time `t ∈ (0, B]` is nondegenerate
for some section transverse to `v`. Then for `z` near `p`, every return of `z` to itself at a time
`t ∈ (0, B]` is a return of `p` at the same time, and `z` lies on the trajectory of `p`. In
particular, if `p` does not return to itself before the time `B`, no point near `p` does. -/
theorem eventually_forall_mem_Ioc_flowOf_eq_and_exists_flowOf_eq :
    ∀ᶠ z in 𝓝 p, ∀ t ∈ Ioc 0 B, flowOf v t z = z →
      flowOf v t p = p ∧ ∃ s, (s, p) ∈ flowDomain v ∧ flowOf v s p = z := by
  rcases le_or_gt B 0 with hB | hB
  · exact Eventually.of_forall fun z t ht ↦ absurd (ht.1.trans_le ht.2) hB.not_gt
  -- A zero of `v` returns to itself at every time, with no transverse section, so `v p ≠ 0`.
  have hvp : v p ≠ 0 := fun h0 ↦ by
    obtain ⟨g, -, hgv, -⟩ := hnd B ⟨hB, le_rfl⟩ (flowOf_eq_self_of_eq_zero hv h0 B)
    exact hgv (by rw [h0, map_zero])
  -- By compactness of `[0, B]`, it suffices to prove the statement for `(t, z)` near `(t₀, p)`,
  -- for each `t₀ ∈ [0, B]`.
  have key (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 B) : ∀ᶠ x : ℝ × M in 𝓝 (t₀, p), x.1 ∈ Ioc 0 B →
      flowOf v x.1 x.2 = x.2 → flowOf v x.1 p = p ∧
        ∃ s, (s, p) ∈ flowDomain v ∧ flowOf v s p = x.2 := by
    rcases eq_or_ne t₀ 0 with rfl | ht₀0
    · -- Near the time `0`, positive return times near `p` are bounded below.
      obtain ⟨ε, hε, U, hU, hbound⟩ := exists_pos_period_le_nhds_flowOf hv hvp
      filter_upwards [prod_mem_nhds (Iio_mem_nhds hε) hU] with x hx hxB hxx
      exact absurd (hbound x.2 hx.2 x.1 hxB.1 hxx) (not_le.2 hx.1)
    by_cases hret : flowOf v t₀ p = p
    · -- Near a return time of `p`, nondegenerate closed orbits are isolated.
      obtain ⟨g, -, -, hndg⟩ := hnd t₀ ⟨ht₀.1.lt_of_ne' ht₀0, ht₀.2⟩ hret
      filter_upwards [eventually_fst_eq_and_exists_flowOf_eq_snd hv (hdom t₀ ht₀) hret hvp hndg]
        with x hx _ hxx
      obtain ⟨hx₁, hx₂⟩ := hx hxx
      exact ⟨hx₁ ▸ hret, hx₂⟩
    · -- Near a time at which `p` does not return, nearby points do not return either.
      have hflow := (mdifferentiableAt_flowOf_prod hv (hdom t₀ ht₀)).continuousAt
      filter_upwards [(hflow.prodMk continuousAt_snd).preimage_mem_nhds
        ((isOpen_ne_fun continuous_fst continuous_snd).mem_nhds hret)] with x hx _ hxx
      exact absurd hxx hx
  filter_upwards [isCompact_Icc.eventually_forall_of_forall_eventually (x₀ := p)
    (P := fun z t ↦ t ∈ Ioc 0 B → flowOf v t z = z →
      flowOf v t p = p ∧ ∃ s, (s, p) ∈ flowDomain v ∧ flowOf v s p = z)
    fun t₀ ht₀ ↦ (continuous_swap.tendsto (p, t₀)).eventually (key t₀ ht₀)] with z hz t ht
  exact hz t (Ioc_subset_Icc_self ht) ht

/-- **Closed orbits of bounded period near a trajectory are nondegenerate.** Let the trajectory of
`p` be defined on `[0, B]`, and suppose that every return of `p` to itself at a time `t ∈ (0, B]`
is nondegenerate for some section transverse to `v`. Then for `z` near `p`, every return of `z` to
itself at a time `t ∈ (0, B]` is nondegenerate, for every section transverse to `v` at `z`. -/
theorem eventually_forall_mem_Ioc_not_hasEigenvalue_returnDerivative :
    ∀ᶠ z in 𝓝 p, ∀ t ∈ Ioc 0 B, flowOf v t z = z →
      ∀ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g z → mvfderiv I g z (v z) ≠ 0 →
        ¬(returnDerivative v g t z).HasEigenvalue 1 := by
  filter_upwards [eventually_forall_mem_Ioc_flowOf_eq_and_exists_flowOf_eq hv hdom hnd]
    with z hz t ht hzz g' hg' hg'v
  obtain ⟨htp, s, -, hsz⟩ := hz t ht hzz
  obtain ⟨g, hg, hgv, hndg⟩ := hnd t ht htp
  -- The eigenvalues of the linearized return map do not depend on the section or the base point.
  rwa [← hasEigenvalue_returnDerivative_iff hv hsz (hdom t (Ioc_subset_Icc_self ht)) htp hg hgv
    hg' hg'v]

end BoundedPeriod

omit [FiniteDimensional ℝ E] in
/-- **Nondegeneracy does not depend on the point of the orbit.** If the closed orbit through `y`
is nondegenerate at return time `t` for some transverse section, then so is the closed orbit
through every point `flowOf v r y` of its trajectory. -/
theorem exists_not_hasEigenvalue_returnDerivative_flowOf [CompleteSpace E] {t r : ℝ} {y : M}
    (ht : (t, y) ∈ flowDomain v) (hy : flowOf v t y = y)
    (hnd : ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g y ∧ mvfderiv I g y (v y) ≠ 0 ∧
      ¬(returnDerivative v g t y).HasEigenvalue 1) :
    ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g (flowOf v r y) ∧
      mvfderiv I g (flowOf v r y) (v (flowOf v r y)) ≠ 0 ∧
        ¬(returnDerivative v g t (flowOf v r y)).HasEigenvalue 1 := by
  obtain ⟨r, hr, he⟩ := exists_mem_flowDomain_of_flowOf_eq ht (rfl : flowOf v r y = _)
  rw [← he]
  obtain ⟨g, hg, hgv, hndg⟩ := hnd
  -- A rest point is fixed by the flow, so the velocity along the orbit does not vanish.
  have hvx : v (flowOf v r y) ≠ 0 := by
    intro h0
    have hback := flowOf_neg_flowOf hv hr
    rw [flowOf_eq_self_of_eq_zero hv h0] at hback
    exact hgv (by rw [← hback, h0, map_zero])
  obtain ⟨g', hg', hg'v⟩ := exists_contMDiffAt_mvfderiv_ne_zero (I := I) hvx 1
  exact ⟨g', hg', hg'v, fun h ↦ hndg
    ((hasEigenvalue_returnDerivative_iff hv rfl ht hy hg hgv hg' hg'v 1).2 h)⟩

end TauCeti

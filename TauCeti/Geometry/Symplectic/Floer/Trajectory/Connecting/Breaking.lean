/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.ModuliSpace
import TauCeti.Algebra.Order.BigOperators.Fin
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Compactness
import TauCeti.Topology.Order.Compact
import Mathlib.Topology.Compactness.CountablyCompact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Once-broken limits in the moduli space of connecting trajectories

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H` a one-periodic Hamiltonian, `J_t`
a one-periodic family of almost complex structures tamed by `ω` on the compact set `K`, and `x₀` and
`x₁` orbits of `H`. A sequence in the moduli space `TauCeti.SymplecticForm.ConnectingModuliSpace` of
connecting trajectories in `K` from `x₀` to `x₁` need not have a convergent subsequence, since the
trajectories can break. This file describes how a sequence breaks into two trajectories.

* `TauCeti.SymplecticForm.BrokenModuliSpace` is the space of once-broken trajectories from `x₀` to
  `x₁`: pairs of a trajectory from `x₀` to an intermediate orbit `x` and one from `x` to `x₁`, each
  modulo translation.
* **Limits of translates.** Suppose that the translates of trajectories `w_k` from `x₀` to `x₁` by
  `a_k` converge to a trajectory `u` from `x₀` to `x`, and their translates by `b_k` to a trajectory
  `v` from `x` to `x₁`. Then a nonstationary trajectory that is the limit of any other translates
  of the `w_k` is a translate of `u` or of `v`
  (`TauCeti.SymplecticForm.exists_translationFlow_eq_or_of_tendsto`). Indeed, by the monotonicity of
  the action there is no action left for a third trajectory.
* **Uniqueness of broken limits.** So the broken limit `(u, v)` is unique up to translation of `u`
  and of `v` (`TauCeti.SymplecticForm.exists_translationFlow_eq_and_of_tendsto`).
* **Compactness.** Suppose that a function of loops increases by at least one along every
  nonstationary trajectory, and by less than three from `x₀` to `x₁`. Then every sequence of
  trajectories from `x₀` to `x₁` has a subsequence that converges in the moduli space or converges
  to a once-broken trajectory (`TauCeti.SymplecticForm.exists_subseq_tendsto_mk_or_broken`). So a
  closed subset of the moduli space that stays away from the once-broken trajectories is compact
  (`TauCeti.SymplecticForm.isCompact_connectingModuliSpace_of_forall_broken`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on compactness up to breaking.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer Universitext (2014),
  Chapter 9, on the compactification of the spaces of trajectories by broken trajectories.
-/

public section

open Filter Function Set Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **moduli space of once-broken trajectories** in `K` from `x₀` to `x₁`: an intermediate orbit
`x` of `H`, different from `x₀` and `x₁`, with the classes modulo translation of a connecting
trajectory from `x₀` to `x` and of one from `x` to `x₁`. -/
abbrev BrokenModuliSpace (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (x₀ x₁ : ℝ → V) : Type _ :=
  Σ x : {x : ℝ → V //
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧ x₀ ≠ x ∧ x ≠ x₁},
    ω.ConnectingModuliSpace H J K x₀ x × ω.ConnectingModuliSpace H J K x x₁

end Defs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x x₁ y₀ y₁ : ℝ → V}

section Limits

variable {ι : Type*} {l : Filter ι} {w : ι → ω.connectingTrajectorySpace H J K x₀ x₁}
  {a b c : ι → ℝ} {u v f : C(ℝ × ℝ, V)}

/-- If translates of connecting trajectories between the same orbits converge to a `C¹` map in the
compact-open topology, then the actions of their loops converge. The filter is arbitrary. -/
theorem tendsto_hamiltonianAction_of_tendsto_translationFlow
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hf : ContDiff ℝ 1 f)
    (h : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (c k) (w k).val) l (𝓝 f)) (s : ℝ) :
    Tendsto (fun k ↦ ω.hamiltonianAction H fun t ↦ (w k).val (s + c k, t)) l
      (𝓝 (ω.hamiltonianAction H fun t ↦ f (s, t))) := by
  -- The action of the loop at `s` is continuous at `f` along the space of trajectories, whose
  -- neighbourhood filters are countably generated.
  let S := ω.connectingTrajectorySpace H J K x₀ x₁
  have h₀ : Tendsto (fun w : S ↦ translationFlow ((1, 0) : ℝ × ℝ) 0 w.val)
      (comap Subtype.val (𝓝 f)) (𝓝 f) := by simpa using tendsto_comap
  obtain ⟨h₁, h₂⟩ := tendstoLocallyUniformly_of_tendsto_translationFlow hH hHper hJ hJper hK hJt hx₀
    hx₁ (w := fun w : S ↦ w) (c := fun _ ↦ 0) hf h₀
  simp only [Prod.mk_zero_zero, add_zero] at h₁ h₂
  have hlim := ω.tendsto_hamiltonianAction_slice_of_tendstoLocallyUniformly hH.continuous
    (.of_forall fun w : S ↦ (isConnectingTrajectory_val w).contDiff_nat 1) hf h₁ h₂ s
  -- The translates of the `w k` lie in this space.
  let w' (k : ι) : S := ⟨translationFlow ((1, 0) : ℝ × ℝ) (c k) (w k).val,
    isInvariant_translationFlow_connectingTrajectorySpace (c k) (w k).property⟩
  have hw' : Tendsto w' l (comap Subtype.val (𝓝 f)) := tendsto_comap_iff.2 h
  exact (hlim.comp hw').congr fun k ↦ by simp [w']

/-- If the differences `c_k - a_k` of the shifts converge to `e`, then the limit of the translates
by `c_k` is the translate by `e` of the limit of the translates by `a_k`. -/
private theorem translationFlow_eq_of_tendsto_sub [l.NeBot] {e : ℝ}
    (hu : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (a k) (w k).val) l (𝓝 u))
    (hf : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (c k) (w k).val) l (𝓝 f))
    (he : Tendsto (fun k ↦ c k - a k) l (𝓝 e)) :
    translationFlow ((1, 0) : ℝ × ℝ) e u = f := by
  refine tendsto_nhds_unique (((translationFlow ((1, 0) : ℝ × ℝ)).cont'.tendsto (e, u)).comp
    (he.prodMk_nhds hu)) (hf.congr fun k ↦ ?_)
  exact (congrArg (translationFlow ((1, 0) : ℝ × ℝ) · (w k).val)
    (sub_add_cancel (c k) (a k)).symm).trans (Flow.map_add _ _ _ _)

/-- **Limits at infinitely distant shifts are ordered by the action.** If the shifts `c_k - a_k`
tend to infinity, then every loop of the limit of the translates by `a_k` has at most the action of
every loop of the limit of the translates by `c_k`. -/
private theorem hamiltonianAction_le_of_tendsto_sub_atTop [l.NeBot]
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hu1 : ContDiff ℝ 1 u) (hf1 : ContDiff ℝ 1 f)
    (hu : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (a k) (w k).val) l (𝓝 u))
    (hf : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (c k) (w k).val) l (𝓝 f))
    (hd : Tendsto (fun k ↦ c k - a k) l atTop) (s s' : ℝ) :
    ω.hamiltonianAction H (fun t ↦ u (s, t)) ≤ ω.hamiltonianAction H fun t ↦ f (s', t) := by
  refine le_of_tendsto_of_tendsto
    (tendsto_hamiltonianAction_of_tendsto_translationFlow hH hHper hJ hJper hK hJt hx₀ hx₁ hu1 hu s)
    (tendsto_hamiltonianAction_of_tendsto_translationFlow hH hHper hJ hJper hK hJt hx₀ hx₁ hf1 hf
      s') ?_
  filter_upwards [hd.eventually_ge_atTop (s - s')] with k hk
  have hw := isConnectingTrajectory_val (w k)
  exact ω.monotone_hamiltonianAction_of_floer (J := fun z ↦ J z.2 ((w k).val z))
    (hH.of_le one_le_two) (hw.contDiff_nat 2) hw.periodic (fun z _ ↦ hJt _ _ (hw.mem z))
    (fun z _ ↦ hw.isComplexLinearMap z) (by linarith)

/-- **Limits of translates of a breaking family.** Let `w_k` be connecting trajectories from `x₀` to
`x₁`, whose translates by `a_k` converge to a connecting trajectory `u` from `x₀` to `x`, and whose
translates by `b_k` converge to a connecting trajectory `v` from `x` to `x₁`, for orbits `x₀`, `x`
and `x₁`. If the translates of the `w_k` by `c_k` converge to a nonstationary connecting trajectory
`f` between orbits, then `f` is a translate of `u` or of `v`. -/
theorem exists_translationFlow_eq_or_of_tendsto [l.NeBot]
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hy₀ : ∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t)
    (hy₁ : ∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t)
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (hf : ω.IsConnectingTrajectory H J K y₀ y₁ f) (hns : ∃ s t, f (s, t) ≠ f (0, t))
    (hau : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (a k) (w k).val) l (𝓝 u))
    (hbv : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (b k) (w k).val) l (𝓝 v))
    (hcf : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (c k) (w k).val) l (𝓝 f)) :
    (∃ e, translationFlow ((1, 0) : ℝ × ℝ) e u = f) ∨
      ∃ e, translationFlow ((1, 0) : ℝ × ℝ) e v = f := by
  let U := Ultrafilter.of l
  have hU : (U : Filter ι) ≤ l := Ultrafilter.of_le l
  have hau := hau.mono_left hU
  have hbv := hbv.mono_left hU
  have hcf := hcf.mono_left hU
  have hu1 := hu.contDiff_nat 1
  have hv1 := hv.contDiff_nat 1
  have hf1 := hf.contDiff_nat 1
  have hf₀ := hf.tendsto_hamiltonianAction_atBot hH hHper hJ hK hJt hy₀
  have hf₁ := hf.tendsto_hamiltonianAction_atTop hH hHper hJ hK hJt hy₁
  -- The loops of `f` have actions between those of `x₀` and `x₁`.
  have hf_mem (s : ℝ) : ω.hamiltonianAction H (fun t ↦ f (s, t)) ∈
      Icc (ω.hamiltonianAction H x₀) (ω.hamiltonianAction H x₁) :=
    isClosed_Icc.mem_of_tendsto (tendsto_hamiltonianAction_of_tendsto_translationFlow hH hHper hJ
      hJper hK hJt hx₀ hx₁ hf1 hcf s) (.of_forall fun k ↦
        (isConnectingTrajectory_val (w k)).hamiltonianAction_mem_Icc hH hHper hJ hK hJt hx₀ hx₁ _)
  -- The action increases along `f`, so its loops cannot all have the same action.
  have hconst {A : ℝ} (h₁ : ∀ s, ω.hamiltonianAction H (fun t ↦ f (s, t)) ≤ A)
      (h₀ : ∀ s, A ≤ ω.hamiltonianAction H fun t ↦ f (s, t)) : False :=
    (hf.hamiltonianAction_lt hH hHper hJ hK hJt hy₀ hy₁ hns).not_ge
      ((le_of_tendsto' hf₁ h₁).trans (ge_of_tendsto' hf₀ h₀))
  have hle {d d' : ι → ℝ} {g g' : C(ℝ × ℝ, V)} := hamiltonianAction_le_of_tendsto_sub_atTop
    (l := (U : Filter ι)) (w := w) (a := d) (c := d') (u := g) (f := g') hH hHper hJ hJper hK hJt
    hx₀ hx₁
  have hneg (d : ι → ℝ) (h : Tendsto (fun k ↦ c k - d k) U atBot) :
      Tendsto (fun k ↦ d k - c k) U atTop := by
    simpa [Function.comp_def] using tendsto_neg_atBot_atTop.comp h
  -- So `f` does not lie before `u`, between `u` and `v`, or after `v`.
  rcases U.tendsto_atBot_or_nhds_or_atTop fun k ↦ c k - a k with ha | ⟨e, he⟩ | ha
  · exact (hconst (fun s ↦ ge_of_tendsto'
      (hu.tendsto_hamiltonianAction_atBot hH hHper hJ hK hJt hx₀)
      fun s' ↦ hle hf1 hu1 hcf hau (hneg a ha) s s') fun s ↦ (hf_mem s).1).elim
  · exact .inl ⟨e, translationFlow_eq_of_tendsto_sub hau hcf he⟩
  rcases U.tendsto_atBot_or_nhds_or_atTop fun k ↦ c k - b k with hb | ⟨e, he⟩ | hb
  · exact (hconst (fun s ↦ ge_of_tendsto'
      (hv.tendsto_hamiltonianAction_atBot hH hHper hJ hK hJt hx)
      fun s' ↦ hle hf1 hv1 hcf hbv (hneg b hb) s s') fun s ↦ le_of_tendsto'
        (hu.tendsto_hamiltonianAction_atTop hH hHper hJ hK hJt hx)
        fun s' ↦ hle hu1 hf1 hau hcf ha s' s).elim
  · exact .inr ⟨e, translationFlow_eq_of_tendsto_sub hbv hcf he⟩
  · exact (hconst (fun s ↦ (hf_mem s).2) fun s ↦ le_of_tendsto'
      (hv.tendsto_hamiltonianAction_atTop hH hHper hJ hK hJt hx₁)
      fun s' ↦ hle hv1 hf1 hbv hcf hb s' s).elim

/-- **Broken limits are unique.** Let `w_k` be connecting trajectories from the orbit `x₀` to the
orbit `x₁`, whose translates by `a_k` and by `b_k` converge to connecting trajectories `u` from `x₀`
to `x` and `v` from `x` to `x₁`, for an orbit `x` different from `x₀` and `x₁`. If translates of the
`w_k` also converge to such `u'` and `v'`, with an intermediate orbit `y`, then `y = x`, and `u'`
and `v'` are translates of `u` and of `v`. -/
theorem exists_translationFlow_eq_and_of_tendsto [l.NeBot]
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (h₀ : x₀ ≠ x) (h₁ : x ≠ x₁) {y : ℝ → V}
    (hy : ∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) (h₀' : x₀ ≠ y) (h₁' : y ≠ x₁)
    {u' v' : C(ℝ × ℝ, V)} {a' b' : ι → ℝ}
    (hu : ω.IsConnectingTrajectory H J K x₀ x u) (hv : ω.IsConnectingTrajectory H J K x x₁ v)
    (hu' : ω.IsConnectingTrajectory H J K x₀ y u') (hv' : ω.IsConnectingTrajectory H J K y x₁ v')
    (hau : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (a k) (w k).val) l (𝓝 u))
    (hbv : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (b k) (w k).val) l (𝓝 v))
    (hau' : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (a' k) (w k).val) l (𝓝 u'))
    (hbv' : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (b' k) (w k).val) l (𝓝 v')) :
    y = x ∧ (∃ e, translationFlow ((1, 0) : ℝ × ℝ) e u = u') ∧
      ∃ e, translationFlow ((1, 0) : ℝ × ℝ) e v = v' := by
  -- A translate has the same ends.
  have hends {z₀ z₁ : ℝ → V} {g : C(ℝ × ℝ, V)} (hg : ω.IsConnectingTrajectory H J K z₀ z₁ g)
      (e : ℝ) : ω.IsConnectingTrajectory H J K z₀ z₁ (translationFlow ((1, 0) : ℝ × ℝ) e g) :=
    mem_connectingTrajectorySpace.1 <|
      isInvariant_translationFlow_connectingTrajectorySpace e (mem_connectingTrajectorySpace.2 hg)
  have hu'' := exists_translationFlow_eq_or_of_tendsto hH hHper hJ hJper hK hJt hx₀ hx hx₁ hx₀ hy
    hu hv hu' (hu'.exists_apply_ne_apply_zero h₀') hau hbv hau'
  have hv'' := exists_translationFlow_eq_or_of_tendsto hH hHper hJ hJper hK hJt hx₀ hx hx₁ hy hx₁
    hu hv hv' (hv'.exists_apply_ne_apply_zero h₁') hau hbv hbv'
  obtain ⟨e, rfl⟩ := hu''.resolve_right fun ⟨e, he⟩ ↦
    h₀ (hu'.ends_unique (he ▸ hends hv e)).1
  obtain ⟨e', rfl⟩ := hv''.resolve_left fun ⟨e, he⟩ ↦
    h₁ (hv'.ends_unique (he ▸ hends hu e)).2.symm
  exact ⟨(hu'.ends_unique (hends hu e)).2, ⟨e, rfl⟩, e', rfl⟩

end Limits

/-- **Compactness up to breaking once.** Let `H` and `J` be smooth and one-periodic in time, with
`J` tamed by `ω` on the compact set `K` and the suspended Hamiltonian vector field of `H` globally
Lipschitz, let all one-periodic orbits in `K` be nondegenerate, and let `μ` be a function of loops
that increases by at least one along every nonstationary connecting trajectory in `K` between
orbits. If `x₀ ≠ x₁` are orbits with `μ x₁ < μ x₀ + 3`, then every sequence of connecting
trajectories in `K` from `x₀` to `x₁` has a subsequence of one of two kinds. Either its classes
converge in the moduli space, or it converges to a once-broken trajectory: for some orbit `x`
different from `x₀` and `x₁` and some shifts `a_n` and `b_n` with `b_n - a_n → ∞`, its translates by
`a_n` and `b_n` converge to connecting trajectories from `x₀` to `x` and from `x` to `x₁`. -/
theorem exists_subseq_tendsto_mk_or_broken
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    (hμx : μ x₁ < μ x₀ + 3) (w : ℕ → ω.connectingTrajectorySpace H J K x₀ x₁) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ((∃ g : ω.connectingTrajectorySpace H J K x₀ x₁,
          Tendsto (fun n ↦ (Quotient.mk _ (w (φ n)) : ω.ConnectingModuliSpace H J K x₀ x₁)) atTop
            (𝓝 (Quotient.mk _ g))) ∨
        ∃ x : ℝ → V, (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧ x₀ ≠ x ∧
          x ≠ x₁ ∧ ∃ (u : ω.connectingTrajectorySpace H J K x₀ x)
            (v : ω.connectingTrajectorySpace H J K x x₁) (a b : ℕ → ℝ),
            Tendsto (fun n ↦ b n - a n) atTop atTop ∧
            Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (a n) (w (φ n)).val) atTop
              (𝓝 u.val) ∧
            Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (b n) (w (φ n)).val) atTop
              (𝓝 v.val)) := by
  have hw (k : ℕ) := isConnectingTrajectory_val (w k)
  obtain ⟨φ, hφ, ℓ, τ, g, y, hy₀, hy₁, hy, hg, hgns, hconv, hdiv⟩ :=
    IsConnectingTrajectory.exists_subseq_forall_isConnectingTrajectory_comp_add hH hHper hJ hJper hK
      hJt hL hnd hx₀ hx₁ hw fun k ↦ (hw k).exists_apply_ne_apply_zero hne
  refine ⟨φ, hφ, ?_⟩
  -- The function `μ` allows at most two levels.
  have hℓ : ℓ < 2 := by
    have hchain := Fin.add_nsmul_le_last_of_add_le_succ (m := fun i ↦ μ (y i)) (a := 1)
      fun j ↦ hμ _ _ (hy j.castSucc) (hy j.succ) _ (hg j) (hgns j)
    simp only [hy₀, hy₁, nsmul_eq_mul, mul_one, Nat.cast_add, Nat.cast_one] at hchain
    exact_mod_cast (by linarith : (ℓ : ℝ) < 2)
  have hH2 : ContDiff ℝ 2 (uncurry H) := hH.of_le (by simp)
  have hJ2 := hJ.of_le (m := 2) (by simp)
  -- The levels are continuous maps, to which the translates converge.
  have hflow (j) : Tendsto (fun n ↦ translationFlow ((1, 0) : ℝ × ℝ) (τ j n) (w (φ n)).val) atTop
      (𝓝 ⟨g j, (hg j).contDiff.continuous⟩) :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.2 (by simpa using hconv j)
  obtain rfl | rfl : ℓ = 0 ∨ ℓ = 1 := by omega
  · -- One level: the classes converge.
    have hg0 : ω.IsConnectingTrajectory H J K x₀ x₁ (g 0) := by
      have h := hg 0
      rwa [show (0 : Fin 1).castSucc = 0 from rfl, hy₀,
        show (0 : Fin 1).succ = Fin.last 1 from rfl, hy₁] at h
    refine .inl ⟨⟨⟨g 0, hg0.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hg0⟩, ?_⟩
    let w' (n : ℕ) : ω.connectingTrajectorySpace H J K x₀ x₁ :=
      ⟨translationFlow ((1, 0) : ℝ × ℝ) (τ 0 n) (w (φ n)).val,
        isInvariant_translationFlow_connectingTrajectorySpace _ (w (φ n)).property⟩
    refine ((continuous_quotient_mk'.tendsto _).comp
      (tendsto_subtype_rng.2 (hflow 0) : Tendsto w' atTop _)).congr fun n ↦ ?_
    exact ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨τ 0 n, fun z ↦ by simp [w']⟩
  · -- Two levels: the subsequence converges to a once-broken trajectory.
    have hu : ω.IsConnectingTrajectory H J K x₀ (y 1) (g 0) := hy₀ ▸ hg 0
    have hv : ω.IsConnectingTrajectory H J K (y 1) x₁ (g 1) := hy₁ ▸ hg 1
    have hu_lt := hu.hamiltonianAction_lt hH2 hHper hJ2 hK hJt hx₀ (hy 1) (hgns 0)
    have hv_lt := hv.hamiltonianAction_lt hH2 hHper hJ2 hK hJt (hy 1) hx₁ (hgns 1)
    exact .inr ⟨y 1, hy 1, fun h ↦ hu_lt.ne (congrArg _ h), fun h ↦ hv_lt.ne (congrArg _ h),
      ⟨⟨g 0, hu.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hu⟩,
      ⟨⟨g 1, hv.contDiff.continuous⟩, mem_connectingTrajectorySpace.2 hv⟩, τ 0, τ 1, hdiv 0,
      hflow 0, hflow 1⟩

/-- **A compactness criterion in the moduli space.** Under the assumptions of
`TauCeti.SymplecticForm.exists_subseq_tendsto_mk_or_broken`, a closed subset `S` of the moduli space
is compact if it stays away from the once-broken trajectories: every once-broken trajectory has
representatives `u` and `v` with neighbourhoods `U` and `W` such that no connecting trajectory whose
translates by `-R` and `R` lie in `U` and `W`, for some sufficiently large `R`, has its class in
`S`. -/
theorem isCompact_connectingModuliSpace_of_forall_broken
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁)
    (μ : (ℝ → V) → ℝ)
    (hμ : ∀ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) →
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) →
      ∀ v, ω.IsConnectingTrajectory H J K y₀ y₁ v → (∃ s t, v (s, t) ≠ v (0, t)) →
        μ y₀ + 1 ≤ μ y₁)
    (hμx : μ x₁ < μ x₀ + 3) {S : Set (ω.ConnectingModuliSpace H J K x₀ x₁)} (hS : IsClosed S)
    (h : ∀ b : ω.BrokenModuliSpace H J K x₀ x₁,
      ∃ u v, Quotient.mk _ u = b.2.1 ∧ Quotient.mk _ v = b.2.2 ∧
        ∃ U ∈ 𝓝 u.val, ∃ W ∈ 𝓝 v.val, ∃ ρ,
          ∀ w : ω.connectingTrajectorySpace H J K x₀ x₁, ∀ R ≥ ρ,
            translationFlow ((1, 0) : ℝ × ℝ) (-R) w.val ∈ U →
            translationFlow ((1, 0) : ℝ × ℝ) R w.val ∈ W → Quotient.mk _ w ∉ S) :
    IsCompact S := by
  have : SecondCountableTopology (ω.ConnectingModuliSpace H J K x₀ x₁) :=
    TopologicalSpace.Quotient.secondCountableTopology ConnectingModuliSpace.isOpenMap_mk
  refine IsCountablyCompact.isCompact (IsSeqCompact.isCountablyCompact fun m hm ↦ ?_)
  choose w hw using fun n ↦ Quotient.exists_rep (m n)
  obtain ⟨φ, hφ, ⟨g, hg⟩ | ⟨x, hx, h₀, h₁, u', v', a, b, hab, ha, hb⟩⟩ :=
    exists_subseq_tendsto_mk_or_broken hH hHper hJ hJper hK hJt hL hnd hx₀ hx₁ hne μ hμ hμx w
  · have hg' : Tendsto (m ∘ φ) atTop (𝓝 (Quotient.mk _ g)) := hg.congr fun n ↦ hw (φ n)
    exact ⟨_, hS.mem_of_tendsto hg' (.of_forall fun n ↦ hm (φ n)), φ, hφ, hg'⟩
  -- A subsequence converging to a broken trajectory eventually leaves `S`.
  obtain ⟨u, v, hu, hv, U, hU, W, hW, ρ, hρ⟩ :=
    h ⟨⟨x, hx, h₀, h₁⟩, Quotient.mk _ u', Quotient.mk _ v'⟩
  obtain ⟨e, he⟩ := ConnectingModuliSpace.mk_eq_mk_iff.1 hu
  obtain ⟨e', he'⟩ := ConnectingModuliSpace.mk_eq_mk_iff.1 hv
  have hue : translationFlow ((1, 0) : ℝ × ℝ) e u'.val = u.val := by ext z; simpa using he z
  have hve : translationFlow ((1, 0) : ℝ × ℝ) e' v'.val = v.val := by ext z; simpa using he' z
  have ha' := ((translationFlow ((1, 0) : ℝ × ℝ)).continuous_toFun e).tendsto _ |>.comp ha
  have hb' := ((translationFlow ((1, 0) : ℝ × ℝ)).continuous_toFun e').tendsto _ |>.comp hb
  rw [hue] at ha'
  rw [hve] at hb'
  -- Centre the trajectories halfway between the two levels.
  let R (n : ℕ) : ℝ := ((b n + e') - (a n + e)) / 2
  let c (n : ℕ) : ℝ := ((b n + e') + (a n + e)) / 2
  have hR : Tendsto R atTop atTop := by
    refine ((tendsto_atTop_add_const_right _ (e' - e) hab).atTop_div_const two_pos).congr fun n ↦ ?_
    ring
  obtain ⟨n, hnU, hnW, hnR⟩ := ((ha'.eventually hU).and
    ((hb'.eventually hW).and (hR.eventually_ge_atTop ρ))).exists
  let w' : ω.connectingTrajectorySpace H J K x₀ x₁ :=
    ⟨translationFlow ((1, 0) : ℝ × ℝ) (c n) (w (φ n)).val,
      isInvariant_translationFlow_connectingTrajectorySpace _ (w (φ n)).property⟩
  have hw' : (Quotient.mk _ w' : ω.ConnectingModuliSpace H J K x₀ x₁) = m (φ n) :=
    (ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨c n, fun z ↦ by simp [w']⟩).trans (hw (φ n))
  have hflow {d d' d'' : ℝ} (h : d + c n = d' + d'') :
      translationFlow ((1, 0) : ℝ × ℝ) d w'.val =
        translationFlow ((1, 0) : ℝ × ℝ) d' (translationFlow ((1, 0) : ℝ × ℝ) d'' (w (φ n)).val) :=
    (Flow.map_add _ _ _ _).symm.trans <|
      (congrArg (translationFlow ((1, 0) : ℝ × ℝ) · (w (φ n)).val) h).trans (Flow.map_add _ _ _ _)
  refine (hρ w' (R n) hnR (mem_of_eq_of_mem (hflow (by simp only [R, c]; ring)) hnU)
    (mem_of_eq_of_mem (hflow (by simp only [R, c]; ring)) hnW) ?_).elim
  exact hw' ▸ hm (φ n)

end TauCeti.SymplecticForm

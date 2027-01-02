/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import TauCeti.Dynamics.Flow.ConnectingOrbit
public import TauCeti.Dynamics.Flow.PassingFilter
public import TauCeti.Dynamics.Flow.Translation
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Compactness
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence

/-!
# The moduli space of connecting trajectories in a symplectic vector space

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H` a time-dependent Hamiltonian,
`J_t` a family of almost complex structures and `K ⊆ V`. The Floer equation does not depend on `s`,
so `ℝ` acts by translations in `s` on the connecting trajectories in `K` from `x₀` to `x₁`. The
Floer differential counts these trajectories modulo translation. This file defines the quotient as a
topological space. The corresponding quotient for closed weakly exact manifolds is
`TauCeti.SmoothTwoForm.FloerModuliSpace`; here `V` is not compact, and the trajectories are confined
to the set `K` instead.

* `TauCeti.SymplecticForm.connectingTrajectorySpace` is the space of connecting trajectories in `K`
  from `x₀` to `x₁`, a subspace of `C(ℝ × ℝ, V)` with the compact-open topology.
* `TauCeti.SymplecticForm.ConnectingModuliSpace` is its quotient by the translations. Two
  trajectories have the same class when one is a translate of the other
  (`TauCeti.SymplecticForm.ConnectingModuliSpace.mk_eq_mk_iff`), and the projection is open
  (`TauCeti.SymplecticForm.ConnectingModuliSpace.isOpenMap_mk`), so the quotient is second
  countable. The maps on the plane passing near a trajectory at large times are described by a
  filter (`Flow.passingFilter`) that only depends on its class
  (`TauCeti.SymplecticForm.ConnectingModuliSpace.passingFilter_out_eq`).
* `TauCeti.SymplecticForm.BrokenModuliSpace` is the space of once-broken trajectories from `x₀` to
  `x₁`: pairs of a trajectory from `x₀` to an intermediate orbit `x` and one from `x` to `x₁`, each
  modulo translation.
* **Translates.** Being near a given map after a fixed translation is an open condition on
  trajectories (`TauCeti.SymplecticForm.preimage_translationFlow_mem_nhds`), and if translates of
  trajectories converge in the compact-open topology to a map, they converge to it in `C¹`,
  locally uniformly
  (`TauCeti.SymplecticForm.tendstoLocallyUniformly_of_tendsto_translationFlow`).
* **Uniform closeness.** If `K` is compact, `ω` tames `J` on `K` and the one-periodic orbits in `K`
  are nondegenerate, trajectories near `u` in the compact-open topology are uniformly close to `u`
  (`TauCeti.SymplecticForm.eventually_nhds_connectingTrajectorySpace_forall_norm_sub_le`).
* **The Hausdorff property.** If `K` is compact, `ω` tames `J` on `K`, the one-periodic orbits in
  `K` are nondegenerate and `x₀ ≠ x₁` are orbits, the moduli space is Hausdorff
  (`TauCeti.SymplecticForm.t2Space_connectingModuliSpace`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lectures 1 and 3, on the spaces of connecting orbits.
* M. Audin and M. Damian, *Morse theory and Floer homology*, Springer (2014), Chapter 9, on the
  spaces of trajectories, their compactification and the gluing theorem.
-/

public section

open Filter Function Set Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The **space of connecting trajectories** in `K` from `x₀` to `x₁`, a subset of the space
`C(ℝ × ℝ, V)` of continuous maps with the compact-open topology. -/
def connectingTrajectorySpace (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (x₀ x₁ : ℝ → V) : Set C(ℝ × ℝ, V) :=
  {u | ω.IsConnectingTrajectory H J K x₀ x₁ u}

variable {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V}

@[simp]
theorem mem_connectingTrajectorySpace {u : C(ℝ × ℝ, V)} :
    u ∈ ω.connectingTrajectorySpace H J K x₀ x₁ ↔ ω.IsConnectingTrajectory H J K x₀ x₁ u :=
  Iff.rfl

/-- An element of the space of connecting trajectories is a connecting trajectory. -/
theorem isConnectingTrajectory_val (u : ω.connectingTrajectorySpace H J K x₀ x₁) :
    ω.IsConnectingTrajectory H J K x₀ x₁ u.val :=
  mem_connectingTrajectorySpace.1 u.property

/-- The translations along `s` preserve the space of connecting trajectories. -/
theorem isInvariant_translationFlow_connectingTrajectorySpace :
    IsInvariant (translationFlow ((1, 0) : ℝ × ℝ)) (ω.connectingTrajectorySpace H J K x₀ x₁) := by
  intro c u hu
  have h : ⇑(translationFlow ((1, 0) : ℝ × ℝ) c u) = fun z ↦ u (z + (c, 0)) :=
    funext fun z ↦ by simp
  rw [mem_connectingTrajectorySpace, h]
  exact (mem_connectingTrajectorySpace.1 hu).comp_add_right c

/-- The **moduli space of connecting trajectories** in `K` from `x₀` to `x₁`: the quotient of the
space of connecting trajectories by the translations `u ↦ u(· + c, ·)`, with the quotient
topology. -/
abbrev ConnectingModuliSpace (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (x₀ x₁ : ℝ → V) : Type _ :=
  Quotient (Flow.orbitRelOn (translationFlow ((1, 0) : ℝ × ℝ))
    (ω.connectingTrajectorySpace H J K x₀ x₁))

namespace ConnectingModuliSpace

/-- Two connecting trajectories have the same class in the moduli space exactly when one is a
translate of the other. -/
theorem mk_eq_mk_iff {u v : ω.connectingTrajectorySpace H J K x₀ x₁} :
    (Quotient.mk _ u : ω.ConnectingModuliSpace H J K x₀ x₁) = Quotient.mk _ v ↔
      ∃ c : ℝ, ∀ z, v.val (z + (c, 0)) = u.val z :=
  Quotient.eq.trans <| (Flow.orbitRelOn_apply _ _).trans <| exists_congr fun c ↦
    DFunLike.ext_iff.trans <| by simp

/-- Two connecting trajectories have the same class in the moduli space exactly when one is the
image of the other under the translation flow. -/
theorem mk_eq_mk_iff_translationFlow {u v : ω.connectingTrajectorySpace H J K x₀ x₁} :
    (Quotient.mk _ u : ω.ConnectingModuliSpace H J K x₀ x₁) = Quotient.mk _ v ↔
      ∃ c : ℝ, translationFlow ((1, 0) : ℝ × ℝ) c v.val = u.val :=
  Quotient.eq.trans (Flow.orbitRelOn_apply _ _)

/-- **The maps passing near a class of trajectories.** Let `l` be a filter of times which is
invariant under translations, such as `atTop` or `atBot`. The filter of the maps on the plane whose
translates by times far along `l` are close to the chosen representative of a class `m` of
connecting trajectories is the one for any representative `v` of `m`. -/
theorem passingFilter_out_eq {l : Filter ℝ} (hl : ∀ e, Tendsto (e + ·) l l)
    {m : ω.ConnectingModuliSpace H J K x₀ x₁} {v : ω.connectingTrajectorySpace H J K x₀ x₁}
    (hv : Quotient.mk _ v = m) :
    (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter l m.out.val =
      (translationFlow ((1, 0) : ℝ × ℝ)).passingFilter l v.val := by
  obtain ⟨e, he⟩ := mk_eq_mk_iff_translationFlow.1 ((Quotient.out_eq m).trans hv.symm)
  rw [← he, Flow.passingFilter_apply hl]

/-- The projection from the space of connecting trajectories to the moduli space is open. -/
theorem isOpenMap_mk :
    IsOpenMap fun u : ω.connectingTrajectorySpace H J K x₀ x₁ ↦
      (Quotient.mk _ u : ω.ConnectingModuliSpace H J K x₀ x₁) :=
  Flow.isOpenMap_quotient_mk_orbitRelOn isInvariant_translationFlow_connectingTrajectorySpace

/-- The moduli space of connecting trajectories is second countable. -/
instance : SecondCountableTopology (ω.ConnectingModuliSpace H J K x₀ x₁) :=
  TopologicalSpace.Quotient.secondCountableTopology isOpenMap_mk

end ConnectingModuliSpace

/-- The **moduli space of once-broken trajectories** in `K` from `x₀` to `x₁`: an intermediate orbit
`x` of `H`, different from `x₀` and `x₁`, with the classes modulo translation of a connecting
trajectory from `x₀` to `x` and of one from `x` to `x₁`. -/
abbrev BrokenModuliSpace (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (x₀ x₁ : ℝ → V) : Type _ :=
  Σ x : {x : ℝ → V //
      (∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) ∧ x₀ ≠ x ∧ x ≠ x₁},
    ω.ConnectingModuliSpace H J K x₀ x × ω.ConnectingModuliSpace H J K x x₁

/-- Being near a given map after a translation is an open condition on trajectories. -/
theorem preimage_translationFlow_mem_nhds {w : ω.connectingTrajectorySpace H J K x₀ x₁}
    {c : ℝ} {U : Set C(ℝ × ℝ, V)} (hU : U ∈ 𝓝 (translationFlow ((1, 0) : ℝ × ℝ) c w.val)) :
    (fun w' : ω.connectingTrajectorySpace H J K x₀ x₁ ↦
      translationFlow ((1, 0) : ℝ × ℝ) c w'.val) ⁻¹' U ∈ 𝓝 w :=
  ((translationFlow _).continuous continuous_const
    continuous_subtypeVal).continuousAt.preimage_mem_nhds hU

end Defs

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {L : ℝ≥0} {x₀ x₁ : ℝ → V}

/-- If the translates by `c_k` of connecting trajectories `w_k` between the same orbits converge to
a map in the compact-open topology, then they converge in `C¹`, locally uniformly. -/
theorem tendstoLocallyUniformly_of_tendsto_translationFlow
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ y ∈ K, ω.Tames (J t y))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated]
    {w : ι → ω.connectingTrajectorySpace H J K x₀ x₁} {c : ι → ℝ} {f : C(ℝ × ℝ, V)}
    (h : Tendsto (fun k ↦ translationFlow ((1, 0) : ℝ × ℝ) (c k) (w k).val) l (𝓝 f)) :
    TendstoLocallyUniformly (fun k z ↦ (w k).val (z + (c k, 0))) f l ∧
      TendstoLocallyUniformly (fun k z ↦ fderiv ℝ (w k).val (z + (c k, 0))) (fderiv ℝ f) l := by
  have h' : TendstoLocallyUniformly (fun k z ↦ (w k).val (z + (c k, 0))) f l := by
    simpa using ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1 h
  have heq : (fun (k : ι) (z : ℝ × ℝ) ↦ fderiv ℝ (w k).val (z + (c k, 0))) =
      fun k ↦ fderiv ℝ fun z ↦ (w k).val (z + (c k, 0)) :=
    funext₂ fun k z ↦ (fderiv_comp_add_right _).symm
  rw [heq]
  exact ⟨h', IsConnectingTrajectory.tendstoLocallyUniformly_fderiv
    (fun k ↦ (isConnectingTrajectory_val (w k)).comp_add_right (c k)) hH hHper hJ hK hJt hx₀ hx₁
    fun z ↦ TendstoLocallyUniformly.tendsto_at h' z⟩

/-- **Nearby trajectories are uniformly close.** Let `K` be a compact set on which `ω` tames `J` and
in which all one-periodic orbits are nondegenerate, for a Hamiltonian whose suspended vector field
is globally Lipschitz, and let `x₀`, `x₁` be orbits. Then the connecting trajectories in `K` from
`x₀` to `x₁` that are uniformly within `ε > 0` of one of them, `u`, form a neighbourhood of `u` in
the compact-open topology. -/
theorem eventually_nhds_connectingTrajectorySpace_forall_norm_sub_le
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (u : ω.connectingTrajectorySpace H J K x₀ x₁) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ v in 𝓝 u, ∀ z, ‖v.val z - u.val z‖ ≤ ε := by
  by_contra hcon
  obtain ⟨v, hv, hvε⟩ := exists_seq_forall_of_frequently (not_eventually.1 hcon)
  have hlim := IsConnectingTrajectory.tendstoUniformly_of_tendstoLocallyUniformly hH hHper hJ hJper
    hK hJt hL hnd hx₀ hx₁ (fun n ↦ isConnectingTrajectory_val (v n)) (isConnectingTrajectory_val u)
    (ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      ((continuous_subtypeVal.tendsto u).comp hv))
  obtain ⟨n, hn⟩ := (Metric.tendstoUniformly_iff.1 hlim ε hε).exists
  exact hvε n fun z ↦ by simpa [dist_eq_norm'] using (hn z).le

/-- **The moduli space of connecting trajectories is Hausdorff.** Let `K` be a compact set on which
`ω` tames `J` and in which all one-periodic orbits are nondegenerate, for a Hamiltonian whose
suspended vector field is globally Lipschitz, and let `x₀ ≠ x₁` be orbits. Then the quotient of the
space of connecting trajectories in `K` from `x₀` to `x₁` by translation is a Hausdorff space. -/
theorem t2Space_connectingModuliSpace
    (hH : ContDiff ℝ 3 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (hne : x₀ ≠ x₁) :
    T2Space (ω.ConnectingModuliSpace H J K x₀ x₁) := by
  have hq : IsOpenQuotientMap fun u : ω.connectingTrajectorySpace H J K x₀ x₁ ↦
      (Quotient.mk _ u : ω.ConnectingModuliSpace H J K x₀ x₁) :=
    ⟨Quotient.mk_surjective, continuous_quotient_mk', ConnectingModuliSpace.isOpenMap_mk⟩
  -- If `u_k → u` and `u_k(· + a_k, ·) → v`, the convergence is uniform, so the `a_k` converge along
  -- an ultrafilter and `v` is a translate of `u`.
  refine (t2Space_iff_of_isOpenQuotientMap hq).2 (IsSeqClosed.isClosed fun p p₀ hp hlim ↦ ?_)
  choose a ha using fun n ↦ ConnectingModuliSpace.mk_eq_mk_iff.1 (hp n)
  -- The trajectories `(p n).2` converge to `p₀.2` uniformly.
  have hconv {f : ℕ → ω.connectingTrajectorySpace H J K x₀ x₁}
      {g : ω.connectingTrajectorySpace H J K x₀ x₁} (h : Tendsto f atTop (𝓝 g)) :
      TendstoLocallyUniformly (fun n ↦ ⇑(f n).val) g.val atTop :=
    ContinuousMap.tendsto_iff_tendstoLocallyUniformly.1
      ((continuous_subtypeVal.tendsto g).comp h)
  have h₁ := hconv ((continuous_fst.tendsto p₀).comp hlim)
  have h₂ := IsConnectingTrajectory.tendstoUniformly_of_tendstoLocallyUniformly hH hHper hJ hJper hK
    hJt hL hnd hx₀ hx₁ (fun n ↦ isConnectingTrajectory_val (p n).2)
    (isConnectingTrajectory_val p₀.2)
    (hconv ((continuous_snd.tendsto p₀).comp hlim))
  -- So the translates of `p₀.2` by `a n` converge to `p₀.1`.
  have h₃ (z : ℝ × ℝ) : Tendsto (fun n ↦ p₀.2.val (z + (a n, 0))) atTop (𝓝 (p₀.1.val z)) := by
    refine (TendstoLocallyUniformly.tendsto_at h₁ z).congr_dist ?_
    refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendstoUniformly_iff.1 h₂ ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    simpa [← ha n z, dist_comm] using hN n hn (z + (a n, 0))
  rcases (isConnectingTrajectory_val p₀.2).eq_comp_add_or_eq_of_tendsto (l := Ultrafilter.of atTop)
    fun z ↦ (h₃ z).mono_left (Ultrafilter.of_le _) with ⟨c, -, hc⟩ | h | h
  · exact ConnectingModuliSpace.mk_eq_mk_iff.2 ⟨c, fun z ↦ (hc z).symm⟩
  all_goals exact absurd h ((isConnectingTrajectory_val p₀.1).not_forall_eq_apply_snd hne)

end TauCeti.SymplecticForm

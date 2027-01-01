/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.Basic
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.Connecting.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Calculus.ContDiff.Prod
import TauCeti.Geometry.Symplectic.Floer.Continuation.Compactness.SolutionSet.Ends
import TauCeti.Geometry.Symplectic.Floer.Continuation.Homotopy
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Geometry.Symplectic.Hamiltonian.Variation
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# Continuation cylinders between two orbits, their energy and their action

Let `(V, ω)` be a finite-dimensional symplectic vector space, and let `(J, K_s, K_t)` be Floer data
on the cylinder. For two loops `x₋` and `x₊` and a set `B`, this file introduces the set
`TauCeti.SymplecticForm.connectingCylinderSet` of the smooth finite-energy solutions of the Floer
equation, of period one in `t` and with values in `B`, whose loops converge uniformly to `x₋` as
`s → -∞` and to `x₊` as `s → ∞`. For data `(J_t, 0, H_t)` that do not depend on `s` these are the
connecting trajectories of `(H, J)`
(`TauCeti.SymplecticForm.mem_connectingCylinderSet_comp_snd_iff`), and between different loops
there are none or infinitely many
(`TauCeti.SymplecticForm.infinite_connectingCylinderSet_comp_snd`). Both depend on the Hamiltonians
only through their Hamiltonian vector fields
(`TauCeti.SymplecticForm.connectingCylinderSet_eq_of_hamiltonianVectorField_eq`,
`TauCeti.SymplecticForm.isConnectingTrajectory_iff_of_hamiltonianVectorField_eq`). A Floer cylinder
determines its two ends (`TauCeti.SymplecticForm.eq_and_eq_of_mem_connectingCylinderSet`) and has
bounded image (`TauCeti.SymplecticForm.isBounded_range_of_mem_connectingCylinderSet`). A loop `x`
that is an orbit of every `H_{(s, ·)}` gives the stationary cylinder `(s, t) ↦ x(t)` from `x` to `x`
for the data `(J, 0, H_{(s, t)})`
(`TauCeti.SymplecticForm.comp_snd_mem_connectingCylinderSet`). For smooth data that are cylindrical
near the ends, with `J` tamed by `ω` on the compact set `B`, the cylinders between orbits of the
Hamiltonians of the ends are asymptotic maps in the sense of `TauCeti.SymplecticForm.AsymptoticMap`
(`TauCeti.SymplecticForm.exists_asymptoticMap_of_mem_connectingCylinderSet`). If moreover the
one-periodic orbits in `B` of the Hamiltonians of the ends are nondegenerate, every finite-energy
Floer cylinder in `B` is a cylinder between two of them
(`TauCeti.SymplecticForm.exists_mem_connectingCylinderSet`).

Let now `K_s = 0` and `K_t = H_{(s, t)}`, a homotopy that is `H₋` for `s ≤ -R` and `H₊` for `s ≥ R`,
let `B` be compact with `J` tamed by `ω` on `B`, and let `x₋` and `x₊` be orbits of `H₋` and `H₊`.
Let `b` be an integrable function on `ℝ × [0, 1]` with `-∂_s H_{(s, t)}(x) ≤ b(s, t)` for `x ∈ B`.
The energy identity of continuation cylinders gives two estimates.

* **Action shift.** If there is a cylinder from `x₋` to `x₊`, then `A(x₋) ≤ A(x₊) + ∫ b`
  (`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet`). The
  least such `b` is `max_{x ∈ B} (-∂_s H_{(s, t)}(x))`, and `b = 0` is allowed when `H` increases
  with `s`.
* **Energy bound.** Every cylinder from `x₋` to `x₊` has energy at most `A(x₊) - A(x₋) + ∫ b`
  (`TauCeti.SymplecticForm.connectingCylinderSet_subset_floerCylinderSet`). Such a `b` always
  exists, so there is one bound for the energy of all of them
  (`TauCeti.SymplecticForm.exists_connectingCylinderSet_subset_floerCylinderSet`), and the
  compactness theorems for cylinders of bounded energy apply. For a family of homotopies one bound
  holds over every compact set of parameters
  (`TauCeti.SymplecticForm.exists_forall_connectingCylinderSet_subset_floerCylinderSet`), since a
  multiple of the indicator function of `[-R, R] × [0, 1]` serves as `b` for all of them
  (`TauCeti.Floer.exists_forall_neg_fderiv_le_indicator`). For a single homotopy this
  gives an integrable `b` (`TauCeti.Floer.exists_integrable_neg_fderiv_le`).

The action `A` (`TauCeti.SymplecticForm.hamiltonianAction`) increases along Floer trajectories.

The actions of the loops of a translate of such a cylinder, for the Hamiltonians `H₋` and `H₊` of
the ends, tend to `A(x₋)` and `A(x₊)`
(`TauCeti.SymplecticForm.tendsto_hamiltonianAction_comp_sub_of_mem_connectingCylinderSet`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 3, on continuation maps and their energy identity.
* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, Section 3, on the action estimate for
  continuation maps.
-/

public section

open Bornology Filter Function MeasureTheory Set
open scoped Topology NNReal Manifold

namespace TauCeti.SymplecticForm

open Floer

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- The set of the **Floer cylinders from `x₋` to `x₊`** with values in `B`: the smooth maps
`u : ℝ × ℝ → V` of period one in `t` that solve the Floer equation of `K = K_s ds + K_t dt` and
`J`, have finite energy, and whose loops `u(s, ·)` converge uniformly to `x₋` as `s → -∞` and to
`x₊` as `s → ∞`. -/
def connectingCylinderSet (ω : SymplecticForm V) (J : ℝ × ℝ → V → AlmostComplexStructure V)
    (Ks Kt : ℝ × ℝ → V → ℝ) (B : Set V) (xm xp : ℝ → V) : Set (ℝ × ℝ → V) :=
  {u | (∃ E, u ∈ ω.floerCylinderSet J Ks Kt B E) ∧
    TendstoUniformly (fun s t ↦ u (s, t)) xm atBot ∧
    TendstoUniformly (fun s t ↦ u (s, t)) xp atTop}

variable {ω : SymplecticForm V} {B : Set V} {xm xp : ℝ → V} {u : ℝ × ℝ → V}

/-- Membership in the set of Floer cylinders from `x₋` to `x₊`. -/
theorem mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} :
    u ∈ ω.connectingCylinderSet J Ks Kt B xm xp ↔
      (∃ E, u ∈ ω.floerCylinderSet J Ks Kt B E) ∧
        TendstoUniformly (fun s t ↦ u (s, t)) xm atBot ∧
        TendstoUniformly (fun s t ↦ u (s, t)) xp atTop :=
  .rfl

/-- The Floer cylinders between two loops depend only on the Hamiltonian vector fields of the
components of the perturbation. In particular they do not change when functions on the domain are
added to these components. -/
theorem connectingCylinderSet_eq_of_hamiltonianVectorField_eq
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt Ks' Kt' : ℝ × ℝ → V → ℝ}
    (hs : ∀ z, ω.hamiltonianVectorField (Ks z) = ω.hamiltonianVectorField (Ks' z))
    (ht : ∀ z, ω.hamiltonianVectorField (Kt z) = ω.hamiltonianVectorField (Kt' z)) :
    ω.connectingCylinderSet J Ks Kt B xm xp = ω.connectingCylinderSet J Ks' Kt' B xm xp := by
  have hD (u : ℝ × ℝ → V) (z : ℝ × ℝ) :
      ω.perturbedFDeriv Ks Kt u z = ω.perturbedFDeriv Ks' Kt' u z :=
    ContinuousLinearMap.ext fun v ↦ by rw [perturbedFDeriv_apply, perturbedFDeriv_apply, hs, ht]
  ext u
  simp only [mem_connectingCylinderSet, mem_floerCylinderSet, floerEnergyDensity_def, hD]

/-- **A Floer cylinder determines its ends.** If `u` is a Floer cylinder from `x₋` to `x₊` and from
`x₋'` to `x₊'`, then `x₋ = x₋'` and `x₊ = x₊'`. -/
theorem eq_and_eq_of_mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {xm' xp' : ℝ → V} (h : u ∈ ω.connectingCylinderSet J Ks Kt B xm xp)
    (h' : u ∈ ω.connectingCylinderSet J Ks Kt B xm' xp') : xm = xm' ∧ xp = xp' :=
  ⟨funext fun t ↦ tendsto_nhds_unique (h.2.1.tendsto_at t) (h'.2.1.tendsto_at t),
    funext fun t ↦ tendsto_nhds_unique (h.2.2.tendsto_at t) (h'.2.2.tendsto_at t)⟩

/-- **Floer cylinders between periodic loops are bounded.** A Floer cylinder whose loops converge
uniformly to loops `x₋` and `x₊` at its ends has bounded image. -/
theorem isBounded_range_of_mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} (hu : u ∈ ω.connectingCylinderSet J Ks Kt B xm xp) :
    IsBounded (range u) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  obtain ⟨C, hC⟩ := exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn
    (contDiff_of_mem_floerCylinderSet (n := 0) hu).continuous (periodic_of_mem_floerCylinderSet hu)
    hm.tendstoUniformlyOn hp.tendstoUniformlyOn
  exact isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_range.2 hC⟩

/-- For data `(J_t, 0, H_t)` that do not depend on `s`, the Floer cylinders from `x₋` to `x₊` are
the connecting trajectories of `(H, J)`. -/
theorem mem_connectingCylinderSet_comp_snd_iff {J : ℝ → V → AlmostComplexStructure V}
    {H : ℝ → V → ℝ} :
    u ∈ ω.connectingCylinderSet (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) B xm xp ↔
      ω.IsConnectingTrajectory H J B xm xp u := by
  constructor
  · rintro ⟨⟨E, hu⟩, hm, hp⟩
    obtain ⟨hs, hper, hB, hF, hE⟩ := mem_floerCylinderSet.1 hu
    exact ⟨hs, hper, hB, hF, ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE, hm, hp⟩
  · intro h
    exact ⟨⟨_, mem_floerCylinderSet.2 ⟨h.contDiff, fun s t ↦ h.periodic s t, h.mem,
      h.isComplexLinearMap, (ENNReal.ofReal_toReal h.lintegral_floerEnergyDensity_ne_top).ge⟩⟩,
      h.tendstoUniformly_atBot, h.tendstoUniformly_atTop⟩

/-- **Cylinders between different loops come in infinite families.** For data `(J_t, 0, H_t)` that
do not depend on `s`, if there is a Floer cylinder between two different loops, there are infinitely
many: its translations in `s` are pairwise different. -/
theorem infinite_connectingCylinderSet_comp_snd {J : ℝ → V → AlmostComplexStructure V}
    {H : ℝ → V → ℝ} {x y : ℝ → V} (hne : x ≠ y)
    (h : (ω.connectingCylinderSet (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) B x y).Nonempty) :
    (ω.connectingCylinderSet (fun z ↦ J z.2) (fun _ _ ↦ 0) (fun z ↦ H z.2) B x y).Infinite := by
  obtain ⟨u, hu⟩ := h
  rw [mem_connectingCylinderSet_comp_snd_iff] at hu
  refine infinite_of_injective_forall_mem (f := fun (a : ℝ) z ↦ u (z + (a, 0))) (fun a b hab ↦ ?_)
    fun a ↦ mem_connectingCylinderSet_comp_snd_iff.2 (hu.comp_add_right a)
  refine (sub_eq_zero.1 (hu.eq_zero_of_comp_add_eq hne fun z ↦ ?_)).symm
  have hz : u (z + (-a, 0) + (a, 0)) = u (z + (-a, 0) + (b, 0)) := congrFun hab (z + (-a, 0))
  rwa [show z + (-a, 0) + (a, 0) = z by ext <;> simp,
    show z + (-a, 0) + (b, 0) = z + (b - a, 0) by ext <;> simp [sub_eq_neg_add, add_assoc]] at hz

/-- The connecting trajectories depend only on the Hamiltonian vector fields. In particular those of
`H` and `H + c(t)` are the same. -/
theorem isConnectingTrajectory_iff_of_hamiltonianVectorField_eq
    {J : ℝ → V → AlmostComplexStructure V} {H H' : ℝ → V → ℝ}
    (h : ∀ t, ω.hamiltonianVectorField (H t) = ω.hamiltonianVectorField (H' t)) :
    ω.IsConnectingTrajectory H J B xm xp u ↔ ω.IsConnectingTrajectory H' J B xm xp u := by
  rw [← mem_connectingCylinderSet_comp_snd_iff, ← mem_connectingCylinderSet_comp_snd_iff,
    connectingCylinderSet_eq_of_hamiltonianVectorField_eq (fun _ ↦ rfl) fun z ↦ h z.2]

/-- **The stationary cylinder over a common orbit.** If `x` is a one-periodic orbit in `B` of every
Hamiltonian `H_{(s, ·)}` of a smooth family, the map `(s, t) ↦ x(t)` is a Floer cylinder from `x`
to `x` for the data `(J, 0, H_{(s, t)})`, whatever `J` is. -/
theorem comp_snd_mem_connectingCylinderSet {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {H : ℝ × ℝ → V → ℝ} {x : ℝ → V}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (hper : Periodic x 1)
    (hx : ∀ s t, HasDerivAt x (ω.hamiltonianVectorField (H (s, t)) (x t)) t) (hxB : ∀ t, x t ∈ B) :
    (fun z ↦ x z.2) ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B x x := by
  -- At `z = (s, t)` the data are those of the `s`-independent Hamiltonian `H_{(s, ·)}`.
  have hzero (z : ℝ × ℝ) : ω.perturbedFDeriv (fun _ _ ↦ 0) H (fun w ↦ x w.2) z = 0 := by
    refine (ω.perturbedFDeriv_congr (Kt' := fun w ↦ H (z.1, w.2)) _ rfl rfl).trans
      (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [perturbedFDeriv_comp_snd_apply (H := fun t ↦ H (z.1, t)) (hx z.1 z.2).differentiableAt,
      (hx z.1 z.2).deriv, sub_self, smul_zero, zero_apply]
  have hxs : ContDiff ℝ (⊤ : ℕ∞) x := ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤)
    (H := fun t ↦ H (0, t))
    (hH.comp ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)) (hx 0)
  refine mem_connectingCylinderSet.2 ⟨⟨0, mem_floerCylinderSet.2 ⟨hxs.comp contDiff_snd,
    fun _ t ↦ hper t, fun z ↦ hxB z.2, fun z ↦ ?_, ?_⟩⟩, ?_, ?_⟩
  · rw [hzero, isComplexLinearMap_stdComplexLine_iff]
    simp
  · simp [floerEnergyDensity_def, hzero]
  all_goals exact TendstoUniformly.const_left

end Defs

section Asymptotic

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V}

/-- **Continuation cylinders are asymptotic maps.** Let the Floer data be smooth and cylindrical
near the ends, with `K_s` and `K_t` of period one in `t` and `J` tamed by `ω` on the compact set
`B`. Then a Floer cylinder in `B` from an orbit of `H₋` to an orbit of `H₊` is an asymptotic map:
its slice defects tend to zero at both ends. -/
theorem exists_asymptoticMap_of_mem_connectingCylinderSet
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
    {B : Set V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {xm xp : ℝ → V}
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) {u : ℝ × ℝ → V}
    (hu : u ∈ ω.connectingCylinderSet J Ks Kt B xm xp) :
    ∃ w : AsymptoticMap ω Hm Hp xm xp, ⇑w = u := by
  obtain ⟨⟨E, hE⟩, hum, hup⟩ := mem_connectingCylinderSet.1 hu
  exact ⟨⟨u, contDiff_of_mem_floerCylinderSet (n := 2) hE, periodic_of_mem_floerCylinderSet hE,
    hum, hup,
    tendstoUniformlyOn_sliceDefect_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB
      hJt hE hxm hum,
    tendstoUniformlyOn_sliceDefect_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper hB
      hJt hE hxp hup⟩, rfl⟩

/-- **Finite-energy continuation cylinders connect periodic orbits.** Let the Floer data be smooth,
of period one in `t` and cylindrical near the ends, with `J` tamed by `ω` on the compact set `B`.
Let the suspended vector fields of `H₋` and `H₊` be globally Lipschitz, and let the one-periodic
orbits of `H₋` and `H₊` in `B` be nondegenerate. Then every Floer cylinder in `B` of finite energy
is a Floer cylinder from a one-periodic orbit of `H₋` in `B` to one of `H₊`. -/
theorem exists_mem_connectingCylinderSet
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {u₀ : ℝ × ℝ → V}
    {B : Set V} (hcyl : IsCylindricalNearEnds J Ks Kt Jm Jp Hm Hp R u₀)
    (hKs : ContDiff ℝ (⊤ : ℕ∞) (uncurry Ks)) (hKt : ContDiff ℝ (⊤ : ℕ∞) (uncurry Kt))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hKsper : ∀ s t, Ks (s, t + 1) = Ks (s, t)) (hKtper : ∀ s t, Kt (s, t + 1) = Kt (s, t))
    (hJper : ∀ s t, J (s, t + 1) = J (s, t)) (hB : IsCompact B)
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {Lm Lp : ℝ≥0}
    (hLm : LipschitzWith Lm (ω.timeDependentHamiltonianSuspension Hm))
    (hndm : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hm t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hm hLm 0 1) (y 0))
    (hLp : LipschitzWith Lp (ω.timeDependentHamiltonianSuspension Hp))
    (hndp : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (Hp t) (y t)) t) → (∀ t, y t ∈ B) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow Hp hLp 0 1) (y 0))
    {E : ℝ} {u : ℝ × ℝ → V} (hu : u ∈ ω.floerCylinderSet J Ks Kt B E) :
    ∃ (xm : ω.periodicOrbitsIn Hm B) (xp : ω.periodicOrbitsIn Hp B),
      u ∈ ω.connectingCylinderSet J Ks Kt B xm xp := by
  obtain ⟨xm, hxmp, hxm, hxmB, hum⟩ :=
    exists_periodic_tendstoUniformly_atBot_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
      hJper hB hJt hLm hndm hu
  obtain ⟨xp, hxpp, hxp, hxpB, hup⟩ :=
    exists_periodic_tendstoUniformly_atTop_of_mem_floerCylinderSet hcyl hKs hKt hJ hKsper hKtper
      hJper hB hJt hLp hndp hu
  exact ⟨⟨xm, mem_periodicOrbitsIn.2 ⟨hxmp, hxm, hxmB⟩⟩,
    ⟨xp, mem_periodicOrbitsIn.2 ⟨hxpp, hxp, hxpB⟩⟩, mem_connectingCylinderSet.2 ⟨⟨E, hu⟩, hum, hup⟩⟩

end Asymptotic

section Homotopy

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
  {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ} {B : Set V}
  {u₀ u : ℝ × ℝ → V}

/-- Along a continuation cylinder with values in `B`, the derivative `∂_s H` is integrable over
`ℝ × [0, 1]`, and `-∫ ∂_s H(u) ≤ ∫ b` if `-∂_s H ≤ b` on `B`. -/
private theorem integrableOn_fderiv_and_neg_integral_le_of_mem_floerCylinderSet
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z) {E : ℝ}
    (hu : u ∈ ω.floerCylinderSet J (fun _ _ ↦ 0) H B E) :
    IntegrableOn (fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal)
        ((univ : Set ℝ) ×ˢ Icc 0 1) ∧
      -∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal ≤
        ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z := by
  have hint := integrableOn_univ_prod_fderiv (a := -R) (b := R)
    (contMDiff_prod_modelWithCornersSelf_iff.2 (hH.of_le (by simp)).contMDiff)
    (contDiff_of_mem_floerCylinderSet (n := 1) hu).contMDiff
    (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le_neg (s, t) hs)
    (fun s hs t ↦ hcyl.hamiltonianT_eq_of_le (s, t) hs)
  refine ⟨hint, ?_⟩
  rw [← integral_neg]
  exact setIntegral_mono_on hint.neg hb (MeasurableSet.univ.prod measurableSet_Icc)
    fun z hz ↦ hHb z hz _ (mem_of_mem_floerCylinderSet hu z)

variable (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
  (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
  (hJ : ContDiff ℝ (⊤ : ℕ∞)
    fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
  (hHper : ∀ s t, H (s, t + 1) = H (s, t))
  (hB : IsCompact B) (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x)) {xm xp : ℝ → V}
  (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
  (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t)
include hcyl hH hJ hHper hB hJt hxm hxp

/-- The two ends of a cylinder: the actions of its loops for the homotopy tend to the actions of the
orbits `x₋` and `x₊`. -/
private theorem tendsto_hamiltonianAction_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atBot
        (𝓝 (ω.hamiltonianAction Hm xm)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction (fun t ↦ H (s, t)) (fun t ↦ u (s, t))) atTop
        (𝓝 (ω.hamiltonianAction Hp xp)) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := hu
  constructor
  · refine (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_neg hJ hH).2 hu hxm hm).congr'
        ((eventually_le_atBot (-R)).mono fun s hs ↦ ?_)
    exact congrArg (ω.hamiltonianAction · _)
      (funext fun t ↦ (hcyl.hamiltonianT_eq_of_le_neg (s, t) hs).symm)
  · refine (tendsto_hamiltonianAction_of_mem_floerCylinderSet hcyl contDiff_const hH hJ
      (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_pos hJ hH).2 hu hxp hp).congr'
        ((eventually_ge_atTop R).mono fun s hs ↦ ?_)
    exact congrArg (ω.hamiltonianAction · _)
      (funext fun t ↦ (hcyl.hamiltonianT_eq_of_le (s, t) hs).symm)

/-- **The action shift of a continuation cylinder.** Let `H_{(s, t)}` be a smooth homotopy of period
one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, and let `J` be smooth, cylindrical
near the ends and tamed by `ω` on the compact set `B`. Let `b` be integrable on `ℝ × [0, 1]` with
`-∂_s H_{(s, t)}(x) ≤ b(s, t)` for `x ∈ B`. If there is a Floer cylinder in `B` from the orbit `x₋`
of `H₋` to the orbit `x₊` of `H₊`, then `A(x₋) ≤ A(x₊) + ∫ b`. -/
theorem hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z)
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) :
    ω.hamiltonianAction Hm xm ≤
      ω.hamiltonianAction Hp xp + ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z := by
  obtain ⟨hAm, hAp⟩ := tendsto_hamiltonianAction_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp hu
  obtain ⟨⟨E, hu⟩, -, -⟩ := hu
  have hf := (integrableOn_fderiv_and_neg_integral_le_of_mem_floerCylinderSet hcyl hH hb hHb hu).2
  set f := fun z ↦ fderiv ℝ (fun w ↦ H w (u z)) z stdComplexLineReal
  -- On `[-s, s] × [0, 1]` with `s > R`, which carries the whole integral of `∂_s H`, this is the
  -- action estimate over a rectangle.
  refine (le_of_tendsto_of_tendsto (hAm.comp tendsto_neg_atTop_atBot)
    (hAp.sub_const (∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z)) ?_).trans (by linarith)
  filter_upwards [eventually_gt_atTop R, eventually_ge_atTop 0] with s hs hs₀
  have hrect : ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, f z = ∫ z in Icc (-s) s ×ˢ Icc 0 1, f z :=
    setIntegral_univ_prod_fderiv_eq_setIntegral_Icc_prod
      (fun σ hσ t ↦ hcyl.hamiltonianT_eq_of_le_neg (σ, t) (hσ.trans (neg_le_neg hs.le)))
      (fun σ hσ t ↦ hcyl.hamiltonianT_eq_of_le (σ, t) (hs.le.trans hσ)) u
  rw [hrect]
  exact ω.hamiltonianAction_le_hamiltonianAction_sub_integral (J := fun z ↦ J z (u z))
    (fun z _ ↦ hJt z _ (mem_of_mem_floerCylinderSet hu z)) (hH.of_le (by simp)) isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 2) hu).contDiffOn (by linarith) (subset_univ _)
    (fun s _ ↦ by simpa using periodic_of_mem_floerCylinderSet hu s 0)
    fun z _ ↦ by simpa using floer_eq_zero_of_mem_floerCylinderSet hu z

/-- **The energy bound of continuation cylinders.** Under the hypotheses of
`TauCeti.SymplecticForm.hamiltonianAction_le_add_integral_of_mem_connectingCylinderSet` on the
homotopy `H_{(s, t)}`, on `J` and on `b`, every Floer cylinder in `B` from the orbit `x₋` of `H₋` to
the orbit `x₊` of `H₊` has energy at most `A(x₊) - A(x₋) + ∫ b`. -/
theorem connectingCylinderSet_subset_floerCylinderSet {b : ℝ × ℝ → ℝ}
    (hb : IntegrableOn b ((univ : Set ℝ) ×ˢ Icc 0 1))
    (hHb : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1, ∀ x ∈ B,
      -fderiv ℝ (fun w ↦ H w x) z stdComplexLineReal ≤ b z) :
    ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ⊆
      ω.floerCylinderSet J (fun _ _ ↦ 0) H B
        (ω.hamiltonianAction Hp xp - ω.hamiltonianAction Hm xm +
          ∫ z in (univ : Set ℝ) ×ˢ Icc 0 1, b z) := by
  intro u hu
  obtain ⟨hAm, hAp⟩ := tendsto_hamiltonianAction_of_mem_connectingCylinderSet hcyl hH hJ hHper hB
    hJt hxm hxp hu
  obtain ⟨⟨E, hu⟩, -, -⟩ := hu
  obtain ⟨hint, hle⟩ :=
    integrableOn_fderiv_and_neg_integral_le_of_mem_floerCylinderSet hcyl hH hb hHb hu
  obtain ⟨hs, hper, hBu, hF, -⟩ := mem_floerCylinderSet.1 hu
  refine mem_floerCylinderSet.2 ⟨hs, hper, hBu, hF, ?_⟩
  rw [ω.lintegral_floerEnergyDensity_eq_of_tendsto_hamiltonianAction_sub_integral
    (J := fun z ↦ J z (u z)) (fun z _ ↦ hJt z _ (hBu z)) (hH.of_le (by simp)) isOpen_univ
    (contDiff_of_mem_floerCylinderSet (n := 2) hu).contDiffOn (subset_univ _)
    (fun s ↦ by simpa using hper s 0)
    (fun z _ ↦ by simpa using floer_eq_zero_of_mem_floerCylinderSet hu z) hint hAm hAp]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **The actions at the ends of a translated continuation cylinder.** The actions of the loops of
the translate by `a` of a continuation cylinder from `x₋` to `x₊`, for the Hamiltonians `H₋` and
`H₊` of the ends, tend to those of `x₋` and `x₊`. -/
theorem tendsto_hamiltonianAction_comp_sub_of_mem_connectingCylinderSet
    (hu : u ∈ ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp) (a : ℝ) :
    Tendsto (fun s ↦ ω.hamiltonianAction Hm fun t ↦ u ((s, t) - (a, 0))) atBot
        (𝓝 (ω.hamiltonianAction Hm xm)) ∧
      Tendsto (fun s ↦ ω.hamiltonianAction Hp fun t ↦ u ((s, t) - (a, 0))) atTop
        (𝓝 (ω.hamiltonianAction Hp xp)) := by
  obtain ⟨⟨E, hu⟩, hm, hp⟩ := mem_connectingCylinderSet.1 hu
  constructor
  · simpa [comp_def, sub_eq_add_neg] using (tendsto_hamiltonianAction_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_neg hJ hH).2 hu
      hxm hm).comp (tendsto_atBot_add_const_right atBot (-a) tendsto_id)
  · simpa [comp_def, sub_eq_add_neg] using (tendsto_hamiltonianAction_of_mem_floerCylinderSet
      hcyl contDiff_const hH hJ (fun _ _ ↦ rfl) hHper hB hJt (hcyl.contDiff_endData_pos hJ hH).2 hu
      hxp hp).comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)

end Homotopy

section Family

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {Jm Jp : ℝ → V → AlmostComplexStructure V} {Hm Hp : ℝ → V → ℝ} {R : ℝ}
  {B : Set V} {u₀ : ℝ × ℝ → V} {xm xp : ℝ → V}

/-- **The continuation cylinders of a compact family have bounded energy.** Let `H_{p,(s, t)}` be a
family of homotopies, smooth in `(p, (s, t), x)` for `p` in the open set `O`, and let `C ⊆ O` be
compact. For `p ∈ C`, let `H_p` be of period one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for
`s ≥ R`, and let `J_p` be smooth, cylindrical near the ends and tamed by `ω` on the compact set `B`.
Then there is one bound for the energy of all Floer cylinders in `B` from the orbit `x₋` of `H₋` to
the orbit `x₊` of `H₊` for the data at the parameters `p ∈ C`. -/
theorem exists_forall_connectingCylinderSet_subset_floerCylinderSet {P : Type*}
    [NormedAddCommGroup P] [NormedSpace ℝ P] {J : P → ℝ × ℝ → V → AlmostComplexStructure V}
    {H : P → ℝ × ℝ → V → ℝ} {O C : Set P} (hO : IsOpen O) (hC : IsCompact C) (hCO : C ⊆ O)
    (hcyl : ∀ p ∈ C, IsCylindricalNearEnds (J p) (fun _ _ ↦ 0) (H p) Jm Jp Hm Hp R u₀)
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) (uncurry (uncurry H)) ((O ×ˢ univ) ×ˢ univ))
    (hJ : ∀ p ∈ C, ContDiff ℝ (⊤ : ℕ∞)
      fun q : (ℝ × ℝ) × V ↦ (J p q.1 q.2).toLinearMap.toContinuousLinearMap)
    (hHper : ∀ p ∈ C, ∀ s t, H p (s, t + 1) = H p (s, t)) (hB : IsCompact B)
    (hJt : ∀ p ∈ C, ∀ z, ∀ x ∈ B, ω.Tames (J p z x))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) :
    ∃ E, ∀ p ∈ C, ω.connectingCylinderSet (J p) (fun _ _ ↦ 0) (H p) B xm xp ⊆
      ω.floerCylinderSet (J p) (fun _ _ ↦ 0) (H p) B E := by
  obtain ⟨c, -, hc⟩ := exists_forall_neg_fderiv_le_indicator hO hC hCO (hH.of_le (by simp))
    (fun p hp ↦ (hcyl p hp).hamiltonianT_eq_of_le_neg)
    (fun p hp ↦ (hcyl p hp).hamiltonianT_eq_of_le) hB
  exact ⟨_, fun p hp ↦ connectingCylinderSet_subset_floerCylinderSet (hcyl p hp)
    (hH.contDiff_slice (hCO hp)) (hJ p hp) (hHper p hp) hB (hJt p hp) hxm hxp
    ((integrable_indicator_iff (measurableSet_Icc.prod measurableSet_Icc)).2
      (continuousOn_const.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))).integrableOn
    fun z hz ↦ hc p hp z hz.2⟩

/-- **The continuation cylinders between two orbits have bounded energy.** Let `H_{(s, t)}` be a
smooth homotopy of period one in `t`, equal to `H₋` for `s ≤ -R` and to `H₊` for `s ≥ R`, and let
`J` be smooth, cylindrical near the ends and tamed by `ω` on the compact set `B`. Then there is one
bound for the energy of all Floer cylinders in `B` from the orbit `x₋` of `H₋` to the orbit `x₊` of
`H₊`. -/
theorem exists_connectingCylinderSet_subset_floerCylinderSet
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {H : ℝ × ℝ → V → ℝ}
    (hcyl : IsCylindricalNearEnds J (fun _ _ ↦ 0) H Jm Jp Hm Hp R u₀)
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H))
    (hJ : ContDiff ℝ (⊤ : ℕ∞)
      fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hHper : ∀ s t, H (s, t + 1) = H (s, t)) (hB : IsCompact B)
    (hJt : ∀ z, ∀ x ∈ B, ω.Tames (J z x))
    (hxm : ∀ t, HasDerivAt xm (ω.hamiltonianVectorField (Hm t) (xm t)) t)
    (hxp : ∀ t, HasDerivAt xp (ω.hamiltonianVectorField (Hp t) (xp t)) t) :
    ∃ E, ω.connectingCylinderSet J (fun _ _ ↦ 0) H B xm xp ⊆
      ω.floerCylinderSet J (fun _ _ ↦ 0) H B E := by
  have hslice : ContDiff ℝ (⊤ : ℕ∞) fun q : (Unit × (ℝ × ℝ)) × V ↦ (q.1.2, q.2) := by fun_prop
  -- This is the case of a constant family over a point.
  obtain ⟨E, hE⟩ := exists_forall_connectingCylinderSet_subset_floerCylinderSet (P := Unit)
    (J := fun _ ↦ J) (H := fun _ ↦ H) isOpen_univ isCompact_univ subset_rfl (fun _ _ ↦ hcyl)
    (hH.comp hslice).contDiffOn (fun _ _ ↦ hJ) (fun _ _ ↦ hHper) hB (fun _ _ ↦ hJt)
    hxm hxp
  exact ⟨E, hE () (mem_univ _)⟩

end Family

end TauCeti.SymplecticForm

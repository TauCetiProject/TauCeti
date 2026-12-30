/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.MFDeriv.FixedPoint
public import TauCeti.Geometry.Symplectic.Floer.Action
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Basic
public import TauCeti.Geometry.Symplectic.Hamiltonian.TimeDependent
import TauCeti.Analysis.Calculus.FDeriv.Prod
import TauCeti.Dynamics.Flow.Translation
import TauCeti.Geometry.Symplectic.Floer.Compactness.NoBubbling
import TauCeti.Geometry.Symplectic.Floer.CylindricalEnd
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Asymptotic
import TauCeti.Geometry.Symplectic.Floer.HalfCylinder.Basic
import TauCeti.Geometry.Symplectic.Floer.Manifold.Translation
import TauCeti.Geometry.Symplectic.Floer.Trajectory
import TauCeti.Geometry.Symplectic.Floer.Translation.Basic
import TauCeti.Topology.Order.Compact
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded
import TauCeti.Topology.UniformSpace.UniformConvergence.Shift

/-!
# Connecting trajectories of the Floer equation

Let `(V, ω)` be a finite-dimensional symplectic vector space, `H` a time-dependent Hamiltonian and
`J_t(x)` a time-dependent family of almost complex structures. The Floer differential counts the
finite-energy solutions `u : ℝ × ℝ → V` of

`∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0`,

of period one in `t`, whose loops `u(s, ·)` converge uniformly to one-periodic orbits `x₀` as
`s → -∞` and `x₁` as `s → ∞`. The predicate `TauCeti.SymplecticForm.IsConnectingTrajectory` bundles
the conditions on `u`, together with its confinement to a set `K`, for arbitrary maps
`x₀, x₁ : ℝ → V`. That `x₀` and `x₁` are orbits of `H` is not part of the predicate, but a separate
hypothesis of the results that need it. This file records the facts that follow at once. The
stationary cylinder over a one-periodic orbit is a connecting trajectory from the orbit to itself
(`TauCeti.SymplecticForm.isConnectingTrajectory_comp_snd`).

Whatever the set `K`, a connecting trajectory is bounded
(`TauCeti.SymplecticForm.IsConnectingTrajectory.isBounded_range`), so it is also a connecting
trajectory in a compact ball (`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_closedBall`).

The data do not depend on `s`, so the translates `(s, t) ↦ u(s + c, t)` of a connecting trajectory
are connecting trajectories with the same ends
(`TauCeti.SymplecticForm.IsConnectingTrajectory.comp_add_right`). If the ends are different, the
trajectory is not stationary
(`TauCeti.SymplecticForm.IsConnectingTrajectory.exists_apply_ne_apply_zero`), and no translation
other than the identity fixes it
(`TauCeti.SymplecticForm.IsConnectingTrajectory.eq_zero_of_comp_add_eq`). A pointwise limit of
translates of one connecting trajectory, along an ultrafilter, is again a translate of it, or the
stationary cylinder over one of its ends
(`TauCeti.SymplecticForm.IsConnectingTrajectory.eq_comp_add_or_eq_of_tendsto`), so if the ends are
different and the translates converge to the trajectory itself, the translations tend to zero
(`TauCeti.SymplecticForm.IsConnectingTrajectory.tendsto_zero_of_tendsto_comp_add`). If `K` is
compact, `ω` tames `J` on `K` and the ends are orbits, the actions of the loops of `u` tend to the
actions of the ends
(`TauCeti.SymplecticForm.IsConnectingTrajectory.tendsto_hamiltonianAction_atBot` and
`TauCeti.SymplecticForm.IsConnectingTrajectory.tendsto_hamiltonianAction_atTop`), since the
derivative of `u` is bounded: the symplectic form of a vector space is exact, so no sphere bubbles
off. The action increases along `u`, so every loop has action between those of the two ends
(`TauCeti.SymplecticForm.IsConnectingTrajectory.hamiltonianAction_mem_Icc`), and if `u` is not
stationary, the action of its positive end is larger than that of its negative end
(`TauCeti.SymplecticForm.IsConnectingTrajectory.hamiltonianAction_lt`).

Two orbits joined by a connecting trajectory in `K` along which the action increases strictly form
an action-increasing connection (`TauCeti.SymplecticForm.IsActionIncreasingConnection`). Finite
chains of these are what breaks off a sequence of solutions at an end.

Conversely, suppose that all one-periodic orbits of `H` in the compact set `K` are nondegenerate and
that the suspended Hamiltonian vector field is globally Lipschitz, so that its evolution is defined.
Then every smooth finite-energy solution of period one in `t` with values in `K` is a connecting
trajectory between two one-periodic orbits
(`TauCeti.SymplecticForm.exists_isConnectingTrajectory_of_lintegral_ne_top`). Without these two
hypotheses, the ends of every connecting trajectory in `K` are still orbits, by finiteness of the
energy (`TauCeti.SymplecticForm.IsConnectingTrajectory.hasDerivAt_ends`).

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Lecture 1, on connecting orbits and their energy.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped NNReal Manifold

namespace TauCeti.SymplecticForm

section Defs

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- `ω.IsConnectingTrajectory H J K x₀ x₁ u` says that `u` is a smooth finite-energy solution of the
Floer equation `∂_s u + J_t(u) (∂_t u - X_{H_t}(u)) = 0` on the plane, of period one in `t` and
with values in `K`, whose loops `u(s, ·)` converge uniformly to `x₀` as `s → -∞` and to `x₁` as
`s → ∞`. The ends `x₀` and `x₁` are arbitrary maps; they are not required to be orbits of `H`. -/
structure IsConnectingTrajectory (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (x₀ x₁ : ℝ → V) (u : ℝ × ℝ → V) :
    Prop where
  /-- The trajectory is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) u
  /-- The loops of the trajectory have period one. -/
  periodic : ∀ s, Periodic (fun t ↦ u (s, t)) 1
  /-- The trajectory takes values in `K`. -/
  mem : ∀ z, u z ∈ K
  /-- The trajectory solves the Floer equation, in the form `(du - X_H ⊗ dt)^{0,1} = 0`. -/
  isComplexLinearMap : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (u z))
    (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z : ℝ × ℝ →ₗ[ℝ] V)
  /-- The trajectory has finite energy. -/
  lintegral_floerEnergyDensity_ne_top : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
    ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≠ ⊤
  /-- The loops converge uniformly to `x₀` at the negative end. -/
  tendstoUniformly_atBot : TendstoUniformly (fun s t ↦ u (s, t)) x₀ atBot
  /-- The loops converge uniformly to `x₁` at the positive end. -/
  tendstoUniformly_atTop : TendstoUniformly (fun s t ↦ u (s, t)) x₁ atTop

/-- The connecting trajectories depend only on the Hamiltonian vector fields. In particular those of
`H` and `H + c(t)` are the same. -/
theorem isConnectingTrajectory_iff_of_hamiltonianVectorField_eq {ω : SymplecticForm V}
    {H H' : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {K : Set V} {x₀ x₁ : ℝ → V}
    {u : ℝ × ℝ → V} (h : ∀ t, ω.hamiltonianVectorField (H t) = ω.hamiltonianVectorField (H' t)) :
    ω.IsConnectingTrajectory H J K x₀ x₁ u ↔ ω.IsConnectingTrajectory H' J K x₀ x₁ u := by
  have hD (z : ℝ × ℝ) : ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H' w.2) u z :=
    ContinuousLinearMap.ext fun v ↦ by rw [perturbedFDeriv_apply, perturbedFDeriv_apply, h]
  have hE (z : ℝ × ℝ) : ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z =
      ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H' w.2) u z := by
    rw [floerEnergyDensity_def, floerEnergyDensity_def, hD]
  constructor
  · exact fun hu ↦ { hu with
      isComplexLinearMap := fun z ↦ hD z ▸ hu.isComplexLinearMap z
      lintegral_floerEnergyDensity_ne_top := by
        simpa only [hE] using hu.lintegral_floerEnergyDensity_ne_top }
  · exact fun hu ↦ { hu with
      isComplexLinearMap := fun z ↦ (hD z).symm ▸ hu.isComplexLinearMap z
      lintegral_floerEnergyDensity_ne_top := by
        simpa only [hE] using hu.lintegral_floerEnergyDensity_ne_top }

namespace IsConnectingTrajectory

variable {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- A connecting trajectory is of class `C^n` for every natural number `n`. -/
theorem contDiff_nat (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (n : ℕ) : ContDiff ℝ n u :=
  h.contDiff.of_le (mod_cast le_top)

/-- A connecting trajectory is a zero of the Floer operator. -/
theorem floerOperator_eq_zero (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (z : ℝ × ℝ) :
    ω.floerOperator (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u z = 0 :=
  (ω.floerOperator_eq_zero_iff (fun w ↦ J w.2) (fun _ _ ↦ 0) (fun w ↦ H w.2) u z).2
    (h.isComplexLinearMap z)

/-- The negative end of a connecting trajectory in a closed set `K` lies in `K`. -/
theorem left_mem (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hK : IsClosed K) (t : ℝ) :
    x₀ t ∈ K :=
  hK.mem_of_tendsto (h.tendstoUniformly_atBot.tendsto_at t) (.of_forall fun _ ↦ h.mem _)

/-- The positive end of a connecting trajectory in a closed set `K` lies in `K`. -/
theorem right_mem (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hK : IsClosed K) (t : ℝ) :
    x₁ t ∈ K :=
  hK.mem_of_tendsto (h.tendstoUniformly_atTop.tendsto_at t) (.of_forall fun _ ↦ h.mem _)

/-- The ends of a connecting trajectory are determined by the map. -/
theorem ends_unique {y₀ y₁ : ℝ → V} (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (h' : ω.IsConnectingTrajectory H J K y₀ y₁ u) : x₀ = y₀ ∧ x₁ = y₁ :=
  ⟨funext fun t ↦ tendsto_nhds_unique (h.tendstoUniformly_atBot.tendsto_at t)
      (h'.tendstoUniformly_atBot.tendsto_at t),
    funext fun t ↦ tendsto_nhds_unique (h.tendstoUniformly_atTop.tendsto_at t)
      (h'.tendstoUniformly_atTop.tendsto_at t)⟩

/-- A connecting trajectory in `K` is a connecting trajectory in every larger set. -/
theorem mono {K' : Set V} (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hK : K ⊆ K') :
    ω.IsConnectingTrajectory H J K' x₀ x₁ u :=
  { h with mem := fun z ↦ hK (h.mem z) }

/-- The negative end of a connecting trajectory has period one. -/
theorem left_periodic (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) : Periodic x₀ 1 := fun t ↦
  tendsto_nhds_unique (h.tendstoUniformly_atBot.tendsto_at (t + 1))
    ((h.tendstoUniformly_atBot.tendsto_at t).congr fun s ↦ (h.periodic s t).symm)

/-- The positive end of a connecting trajectory has period one. -/
theorem right_periodic (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) : Periodic x₁ 1 := fun t ↦
  tendsto_nhds_unique (h.tendstoUniformly_atTop.tendsto_at (t + 1))
    ((h.tendstoUniformly_atTop.tendsto_at t).congr fun s ↦ (h.periodic s t).symm)

/-- **A connecting trajectory is bounded**: its range is bounded, with no assumption on the set
`K`. -/
theorem isBounded_range (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) :
    Bornology.IsBounded (range u) :=
  let ⟨C, hC⟩ := exists_forall_norm_le_of_periodic_of_tendstoUniformlyOn h.contDiff.continuous
    h.periodic h.tendstoUniformly_atBot.tendstoUniformlyOn
    h.tendstoUniformly_atTop.tendstoUniformlyOn
  isBounded_iff_forall_norm_le.2 ⟨C, forall_mem_range.2 hC⟩

/-- A connecting trajectory is bounded (`isBounded_range`), so it is also a connecting trajectory
in a closed ball, whatever the set `K`. In finite dimension the ball is compact, which is what the
results that assume `K` compact need. -/
theorem exists_closedBall (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) :
    ∃ r : ℝ, ω.IsConnectingTrajectory H J (Metric.closedBall 0 r) x₀ x₁ u :=
  let ⟨r, hr⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 h.isBounded_range
  ⟨r, { h with mem := fun z ↦ hr (mem_range_self z) }⟩

/-- **Translates of connecting trajectories are connecting trajectories**, with the same ends. -/
theorem comp_add_right (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (c : ℝ) :
    ω.IsConnectingTrajectory H J K x₀ x₁ fun z ↦ u (z + (c, 0)) where
  contDiff := h.contDiff.comp (contDiff_id.add contDiff_const)
  periodic s t := by simpa using h.periodic (s + c) t
  mem _ := h.mem _
  isComplexLinearMap z := isComplexLinearMap_perturbedFDeriv_comp_add_right c z
    (h.isComplexLinearMap _)
  lintegral_floerEnergyDensity_ne_top := by
    have hpre : (· + ((c, 0) : ℝ × ℝ)) ⁻¹' ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) =
        univ ×ˢ Icc 0 1 := by ext; simp
    have hE := ω.constSmooth.lintegral_floerEnergyDensity_comp_add_right (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u (c, 0) (univ ×ˢ Icc 0 1)
    simp only [floerEnergyDensity_constSmooth, hpre, Prod.snd_add, add_zero] at hE
    exact hE.trans_ne h.lintegral_floerEnergyDensity_ne_top
  tendstoUniformly_atBot := by
    simpa [tendstoUniformlyOn_univ] using (tendstoUniformlyOn_atBot_comp_add_const_iff c).2
      (tendstoUniformlyOn_univ.2 h.tendstoUniformly_atBot)
  tendstoUniformly_atTop := by
    simpa [tendstoUniformlyOn_univ] using (tendstoUniformlyOn_atTop_comp_add_const_iff c).2
      (tendstoUniformlyOn_univ.2 h.tendstoUniformly_atTop)

/-- A connecting trajectory with different ends is not stationary. -/
theorem exists_apply_ne_apply_zero (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hne : x₀ ≠ x₁) :
    ∃ s t, u (s, t) ≠ u (0, t) := by
  by_contra! hst
  refine hne (funext fun t ↦ ?_)
  have hbot := h.tendstoUniformly_atBot.tendsto_at t
  have htop := h.tendstoUniformly_atTop.tendsto_at t
  simp only [hst] at hbot htop
  exact (tendsto_nhds_unique hbot tendsto_const_nhds).trans
    (tendsto_nhds_unique tendsto_const_nhds htop)

/-- A connecting trajectory with different ends is not the stationary cylinder over a loop. -/
theorem not_forall_eq_apply_snd (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hne : x₀ ≠ x₁)
    {y : ℝ → V} : ¬ ∀ z, u z = y z.2 := fun hy ↦
  let ⟨s, t, hst⟩ := h.exists_apply_ne_apply_zero hne
  hst ((hy (s, t)).trans (hy (0, t)).symm)

/-- **Translations act freely on connecting trajectories with different ends.** The only
translation in `s` that fixes a connecting trajectory with different ends is the identity. -/
theorem eq_zero_of_comp_add_eq (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) (hne : x₀ ≠ x₁) {e : ℝ}
    (he : ∀ z, u z = u (z + (e, 0))) : e = 0 := by
  by_contra h0
  refine hne (funext fun t ↦ ?_)
  -- Both ends are `u(0, t)`, the constant value of `u(·, t)` along the multiples of `|e|`.
  have hper : Periodic (fun s ↦ u (s, t)) |e| := by
    have h' : Periodic (fun s ↦ u (s, t)) e := fun s ↦ by simpa using (he (s, t)).symm
    rcases abs_choice e with he' | he' <;> rw [he']
    exacts [h', h'.neg]
  have htop : Tendsto (fun n : ℕ ↦ (0 : ℝ) + n • |e|) atTop atTop := by
    simpa using tendsto_natCast_atTop_atTop.atTop_mul_const (abs_pos.2 h0)
  have hbot : Tendsto (fun n : ℕ ↦ (0 : ℝ) + n • -|e|) atTop atBot :=
    (tendsto_neg_atTop_atBot.comp htop).congr fun n ↦ by simp
  exact (hper.neg.eq_of_tendsto_of_tendsto_add_nsmul (h.tendstoUniformly_atBot.tendsto_at t)
    hbot).symm.trans
    (hper.eq_of_tendsto_of_tendsto_add_nsmul (h.tendstoUniformly_atTop.tendsto_at t) htop)

/-- **Limits of translates of a connecting trajectory.** If the translates `u(s + a_k, t)` of a
connecting trajectory converge pointwise to `f` along an ultrafilter, then either `a_k` converges to
some `c` and `f` is the translate `u(s + c, t)`, or `f` is the stationary cylinder over one of the
ends of `u`. -/
theorem eq_comp_add_or_eq_of_tendsto
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u) {ι : Type*} {l : Ultrafilter ι} {a : ι → ℝ}
    {f : ℝ × ℝ → V} (hf : ∀ z, Tendsto (fun k ↦ u (z + (a k, 0))) l (𝓝 (f z))) :
    (∃ c, Tendsto a l (𝓝 c) ∧ ∀ z, f z = u (z + (c, 0))) ∨ (∀ z, f z = x₀ z.2) ∨
      ∀ z, f z = x₁ z.2 := by
  rcases l.tendsto_atBot_or_nhds_or_atTop a with ha | ⟨c, hc⟩ | ha
  · refine .inr (.inl fun z ↦ tendsto_nhds_unique (hf z) ?_)
    have := (h.tendstoUniformly_atBot.tendsto_at z.2).comp (tendsto_atBot_add_const_left _ z.1 ha)
    exact this.congr fun k ↦ congrArg u (by ext <;> simp)
  · refine .inl ⟨c, hc, fun z ↦ tendsto_nhds_unique (hf z) ?_⟩
    exact (h.contDiff.continuous.tendsto _).comp
      (tendsto_const_nhds.add (hc.prodMk_nhds tendsto_const_nhds))
  · refine .inr (.inr fun z ↦ tendsto_nhds_unique (hf z) ?_)
    have := (h.tendstoUniformly_atTop.tendsto_at z.2).comp (tendsto_atTop_add_const_left _ z.1 ha)
    exact this.congr fun k ↦ congrArg u (by ext <;> simp)

/-- **Small motion forces a small translation.** If the translates `u(s + a_k, t)` of a connecting
trajectory with different ends converge pointwise to `u` itself, then `a_k → 0`. -/
theorem tendsto_zero_of_tendsto_comp_add (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hne : x₀ ≠ x₁) {ι : Type*} {l : Filter ι} {a : ι → ℝ}
    (hf : ∀ z, Tendsto (fun k ↦ u (z + (a k, 0))) l (𝓝 (u z))) : Tendsto a l (𝓝 0) := by
  refine (tendsto_iff_ultrafilter _ _ _).2 fun g hg ↦ ?_
  rcases h.eq_comp_add_or_eq_of_tendsto fun z ↦ (hf z).mono_left hg with ⟨c, hc, he⟩ | he | he
  · exact h.eq_zero_of_comp_add_eq hne he ▸ hc
  all_goals exact absurd he (h.not_forall_eq_apply_snd hne)

/-- The derivative `∂_s u` of a connecting trajectory that is not stationary does not
vanish identically. -/
theorem exists_fderiv_apply_one_zero_ne_zero (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) : ∃ z, fderiv ℝ u z (1, 0) ≠ 0 := by
  by_contra! hz
  obtain ⟨s, t, hst⟩ := hns
  exact hst (apply_eq_apply_zero_of_fderiv_fst_eq_zero
    ((h.contDiff_nat 1).differentiable (by simp)) hz s t)

end IsConnectingTrajectory

/-- **The stationary connecting trajectory.** The stationary cylinder `(s, t) ↦ x t` over a
one-periodic orbit `x` in `K` of a smooth Hamiltonian `H` is a connecting trajectory from `x` to
itself. -/
theorem isConnectingTrajectory_comp_snd {ω : SymplecticForm V} {H : ℝ → V → ℝ}
    (hH : ContDiff ℝ (⊤ : ℕ∞) (uncurry H)) (J : ℝ → V → AlmostComplexStructure V) {K : Set V}
    {x : ℝ → V} (hxper : Periodic x 1)
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (H t) (x t)) t) (hxK : ∀ t, x t ∈ K) :
    ω.IsConnectingTrajectory H J K x x fun z ↦ x z.2 where
  contDiff := (ω.contDiff_of_hasDerivAt_hamiltonianVectorField (n := ⊤) hH hx).comp contDiff_snd
  periodic _ := hxper
  mem _ := hxK _
  isComplexLinearMap z :=
    (isComplexLinearMap_perturbedFDeriv_comp_snd_iff (hx z.2).differentiableAt).2 (hx z.2).deriv
  lintegral_floerEnergyDensity_ne_top := by
    simp [floerEnergyDensity_comp_snd (hx _).differentiableAt]
  tendstoUniformly_atBot := fun _ hU ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hU
  tendstoUniformly_atTop := fun _ hU ↦ .of_forall fun _ _ ↦ refl_mem_uniformity hU

/-- `ω.IsActionIncreasingConnection H J K y₀ y₁` says that `y₀` and `y₁` are orbits of `H`, that
the action of `y₁` is larger than that of `y₀`, and that a connecting trajectory in `K` runs from
`y₀` to `y₁`. Chains of these, `Relation.ReflTransGen`, are what breaks off a sequence of solutions
at an end. -/
structure IsActionIncreasingConnection (ω : SymplecticForm V) (H : ℝ → V → ℝ)
    (J : ℝ → V → AlmostComplexStructure V) (K : Set V) (y₀ y₁ : ℝ → V) : Prop where
  /-- The start is an orbit of `H`. -/
  hasDerivAt_left : ∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t
  /-- The end is an orbit of `H`. -/
  hasDerivAt_right : ∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t
  /-- The action increases strictly from the start to the end. -/
  hamiltonianAction_lt : ω.hamiltonianAction H y₀ < ω.hamiltonianAction H y₁
  /-- A connecting trajectory in `K` runs from the start to the end. -/
  exists_isConnectingTrajectory : ∃ w, ω.IsConnectingTrajectory H J K y₀ y₁ w

section IsActionIncreasingConnection

variable {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {y₀ y₁ : ℝ → V}

/-- Unfolding of `TauCeti.SymplecticForm.IsActionIncreasingConnection`. -/
theorem isActionIncreasingConnection_iff :
    ω.IsActionIncreasingConnection H J K y₀ y₁ ↔
      (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.hamiltonianAction H y₀ < ω.hamiltonianAction H y₁ ∧
      ∃ w, ω.IsConnectingTrajectory H J K y₀ y₁ w :=
  ⟨fun ⟨h₀, h₁, hA, hw⟩ ↦ ⟨h₀, h₁, hA, hw⟩, fun ⟨h₀, h₁, hA, hw⟩ ↦ ⟨h₀, h₁, hA, hw⟩⟩

/-- A connecting trajectory between orbits along which the action increases strictly gives an
action-increasing connection. -/
theorem IsConnectingTrajectory.isActionIncreasingConnection {w : ℝ × ℝ → V}
    (h : ω.IsConnectingTrajectory H J K y₀ y₁ w)
    (hy₀ : ∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t)
    (hy₁ : ∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t)
    (hA : ω.hamiltonianAction H y₀ < ω.hamiltonianAction H y₁) :
    ω.IsActionIncreasingConnection H J K y₀ y₁ :=
  ⟨hy₀, hy₁, hA, w, h⟩

/-- The two ends of an action-increasing connection are different. -/
theorem IsActionIncreasingConnection.ne (h : ω.IsActionIncreasingConnection H J K y₀ y₁) :
    y₀ ≠ y₁ := fun e ↦ h.hamiltonianAction_lt.ne (by rw [e])

end IsActionIncreasingConnection

end Defs

namespace IsConnectingTrajectory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V}
  {K : Set V} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}

/-- The derivative of a connecting trajectory in a compact set `K` on which `ω` tames `J` is
bounded: no sphere bubbles off in a vector space, so its finite energy bounds its derivative. -/
theorem exists_forall_norm_fderiv_le (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    ∃ L, ∀ z, ‖fderiv ℝ u z‖ ≤ L := by
  obtain ⟨L, hL⟩ := ω.exists_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le hH hHper
    hJ hK hJt (∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)).toReal
  exact ⟨L, hL h.contDiff (fun s t ↦ h.periodic s t) h.isComplexLinearMap h.mem
    (ENNReal.ofReal_toReal h.lintegral_floerEnergyDensity_ne_top).ge⟩

/-- The actions of the loops of a connecting trajectory, in a compact set `K` on which `ω` tames
`J`, tend to the action of its negative end `x₀` when `x₀` is an orbit of `H`. -/
theorem tendsto_hamiltonianAction_atBot (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atBot
      (𝓝 (ω.hamiltonianAction H x₀)) := by
  obtain ⟨L, hL⟩ := h.exists_forall_norm_fderiv_le hH hHper hJ hK hJt
  exact ω.tendsto_hamiltonianAction_slice_of_tendstoUniformly hH.continuous (h.contDiff_nat 1)
    (fun s ↦ by simpa using h.periodic s 0) hL
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx₀)
    (by simpa using h.left_periodic 0) h.tendstoUniformly_atBot

/-- The actions of the loops of a connecting trajectory, in a compact set `K` on which `ω` tames
`J`, tend to the action of its positive end `x₁` when `x₁` is an orbit of `H`. -/
theorem tendsto_hamiltonianAction_atTop (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) :
    Tendsto (fun s ↦ ω.hamiltonianAction H (fun t ↦ u (s, t))) atTop
      (𝓝 (ω.hamiltonianAction H x₁)) := by
  obtain ⟨L, hL⟩ := h.exists_forall_norm_fderiv_le hH hHper hJ hK hJt
  exact ω.tendsto_hamiltonianAction_slice_of_tendstoUniformly hH.continuous (h.contDiff_nat 1)
    (fun s ↦ by simpa using h.periodic s 0) hL
    (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField (hH.of_le one_le_two) hx₁)
    (by simpa using h.right_periodic 0) h.tendstoUniformly_atTop

/-- The actions of the loops of a connecting trajectory between orbits `x₀` and `x₁` of `H`, in a
compact set `K` on which `ω` tames `J`, lie between those of its two ends. -/
theorem hamiltonianAction_mem_Icc (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) (s : ℝ) :
    ω.hamiltonianAction H (fun t ↦ u (s, t)) ∈
      Icc (ω.hamiltonianAction H x₀) (ω.hamiltonianAction H x₁) := by
  have hmono := ω.monotone_hamiltonianAction_of_floer (J := fun z ↦ J z.2 (u z))
    (hH.of_le one_le_two) (h.contDiff_nat 2) h.periodic (fun z _ ↦ hJt _ _ (h.mem z))
    fun z _ ↦ h.isComplexLinearMap z
  exact ⟨hmono.le_of_tendsto (h.tendsto_hamiltonianAction_atBot hH hHper hJ hK hJt hx₀) s,
    hmono.ge_of_tendsto (h.tendsto_hamiltonianAction_atTop hH hHper hJ hK hJt hx₁) s⟩

/-- **The energy of a connecting trajectory** between orbits `x₀` and `x₁` of `H`, in a compact set
`K` on which `ω` tames `J`, is the difference of the actions of its ends. -/
theorem lintegral_floerEnergyDensity_eq (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t) :
    ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
        ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) =
      ENNReal.ofReal (ω.hamiltonianAction H x₁ - ω.hamiltonianAction H x₀) := by
  obtain ⟨B, hB⟩ := h.exists_forall_norm_fderiv_le hH hHper hJ hK hJt
  exact ω.lintegral_floerEnergyDensity_eq_of_tendstoUniformly (J := fun z ↦ J z.2 (u z))
    (hH.of_le one_le_two) (h.contDiff_nat 2) (fun s ↦ by simpa using h.periodic s 0) hB
    (fun z ↦ hJt _ _ (h.mem z)) h.isComplexLinearMap hx₀ hx₁ h.tendstoUniformly_atBot
    h.tendstoUniformly_atTop

/-- **The action increases along a nonstationary connecting trajectory** between orbits `x₀` and
`x₁` of `H`, in a compact set `K` on which `ω` tames `J`: the action of `x₀` is less than that of
`x₁`. In particular `x₀ ≠ x₁`. -/
theorem hamiltonianAction_lt (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hx₀ : ∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t)
    (hx₁ : ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t)
    (hns : ∃ s t, u (s, t) ≠ u (0, t)) :
    ω.hamiltonianAction H x₀ < ω.hamiltonianAction H x₁ := by
  obtain ⟨B, hB⟩ := h.exists_forall_norm_fderiv_le hH hHper hJ hK hJt
  exact hamiltonianAction_lt_of_tendstoUniformly (J := fun z ↦ J z.2 (u z)) (hH.of_le one_le_two)
    (h.contDiff_nat 2) h.periodic hB (fun z ↦ hJt _ _ (h.mem z)) h.isComplexLinearMap hx₀ hx₁
    h.tendstoUniformly_atBot h.tendstoUniformly_atTop hns

end IsConnectingTrajectory

/-- **Finite-energy Floer cylinders are connecting trajectories.** Let the Hamiltonian `H` and the
almost complex structures `J_t(x)` be `C²` and one-periodic in `t`, with `J` tamed by `ω` on the
compact set `K`. Suppose that the suspended Hamiltonian vector field of `H` is globally Lipschitz,
so that its evolution is defined, and that all one-periodic orbits of `H` in `K` are nondegenerate.
Then a smooth solution `g` of the Floer equation on the plane, of period one in `t`, with values in
`K` and of finite energy, is a connecting trajectory between two one-periodic orbits. -/
theorem exists_isConnectingTrajectory_of_lintegral_ne_top {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} {K : Set V} {L : ℝ≥0}
    (hH : ContDiff ℝ 2 (uncurry H)) (hHper : Periodic H 1)
    (hJ : ContDiff ℝ 2 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x))
    (hL : LipschitzWith L (ω.timeDependentHamiltonianSuspension H))
    (hnd : ∀ y : ℝ → V, Periodic y 1 →
      (∀ t, HasDerivAt y (ω.hamiltonianVectorField (H t) (y t)) t) → (∀ t, y t ∈ K) →
      IsNondegenerateFixedPt 𝓘(ℝ, V) (ω.timeDependentHamiltonianFlow H hL 0 1) (y 0))
    {g : ℝ × ℝ → V}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) (hgper : ∀ s, Periodic (fun t ↦ g (s, t)) 1) (hgK : ∀ z, g z ∈ K)
    (hgfl : ∀ z, IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z.2 (g z))
      (ω.perturbedFDeriv (fun _ _ ↦ 0) (fun w ↦ H w.2) g z : ℝ × ℝ →ₗ[ℝ] V))
    (hgE : ∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1, ENNReal.ofReal
      (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g z) ≠ ⊤) :
    ∃ y₀ y₁ : ℝ → V, (∀ t, HasDerivAt y₀ (ω.hamiltonianVectorField (H t) (y₀ t)) t) ∧
      (∀ t, HasDerivAt y₁ (ω.hamiltonianVectorField (H t) (y₁ t)) t) ∧
      ω.IsConnectingTrajectory H J K y₀ y₁ g := by
  obtain ⟨C, hC⟩ := ω.exists_forall_norm_fderiv_le_of_setLIntegral_floerEnergyDensity_le
    hH hHper hJ hK hJt (∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) g z)).toReal
  replace hC := hC hg (fun s t ↦ hgper s t) hgfl hgK (ENNReal.ofReal_toReal hgE).ge
  obtain ⟨c, hc, M, hcM⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuous.continuousOn hJper hJt
  have hg1 : ContDiff ℝ 1 g := hg.of_le (by simp)
  obtain ⟨y₁, -, hy₁, hlim₁⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atTop_of_floer
    (a := 0) (J := fun z ↦ J z.2 (g z)) (hH.of_le one_le_two) hHper hg1.contDiffOn
    (fun s _ ↦ hgper s) hK (fun _ _ _ ↦ hgK _) hc (fun z _ v ↦ (hcM z.2 _ (hgK z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (hgK z) v).2) (fun z _ ↦ hgfl z)
    (ne_top_of_le_ne_top hgE (lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)))
    (fun z _ ↦ hC z) hL hnd
  obtain ⟨y₀, -, hy₀, hlim₀⟩ := ω.exists_periodic_hasDerivAt_tendstoUniformly_atBot_of_floer
    (a := 0) (J := fun z ↦ J z.2 (g z)) (hH.of_le one_le_two) hHper hg1.contDiffOn
    (fun s _ ↦ hgper s) hK (fun _ _ _ ↦ hgK _) hc (fun z _ v ↦ (hcM z.2 _ (hgK z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (hgK z) v).2) (fun z _ ↦ hgfl z)
    (ne_top_of_le_ne_top hgE (lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)))
    (fun z _ ↦ hC z) hL hnd
  exact ⟨y₀, y₁, hy₀, hy₁, hg, hgper, hgK, hgfl, hgE, hlim₀, hlim₁⟩

/-- **The ends of a connecting trajectory are orbits.** Let `H` be a `C¹` Hamiltonian and `J_t(x)` a
continuous family of almost complex structures, both of period one in `t`, with `J` tamed by `ω` on
the compact set `K`. Then the ends of a connecting trajectory in `K` are one-periodic orbits of `H`.
Neither the nondegeneracy of the orbits nor a Lipschitz bound is assumed. -/
theorem IsConnectingTrajectory.hasDerivAt_ends {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] {ω : SymplecticForm V} {H : ℝ → V → ℝ}
    {J : ℝ → V → AlmostComplexStructure V} {K : Set V} {x₀ x₁ : ℝ → V} {u : ℝ × ℝ → V}
    (h : ω.IsConnectingTrajectory H J K x₀ x₁ u)
    (hH : ContDiff ℝ 1 (uncurry H)) (hHper : Periodic H 1)
    (hJ : Continuous (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (hJper : Periodic J 1) (hK : IsCompact K) (hJt : ∀ t, ∀ x ∈ K, ω.Tames (J t x)) :
    (∀ t, HasDerivAt x₀ (ω.hamiltonianVectorField (H t) (x₀ t)) t) ∧
      ∀ t, HasDerivAt x₁ (ω.hamiltonianVectorField (H t) (x₁ t)) t := by
  have hE {S : Set ℝ} : ∫⁻ z in S ×ˢ Icc 0 1,
      ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z) ≤
        ENNReal.ofReal (∫⁻ z in (univ : Set ℝ) ×ˢ Icc 0 1,
          ENNReal.ofReal (ω.floerEnergyDensity (fun _ _ ↦ 0) (fun w ↦ H w.2) u z)).toReal := by
    rw [ENNReal.ofReal_toReal h.lintegral_floerEnergyDensity_ne_top]
    exact lintegral_mono_set (prod_mono (subset_univ _) subset_rfl)
  -- The part `s > 0` of the trajectory is a half-cylinder asymptotic to `x₁`.
  have hc : ω.IsFloerHalfCylinder H J K _ 0 x₁ u :=
    ⟨⟨h.contDiff.contDiffOn, fun s _ ↦ h.periodic s, fun _ _ _ ↦ h.mem _,
      fun z _ ↦ h.isComplexLinearMap z, hE⟩, h.tendstoUniformly_atTop⟩
  -- Along a sequence tending to `-∞`, the loops converge to an orbit, which is the end `x₀`.
  obtain ⟨c, hc', M, hcM⟩ :=
    exists_pos_forall_mul_norm_sq_le_and_norm_le hK hJ.continuousOn hJper hJt
  obtain ⟨y₀, -, hy₀, φ₀, -, hφ₀, hlim₀⟩ :=
    ω.exists_periodic_hasDerivAt_tendstoUniformly_of_floer_Iio
    (a := 0) (J := fun z ↦ J z.2 (u z)) hH hHper (h.contDiff_nat 1).contDiffOn
    (fun s _ ↦ h.periodic s) hK (fun _ _ _ ↦ h.mem _) hc' (fun z _ v ↦ (hcM z.2 _ (h.mem z) v).1)
    (fun z _ v ↦ (hcM z.2 _ (h.mem z) v).2) (fun z _ ↦ h.isComplexLinearMap z)
    (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hE)
  obtain rfl : x₀ = y₀ := funext fun t ↦ tendsto_nhds_unique
    ((h.tendstoUniformly_atBot.tendsto_at t).comp hφ₀) (hlim₀.tendsto_at t)
  exact ⟨hy₀, hc.end_hasDerivAt hH hHper hJ hK hJt hJper⟩

end TauCeti.SymplecticForm

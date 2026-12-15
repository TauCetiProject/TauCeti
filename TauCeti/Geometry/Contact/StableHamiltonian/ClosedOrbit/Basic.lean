/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Geometry.Contact.StableHamiltonian.Flow
public import TauCeti.Geometry.Manifold.Flow.ClosedOrbit
import TauCeti.Dynamics.Flow.PeriodBound
import TauCeti.Geometry.Manifold.Flow.NondegenerateOrbit

/-!
# Closed orbits of the characteristic flow of a stable Hamiltonian structure

Let `(α, ω)` be a stable Hamiltonian structure on a boundaryless smooth manifold `M`
(`TauCeti.SmoothForm.IsStableHamiltonian`), with characteristic vector field `R`
(`TauCeti.SmoothForm.characteristicVectorField`), hyperplane field `ξ = ker α` and complete
characteristic flow `IsStableHamiltonian.characteristicFlow`. The closed orbits of `R` are the
asymptotic limits of the holomorphic curves in the cylinder `ℝ × M` of the compactness theorem of
Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, which assumes them nondegenerate (or Morse–Bott). This
file develops their periodic trajectories and nondegeneracy, culminating in finiteness below any
action bound. For a contact form `α` and `ω = dα` this is the theory of closed Reeb orbits; the
closed-`α` (Levi-flat) case is the one used by cylindrical Heegaard Floer homology.

Because the characteristic flow is a `Flow ℝ M` without rest points
(`IsStableHamiltonian.exists_characteristicFlow_ne`), periodic trajectories, unparametrized closed
orbits, primitive orbits, covering multiplicities, circle parametrizations and asymptotic markers
are inherited directly from `TauCeti.Dynamics.Flow.ClosedOrbit`.

* **Action equals period** (`IsStableHamiltonian.pathIntegral_periodicTrajectory`): since
  `α(R) = 1`, the action `∫_0^T γ^* α` of a periodic trajectory `γ` of period `T` is `T`.
* **Linearized return map of a periodic trajectory**
  (`IsStableHamiltonian.periodicLinearizedReturn`): the linearized return map
  `IsStableHamiltonian.linearizedReturn` on `ξ` at the period of a periodic trajectory. Its
  characteristic polynomial and eigenvalues only depend on the unparametrized closed orbit
  (`IsStableHamiltonian.charpoly_periodicLinearizedReturn_eq_of_mk_eq`,
  `IsStableHamiltonian.hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq`), and the return map of
  the `k`-fold iterate has the characteristic polynomial of the `k`-th power
  (`IsStableHamiltonian.charpoly_periodicLinearizedReturn_iterate`).
* **Nondegeneracy** (`IsStableHamiltonian.IsNondegenerateOrbit`): a closed orbit is nondegenerate
  when `1` is not an eigenvalue of the linearized return map of its representatives on `ξ`
  (`IsStableHamiltonian.isNondegenerateOrbit_mk_iff`), equivalently when some transverse local
  section has a return derivative without eigenvalue `1`
  (`IsStableHamiltonian.isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative`).
  The `k`-fold iterate is nondegenerate iff `1` is not an eigenvalue of the `k`-th power
  (`IsStableHamiltonian.isNondegenerateOrbit_iterate_mk_iff`); so an orbit with a nondegenerate
  iterate is nondegenerate (`IsStableHamiltonian.isNondegenerateOrbit_of_iterate`), and the double
  cover of an orbit whose return map has eigenvalue `-1` is degenerate
  (`IsStableHamiltonian.not_isNondegenerateOrbit_iterate_two_of_hasEigenvalue_neg_one`).
* **Finiteness below an action bound**
  (`IsStableHamiltonian.finite_closedOrbit_inter_nonempty_and_period_le`,
  `IsStableHamiltonian.finite_closedOrbit_period_le`,
  `IsStableHamiltonian.finite_setOf_closedOrbit_isPrimitive_and_period_le`): if every closed orbit
  meeting a compact set `K` of period (equivalently, action) at most `A` is nondegenerate, there
  are only finitely many of them, multiply covered ones included; on a compact manifold this holds
  with `K` the whole manifold.

The parity of a closed orbit, the sign of `det (1 - A)` for its linearized return map `A`, and
the even-cover criterion are in `TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Parity`.
The contact form `dt` on a circle, with `ω = d(dt) = 0`, is a stable Hamiltonian structure all of
whose closed orbits are nondegenerate (`AddCircle.isNondegenerateOrbit_timeForm`, in
`TauCeti.Geometry.Contact.ClosedOrbit.Basic`).

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, and E. Zehnder,
  *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 799–888,
  arXiv:math/0308183, §§2.1 and 2.3.
* K. Cieliebak, K. Mohnke, *Compactness for punctured holomorphic curves*, J. Symplectic Geom. 3
  (2005), 589–654, §2.
-/

public section

noncomputable section

open Function Manifold Module Set Filter
open scoped Manifold Topology

namespace TauCeti.SmoothForm.IsStableHamiltonian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}
  (h : α.IsStableHamiltonian ω) (hc : IsCompleteVectorField (α.characteristicVectorField ω))

/-! ### Periodic trajectories -/

section PeriodicTrajectories

/-- The periodic trajectory of the characteristic flow with base point `x` and a positive return
time `T` with `h.characteristicFlow hc T x = x`. It is not stationary because `R` vanishes
nowhere. -/
def characteristicTrajectory (x : M) {T : ℝ} (hT : 0 < T)
    (hfix : h.characteristicFlow hc T x = x) :
    Flow.PeriodicTrajectory (h.characteristicFlow hc) where
  point := x
  period := T
  period_pos := hT
  apply_period := hfix
  exists_apply_ne := h.exists_characteristicFlow_ne hc x

@[simp]
theorem point_characteristicTrajectory (x : M) {T : ℝ} (hT : 0 < T)
    (hfix : h.characteristicFlow hc T x = x) :
    (h.characteristicTrajectory hc x hT hfix).point = x :=
  (rfl)

@[simp]
theorem period_characteristicTrajectory (x : M) {T : ℝ} (hT : 0 < T)
    (hfix : h.characteristicFlow hc T x = x) :
    (h.characteristicTrajectory hc x hT hfix).period = T :=
  (rfl)

/-- A periodic trajectory of the characteristic flow returns to its base point under the local
flow of the characteristic vector field at its period. -/
theorem flowOf_period_point (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    flowOf (α.characteristicVectorField ω) γ.period γ.point = γ.point := by
  rw [← h.characteristicFlow_apply hc]
  exact γ.apply_period

/-- The periodic trajectory of the characteristic flow traced by a periodic integral curve `γ`
of the characteristic vector field, based at `γ 0`. -/
def characteristicTrajectoryOfIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω)) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    Flow.PeriodicTrajectory (h.characteristicFlow hc) :=
  h.characteristicTrajectory hc (γ 0) hT (by
    rw [h.characteristicFlow_eq_of_isMIntegralCurve hc hγ T]
    simpa using hper 0)

@[simp]
theorem point_characteristicTrajectoryOfIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω)) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    (h.characteristicTrajectoryOfIntegralCurve hc hγ hT hper).point = γ 0 :=
  (rfl)

@[simp]
theorem period_characteristicTrajectoryOfIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω)) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    (h.characteristicTrajectoryOfIntegralCurve hc hγ hT hper).period = T :=
  (rfl)

/-- The circle parametrization of `characteristicTrajectoryOfIntegralCurve` is the integral
curve. (`Flow.PeriodicTrajectory.circleMap_coe` already simplifies the left-hand side.) -/
theorem circleMap_characteristicTrajectoryOfIntegralCurve_coe {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ (α.characteristicVectorField ω)) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (t : ℝ) :
    (h.characteristicTrajectoryOfIntegralCurve hc hγ hT hper).circleMap t = γ t := by
  rw [Flow.PeriodicTrajectory.circleMap_coe, point_characteristicTrajectoryOfIntegralCurve,
    h.characteristicFlow_eq_of_isMIntegralCurve hc hγ t]

/-- The circle parametrization `AddCircle c.period → M` of a periodic trajectory of the
characteristic flow is smooth. -/
theorem contMDiff_circleMap (c : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    ContMDiff 𝓘(ℝ) I (⊤ : ℕ∞) c.circleMap := by
  revert c
  rw [h.characteristicFlow_def hc]
  exact contMDiff_circleMap_globalFlow hc le_top h.contMDiff_characteristicVectorField

/-- The circle parametrization `AddCircle c.period → M` of a periodic trajectory of the
characteristic flow has velocity `R` at every point. -/
theorem hasMFDerivAt_circleMap (c : Flow.PeriodicTrajectory (h.characteristicFlow hc))
    (θ : AddCircle c.period) :
    HasMFDerivAt 𝓘(ℝ) I c.circleMap θ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (α.characteristicVectorField ω (c.circleMap θ))) := by
  revert c θ
  rw [h.characteristicFlow_def hc]
  exact hasMFDerivAt_circleMap_globalFlow _ hc

/-- **The action of a periodic trajectory is its period.** -/
theorem pathIntegral_periodicTrajectory (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    pathIntegral α.val (fun t ↦ h.characteristicFlow hc t γ.point) 0 γ.period = γ.period :=
  h.pathIntegral_zero_of_isMIntegralCurve (h.isMIntegralCurve_characteristicFlow hc γ.point)
    γ.period

end PeriodicTrajectories

/-! ### The linearized return map of a periodic trajectory -/

section ReturnMap

/-- The linearized return map of a periodic trajectory `γ` of the characteristic flow, acting on
the hyperplane `ξ_(γ.point)`: the linearized return map `IsStableHamiltonian.linearizedReturn` at
the period of `γ`. -/
def periodicLinearizedReturn (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    Module.End ℝ (α.kerDistribution γ.point) :=
  h.linearizedReturn (hc.mem_flowDomain γ.period γ.point) (h.flowOf_period_point hc γ)

/-- `periodicLinearizedReturn` is `linearizedReturn` at the period and base point of the
trajectory. -/
theorem periodicLinearizedReturn_def (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.periodicLinearizedReturn hc γ =
      h.linearizedReturn (hc.mem_flowDomain γ.period γ.point) (h.flowOf_period_point hc γ) :=
  (rfl)

/-- Evaluating `periodicLinearizedReturn` is applying the differential of the time-period map of
the flow. -/
@[simp]
theorem coe_periodicLinearizedReturn_apply
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (v : α.kerDistribution γ.point) :
    (h.periodicLinearizedReturn hc γ v : TangentSpace I γ.point) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) γ.period) γ.point v := by
  rw [periodicLinearizedReturn_def, coe_linearizedReturn_apply]

/-- The linearized return map of the `k`-fold iterate `γ.iterate k` has the characteristic
polynomial of the `k`-th power of that of `γ`. -/
theorem charpoly_periodicLinearizedReturn_iterate
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) :
    (h.periodicLinearizedReturn hc (γ.iterate k)).charpoly =
      (h.periodicLinearizedReturn hc γ ^ (k : ℕ)).charpoly := by
  have hpt : flowOf (α.characteristicVectorField ω) 0 (γ.iterate k).point = γ.point :=
    (flowOf_zero _ _).trans (γ.point_iterate k)
  have hper : (γ.iterate k).period = (k : ℕ) * γ.period := γ.period_iterate k
  have hp₂ : flowOf (α.characteristicVectorField ω) (γ.iterate k).period γ.point = γ.point := by
    rw [← γ.point_iterate k]
    exact h.flowOf_period_point hc (γ.iterate k)
  have hk₂ : flowOf (α.characteristicVectorField ω) ((k : ℕ) * γ.period) γ.point = γ.point :=
    hper ▸ hp₂
  simp_rw [periodicLinearizedReturn_def]
  refine (h.charpoly_linearizedReturn_eq_of_flowOf (hc.mem_flowDomain 0 _) hpt _ _
    (hc.mem_flowDomain _ γ.point) hp₂).trans ?_
  refine congrArg LinearMap.charpoly ?_
  refine (h.linearizedReturn_congr_time _ hp₂ (hc.mem_flowDomain _ γ.point) hk₂ hper).trans ?_
  exact h.linearizedReturn_natCast_mul (hc.mem_flowDomain γ.period γ.point)
    (h.flowOf_period_point hc γ) (k : ℕ) _ hk₂

/-- The eigenvalues of the linearized return map of the `k`-fold iterate `γ.iterate k` are those
of the `k`-th power of the linearized return map of `γ`. -/
theorem hasEigenvalue_periodicLinearizedReturn_iterate_iff
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) (μ : ℝ) :
    (h.periodicLinearizedReturn hc (γ.iterate k)).HasEigenvalue μ ↔
      (h.periodicLinearizedReturn hc γ ^ (k : ℕ)).HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    h.charpoly_periodicLinearizedReturn_iterate hc γ k]

/-- Two periodic trajectories representing the same unparametrized closed orbit have linearized
return maps with the same characteristic polynomial. -/
theorem charpoly_periodicLinearizedReturn_eq_of_mk_eq
    {γ₁ γ₂ : Flow.PeriodicTrajectory (h.characteristicFlow hc)}
    (hγ : Flow.ClosedOrbit.mk γ₁ = Flow.ClosedOrbit.mk γ₂) :
    (h.periodicLinearizedReturn hc γ₁).charpoly =
      (h.periodicLinearizedReturn hc γ₂).charpoly := by
  obtain ⟨s, hs⟩ := Flow.ClosedOrbit.mk_eq_mk_iff.1 hγ
  have hpt : flowOf (α.characteristicVectorField ω) s γ₂.point = γ₁.point := by
    rw [← h.characteristicFlow_apply hc]
    simpa using congrArg Flow.PeriodicTrajectory.point hs
  have hper : γ₂.period = γ₁.period := by
    simpa using congrArg Flow.PeriodicTrajectory.period hs
  have h₁ : flowOf (α.characteristicVectorField ω) γ₂.period γ₁.point = γ₁.point := by
    rw [hper]
    exact h.flowOf_period_point hc γ₁
  simp_rw [periodicLinearizedReturn_def]
  refine (congrArg LinearMap.charpoly
    (h.linearizedReturn_congr_time _ _ (hc.mem_flowDomain γ₂.period γ₁.point) h₁
      hper.symm)).trans ?_
  exact (h.charpoly_linearizedReturn_eq_of_flowOf (hc.mem_flowDomain s γ₂.point) hpt _ _
    (hc.mem_flowDomain γ₂.period γ₁.point) h₁).symm

/-- Two periodic trajectories representing the same unparametrized closed orbit have linearized
return maps with the same eigenvalues. -/
theorem hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq
    {γ₁ γ₂ : Flow.PeriodicTrajectory (h.characteristicFlow hc)}
    (hγ : Flow.ClosedOrbit.mk γ₁ = Flow.ClosedOrbit.mk γ₂) (μ : ℝ) :
    (h.periodicLinearizedReturn hc γ₁).HasEigenvalue μ ↔
      (h.periodicLinearizedReturn hc γ₂).HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    h.charpoly_periodicLinearizedReturn_eq_of_mk_eq hc hγ]

end ReturnMap

/-! ### Nondegenerate closed orbits -/

section Nondegenerate

/-- An unparametrized closed orbit of the characteristic flow is **nondegenerate** when `1` is not
an eigenvalue of the linearized return map of its representatives on `ξ = ker α`. -/
def IsNondegenerateOrbit (γ : Flow.ClosedOrbit (h.characteristicFlow hc)) : Prop :=
  ∀ δ : Flow.PeriodicTrajectory (h.characteristicFlow hc), Flow.ClosedOrbit.mk δ = γ →
    ¬(h.periodicLinearizedReturn hc δ).HasEigenvalue 1

/-- The closed orbit of `γ` is nondegenerate iff `1` is not an eigenvalue of the linearized return
map of `γ`. -/
@[simp]
theorem isNondegenerateOrbit_mk_iff (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk γ) ↔
      ¬(h.periodicLinearizedReturn hc γ).HasEigenvalue 1 :=
  ⟨fun hnd ↦ hnd γ rfl, fun hnd _ hδ ↦
    mt (h.hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq hc hδ 1).1 hnd⟩

/-- The closed orbit of a periodic trajectory `δ` is nondegenerate iff some transverse local
section at its base point has a return derivative without eigenvalue `1` for the branch at the
period of `δ`, including when `δ` is multiply covered. -/
theorem isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative
    (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk δ) ↔
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g δ.point ∧
        mvfderiv I g δ.point (α.characteristicVectorField ω δ.point) ≠ 0 ∧
        ¬(returnDerivative (α.characteristicVectorField ω) g δ.period δ.point).HasEigenvalue 1 := by
  rw [isNondegenerateOrbit_mk_iff, periodicLinearizedReturn_def,
    not_hasEigenvalue_one_linearizedReturn_iff_exists_not_hasEigenvalue_returnDerivative]

/-- **Nondegeneracy of an iterate.** The `k`-fold iterate of the closed orbit of `γ` is
nondegenerate iff `1` is not an eigenvalue of the `k`-th power of the linearized return map of
`γ`. -/
theorem isNondegenerateOrbit_iterate_mk_iff
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) :
    h.IsNondegenerateOrbit hc ((Flow.ClosedOrbit.mk γ).iterate k) ↔
      ¬(h.periodicLinearizedReturn hc γ ^ (k : ℕ)).HasEigenvalue 1 := by
  rw [Flow.ClosedOrbit.iterate_mk, isNondegenerateOrbit_mk_iff,
    hasEigenvalue_periodicLinearizedReturn_iterate_iff]

/-- **Double covers at eigenvalue `-1` are degenerate.** If `-1` is an eigenvalue of the
linearized return map of `γ`, the double cover of its closed orbit is degenerate, even when the
orbit itself is nondegenerate. -/
theorem not_isNondegenerateOrbit_iterate_two_of_hasEigenvalue_neg_one
    {γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)}
    (hneg : (h.periodicLinearizedReturn hc γ).HasEigenvalue (-1)) :
    ¬h.IsNondegenerateOrbit hc ((Flow.ClosedOrbit.mk γ).iterate 2) := by
  rw [isNondegenerateOrbit_iterate_mk_iff, not_not]
  simpa using hneg.pow 2

/-- A closed orbit with a nondegenerate iterate is nondegenerate. -/
theorem isNondegenerateOrbit_of_iterate {γ : Flow.ClosedOrbit (h.characteristicFlow hc)}
    {k : ℕ+} (hk : h.IsNondegenerateOrbit hc (γ.iterate k)) :
    h.IsNondegenerateOrbit hc γ := by
  induction γ using Flow.ClosedOrbit.ind with
  | h c =>
    rw [isNondegenerateOrbit_iterate_mk_iff] at hk
    exact (h.isNondegenerateOrbit_mk_iff hc c).2 fun h1 ↦ hk (by simpa using h1.pow (k : ℕ))

end Nondegenerate

/-! ### Finiteness below an action bound -/

section Finite

/-- **Finiteness of nondegenerate closed orbits meeting a compact set below an action bound.**
If every closed orbit of the characteristic flow meeting a compact set `K` of period
(equivalently, action) at most `A` is nondegenerate, then there are only finitely many closed
orbits meeting `K` of period at most `A`, multiply covered ones included. -/
theorem finite_closedOrbit_inter_nonempty_and_period_le {K : Set M} (hK : IsCompact K) (A : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (h.characteristicFlow hc),
      (γ.support ∩ K).Nonempty → γ.period ≤ A → h.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (h.characteristicFlow hc) |
      (γ.support ∩ K).Nonempty ∧ γ.period ≤ A}.Finite := by
  have hv := h.contMDiff_characteristicVectorField.of_le (m := 1) (by simp)
  -- Periods of closed orbits through `K` are bounded below by some `ε > 0`.
  obtain ⟨ε, hε, hlow⟩ :=
    (h.characteristicFlow hc).exists_pos_eventually_period_le_of_isCompact hK
      fun x _ ↦ h.exists_characteristicFlow_ne hc x
  set S : Set (ℝ × M) := Icc ε A ×ˢ K
  have hS : IsCompact S := isCompact_Icc.prod hK
  have hSD : S ⊆ flowDomain (α.characteristicVectorField ω) := fun x _ ↦
    hc.mem_flowDomain x.1 x.2
  -- Every return `(t, z) ∈ S` is nondegenerate in the transverse-section sense.
  have hSnd : ∀ x ∈ S, flowOf (α.characteristicVectorField ω) x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
        mvfderiv I g x.2 (α.characteristicVectorField ω x.2) ≠ 0 ∧
        ¬(returnDerivative (α.characteristicVectorField ω) g x.1 x.2).HasEigenvalue 1 := by
    rintro ⟨t, z⟩ ⟨⟨htε, htA⟩, hzK⟩ htz
    let δ := h.characteristicTrajectory hc z (hε.trans_le htε)
      (by rwa [h.characteristicFlow_apply])
    have hmeet : ((Flow.ClosedOrbit.mk δ).support ∩ K).Nonempty :=
      ⟨z, by simpa only [δ, point_characteristicTrajectory] using
        Flow.ClosedOrbit.point_mem_support δ, hzK⟩
    have hδ := hnd (Flow.ClosedOrbit.mk δ) hmeet
      (by simpa only [Flow.ClosedOrbit.period_mk, δ, period_characteristicTrajectory] using htA)
    have hsection :=
      (h.isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative hc δ).mp hδ
    rwa [point_characteristicTrajectory, period_characteristicTrajectory] at hsection
  -- Finitely many returns in `S` represent all closed orbits meeting `K` of period at most `A`.
  obtain ⟨F, -, hF⟩ := exists_finset_forall_fst_eq_and_exists_flowOf_eq_snd hv hS hSD hSnd
  refine Flow.ClosedOrbit.finite_of_exists_finset (F := F) ?_
  rintro γ ⟨⟨p, hpγ, hpK⟩, hγA⟩
  induction γ using Flow.ClosedOrbit.ind with | h γ => ?_
  rw [Flow.ClosedOrbit.period_mk] at hγA ⊢
  rw [Flow.ClosedOrbit.support_mk] at hpγ
  obtain ⟨r, rfl⟩ := (Flow.mem_orbit_iff _).1 hpγ
  let γ' : Flow.PeriodicTrajectory (h.characteristicFlow hc) := r +ᵥ γ
  have hpoint : γ'.point = h.characteristicFlow hc r γ.point := γ.point_vadd r
  have hperiod : γ'.period = γ.period := γ.period_vadd r
  have hpK' : γ'.point ∈ K := by rwa [hpoint]
  have hεγ : ε ≤ γ.period := by
    simpa only [hperiod] using
      hlow.self_of_nhdsSet γ'.point hpK' γ'.period γ'.period_pos γ'.apply_period
  have hper : flowOf (α.characteristicVectorField ω) γ.period γ'.point = γ'.point := by
    rw [← hperiod]
    exact h.flowOf_period_point hc γ'
  obtain ⟨y, hyF, hy1, s, -, hsy⟩ :=
    hF (γ.period, γ'.point) ⟨⟨hεγ, hγA⟩, hpK'⟩ hper
  refine ⟨y, hyF, hy1, ?_⟩
  rw [← Flow.ClosedOrbit.mk_vadd r γ, Flow.ClosedOrbit.support_mk, Flow.mem_orbit_iff]
  refine ⟨-s, ?_⟩
  have hsy' : h.characteristicFlow hc s y.2 = γ'.point := by rwa [h.characteristicFlow_apply]
  rw [← hsy', ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- **Finiteness of nondegenerate closed orbits below an action bound.** On a compact manifold,
if every closed orbit of the characteristic flow of period (equivalently, action) at most `A` is
nondegenerate, there are only finitely many closed orbits of period at most `A`, multiply covered
ones included. -/
theorem finite_closedOrbit_period_le [CompactSpace M] (A : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (h.characteristicFlow hc), γ.period ≤ A →
      h.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (h.characteristicFlow hc) | γ.period ≤ A}.Finite := by
  refine (h.finite_closedOrbit_inter_nonempty_and_period_le hc isCompact_univ A
    fun γ _ ↦ hnd γ).subset fun γ hγ ↦ ⟨?_, hγ⟩
  induction γ using Flow.ClosedOrbit.ind with | h γ => ?_
  exact ⟨γ.point, Flow.ClosedOrbit.point_mem_support γ, mem_univ _⟩

/-- **Finiteness of primitive closed orbits below an action bound.** On a compact manifold, if
every closed orbit of the characteristic flow (multiply covered ones included) of period at most
`A` is nondegenerate, there are only finitely many primitive closed orbits of period at most
`A`. -/
theorem finite_setOf_closedOrbit_isPrimitive_and_period_le [CompactSpace M] (A : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (h.characteristicFlow hc), γ.period ≤ A →
      h.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (h.characteristicFlow hc) | γ.IsPrimitive ∧ γ.period ≤ A}.Finite :=
  (h.finite_closedOrbit_period_le hc A hnd).subset fun _ hγ ↦ hγ.2

end Finite

end TauCeti.SmoothForm.IsStableHamiltonian

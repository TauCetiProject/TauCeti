/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Geometry.Contact.StableHamiltonian.Flow
import TauCeti.Dynamics.Flow.PeriodBound
import TauCeti.Geometry.Manifold.Flow.NondegenerateOrbit

/-!
# Closed orbits of a stable Hamiltonian structure and their nondegeneracy

Let `(α, ω)` be a stable Hamiltonian structure on a finite-dimensional boundaryless manifold `M`
(`TauCeti.SmoothForm.IsStableHamiltonian`) whose characteristic vector field `R` is complete, as it
is on a compact manifold
(`TauCeti.SmoothForm.IsStableHamiltonian.isCompleteVectorField_characteristicVectorField`). The
closed orbits of its characteristic flow `φ`
(`TauCeti.SmoothForm.IsStableHamiltonian.characteristicFlow`) are the asymptotic limits of the
finite-energy holomorphic curves in the symplectization-type ends `ℝ × M` of the cylindrical
compactness theorem of Bourgeois–Eliashberg–Hofer–Wysocki–Zehnder, and that theorem assumes them
nondegenerate (or Morse–Bott). This file defines the nondegeneracy of a closed orbit and proves
the finiteness of nondegenerate closed orbits below an action bound. It covers the contact case
`ω = dα`, whose closed orbits are the closed Reeb orbits, the closed-`α` (Levi-flat) case, and every
other stable Hamiltonian structure.

Because `φ` is a `Flow ℝ M` without rest points, periodic trajectories, unparametrized closed
orbits, primitive orbits and covering multiplicities are those of
`TauCeti.Dynamics.Flow.ClosedOrbit`.

* **Action equals period** (`IsStableHamiltonian.pathIntegral_periodicTrajectory`): since
  `α(R) = 1`, the action `∫_0^T γ^* α` of a periodic trajectory `γ` of period `T` is `T`.
* **Linearized return map of a periodic trajectory**
  (`IsStableHamiltonian.periodicLinearizedReturn`): the linearized return map on `ξ = ker α` at the
  base point and period of the trajectory. Its characteristic polynomial and eigenvalues depend
  only on the unparametrized closed orbit
  (`IsStableHamiltonian.charpoly_periodicLinearizedReturn_eq_of_mk_eq`), and those of the
  `k`-fold iterate are those of the `k`-th power
  (`IsStableHamiltonian.charpoly_periodicLinearizedReturn_iterate`).
* **Nondegeneracy** (`IsStableHamiltonian.IsNondegenerateOrbit`): a closed orbit is nondegenerate
  when `1` is not an eigenvalue of its linearized return map on `ξ`
  (`IsStableHamiltonian.isNondegenerateOrbit_mk_iff`), equivalently when some transverse local
  section has a return derivative without eigenvalue `1`
  (`IsStableHamiltonian.isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative`).
  The `k`-fold iterate is nondegenerate iff `1` is not an eigenvalue of the `k`-th power
  (`IsStableHamiltonian.isNondegenerateOrbit_iterate_mk_iff`); so an eigenvalue `-1` makes the
  double cover degenerate
  (`IsStableHamiltonian.not_isNondegenerateOrbit_iterate_two_of_hasEigenvalue_neg_one`), and a
  closed orbit with a nondegenerate iterate is nondegenerate
  (`IsStableHamiltonian.isNondegenerateOrbit_of_iterate`).
* **Finiteness below an action bound**
  (`IsStableHamiltonian.finite_closedOrbit_inter_nonempty_and_period_le`,
  `IsStableHamiltonian.finite_closedOrbit_period_le`,
  `IsStableHamiltonian.finite_setOf_closedOrbit_isPrimitive_and_period_le`): if every closed orbit
  of period (equivalently, action) at most `A` meeting a compact set `K` is nondegenerate, there
  are only finitely many of them, multiply covered ones included; on a compact manifold the same
  holds globally.

For a contact form `α` the complete Reeb flow `TauCeti.SmoothForm.IsContactForm.reebFlow` is by
definition the characteristic flow of `(α, dα)`, so the closed Reeb orbits of
`TauCeti.Geometry.Contact.ClosedOrbit.Basic` are the closed orbits here in the case `ω = dα`, and
their nondegeneracy and finiteness API is derived from the one here.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, and E. Zehnder,
  *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 799–888,
  arXiv:math/0308183, §2.1 and §2.3.
* K. Cieliebak and K. Mohnke, *Compactness for punctured holomorphic curves*, J. Symplectic
  Geom. 3 (2005), 589–654, §2.
-/

public section

noncomputable section

open Function Manifold Module Set Filter
open scoped Manifold Topology

namespace TauCeti.SmoothForm

namespace IsStableHamiltonian

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I (⊤ : ℕ∞) M]
  {α : SmoothForm I M ℝ 1} {ω : SmoothForm I M ℝ 2}

variable (h : α.IsStableHamiltonian ω) (hc : IsCompleteVectorField (α.characteristicVectorField ω))

/-! ### Periodic trajectories -/

/-- The periodic trajectory of the characteristic flow with base point `x` and a positive return
time `T` with `φ_T(x) = x`. It is not stationary, since `R` vanishes nowhere. -/
def characteristicTrajectory (x : M) {T : ℝ} (hT : 0 < T)
    (hfix : h.characteristicFlow hc T x = x) : Flow.PeriodicTrajectory (h.characteristicFlow hc)
    where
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

/-- A periodic trajectory returns to its base point under the maximal flow at its period. -/
theorem flowOf_period_point (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    flowOf (α.characteristicVectorField ω) γ.period γ.point = γ.point := by
  rw [← h.characteristicFlow_apply hc]
  exact γ.apply_period

/-- **The action of a periodic trajectory is its period.** -/
theorem pathIntegral_periodicTrajectory (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    pathIntegral α.val (fun t ↦ h.characteristicFlow hc t γ.point) 0 γ.period = γ.period :=
  h.pathIntegral_zero_of_isMIntegralCurve (h.isMIntegralCurve_characteristicFlow hc γ.point)
    γ.period

/-! ### The linearized return map of a periodic trajectory -/

/-- The linearized return map of a periodic trajectory `γ` of the characteristic flow, acting on
the hyperplane `ξ_(γ.point) = ker α` at its base point. -/
def periodicLinearizedReturn (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    Module.End ℝ (α.kerDistribution γ.point) :=
  h.linearizedReturn (hc.mem_flowDomain γ.period γ.point) (h.flowOf_period_point hc γ)

/-- `periodicLinearizedReturn` is `linearizedReturn` at the period and base point of the
trajectory. -/
theorem periodicLinearizedReturn_def (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.periodicLinearizedReturn hc γ =
      h.linearizedReturn (hc.mem_flowDomain γ.period γ.point) (h.flowOf_period_point hc γ) :=
  (rfl)

/-- Evaluating `periodicLinearizedReturn` is applying the differential of the time-period map. -/
@[simp]
theorem coe_periodicLinearizedReturn_apply
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (v : α.kerDistribution γ.point) :
    (h.periodicLinearizedReturn hc γ v : TangentSpace I γ.point) =
      mfderiv I I (flowOf (α.characteristicVectorField ω) γ.period) γ.point v := by
  rw [h.periodicLinearizedReturn_def, h.coe_linearizedReturn_apply]

/-- The linearized return map of the `k`-fold iterate `γ.iterate k` has the same characteristic
polynomial as the `k`-th power of that of `γ`. -/
theorem charpoly_periodicLinearizedReturn_iterate
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) :
    (h.periodicLinearizedReturn hc (γ.iterate k)).charpoly =
      (h.periodicLinearizedReturn hc γ ^ (k : ℕ)).charpoly := by
  have hpt : flowOf (α.characteristicVectorField ω) 0 (γ.iterate k).point = γ.point :=
    (flowOf_zero _ _).trans (γ.point_iterate k)
  have hper : (γ.iterate k).period = (k : ℕ) * γ.period := γ.period_iterate k
  have hp₂ : flowOf (α.characteristicVectorField ω) (γ.iterate k).period γ.point = γ.point := by
    simpa only [γ.point_iterate k] using h.flowOf_period_point hc (γ.iterate k)
  have hk₂ : flowOf (α.characteristicVectorField ω) ((k : ℕ) * γ.period) γ.point = γ.point :=
    hper ▸ hp₂
  simp_rw [h.periodicLinearizedReturn_def]
  refine (h.charpoly_linearizedReturn_eq_of_flowOf (hc.mem_flowDomain 0 _) hpt _ _
    (hc.mem_flowDomain _ γ.point) hp₂).trans ?_
  refine congrArg LinearMap.charpoly ?_
  refine (h.linearizedReturn_congr_time _ hp₂ (hc.mem_flowDomain _ γ.point) hk₂ hper).trans ?_
  exact h.linearizedReturn_natCast_mul (hc.mem_flowDomain γ.period γ.point)
    (h.flowOf_period_point hc γ) (k : ℕ) _ hk₂

/-- The eigenvalues of `periodicLinearizedReturn` on `γ.iterate k` are those of the `k`-th power
of `periodicLinearizedReturn` on `γ`. -/
theorem hasEigenvalue_periodicLinearizedReturn_iterate_iff
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) (μ : ℝ) :
    (h.periodicLinearizedReturn hc (γ.iterate k)).HasEigenvalue μ ↔
      (h.periodicLinearizedReturn hc γ ^ (k : ℕ)).HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    h.charpoly_periodicLinearizedReturn_iterate hc γ k]

/-- Two periodic trajectories representing the same unparametrized `ClosedOrbit` have linearized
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
  have h₁ : flowOf (α.characteristicVectorField ω) γ₂.period γ₁.point = γ₁.point :=
    hper ▸ h.flowOf_period_point hc γ₁
  simp_rw [h.periodicLinearizedReturn_def]
  refine (congrArg LinearMap.charpoly
    (h.linearizedReturn_congr_time _ _ (hc.mem_flowDomain γ₂.period γ₁.point) h₁
      hper.symm)).trans ?_
  exact (h.charpoly_linearizedReturn_eq_of_flowOf (hc.mem_flowDomain s γ₂.point) hpt _ _
    (hc.mem_flowDomain γ₂.period γ₁.point) h₁).symm

/-- Two periodic trajectories representing the same unparametrized `ClosedOrbit` have the same
eigenvalues for their linearized return maps. -/
theorem hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq
    {γ₁ γ₂ : Flow.PeriodicTrajectory (h.characteristicFlow hc)}
    (hγ : Flow.ClosedOrbit.mk γ₁ = Flow.ClosedOrbit.mk γ₂) (μ : ℝ) :
    (h.periodicLinearizedReturn hc γ₁).HasEigenvalue μ ↔
      (h.periodicLinearizedReturn hc γ₂).HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    h.charpoly_periodicLinearizedReturn_eq_of_mk_eq hc hγ]

/-! ### Nondegenerate closed orbits -/

/-- An unparametrized closed orbit of the characteristic flow is **nondegenerate** when `1` is not
an eigenvalue of the linearized return map of its representatives on `ξ = ker α`. -/
def IsNondegenerateOrbit (γ : Flow.ClosedOrbit (h.characteristicFlow hc)) : Prop :=
  ∀ δ : Flow.PeriodicTrajectory (h.characteristicFlow hc), Flow.ClosedOrbit.mk δ = γ →
    ¬(h.periodicLinearizedReturn hc δ).HasEigenvalue 1

/-- Nondegeneracy of `ClosedOrbit.mk γ` is the absence of the eigenvalue `1` for
`periodicLinearizedReturn` at `γ`. -/
@[simp]
theorem isNondegenerateOrbit_mk_iff (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk γ) ↔
      ¬(h.periodicLinearizedReturn hc γ).HasEigenvalue 1 :=
  ⟨fun hγ ↦ hγ γ rfl, fun hγ _ hδ ↦
    mt (h.hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq hc hδ 1).1 hγ⟩

/-- A closed orbit is nondegenerate iff some transverse local section at the base point of a
representative has a return derivative without eigenvalue `1` for the branch at its period. This
uses the trajectory's own period, including for a multiply covered trajectory. -/
theorem isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative
    (δ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) :
    h.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk δ) ↔
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g δ.point ∧
        mvfderiv I g δ.point (α.characteristicVectorField ω δ.point) ≠ 0 ∧
        ¬(returnDerivative (α.characteristicVectorField ω) g δ.period δ.point).HasEigenvalue 1 := by
  rw [h.isNondegenerateOrbit_mk_iff, h.periodicLinearizedReturn_def,
    h.not_hasEigenvalue_one_linearizedReturn_iff_exists_not_hasEigenvalue_returnDerivative]

/-- **Nondegeneracy of an iterate.** The `k`-fold iterate of a closed orbit is nondegenerate iff
`1` is not an eigenvalue of the `k`-th power of its linearized return map. -/
theorem isNondegenerateOrbit_iterate_mk_iff
    (γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)) (k : ℕ+) :
    h.IsNondegenerateOrbit hc ((Flow.ClosedOrbit.mk γ).iterate k) ↔
      ¬(h.periodicLinearizedReturn hc γ ^ (k : ℕ)).HasEigenvalue 1 := by
  rw [Flow.ClosedOrbit.iterate_mk, h.isNondegenerateOrbit_mk_iff,
    h.hasEigenvalue_periodicLinearizedReturn_iterate_iff]

/-- **Double covers at eigenvalue `-1` are degenerate.** If `-1` is an eigenvalue of the
linearized return map of `γ`, then its double cover is degenerate, even when `γ` itself is
nondegenerate. -/
theorem not_isNondegenerateOrbit_iterate_two_of_hasEigenvalue_neg_one
    {γ : Flow.PeriodicTrajectory (h.characteristicFlow hc)}
    (hneg : (h.periodicLinearizedReturn hc γ).HasEigenvalue (-1)) :
    ¬h.IsNondegenerateOrbit hc ((Flow.ClosedOrbit.mk γ).iterate 2) := by
  rw [h.isNondegenerateOrbit_iterate_mk_iff, not_not]
  simpa using hneg.pow 2

/-- If an iterate `γ.iterate k` of a closed orbit is nondegenerate, then `γ` itself is
nondegenerate. -/
theorem isNondegenerateOrbit_of_iterate {γ : Flow.ClosedOrbit (h.characteristicFlow hc)} {k : ℕ+}
    (hk : h.IsNondegenerateOrbit hc (γ.iterate k)) : h.IsNondegenerateOrbit hc γ := by
  induction γ using Flow.ClosedOrbit.ind with
  | h c =>
    rw [h.isNondegenerateOrbit_iterate_mk_iff] at hk
    exact (h.isNondegenerateOrbit_mk_iff hc c).2 fun h1 ↦ hk (by simpa using h1.pow (k : ℕ))

/-! ### Finiteness below an action bound -/

/-- **Finiteness of nondegenerate closed orbits meeting a compact set below an action bound.** For
a compact subset `K ⊆ M`, if every closed orbit of the characteristic flow meeting `K` of period
(equivalently, action) at most `A` is nondegenerate, then there are only finitely many such
unparametrized closed orbits, multiply covered ones included. -/
theorem finite_closedOrbit_inter_nonempty_and_period_le {K : Set M} (hK : IsCompact K) (A : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (h.characteristicFlow hc),
      (γ.support ∩ K).Nonempty → γ.period ≤ A → h.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (h.characteristicFlow hc) |
      (γ.support ∩ K).Nonempty ∧ γ.period ≤ A}.Finite := by
  have hv := h.contMDiff_characteristicVectorField.of_le (m := 1) (by simp)
  obtain ⟨ε, hε, hlow⟩ :=
    (h.characteristicFlow hc).exists_pos_eventually_period_le_of_isCompact hK
      fun x _ ↦ h.exists_characteristicFlow_ne hc x
  set S : Set (ℝ × M) := Icc ε A ×ˢ K
  have hS : IsCompact S := isCompact_Icc.prod hK
  have hSD : S ⊆ flowDomain (α.characteristicVectorField ω) :=
    fun x _ ↦ hc.mem_flowDomain x.1 x.2
  -- Every fixed point of the flow in the window `S` comes from a nondegenerate closed orbit,
  -- so it has a transverse section whose return derivative lacks the eigenvalue `1`.
  have hSnd : ∀ x ∈ S, flowOf (α.characteristicVectorField ω) x.1 x.2 = x.2 →
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g x.2 ∧
        mvfderiv I g x.2 (α.characteristicVectorField ω x.2) ≠ 0 ∧
        ¬(returnDerivative (α.characteristicVectorField ω) g x.1 x.2).HasEigenvalue 1 := by
    rintro ⟨t, z⟩ ⟨⟨htε, htA⟩, hzK⟩ htz
    let δ := h.characteristicTrajectory hc z (hε.trans_le htε)
      (by rwa [h.characteristicFlow_apply])
    have hmeet : ((Flow.ClosedOrbit.mk δ).support ∩ K).Nonempty :=
      ⟨z, by
        simpa only [δ, h.point_characteristicTrajectory] using
          Flow.ClosedOrbit.point_mem_support δ, hzK⟩
    have hδ := hnd (Flow.ClosedOrbit.mk δ) hmeet
      (by simpa only [Flow.ClosedOrbit.period_mk, δ, h.period_characteristicTrajectory] using htA)
    have hsection :=
      (h.isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative hc δ).mp hδ
    rwa [h.point_characteristicTrajectory, h.period_characteristicTrajectory] at hsection
  -- Nondegenerate fixed points are isolated, so finitely many orbits through `S` cover them all.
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
  have hper : flowOf (α.characteristicVectorField ω) γ.period γ'.point = γ'.point :=
    hperiod ▸ h.flowOf_period_point hc γ'
  obtain ⟨y, hyF, hy1, s, -, hsy⟩ := hF (γ.period, γ'.point) ⟨⟨hεγ, hγA⟩, hpK'⟩ hper
  refine ⟨y, hyF, hy1, ?_⟩
  rw [← Flow.ClosedOrbit.mk_vadd r γ, Flow.ClosedOrbit.support_mk, Flow.mem_orbit_iff]
  refine ⟨-s, ?_⟩
  have hsy' : h.characteristicFlow hc s y.2 = γ'.point := by rwa [h.characteristicFlow_apply]
  rw [← hsy', ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply]

/-- **Finiteness of nondegenerate closed orbits below an action bound.** On a compact
boundaryless manifold, if every closed orbit of the characteristic flow of period (equivalently,
action) at most `A` is nondegenerate, then there are only finitely many unparametrized closed
orbits of period at most `A`, multiply covered ones included. -/
theorem finite_closedOrbit_period_le [CompactSpace M] (A : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (h.characteristicFlow hc), γ.period ≤ A →
      h.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (h.characteristicFlow hc) | γ.period ≤ A}.Finite := by
  refine (h.finite_closedOrbit_inter_nonempty_and_period_le hc isCompact_univ A
    fun γ _ ↦ hnd γ).subset fun γ hγ ↦ ⟨?_, hγ⟩
  induction γ using Flow.ClosedOrbit.ind with | h γ => ?_
  exact ⟨γ.point, Flow.ClosedOrbit.point_mem_support γ, mem_univ _⟩

/-- **Finiteness of primitive closed orbits below an action bound.** On a compact boundaryless
manifold, if every closed orbit of the characteristic flow (covered ones included) of period at
most `T` is nondegenerate, then there are only finitely many primitive closed orbits of period at
most `T`. -/
theorem finite_setOf_closedOrbit_isPrimitive_and_period_le [CompactSpace M] (T : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (h.characteristicFlow hc), γ.period ≤ T →
      h.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (h.characteristicFlow hc) | γ.IsPrimitive ∧ γ.period ≤ T}.Finite :=
  (h.finite_closedOrbit_period_le hc T hnd).subset fun _ hγ ↦ hγ.2

end IsStableHamiltonian

end TauCeti.SmoothForm

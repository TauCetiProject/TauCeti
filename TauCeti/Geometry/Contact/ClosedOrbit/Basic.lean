/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Dynamics.Flow.ClosedOrbit
public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.VectorField.AddCircle
import TauCeti.Dynamics.Flow.PeriodBound
import TauCeti.Geometry.Manifold.Flow.NondegenerateOrbit
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace
public import TauCeti.Geometry.Manifold.Flow.ClosedOrbit
public import TauCeti.Geometry.Manifold.Flow.Monodromy

/-!
# Closed Reeb orbits, nondegeneracy and finiteness below an action bound

Let `α` be a contact form on a boundaryless smooth manifold `M`, with contact distribution
`ξ = ker α` (`TauCeti.SmoothForm.kerDistribution`, equipped with its pointwise symplectic form
`TauCeti.SmoothForm.kerSymplecticForm` for `dα`, in
`TauCeti.Geometry.Contact.StableHamiltonian.Distribution`), Reeb vector field
`R_α` (`TauCeti.SmoothForm.reebVectorField`), and complete Reeb flow `IsContactForm.reebFlow`
(from `TauCeti.Geometry.Contact.Flow`). This file develops the periodic trajectories and
unparametrized closed orbits of `reebFlow`, culminating in finiteness below any action bound `A`:
whenever every closed Reeb orbit of period (equivalently, contact action) at most `A` (meeting a
compact subset `K`, or globally on a compact boundaryless manifold) is nondegenerate, there are
only finitely many such closed Reeb orbits (including multiply covered ones).

## Periodic Reeb trajectories and nondegeneracy

Because `IsContactForm.reebFlow` is a `Flow ℝ M` without rest points, periodic Reeb trajectories,
unparametrized closed orbits, primitive orbits, covering multiplicities `κ_γ`, circle
parametrizations, cyclic reparametrization groups `ℤ/κ_γ` and the `κ_γ` asymptotic markers over a
basepoint are inherited directly from `TauCeti.Dynamics.Flow.ClosedOrbit`.

* **Contact action equals period** (`IsContactForm.pathIntegral_periodicTrajectory`): the contact
  action `∫_0^T γ^* α` of a periodic Reeb trajectory `γ` of period `T` equals `T`.
* **Linearized Reeb return map of a periodic trajectory**
  (`IsContactForm.periodicLinearizedReturn`): specializing `IsContactForm.linearizedReebReturn`
  (from `TauCeti.Geometry.Contact.Flow`) to a periodic trajectory `γ`, the characteristic
  polynomial and eigenvalues are invariant across representatives of the same `ClosedOrbit`
  (`IsContactForm.charpoly_periodicLinearizedReturn_eq_of_mk_eq`,
  `IsContactForm.hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq`) and satisfy the iterate
  power law (`IsContactForm.charpoly_periodicLinearizedReturn_iterate`,
  `IsContactForm.hasEigenvalue_periodicLinearizedReturn_iterate_iff`).
* **Nondegeneracy** (`IsContactForm.IsNondegenerateOrbit`): an unparametrized closed Reeb orbit is
  nondegenerate when `1` is not an eigenvalue of its linearized Reeb return map on `ξ`
  (`IsContactForm.isNondegenerateOrbit_mk_iff`). The trajectory-level transverse-section criterion
  is `IsContactForm.isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative`.
  Its `k`-fold iterate is nondegenerate iff `1` is
  not an eigenvalue of the `k`-th power (`IsContactForm.isNondegenerateOrbit_iterate_mk_iff`).
  In particular, if `-1` is an eigenvalue of the return map of `γ`, then its double cover
  `γ.iterate 2` is degenerate
  (`IsContactForm.not_isNondegenerateOrbit_iterate_two_of_hasEigenvalue_neg_one`).
  Conversely, a closed Reeb orbit with a nondegenerate iterate is nondegenerate
  (`IsContactForm.isNondegenerateOrbit_of_iterate`).
* **Periodic Reeb trajectories from data** (`IsContactForm.reebTrajectory`,
  `IsContactForm.reebTrajectoryOfIntegralCurve`) and smoothness and velocity of their circle
  parametrizations (`IsContactForm.contMDiff_circleMap`, `IsContactForm.hasMFDerivAt_circleMap`).
* **Comparison with Poincaré sections**
  (`IsContactForm.kerSectionEquivKerDistribution_conj_normalReturnDerivative`): projection along
  `R_α` conjugates the normal return derivative of any transverse section to the linearized Reeb
  return map for the branch at the specified return time `T`, including covered periods.

## Finiteness below an action bound and the circle model

* **Finiteness below an action bound**
  (`IsContactForm.finite_closedOrbit_inter_nonempty_and_period_le`,
  `IsContactForm.finite_closedOrbit_period_le`): for a complete Reeb flow and a compact subset `K`,
  if every closed Reeb orbit meeting `K` of period (equivalently, contact action) at most `A` is
  nondegenerate, there are only finitely many of them (including covers); in particular, on a
  compact boundaryless contact manifold, if every closed Reeb orbit of period at most `A` is
  nondegenerate, then there are only finitely many closed Reeb orbits (including covers) of period
  at most `A`; the same then holds for primitive closed Reeb orbits
  (`IsContactForm.finite_setOf_closedOrbit_isPrimitive_and_period_le`).
* **Circle witness** (`AddCircle.isContactForm_timeForm`,
  `AddCircle.isNondegenerateOrbit_timeForm`, `AddCircle.multiplicity_mk_primitiveTrajectory`): on
  the `1`-dimensional circle `AddCircle p` (`p > 0`), `AddCircle.timeForm p` is a contact form with
  trivial contact hyperplane `⊥`, Reeb field `AddCircle.timeVectorField p`, Reeb flow
  `AddCircle.translationFlow p`, and every closed Reeb orbit (primitive of period `p` and all
  `k`-fold covers of period `k * p`) is nondegenerate.

## References

* F. Bourgeois, Y. Eliashberg, H. Hofer, K. Wysocki, and E. Zehnder,
  *Compactness results in Symplectic Field Theory*, Geom. Topol. 7 (2003), 799–888, Section 2.3.
* Y. Eliashberg, A. Givental, and H. Hofer, *Introduction to Symplectic Field Theory*,
  GAFA 2000, Visions in Mathematics, Part II, 560–673, Section 1.2.
* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Sections 1.1 and 2.3.
-/

public section

noncomputable section

open Function Manifold Module Set Filter
open scoped ContDiff Manifold Topology

namespace TauCeti.SmoothForm

/-! ### Closed Reeb orbits, nondegeneracy and finiteness -/

section ClosedOrbit

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}

section PeriodicTrajectories

variable (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField)

/-- Construct a periodic Reeb trajectory from a base point `x` and a positive return time `T`
with `hα.reebFlow hc T x = x`. Non-stationarity is automatic from `R_α ≠ 0`. -/
def IsContactForm.reebTrajectory (x : M) {T : ℝ} (hT : 0 < T) (hfix : hα.reebFlow hc T x = x) :
    Flow.PeriodicTrajectory (hα.reebFlow hc) :=
  hα.isStableHamiltonian.characteristicTrajectory _ x hT hfix

@[simp]
theorem IsContactForm.point_reebTrajectory (x : M) {T : ℝ} (hT : 0 < T)
    (hfix : hα.reebFlow hc T x = x) :
    (hα.reebTrajectory hc x hT hfix).point = x :=
  hα.isStableHamiltonian.point_characteristicTrajectory _ x hT hfix

@[simp]
theorem IsContactForm.period_reebTrajectory (x : M) {T : ℝ} (hT : 0 < T)
    (hfix : hα.reebFlow hc T x = x) :
    (hα.reebTrajectory hc x hT hfix).period = T :=
  hα.isStableHamiltonian.period_characteristicTrajectory _ x hT hfix

end PeriodicTrajectories

/-- **Contact action of a periodic Reeb trajectory equals its period.** -/
theorem IsContactForm.pathIntegral_periodicTrajectory (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc)) :
    pathIntegral α.val (fun t ↦ hα.reebFlow hc t γ.point) 0 γ.period = γ.period :=
  hα.isStableHamiltonian.pathIntegral_periodicTrajectory _ γ

/-- The linearized Reeb return map of a parametrized periodic Reeb trajectory `γ`, acting on the
contact hyperplane `ξ_(γ.point)`. It is
`TauCeti.SmoothForm.IsStableHamiltonian.periodicLinearizedReturn` for the stable Hamiltonian
structure `(α, dα)`. -/
def IsContactForm.periodicLinearizedReturn (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc)) :
    Module.End ℝ (α.kerDistribution γ.point) :=
  hα.isStableHamiltonian.periodicLinearizedReturn _ γ

/-- Evaluating `periodicLinearizedReturn` agrees with `mfderiv` of the period-time Reeb flow. -/
@[simp]
theorem IsContactForm.coe_periodicLinearizedReturn_apply (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc))
    (v : α.kerDistribution γ.point) :
    (hα.periodicLinearizedReturn hc γ v : TangentSpace I γ.point) =
      mfderiv I I (flowOf α.reebVectorField γ.period) γ.point v := by
  have h := hα.isStableHamiltonian.coe_periodicLinearizedReturn_apply _ γ v
  rwa [characteristicVectorField_mextDerivₗ] at h

/-- `periodicLinearizedReturn` is `linearizedReebReturn` at the trajectory's period and
basepoint. -/
theorem IsContactForm.periodicLinearizedReturn_def (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc)) :
    hα.periodicLinearizedReturn hc γ =
      hα.linearizedReebReturn (hc.mem_flowDomain γ.period γ.point)
        ((hα.reebFlow_apply hc γ.period γ.point).symm.trans γ.apply_period) :=
  LinearMap.ext fun v ↦ Subtype.ext <| by
    rw [hα.coe_periodicLinearizedReturn_apply, hα.coe_linearizedReebReturn_apply]

/-- The linearized Reeb return map of the `k`-fold iterate `γ.iterate k` has the same
characteristic polynomial as the `k`-th power of that of `γ`. -/
theorem IsContactForm.charpoly_periodicLinearizedReturn_iterate (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc)) (k : ℕ+) :
    (hα.periodicLinearizedReturn hc (γ.iterate k)).charpoly =
      (hα.periodicLinearizedReturn hc γ ^ (k : ℕ)).charpoly :=
  hα.isStableHamiltonian.charpoly_periodicLinearizedReturn_iterate _ γ k

/-- The eigenvalues of `periodicLinearizedReturn` on `γ.iterate k` are those of the `k`-th power of
`periodicLinearizedReturn` on `γ`. -/
theorem IsContactForm.hasEigenvalue_periodicLinearizedReturn_iterate_iff (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc)) (k : ℕ+) (μ : ℝ) :
    (hα.periodicLinearizedReturn hc (γ.iterate k)).HasEigenvalue μ ↔
      (hα.periodicLinearizedReturn hc γ ^ (k : ℕ)).HasEigenvalue μ :=
  hα.isStableHamiltonian.hasEigenvalue_periodicLinearizedReturn_iterate_iff _ γ k μ

/-- Two periodic Reeb trajectories representing the same unparametrized `ClosedOrbit` have
linearized Reeb return maps with the same characteristic polynomial. -/
theorem IsContactForm.charpoly_periodicLinearizedReturn_eq_of_mk_eq (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    {γ₁ γ₂ : Flow.PeriodicTrajectory (hα.reebFlow hc)}
    (h : Flow.ClosedOrbit.mk γ₁ = Flow.ClosedOrbit.mk γ₂) :
    (hα.periodicLinearizedReturn hc γ₁).charpoly =
      (hα.periodicLinearizedReturn hc γ₂).charpoly :=
  hα.isStableHamiltonian.charpoly_periodicLinearizedReturn_eq_of_mk_eq _ h

/-- Two periodic Reeb trajectories representing the same unparametrized `ClosedOrbit` have the same
eigenvalues for their linearized Reeb return maps. -/
theorem IsContactForm.hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    {γ₁ γ₂ : Flow.PeriodicTrajectory (hα.reebFlow hc)}
    (h : Flow.ClosedOrbit.mk γ₁ = Flow.ClosedOrbit.mk γ₂) (μ : ℝ) :
    (hα.periodicLinearizedReturn hc γ₁).HasEigenvalue μ ↔
      (hα.periodicLinearizedReturn hc γ₂).HasEigenvalue μ :=
  hα.isStableHamiltonian.hasEigenvalue_periodicLinearizedReturn_iff_of_mk_eq _ h μ

/-- An unparametrized closed Reeb orbit is **nondegenerate** when `1` is not an eigenvalue of the
linearized Reeb return map of its representatives on the contact hyperplane. It is
`TauCeti.SmoothForm.IsStableHamiltonian.IsNondegenerateOrbit` for the stable Hamiltonian
structure `(α, dα)`. -/
def IsContactForm.IsNondegenerateOrbit (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.ClosedOrbit (hα.reebFlow hc)) : Prop :=
  hα.isStableHamiltonian.IsNondegenerateOrbit _ γ

/-- Nondegeneracy of `ClosedOrbit.mk γ` is the absence of eigenvalue `1` for
`periodicLinearizedReturn` at `γ`. -/
@[simp]
theorem IsContactForm.isNondegenerateOrbit_mk_iff (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc)) :
    hα.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk γ) ↔
      ¬(hα.periodicLinearizedReturn hc γ).HasEigenvalue 1 :=
  hα.isStableHamiltonian.isNondegenerateOrbit_mk_iff _ γ

/-- A closed Reeb trajectory is nondegenerate iff some transverse local section at its base
point has a return derivative without eigenvalue `1` for the branch at its specified period.
This uses the trajectory's own period, including for a multiply covered trajectory. -/
theorem IsContactForm.isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative
    (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField)
    (δ : Flow.PeriodicTrajectory (hα.reebFlow hc)) :
    hα.IsNondegenerateOrbit hc (Flow.ClosedOrbit.mk δ) ↔
      ∃ g : M → ℝ, ContMDiffAt I 𝓘(ℝ) 1 g δ.point ∧
        mvfderiv I g δ.point (α.reebVectorField δ.point) ≠ 0 ∧
        ¬(returnDerivative α.reebVectorField g δ.period δ.point).HasEigenvalue 1 :=
  (hα.isStableHamiltonian.isNondegenerateOrbit_mk_iff_exists_not_hasEigenvalue_returnDerivative
    _ δ).trans (by simp only [characteristicVectorField_mextDerivₗ])

/-- **Nondegeneracy of an iterate.** The `k`-fold iterate of a closed Reeb orbit is nondegenerate
iff `1` is not an eigenvalue of the `k`-th power `(A_γ)^k` of its linearized Reeb return map. -/
theorem IsContactForm.isNondegenerateOrbit_iterate_mk_iff (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField)
    (γ : Flow.PeriodicTrajectory (hα.reebFlow hc)) (k : ℕ+) :
    hα.IsNondegenerateOrbit hc ((Flow.ClosedOrbit.mk γ).iterate k) ↔
      ¬(hα.periodicLinearizedReturn hc γ ^ (k : ℕ)).HasEigenvalue 1 :=
  hα.isStableHamiltonian.isNondegenerateOrbit_iterate_mk_iff _ γ k

/-- **Double covers at eigenvalue `-1` are degenerate.** If `-1` is an eigenvalue of the linearized
Reeb return map of `γ`, then its double cover `(ClosedOrbit.mk γ).iterate 2` is degenerate, even
when `γ` itself is nondegenerate. -/
theorem IsContactForm.not_isNondegenerateOrbit_iterate_two_of_hasEigenvalue_neg_one
    (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField)
    {γ : Flow.PeriodicTrajectory (hα.reebFlow hc)}
    (hneg : (hα.periodicLinearizedReturn hc γ).HasEigenvalue (-1)) :
    ¬hα.IsNondegenerateOrbit hc ((Flow.ClosedOrbit.mk γ).iterate 2) :=
  hα.isStableHamiltonian.not_isNondegenerateOrbit_iterate_two_of_hasEigenvalue_neg_one _ hneg

/-- **Finiteness of nondegenerate closed Reeb orbits meeting a compact window below an action
bound.** For any complete Reeb flow and compact subset `K ⊆ M`, if every closed Reeb orbit meeting
`K` of period (equivalently, contact action) at most `A` is nondegenerate, then the set of
unparametrized closed Reeb orbits meeting `K` of period at most `A` (including multiply covered
orbits) is finite. -/
theorem IsContactForm.finite_closedOrbit_inter_nonempty_and_period_le (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField) {K : Set M} (hK : IsCompact K) (A : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (hα.reebFlow hc),
      (γ.support ∩ K).Nonempty → γ.period ≤ A → hα.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (hα.reebFlow hc) |
      (γ.support ∩ K).Nonempty ∧ γ.period ≤ A}.Finite :=
  hα.isStableHamiltonian.finite_closedOrbit_inter_nonempty_and_period_le _ hK A hnd

/-- **Finiteness of nondegenerate closed Reeb orbits below an action bound.** On a compact
boundaryless contact manifold, if every closed Reeb orbit of period (equivalently, contact action)
at most `A` is nondegenerate, then the set of unparametrized closed Reeb orbits of period at most
`A` (including multiply covered orbits) is finite. -/
theorem IsContactForm.finite_closedOrbit_period_le [CompactSpace M] (hα : α.IsContactForm)
    (hc : IsCompleteVectorField α.reebVectorField) (A : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (hα.reebFlow hc), γ.period ≤ A →
      hα.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (hα.reebFlow hc) | γ.period ≤ A}.Finite :=
  hα.isStableHamiltonian.finite_closedOrbit_period_le _ A hnd

end ClosedOrbit

end TauCeti.SmoothForm

/-! ### Non-vacuity model: the contact circle `AddCircle p` -/

namespace AddCircle

open TauCeti TauCeti.SmoothForm

variable (p : ℝ) [Fact (0 < p)]

/-- On the circle `AddCircle p`, the contact hyperplane `ker (timeForm p)` is trivial (`⊥`). -/
@[simp]
theorem kerDistribution_timeForm (x : AddCircle p) :
    (timeForm p).kerDistribution x = ⊥ :=
  Submodule.ext fun v ↦ by
    rw [mem_kerDistribution, Submodule.mem_bot, timeForm_apply, Matrix.cons_val_zero]
    rfl

/-- The time form `dt_p` on `AddCircle p` (`p > 0`) is a contact form in dimension `1`: it vanishes
nowhere, and `d(dt_p) = 0` is vacuously nondegenerate on `ker (dt_p) = ⊥`. -/
theorem isContactForm_timeForm : (timeForm p).IsContactForm :=
  isContactForm_iff.2 fun x ↦ ⟨⟨(1 : ℝ), by simp⟩, fun v hv _ ↦ by
    have hv0 : v ∈ (timeForm p).kerDistribution x := mem_kerDistribution.2 hv
    rwa [kerDistribution_timeForm, Submodule.mem_bot] at hv0⟩

/-- The Reeb vector field of `AddCircle.timeForm p` is the unit vector field `∂_t`. -/
@[simp]
theorem reebVectorField_timeForm : (timeForm p).reebVectorField = timeVectorField p := by
  funext x
  symm
  rw [(isContactForm_timeForm p).eq_reebVectorField_iff_kerDistribution]
  refine ⟨by simp, fun w hw ↦ ?_⟩
  have hw0 : w = 0 := by
    have hm : w ∈ (timeForm p).kerDistribution x := mem_kerDistribution.2 hw
    rwa [kerDistribution_timeForm, Submodule.mem_bot] at hm
  rw [hw0]
  exact ((mextDeriv (timeForm p).val) x).map_coord_zero 1 rfl

/-- The global Reeb flow of `AddCircle.timeForm p` is the translation flow of `AddCircle p`. -/
@[simp]
theorem reebFlow_timeForm (hc : IsCompleteVectorField (timeForm p).reebVectorField) :
    (isContactForm_timeForm p).reebFlow hc = translationFlow p :=
  Flow.ext fun t x ↦ by
    rw [IsContactForm.reebFlow_apply]
    have hγ : IsMIntegralCurve (fun s ↦ translationFlow p s x) (timeForm p).reebVectorField := by
      rw [reebVectorField_timeForm]
      exact isMIntegralCurve_translationFlow p x
    simpa using flowOf_eq_of_isMIntegralCurve
      ((isContactForm_timeForm p).contMDiff_reebVectorField.of_le (by simp)) hγ t

/-- Every closed Reeb orbit of `AddCircle.timeForm p` (primitive and multiply covered alike) is
nondegenerate, since the contact hyperplane `⊥` has no nonzero vectors. -/
theorem isNondegenerateOrbit_timeForm (hc : IsCompleteVectorField (timeForm p).reebVectorField)
    (γ : Flow.ClosedOrbit ((isContactForm_timeForm p).reebFlow hc)) :
    (isContactForm_timeForm p).IsNondegenerateOrbit hc γ := by
  induction γ using Flow.ClosedOrbit.ind with | h δ => ?_
  rw [IsContactForm.isNondegenerateOrbit_mk_iff]
  intro h1
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  have hv0 : v.val ∈ (⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ) δ.point)) :=
    kerDistribution_timeForm p δ.point ▸ v.property
  exact hv.2 (Subtype.ext ((Submodule.mem_bot ℝ).1 hv0))

/-- The canonical primitive periodic trajectory of `AddCircle.translationFlow p` starting at `0`
with period `p`. Together with its iterates `((primitiveTrajectory p).iterate k)`, it witnesses
that closed Reeb orbits of arbitrary multiplicity `k : ℕ+` exist and satisfy
`IsContactForm.finite_closedOrbit_period_le` on `AddCircle p`. -/
def primitiveTrajectory : Flow.PeriodicTrajectory (translationFlow p) where
  point := 0
  period := p
  period_pos := Fact.out
  apply_period := by simp
  exists_apply_ne := ⟨p / 2, by simpa using period_div_two_coe_ne_zero (p := p)⟩

@[simp]
theorem primitiveTrajectory_point : (primitiveTrajectory p).point = 0 := by
  unfold primitiveTrajectory
  rfl

@[simp]
theorem primitiveTrajectory_period : (primitiveTrajectory p).period = p := by
  unfold primitiveTrajectory
  rfl

/-- The canonical trajectory of period `p` on `AddCircle p` has covering multiplicity `1`. -/
@[simp]
theorem multiplicity_mk_primitiveTrajectory :
    (Flow.ClosedOrbit.mk (primitiveTrajectory p)).multiplicity = 1 := by
  have hp0 : (0 : ℝ) < p := Fact.out
  have hmin : (translationFlow p).minimalPeriod (0 : AddCircle p) = p := by
    refine le_antisymm ((translationFlow p).minimalPeriod_le (by simp) hp0) ?_
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((translationFlow_apply_eq_self_iff p).1 ((translationFlow p).apply_minimalPeriod 0))
    have hmpos : 0 < (translationFlow p).minimalPeriod (0 : AddCircle p) := by
      simpa using (primitiveTrajectory p).minimalPeriod_pos
    have hk1 : 1 ≤ k := by
      by_contra! hk0
      have hk0' : k ≤ 0 := by omega
      have hnonpos := mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.2 hk0') hp0.le
      rw [zsmul_eq_mul] at hk
      linarith
    have hk1' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    rw [zsmul_eq_mul] at hk
    nlinarith
  have hm := (Flow.ClosedOrbit.mk (primitiveTrajectory p)).multiplicity_mul_minimalPeriod
  rw [Flow.ClosedOrbit.minimalPeriod_mk, Flow.ClosedOrbit.period_mk, primitiveTrajectory_point,
    primitiveTrajectory_period, hmin] at hm
  have hcast : (((Flow.ClosedOrbit.mk (primitiveTrajectory p)).multiplicity : ℕ) : ℝ) = 1 := by
    nlinarith
  exact PNat.coe_injective (by exact_mod_cast hcast)

end AddCircle

/-! ### Periodic Reeb trajectories, return maps and iterates -/

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}

namespace IsContactForm

/-! ### Periodic Reeb trajectories -/

section PeriodicTrajectories

variable (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField)

/-- Construct a periodic Reeb trajectory from a periodic integral curve of `α.reebVectorField`. -/
def reebTrajectoryOfIntegralCurve {γ : ℝ → M} (hγ : IsMIntegralCurve γ α.reebVectorField)
    {T : ℝ} (hT : 0 < T) (hper : Function.Periodic γ T) :
    Flow.PeriodicTrajectory (hα.reebFlow hc) :=
  hα.reebTrajectory hc (γ 0) hT (by
    rw [hα.reebFlow_eq_of_isMIntegralCurve hc hγ T]
    simpa using hper 0)

/-- Unfolds `reebTrajectoryOfIntegralCurve` in terms of `reebTrajectory` at base point `γ 0`. -/
theorem reebTrajectoryOfIntegralCurve_def {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ α.reebVectorField) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    hα.reebTrajectoryOfIntegralCurve hc hγ hT hper =
      hα.reebTrajectory hc (γ 0) hT (by
        rw [hα.reebFlow_eq_of_isMIntegralCurve hc hγ T]
        simpa using hper 0) :=
  (rfl)

@[simp]
theorem point_reebTrajectoryOfIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ α.reebVectorField) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    (hα.reebTrajectoryOfIntegralCurve hc hγ hT hper).point = γ 0 :=
  hα.point_reebTrajectory hc _ hT _

@[simp]
theorem period_reebTrajectoryOfIntegralCurve {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ α.reebVectorField) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) :
    (hα.reebTrajectoryOfIntegralCurve hc hγ hT hper).period = T :=
  hα.period_reebTrajectory hc _ hT _

/-- Evaluating the circle parametrization of `reebTrajectoryOfIntegralCurve` at `(t : ℝ)` recovers
`γ t`. (`Flow.PeriodicTrajectory.circleMap_coe` already simplifies the left-hand side.) -/
theorem circleMap_reebTrajectoryOfIntegralCurve_coe {γ : ℝ → M}
    (hγ : IsMIntegralCurve γ α.reebVectorField) {T : ℝ} (hT : 0 < T)
    (hper : Function.Periodic γ T) (t : ℝ) :
    (hα.reebTrajectoryOfIntegralCurve hc hγ hT hper).circleMap t = γ t := by
  rw [reebTrajectoryOfIntegralCurve, Flow.PeriodicTrajectory.circleMap_coe,
    point_reebTrajectory, hα.reebFlow_eq_of_isMIntegralCurve hc hγ t]

/-- The circle parametrization `AddCircle c.period → M` of a periodic Reeb trajectory is smooth. -/
theorem contMDiff_circleMap (c : Flow.PeriodicTrajectory (hα.reebFlow hc)) :
    ContMDiff 𝓘(ℝ) I ∞ c.circleMap := by
  revert c
  rw [hα.reebFlow_def hc]
  exact contMDiff_circleMap_globalFlow hc le_top hα.contMDiff_reebVectorField

/-- The circle parametrization `AddCircle c.period → M` of a periodic Reeb trajectory is
differentiable at `θ` with velocity `R_α`. -/
theorem hasMFDerivAt_circleMap (c : Flow.PeriodicTrajectory (hα.reebFlow hc))
    (θ : AddCircle c.period) :
    HasMFDerivAt 𝓘(ℝ) I c.circleMap θ
      ((1 : ℝ →L[ℝ] ℝ).smulRight (α.reebVectorField (c.circleMap θ))) := by
  revert c θ
  rw [hα.reebFlow_def hc]
  exact hasMFDerivAt_circleMap_globalFlow _ hc

end PeriodicTrajectories

/-! ### The linearized Reeb return map on `ξ = ker α` -/

section ReturnMap

variable (hα : α.IsContactForm)

/-- The linearized Reeb return map of a sum of return times is the composite of the return maps. -/
theorem linearizedReebReturn_add {T₁ T₂ : ℝ} {x : M}
    (hT₁ : (T₁, x) ∈ flowDomain α.reebVectorField)
    (hfix₁ : flowOf α.reebVectorField T₁ x = x)
    (hT₂ : (T₂, x) ∈ flowDomain α.reebVectorField)
    (hfix₂ : flowOf α.reebVectorField T₂ x = x)
    (hT₁₂ : (T₁ + T₂, x) ∈ flowDomain α.reebVectorField)
    (hfix₁₂ : flowOf α.reebVectorField (T₁ + T₂) x = x) :
    hα.linearizedReebReturn hT₁₂ hfix₁₂ =
      hα.linearizedReebReturn hT₂ hfix₂ * hα.linearizedReebReturn hT₁ hfix₁ := by
  have hv : ContMDiff I I.tangent 1 (fun y ↦ (⟨y, α.reebVectorField y⟩ : TangentBundle I M)) :=
    hα.contMDiff_reebVectorField.of_le (by simp)
  refine LinearMap.ext fun v ↦ Subtype.ext ?_
  rw [mul_apply_eq_comp, hα.coe_linearizedReebReturn_apply, hα.coe_linearizedReebReturn_apply,
    hα.coe_linearizedReebReturn_apply]
  exact (mfderiv_flowOf_add_apply hv hT₁ hfix₁ hT₂ v.val).symm

/-- Moving the base point along a closed Reeb orbit preserves the eigenvalues of the linearized
Reeb return map on `ξ`. -/
theorem hasEigenvalue_linearizedReebReturn_iff_of_flowOf {s T : ℝ} {p q : M}
    (hs : (s, p) ∈ flowDomain α.reebVectorField) (hq : flowOf α.reebVectorField s p = q)
    (hT : (T, p) ∈ flowDomain α.reebVectorField) (hp : flowOf α.reebVectorField T p = p)
    (hTq : (T, q) ∈ flowDomain α.reebVectorField) (hq' : flowOf α.reebVectorField T q = q)
    (μ : ℝ) :
    (hα.linearizedReebReturn hT hp).HasEigenvalue μ ↔
      (hα.linearizedReebReturn hTq hq').HasEigenvalue μ := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly, Module.End.hasEigenvalue_iff_isRoot_charpoly,
    hα.charpoly_linearizedReebReturn_eq_of_flowOf hs hq hT hp hTq hq']

/-! ### Comparison with Poincaré sections and monodromy -/

section SectionComparison

variable {g : M → ℝ} {T : ℝ} {x : M}

/-- **The linearized Reeb return map on `ξ` is conjugate to the normal return derivative.**
For any local transverse section `{g = g x}`, the projection along `R_α(x)` conjugates
`TauCeti.normalReturnDerivative` to `TauCeti.SmoothForm.IsContactForm.linearizedReebReturn`
for the branch at the specified return time `T`, including covered periods. -/
theorem kerSectionEquivKerDistribution_conj_normalReturnDerivative
    (hT : (T, x) ∈ flowDomain α.reebVectorField)
    (hfix : flowOf α.reebVectorField T x = x)
    (hg : ContMDiffAt I 𝓘(ℝ) 1 g x)
    (hgv : mvfderiv I g x (α.reebVectorField x) ≠ 0)
    {h : LinearMap.range (returnDerivative α.reebVectorField g T x) ≤
      LinearMap.ker (mvfderiv I g x : TangentSpace I x →ₗ[ℝ] ℝ)} :
    (hα.kerSectionEquivKerDistribution hgv).conj
        (normalReturnDerivative α.reebVectorField g T x h) =
      hα.linearizedReebReturn hT hfix := by
  rw [hα.kerSectionEquivKerDistribution_def hgv]
  exact equivOfIsCompl_conj_normalReturnDerivative
    (hα.contMDiff_reebVectorField.of_le (by simp)) hT hfix hg hgv
    (hα.isCompl_kerDistribution_span_reebVectorField x)
    (hα.coe_linearizedReebReturn_apply hT hfix)

end SectionComparison

end ReturnMap

/-! ### Nondegenerate closed Reeb orbits and finiteness -/

section Nondegenerate

variable (hα : α.IsContactForm) (hc : IsCompleteVectorField α.reebVectorField)

/-- If an iterate `γ.iterate k` of a closed Reeb orbit is nondegenerate, then `γ` itself is
nondegenerate. -/
theorem isNondegenerateOrbit_of_iterate {γ : Flow.ClosedOrbit (hα.reebFlow hc)} {k : ℕ+}
    (hk : hα.IsNondegenerateOrbit hc (γ.iterate k)) :
    hα.IsNondegenerateOrbit hc γ :=
  hα.isStableHamiltonian.isNondegenerateOrbit_of_iterate _ hk

/-- **Finiteness of primitive closed Reeb orbits below a period bound.** On a compact boundaryless
contact manifold, if every closed Reeb orbit (including covered orbits) of period at most `T` is
nondegenerate, then there are only finitely many primitive closed Reeb orbits of period at most
`T`. -/
theorem finite_setOf_closedOrbit_isPrimitive_and_period_le [CompactSpace M] (T : ℝ)
    (hnd : ∀ γ : Flow.ClosedOrbit (hα.reebFlow hc), γ.period ≤ T → hα.IsNondegenerateOrbit hc γ) :
    {γ : Flow.ClosedOrbit (hα.reebFlow hc) | γ.IsPrimitive ∧ γ.period ≤ T}.Finite :=
  hα.isStableHamiltonian.finite_setOf_closedOrbit_isPrimitive_and_period_le _ T hnd

end Nondegenerate

end IsContactForm

end TauCeti.SmoothForm

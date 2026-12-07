/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Flow
public import TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.AddCircle
public import TauCeti.Geometry.Manifold.VectorField.AddCircle
public import TauCeti.Geometry.Manifold.Flow.Monodromy

/-!
# Closed Reeb orbits

Let `α` be a contact form on a boundaryless smooth manifold `M`, with contact distribution
`ξ = ker α` (`TauCeti.SmoothForm.kerDistribution`), Reeb vector field `R_α`
(`TauCeti.SmoothForm.reebVectorField`) and complete Reeb flow `IsContactForm.reebFlow` (from
`TauCeti.Geometry.Contact.Flow`). The Reeb flow is the characteristic flow of the stable
Hamiltonian structure `(α, dα)` (`TauCeti.SmoothForm.IsContactForm.isStableHamiltonian`), and
`IsContactForm.reebFlow` is reducible to it, so its periodic trajectories, their linearized return
maps, nondegeneracy and finiteness below an action bound are those of
`TauCeti.Geometry.Contact.StableHamiltonian.ClosedOrbit.Basic`, applied to `hα.isStableHamiltonian`:
a closed Reeb orbit `γ : Flow.ClosedOrbit (hα.reebFlow hc)` is nondegenerate when
`hα.isStableHamiltonian.IsNondegenerateOrbit _ γ`, the completeness proof being read off from the
type of `γ`. The action of a closed Reeb orbit is the contact action, and equals its period
(`TauCeti.SmoothForm.IsStableHamiltonian.pathIntegral_periodicTrajectory`).

This file adds what is specific to contact forms.

* **Composition and base-point invariance of the linearized Reeb return map**
  (`IsContactForm.linearizedReebReturn_add`,
  `IsContactForm.hasEigenvalue_linearizedReebReturn_iff_of_flowOf`).
* **Comparison with Poincaré sections**
  (`IsContactForm.kerSectionEquivKerDistribution_conj_normalReturnDerivative`): projection along
  `R_α` conjugates the normal return derivative of any transverse section to the linearized Reeb
  return map for the branch at the specified return time `T`, including covered periods.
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
    (isContactForm_timeForm p).isStableHamiltonian.IsNondegenerateOrbit _ γ := by
  induction γ using Flow.ClosedOrbit.ind with | h δ => ?_
  refine (IsStableHamiltonian.isNondegenerateOrbit_mk_iff _ _ δ).2 fun h1 ↦ ?_
  obtain ⟨v, hv⟩ := h1.exists_hasEigenvector
  have hv0 : v.val ∈ (⊥ : Submodule ℝ (TangentSpace 𝓘(ℝ) δ.point)) :=
    kerDistribution_timeForm p δ.point ▸ v.property
  exact hv.2 (Subtype.ext ((Submodule.mem_bot ℝ).1 hv0))

/-- The canonical primitive periodic trajectory of `AddCircle.translationFlow p` starting at `0`
with period `p`. Together with its iterates `((primitiveTrajectory p).iterate k)`, it witnesses
that closed Reeb orbits of arbitrary multiplicity `k : ℕ+` exist and satisfy
`IsStableHamiltonian.finite_closedOrbit_period_le` on `AddCircle p`. -/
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

/-! ### The linearized Reeb return map -/

namespace TauCeti.SmoothForm

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {α : SmoothForm I M ℝ 1}

namespace IsContactForm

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

end IsContactForm

end TauCeti.SmoothForm

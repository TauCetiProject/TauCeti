/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Torus
public import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The first homology of a regular Liouville component is its period lattice

Let `σ` be a symplectic form on a boundaryless manifold `M` of dimension `2 |ι|`, and let
`F : M → (ι → ℝ)` be a smooth family of pairwise Poisson-commuting functions with complete
Hamiltonian vector fields, generating the Hamiltonian flow action `v • y` of `ι → ℝ` on `M`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`). Let `L` be the connected component of
a point `x` in its level `F⁻¹(F x)`, and suppose every point of `L` is a regular point of `F`. The
orbit map `v ↦ v • x` identifies `L` with the quotient of `ι → ℝ` by the stabilizer `Λ` of `x`, the
group of periods of `x` (`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowStabilizer`), and `Λ` is
discrete.

This file identifies the first integral singular homology of `L` with `Λ`,

`H₁(L; ℤ) ≃ₗ[ℤ] Λ`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`).

The class of a loop `γ` in `L`, at any base point, goes to `Γ 1 - Γ 0` for any continuous lift
`Γ : [0, 1] → ι → ℝ` of `γ` through the orbit map, `Γ t • x = γ t`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_loopClass`). In particular a
period `λ ∈ Λ` corresponds to the class of the closed orbit `t ↦ (t λ) • x`, `t ∈ [0, 1]`, of the
flow of `∑ i, λᵢ X_{Fᵢ}` (`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowPeriodLoop`): with this
orientation, the cycles of the flows along a `ℤ`-basis of the period lattice form a `ℤ`-basis of
`H₁(L; ℤ)`, and the lattice of periods of a Liouville torus is its first homology group. When `L` is
compact it is a Liouville torus, `Λ` is a full lattice and `H₁(L; ℤ)` has rank `|ι|`
(`TauCeti.SmoothTwoForm.IsSymplectic.finrank_hamiltonianFlowFirstHomology`).

The identification is the composite of the homeomorphism `(ι → ℝ) / Λ ≃ₜ L` of the Liouville–Arnold
theorem, read on the orbit space of translation by `Λ`
(`TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`), with
the computation `AddSubgroup.orbitRelQuotientFirstHomologyEquiv` of the first homology of the
quotient of a simply connected group by a discrete subgroup. Singular chains with integer
coefficients are defined on spaces in the lowest universe, so `M` and `ι` are types in `Type`.

## Main definitions

All in the namespace `TauCeti.SmoothTwoForm.IsSymplectic`:

* `orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`: the homeomorphism from the orbit space of
  translation by `Λ` onto `L`, `[v] ↦ v • x`.
* `hamiltonianFlowFirstHomologyEquiv`: the isomorphism `H₁(L; ℤ) ≃ₗ[ℤ] Λ`.
* `hamiltonianFlowPeriodLoop`: the closed orbit `t ↦ (t λ) • x` of a period `λ`, a loop in `L`.

## Main results

* `hamiltonianFlowFirstHomologyEquiv_loopClass`: the class of a loop is the displacement of a lift.
* `hamiltonianFlowFirstHomologyEquiv_symm_apply`: a period is the class of its closed orbit.
* `finrank_hamiltonianFlowFirstHomology`: the first homology of a compact regular component has
  rank `|ι|`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 50 (the cycles of the invariant tori and the action
  variables).
* J. J. Duistermaat, *On global action-angle coordinates*, Communications on Pure and Applied
  Mathematics 33 (1980), 687–706, Section 1 (the period lattice as the first homology of the
  fibres).
* A. Hatcher, *Algebraic Topology*, Theorem 2A.1 for the Hurewicz isomorphism in degree one.
-/

public section

noncomputable section

open Function Set Module
open scoped ContDiff Manifold
open TauCeti.HurewiczOne

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M] [I.Boundaryless]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))
  {x : M}

include hσ hF hcomm hc

/-- **A regular component is the orbit space of translation by its periods.** On a manifold of
dimension `2 · |ι|`, if every point of the connected component `L` of `x` in its level `F⁻¹(F x)`
is a regular point of `F`, the orbit map `v ↦ v • x` descends to a homeomorphism from the orbit
space of translation by the stabilizer `Λ` of `x` onto `L`
(`coe_orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk`, in the same namespace).
This is `TauCeti.SmoothTwoForm.IsSymplectic.quotientHamiltonianFlowStabilizerHomeomorph`, read on
`AddAction.orbitRel.Quotient Λ (ι → ℝ)` rather than on the quotient group `(ι → ℝ) ⧸ Λ`. -/
def orbitRelQuotientHamiltonianFlowStabilizerHomeomorph (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    AddAction.orbitRel.Quotient (hσ.hamiltonianFlowStabilizer hF hcomm hc x) (ι → ℝ) ≃ₜ
      connectedComponentIn (F ⁻¹' {F x}) x :=
  (Topology.IsQuotientMap.addOrbitRelQuotientHomeomorph
      (QuotientAddGroup.isQuotientMap_mk (hσ.hamiltonianFlowStabilizer hF hcomm hc x)) fun v w ↦ by
        rw [QuotientAddGroup.eq, AddAction.mem_orbit_iff]
        constructor
        · intro h
          exact ⟨⟨-w + v, by simpa using neg_mem h⟩, by simp⟩
        · rintro ⟨l, rfl⟩
          simp [AddSubgroup.vadd_def]).trans
    (hσ.quotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg)

/-- `TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph` sends
the orbit of `v` to `v • x`. -/
@[simp]
theorem coe_orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (v : ι → ℝ) :
    (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg
        (_root_.Quotient.mk (AddAction.orbitRel (hσ.hamiltonianFlowStabilizer hF hcomm hc x) _) v) :
          M) =
      (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x := by
  rw [orbitRelQuotientHamiltonianFlowStabilizerHomeomorph, Homeomorph.trans_apply,
    Topology.IsQuotientMap.addOrbitRelQuotientHomeomorph_mk,
    coe_quotientHamiltonianFlowStabilizerHomeomorph_mk]

/-- **The first homology of a regular component is its period lattice.** On a manifold of dimension
`2 · |ι|`, if every point of the connected component `L` of `x` in its level `F⁻¹(F x)` is a regular
point of `F`, the first singular homology group of `L` with integer coefficients is the stabilizer
`Λ` of `x`, the group of periods of `x` under the Hamiltonian flow action. The class of a loop goes
to the displacement of its lifts through the orbit map
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_loopClass`). -/
def hamiltonianFlowFirstHomologyEquiv (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    ((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1 ≃ₗ[ℤ]
      hσ.hamiltonianFlowStabilizer hF hcomm hc x :=
  haveI := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn rfl))
  -- As in `TauCeti.lieExpFirstHomologyEquiv`, the homology groups are written as
  -- `((singularChains ℤ).obj X).homology 1` rather than through `singularHomologyFunctor`, the form
  -- used by `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`.
  LinearEquiv.trans
    (M₁ := ((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1)
    (M₂ := ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x) (ι → ℝ)))).homology 1)
    ((hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim
      hreg).toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) 1).symm.toLinearEquiv
    (hσ.hamiltonianFlowStabilizer hF hcomm hc x).orbitRelQuotientFirstHomologyEquiv

/-- `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv` moves a class to the
orbit space along the inverse of
`TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph` and
applies `AddSubgroup.orbitRelQuotientFirstHomologyEquiv` there. -/
private theorem hamiltonianFlowFirstHomologyEquiv_apply (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)]
    (c : ((singularChains ℤ).obj
      (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1) :
    hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg c =
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x).orbitRelQuotientFirstHomologyEquiv
        (ContinuousMap.singularHomologyMap ℤ 1
          (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim
            hreg).symm.toContinuousMap c) := by
  rw [hamiltonianFlowFirstHomologyEquiv]
  -- The composite is typed at `((singularChains ℤ).obj X).homology 1` while `singularHomologyIso`
  -- is typed at `singularHomologyFunctor`, so `rw` cannot match the lemmas about the composite and
  -- the iso; they are chained by `Eq.trans` instead.
  refine (LinearEquiv.trans_apply c).trans
    (congrArg _ ((CategoryTheory.Iso.toLinearEquiv_apply _ c).trans ?_))
  rw [CategoryTheory.Iso.symm_hom, ContinuousMap.HomotopyEquiv.singularHomologyIso_inv]
  -- The homotopy inverse `invFun` of `e.toHomotopyEquiv` is the continuous map `e.symm`.
  exact LinearMap.congr_fun
    (ContinuousMap.singularHomologyMap_eq_singularHomologyFunctor_map ℤ 1 _).symm c

/-- **Period displacement.** Under
`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`, the homology class of a
loop `γ` in the regular component `L` of `x`, at any base point, corresponds to `Γ 1 - Γ 0`, for
any continuous lift `Γ` of `γ` through the orbit map: `Γ t • x = γ t` for every `t`. -/
theorem hamiltonianFlowFirstHomologyEquiv_loopClass (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    {y : connectedComponentIn (F ⁻¹' {F x}) x} (γ : Path y y) (Γ : C(unitInterval, ι → ℝ))
    (hΓ : ∀ t, (hσ.hamiltonianFlowAction hF hcomm hc (Γ t)).toMul x = γ t) :
    (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (H₁AddEquivHomology ℤ (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
          (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x)) γ)) :
          ι → ℝ) = Γ 1 - Γ 0 := by
  have := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn rfl))
  rw [hamiltonianFlowFirstHomologyEquiv_apply, ContinuousMap.singularHomologyMap_loopClass]
  refine AddSubgroup.orbitRelQuotientFirstHomologyEquiv_loopClass _ _ Γ (funext fun t ↦ ?_)
  rw [comp_apply, Path.map_coe, comp_apply]
  exact (Homeomorph.eq_symm_apply _).2 <| Subtype.ext <| by
    rw [coe_orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk, hΓ]

/-- **The closed orbit of a period.** For a period `λ` of `x`, an element of the stabilizer of `x`
under the Hamiltonian flow action, the loop `t ↦ (t λ) • x`, `t ∈ [0, 1]`, in the connected
component of `x` in its level: the orbit of `x` under the flow of `∑ i, λᵢ X_{Fᵢ}` for times
`0 ≤ t ≤ 1`, which closes up because `λ • x = x`. -/
def hamiltonianFlowPeriodLoop (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    Path (⟨x, mem_connectedComponentIn rfl⟩ : connectedComponentIn (F ⁻¹' {F x}) x)
      ⟨x, mem_connectedComponentIn rfl⟩ where
  toFun t := ⟨(hσ.hamiltonianFlowAction hF hcomm hc ((t : ℝ) • (l : ι → ℝ))).toMul x,
    hσ.hamiltonianFlowAction_apply_mem_connectedComponentIn hF hcomm hc x _⟩
  continuous_toFun := ((hσ.continuous_hamiltonianFlowAction_apply hF hcomm hc x).comp
    (continuous_subtypeVal.smul continuous_const)).subtype_mk _
  source' := by
    ext
    simp
  target' := by
    ext
    simp only [Set.Icc.coe_one, one_smul]
    exact (hσ.mem_hamiltonianFlowStabilizer hF hcomm hc).1 l.property

/-- The closed orbit of a period `λ` at time `t` is `(t λ) • x`. -/
@[simp]
theorem coe_hamiltonianFlowPeriodLoop_apply (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x)
    (t : unitInterval) :
    (hσ.hamiltonianFlowPeriodLoop hF hcomm hc l t : M) =
      (hσ.hamiltonianFlowAction hF hcomm hc ((t : ℝ) • (l : ι → ℝ))).toMul x :=
  (rfl)

/-- **A period is the class of its closed orbit.** Under
`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`, the class of the closed
orbit `t ↦ (t λ) • x` of a period `λ` corresponds to `λ`. -/
theorem hamiltonianFlowFirstHomologyEquiv_hamiltonianFlowPeriodLoop
    (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (H₁AddEquivHomology ℤ (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
          (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
            (hσ.hamiltonianFlowPeriodLoop hF hcomm hc l))) = l := by
  refine Subtype.ext ((hσ.hamiltonianFlowFirstHomologyEquiv_loopClass hF hcomm hc hdim hreg _
    ⟨fun t ↦ (t : ℝ) • (l : ι → ℝ), by fun_prop⟩ fun t ↦ ?_).trans ?_)
  · exact (hσ.coe_hamiltonianFlowPeriodLoop_apply hF hcomm hc l t).symm
  · simp

/-- The inverse of `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv` sends a
period `λ` to the class of its closed orbit `t ↦ (t λ) • x`. So the closed orbits of the periods
along a `ℤ`-basis of the stabilizer form a `ℤ`-basis of the first homology of the component. -/
theorem hamiltonianFlowFirstHomologyEquiv_symm_apply (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg).symm l =
      H₁AddEquivHomology ℤ (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
        (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
          (hσ.hamiltonianFlowPeriodLoop hF hcomm hc l)) := by
  rw [LinearEquiv.symm_apply_eq, hamiltonianFlowFirstHomologyEquiv_hamiltonianFlowPeriodLoop]

/-- **The first homology of a compact regular component has rank `|ι|`.** On a manifold of
dimension `2 · |ι|`, if the connected component `L` of `x` in its level `F⁻¹(F x)` is compact and
consists of regular points of `F`, then `H₁(L; ℤ)` has rank `|ι|`: it is isomorphic to the period
lattice of `x`, a full lattice in `ι → ℝ`. -/
theorem finrank_hamiltonianFlowFirstHomology (hdim : 2 * Fintype.card ι = finrank ℝ E)
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (hK : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    finrank ℤ (((singularChains ℤ).obj
      (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1) = Fintype.card ι := by
  have : DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule :=
    hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
      (hreg x (mem_connectedComponentIn rfl))
  have : IsZLattice ℝ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule :=
    ⟨hσ.span_hamiltonianFlowStabilizer_eq_top hF hcomm hc hreg hdim hK⟩
  rw [(hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg).finrank_eq]
  exact (ZLattice.rank ℝ (hσ.hamiltonianFlowStabilizer hF hcomm hc x).toIntSubmodule).trans
    (finrank_fintype_fun_eq_card ℝ)

end IsSymplectic

end SmoothTwoForm

end TauCeti

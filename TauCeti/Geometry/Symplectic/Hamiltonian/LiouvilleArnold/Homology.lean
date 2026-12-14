/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Convex.Contractible
public import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance
public import TauCeti.AlgebraicTopology.Singular.Torus.Lattice
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Arnold
public import TauCeti.Topology.Algebra.GroupAction.Quotient

import TauCeti.Geometry.Symplectic.Hamiltonian.LiouvilleArnold.Torus

/-!
# The first homology of a regular Liouville torus is its period lattice

Let `σ` be a symplectic form on a boundaryless manifold `M` of dimension `2n`, and let
`F : M → (ι → ℝ)`, `|ι| = n`, be a smooth family of pairwise Poisson-commuting functions with
complete Hamiltonian vector fields. Their flows generate an action `v • y` of `ι → ℝ` on `M`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowAction`). Let `L` be the connected component
of `x` in its level `F⁻¹(F x)`, and suppose every point of `L` is a regular point of `F`. Then the
stabilizer `Λ` of `x` is discrete and the orbit map `v ↦ v • x` identifies `(ι → ℝ) / Λ` with `L`
(`TauCeti.SmoothTwoForm.IsSymplectic.quotientHamiltonianFlowStabilizerHomeomorph`). This file
identifies the first integral singular homology of `L` with `Λ`:

`H₁(L; ℤ) ≃ₗ[ℤ] Λ`
(`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`).

The orbit map descends to a homeomorphism from the orbit space of translation by `Λ` onto `L`
(`TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`); this
orbit space is the model of `(ι → ℝ) / Λ` on which `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`
computes first homology, and the isomorphism is that computation transported along the
homeomorphism. The construction follows the one of `TauCeti.lieExpFirstHomologyEquiv` for the
first homology of a connected commutative Lie group, with the orbit map of the flow action in
place of the exponential.

The class of a loop `γ` in `L` goes to `Γ 1 - Γ 0` for any continuous `Γ : [0, 1] → ι → ℝ` with
`γ t = Γ t • x` (`hamiltonianFlowFirstHomologyEquiv_loopClass`, in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`). In particular each period `l ∈ Λ` is the class of its
*period loop* `t ↦ (t l) • x`, which flows along the joint Hamiltonian flow for the time vector
`l` and returns to `x` (`TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowPeriodLoop`,
`hamiltonianFlowFirstHomologyEquiv_symm_apply`). So the classes of the period loops of a basis of
`Λ` form a basis of `H₁(L; ℤ)`. When `L` is compact, `Λ` is a full lattice of rank `n`
(`TauCeti.SmoothTwoForm.IsSymplectic.finrank_hamiltonianFlowStabilizer`), and `H₁(L; ℤ)` has
rank `n` (`finrank_hamiltonianFlowFirstHomology`, in the namespace
`TauCeti.SmoothTwoForm.IsSymplectic`): the homology half of the Liouville–Arnold theorem.

Through this identification a first homology class of a fibre of an integrable system is a period
of the flow action, so classes in different fibres can be compared through the period lattices.

Singular chains with integer coefficients are defined on spaces in the lowest universe, so `M` and
`ι` are types in `Type`.

## Main declarations

* `TauCeti.SmoothTwoForm.IsSymplectic.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`: the
  homeomorphism from the orbit space of translation by `Λ` onto `L`, `[v] ↦ v • x`.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv`: the isomorphism
  `H₁(L; ℤ) ≃ₗ[ℤ] Λ`.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_singularHomologyMap`: on
  classes carried from the orbit space, the isomorphism is
  `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_loopClass`: the period
  displacement of a loop written through the flow action.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowPeriodLoop`: the loop `t ↦ (t l) • x` of a
  period `l`.
* `TauCeti.SmoothTwoForm.IsSymplectic.hamiltonianFlowFirstHomologyEquiv_symm_apply`: a period is
  the class of its period loop.
* `TauCeti.SmoothTwoForm.IsSymplectic.finrank_hamiltonianFlowFirstHomology`: for compact `L`, the
  first homology has rank `n`.

## References

* V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd ed., Graduate Texts in
  Mathematics 60, Springer, 1989, Section 49 (compact connected regular levels are tori).
* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the period lattice and the homology of the Liouville tori).
* A. Hatcher, *Algebraic Topology*, Theorem 2A.1 for the Hurewicz isomorphism in degree one.
-/

public section

noncomputable section

open Set Module TauCeti.HurewiczOne
open scoped Manifold ContDiff

namespace TauCeti

namespace SmoothTwoForm

namespace IsSymplectic

variable {E H : Type*} {M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [BoundarylessManifold I M]
  {σ : SmoothTwoForm I M} (hσ : σ.IsSymplectic)
  {ι : Type} [Fintype ι] {F : M → ι → ℝ} (hF : ContMDiff I 𝓘(ℝ, ι → ℝ) ∞ F)
  (hcomm : ∀ i j x, σ.poissonBracket (F · i) (F · j) x = 0)
  (hc : ∀ i, IsCompleteVectorField (σ.hamiltonianVectorField (F · i)))

include hσ hF hcomm hc

/-! ### The orbit space of translation by the stabilizer -/

/-- Two vectors move `x` to the same point exactly when they lie in one orbit of translation by
the stabilizer of `x`. -/
private theorem hamiltonianFlowAction_apply_eq_iff_mem_orbit {x : M} (v w : ι → ℝ) :
    (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x =
        (hσ.hamiltonianFlowAction hF hcomm hc w).toMul x ↔
      v ∈ AddAction.orbit (hσ.hamiltonianFlowStabilizer hF hcomm hc x) w := by
  rw [AddAction.mem_orbit_iff, hσ.hamiltonianFlowAction_apply_eq_iff hF hcomm hc]
  constructor
  · intro h
    refine ⟨⟨v - w, ?_⟩, by rw [AddSubgroup.vadd_def, vadd_eq_add, sub_add_cancel]⟩
    simpa only [neg_add_eq_sub, neg_sub] using neg_mem h
  · rintro ⟨l, rfl⟩
    simpa only [AddSubgroup.vadd_def, vadd_eq_add, neg_add_rev, neg_add_cancel_comm] using
      neg_mem l.property

/-- **A regular connected component of a level is the orbit space of translation by the
stabilizer.** On a manifold of dimension `2 · |ι|`, if every point of the connected component `L`
of `x` in its level `F⁻¹(F x)` is a regular point of `F`, the orbit map `v ↦ v • x` descends to a
homeomorphism from the orbit space of the translation action of the stabilizer `Λ` of `x` on
`ι → ℝ` onto `L` (`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk`). This orbit space is
the model of `(ι → ℝ) / Λ` used by `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
def orbitRelQuotientHamiltonianFlowStabilizerHomeomorph (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    AddAction.orbitRel.Quotient (hσ.hamiltonianFlowStabilizer hF hcomm hc x) (ι → ℝ) ≃ₜ
      connectedComponentIn (F ⁻¹' {F x}) x :=
  -- The orbit map onto `L` is the quotient map `ι → ℝ → (ι → ℝ) ⧸ Λ` followed by the
  -- homeomorphism of `(ι → ℝ) ⧸ Λ` with `L`.
  ((hσ.quotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg).isQuotientMap.comp
      (QuotientAddGroup.isQuotientMap_mk _)).addOrbitRelQuotientHomeomorph
    fun v w ↦ by
      rw [Function.comp_apply, Function.comp_apply, Subtype.ext_iff,
        coe_quotientHamiltonianFlowStabilizerHomeomorph_mk,
        coe_quotientHamiltonianFlowStabilizerHomeomorph_mk]
      exact hσ.hamiltonianFlowAction_apply_eq_iff_mem_orbit hF hcomm hc v w

/-- `orbitRelQuotientHamiltonianFlowStabilizerHomeomorph` sends the orbit of `v` to `v • x`. -/
@[simp]
theorem coe_orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (v : ι → ℝ) :
    (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim hreg
        (Quotient.mk _ v) : M) =
      (hσ.hamiltonianFlowAction hF hcomm hc v).toMul x := by
  rw [orbitRelQuotientHamiltonianFlowStabilizerHomeomorph,
    Topology.IsQuotientMap.addOrbitRelQuotientHomeomorph_mk, Function.comp_apply,
    coe_quotientHamiltonianFlowStabilizerHomeomorph_mk]

/-! ### First homology -/

/-- **The first homology of a regular Liouville torus is its period lattice.** On a manifold of
dimension `2 · |ι|`, if every point of the connected component `L` of `x` in its level `F⁻¹(F x)`
is a regular point of `F`, the first singular homology of `L` with integer coefficients is the
stabilizer `Λ` of `x` under the Hamiltonian flow action. It is first homology transported along
`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph` to the orbit space of translation by `Λ`,
where `AddSubgroup.orbitRelQuotientFirstHomologyEquiv` identifies it with `Λ`. The stabilizer of a
regular point is discrete (`discreteTopology_hamiltonianFlowStabilizer`), which supplies the
discreteness hypothesis of `AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
def hamiltonianFlowFirstHomologyEquiv (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y) :
    ((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1 ≃ₗ[ℤ]
      hσ.hamiltonianFlowStabilizer hF hcomm hc x :=
  haveI := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn (mem_singleton _)))
  LinearEquiv.trans
    ((hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim
      hreg).toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℤ ℤ) 1).symm.toLinearEquiv
    (hσ.hamiltonianFlowStabilizer hF hcomm hc x).orbitRelQuotientFirstHomologyEquiv

/-- `hamiltonianFlowFirstHomologyEquiv` moves a class to the orbit space along the inverse of
`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph` and applies
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv` there. The right-hand side needs the stabilizer
to be discrete, which `discreteTopology_hamiltonianFlowStabilizer` derives from `hreg`. -/
theorem hamiltonianFlowFirstHomologyEquiv_apply (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)]
    (c : ((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1) :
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

/-- On a class carried from the orbit space by
`orbitRelQuotientHamiltonianFlowStabilizerHomeomorph`, `hamiltonianFlowFirstHomologyEquiv` is
`AddSubgroup.orbitRelQuotientFirstHomologyEquiv`. -/
@[simp]
theorem hamiltonianFlowFirstHomologyEquiv_singularHomologyMap
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    [DiscreteTopology (hσ.hamiltonianFlowStabilizer hF hcomm hc x)]
    (c : ((singularChains ℤ).obj (TopCat.of (AddAction.orbitRel.Quotient
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x) (ι → ℝ)))).homology 1) :
    hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (ContinuousMap.singularHomologyMap ℤ 1
          (hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim
            hreg).toContinuousMap c) =
      (hσ.hamiltonianFlowStabilizer hF hcomm hc x).orbitRelQuotientFirstHomologyEquiv c := by
  rw [hamiltonianFlowFirstHomologyEquiv_apply, ← ContinuousMap.singularHomologyMap_comp,
    Homeomorph.symm_comp_toContinuousMap, ContinuousMap.singularHomologyMap_id]

/-- **Period displacement.** The homology class of a loop `γ` in the regular component `L` of `x`
corresponds to `Γ 1 - Γ 0`, for any continuous `Γ : [0, 1] → ι → ℝ` with `γ t = Γ t • x`. -/
theorem hamiltonianFlowFirstHomologyEquiv_loopClass (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    {y : connectedComponentIn (F ⁻¹' {F x}) x} (γ : Path y y) (Γ : C(unitInterval, ι → ℝ))
    (hΓ : ∀ t, (hσ.hamiltonianFlowAction hF hcomm hc (Γ t)).toMul x = γ t) :
    (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x)) γ)) :
          ι → ℝ) = Γ 1 - Γ 0 := by
  have := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn (mem_singleton _)))
  rw [hamiltonianFlowFirstHomologyEquiv_apply, ContinuousMap.singularHomologyMap_loopClass]
  refine AddSubgroup.orbitRelQuotientFirstHomologyEquiv_loopClass _ _ Γ (funext fun t ↦ ?_)
  -- The lift of the transported loop is the orbit of `Γ t`, which the homeomorphism sends to
  -- `γ t`.
  refine ((hσ.orbitRelQuotientHamiltonianFlowStabilizerHomeomorph hF hcomm hc hdim
    hreg).symm_apply_eq.2 (Subtype.ext ?_)).symm
  rw [Function.comp_apply, coe_orbitRelQuotientHamiltonianFlowStabilizerHomeomorph_mk, hΓ]

/-! ### Period loops -/

/-- The **period loop** of a period `l` of `x`: the loop `t ↦ (t l) • x`, `0 ≤ t ≤ 1`, in the
connected component `L` of `x` in its level, which follows the joint Hamiltonian flow for the time
vector `t l` and returns to `x` at `t = 1` because `l` lies in the stabilizer of `x`. Its homology
class is `l` (`hamiltonianFlowFirstHomologyEquiv_symm_apply`). -/
def hamiltonianFlowPeriodLoop (x : M) (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    Path (⟨x, mem_connectedComponentIn (mem_singleton _)⟩ : connectedComponentIn (F ⁻¹' {F x}) x)
      ⟨x, mem_connectedComponentIn (mem_singleton _)⟩ where
  toFun t := ⟨(hσ.hamiltonianFlowAction hF hcomm hc ((t : ℝ) • (l : ι → ℝ))).toMul x,
    hσ.hamiltonianFlowAction_apply_mem_connectedComponentIn hF hcomm hc x _⟩
  continuous_toFun :=
    ((hσ.continuous_hamiltonianFlowAction_apply hF hcomm hc x).comp
      (continuous_subtypeVal.smul continuous_const)).subtype_mk _
  source' := Subtype.ext (by
    simp only [Icc.coe_zero, zero_smul, hσ.hamiltonianFlowAction_zero_apply hF hcomm hc])
  target' := Subtype.ext (by
    simp only [Icc.coe_one, one_smul]
    exact (hσ.mem_hamiltonianFlowStabilizer hF hcomm hc).1 l.property)

@[simp]
theorem coe_hamiltonianFlowPeriodLoop_apply (x : M)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) (t : unitInterval) :
    (hσ.hamiltonianFlowPeriodLoop hF hcomm hc x l t : M) =
      (hσ.hamiltonianFlowAction hF hcomm hc ((t : ℝ) • (l : ι → ℝ))).toMul x :=
  (rfl)

/-- The class of the period loop of `l` corresponds to `l`. -/
theorem hamiltonianFlowFirstHomologyEquiv_hamiltonianFlowPeriodLoop
    (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg
        (H₁AddEquivHomology ℤ _
          (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
            (hσ.hamiltonianFlowPeriodLoop hF hcomm hc x l))) = l := by
  refine Subtype.ext ((hσ.hamiltonianFlowFirstHomologyEquiv_loopClass hF hcomm hc hdim hreg _
    ⟨fun t ↦ (t : ℝ) • (l : ι → ℝ), continuous_subtypeVal.smul continuous_const⟩
    fun t ↦ rfl).trans ?_)
  simp

/-- **A period is the class of its period loop.** The inverse of
`hamiltonianFlowFirstHomologyEquiv` sends a period `l` of `x` to the class of the loop
`t ↦ (t l) • x`. -/
theorem hamiltonianFlowFirstHomologyEquiv_symm_apply (hdim : 2 * Fintype.card ι = finrank ℝ E)
    {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (l : hσ.hamiltonianFlowStabilizer hF hcomm hc x) :
    (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg).symm l =
      H₁AddEquivHomology ℤ _
        (loopClass ℤ (X := TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))
          (hσ.hamiltonianFlowPeriodLoop hF hcomm hc x l)) := by
  rw [LinearEquiv.symm_apply_eq, hamiltonianFlowFirstHomologyEquiv_hamiltonianFlowPeriodLoop]

/-- **The first homology of a compact regular Liouville torus has rank `n`.** On a manifold of
dimension `2 · |ι|`, if the connected component `L` of `x` in its level `F⁻¹(F x)` is compact and
consists of regular points of `F`, then `H₁(L; ℤ)` has rank `|ι|`. -/
theorem finrank_hamiltonianFlowFirstHomology (hdim : 2 * Fintype.card ι = finrank ℝ E) {x : M}
    (hreg : ∀ y ∈ connectedComponentIn (F ⁻¹' {F x}) x, IsRegularPoint I 𝓘(ℝ, ι → ℝ) F y)
    (hL : IsCompact (connectedComponentIn (F ⁻¹' {F x}) x)) :
    finrank ℤ
        (((singularChains ℤ).obj (TopCat.of (connectedComponentIn (F ⁻¹' {F x}) x))).homology 1) =
      Fintype.card ι :=
  have := hσ.discreteTopology_hamiltonianFlowStabilizer hF hcomm hc
    (hreg x (mem_connectedComponentIn (mem_singleton _)))
  (hσ.hamiltonianFlowFirstHomologyEquiv hF hcomm hc hdim hreg).finrank_eq.trans
    (hσ.finrank_hamiltonianFlowStabilizer hF hcomm hc hdim hreg hL)

end IsSymplectic

end SmoothTwoForm

end TauCeti

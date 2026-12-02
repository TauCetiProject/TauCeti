/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.ModPresheaf
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Section
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Lagrangian class of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`, and let `s` be a smooth section of `π`, with section map
`Φ_s : T*B → M`, `Φ_s(ξ) = (-ξ) • s(b)`. Duistermaat's Lagrangian class of `π` lives in the first
Čech cohomology of the sheaf `Z¹/Λ` of closed one-forms modulo the period lattice
(`TauCeti.closedFormModPresheaf J Λ`), and it is the obstruction to a global Lagrangian section.
This file realizes it, relative to the section `s`, as a Čech one-cocycle; that it is the
obstruction is proved with the section-free torsor cocycle.

Choose an open cover `(U i)` of `B` and smooth one-forms `α i` with `dα i = s^* σ` on `U i`, as
the Poincaré lemma allows near every point (`TauCeti.exists_primitiveCover`). Then
`s_i = Φ_s ∘ α i` is a Lagrangian section of `π` over `U i`
(`IsLagrangianTorusFibration.mpullback_sectionMapGraph`), and on `U i ∩ U j` the section `s_j` is
`s_i` moved by the closed one-form `α j - α i`
(`IsLagrangianTorusFibration.sectionMapGraph_sectionMapGraph`). The classes `[α j - α i]` modulo
the period lattice form the primitive cocycle of `s^* σ` (`TauCeti.primitiveCocycle`), the torsor
cocycle of the local Lagrangian sections `s_i`. Its class does not depend on the choice of the
primitives (`TauCeti.toHomology_primitiveCocycle_eq`). It is the image of the class of `s^* σ` in
`H¹(U; Z¹)` under the projection `Z¹ → Z¹/Λ` (`TauCeti.homologyMap_toHomology_primitiveCocycle`),
and it only depends on the de Rham class of `s^* σ`
(`TauCeti.toHomology_primitiveCocycle_eq_of_sub_mem_exactForms`); the class of `s^* σ` in
`H¹(U; Z¹)` vanishes exactly when `s^* σ` is exact
(`TauCeti.toHomology_primitiveCocycle_bot_eq_zero_iff`). The surjectivity of
`H²_dR(B) → H¹(U; Z¹)` is not formalized here.

**The class does not depend on the section `s`**
(`IsLagrangianTorusFibration.exists_d₀₁_eq_primitiveCochain_sub_of_section`,
`IsLagrangianTorusFibration.toHomology_primitiveCocycle_eq_of_section`). A second smooth section
`s'` is locally the section `s` moved by a one-form `a` with `da = s^* σ - s'^* σ`, and globally
`s' = Φ_s ∘ ξ` for a family of covectors `ξ`, unique modulo `Λ`. So if `α' i` are primitives of
`s'^* σ` on the same cover, the classes `[α i - α' i - ξ]` are sections of `Z¹/Λ` over the `U i`,
whose coboundary is the difference of the two primitive cocycles. On a given cover, the Lagrangian
class can thus be computed with any smooth section of `π`.

**A Lagrangian section makes the primitive cocycle a coboundary**
(`IsLagrangianTorusFibration.exists_d₀₁_eq_primitiveCochain_of_isLagrangianMap`): if `s'` is a
smooth Lagrangian section, its primitives are zero, and the coboundary above is the primitive
cocycle of `s^* σ`. The converse, that `π` has a smooth Lagrangian section exactly when the
primitive cocycle is a coboundary, and that its class vanishes exactly when `π` is
symplectomorphic over `B` to its model `T*B/Λ`, are deduced from the section-free torsor cocycle
in `TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Torsor`, of which the
primitive cocycle is a special case.

This file treats fibrations having a smooth section, which serves as the reference for the local
Lagrangian sections; the comparison with the Chern class is not treated here.

## Main results

* `IsLagrangianTorusFibration.toHomology_primitiveCocycle_eq_of_section`: the primitive cocycles
  of `s^* σ` and `s'^* σ` for two smooth sections `s` and `s'` have the same class.
* `IsLagrangianTorusFibration.exists_d₀₁_eq_primitiveCochain_of_isLagrangianMap`: a smooth
  Lagrangian section makes the primitive cochain of `s^* σ` a coboundary.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Lagrangian class as the obstruction to a Lagrangian section).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2 (the Lagrangian class of a section, through `s^* σ`).
-/

public section

noncomputable section

open Bundle (TotalSpace)
open CategoryTheory Opposite TopologicalSpace Function Set Filter
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti.SmoothTwoForm.IsNondegenerate

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}

namespace IsLagrangianTorusFibration

variable [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed) {s : B → M}
  (hs : ∀ b, π (s b) = b) (hsm : ContMDiff J I ∞ s)

/-- Near a point where a smooth map `s'` is the section moved by a one-form `a`, it pulls `σ`
back to `s^* σ - da` there. -/
private theorem mpullback_apply_of_eventuallyEq_sectionMapGraph {s' : B → M}
    (hs'm : ContMDiff J I ∞ s') {a : SmoothForm J B ℝ 1} {y : B}
    (hy : s' =ᶠ[𝓝 y] h.sectionMapGraph hσc hs a) :
    (SmoothForm.mpullback s' hs'm σ).val y =
      (SmoothForm.mpullback s hsm σ).val y - (mextDerivₗ J 1 a).val y := by
  rw [SmoothForm.coe_mpullback, hy.mpullback_eq, ← SmoothForm.coe_mpullback _
    (h.contMDiff_sectionMapGraph hσc hs hsm a), h.mpullback_sectionMapGraph hσc hs hsm,
    AddSubgroupClass.coe_sub, Pi.sub_apply]

include hsm in
/-- **A smooth section is locally the section moved by a one-form `a`**: near every point `b`, a
smooth section `s'` is `Φ_s ∘ a` for a smooth one-form `a` on `B` whose exterior derivative is
`s^* σ - s'^* σ` near `b`. -/
private theorem exists_eventually_sectionMapGraph_eq {s' : B → M} (hs'm : ContMDiff J I ∞ s')
    (hs' : ∀ b, π (s' b) = b) (b : B) :
    ∃ a : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y ∧
      (mextDerivₗ J 1 a).val y =
        (SmoothForm.mpullback s hsm σ).val y - (SmoothForm.mpullback s' hs'm σ).val y := by
  -- Lift `s'` near `b` through the local diffeomorphism `Φ_s`, and extend the lift by a bump.
  obtain ⟨W, -, hWo, hbW, c, hc, hcW⟩ := h.exists_contMDiffOn_sectionMap_eq hσc hs hsm isOpen_univ
    hs'm.contMDiffOn (fun y _ ↦ hs' y) (mem_univ b)
  have hcmk : ∀ y ∈ W, TotalSpace.mk' (F →L[ℝ] ℝ) y ((c y).snd : TangentSpace J y →L[ℝ] ℝ) = c y :=
    fun y hy ↦ TotalSpace.ext (hcW y hy).1.symm HEq.rfl
  obtain ⟨t, ha, -, -⟩ := ContMDiffSection.exists_eventuallyEq_isCompact_tsupport_subset
    (V := fun y : B ↦ TangentSpace J y →L[ℝ] ℝ) (s := fun y ↦ (c y).snd) isCompact_singleton
    (by rw [nhdsSet_singleton]; exact hWo.mem_nhds hbW) (hc.congr hcmk)
  rw [nhdsSet_singleton] at ha
  obtain ⟨a, rfl⟩ := SmoothForm.degreeOneEquiv.surjective t
  -- Near `b`, the section moved by `a` is `s'`.
  have hga : ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y :=
    (ha.and (hWo.mem_nhds hbW)).mono fun y hy ↦ by
      rw [sectionMapGraph_apply, hy.1, hcmk y hy.2, (hcW y hy.2).2]
  refine ⟨a, (eventually_eventually_nhds.2 hga).mono
    fun y (hy : h.sectionMapGraph hσc hs a =ᶠ[𝓝 y] s') ↦ ⟨hy.self_of_nhds, ?_⟩⟩
  -- Like the moved section, `s'` pulls `σ` back to `s^* σ - da` at `y`.
  rw [h.mpullback_apply_of_eventuallyEq_sectionMapGraph hσc hs hsm hs'm hy.symm, sub_sub_cancel]

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}
  (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y)

include hs in
/-- **The primitive cochains of two sections differ by a coboundary.** Let `s'` be a second smooth
section of `π`, with smooth one-forms `α' i` such that `dα' i = s'^* σ` on `U i`. If
`s' = Φ_s ∘ ξ`, the classes `[α i - α' i - ξ]` on the `U i` are sections of `Z¹/Λ`, and their
coboundary is the difference of the primitive cochain `[α j - α i]` of `s^* σ` and the primitive
cochain `[α' j - α' i]` of `s'^* σ`. -/
theorem exists_d₀₁_eq_primitiveCochain_sub_of_section {s' : B → M} (hs'm : ContMDiff J I ∞ s')
    (hs' : ∀ b, π (s' b) = b) {α' : ι → SmoothForm J B ℝ 1}
    (hα' : ∀ i, ∀ y ∈ U i,
      (mextDerivₗ J 1 (α' i)).val y = (SmoothForm.mpullback s' hs'm σ).val y) :
    ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      primitiveCochain (h.periodLattice hσc) U α _ hα -
        primitiveCochain (h.periodLattice hσc) U α' _ hα' := by
  -- The period lattices, as subgroups of the cotangent spaces of `B`.
  set Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ) := h.periodLattice hσc
  -- The covectors `ξ y` with `Φ_s(ξ y) = s'(y)`.
  choose ξ hξ using fun y ↦ h.exists_sectionMap_mk_eq hσc hs (hs' y)
  -- Near each point, `ξ` is congruent modulo `Λ` to a one-form `a` with `da = s^* σ - s'^* σ`.
  have hloc (b : B) : ∃ a : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b,
      SmoothForm.degreeOneEquiv a y - ξ y ∈ Λ y ∧ (mextDerivₗ J 1 a).val y =
        (SmoothForm.mpullback s hsm σ).val y - (SmoothForm.mpullback s' hs'm σ).val y := by
    obtain ⟨a, ha⟩ := h.exists_eventually_sectionMapGraph_eq hσc hs hsm hs'm hs' b
    refine ⟨a, ha.mono fun y hy ↦ ⟨?_, hy.2⟩⟩
    exact (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs y _ _).1
      (((h.sectionMapGraph_apply hσc hs a y).symm.trans hy.1).trans (hξ y).symm)
  -- The classes `[α i - α' i - ξ]` on the `U i`.
  have hmem (i : ι) : (fun y : ((U i : Opens (TopCat.of B)) : Set B) ↦ QuotientAddGroup.mk
      (s := Λ y) (SmoothForm.degreeOneEquiv (α i - α' i) y - ξ y)) ∈
        closedFormModSections J Λ ((U i : Opens (TopCat.of B)) : Set B) := by
    refine mem_closedFormModSections_iff.2 fun b ↦ ?_
    -- On `U i`, the class of `α i - α' i - ξ` is near `b` the class of the closed form
    -- `α i - α' i - a`.
    obtain ⟨a, ha⟩ := hloc b
    refine ⟨α i - α' i - a, (ha.and ((U i).isOpen.mem_nhds b.property)).mono fun y hy ↦
      SmoothForm.mextDerivₗ_sub_apply_eq_zero ?_,
      (continuous_subtypeVal.tendsto b).eventually (p := fun z ↦
        QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv (α i - α' i) z - ξ z) =
          QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv (α i - α' i - a) z))
        (ha.mono fun y hy ↦ ?_)⟩
    · rw [SmoothForm.mextDerivₗ_sub_apply, hα i y hy.2, hα' i y hy.2, hy.1.2]
    -- `(α i - α' i - ξ) - (α i - α' i - a) = a - ξ`.
    rw [QuotientAddGroup.eq_iff_sub_mem, SmoothForm.degreeOneEquiv_sub_apply _ a,
      sub_sub_sub_cancel_left]
    exact hy.1
  let β : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i)) := fun i ↦
    closedFormModPresheaf.mk _ (hmem i)
  -- The coboundary of the classes `[α i - α' i - ξ]` is `[α j - α i] - [α' j - α' i]`.
  refine ⟨β, funext fun i ↦ funext fun j ↦ closedFormModPresheaf.ext fun y ↦ ?_⟩
  have h0 : (SmoothForm.degreeOneEquiv (α j - α' j) y - ξ y) -
      (SmoothForm.degreeOneEquiv (α i - α' i) y - ξ y) =
        SmoothForm.degreeOneEquiv (α j - α i) y - SmoothForm.degreeOneEquiv (α' j - α' i) y := by
    simp only [SmoothForm.degreeOneEquiv_sub_apply]
    abel
  rw [closedFormModPresheaf_d₀₁_apply]
  simp only [Pi.sub_apply, closedFormModPresheaf_sub_apply, primitiveCochain_apply, β,
    closedFormModPresheaf.val_mk, ← QuotientAddGroup.mk_sub, h0]

include hs in
/-- **A Lagrangian section makes the primitive cochain a coboundary.** If `s'` is a smooth
Lagrangian section of `π` and `s' = Φ_s ∘ ξ`, the classes `[α i - ξ]` on the `U i` are sections of
`Z¹/Λ`, and their coboundary is the primitive cochain `[α j - α i]` of `s^* σ`. -/
theorem exists_d₀₁_eq_primitiveCochain_of_isLagrangianMap {s' : B → M}
    (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b) (hL : hσ.IsLagrangianMap J s') :
    ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      primitiveCochain (h.periodLattice hσc) U α _ hα := by
  -- The zero forms are primitives of `s'^* σ = 0`, with zero primitive cochain.
  have h0 : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (0 : SmoothForm J B ℝ 1)).val y =
      (SmoothForm.mpullback s' hs'm σ).val y := fun _ _ _ ↦ by
    rw [(h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm).1 hL, map_zero]
  obtain ⟨β, hβ⟩ := h.exists_d₀₁_eq_primitiveCochain_sub_of_section hσc hs hsm hα hs'm hs' h0
  exact ⟨β, hβ.trans (sub_eq_self.2 (primitiveCochain_const _ _ h0))⟩

section Cohomology

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}

include hs in
/-- **The Lagrangian class does not depend on the section.** Let `s` and `s'` be smooth sections of
`π`, and let `α i` and `α' i` be local primitives of `s^* σ` and of `s'^* σ` on the same open cover
`(U i)`. Their primitive cocycles have the same class in the degree one Čech cohomology of the
cover with values in `Z¹/Λ`. -/
theorem toHomology_primitiveCocycle_eq_of_section
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y)
    {s' : B → M} (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b)
    {α' : ι → SmoothForm J B ℝ 1}
    (hα' : ∀ i, ∀ y ∈ U i,
      (mextDerivₗ J 1 (α' i)).val y = (SmoothForm.mpullback s' hs'm σ).val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα') := by
  rw [Topology.CechOne.toHomology_eq_iff]
  obtain ⟨β, hβ⟩ := h.exists_d₀₁_eq_primitiveCochain_sub_of_section hσc hs hsm hα hs'm hs' hα'
  exact ⟨β, hβ.trans (congrArg₂ (· - ·) (coe_primitiveCocycle _ hα).symm
    (coe_primitiveCocycle _ hα').symm)⟩

end Cohomology

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate

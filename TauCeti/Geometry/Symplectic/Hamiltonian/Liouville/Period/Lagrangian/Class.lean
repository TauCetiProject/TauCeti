/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Lagrangian class of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`, and let `s` be a smooth section of `π`, with section map
`Φ_s : T*B → M`, `Φ_s(ξ) = (-ξ) • s(b)`. Duistermaat's Lagrangian class of `π` lives in the first
Čech cohomology of the sheaf `Z¹/Λ` of closed one-forms modulo the period lattice
(`TauCeti.closedFormModPresheaf J Λ`), and it is the obstruction to a global Lagrangian section.
This
file realizes it as a Čech one-cocycle and proves that it is the obstruction.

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

**The Lagrangian class is the obstruction to a Lagrangian section**
(`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain`,
`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero`):
`π` has a smooth Lagrangian section exactly when the primitive cocycle is a coboundary.

* If `s'` is a smooth Lagrangian section, write `s'(b) = Φ_s(ξ_b)`. The classes `[α i - ξ]` on
  the `U i` are sections of `Z¹/Λ`: near every point `s'` lifts through the local diffeomorphism
  `Φ_s` to a smooth covector field, which a bump function extends to a one-form `a` with
  `Φ_s ∘ a = s'` nearby, so `da = s^* σ` there and `α i - a` is closed with the class of
  `α i - ξ`. Their coboundary is the primitive cocycle.
* Conversely, if the primitive cocycle is the coboundary of classes `β i`, the sections
  `Φ_s(α i - β i)` of `π` over the `U i` agree on overlaps. Near every point, `β i` is the class of
  a closed one-form `γ`, so they glue to a section which is `Φ_s ∘ (α i - γ)` nearby, hence smooth
  and Lagrangian.

Composed with the identification of fibrations having a Lagrangian section with the period torus
bundle (`IsLagrangianTorusFibration.exists_lagrangian_section_iff_periodTorusBundle`), the class
vanishes exactly when `π` is symplectomorphic over `B` to its model `T*B/Λ`
(`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero`).

The class of the primitive cocycle in the Čech cohomology of the cover does not depend on the cover:
its image in the Čech cohomology `H¹(B; Z¹/Λ)` of `B` is the class `[s^* σ]_Λ` of the closed
two-form `s^* σ` (`TauCeti.primitiveCechClass`), and since `Z¹/Λ` is a sheaf, the map from the
cohomology of a cover to `H¹(B; Z¹/Λ)` is injective. So the Lagrangian class is an element of
`H¹(B; Z¹/Λ)`, and `π` has a smooth Lagrangian section, equivalently is symplectomorphic over `B` to
`T*B/Λ`, exactly when it vanishes
(`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_primitiveCechClass_eq_zero`,
`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_primitiveCechClass_eq_zero`).

This file treats fibrations having a smooth section, which serves as the reference for the local
Lagrangian sections. The general torsor cocycle, for fibrations without a section, is in
`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Torsor`, and its class in
`H¹(B; Z¹/Λ)` in `TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.CechClass`;
the comparison with the Chern class is not treated here.

## Main results

* `IsLagrangianTorusFibration.toHomology_primitiveCocycle_eq_of_section`: the primitive cocycles
  of `s^* σ` and `s'^* σ` for two smooth sections `s` and `s'` have the same class.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain`: a smooth
  Lagrangian section exists exactly when the primitive cochain of `s^* σ` is a coboundary.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero`: the
  same in degree one Čech cohomology.
* `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero`:
  the class vanishes exactly when `π` is symplectomorphic over `B` to `T*B/Λ`.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_primitiveCechClass_eq_zero`,
  `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_primitiveCechClass_eq_zero`: the same
  for the class of `s^* σ` in the Čech cohomology `H¹(B; Z¹/Λ)` of `B`, independent of any cover.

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
theorem exists_eventually_sectionMapGraph_eq {s' : B → M} (hs'm : ContMDiff J I ∞ s')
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

variable {hα} {β : ∀ i, (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i))}

omit [BoundarylessManifold J B] in
/-- If the primitive cochain is the coboundary of classes `β i`, the points `Φ_s (α i - β i)` agree
on the overlaps: on `U i ∩ U k`, `Φ_s (α i - r i) = Φ_s (α k - r k)` for representatives `r` of
the classes `β`. -/
private theorem sectionMap_sub_out_eq
    (hβ : Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      primitiveCochain (h.periodLattice hσc) U α _ hα)
    {i k : ι} {y : B} (hi : y ∈ U i) (hk : y ∈ U k) :
    h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv (α k) y -
      (closedFormModPresheaf.val (β k) ⟨y, hk⟩).out)) =
    h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv (α i) y -
      (closedFormModPresheaf.val (β i) ⟨y, hi⟩).out)) :=
  ((h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs y _ _).2
    (sub_mem_of_d₀₁_eq_primitiveCochain hβ hi hk)).symm

omit [BoundarylessManifold J B] in
/-- Near a point `b` of `U i`, a class `β i` of `Z¹/Λ` is the class of a one-form `γ` closed near
`b`, and then `Φ_s (α i - r i) = Φ_s ∘ (α i - γ)` near `b` for representatives `r i` of `β i`. -/
private theorem exists_eventually_sectionMap_sub_out_eq {i : ι} {b : B} (hb : b ∈ U i) :
    ∃ γ : SmoothForm J B ℝ 1, (mextDerivₗ J 1 γ).val b = 0 ∧ ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ U i,
      h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv (α i) y -
        (closedFormModPresheaf.val (β i) ⟨y, hy⟩).out)) =
        h.sectionMapGraph hσc hs (α i - γ) y := by
  obtain ⟨γ, hγ, hβγ⟩ := closedFormModPresheaf.exists_eventually_val_eq (β i) ⟨b, hb⟩
  refine ⟨γ, hγ.self_of_nhds, ?_⟩
  rw [nhds_subtype, eventually_comap] at hβγ
  refine hβγ.mono fun y hy hyi ↦ ?_
  -- The period lattices, as subgroups of the cotangent spaces of `B`.
  let Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ) := h.periodLattice hσc
  have hyγ : QuotientAddGroup.mk (s := Λ y) (closedFormModPresheaf.val (β i) ⟨y, hyi⟩).out =
      QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv γ y) := by
    rw [QuotientAddGroup.out_eq']
    exact hy ⟨y, hyi⟩ rfl
  -- `(α i - r) - (α i - γ) = γ - r ∈ Λ`.
  rw [eq_comm, QuotientAddGroup.eq_iff_sub_mem,
    ← sub_sub_sub_cancel_left _ _ (SmoothForm.degreeOneEquiv (α i) y)] at hyγ
  rw [sectionMapGraph_apply, SmoothForm.degreeOneEquiv_sub_apply]
  exact (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs y _ _).2 hyγ

include hs in
/-- **A coboundary gives a Lagrangian section.** If the primitive cochain `[α j - α i]` of `s^* σ`
on an open cover `(U i)` is the coboundary of sections `β i` of `Z¹/Λ`, the sections
`Φ_s (α i - β i)` of `π` over the `U i` glue to a smooth Lagrangian section. -/
theorem exists_isLagrangianMap_of_d₀₁_eq_primitiveCochain (hU : ∀ b, ∃ i, b ∈ U i)
    (hβ : Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      primitiveCochain (h.periodLattice hσc) U α _ hα) :
    ∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s' := by
  choose idx hidx using hU
  -- The glued section: `Φ_s (α i - β i)` for a chosen index `i` of each point.
  set s' : B → M := fun y ↦ h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y
    (SmoothForm.degreeOneEquiv (α (idx y)) y -
      (closedFormModPresheaf.val (β (idx y)) ⟨y, hidx y⟩).out))
  -- Near each point `b`, it is the section moved by a form `g` with `dg = s^* σ` at `b`.
  have hloc (b : B) : ∃ g : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 b, s' y =
      h.sectionMapGraph hσc hs g y) ∧ (mextDerivₗ J 1 g).val b =
        (SmoothForm.mpullback s hsm σ).val b := by
    obtain ⟨γ, hγ, hloc⟩ := h.exists_eventually_sectionMap_sub_out_eq hσc hs (hidx b)
    refine ⟨α (idx b) - γ, (hloc.and ((U (idx b)).isOpen.mem_nhds (hidx b))).mono
      fun y hy ↦ (h.sectionMap_sub_out_eq hσc hs hsm hβ hy.2 (hidx y)).trans (hy.1 hy.2), ?_⟩
    rw [SmoothForm.mextDerivₗ_sub_apply, hα _ b (hidx b), hγ, sub_zero]
  choose g hg hdg using hloc
  have hs'm : ContMDiff J I ∞ s' := fun b ↦
    (h.contMDiff_sectionMapGraph hσc hs hsm (g b) b).congr_of_eventuallyEq (hg b)
  have hs' : ∀ b, π (s' b) = b := fun b ↦ h.proj_sectionMap hσc hs _
  refine ⟨s', hs'm, hs', ?_⟩
  rw [h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm]
  refine Subtype.ext (funext fun b ↦ ?_)
  -- Near `b`, `s'` is the section moved by `g b`, so it pulls `σ` back to `s^* σ - dg b = 0`.
  rw [h.mpullback_apply_of_eventuallyEq_sectionMapGraph hσc hs hsm hs'm (hg b), hdg b, sub_self,
    ZeroMemClass.coe_zero, Pi.zero_apply]

include hs in
/-- **The Lagrangian class is the obstruction to a Lagrangian section.** Let `s` be a smooth section
of `π`, let `(U i)` be an open cover of `B` and let `α i` be smooth one-forms with
`dα i = s^* σ` on `U i`, so that the sections `Φ_s ∘ α i` of `π` are Lagrangian over `U i`. Then
`π` has a smooth Lagrangian section exactly when the primitive cochain `[α j - α i]` of `s^* σ`,
with values in the sheaf `Z¹/Λ` of closed one-forms modulo the period lattice, is a coboundary. -/
theorem exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain (hU : ∀ b, ∃ i, b ∈ U i)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
        primitiveCochain (h.periodLattice hσc) U α _ hα :=
  ⟨fun ⟨_, hs'm, hs', hL⟩ ↦ h.exists_d₀₁_eq_primitiveCochain_of_isLagrangianMap hσc hs hsm hα
      hs'm hs' hL,
    fun ⟨_, hβ⟩ ↦ h.exists_isLagrangianMap_of_d₀₁_eq_primitiveCochain hσc hs hsm hU hβ⟩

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

include hs in
/-- **The Lagrangian class vanishes exactly when there is a Lagrangian section.** For local
primitives `α i` of `s^* σ` on an open cover `(U i)` of `B`, the class of the primitive cocycle
`[α j - α i]` in the degree one Čech cohomology of the cover with values in `Z¹/Λ` is zero if and
only if `π` has a smooth Lagrangian section. -/
theorem exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) = 0 := by
  rw [Topology.CechOne.toHomology_eq_zero_iff]
  exact (h.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain hσc hs hsm hU hα).trans
    (exists_congr fun _ ↦ Eq.congr_right (coe_primitiveCocycle _ hα).symm)

include hs in
/-- **The Lagrangian class vanishes exactly when the fibration is its model `T*B/Λ`.** For local
primitives `α i` of `s^* σ` on an open cover `(U i)` of `B`, the class of the primitive cocycle
vanishes if and only if there is a diffeomorphism `T*B/Λ ≃ M` over `B` from the period torus
bundle pulling `σ` back to the symplectic form of `T*B/Λ`. -/
theorem exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero
    (hU : ∀ b, ∃ i, b ∈ U i)
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y) :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) = 0 := by
  rw [← h.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero hσc hs hsm hU hα,
    ← h.exists_lagrangian_section_iff_periodTorusBundle hσc]
  -- For a smooth section, being Lagrangian is the vanishing of the pullback of `σ`.
  exact exists_congr fun _ ↦ ⟨fun ⟨hs'm, hs', hL⟩ ↦
      ⟨hs'm, hs', (h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm).2 hL⟩,
    fun ⟨hs'm, hs', hL⟩ ↦ ⟨hs'm, hs', (h.isLagrangianMap_iff_mpullback_eq_zero hs' hs'm).1 hL⟩⟩

end Cohomology

section CechCohomology

include hs in
/-- **The Lagrangian class in `H¹(B; Z¹/Λ)` is the obstruction to a Lagrangian section.** The
class of the closed two-form `s^* σ` in the Čech cohomology of `B` with values in `Z¹/Λ`, which
does not depend on a cover, vanishes if and only if `π` has a smooth Lagrangian section. -/
theorem exists_isLagrangianMap_iff_primitiveCechClass_eq_zero :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      primitiveCechClass (h.periodLattice hσc) (SmoothForm.mpullback s hsm σ)
        (hσc.mpullback s hsm) = 0 := by
  -- the class vanishes exactly when its representative on a cover with primitives does
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive (hσc.mpullback s hsm)
  exact (h.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero hσc hs hsm
    hU.exists_mem hα).trans (primitiveCechClass_eq_zero_iff hU hα _).symm

include hs in
/-- **The Lagrangian class in `H¹(B; Z¹/Λ)` vanishes exactly when the fibration is its model
`T*B/Λ`.** The class of `s^* σ` in the Čech cohomology of `B` with values in `Z¹/Λ` vanishes if
and only if there is a diffeomorphism `T*B/Λ ≃ M` over `B` from the period torus bundle pulling `σ`
back to the symplectic form of `T*B/Λ`. -/
theorem exists_periodTorusBundle_iff_primitiveCechClass_eq_zero :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      primitiveCechClass (h.periodLattice hσc) (SmoothForm.mpullback s hsm σ)
        (hσc.mpullback s hsm) = 0 := by
  -- the class vanishes exactly when its representative on a cover with primitives does
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive (hσc.mpullback s hsm)
  exact (h.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero hσc hs hsm
    hU.exists_mem hα).trans (primitiveCechClass_eq_zero_iff hU hα _).symm

end CechCohomology

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate

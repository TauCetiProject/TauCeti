/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.ClosedFormModPresheaf
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.LagrangianSection
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient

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
cocycle of the local Lagrangian sections `s_i`; its class is the image of the de Rham class of
`s^* σ` under `H²_dR(B) ≅ H¹(B; Z¹) → H¹(B; Z¹/Λ)`, and it does not depend on the choice of the
primitives (`TauCeti.toHomology_primitiveCocycle_eq`).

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

This file treats fibrations having a smooth section, which serves as the reference for the local
Lagrangian sections; the general torsor cocycle and the comparison with the Chern class are not
treated here.

## Main results

* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain`: a smooth
  Lagrangian section exists exactly when the primitive cochain of `s^* σ` is a coboundary.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero`: the
  same in degree one Čech cohomology.
* `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero`:
  the class vanishes exactly when `π` is symplectomorphic over `B` to `T*B/Λ`.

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

omit [BoundarylessManifold J B] in
/-- A point of `M` over `b` is the image under the section map of a covector at `b`. -/
private theorem exists_sectionMap_eq {y : M} {b : B} (hy : π y = b) :
    ∃ ξ : TangentSpace J b →L[ℝ] ℝ, h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) b ξ) = y := by
  obtain ⟨⟨p, ξ⟩, hξ⟩ := h.surjective_sectionMap hσc hs y
  have hp : p = b := by
    rw [← hy, ← hξ]
    exact (h.proj_sectionMap hσc hs (⟨p, ξ⟩ : CotangentBundle J B)).symm
  subst hp
  exact ⟨ξ, hξ⟩

include hsm in
/-- **A smooth Lagrangian section is locally the section moved by a one-form `a` with
`da = s^* σ`**: near every point `b`, `s' = Φ_s ∘ a` for a smooth one-form `a` on `B` whose
exterior derivative is `s^* σ` near `b`. -/
private theorem exists_eventually_sectionMapGraph_eq {s' : B → M} (hs'm : ContMDiff J I ∞ s')
    (hs' : ∀ b, π (s' b) = b) (hL : hσ.IsLagrangianMap J s') (b : B) :
    ∃ a : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y ∧
      (mextDerivₗ J 1 a).val y = (SmoothForm.mpullback s hsm σ).val y := by
  -- Lift `s'` near `b` through the local diffeomorphism `Φ_s`, and extend the lift by a bump.
  obtain ⟨W, -, hWo, hbW, c, hc, hcW⟩ := h.exists_contMDiffOn_sectionMap_eq hσc hs hsm isOpen_univ
    hs'm.contMDiffOn (fun y _ ↦ hs' y) (mem_univ b)
  have hcmk : ∀ y ∈ W, TotalSpace.mk' (F →L[ℝ] ℝ) y ((c y).snd : TangentSpace J y →L[ℝ] ℝ) = c y :=
    fun y hy ↦ TotalSpace.ext (hcW y hy).1.symm HEq.rfl
  obtain ⟨a, ha⟩ := SmoothForm.exists_eventually_degreeOneEquiv_eq (a := fun y ↦ (c y).snd) hWo
    (hc.congr hcmk) hbW
  -- Near `b`, the section moved by `a` is `s'`.
  have hga : ∀ᶠ y in 𝓝 b, h.sectionMapGraph hσc hs a y = s' y :=
    (ha.and (hWo.mem_nhds hbW)).mono fun y hy ↦ by
      rw [sectionMapGraph_apply, hy.1, hcmk y hy.2, (hcW y hy.2).2]
  refine ⟨a, (eventually_eventually_nhds.2 hga).mono
    fun y (hy : h.sectionMapGraph hσc hs a =ᶠ[𝓝 y] s') ↦ ⟨hy.self_of_nhds, ?_⟩⟩
  -- The moved section pulls `σ` back to `s^* σ - da`, and to `0` like `s'`, at `y`.
  have h0 : (SmoothForm.mpullback (h.sectionMapGraph hσc hs a)
      (h.contMDiff_sectionMapGraph hσc hs hsm a) σ).val y = 0 := by
    rw [SmoothForm.coe_mpullback, hy.mpullback_eq, ← SmoothForm.coe_mpullback _ hs'm,
      (isIsotropicMap_iff_mpullback_eq_zero hs'm).1 hL.isIsotropicMap]
    rfl
  rw [h.mpullback_sectionMapGraph hσc hs hsm, AddSubgroupClass.coe_sub, Pi.sub_apply,
    sub_eq_zero] at h0
  exact h0.symm

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {α : ι → SmoothForm J B ℝ 1}
  (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s hsm σ).val y)

include hs in
/-- **A Lagrangian section makes the primitive cochain a coboundary.** If `s'` is a smooth
Lagrangian section of `π` and `s' = Φ_s ∘ ξ`, the classes `[α i - ξ]` on the `U i` are sections of
`Z¹/Λ`, and their coboundary is the primitive cochain `[α j - α i]` of `s^* σ`. -/
theorem exists_d₀₁_eq_primitiveCochain_of_isLagrangianMap {s' : B → M}
    (hs'm : ContMDiff J I ∞ s') (hs' : ∀ b, π (s' b) = b) (hL : hσ.IsLagrangianMap J s') :
    ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      primitiveCochain (h.periodLattice hσc) U α _ hα := by
  -- The period lattices, as subgroups of the cotangent spaces of `B`.
  set Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ) := h.periodLattice hσc
  -- The covectors `ξ y` with `Φ_s(ξ y) = s'(y)`.
  choose ξ hξ using fun y ↦ h.exists_sectionMap_eq hσc hs (hs' y)
  -- Near each point, `ξ` is congruent modulo `Λ` to a one-form `a` with `da = s^* σ`.
  have hloc (b : B) : ∃ a : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b,
      SmoothForm.degreeOneEquiv a y - ξ y ∈ Λ y ∧
        (mextDerivₗ J 1 a).val y = (SmoothForm.mpullback s hsm σ).val y := by
    obtain ⟨a, ha⟩ := h.exists_eventually_sectionMapGraph_eq hσc hs hsm hs'm hs' hL b
    refine ⟨a, ha.mono fun y hy ↦ ⟨?_, hy.2⟩⟩
    exact (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs y _ _).1
      (((h.sectionMapGraph_apply hσc hs a y).symm.trans hy.1).trans (hξ y).symm)
  refine ⟨fun i ↦ (⟨fun y ↦ QuotientAddGroup.mk (s := Λ y)
      (SmoothForm.degreeOneEquiv (α i) y - ξ y), mem_closedFormModSections_iff.2 fun b ↦ ?_⟩ :
        closedFormModSections J Λ ((U i : Opens (TopCat.of B)) : Set B)), ?_⟩
  · -- On `U i`, the class of `α i - ξ` is near `b` the class of the closed form `α i - a`.
    obtain ⟨a, ha⟩ := hloc b
    refine ⟨α i - a, (ha.and ((U i).isOpen.mem_nhds b.property)).mono fun y hy ↦ ?_,
      (continuous_subtypeVal.tendsto b).eventually (p := fun z ↦
        QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv (α i) z - ξ z) =
          QuotientAddGroup.mk (s := Λ z) (SmoothForm.degreeOneEquiv (α i - a) z))
        (ha.mono fun y hy ↦ ?_)⟩
    · rw [map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, hα i y hy.2, hy.1.2, sub_self]
    · rw [map_sub]
      refine QuotientAddGroup.eq.2 ?_
      -- `-(α i - ξ) + (α i - a) = ξ - a = -(a - ξ)`.
      have he : -(SmoothForm.degreeOneEquiv (α i) y - ξ y) +
          (SmoothForm.degreeOneEquiv (α i) y - SmoothForm.degreeOneEquiv a y) =
            -(SmoothForm.degreeOneEquiv a y - ξ y) := by abel
      rw [ContMDiffSection.coe_sub, Pi.sub_apply, he]
      exact neg_mem hy.1
  · -- The coboundary of the classes `[α i - ξ]` is `[α j - α i]`.
    funext i j
    refine (Topology.CechOne.d₀₁_apply _ _ _ i j).trans (Subtype.ext (funext fun y ↦ ?_))
    have h0 : (SmoothForm.degreeOneEquiv (α j) y - ξ y) -
        (SmoothForm.degreeOneEquiv (α i) y - ξ y) = SmoothForm.degreeOneEquiv (α j - α i) y := by
      rw [map_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
      abel
    -- The quotient map is additive, so the difference of classes is the class of `α j - α i`.
    exact (congrArg (QuotientAddGroup.mk (s := Λ y)) h0).trans
      (primitiveCochain_apply Λ hα i j y).symm

variable {hα} {Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}
  (hΛ : ∀ y (a c : TangentSpace J y →L[ℝ] ℝ), a - c ∈ Λ y →
    h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y a) =
      h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y c))
  {β : ∀ i, (closedFormModPresheaf J Λ).obj (op (U i))}

omit [BoundarylessManifold J B] in
include hΛ in
/-- If the primitive cochain is the coboundary of classes `β i`, the points `Φ_s (α i - β i)` agree
on the overlaps: on `U i ∩ U k`, `Φ_s (α i - r i) = Φ_s (α k - r k)` for representatives `r` of
the classes `β`, as soon as the fibres of `Φ_s` are unions of cosets of `Λ`. -/
private theorem sectionMap_sub_out_eq
    (hβ : Topology.CechOne.d₀₁ (closedFormModPresheaf J Λ) U β = primitiveCochain Λ U α _ hα)
    {i k : ι} {y : B} (hi : y ∈ U i) (hk : y ∈ U k) :
    h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv (α k) y -
      ((β k : closedFormModSections J Λ ((U k : Opens (TopCat.of B)) : Set B)).val ⟨y, hk⟩).out)) =
    h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv (α i) y -
      ((β i : closedFormModSections J Λ ((U i : Opens (TopCat.of B)) : Set B)).val
        ⟨y, hi⟩).out)) := by
  set ri := ((β i : closedFormModSections J Λ ((U i : Opens (TopCat.of B)) : Set B)).val
    ⟨y, hi⟩).out
    with hri
  set rk := ((β k : closedFormModSections J Λ ((U k : Opens (TopCat.of B)) : Set B)).val
    ⟨y, hk⟩).out
    with hrk
  -- The coboundary equation on `U k ∩ U i`, at `y`.
  have hcy : QuotientAddGroup.mk (s := Λ y) ri - QuotientAddGroup.mk (s := Λ y) rk =
      QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv (α i - α k) y) := by
    rw [hri, hrk, QuotientAddGroup.out_eq', QuotientAddGroup.out_eq']
    exact (congrArg (fun c ↦ (c : closedFormModSections J Λ
      ((U k ⊓ U i : Opens (TopCat.of B)) : Set B)).val ⟨y, hk, hi⟩)
      ((Topology.CechOne.d₀₁_apply _ _ β k i).symm.trans (congrFun (congrFun hβ k) i))).trans
      (primitiveCochain_apply _ hα k i ⟨y, hk, hi⟩)
  rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq, map_sub, ContMDiffSection.coe_sub,
    Pi.sub_apply] at hcy
  have he : (SmoothForm.degreeOneEquiv (α k) y - rk) - (SmoothForm.degreeOneEquiv (α i) y - ri) =
      -(-(ri - rk) + (SmoothForm.degreeOneEquiv (α i) y - SmoothForm.degreeOneEquiv (α k) y)) := by
    abel
  refine hΛ y _ _ ?_
  rw [he]
  exact neg_mem hcy

omit [BoundarylessManifold J B] in
include hΛ in
/-- Near a point `b` of `U i`, a class `β i` of `Z¹/Λ` is the class of a one-form `γ` closed near
`b`, and then `Φ_s (α i - r i) = Φ_s ∘ (α i - γ)` near `b` for representatives `r i` of `β i`, as
soon as the fibres of `Φ_s` are unions of cosets of `Λ`. -/
private theorem exists_eventually_sectionMap_sub_out_eq {i : ι} {b : B} (hb : b ∈ U i) :
    ∃ γ : SmoothForm J B ℝ 1, (mextDerivₗ J 1 γ).val b = 0 ∧ ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ U i,
      h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y (SmoothForm.degreeOneEquiv (α i) y -
        ((β i : closedFormModSections J Λ ((U i : Opens (TopCat.of B)) : Set B)).val
          ⟨y, hy⟩).out)) =
        h.sectionMapGraph hσc hs (α i - γ) y := by
  obtain ⟨γ, hγ, hβγ⟩ := mem_closedFormModSections_iff.1
    (β i : closedFormModSections J Λ ((U i : Opens (TopCat.of B)) : Set B)).property ⟨b, hb⟩
  refine ⟨γ, hγ.self_of_nhds, ?_⟩
  rw [nhds_subtype, eventually_comap] at hβγ
  refine hβγ.mono fun y hy hyi ↦ ?_
  set r := ((β i : closedFormModSections J Λ ((U i : Opens (TopCat.of B)) : Set B)).val
    ⟨y, hyi⟩).out
    with hr
  have hyγ : QuotientAddGroup.mk (s := Λ y) r =
      QuotientAddGroup.mk (s := Λ y) (SmoothForm.degreeOneEquiv γ y) := by
    rw [hr, QuotientAddGroup.out_eq']
    exact hy ⟨y, hyi⟩ rfl
  rw [QuotientAddGroup.eq] at hyγ
  have he : (SmoothForm.degreeOneEquiv (α i) y - r) -
      (SmoothForm.degreeOneEquiv (α i) y - SmoothForm.degreeOneEquiv γ y) =
        -r + SmoothForm.degreeOneEquiv γ y := by
    abel
  rw [sectionMapGraph_apply, map_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  refine hΛ y _ _ ?_
  rw [he]
  exact hyγ

variable {β : ∀ i, (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i))}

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
    (SmoothForm.degreeOneEquiv (α (idx y)) y - ((β (idx y) : closedFormModSections J
      (h.periodLattice hσc) ((U (idx y) : Opens (TopCat.of B)) : Set B)).val ⟨y, hidx y⟩).out))
  -- Near each point `b`, it is the section moved by a form `g` with `dg = s^* σ` at `b`.
  have hloc (b : B) : ∃ g : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 b, s' y =
      h.sectionMapGraph hσc hs g y) ∧ (mextDerivₗ J 1 g).val b =
        (SmoothForm.mpullback s hsm σ).val b := by
    have hΛ (y : B) (a c : TangentSpace J y →L[ℝ] ℝ) (hac : a - c ∈ h.periodLattice hσc y) :
        h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y a) =
          h.sectionMap hσc hs (TotalSpace.mk' (F →L[ℝ] ℝ) y c) :=
      (h.sectionMap_mk_eq_sectionMap_mk_iff hσc hs y a c).2 hac
    obtain ⟨γ, hγ, hloc⟩ := h.exists_eventually_sectionMap_sub_out_eq hσc hs hΛ (hidx b)
    refine ⟨α (idx b) - γ, (hloc.and ((U (idx b)).isOpen.mem_nhds (hidx b))).mono
      fun y hy ↦ (h.sectionMap_sub_out_eq hσc hs hsm hΛ hβ hy.2 (hidx y)).trans (hy.1 hy.2), ?_⟩
    rw [map_sub, AddSubgroupClass.coe_sub, Pi.sub_apply, hα _ b (hidx b), hγ, sub_zero]
  choose g hg hdg using hloc
  have hs'm : ContMDiff J I ∞ s' := fun b ↦
    (h.contMDiff_sectionMapGraph hσc hs hsm (g b) b).congr_of_eventuallyEq (hg b)
  have hs' : ∀ b, π (s' b) = b := fun b ↦ h.proj_sectionMap hσc hs _
  refine ⟨s', hs'm, hs', ?_⟩
  rw [h.isLagrangianMap_iff_isIsotropicMap hs' (hs'm.mdifferentiable (by simp)),
    isIsotropicMap_iff_mpullback_eq_zero hs'm]
  refine Subtype.ext (funext fun b ↦ ?_)
  -- Near `b`, `s'` is the section moved by `g b`, which pulls `σ` back to `s^* σ - dg b`.
  have hpull := congrArg (fun φ : SmoothForm J B ℝ 2 ↦ φ.val b)
    (h.mpullback_sectionMapGraph hσc hs hsm (g b))
  simp only [AddSubgroupClass.coe_sub, Pi.sub_apply, hdg b, sub_self] at hpull
  have hgb : s' =ᶠ[𝓝 b] h.sectionMapGraph hσc hs (g b) := hg b
  rw [SmoothForm.coe_mpullback, hgb.mpullback_eq, ← SmoothForm.coe_mpullback _
    (h.contMDiff_sectionMapGraph hσc hs hsm (g b)), hpull]
  rfl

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
  exact h.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain hσc hs hsm hU hα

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
  refine exists_congr fun s' ↦ ⟨fun ⟨hs'm, hs', hL⟩ ↦ ⟨hs'm, hs', ?_⟩,
    fun ⟨hs'm, hs', hL⟩ ↦ ⟨hs'm, hs', ?_⟩⟩
  · rwa [h.isLagrangianMap_iff_isIsotropicMap hs' (hs'm.mdifferentiable (by simp)),
      isIsotropicMap_iff_mpullback_eq_zero hs'm]
  · rwa [h.isLagrangianMap_iff_isIsotropicMap hs' (hs'm.mdifferentiable (by simp)),
      isIsotropicMap_iff_mpullback_eq_zero hs'm] at hL

end Cohomology

end IsLagrangianTorusFibration

end TauCeti.SmoothTwoForm.IsNondegenerate

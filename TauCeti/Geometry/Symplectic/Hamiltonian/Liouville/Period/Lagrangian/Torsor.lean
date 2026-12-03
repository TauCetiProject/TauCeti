/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DifferentialForm.Closed.CechClass
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.Opens
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Section
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Quotient
public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Restrict

/-!
# The torsor cocycle of local Lagrangian sections

Let `σ` be a symplectic form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`. Such a fibration need not have any global section, but it
always has smooth Lagrangian sections over the members of an open cover of `B`
(`IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`). This file
builds Duistermaat's torsor cocycle of such local sections on a given cover. With no global section
of `π`, it proves that the class of this cocycle does not depend on the local sections and vanishes
exactly when `π` has a smooth Lagrangian section; when `π` has a smooth section `s`, it proves
that this class is the Lagrangian class of `s`, the class of the primitive cocycle of `s^* σ`
(`TauCeti.primitiveCocycle`), and derives from the torsor results that the latter is the
obstruction to a Lagrangian section.

Two points `x` and `y` of the fibre over `b` differ by a class `y - x ∈ T*_b B / Λ_b`
(`IsLagrangianTorusFibration.fiberDifference`, in
`TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lattice`), the class of the covectors `ξ`
with `(-ξ) • x = y`, and these differences add up along three points
(`IsLagrangianTorusFibration.fiberDifference_add_fiberDifference`).

**Differences of local Lagrangian sections are closed forms modulo `Λ`.** If `s₁` and `s₂` are
smooth Lagrangian sections of `π` over an open set `W`, the family `s₂ - s₁` of differences is,
near every point of `W`, the class of a smooth one-form closed near that point, that is, a section
of the sheaf `Z¹/Λ` of closed one-forms modulo the period lattice over `W`
(`IsLagrangianTorusFibration.fiberDifference_mem_closedFormModSections`,
`IsLagrangianTorusFibration.sectionDifference`). The proof works on the
restriction `π⁻¹(W) → W` (`IsLagrangianTorusFibration.restrictPreimage`), where `s₁` is a global
section: there `s₂` is `s₁` moved by a one-form on `W` closed near the point, and a bump function
turns it into a one-form on `B` (`TauCeti.SmoothForm.exists_eventually_mpullback_subtype_val_eq`).
Conversely, `s₁` moved by a one-form closed near a point is a smooth section which is Lagrangian
near that point (`IsLagrangianTorusFibration.exists_contMDiffOn_eq_fiberAction`).

**The torsor cocycle.** For smooth Lagrangian sections `s_i` of `π` over the members `U i` of a
family of opens, the differences `t i j = s_j - s_i` on `U i ∩ U j`
(`IsLagrangianTorusFibration.torsorCochain`) form a Čech one-cocycle with values in `Z¹/Λ`
(`IsLagrangianTorusFibration.torsorCochain_mem_cocycles₁`), Duistermaat's torsor cocycle
`s_j = s_i + t i j`. On a given cover:

* its class does not depend on the choice of the local Lagrangian sections
  (`IsLagrangianTorusFibration.toHomology_torsorCocycle_eq`);
* it vanishes exactly when `π` has a smooth Lagrangian section
  (`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero`), that
  is, exactly when `π` is symplectomorphic over `B` to its model `T*B/Λ`
  (`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero`);
  if `t = d₀₁ β`, the points `s_i + (-β i)` glue to the Lagrangian section;
* when `π` has a smooth section `s`, it is the class of the primitive cocycle `[α j - α i]` of
  `s^* σ` (`IsLagrangianTorusFibration.toHomology_torsorCocycle_eq_primitiveCocycle`), the
  Lagrangian class of `s`: for local primitives `α i` of `s^* σ`, the sections `Φ_s ∘ α i` are
  Lagrangian (`IsLagrangianTorusFibration.eval₂_mfderiv_sectionMapGraph_eq_zero`, in
  `TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Section`) and their torsor
  cochain is exactly the primitive cochain
  (`IsLagrangianTorusFibration.torsorCochain_sectionMapGraph`).

**The Lagrangian class of a section.** Through the sections `Φ_s ∘ α i`, the torsor results
specialize to the primitive cocycle of a smooth section `s`: its class does not depend on `s`
(`IsLagrangianTorusFibration.toHomology_primitiveCocycle_eq_of_section`), and the primitive cochain
is a coboundary exactly when `π` has a smooth Lagrangian section
(`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain`,
`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero`),
exactly when `π` is symplectomorphic over `B` to `T*B/Λ`
(`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero`).
The class of the primitive cocycle in the Čech cohomology of the cover does not depend on the cover:
its image in the Čech cohomology `H¹(B; Z¹/Λ)` of `B` is the class of the closed two-form `s^* σ`
(`TauCeti.primitiveCechClass`), and the map from the cohomology of a cover to `H¹(B; Z¹/Λ)` is
injective. So this class of `s^* σ` vanishes exactly when `π` has a smooth Lagrangian section,
exactly when `π` is symplectomorphic over `B` to `T*B/Λ`
(`IsLagrangianTorusFibration.exists_isLagrangianMap_iff_primitiveCechClass_eq_zero`,
`IsLagrangianTorusFibration.exists_periodTorusBundle_iff_primitiveCechClass_eq_zero`).

Covers carrying local Lagrangian sections exist for every regular Lagrangian torus fibration, since
every point of the base has an open neighbourhood carrying one
(`IsLagrangianTorusFibration.exists_isOpen_contMDiffOn_section_eval₂_mfderiv_eq_zero`). So every
such fibration has a torsor class in the Čech cohomology of some cover carrying local Lagrangian
sections. Independence of the cover, or compatibility under refinement, of the torsor class of
arbitrary local Lagrangian sections is not proved here.

## Main definitions

* `IsLagrangianTorusFibration.sectionDifference`: the section `s₂ - s₁` of `Z¹/Λ` of two local
  Lagrangian sections.
* `IsLagrangianTorusFibration.torsorCochain`, `IsLagrangianTorusFibration.torsorCocycle`: the
  torsor cocycle `s_j - s_i` of local Lagrangian sections.

## Main results

* `IsLagrangianTorusFibration.fiberDifference_mem_closedFormModSections`: the differences of two
  local Lagrangian sections form a section of `Z¹/Λ`.
* `IsLagrangianTorusFibration.toHomology_torsorCocycle_eq`: the class of the torsor cocycle does
  not depend on the local Lagrangian sections.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero`,
  `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero`: it
  vanishes exactly when `π` has a smooth Lagrangian section, exactly when `π` is its model
  `T*B/Λ`.
* `IsLagrangianTorusFibration.toHomology_torsorCocycle_eq_primitiveCocycle`: with a smooth section
  `s`, it is the class of the primitive cocycle of `s^* σ`.
* `IsLagrangianTorusFibration.toHomology_primitiveCocycle_eq_of_section`: the primitive cocycles
  of `s^* σ` and `s'^* σ` for two smooth sections `s` and `s'` have the same class.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero`,
  `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero`:
  the class of the primitive cocycle vanishes exactly when `π` has a smooth Lagrangian section,
  exactly when `π` is its model `T*B/Λ`.
* `IsLagrangianTorusFibration.exists_isLagrangianMap_iff_primitiveCechClass_eq_zero`,
  `IsLagrangianTorusFibration.exists_periodTorusBundle_iff_primitiveCechClass_eq_zero`: the same
  for the class of `s^* σ` in the Čech cohomology `H¹(B; Z¹/Λ)` of `B`, independent of any cover.

All in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the torsor cocycle of local Lagrangian sections and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
-/

public section

noncomputable section

open Bundle (TotalSpace)
open CategoryTheory Opposite TopologicalSpace Function Set Filter
open scoped ContDiff Manifold Topology

universe u v

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### Local Lagrangian sections and closed one-forms -/

section Local

variable [BoundarylessManifold J B]

variable {W : Set B} (hW : IsOpen W) {s₁ : B → M} (hs₁m : ContMDiffOn J I ∞ s₁ W)
  (hs₁ : ∀ b ∈ W, π (s₁ b) = b)
  (hL₁ : ∀ b ∈ W, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s₁ b) (mfderiv J I s₁ b v) (mfderiv J I s₁ b w) = 0)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [T2Space M] [BoundarylessManifold I M]
  [I.Boundaryless] [T2Space B] [BoundarylessManifold J B] in
include hL₁ in
/-- A Lagrangian section over `W` pulls the restriction of `σ` to `π⁻¹(W)` back to zero. -/
private theorem mpullback_restrictSection_eq_zero :
    SmoothForm.mpullback (h.restrictSection ⟨W, hW⟩ hs₁)
        (h.contMDiff_restrictSection ⟨W, hW⟩ hs₁ hs₁m)
      (SmoothForm.mpullback (Subtype.val : (⟨W, hW⟩ : Opens B).comap
        ⟨π, h.contMDiff.continuous⟩ → M) contMDiff_subtypeVal σ) = 0 :=
  SmoothBundleForm.ext_eval₂ fun b v w ↦ by
    have hcomp := h.subtype_val_comp_restrictSection ⟨W, hW⟩ hs₁
    rw [SmoothForm.eval₂_mpullback, SmoothTwoForm.eval₂_mpullback_subtype_val,
      Manifold.mfderiv_apply_of_subtype_val_comp_eq hcomp,
      Manifold.mfderiv_apply_of_subtype_val_comp_eq hcomp, coe_restrictSection]
    exact (hL₁ b b.property v w).trans (by simp)

omit [BoundarylessManifold J B] in
/-- Read in `M`, the restricted section moved by a one-form `γ` on `W` is `y ↦ (-γ_y) • s₁(y)`. -/
private theorem coe_sectionMapGraph_restrictSection (γ : SmoothForm J (⟨W, hW⟩ : Opens B) ℝ 1)
    (y : B) (hy : y ∈ W) :
    ((h.restrictPreimage ⟨W, hW⟩).sectionMapGraph (hσc.mpullback _ contMDiff_subtypeVal)
        (h.proj_restrictSection ⟨W, hW⟩ hs₁) γ ⟨y, hy⟩ : M) =
      h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ ⟨y, hy⟩) ⟨s₁ y, hs₁ y hy⟩ :=
  ((congrArg Subtype.val (((h.restrictPreimage ⟨W, hW⟩).sectionMapGraph_apply _ _ γ _).trans
    ((h.restrictPreimage ⟨W, hW⟩).sectionMap_mk _ _ _ _))).trans
    (h.coe_fiberAction_restrictPreimage hσc ⟨W, hW⟩ ⟨y, hy⟩ _ _)).trans
    (congrArg (fun p ↦ (h.fiberAction hσc y _ p : M))
      (Subtype.ext (h.coe_restrictSection ⟨W, hW⟩ hs₁ ⟨y, hy⟩)))

include hW hs₁m hL₁ in
/-- **Moving a local Lagrangian section by a closed one-form.** Let `s₁` be a smooth Lagrangian
section of `π` over the open set `W`, and let `γ` be a smooth one-form on `B` which is closed near
`b₀ ∈ W`. The section `y ↦ (-γ_y) • s₁(y)` of `π` over `W` agrees on `W` with a map which is smooth
on `W` and Lagrangian near `b₀`. -/
theorem exists_contMDiffOn_eq_fiberAction {γ : SmoothForm J B ℝ 1} {b₀ : B} (hb₀ : b₀ ∈ W)
    (hγ : ∀ᶠ y in 𝓝 b₀, (mextDerivₗ J 1 γ).val y = 0) :
    ∃ g : B → M, (∀ y (hy : y ∈ W), g y = h.fiberAction hσc y
        (-SmoothForm.degreeOneEquiv γ y) ⟨s₁ y, hs₁ y hy⟩) ∧ ContMDiffOn J I ∞ g W ∧
      ∀ᶠ y in 𝓝 b₀, ∀ v w : TangentSpace J y,
        SmoothBundleForm.eval₂ σ (g y) (mfderiv J I g y v) (mfderiv J I g y w) = 0 := by
  -- On the restriction of `π` over `V = W`, move the global section `t₁ = s₁` by `γ|V`.
  set V : Opens B := ⟨W, hW⟩
  set W' := V.comap ⟨π, h.contMDiff.continuous⟩
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : W' → M) contMDiff_subtypeVal
  have ht₁m := h.contMDiff_restrictSection ⟨W, hW⟩ hs₁ hs₁m
  set γV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ
  set s' := h'.sectionMapGraph hσc' (h.proj_restrictSection ⟨W, hW⟩ hs₁) γV
  have hs'm := h'.contMDiff_sectionMapGraph hσc' (h.proj_restrictSection ⟨W, hW⟩ hs₁) ht₁m γV
  -- The extension `g` of `s'` to `B` by `s₁`.
  obtain ⟨g, hgb, -, hgm, hdg⟩ := Manifold.exists_contMDiffOn_eq_extend_subtype_val hs'm s₁
  refine ⟨g, fun y hy ↦ ?_, hgm, ?_⟩
  · rw [hgb y hy, h.coe_sectionMapGraph_restrictSection hσc hW hs₁ γV y hy,
      SmoothForm.degreeOneEquiv_mpullback_subtype_val_apply]
    -- The point `⟨y, hy⟩` of `V` is `y`.
    rfl
  · -- Near `b₀`, the moved section pulls `σ` back to `-dγ = 0`.
    have hpull : SmoothForm.mpullback s' hs'm
        (SmoothForm.mpullback (Subtype.val : W' → M) contMDiff_subtypeVal σ) =
          -SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal (mextDerivₗ J 1 γ) := by
      rw [h'.mpullback_sectionMapGraph hσc' _ ht₁m, h.mpullback_restrictSection_eq_zero hW hs₁m
        hs₁ hL₁, zero_sub, SmoothForm.mextDerivₗ_mpullback]
    filter_upwards [hγ, hW.mem_nhds hb₀] with y hy hyW v w
    have hzero : (SmoothForm.mpullback s' hs'm
        (SmoothForm.mpullback (Subtype.val : W' → M) contMDiff_subtypeVal σ)).val ⟨y, hyW⟩ = 0 := by
      rw [hpull, NegMemClass.coe_neg, Pi.neg_apply, SmoothForm.coe_mpullback_subtype_val_apply, hy]
      -- The zero of the alternating maps on `T_y B` is that on `T_⟨y⟩ V`.
      exact neg_zero
    rw [hdg y hyW, hdg y hyW, hgb y hyW, ← SmoothTwoForm.eval₂_mpullback_subtype_val]
    -- `v` and `w` are tangent vectors at `y ∈ B`, read at `⟨y, hyW⟩ ∈ V` through `exact`.
    refine (SmoothForm.eval₂_mpullback s' hs'm _ (⟨y, hyW⟩ : V) v w).symm.trans ?_
    exact (SmoothBundleForm.eval₂_apply _ (⟨y, hyW⟩ : V) v w).trans (by rw [hzero]; rfl)

variable {s₂ : B → M} (hs₂m : ContMDiffOn J I ∞ s₂ W) (hs₂ : ∀ b ∈ W, π (s₂ b) = b)
  (hL₂ : ∀ b ∈ W, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s₂ b) (mfderiv J I s₂ b v) (mfderiv J I s₂ b w) = 0)

include hW hs₁m hL₁ hs₂m hL₂ in
/-- **Two local Lagrangian sections differ by a closed one-form.** Let `s₁` and `s₂` be smooth
Lagrangian sections of `π` over the open set `W`. Near every point `b₀` of `W`, the differences
`s₂(y) - s₁(y)` are the classes of a smooth one-form `a` on `B` which is closed near `b₀`. -/
theorem exists_eventually_fiberDifference_eq {b₀ : B} (hb₀ : b₀ ∈ W) :
    ∃ a : SmoothForm J B ℝ 1, (∀ᶠ y in 𝓝 b₀, (mextDerivₗ J 1 a).val y = 0) ∧
      ∀ᶠ y in 𝓝 b₀, ∀ hy : y ∈ W,
        h.fiberDifference hσc y ⟨s₁ y, hs₁ y hy⟩ ⟨s₂ y, hs₂ y hy⟩ =
          QuotientAddGroup.mk (SmoothForm.degreeOneEquiv a y) := by
  -- On the restriction of `π` over `V = W`, where `t₁ = s₁` and `t₂ = s₂` are global sections,
  -- `t₂` is near `b₀` the section `t₁` moved by a one-form `aV` on `V` with `daV = 0` there.
  set V : Opens B := ⟨W, hW⟩
  have h' := h.restrictPreimage V
  obtain ⟨aV, haV⟩ := h'.exists_eventually_sectionMapGraph_eq (hσc.mpullback _ contMDiff_subtypeVal)
    (h.proj_restrictSection ⟨W, hW⟩ hs₁) (h.contMDiff_restrictSection ⟨W, hW⟩ hs₁ hs₁m)
    (h.contMDiff_restrictSection ⟨W, hW⟩ hs₂ hs₂m) (h.proj_restrictSection ⟨W, hW⟩ hs₂) ⟨b₀, hb₀⟩
  -- A one-form `a` on `B` agreeing with `aV` near `b₀`.
  obtain ⟨a, ha⟩ := SmoothForm.exists_eventually_mpullback_subtype_val_eq V aV ⟨b₀, hb₀⟩
  have hda := SmoothForm.eventually_mextDerivₗ_eq_of_eventually_mpullback_subtype_val_eq ha
  have hall := (haV.and ha).and hda
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hall
  have hall' := hall.and (hW.mem_nhds hb₀)
  refine ⟨a, hall'.mono fun y hy ↦ ?_, hall'.mono fun y hy hyW ↦ ?_⟩
  · obtain ⟨hy, hyW⟩ := hy
    obtain ⟨⟨⟨-, hd⟩, -⟩, hdd⟩ := hy ⟨y, hyW⟩ rfl
    rw [h.mpullback_restrictSection_eq_zero hW hs₁m hs₁ hL₁,
      h.mpullback_restrictSection_eq_zero hW hs₂m hs₂ hL₂, sub_self] at hd
    exact hdd.trans hd
  · obtain ⟨⟨⟨hmove, -⟩, hval⟩, -⟩ := hy.1 ⟨y, hyW⟩ rfl
    -- The covector of `a` at `y` is that of `aV`.
    have hay : SmoothForm.degreeOneEquiv a y = SmoothForm.degreeOneEquiv aV ⟨y, hyW⟩ := by
      refine (SmoothForm.degreeOneEquiv_mpullback_subtype_val_apply V a ⟨y, hyW⟩).symm.trans ?_
      ext u
      rw [SmoothForm.degreeOneEquiv_apply_apply, SmoothForm.degreeOneEquiv_apply_apply, hval]
    refine (h.fiberDifference_eq_mk_iff hσc _ _ _).2 (Subtype.ext ?_)
    rw [hay]
    exact (h.coe_sectionMapGraph_restrictSection hσc hW hs₁ aV y hyW).symm.trans
      ((congrArg Subtype.val hmove).trans (h.coe_restrictSection ⟨W, hW⟩ hs₂ ⟨y, hyW⟩))

include hW hs₁m hL₁ hs₂m hL₂ in
/-- **The differences of two local Lagrangian sections are a section of `Z¹/Λ`.** If `s₁` and `s₂`
are smooth Lagrangian sections of `π` over the open set `W`, the family of differences
`s₂(y) - s₁(y) ∈ T*_y B / Λ_y`, `y ∈ W`, is near every point of `W` the class of a smooth one-form
closed near that point. -/
theorem fiberDifference_mem_closedFormModSections :
    (fun y : W ↦ h.fiberDifference hσc y ⟨s₁ y, hs₁ y y.property⟩ ⟨s₂ y, hs₂ y y.property⟩) ∈
      closedFormModSections J (h.periodLattice hσc) W := by
  refine mem_closedFormModSections_iff.2 fun b ↦ ?_
  obtain ⟨a, hda, ha⟩ :=
    h.exists_eventually_fiberDifference_eq hσc hW hs₁m hs₁ hL₁ hs₂m hs₂ hL₂ b.property
  exact ⟨a, hda, (continuous_subtypeVal.tendsto b).eventually ha |>.mono fun y hy ↦ hy y.property⟩

end Local

/-! ### The torsor cocycle -/

section Torsor

variable [BoundarylessManifold J B]

/-- **The difference of two local Lagrangian sections**, as a section of `Z¹/Λ`: for smooth
Lagrangian sections `s₁` and `s₂` of `π` over an open set `V`, the family of differences
`s₂(y) - s₁(y)`, `y ∈ V` (`fiberDifference_mem_closedFormModSections`). -/
def sectionDifference (V : Opens (TopCat.of B)) {s₁ s₂ : B → M} (hs₁m : ContMDiffOn J I ∞ s₁ V)
    (hs₁ : ∀ b ∈ V, π (s₁ b) = b)
    (hL₁ : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s₁ b) (mfderiv J I s₁ b v) (mfderiv J I s₁ b w) = 0)
    (hs₂m : ContMDiffOn J I ∞ s₂ V) (hs₂ : ∀ b ∈ V, π (s₂ b) = b)
    (hL₂ : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s₂ b) (mfderiv J I s₂ b v) (mfderiv J I s₂ b w) = 0) :
    (closedFormModPresheaf J (h.periodLattice hσc)).obj (op V) :=
  closedFormModPresheaf.mk _ <|
    h.fiberDifference_mem_closedFormModSections hσc V.isOpen hs₁m hs₁ hL₁ hs₂m hs₂ hL₂

/-- The difference of two local Lagrangian sections at a point `y` is `s₂(y) - s₁(y)`. -/
@[simp]
theorem sectionDifference_apply (V : Opens (TopCat.of B)) {s₁ s₂ : B → M}
    (hs₁m : ContMDiffOn J I ∞ s₁ V) (hs₁ : ∀ b ∈ V, π (s₁ b) = b)
    (hL₁ : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s₁ b) (mfderiv J I s₁ b v) (mfderiv J I s₁ b w) = 0)
    (hs₂m : ContMDiffOn J I ∞ s₂ V) (hs₂ : ∀ b ∈ V, π (s₂ b) = b)
    (hL₂ : ∀ b ∈ V, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s₂ b) (mfderiv J I s₂ b v) (mfderiv J I s₂ b w) = 0)
    (y : (V : Set B)) :
    closedFormModPresheaf.val (h.sectionDifference hσc V hs₁m hs₁ hL₁ hs₂m hs₂ hL₂) y =
      h.fiberDifference hσc y ⟨s₁ y, hs₁ y y.property⟩ ⟨s₂ y, hs₂ y y.property⟩ :=
  closedFormModPresheaf.val_mk _ _ y

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)

/-- **The torsor cochain** of smooth Lagrangian sections `s i` of `π` over the members `U i` of a
family of opens: on `U i ∩ U j`, the section `s_j - s_i` of `Z¹/Λ`, so that `s_j = s_i + t i j`. -/
def torsorCochain (i j : ι) :
    (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i ⊓ U j)) :=
  h.sectionDifference hσc (U i ⊓ U j)
    ((hsm i).mono fun _ hb ↦ hb.1) (fun b hb ↦ hs i b hb.1) (fun b hb ↦ hL i b hb.1)
    ((hsm j).mono fun _ hb ↦ hb.2) (fun b hb ↦ hs j b hb.2) (fun b hb ↦ hL j b hb.2)

/-- The torsor cochain at a point `y` of `U i ∩ U j` is the difference `s_j(y) - s_i(y)`. -/
@[simp]
theorem torsorCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    closedFormModPresheaf.val (h.torsorCochain hσc hsm hs hL i j) y =
      h.fiberDifference hσc y ⟨s i y, hs i y y.property.1⟩ ⟨s j y, hs j y y.property.2⟩ :=
  h.sectionDifference_apply hσc _ _ _ _ _ _ _ y

/-- **The torsor cochain is a Čech one-cocycle**: on `U i ∩ U j ∩ U k`,
`(s_k - s_j) - (s_k - s_i) + (s_j - s_i) = 0`. -/
theorem torsorCochain_mem_cocycles₁ :
    h.torsorCochain hσc hsm hs hL ∈
      Topology.CechOne.cocycles₁ (closedFormModPresheaf J (h.periodLattice hσc)) U := by
  rw [Topology.CechOne.mem_cocycles₁_iff]
  intro i j k
  refine closedFormModPresheaf.ext fun y ↦ ?_
  -- `Λ` is not determined by unification through `(closedFormModPresheaf J Λ).obj`.
  simp only [closedFormModPresheaf_add_apply (Λ := h.periodLattice hσc),
    closedFormModPresheaf_sub_apply (Λ := h.periodLattice hσc),
    closedFormModPresheaf_map_apply (Λ := h.periodLattice hσc),
    closedFormModPresheaf_zero_apply (Λ := h.periodLattice hσc), torsorCochain_apply]
  -- In `T*_y B / Λ_y`: `(s_k - s_j) - (s_k - s_i) + (s_j - s_i) = 0`.
  have key : h.fiberDifference hσc y ⟨s j y, hs j y y.property.1.2⟩ ⟨s k y, hs k y y.property.2⟩ -
      h.fiberDifference hσc y ⟨s i y, hs i y y.property.1.1⟩ ⟨s k y, hs k y y.property.2⟩ +
      h.fiberDifference hσc y ⟨s i y, hs i y y.property.1.1⟩ ⟨s j y, hs j y y.property.1.2⟩ =
        0 := by
    rw [← h.fiberDifference_sub_fiberDifference hσc ⟨s i y, hs i y y.property.1.1⟩]
    abel
  -- The goal lives in the quotient of `TangentSpace J y →L[ℝ] ℝ`, which is `F →L[ℝ] ℝ` by
  -- definition; `key` states the same identity in the type of `fiberDifference`.
  exact key

/-- **The torsor cocycle** of smooth Lagrangian sections `s i` of `π` over the members `U i`. -/
def torsorCocycle : Topology.CechOne.cocycles₁ (closedFormModPresheaf J (h.periodLattice hσc)) U :=
  ⟨h.torsorCochain hσc hsm hs hL, h.torsorCochain_mem_cocycles₁ hσc hsm hs hL⟩

@[simp]
theorem coe_torsorCocycle :
    (h.torsorCocycle hσc hsm hs hL :
        ∀ i j, (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i ⊓ U j))) =
      h.torsorCochain hσc hsm hs hL :=
  (rfl)

/-- **The torsor cochain does not depend on the local sections, up to coboundaries.** If `s' i`
are other smooth Lagrangian sections of `π` over the `U i`, the differences `s'_i - s_i` on the
`U i` form a zero-cochain whose coboundary is the difference of the two torsor cochains. -/
theorem exists_d₀₁_eq_torsorCochain_sub {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b)
    (hL' : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' i b) (mfderiv J I (s' i) b v) (mfderiv J I (s' i) b w) = 0) :
    ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      h.torsorCochain hσc hs'm hs' hL' - h.torsorCochain hσc hsm hs hL := by
  -- The differences `s'_i - s_i` on the `U i`.
  refine ⟨fun i ↦ h.sectionDifference hσc (U i) (hsm i) (hs i) (hL i) (hs'm i) (hs' i) (hL' i),
    funext fun i ↦ funext fun j ↦ closedFormModPresheaf.ext fun y ↦ ?_⟩
  -- `Λ` is not determined by unification through `(closedFormModPresheaf J Λ).obj`.
  simp only [closedFormModPresheaf_d₀₁_apply (Λ := h.periodLattice hσc), Pi.sub_apply,
    closedFormModPresheaf_sub_apply (Λ := h.periodLattice hσc), sectionDifference_apply,
    torsorCochain_apply]
  -- In `T*_y B / Λ_y`, both sides are computed through `s'_j(y) - s_i(y)`.
  have key : h.fiberDifference hσc y ⟨s j y, hs j y y.property.2⟩ ⟨s' j y, hs' j y y.property.2⟩ -
      h.fiberDifference hσc y ⟨s i y, hs i y y.property.1⟩ ⟨s' i y, hs' i y y.property.1⟩ =
      h.fiberDifference hσc y ⟨s' i y, hs' i y y.property.1⟩ ⟨s' j y, hs' j y y.property.2⟩ -
        h.fiberDifference hσc y ⟨s i y, hs i y y.property.1⟩ ⟨s j y, hs j y y.property.2⟩ := by
    rw [sub_eq_sub_iff_add_eq_add, add_comm, h.fiberDifference_add_fiberDifference hσc,
      ← h.fiberDifference_add_fiberDifference hσc _ ⟨s' i y, hs' i y y.property.1⟩, add_comm]
  -- The goal lives in the quotient of `TangentSpace J y →L[ℝ] ℝ`, which is `F →L[ℝ] ℝ` by
  -- definition; `key` states the same identity in the type of `fiberDifference`.
  exact key

/-- **A smooth Lagrangian section makes the torsor cochain a coboundary.** If `s'` is a smooth
Lagrangian section of `π`, the differences `s_i - s'` on the `U i` form a zero-cochain whose
coboundary is the torsor cochain. -/
theorem exists_d₀₁_eq_torsorCochain_of_isLagrangianMap {s' : B → M} (hs'm : ContMDiff J I ∞ s')
    (hs' : ∀ b, π (s' b) = b) (hL' : hσ.IsLagrangianMap J s') :
    ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      h.torsorCochain hσc hsm hs hL := by
  -- The differences `s_i - s'` on the `U i`.
  refine ⟨fun i ↦ h.sectionDifference hσc (U i) hs'm.contMDiffOn (fun b _ ↦ hs' b)
      (fun b _ ↦ isIsotropicMap_iff.1 hL'.isIsotropicMap b) (hsm i) (hs i) (hL i),
    funext fun i ↦ funext fun j ↦ closedFormModPresheaf.ext fun y ↦ ?_⟩
  rw [closedFormModPresheaf_d₀₁_apply (Λ := h.periodLattice hσc), sectionDifference_apply,
    sectionDifference_apply, torsorCochain_apply]
  exact h.fiberDifference_sub_fiberDifference hσc ⟨s' y, hs' y⟩ _ _

section Gluing

variable {β : ∀ i, (closedFormModPresheaf J (h.periodLattice hσc)).obj (op (U i))}

/-- **A coboundary gives a Lagrangian section.** If the torsor cochain of smooth Lagrangian
sections `s i` over an open cover `(U i)` of `B` is the coboundary of sections `β i` of `Z¹/Λ`,
the points `s_i(y) + (-β i)(y)` glue to a smooth Lagrangian section of `π`. -/
theorem exists_isLagrangianMap_of_d₀₁_eq_torsorCochain (hU : ∀ b, ∃ i, b ∈ U i)
    (hβ : Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
      h.torsorCochain hσc hsm hs hL) :
    ∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s' := by
  choose idx hidx using hU
  -- The classes `β i` at the points of `U i`, in `T*_y B / Λ_y`.
  let q : ∀ i (y : B), y ∈ U i → (F →L[ℝ] ℝ) ⧸ h.periodLattice hσc y :=
    fun i y hy ↦ closedFormModPresheaf.val (β i) ⟨y, hy⟩
  -- The coboundary equation at a point of `U i ∩ U k`: `β k - β i = s_k - s_i`.
  have hq (i k : ι) (y : B) (hi : y ∈ U i) (hk : y ∈ U k) : q k y hk - q i y hi =
      h.fiberDifference hσc y ⟨s i y, hs i y hi⟩ ⟨s k y, hs k y hk⟩ := by
    have hik := congrArg (closedFormModPresheaf.val · (⟨y, hi, hk⟩ :
      ((U i ⊓ U k : Opens (TopCat.of B)) : Set B))) (congrFun (congrFun hβ i) k)
    simp only [closedFormModPresheaf_d₀₁_apply (Λ := h.periodLattice hσc), torsorCochain_apply]
      at hik
    -- `hik` is stated in the quotient of `TangentSpace J y →L[ℝ] ℝ`, which is `F →L[ℝ] ℝ` by
    -- definition, and `q` reads `β i` at the points `⟨y, _⟩` of `U i`.
    exact hik
  -- The point `s_i(y)` moved by `-β i`; it does not depend on `i`.
  let p : ∀ i (y : B), y ∈ U i → π ⁻¹' {y} := fun i y hy ↦
    h.quotientPeriodLatticeHomeomorph hσc y ⟨s i y, hs i y hy⟩ (q i y hy)
  have hp (i k : ι) (y : B) (hi : y ∈ U i) (hk : y ∈ U k) : p k y hk = p i y hi := by
    refine h.fiberDifference_injective hσc ⟨s i y, hs i y hi⟩ ?_
    rw [← h.fiberDifference_add_fiberDifference hσc _ ⟨s k y, hs k y hk⟩,
      fiberDifference_quotientPeriodLatticeHomeomorph,
      fiberDifference_quotientPeriodLatticeHomeomorph, ← hq i k y hi hk]
    abel
  set s' : B → M := fun y ↦ p (idx y) y (hidx y)
  have hs' : ∀ b, π (s' b) = b := fun b ↦ (p (idx b) b (hidx b)).property
  -- Near each point `b`, the glued section is `s_i` moved by a one-form `-γ` closed near `b`.
  have hloc (b : B) : ∃ g : B → M, s' =ᶠ[𝓝 b] g ∧ ContMDiffAt J I ∞ g b ∧
      ∀ v w : TangentSpace J b,
        SmoothBundleForm.eval₂ σ (g b) (mfderiv J I g b v) (mfderiv J I g b w) = 0 := by
    set i := idx b
    obtain ⟨γ, hγ, hβγ⟩ := closedFormModPresheaf.exists_eventually_val_eq (β i) ⟨b, hidx b⟩
    have hγ' : ∀ᶠ y in 𝓝 b, (mextDerivₗ J 1 (-γ)).val y = 0 :=
      hγ.mono fun y hy ↦ by rw [map_neg, NegMemClass.coe_neg, Pi.neg_apply, hy, neg_zero]
    obtain ⟨g, hg, hgm, hgL⟩ := h.exists_contMDiffOn_eq_fiberAction hσc (U i).isOpen (hsm i)
      (hs i) (hL i) (hidx b) hγ'
    refine ⟨g, ?_, hgm.contMDiffAt ((U i).isOpen.mem_nhds (hidx b)), hgL.self_of_nhds⟩
    rw [nhds_subtype, eventually_comap] at hβγ
    filter_upwards [hβγ, (U i).isOpen.mem_nhds (hidx b)] with y hy hyi
    -- The class `β i` at `y` is that of `γ_y`.
    have hqy : q i y hyi = QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y) := hy ⟨y, hyi⟩ rfl
    -- `s' y` is by definition the glued point `p (idx y) y`.
    change (p (idx y) y (hidx y) : M) = g y
    rw [hp i (idx y) y hyi (hidx y), hg y hyi, map_neg, ContMDiffSection.coe_neg,
      Pi.neg_apply, neg_neg]
    exact congrArg Subtype.val
      ((congrArg (h.quotientPeriodLatticeHomeomorph hσc y ⟨s i y, hs i y hyi⟩) hqy).trans
        (h.quotientPeriodLatticeHomeomorph_mk hσc y _ _))
  obtain ⟨hs'm, hL'⟩ := h.contMDiff_and_isLagrangianMap_of_forall_eventuallyEq hs' hloc
  exact ⟨s', hs'm, hs', hL'⟩

end Gluing

/-- **The torsor cochain is a coboundary exactly when there is a Lagrangian section.** For smooth
Lagrangian sections `s i` of `π` over an open cover `(U i)` of `B`, the fibration `π` has a smooth
Lagrangian section if and only if the torsor cochain is a coboundary. -/
theorem exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
        h.torsorCochain hσc hsm hs hL :=
  ⟨fun ⟨_, hs'm, hs', hL'⟩ ↦
      h.exists_d₀₁_eq_torsorCochain_of_isLagrangianMap hσc hsm hs hL hs'm hs' hL',
    fun ⟨_, hβ⟩ ↦ h.exists_isLagrangianMap_of_d₀₁_eq_torsorCochain hσc hsm hs hL hU hβ⟩

/-! ### Comparison with the primitive cocycle of a section -/

section Section

variable {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b) (hs₀m : ContMDiff J I ∞ s₀)
  {α : ι → SmoothForm J B ℝ 1}
  (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s₀ hs₀m σ).val y)

/-- **The torsor cochain of the sections moved by local primitives is the primitive cochain.**
For a smooth section `s` of `π` and local primitives `α i` of `s^* σ` on the `U i`, the torsor
cochain of the local Lagrangian sections `Φ_s ∘ α i` is the primitive cochain `[α j - α i]`. -/
theorem torsorCochain_sectionMapGraph :
    h.torsorCochain hσc (s := fun i ↦ h.sectionMapGraph hσc hs₀ (α i))
        (fun i ↦ (h.contMDiff_sectionMapGraph hσc hs₀ hs₀m (α i)).contMDiffOn)
        (fun i b _ ↦ h.proj_sectionMapGraph hσc hs₀ (α i) b)
        (h.eval₂_mfderiv_sectionMapGraph_eq_zero hσc hs₀ hs₀m hα) =
      primitiveCochain (h.periodLattice hσc) U α _ hα := by
  funext i j
  refine closedFormModPresheaf.ext fun y ↦ ?_
  simp only [torsorCochain_apply, primitiveCochain_apply (Λ := h.periodLattice hσc)]
  -- `Φ_s(α_k y) = (-α_k y) • s(y)`.
  have hpt (k : ι) : (⟨h.sectionMapGraph hσc hs₀ (α k) y,
      h.proj_sectionMapGraph hσc hs₀ (α k) y⟩ : π ⁻¹' {(y : B)}) =
        h.fiberAction hσc y (-SmoothForm.degreeOneEquiv (α k) y) ⟨s₀ y, hs₀ y⟩ :=
    Subtype.ext ((h.sectionMapGraph_apply hσc hs₀ (α k) y).trans (h.sectionMap_mk hσc hs₀ y _))
  -- In `T*_y B / Λ_y`: `Φ_s(α_j y) = (-(α_j - α_i) y) • Φ_s(α_i y)`.
  have key : h.fiberDifference hσc y ⟨h.sectionMapGraph hσc hs₀ (α i) y,
      h.proj_sectionMapGraph hσc hs₀ (α i) y⟩ ⟨h.sectionMapGraph hσc hs₀ (α j) y,
        h.proj_sectionMapGraph hσc hs₀ (α j) y⟩ =
      QuotientAddGroup.mk (SmoothForm.degreeOneEquiv (α j - α i) y) := by
    refine (h.fiberDifference_eq_mk_iff hσc _ _ _).2 ?_
    rw [hpt i, hpt j]
    refine (h.fiberAction_add hσc y _ _ _).symm.trans
      (congrArg (h.fiberAction hσc y · ⟨s₀ y, hs₀ y⟩) ?_)
    rw [SmoothForm.degreeOneEquiv_sub_apply]
    abel
  -- The goal lives in the quotient of `TangentSpace J y →L[ℝ] ℝ`, which is `F →L[ℝ] ℝ` by
  -- definition; `key` states the same identity in the type of `fiberDifference`.
  exact key

include hs₀ in
/-- **The Lagrangian class is the obstruction to a Lagrangian section.** For a smooth section `s`
of `π` and local primitives `α i` of `s^* σ` on an open cover `(U i)` of `B`, the fibration `π` has
a smooth Lagrangian section exactly when the primitive cochain `[α j - α i]` of `s^* σ`, with
values in the sheaf `Z¹/Λ` of closed one-forms modulo the period lattice, is a coboundary. -/
theorem exists_isLagrangianMap_iff_exists_d₀₁_eq_primitiveCochain (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      ∃ β, Topology.CechOne.d₀₁ (closedFormModPresheaf J (h.periodLattice hσc)) U β =
        primitiveCochain (h.periodLattice hσc) U α _ hα := by
  rw [← h.torsorCochain_sectionMapGraph hσc hs₀ hs₀m hα]
  exact h.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain hσc _ _ _ hU

end Section

end Torsor

/-! ### The Lagrangian class -/

section Cohomology

variable [BoundarylessManifold J B] {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
    SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0)

/-- **The class of the torsor cocycle does not depend on the local Lagrangian sections.** Two
families of smooth Lagrangian sections of `π` over the same open sets `U i` have torsor cocycles
with the same class in the degree one Čech cohomology of the cover with values in `Z¹/Λ`. -/
theorem toHomology_torsorCocycle_eq {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b)
    (hL' : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s' i b) (mfderiv J I (s' i) b v) (mfderiv J I (s' i) b w) = 0) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hsm hs hL) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hs'm hs' hL') := by
  rw [eq_comm, Topology.CechOne.toHomology_eq_iff]
  exact h.exists_d₀₁_eq_torsorCochain_sub hσc hsm hs hL hs'm hs' hL'

/-- **The torsor cocycle represents the Lagrangian class.** For a smooth section `s` of `π` and
local primitives `α i` of `s^* σ` on the `U i`, the torsor cocycle of any smooth Lagrangian
sections over the `U i` has the class of the primitive cocycle `[α j - α i]`. -/
theorem toHomology_torsorCocycle_eq_primitiveCocycle {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) {α : ι → SmoothForm J B ℝ 1}
    (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s₀ hs₀m σ).val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hsm hs hL) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) := by
  rw [h.toHomology_torsorCocycle_eq hσc hsm hs hL
    (fun i ↦ (h.contMDiff_sectionMapGraph hσc hs₀ hs₀m (α i)).contMDiffOn)
    (fun i b _ ↦ h.proj_sectionMapGraph hσc hs₀ (α i) b)
    (h.eval₂_mfderiv_sectionMapGraph_eq_zero hσc hs₀ hs₀m hα)]
  exact congrArg _ (Subtype.ext ((h.coe_torsorCocycle hσc _ _ _).trans
    ((h.torsorCochain_sectionMapGraph hσc hs₀ hs₀m hα).trans (coe_primitiveCocycle _ hα).symm)))

/-- **The Lagrangian class vanishes exactly when there is a Lagrangian section.** For smooth
Lagrangian sections `s i` of `π` over an open cover `(U i)` of `B`, the class of their torsor
cocycle in the degree one Čech cohomology of the cover with values in `Z¹/Λ` is zero if and only if
`π` has a smooth Lagrangian section. No global section of `π` is assumed. -/
theorem exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hsm hs hL) = 0 := by
  rw [Topology.CechOne.toHomology_eq_zero_iff]
  exact h.exists_isLagrangianMap_iff_exists_d₀₁_eq_torsorCochain hσc hsm hs hL hU

/-- **The Lagrangian class vanishes exactly when the fibration is its model `T*B/Λ`.** For smooth
Lagrangian sections `s i` of `π` over an open cover `(U i)` of `B`, the class of their torsor
cocycle vanishes if and only if there is a diffeomorphism `T*B/Λ ≃ M` over `B` from the period torus
bundle pulling `σ` back to the symplectic form of `T*B/Λ`. -/
theorem exists_periodTorusBundle_iff_toHomology_torsorCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (h.torsorCocycle hσc hsm hs hL) = 0 := by
  rw [← h.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero hσc hsm hs hL hU,
    h.exists_isLagrangianMap_iff_exists_periodTorusBundle hσc]

section Section

variable {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b) (hs₀m : ContMDiff J I ∞ s₀)
  {α : ι → SmoothForm J B ℝ 1}
  (hα : ∀ i, ∀ y ∈ U i, (mextDerivₗ J 1 (α i)).val y = (SmoothForm.mpullback s₀ hs₀m σ).val y)

include hs₀ in
/-- **The Lagrangian class does not depend on the section.** Let `s` and `s'` be smooth sections of
`π`, and let `α i` and `α' i` be local primitives of `s^* σ` and of `s'^* σ` on the same open sets
`U i`. Their primitive cocycles have the same class in the degree one Čech cohomology of the cover
with values in `Z¹/Λ`: both are the class of the torsor cocycle of the sections `Φ_s ∘ α i`. -/
theorem toHomology_primitiveCocycle_eq_of_section {s₁ : B → M} (hs₁ : ∀ b, π (s₁ b) = b)
    (hs₁m : ContMDiff J I ∞ s₁) {α' : ι → SmoothForm J B ℝ 1}
    (hα' : ∀ i, ∀ y ∈ U i,
      (mextDerivₗ J 1 (α' i)).val y = (SmoothForm.mpullback s₁ hs₁m σ).val y) :
    Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) =
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα') :=
  (h.toHomology_torsorCocycle_eq_primitiveCocycle hσc
      (fun i ↦ (h.contMDiff_sectionMapGraph hσc hs₀ hs₀m (α i)).contMDiffOn)
      (fun i b _ ↦ h.proj_sectionMapGraph hσc hs₀ (α i) b)
      (h.eval₂_mfderiv_sectionMapGraph_eq_zero hσc hs₀ hs₀m hα) hs₀ hs₀m hα).symm.trans
    (h.toHomology_torsorCocycle_eq_primitiveCocycle hσc _ _ _ hs₁ hs₁m hα')

include hs₀ in
/-- **The Lagrangian class of a section vanishes exactly when there is a Lagrangian section.** For
a smooth section `s` of `π` and local primitives `α i` of `s^* σ` on an open cover `(U i)` of `B`,
the class of the primitive cocycle `[α j - α i]` in the degree one Čech cohomology of the cover
with values in `Z¹/Λ` is zero if and only if `π` has a smooth Lagrangian section. -/
theorem exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) = 0 := by
  rw [← h.toHomology_torsorCocycle_eq_primitiveCocycle hσc
    (fun i ↦ (h.contMDiff_sectionMapGraph hσc hs₀ hs₀m (α i)).contMDiffOn)
    (fun i b _ ↦ h.proj_sectionMapGraph hσc hs₀ (α i) b)
    (h.eval₂_mfderiv_sectionMapGraph_eq_zero hσc hs₀ hs₀m hα) hs₀ hs₀m hα]
  exact h.exists_isLagrangianMap_iff_toHomology_torsorCocycle_eq_zero hσc _ _ _ hU

include hs₀ in
/-- **The Lagrangian class of a section vanishes exactly when the fibration is its model
`T*B/Λ`.** For a smooth section `s` of `π` and local primitives `α i` of `s^* σ` on an open cover
`(U i)` of `B`, the class of the primitive cocycle vanishes if and only if there is a
diffeomorphism `T*B/Λ ≃ M` over `B` from the period torus bundle pulling `σ` back to the
symplectic form of `T*B/Λ`. -/
theorem exists_periodTorusBundle_iff_toHomology_primitiveCocycle_eq_zero
    (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ Ψ : h.periodTorusBundle hσc ≃ₘ⟮J.prod 𝓘(ℝ, F →L[ℝ] ℝ), I⟯ M,
        (∀ y, π (Ψ y) = CotangentBundle.TorusBundle.proj _ y) ∧
          SmoothForm.mpullback Ψ Ψ.contMDiff σ =
            CotangentBundle.TorusBundle.symplecticForm _
              (h.isClosedLatticeFamily_periodLatticeFamily hσc)) ↔
      Topology.CechOne.toHomology (closedFormModPresheaf J (h.periodLattice hσc)) U
        (primitiveCocycle (h.periodLattice hσc) hα) = 0 := by
  rw [← h.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero hσc hs₀ hs₀m hα hU,
    h.exists_isLagrangianMap_iff_exists_periodTorusBundle hσc]

include hs₀ in
/-- **The Lagrangian class in `H¹(B; Z¹/Λ)` is the obstruction to a Lagrangian section.** The
class of the closed two-form `s^* σ` in the Čech cohomology of `B` with values in `Z¹/Λ`, which
does not depend on a cover, vanishes if and only if `π` has a smooth Lagrangian section. -/
theorem exists_isLagrangianMap_iff_primitiveCechClass_eq_zero :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ (∀ b, π (s' b) = b) ∧ hσ.IsLagrangianMap J s') ↔
      primitiveCechClass (h.periodLattice hσc) (SmoothForm.mpullback s₀ hs₀m σ)
        (hσc.mpullback s₀ hs₀m) = 0 := by
  -- the class vanishes exactly when its representative on a cover with primitives does
  obtain ⟨U, α, hU, hα⟩ := exists_isOpenCover_primitive (hσc.mpullback s₀ hs₀m)
  exact (h.exists_isLagrangianMap_iff_toHomology_primitiveCocycle_eq_zero hσc hs₀ hs₀m hα
    hU.exists_mem).trans (primitiveCechClass_eq_zero_iff hU hα _).symm

include hs₀ in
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
      primitiveCechClass (h.periodLattice hσc) (SmoothForm.mpullback s₀ hs₀m σ)
        (hσc.mpullback s₀ hs₀m) = 0 := by
  rw [← h.exists_isLagrangianMap_iff_primitiveCechClass_eq_zero hσc hs₀ hs₀m,
    h.exists_isLagrangianMap_iff_exists_periodTorusBundle hσc]

end Section

end Cohomology

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

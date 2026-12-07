/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Connecting
import TauCeti.Geometry.Manifold.ContMDiff.Subtype
import TauCeti.Geometry.Manifold.DifferentialForm.Cutoff
import TauCeti.Topology.Sets.OpenCover

/-!
# The Chern class of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M` and let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`. Each fibre of `π` is a torsor over the torus `T*_b B ⧸ Λ_b`
(`IsLagrangianTorusFibration.fiberAddTorsor`), so `π` is an affine bundle over the torus bundle
`T*B/Λ`. This file attaches to `π` the classes of this affine torus bundle, built from arbitrary
smooth local sections, with no reference to the symplectic form on the sections, and compares
them with Duistermaat's Lagrangian class (`IsLagrangianTorusFibration.lagrangianClass`).

* **The torus bundle class.** Smooth local sections `s i` of `π` over the members `U i` of an open
  cover differ, near every point, by smooth one-forms modulo `Λ`
  (`IsLagrangianTorusFibration.fiberVSub_mem_formModSections`). So their differences
  `t_ij = s j -ᵥ s i` form a Čech one-cocycle with values in the sheaf `Ω¹/Λ` of all smooth
  one-forms modulo `Λ` (`TauCeti.formModPresheaf J ⊤ Λ`), the sheaf of smooth sections of `T*B/Λ`
  (`IsLagrangianTorusFibration.smoothTorsorCocycle`). Its class in the Čech cohomology
  `H¹(B; Ω¹/Λ)` of `B` depends neither on the sections nor on the cover
  (`IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`); this is the
  **torus bundle class** of `π` (`IsLagrangianTorusFibration.torusBundleClass`).
* **The obstruction to a section.** A coboundary `t = δβ` glues the points at difference `-β_i`
  from `s i` into a smooth global section, so the torus bundle class vanishes exactly when `π` has
  a smooth section (`IsLagrangianTorusFibration.exists_section_iff_torusBundleClass_eq_zero`),
  that is, when `π` is trivial as an affine bundle over `T*B/Λ`.
* **Comparison with the Lagrangian class.** Local Lagrangian sections are in particular smooth
  local sections, so the inclusion `Z¹/Λ → Ω¹/Λ` of closed one-forms modulo `Λ` into all one-forms
  modulo `Λ` (`TauCeti.formModPresheafInclusion`) sends the Lagrangian class to the torus bundle
  class (`IsLagrangianTorusFibration.cechCohomology_map_lagrangianClass`).
* **The Chern class.** The short exact sequence `0 → Λ → Ω¹ → Ω¹/Λ → 0`
  (`TauCeti.formModSequence_shortExact J ⊤ Λ`) has a connecting map
  `δ : H¹(B; Ω¹/Λ) → H²(B; Λ)`. With the additive convention `s_j = s_i + t_ij` for the
  transition sections, the **Chern class** of `π` is `c(π) = -δ[t]`
  (`IsLagrangianTorusFibration.chernClass`). It vanishes for a fibration with a smooth section
  (`IsLagrangianTorusFibration.chernClass_eq_zero_of_section`).
* **The Lagrangian class under the connecting map.** The inclusion of Duistermaat's sequence
  `0 → Λ → Z¹ → Z¹/Λ → 0` into `0 → Λ → Ω¹ → Ω¹/Λ → 0` (`TauCeti.formModSequenceMap`) commutes
  with the connecting maps. Hence the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` of Duistermaat's
  sequence sends the Lagrangian class to **minus the Chern class**
  (`IsLagrangianTorusFibration.cechCohomology_map_cechCohomologyδ_lagrangianClass`), read in
  `H²(B; Λ)` through the map induced by the inclusion of the sheaves `Λ` of the two sequences.

Here `H²(B; Λ)` is the Čech cohomology of the sheaf of local smooth one-forms with values in the
period lattice (`TauCeti.formLatticeSheaf J ⊤ Λ`). The connecting maps of Čech cohomology are
available on compact bases for sheaves of modules in the universe of the base, so the last part
takes a compact base `B` in `Type`.

All declarations are in the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`.

## Main definitions

* `IsLagrangianTorusFibration.smoothTorsorCocycle`: the torsor cocycle of smooth local sections,
  with values in `Ω¹/Λ`.
* `IsLagrangianTorusFibration.torusBundleClass`: the torus bundle class of `π` in `H¹(B; Ω¹/Λ)`.
* `IsLagrangianTorusFibration.chernClass`: the Chern class `-δ[t]` of `π` in `H²(B; Λ)`.

## Main results

* `IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`: every open cover
  with smooth local sections computes the torus bundle class.
* `IsLagrangianTorusFibration.exists_section_iff_torusBundleClass_eq_zero`: the torus bundle class
  vanishes exactly when `π` has a smooth section.
* `IsLagrangianTorusFibration.cechCohomology_map_lagrangianClass`: the Lagrangian class maps to the
  torus bundle class under `H¹(B; Z¹/Λ) → H¹(B; Ω¹/Λ)`.
* `IsLagrangianTorusFibration.cechCohomology_map_cechCohomologyδ_lagrangianClass`: the connecting
  map of `0 → Λ → Z¹ → Z¹/Λ → 0` sends the Lagrangian class to minus the Chern class.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Chern class of a Lagrangian torus fibration and its relation with the
  Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3.
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
* L. I. Nicolaescu, *Lectures on the Geometry of Manifolds*, 3rd ed., World Scientific, 2020,
  Remark 8.2.2 (the classification of torus bundles through an exponential sequence).
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace Filter
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### Differences of smooth local sections -/

section Difference

include hσc in
/-- **Two smooth local sections differ by a local one-form.** If `s` and `s'` are smooth sections
of `π` over an open set `V`, then near every point `b` of `V` the differences `s' y -ᵥ s y` are the
classes of the values of a smooth one-form `γ` on `B`. -/
theorem exists_eventually_fiberVSub_eq_mk_of_contMDiffOn {V : Opens B} {s s' : B → M}
    (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b) (hs'm : ContMDiffOn J I ∞ s' V)
    (hs' : ∀ b ∈ V, π (s' b) = b) {b : B} (hb : b ∈ V) :
    ∃ γ : SmoothForm J B ℝ 1, ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ V,
      h.fiberVSub hσc y ⟨s' y, hs' y hy⟩ ⟨s y, hs y hy⟩ =
        QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y) := by
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
    contMDiff_subtypeVal
  -- Over `V`, `s'` is `s` moved by a one-form `a` on `V`.
  obtain ⟨a, ha⟩ := h'.exists_eventually_sectionMapGraph_eq hσc' (h.proj_restrictSection hs)
    (h.contMDiff_restrictSection hsm hs) (h.contMDiff_restrictSection hs'm hs')
    (h.proj_restrictSection hs') ⟨b, hb⟩
  -- Near `b`, `a` is the restriction of a one-form `γ` on `B`.
  obtain ⟨γ, hγ⟩ := SmoothForm.exists_eventually_mpullback_subtype_val_eq a ⟨b, hb⟩
  have hev : ∀ᶠ y : V in 𝓝 ⟨b, hb⟩,
      h.fiberVSub hσc y ⟨s' y, hs' y y.property⟩ ⟨s y, hs y y.property⟩ =
        QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y) := by
    filter_upwards [ha, hγ] with y hy hyγ
    -- The values of `γ` and `a` at `y` are the same covector.
    have hγa : SmoothForm.degreeOneEquiv γ (y : B) = SmoothForm.degreeOneEquiv a y :=
      ((SmoothForm.degreeOneEquiv_mpullback contMDiff_subtypeVal γ y).trans
        (SmoothForm.degreeOneEquiv γ y).comp_mfderiv_subtype_val).symm.trans
        (SmoothForm.degreeOneEquiv_apply_inj.2 hyγ)
    -- Over `V`, `s' y` is `(-a_y) • s y`; `coe_restrictSection` reads the restricted sections as
    -- `s` and `s'`.
    have hy1 : (h.fiberAction hσc y (-SmoothForm.degreeOneEquiv a y) ⟨s y, hs y y.property⟩ :
        M) = s' y :=
      (congrArg (fun x ↦ (h.fiberAction hσc y (-SmoothForm.degreeOneEquiv a y) x : M))
        (Subtype.ext (h.coe_restrictSection hs y))).symm.trans <|
      (h.coe_fiberAction_restrictPreimage hσc V y _ _).symm.trans <|
        (congrArg Subtype.val ((h'.sectionMap_mk hσc' (h.proj_restrictSection hs) y _).symm.trans
          ((h'.sectionMapGraph_apply hσc' (h.proj_restrictSection hs) a y).symm.trans
            hy.1))).trans (h.coe_restrictSection hs' y)
    refine (h.fiberVSub_eq_mk_iff hσc).2 (Subtype.ext ?_)
    rw [hγa]
    exact hy1
  rw [nhds_subtype_eq_comap, eventually_comap] at hev
  exact ⟨γ, hev.mono fun y hy hyV ↦ hy ⟨y, hyV⟩ rfl⟩

include hσc in
/-- **Two smooth local sections differ by a section of `Ω¹/Λ`.** If `s` and `s'` are smooth
sections of `π` over an open set `V`, the differences `s' y -ᵥ s y`, `y ∈ V`, are, near every
point of `V`, the classes of a smooth one-form: they form a section over `V` of the sheaf `Ω¹/Λ` of
smooth sections of the torus bundle `T*B/Λ`. -/
theorem fiberVSub_mem_formModSections {V : Opens (TopCat.of B)} {s s' : B → M}
    (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b) (hs'm : ContMDiffOn J I ∞ s' V)
    (hs' : ∀ b ∈ V, π (s' b) = b) :
    (fun y : (V : Set B) ↦ h.fiberVSub hσc y ⟨s' y, hs' y y.property⟩ ⟨s y, hs y y.property⟩) ∈
      formModSections J ⊤ (h.periodLatticeFamily hσc) (V : Set B) := by
  refine mem_formModSections_iff.2 fun b ↦ ?_
  obtain ⟨γ, hγs⟩ := h.exists_eventually_fiberVSub_eq_mk_of_contMDiffOn hσc (V := V) hsm hs hs'm
    hs' b.property
  exact ⟨γ, Eventually.of_forall fun _ ↦ AddSubgroup.mem_top _,
    ((continuous_subtypeVal.tendsto b).eventually hγs).mono fun y hy ↦ hy y.property⟩

include hσc in
/-- **A section at a smooth difference from a smooth local section is smooth.** Let `s` be a smooth
section of `π` over an open set `V`, and `s'` a section of `π` whose differences `s' y -ᵥ s y` near
a point `b ∈ V` are the classes of the values of a smooth one-form `γ` on `B`. Then `s'` is smooth
at `b`: near `b` it is `s` moved by `γ`. -/
theorem contMDiffAt_of_eventually_fiberVSub_eq_mk {V : Opens B} {s s' : B → M}
    (hsm : ContMDiffOn J I ∞ s V) (hs : ∀ b ∈ V, π (s b) = b) (hs' : ∀ b, π (s' b) = b)
    (γ : SmoothForm J B ℝ 1) {b : B} (hb : b ∈ V)
    (hγ : ∀ᶠ y in 𝓝 b, ∀ hy : y ∈ V, h.fiberVSub hσc y ⟨s' y, hs' y⟩ ⟨s y, hs y hy⟩ =
      QuotientAddGroup.mk (SmoothForm.degreeOneEquiv γ y)) :
    ContMDiffAt J I ∞ s' b := by
  classical
  have h' := h.restrictPreimage V
  have hσc' := hσc.mpullback (Subtype.val : V.comap ⟨π, h.contMDiff.continuous⟩ → M)
    contMDiff_subtypeVal
  -- The section `s` moved by `γ`, over `V`.
  set g : B → M := fun y ↦ if hy : y ∈ V then
    (h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩ : M) else s y
  have hg (y : B) (hy : y ∈ V) :
      g y = h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hy⟩ := by
    simp [g, hy]
  -- Over `V`, `g` is the restricted section moved by the restriction `γV` of `γ`, so it is smooth.
  set γV := SmoothForm.mpullback (Subtype.val : V → B) contMDiff_subtypeVal γ
  set m := h'.sectionMapGraph hσc' (h.proj_restrictSection hs) γV
  have hm : Subtype.val ∘ m = g ∘ Subtype.val := funext fun y ↦ by
    have hγV : SmoothForm.degreeOneEquiv γV y = SmoothForm.degreeOneEquiv γ (y : B) :=
      (SmoothForm.degreeOneEquiv_mpullback contMDiff_subtypeVal γ y).trans
        (SmoothForm.degreeOneEquiv γ y).comp_mfderiv_subtype_val
    rw [Function.comp_apply, Function.comp_apply, hg y y.property]
    refine (congrArg Subtype.val ((h'.sectionMapGraph_apply hσc' _ γV y).trans
      (h'.sectionMap_mk hσc' (h.proj_restrictSection hs) y _))).trans ?_
    rw [h.coe_fiberAction_restrictPreimage hσc, hγV]
    simp only [coe_restrictSection]
    -- The covector `-γ_y` is negated in `F →L[ℝ] ℝ` on the left, as stated in
    -- `coe_fiberAction_restrictPreimage`, and in `T*_y B` on the right; `T_y B` is `F` by
    -- definition.
    rfl
  have hgm : ContMDiffAt J I ∞ g b := by
    have h1 : ContMDiffAt J I ∞ (Subtype.val ∘ m) ⟨b, hb⟩ :=
      (ContMDiffAt.subtypeVal_comp_iff _ m _).2
        (h'.contMDiff_sectionMapGraph hσc' _ (h.contMDiff_restrictSection hsm hs) γV _)
    rw [hm] at h1
    exact contMDiffAt_subtype_iff.1 h1
  -- Near `b`, `s'` is `g`: both have the difference `[γ_y]` from `s y`.
  refine hgm.congr_of_eventuallyEq ?_
  filter_upwards [hγ, V.isOpen.mem_nhds hb] with y hy hyV
  rw [hg y hyV]
  let _ := h.fiberAddTorsor hσc y
  have hd : (⟨s' y, hs' y⟩ : π ⁻¹' {y}) -ᵥ ⟨s y, hs y hyV⟩ =
      h.fiberAction hσc y (-SmoothForm.degreeOneEquiv γ y) ⟨s y, hs y hyV⟩ -ᵥ ⟨s y, hs y hyV⟩ := by
    rw [fiberAddTorsor_vsub, fiberAddTorsor_vsub, hy hyV, fiberVSub_fiberAction_neg]
  exact congrArg Subtype.val (vsub_left_cancel hd)

end Difference

/-! ### The torsor cocycle of smooth local sections -/

section Torsor

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)

/-- **The torsor cochain of smooth local sections** `s i` of `π` over the members `U i` of a
family of opens: on `U i ∩ U j`, the differences `s j -ᵥ s i` modulo the period lattice, a section
of the sheaf `Ω¹/Λ` of smooth sections of the torus bundle `T*B/Λ`. In the additive notation of
transition sections, `s_j = s_i + t_ij`. -/
def smoothTorsorCochain (i j : ι) :
    (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j)) :=
  formModPresheaf.mk _ <| h.fiberVSub_mem_formModSections hσc (V := U i ⊓ U j)
    ((hsm i).mono inf_le_left) (fun b hb ↦ hs i b hb.1) ((hsm j).mono inf_le_right)
    (fun b hb ↦ hs j b hb.2)

/-- The torsor cochain of smooth local sections at a point `y` of `U i ∩ U j` is the difference
`s j y -ᵥ s i y`. -/
@[simp]
theorem smoothTorsorCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    formModPresheaf.val (h.smoothTorsorCochain hσc hsm hs i j) y =
      h.fiberVSub hσc y ⟨s j y, hs j y y.property.2⟩ ⟨s i y, hs i y y.property.1⟩ :=
  formModPresheaf.val_mk _ _ _

/-- **The torsor cochain of smooth local sections is a Čech one-cocycle**: on
`U i ∩ U j ∩ U k`, `(s k -ᵥ s j) - (s k -ᵥ s i) + (s j -ᵥ s i) = 0`. -/
theorem smoothTorsorCochain_mem_cocycles₁ :
    h.smoothTorsorCochain hσc hsm hs ∈
      Topology.CechOne.cocycles₁ (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U := by
  rw [Topology.CechOne.mem_cocycles₁_iff]
  intro i j k
  refine formModPresheaf.ext fun y ↦ ?_
  simp only [formModPresheaf_add_apply, formModPresheaf_sub_apply,
    formModPresheaf_map_apply, smoothTorsorCochain_apply, formModPresheaf_zero_apply]
  let _ := h.fiberAddTorsor hσc (y : B)
  simp only [← fiberAddTorsor_vsub]
  rw [← vsub_add_vsub_cancel (⟨s k y, hs k y y.property.2⟩ : π ⁻¹' {(y : B)})
      ⟨s j y, hs j y y.property.1.2⟩ ⟨s i y, hs i y y.property.1.1⟩]
  abel

/-- **The torsor cocycle of smooth local sections** `s i` over the members `U i`, with values in
the sheaf `Ω¹/Λ` of smooth sections of `T*B/Λ`. When the `U i` cover `B`, its class in the Čech
cohomology of the cover represents the torus bundle class of `π`. -/
def smoothTorsorCocycle :
    Topology.CechOne.cocycles₁ (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U :=
  ⟨h.smoothTorsorCochain hσc hsm hs, h.smoothTorsorCochain_mem_cocycles₁ hσc hsm hs⟩

@[simp]
theorem coe_smoothTorsorCocycle :
    (h.smoothTorsorCocycle hσc hsm hs :
        ∀ i j, (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j))) =
      h.smoothTorsorCochain hσc hsm hs :=
  (rfl)

/-- **Lagrangian sections are smooth sections.** For local Lagrangian sections `s i`, the torsor
cocycle with values in `Z¹/Λ` (`IsLagrangianTorusFibration.torsorCocycle`), carried to `Ω¹/Λ` by
the inclusion `Z¹/Λ → Ω¹/Λ`, is their torsor cocycle as smooth local sections. -/
@[simp]
theorem cocyclesMap₁OfHom_torsorCocycle
    (hL : ∀ i, ∀ b ∈ U i, ∀ v w : TangentSpace J b,
      SmoothBundleForm.eval₂ σ (s i b) (mfderiv J I (s i) b v) (mfderiv J I (s i) b w) = 0) :
    Topology.CechOne.cocyclesMap₁OfHom U
        (formModPresheafInclusion J (h.periodLatticeFamily hσc) fun _ ↦ le_top)
        (h.torsorCocycle hσc hsm hs hL) =
      h.smoothTorsorCocycle hσc hsm hs :=
  Subtype.ext <| funext fun _ ↦ funext fun _ ↦ formModPresheaf.ext fun _ ↦ by
    rw [Topology.CechOne.cocyclesMap₁OfHom_apply_coe, Topology.CechOne.cochainsMap₁OfHom_apply,
      formModPresheafInclusion_app_apply, coe_torsorCocycle, coe_smoothTorsorCocycle,
      torsorCochain_apply, smoothTorsorCochain_apply]

/-- **Two families of smooth local sections have cohomologous torsor cochains.** For smooth local
sections `s i` and `s' i` over the same family of opens `U i`, the torsor cochain of the `s i`
minus that of the `s' i` is the coboundary of the differences `s i -ᵥ s' i`. -/
theorem exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b) :
    ∃ β, Topology.CechOne.d₀₁ (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U β =
      h.smoothTorsorCochain hσc hsm hs - h.smoothTorsorCochain hσc hs'm hs' := by
  refine ⟨fun i ↦ formModPresheaf.mk _ (h.fiberVSub_mem_formModSections hσc
    (V := U i) (hs'm i) (hs' i) (hsm i) (hs i)), ?_⟩
  refine funext fun i ↦ funext fun j ↦ formModPresheaf.ext fun y ↦ ?_
  simp only [formModPresheaf_d₀₁_apply, formModPresheaf.val_mk, Pi.sub_apply,
    formModPresheaf_sub_apply, smoothTorsorCochain_apply]
  -- Read every difference from the base point `s' i y`.
  let _ := h.fiberAddTorsor hσc (y : B)
  simp only [← fiberAddTorsor_vsub]
  rw [← vsub_sub_vsub_cancel_right (⟨s j y, hs j y y.property.2⟩ : π ⁻¹' {(y : B)})
      ⟨s' j y, hs' j y y.property.2⟩ ⟨s' i y, hs' i y y.property.1⟩,
    ← vsub_sub_vsub_cancel_right (⟨s j y, hs j y y.property.2⟩ : π ⁻¹' {(y : B)})
      ⟨s i y, hs i y y.property.1⟩ ⟨s' i y, hs' i y y.property.1⟩]
  abel

/-- **The torsor cochain of one section is zero**: the differences of a smooth local section
with itself vanish. -/
@[simp]
theorem smoothTorsorCochain_const {s₀ : B → M} (hs₀m : ContMDiff J I ∞ s₀)
    (hs₀ : ∀ b, π (s₀ b) = b) :
    h.smoothTorsorCochain hσc (U := U) (fun _ ↦ hs₀m.contMDiffOn) (fun _ b _ ↦ hs₀ b) = 0 := by
  refine funext fun i ↦ funext fun j ↦ formModPresheaf.ext fun y ↦ ?_
  let _ := h.fiberAddTorsor hσc (y : B)
  rw [smoothTorsorCochain_apply, ← fiberAddTorsor_vsub, vsub_self, Pi.zero_apply, Pi.zero_apply,
    formModPresheaf_zero_apply]

/-- A coboundary `t = δβ` of the torsor cochain of smooth local sections `s i` glues the points at
difference `-β_i` from `s i` into a smooth global section of `π`. -/
private theorem exists_section_of_d₀₁_eq_smoothTorsorCochain (hU : ∀ b, ∃ i, b ∈ U i)
    {β : ∀ i, (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)).obj (op (U i))}
    (hβ : Topology.CechOne.d₀₁ (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U β =
      h.smoothTorsorCochain hσc hsm hs) :
    ∃ s' : B → M, ContMDiff J I ∞ s' ∧ ∀ b, π (s' b) = b := by
  choose idx hidx using hU
  -- The glued section: the point at difference `-β_i` from `s i`, for `i` the chosen index.
  set c : ∀ y : B, (TangentSpace J y →L[ℝ] ℝ) ⧸ h.periodLatticeFamily hσc y := fun y ↦
    -formModPresheaf.val (β (idx y)) ⟨y, hidx y⟩
  set s' : B → M := fun y ↦ h.fiberAction hσc y (-(c y).out) ⟨s (idx y) y, hs _ y (hidx y)⟩
  have hs' (y : B) : π (s' y) = y := (h.fiberAction hσc y _ _).property
  -- Its difference from every `s i` is `-β_i`, by the relation `β_k - β_i = t_ik`.
  have hβs (i : ι) (y : B) (hy : y ∈ U i) :
      h.fiberVSub hσc y ⟨s' y, hs' y⟩ ⟨s i y, hs i y hy⟩ =
        formModPresheaf.val (-β i) ⟨y, hy⟩ := by
    have hik := congrArg (formModPresheaf.val · (⟨y, Opens.mem_inf.2 ⟨hy, hidx y⟩⟩ :
      ((U i ⊓ U (idx y) : Opens (TopCat.of B)) : Set B))) (congrFun (congrFun hβ i) (idx y))
    simp only [formModPresheaf_d₀₁_apply, smoothTorsorCochain_apply] at hik
    have hk : h.fiberVSub hσc y ⟨s' y, hs' y⟩ ⟨s (idx y) y, hs _ y (hidx y)⟩ = c y :=
      ((h.fiberVSub_eq_mk_iff hσc).2 rfl).trans (QuotientAddGroup.out_eq' _)
    let _ := h.fiberAddTorsor hσc y
    rw [← fiberAddTorsor_vsub, ← vsub_add_vsub_cancel _ ⟨s (idx y) y, hs _ y (hidx y)⟩,
      fiberAddTorsor_vsub, fiberAddTorsor_vsub, hk, ← hik]
    simp only [c, formModPresheaf_neg_apply]
    abel
  refine ⟨s', fun b ↦ ?_, hs'⟩
  -- Near `b`, `-β_i` is the class of a one-form, so `s'` is `s i` moved by that one-form.
  obtain ⟨γ, -, hγ⟩ := formModPresheaf.exists_eventually_val_eq (-β (idx b)) ⟨b, hidx b⟩
  rw [nhds_subtype_eq_comap, eventually_comap] at hγ
  exact h.contMDiffAt_of_eventually_fiberVSub_eq_mk hσc (V := U (idx b)) (hsm _) (hs _) hs' γ
    (hidx b) (hγ.mono fun y hy hyV ↦ (hβs _ y hyV).trans (hy ⟨y, hyV⟩ rfl))

/-- **The torsor cochain is a coboundary exactly when `π` has a smooth section.** For smooth local
sections `s i` of `π` over the members of an open cover `(U i)` of `B`, `π` has a smooth global
section exactly when their torsor cochain is the coboundary of sections `β i` of `Ω¹/Λ` over the
`U i`: a coboundary `t = δβ` glues the points at difference `-β_i` from `s i`. -/
theorem exists_section_iff_exists_d₀₁_eq_smoothTorsorCochain (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ ∀ b, π (s' b) = b) ↔
      ∃ β, Topology.CechOne.d₀₁ (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U β =
        h.smoothTorsorCochain hσc hsm hs := by
  refine ⟨fun ⟨s₀, hs₀m, hs₀⟩ ↦ ?_, fun ⟨_, hβ⟩ ↦
    h.exists_section_of_d₀₁_eq_smoothTorsorCochain hσc hsm hs hU hβ⟩
  -- Compare with the torsor cochain of the global section, which is zero.
  obtain ⟨β, hβ⟩ := h.exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain hσc hsm hs
    (fun _ ↦ hs₀m.contMDiffOn) (fun _ b _ ↦ hs₀ b)
  rw [h.smoothTorsorCochain_const hσc hs₀m hs₀, sub_zero] at hβ
  exact ⟨β, hβ⟩

end Torsor

/-! ### Refining the torsor cocycle of smooth local sections -/

section Refinement

variable {ι κ : Type w} {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)}
  {s : ι → B → M} (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (φ : Limits.FormalCoproduct.mk κ V ⟶ Limits.FormalCoproduct.mk ι U)

/-- **The torsor cocycle of smooth local sections is natural under refinement**: restricted along
a refinement `φ`, the torsor cocycle of smooth local sections `s i` over the `U i` is the torsor
cocycle of the sections `s (φ k)` over the members `V k` of the refinement. -/
@[simp]
theorem cocyclesMap₁_smoothTorsorCocycle :
    Topology.CechOne.cocyclesMap₁ φ (h.smoothTorsorCocycle hσc hsm hs) =
      h.smoothTorsorCocycle hσc (fun k ↦ (hsm (φ.f k)).mono (leOfHom (φ.φ k)))
        (fun k b hb ↦ hs (φ.f k) b (leOfHom (φ.φ k) hb)) :=
  Subtype.ext <| funext fun _ ↦ funext fun _ ↦ formModPresheaf.ext fun _ ↦ by
    rw [Topology.CechOne.cocyclesMap₁_apply_coe, Topology.CechOne.cochainsMap₁_apply,
      formModPresheaf_map_apply, coe_smoothTorsorCocycle, coe_smoothTorsorCocycle,
      smoothTorsorCochain_apply, smoothTorsorCochain_apply]

end Refinement

/-! ### The torus bundle class -/

section Class

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)

/-- **The class of the torsor cocycle does not depend on the smooth local sections**: on a fixed
family of opens, two families of smooth local sections have torsor cocycles with the same class in
the Čech cohomology of the family with values in `Ω¹/Λ`. -/
theorem toHomology_smoothTorsorCocycle_eq {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b) :
    Topology.CechOne.toHomology (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hsm hs) =
      Topology.CechOne.toHomology (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hs'm hs') := by
  rw [Topology.CechOne.toHomology_eq_iff]
  exact h.exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain hσc hsm hs hs'm hs'

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] [IsManifold J ∞ B] [T2Space M]
  [BoundarylessManifold I M] [T2Space B] [BoundarylessManifold J B] in
include h in
/-- **Smooth local sections over an open cover.** The base of a regular Lagrangian torus
fibration `π` has an open cover `(U b)`, indexed by its points, together with smooth sections
`s b` of `π` over the `U b`, since `π` is a surjective submersion. -/
theorem exists_isOpenCover_contMDiffOn_section :
    ∃ (U : B → Opens (TopCat.of B)) (s : B → B → M), IsOpenCover U ∧
      (∀ i, ContMDiffOn J I ∞ (s i) (U i)) ∧ ∀ i, ∀ b ∈ U i, π (s i b) = b := by
  choose W hW hbW s hsm hs using h.isSubmersion.exists_contMDiffOn_section_of_surjective
    h.surjective
  exact ⟨fun b ↦ ⟨W b, hW b⟩, s, IsOpenCover.of_forall_exists_mem fun b ↦ ⟨b, hbW b⟩, hsm, hs⟩

/-- Two open covers with smooth local sections give the same class in `H¹(B; Ω¹/Λ)`: both
restrict to the cover by the pairwise intersections, where the restricted torsor cocycles have the
same class. -/
private theorem toCechCohomology_toHomology_smoothTorsorCocycle_eq {κ : Type u}
    {V : κ → Opens (TopCat.of B)} (hU : IsOpenCover U) (hV : IsOpenCover V) {s' : κ → B → M}
    (hs'm : ∀ k, ContMDiffOn J I ∞ (s' k) (V k)) (hs' : ∀ k, ∀ b ∈ V k, π (s' k b) = b) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (formModPresheaf J ⊤ (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.smoothTorsorCocycle hσc hsm hs)) =
      (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 V hV).app
        (formModPresheaf J ⊤ (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ V (h.smoothTorsorCocycle hσc hs'm hs')) :=
  Topology.CechOne.toCechCohomology_toHomology_eq_of_toHomology_inf_eq hU hV <| by
    rw [cocyclesMap₁_smoothTorsorCocycle, cocyclesMap₁_smoothTorsorCocycle,
      h.toHomology_smoothTorsorCocycle_eq hσc]

/-- **The torus bundle class** of a regular Lagrangian torus fibration `π` in the Čech cohomology
`H¹(B; Ω¹/Λ)` of `B` with values in the sheaf of smooth sections of the torus bundle `T*B/Λ`: the
image of the class of the torsor cocycle `s j -ᵥ s i` of smooth local sections `s i` of `π` over
an open cover of `B`. Every such cover and every choice of the sections give this class
(`IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`). -/
def torusBundleClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
      (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) :=
  have hc := h.exists_isOpenCover_contMDiffOn_section
  (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 _ hc.choose_spec.choose_spec.1).app _
    (Topology.CechOne.toHomology _ _ (h.smoothTorsorCocycle hσc hc.choose_spec.choose_spec.2.1
      hc.choose_spec.choose_spec.2.2))

/-- **Every cover computes the torus bundle class.** For smooth local sections `s i` of `π` over
the members of an open cover `(U i)` of `B`, the image of the class of their torsor cocycle in
`H¹(B; Ω¹/Λ)` is the torus bundle class of `π`. -/
theorem toCechCohomology_toHomology_smoothTorsorCocycle (hU : IsOpenCover U) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (formModPresheaf J ⊤ (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.smoothTorsorCocycle hσc hsm hs)) =
      h.torusBundleClass hσc :=
  h.toCechCohomology_toHomology_smoothTorsorCocycle_eq hσc hsm hs hU _ _ _

/-- **The torus bundle class vanishes exactly when the torsor cocycle is a coboundary**, on any
open cover carrying smooth local sections: since `Ω¹/Λ` is a sheaf, the map from the Čech
cohomology of the cover to `H¹(B; Ω¹/Λ)` is injective. -/
theorem torusBundleClass_eq_zero_iff (hU : IsOpenCover U) :
    h.torusBundleClass hσc = 0 ↔
      Topology.CechOne.toHomology (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hsm hs) = 0 := by
  rw [← h.toCechCohomology_toHomology_smoothTorsorCocycle hσc hsm hs hU,
    Topology.CechOne.toHomology_eq_zero_iff]
  exact Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff
    (formModSheaf J ⊤ (h.periodLatticeFamily hσc)) hU _

/-- **The torus bundle class is the obstruction to a smooth section.** A regular Lagrangian torus
fibration `π` has a smooth global section exactly when its torus bundle class vanishes, that is,
exactly when `π` is trivial as an affine bundle over the torus bundle `T*B/Λ`. -/
theorem exists_section_iff_torusBundleClass_eq_zero :
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔ h.torusBundleClass hσc = 0 := by
  obtain ⟨U, s, hU, hsm, hs⟩ := h.exists_isOpenCover_contMDiffOn_section
  rw [h.torusBundleClass_eq_zero_iff hσc hsm hs hU, Topology.CechOne.toHomology_eq_zero_iff,
    h.exists_section_iff_exists_d₀₁_eq_smoothTorsorCochain hσc hsm hs hU.exists_mem]
  rfl

/-- **The Lagrangian class determines the torus bundle class.** The map
`H¹(B; Z¹/Λ) → H¹(B; Ω¹/Λ)` induced by the inclusion of closed one-forms modulo `Λ` into all
one-forms modulo `Λ` sends the Lagrangian class of `π` to its torus bundle class: local Lagrangian
sections are smooth local sections. -/
theorem cechCohomology_map_lagrangianClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (formModPresheafInclusion J (h.periodLatticeFamily hσc) fun _ ↦ le_top)
        (h.lagrangianClass hσc) =
      h.torusBundleClass hσc := by
  obtain ⟨U, s, hU, hsm, hs, hL⟩ := h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero
    hσc
  rw [← h.toCechCohomology_toHomology_torsorCocycle hσc hsm hs hL hU,
    ← h.toCechCohomology_toHomology_smoothTorsorCocycle hσc hsm hs hU,
    ← h.cocyclesMap₁OfHom_torsorCocycle hσc hsm hs hL,
    Topology.CechOne.toHomology_cocyclesMap₁OfHom, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply]
  -- the structure maps of a cover are natural in the presheaf
  exact ConcreteCategory.congr_hom
    ((Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).naturality _).symm _

end Class

/-! ### The Chern class and the connecting map -/

section Chern

variable {E H M H' : Type*} {F : Type} {B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  [CompactSpace B] (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-- **The Chern class** of a regular Lagrangian torus fibration `π` over a compact base, in the
Čech cohomology `H²(B; Λ)` with values in the sheaf `Λ` of local one-forms with values in the
period lattice, the first object of `0 → Λ → Ω¹ → Ω¹/Λ → 0` (`TauCeti.formModSequence_X₁`):
`c(π) = -δ[t]`, where `[t] ∈ H¹(B; Ω¹/Λ)` is the torus bundle class of `π`, the class of the
transition sections `s_j = s_i + t_ij` of smooth local sections, and `δ` is the connecting map of
that sequence. -/
def chernClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{0} ℤ) (1 + 1)).obj
      (formModSequence J ⊤ (h.periodLatticeFamily hσc)).X₁.obj :=
  -(formModSequence_shortExact J ⊤ (h.periodLatticeFamily hσc)).cechCohomologyδ 1
    (h.torusBundleClass hσc)

/-- The Chern class of `π` is minus the image of its torus bundle class under the connecting map
of `0 → Λ → Ω¹ → Ω¹/Λ → 0`. -/
theorem chernClass_def :
    h.chernClass hσc =
      -(formModSequence_shortExact J ⊤ (h.periodLatticeFamily hσc)).cechCohomologyδ 1
        (h.torusBundleClass hσc) :=
  (rfl)

/-- **The Lagrangian class under the connecting map is minus the Chern class.** The connecting
map `H¹(B; Z¹/Λ) → H²(B; Λ)` of Duistermaat's sequence `0 → Λ → Z¹ → Z¹/Λ → 0` sends the
Lagrangian class of `π` to minus its Chern class, read through the map on `H²(B; Λ)` induced by
the inclusion of the sheaf `Λ` of this sequence into that of `0 → Λ → Ω¹ → Ω¹/Λ → 0`. The
connecting maps of the two sequences are compatible along the inclusion `Z¹ ⊆ Ω¹`, and the
Lagrangian class goes to the torus bundle class. -/
theorem cechCohomology_map_cechCohomologyδ_lagrangianClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{0} ℤ) (1 + 1)).map
        (formModSequenceMap (P' := ⊤) J (h.periodLatticeFamily hσc) fun _ ↦ le_top).τ₁.hom
        ((formModSequence_shortExact J (closedAtForms J 1)
          (h.periodLatticeFamily hσc)).cechCohomologyδ 1 (h.lagrangianClass hσc)) =
      -h.chernClass hσc := by
  rw [chernClass_def, neg_neg, ← h.cechCohomology_map_lagrangianClass hσc]
  -- the connecting maps of the two sequences are compatible along `Z¹ ⊆ Ω¹`
  have key := ConcreteCategory.congr_hom ((formModSequence_shortExact J (closedAtForms J 1)
    (h.periodLatticeFamily hσc)).cechCohomologyδ_naturality (formModSequence_shortExact J ⊤
      (h.periodLatticeFamily hσc))
    (formModSequenceMap (P' := ⊤) J (h.periodLatticeFamily hσc) fun _ ↦ le_top) 1)
    (h.lagrangianClass hσc)
  simp only [formModSequenceMap_τ₃, formModSheafInclusion_hom] at key
  exact key

/-- **The Chern class of a fibration with a smooth section vanishes.** The connecting map kills
the Lagrangian class of a fibration with a smooth section
(`IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_of_section`), and it sends
the Lagrangian class to minus the Chern class. -/
theorem chernClass_eq_zero_of_section {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) : h.chernClass hσc = 0 := by
  rw [← neg_eq_zero, ← h.cechCohomology_map_cechCohomologyδ_lagrangianClass hσc,
    h.cechCohomologyδ_lagrangianClass_eq_zero_of_section hσc hs₀ hs₀m, map_zero]

end Chern

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

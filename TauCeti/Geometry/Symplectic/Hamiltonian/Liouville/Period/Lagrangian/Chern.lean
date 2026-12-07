/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Connecting
import TauCeti.Topology.Sets.OpenCover

/-!
# The Chern class of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`, and let `Ω¹/Λ` be the sheaf of one-forms on `B` modulo `Λ`
(`TauCeti.formModPresheaf J ⊤ Λ`), the sheaf of smooth sections of the torus bundle `T*B/Λ`. Each
fibre of `π` is a torsor over `T*_b B ⧸ Λ_b`, so forgetting `σ`, `π` is an affine torus bundle
modelled on `T*B/Λ`. This file attaches to it its topological characteristic classes, and
compares them with Duistermaat's Lagrangian class
(`IsLagrangianTorusFibration.lagrangianClass`).

* **The torsor class.** For arbitrary smooth local sections `s i` of `π` over the members of an
  open cover `(U i)` of `B`, the differences `t_ij = s j -ᵥ s i`, so that `s_j = s_i + t_ij`, form a
  Čech one-cocycle with values in `Ω¹/Λ` (`IsLagrangianTorusFibration.smoothTorsorCocycle`), since
  two smooth local sections differ by a local one-form
  (`IsLagrangianTorusFibration.fiberVSub_mem_formModSections_top`). Its image in the Čech cohomology
  `H¹(B; Ω¹/Λ)` of `B` does not depend on the sections or on the cover
  (`IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`): this is the
  **torsor class** of `π` (`IsLagrangianTorusFibration.smoothTorsorClass`), the class of `π` as a
  torsor of the torus bundle `T*B/Λ`. It vanishes when `π` has a smooth section
  (`IsLagrangianTorusFibration.smoothTorsorClass_eq_zero_of_section`).
* **The Chern class.** Over a compact base, the connecting map of the short exact sequence
  `0 → Λ → Ω¹ → Ω¹/Λ → 0` (`TauCeti.formModSequence_shortExact`) sends the torsor class to
  `H²(B; Λ)`. Following the convention that the characteristic class of an affine torus bundle with
  transition sections `s_j = s_i + t_ij` is `-δ[t]`, the **Chern class** of `π` is
  `c(π) = -δ[t]` (`IsLagrangianTorusFibration.chernClass`).
* **The Lagrangian class and the Chern class.** Local Lagrangian sections are in particular smooth
  local sections, so the inclusion `Z¹/Λ → Ω¹/Λ` (`TauCeti.formModPresheafInclusion`) sends the
  Lagrangian class to the torsor class
  (`IsLagrangianTorusFibration.cechCohomology_map_lagrangianClass`). The inclusions `Z¹ → Ω¹` and
  `Z¹/Λ → Ω¹/Λ` form a morphism of short exact sequences from `0 → Λ → Z¹ → Z¹/Λ → 0` to
  `0 → Λ → Ω¹ → Ω¹/Λ → 0` (`TauCeti.formModSequenceInclusion`), and connecting maps are natural in
  such morphisms (`CategoryTheory.ShortComplex.ShortExact.cechCohomologyδ_naturality`). Hence the
  image of the Lagrangian class under the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` of Duistermaat's
  sequence is **minus the Chern class**
  (`IsLagrangianTorusFibration.cechCohomology_map_cechCohomologyδ_lagrangianClass`):

  `δ(lagrangianClass π) = -c(π)`,

  read through the map induced on the sheaves `Λ` of the two sequences by `Z¹ → Ω¹`.
* **The two sheaves `Λ` agree.** A local one-form with values in the period lattice is closed
  (`TauCeti.CotangentBundle.IsClosedLatticeFamily.eventually_mextDerivₗ_eq_zero`), so this map of
  sheaves is an isomorphism
  (`TauCeti.CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceInclusion_τ₁`), and so is
  the map it induces on Čech cohomology. Thus `δ(lagrangianClass π)` vanishes exactly when `c(π)`
  does
  (`IsLagrangianTorusFibration.cechCohomologyδ_lagrangianClass_eq_zero_iff_chernClass_eq_zero`),
  and since the former is the obstruction to a smooth section of `π`, so are the Chern class and
  the torsor class: `π` has a smooth section exactly when `c(π) = 0`
  (`IsLagrangianTorusFibration.exists_section_iff_chernClass_eq_zero`), exactly when its torsor
  class vanishes (`IsLagrangianTorusFibration.exists_section_iff_smoothTorsorClass_eq_zero`).

The comparison of `H²(B; Λ)` with singular cohomology with local coefficients in the period
lattice is not treated here.

The connecting map of Čech cohomology is available for sheaves of modules over a ring in the
universe of the space, so for the Chern class `B` and its model space live in `Type`.

## Main definitions

* `IsLagrangianTorusFibration.smoothTorsorCocycle`: the torsor cocycle `s j -ᵥ s i` of smooth local
  sections, with values in `Ω¹/Λ`.
* `IsLagrangianTorusFibration.smoothTorsorClass`: the torsor class of `π` in `H¹(B; Ω¹/Λ)`.
* `IsLagrangianTorusFibration.chernClass`: the Chern class `-δ[t]` of `π` in `H²(B; Λ)`.

## Main results

* `IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`: every open cover
  with smooth local sections computes the torsor class.
* `IsLagrangianTorusFibration.cechCohomology_map_lagrangianClass`: the inclusion `Z¹/Λ → Ω¹/Λ`
  sends the Lagrangian class to the torsor class.
* `IsLagrangianTorusFibration.cechCohomology_map_cechCohomologyδ_lagrangianClass`: the connecting
  map sends the Lagrangian class to minus the Chern class.
* `TauCeti.CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceInclusion_τ₁`: for a closed
  lattice family, the sheaves `Λ` of `0 → Λ → Z¹ → Z¹/Λ → 0` and `0 → Λ → Ω¹ → Ω¹/Λ → 0` agree.
* `IsLagrangianTorusFibration.exists_section_iff_chernClass_eq_zero`: the Chern class is the
  obstruction to a smooth section.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Chern class and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3 (the Chern class as the
  image of the Lagrangian class under the connecting map).
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold Topology

universe u v w

namespace TauCeti

/-! ### The sheaf `Λ` of a closed lattice family -/

section LatticeSheaf

variable {F : Type u} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ F H} {B : Type u} [TopologicalSpace B]
  [ChartedSpace H B] [IsManifold J ∞ B] {ι : Type*} [Finite ι]
  {Λ : (b : B) → AddSubgroup (TangentSpace J b →L[ℝ] ℝ)}

/-- **The sheaf `Λ` of a closed lattice family does not see closedness.** For a closed lattice
family `Λ`, such as the period lattice of a regular Lagrangian torus fibration, the morphism from
the sheaf `Λ` of `0 → Λ → Z¹ → Z¹/Λ → 0` to the sheaf `Λ` of `0 → Λ → Ω¹ → Ω¹/Λ → 0` induced by
the inclusion `Z¹ → Ω¹` is an isomorphism: a local one-form with values in `Λ` is closed
(`TauCeti.CotangentBundle.IsClosedLatticeFamily.eventually_mextDerivₗ_eq_zero`). -/
theorem CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceInclusion_τ₁
    (hΛ : CotangentBundle.IsClosedLatticeFamily ι Λ) :
    IsIso (formModSequenceInclusion Λ (fun _ ↦ le_top : ∀ b, closedAtForms J 1 b ≤
      (⊤ : B → AddSubgroup (SmoothForm J B ℝ 1)) b)).τ₁ :=
  TauCeti.isIso_formModSequenceInclusion_τ₁ Λ _ fun _ _ _ hγ ↦
    (hΛ.eventually_mextDerivₗ_eq_zero hγ).mono fun _ hy ↦ mem_closedAtForms_iff_mextDerivₗ.2 hy

end LatticeSheaf

end TauCeti

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

section Torsor

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### The torsor cocycle of smooth local sections -/

section Cocycle

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)

/-- **The torsor cochain of smooth local sections** `s i` of `π` over the members `U i` of a
family of opens: on `U i ∩ U j`, the differences `s j -ᵥ s i` modulo the period lattice, a section
of the sheaf `Ω¹/Λ` of one-forms modulo `Λ`, so that `s_j = s_i + t_ij`. -/
def smoothTorsorCochain (i j : ι) :
    (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j)) :=
  formModPresheaf.mk _ <| h.fiberVSub_mem_formModSections_top hσc (V := U i ⊓ U j)
    ((hsm i).mono inf_le_left) (fun b hb ↦ hs i b hb.1) ((hsm j).mono inf_le_right)
    (fun b hb ↦ hs j b hb.2)

/-- The torsor cochain at a point `y` of `U i ∩ U j` is the difference `s j y -ᵥ s i y`. -/
@[simp]
theorem smoothTorsorCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    formModPresheaf.val (h.smoothTorsorCochain hσc hsm hs i j) y =
      h.fiberVSub hσc y ⟨s j y, hs j y y.property.2⟩ ⟨s i y, hs i y y.property.1⟩ :=
  formModPresheaf.val_mk _ _ _

/-- **The torsor cochain is a Čech one-cocycle**: on `U i ∩ U j ∩ U k`,
`(s k -ᵥ s j) - (s k -ᵥ s i) + (s j -ᵥ s i) = 0`. -/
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

/-- **The torsor cocycle of smooth local sections** `s i` over the members `U i`. When the `U i`
cover `B`, its class in the Čech cohomology of the cover represents the torsor class of `π`. -/
def smoothTorsorCocycle :
    Topology.CechOne.cocycles₁ (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U :=
  ⟨h.smoothTorsorCochain hσc hsm hs, h.smoothTorsorCochain_mem_cocycles₁ hσc hsm hs⟩

@[simp]
theorem coe_smoothTorsorCocycle :
    (h.smoothTorsorCocycle hσc hsm hs :
        ∀ i j, (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j))) =
      h.smoothTorsorCochain hσc hsm hs :=
  (rfl)

/-- **Lagrangian sections give the same cocycle.** The inclusion `Z¹/Λ → Ω¹/Λ` sends the torsor
cocycle of local Lagrangian sections `s i` to the torsor cocycle of the same sections, seen as
smooth local sections. -/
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
      formModPresheafInclusion_app_apply, coe_torsorCocycle, torsorCochain_apply,
      coe_smoothTorsorCocycle, smoothTorsorCochain_apply]

/-- **Two families of smooth local sections have cohomologous torsor cochains.** For smooth local
sections `s i` and `s' i` over the same family of opens `U i`, the torsor cochain of the `s i`
minus that of the `s' i` is the coboundary of the differences `s i -ᵥ s' i`. -/
theorem exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b) :
    ∃ β, Topology.CechOne.d₀₁ (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U β =
      h.smoothTorsorCochain hσc hsm hs - h.smoothTorsorCochain hσc hs'm hs' := by
  refine ⟨fun i ↦ formModPresheaf.mk _ (h.fiberVSub_mem_formModSections_top hσc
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

end Cocycle

/-! ### Refining the torsor cocycle -/

section Refinement

variable {ι κ : Type w} {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)}
  {s : ι → B → M} (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (φ : Limits.FormalCoproduct.mk κ V ⟶ Limits.FormalCoproduct.mk ι U)

/-- **The torsor cocycle is natural under refinement**: restricted along a refinement `φ`, the
torsor cocycle of smooth local sections `s i` over the `U i` is the torsor cocycle of the sections
`s (φ k)` over the members `V k` of the refinement. -/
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

/-! ### The torsor class -/

section Class

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)

/-- **The torsor cocycle does not depend on the smooth local sections.** Two families of smooth
local sections `s i` and `s' i` over the same family of opens have torsor cocycles with the same
class in the degree one Čech cohomology of the family with values in `Ω¹/Λ`. -/
theorem toHomology_smoothTorsorCocycle_eq {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b) :
    Topology.CechOne.toHomology (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hsm hs) =
      Topology.CechOne.toHomology (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hs'm hs') := by
  rw [Topology.CechOne.toHomology_eq_iff]
  exact h.exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain hσc hsm hs hs'm hs'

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

/-- **The torsor class** of a regular Lagrangian torus fibration `π` in the Čech cohomology
`H¹(B; Ω¹/Λ)` of `B` with values in the sheaf of one-forms modulo the period lattice, the sheaf of
smooth sections of the torus bundle `T*B/Λ`: the image of the class of the torsor cocycle
`s j -ᵥ s i` of smooth local sections `s i` of `π` over an open cover of `B`. It is the class of
`π` as a torsor of `T*B/Λ`, and does not involve `σ` beyond the torus bundle; every such cover and
every choice of the sections give this class
(`IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`). -/
def smoothTorsorClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
      (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) :=
  have hc := h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 _ hc.choose_spec.choose_spec.1).app _
    (Topology.CechOne.toHomology _ _ (h.smoothTorsorCocycle hσc hc.choose_spec.choose_spec.2.1
      hc.choose_spec.choose_spec.2.2.1))

/-- **Every cover computes the torsor class.** For smooth local sections `s i` of `π` over the
members of an open cover `(U i)` of `B`, the image of the class of their torsor cocycle in
`H¹(B; Ω¹/Λ)` is the torsor class of `π`. -/
theorem toCechCohomology_toHomology_smoothTorsorCocycle (hU : IsOpenCover U) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (formModPresheaf J ⊤ (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.smoothTorsorCocycle hσc hsm hs)) =
      h.smoothTorsorClass hσc :=
  h.toCechCohomology_toHomology_smoothTorsorCocycle_eq hσc hsm hs hU _ _ _

/-- **The torsor class of the Lagrangian class.** The map `H¹(B; Z¹/Λ) → H¹(B; Ω¹/Λ)` induced by
the inclusion of the classes of closed one-forms among the classes of all one-forms sends the
Lagrangian class of `π` to its torsor class: local Lagrangian sections are smooth local sections,
with the same torsor cocycle. -/
theorem cechCohomology_map_lagrangianClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (formModPresheafInclusion J (h.periodLatticeFamily hσc) fun _ ↦ le_top)
        (h.lagrangianClass hσc) =
      h.smoothTorsorClass hσc := by
  obtain ⟨U, s, hU, hsm, hs, hL⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  rw [← h.toCechCohomology_toHomology_torsorCocycle hσc hsm hs hL hU,
    ← h.toCechCohomology_toHomology_smoothTorsorCocycle hσc hsm hs hU,
    ← h.cocyclesMap₁OfHom_torsorCocycle hσc hsm hs hL,
    Topology.CechOne.toHomology_cocyclesMap₁OfHom]
  exact (NatTrans.naturality_apply (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU)
    _ _).symm

/-- **A fibration with a smooth section has vanishing torsor class**: on the cover of `B` by `B`
itself, the torsor cocycle of a global smooth section vanishes. -/
theorem smoothTorsorClass_eq_zero_of_section {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) :
    h.smoothTorsorClass hσc = 0 := by
  have hU : IsOpenCover fun _ : PUnit.{u + 1} ↦ (⊤ : Opens (TopCat.of B)) :=
    IsOpenCover.of_forall_exists_mem fun _ ↦ ⟨PUnit.unit, trivial⟩
  have := Topology.CechOne.subsingleton_homology_one_const
    (formModPresheaf J ⊤ (h.periodLatticeFamily hσc)) (ι := PUnit.{u + 1}) ⊤
  rw [← h.toCechCohomology_toHomology_smoothTorsorCocycle hσc (U := fun _ : PUnit.{u + 1} ↦ ⊤)
      (fun _ ↦ hs₀m.contMDiffOn) (fun _ b _ ↦ hs₀ b) hU,
    Subsingleton.elim (Topology.CechOne.toHomology _ _ _) 0, map_zero]

end Class

end Torsor

/-! ### The Chern class -/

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
Čech cohomology `H²(B; Λ)` with values in the sheaf of local one-forms with values in the period
lattice: `-δ[t]`, for the torsor class `[t]` of `π`
(`IsLagrangianTorusFibration.smoothTorsorClass`) and the connecting map
`δ : H¹(B; Ω¹/Λ) → H²(B; Λ)` of `0 → Λ → Ω¹ → Ω¹/Λ → 0`. The sign is the convention for the
characteristic class of an affine torus bundle with transition sections `s_j = s_i + t_ij`. -/
def chernClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) 2).obj
      (formModSequence J ⊤ (h.periodLatticeFamily hσc)).X₁.obj :=
  -(formModSequence_shortExact J ⊤ (h.periodLatticeFamily hσc)).cechCohomologyδ 1
    (h.smoothTorsorClass hσc)

/-- The Chern class is minus the image of the torsor class under the connecting map of
`0 → Λ → Ω¹ → Ω¹/Λ → 0`. -/
theorem chernClass_def :
    h.chernClass hσc =
      -(formModSequence_shortExact J ⊤ (h.periodLatticeFamily hσc)).cechCohomologyδ 1
        (h.smoothTorsorClass hσc) :=
  (rfl)

/-- **The Lagrangian class and the Chern class.** The image of the Lagrangian class of `π` under
the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` of Duistermaat's sequence `0 → Λ → Z¹ → Z¹/Λ → 0` is
minus the Chern class of `π`, read in the cohomology of the sheaf `Λ` of
`0 → Λ → Ω¹ → Ω¹/Λ → 0` through the map induced by the inclusion `Z¹ → Ω¹`. -/
theorem cechCohomology_map_cechCohomologyδ_lagrangianClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) 2).map
        (formModSequenceInclusion (h.periodLatticeFamily hσc)
          (fun _ ↦ le_top : ∀ b, closedAtForms J 1 b ≤
            (⊤ : B → AddSubgroup (SmoothForm J B ℝ 1)) b)).τ₁.hom
        ((formModSequence_shortExact J (closedAtForms J 1) (h.periodLatticeFamily hσc)
          ).cechCohomologyδ 1 (h.lagrangianClass hσc)) =
      -h.chernClass hσc := by
  have key := congr($((formModSequence_shortExact J (closedAtForms J 1)
    (h.periodLatticeFamily hσc)).cechCohomologyδ_naturality
      (formModSequence_shortExact J ⊤ (h.periodLatticeFamily hσc))
      (formModSequenceInclusion (h.periodLatticeFamily hσc) fun _ ↦ le_top) 1).hom
    (h.lagrangianClass hσc))
  simp only [ModuleCat.hom_comp, formModSequenceInclusion_τ₃,
    formModSheafInclusion_hom] at key
  rw [chernClass_def, neg_neg, ← h.cechCohomology_map_lagrangianClass hσc]
  exact key

/-- **The connecting map kills the Lagrangian class exactly when the Chern class vanishes.** The
map between the cohomologies of the two sheaves `Λ` is an isomorphism, the period lattice being a
closed lattice family
(`TauCeti.CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceInclusion_τ₁`), and it sends
the image of the Lagrangian class under the connecting map to minus the Chern class. -/
theorem cechCohomologyδ_lagrangianClass_eq_zero_iff_chernClass_eq_zero :
    (formModSequence_shortExact J (closedAtForms J 1) (h.periodLatticeFamily hσc)).cechCohomologyδ 1
        (h.lagrangianClass hσc) = 0 ↔
      h.chernClass hσc = 0 := by
  -- The map between the cohomologies of the two sheaves `Λ` is an isomorphism.
  have := (h.isClosedLatticeFamily_periodLatticeFamily hσc).isIso_formModSequenceInclusion_τ₁
  have : IsIso (formModSequenceInclusion (h.periodLatticeFamily hσc) (fun _ ↦ le_top :
      ∀ b, closedAtForms J 1 b ≤ (⊤ : B → AddSubgroup (SmoothForm J B ℝ 1)) b)).τ₁.hom :=
    (sheafToPresheaf _ _).map_isIso _
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) 2).map
      (formModSequenceInclusion (h.periodLatticeFamily hσc) (fun _ ↦ le_top :
        ∀ b, closedAtForms J 1 b ≤ (⊤ : B → AddSubgroup (SmoothForm J B ℝ 1)) b)).τ₁.hom)).1
  rw [← neg_eq_zero (a := h.chernClass hσc),
    ← h.cechCohomology_map_cechCohomologyδ_lagrangianClass hσc]
  exact ⟨fun h0 ↦ h0 ▸ map_zero _, fun h0 ↦ hinj (h0.trans (map_zero _).symm)⟩

/-- **The Chern class is the obstruction to a section.** A regular Lagrangian torus fibration over
a compact base has a smooth section exactly when its Chern class vanishes. -/
theorem exists_section_iff_chernClass_eq_zero :
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔ h.chernClass hσc = 0 :=
  (h.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero hσc).trans
    (h.cechCohomologyδ_lagrangianClass_eq_zero_iff_chernClass_eq_zero hσc)

/-- **The torsor class is the obstruction to a section.** A regular Lagrangian torus fibration
over a compact base has a smooth section exactly when its torsor class in `H¹(B; Ω¹/Λ)` vanishes:
a section makes its torsor cocycle vanish, and conversely the Chern class `-δ[t]` then vanishes. -/
theorem exists_section_iff_smoothTorsorClass_eq_zero :
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔ h.smoothTorsorClass hσc = 0 := by
  refine ⟨fun ⟨s₀, hs₀m, hs₀⟩ ↦ h.smoothTorsorClass_eq_zero_of_section hσc hs₀ hs₀m, fun h0 ↦ ?_⟩
  refine (h.exists_section_iff_chernClass_eq_zero hσc).2 ?_
  rw [chernClass_def, h0]
  exact neg_eq_zero.2 (map_zero _)

end Chern

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

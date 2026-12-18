/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Hamiltonian.Liouville.Period.Lagrangian.Connecting
public import TauCeti.Geometry.Manifold.DifferentialForm.DegreeOne.ShortExact
import TauCeti.Topology.Sets.OpenCover

/-!
# The Chern class of a regular Lagrangian torus fibration

Let `σ` be a symplectic form on a boundaryless manifold `M`, let `π : M → B` be a regular
Lagrangian torus fibration (`TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`)
with period lattice `Λ_b ⊆ T*_b B`, and let `Ω¹/Λ` be the sheaf of smooth one-forms on `B` modulo
`Λ`, the sheaf of smooth sections of the torus bundle `T*B/Λ`
(`TauCeti.formModPresheaf J ⊤ Λ`). The fibre of `π` over `b` is a torsor over `T*_b B ⧸ Λ_b`
(`IsLagrangianTorusFibration.fiberAddTorsor`), so `π` is an affine bundle over the torus bundle
`T*B/Λ`. This file attaches to it the characteristic classes of this affine bundle, built from
arbitrary smooth local sections rather than Lagrangian ones, and compares them with the Lagrangian
class.

* **The torus-bundle class.** Smooth local sections `s i` of `π` over the members of an open cover
  `(U i)` of `B`, not necessarily Lagrangian, differ by smooth sections of `T*B/Λ`, so
  `t_ij = s j -ᵥ s i` (`s_j = s_i + t_ij`) is a Čech one-cocycle with values in `Ω¹/Λ`
  (`IsLagrangianTorusFibration.smoothTorsorCocycle`). Its class in `H¹(B; Ω¹/Λ)` depends neither on
  the cover nor on the sections (`IsLagrangianTorusFibration.toHomology_smoothTorsorCocycle_eq`,
  `IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`): it is the
  **torus-bundle class** of `π` (`IsLagrangianTorusFibration.torusBundleClass`). It vanishes
  exactly when `π` has a smooth section, over any base: a coboundary `t = δβ` glues the points at
  difference `-β_i` from `s i` into a smooth global section
  (`IsLagrangianTorusFibration.exists_section_iff_exists_d₀₁_eq_smoothTorsorCochain`,
  `IsLagrangianTorusFibration.exists_section_iff_torusBundleClass_eq_zero`).
* **The Chern class.** Over a paracompact base, the **Chern class** of `π`
  (`IsLagrangianTorusFibration.chernClass`) is `-δ[t] ∈ H²(B; Λ)`, the negative of the image of the
  torus-bundle class under the connecting map `δ : H¹(B; Ω¹/Λ) → H²(B; Λ)` of
  `0 → Λ → Ω¹ → Ω¹/Λ → 0`. This is the sign convention for the characteristic class of an affine
  torus bundle whose transition sections are pinned by `s_j = s_i + t_ij`.
* **Comparison with the Lagrangian class.** Local Lagrangian sections are in particular smooth
  local sections, so the inclusion `Z¹/Λ → Ω¹/Λ` sends the torsor cocycle of local Lagrangian
  sections to their smooth torsor cocycle
  (`IsLagrangianTorusFibration.cocyclesMap₁OfHom_torsorCocycle`), and the Lagrangian class to the
  torus-bundle class
  (`cechCohomology_map_formModPresheafInclusion_lagrangianClass_eq_torusBundleClass`). The
  inclusion is the last component of a morphism of short exact sequences from Duistermaat's sequence
  `0 → Λ → Z¹ → Z¹/Λ → 0` to `0 → Λ → Ω¹ → Ω¹/Λ → 0` (`TauCeti.formModSequenceMap`), whose first
  component compares the two copies of `Λ`, so naturality of connecting maps gives:
  **the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` sends the Lagrangian class to minus the Chern
  class** (`cechCohomology_map_cechCohomologyδ_lagrangianClass_eq_neg_chernClass`).
* **The two sheaves `Λ` agree.** A local one-form with values in the period lattice is closed
  (`TauCeti.CotangentBundle.IsClosedLatticeFamily.eventually_mextDerivₗ_eq_zero`), so the first
  component of `TauCeti.formModSequenceMap` is an isomorphism
  (`TauCeti.CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceMap_τ₁`), and so is the map
  it induces on Čech cohomology. Thus the image of the Lagrangian class under the connecting map
  vanishes exactly when the Chern class does
  (`cechCohomologyδ_lagrangianClass_eq_zero_iff_chernClass_eq_zero`), and since the former is the
  obstruction to a smooth section of `π` over a σ-compact base, so is the Chern class: `π` has a
  smooth section exactly when its Chern class vanishes
  (`IsLagrangianTorusFibration.exists_section_iff_chernClass_eq_zero`).

The comparison of `H²(B; Λ)` with singular cohomology with local coefficients in the period
lattice is not treated here.

The connecting map of Čech cohomology is available for sheaves of modules over a ring in the
universe of the space, so for the Chern class `B` and its model space live in `Type`. It needs `B`
to be paracompact, not compact. A Hausdorff second-countable manifold modelled on a
finite-dimensional space is paracompact: it is locally compact (`ChartedSpace.locallyCompactSpace`),
hence σ-compact, hence paracompact (`paracompact_of_locallyCompact_sigmaCompact`).

Apart from the isomorphism of the sheaves `Λ` of a closed lattice family, all declarations are in
the namespace `TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration`.

## Main definitions

* `IsLagrangianTorusFibration.smoothTorsorCocycle`: the transition cocycle `s j -ᵥ s i` of smooth
  local sections, with values in `Ω¹/Λ`.
* `IsLagrangianTorusFibration.torusBundleClass`: the class of `π` in `H¹(B; Ω¹/Λ)`.
* `IsLagrangianTorusFibration.chernClass`: the Chern class `-δ[t]` of `π` in `H²(B; Λ)`.

## Main results

* `IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`: every open cover
  with smooth local sections computes the torus-bundle class.
* `cechCohomology_map_formModPresheafInclusion_lagrangianClass_eq_torusBundleClass`: the inclusion
  `Z¹/Λ → Ω¹/Λ` sends the Lagrangian class to the torus-bundle class.
* `cechCohomology_map_cechCohomologyδ_lagrangianClass_eq_neg_chernClass`: the image of the
  Lagrangian class under the connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` is minus the Chern class.
* `TauCeti.CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceMap_τ₁`: for a closed
  lattice family, the sheaves `Λ` of `0 → Λ → Z¹ → Z¹/Λ → 0` and `0 → Λ → Ω¹ → Ω¹/Λ → 0` agree.
* `IsLagrangianTorusFibration.exists_section_iff_torusBundleClass_eq_zero`: the torus-bundle class
  is the obstruction to a smooth section.
* `IsLagrangianTorusFibration.exists_section_iff_chernClass_eq_zero`: over a σ-compact base, the
  Chern class is the obstruction to a smooth section.

## References

* J. J. Duistermaat, *On global action-angle coordinates*, Comm. Pure Appl. Math. 33 (1980),
  687–706, Section 2 (the Chern class and the Lagrangian class).
* N. T. Zung, *Symplectic topology of integrable Hamiltonian systems, II: Topological
  classification*, Compositio Math. 138 (2003), 125–156, Section 2.3 (the Chern class as the image
  of the Lagrangian class under the connecting map).
* R. Sjamaar, *Hans Duistermaat's contributions to Poisson geometry*, Bull. Braz. Math. Soc. 42
  (2011), 783–803, Section 2.
-/

public section

noncomputable section

open CategoryTheory Opposite TopologicalSpace
open scoped ContDiff Manifold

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
theorem CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceMap_τ₁
    (hΛ : CotangentBundle.IsClosedLatticeFamily ι Λ) :
    IsIso (formModSequenceMap J Λ (P := closedAtForms J 1) (P' := fun _ ↦ ⊤)
      fun _ ↦ le_top).τ₁ :=
  TauCeti.isIso_formModSequenceMap_τ₁ J Λ _ fun _ _ _ hγ ↦
    (hΛ.eventually_mextDerivₗ_eq_zero hγ).mono fun _ hy ↦ mem_closedAtForms_iff_mextDerivₗ.2 hy

end LatticeSheaf

end TauCeti

namespace TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

section General

variable {E H M H' : Type*} {F : Type v} {B : Type u}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-! ### The torsor cocycle of smooth local sections -/

section Torsor

variable {ι : Type*} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)

/-- **The smooth torsor cochain** of smooth local sections `s i` of `π` over the members `U i` of
a family of opens: on `U i ∩ U j`, the differences `s j -ᵥ s i` modulo the period lattice, a
smooth section of the torus bundle `T*B/Λ`, that is a section of the sheaf `Ω¹/Λ`. In the notation
of affine torus bundles, `s_j = s_i + t_ij`. -/
def smoothTorsorCochain (i j : ι) :
    (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j)) :=
  formModPresheaf.mk _ <| h.fiberVSub_mem_formModSections hσc (V := U i ⊓ U j)
    ((hsm i).mono inf_le_left) (fun b hb ↦ hs i b hb.1) ((hsm j).mono inf_le_right)
    (fun b hb ↦ hs j b hb.2)

/-- The smooth torsor cochain at a point `y` of `U i ∩ U j` is the difference `s j y -ᵥ s i y`. -/
@[simp]
theorem smoothTorsorCochain_apply (i j : ι) (y : ((U i ⊓ U j : Opens (TopCat.of B)) : Set B)) :
    formModPresheaf.val (h.smoothTorsorCochain hσc hsm hs i j) y =
      h.fiberVSub hσc y ⟨s j y, hs j y y.property.2⟩ ⟨s i y, hs i y y.property.1⟩ :=
  formModPresheaf.val_mk _ _ _

/-- **The smooth torsor cochain is a Čech one-cocycle**: on `U i ∩ U j ∩ U k`,
`(s k -ᵥ s j) - (s k -ᵥ s i) + (s j -ᵥ s i) = 0`. -/
theorem smoothTorsorCochain_mem_cocycles₁ :
    h.smoothTorsorCochain hσc hsm hs ∈ Topology.CechOne.cocycles₁
      (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U := by
  rw [Topology.CechOne.mem_cocycles₁_iff]
  intro i j k
  refine formModPresheaf.ext fun y ↦ ?_
  simp only [formModPresheaf_add_apply, formModPresheaf_sub_apply,
    formModPresheaf_map_apply, smoothTorsorCochain_apply, formModPresheaf_zero_apply]
  rw [sub_add_eq_add_sub, fiberVSub_add_fiberVSub_cancel, sub_self]

/-- **The smooth torsor cocycle** of smooth local sections `s i` of `π` over the members `U i`.
When the `U i` cover `B`, its class in the Čech cohomology of the cover represents the
torus-bundle class of `π`. -/
def smoothTorsorCocycle :
    Topology.CechOne.cocycles₁ (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U :=
  ⟨h.smoothTorsorCochain hσc hsm hs, h.smoothTorsorCochain_mem_cocycles₁ hσc hsm hs⟩

@[simp]
theorem coe_smoothTorsorCocycle :
    (h.smoothTorsorCocycle hσc hsm hs : ∀ i j,
        (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)).obj (op (U i ⊓ U j))) =
      h.smoothTorsorCochain hσc hsm hs :=
  (rfl)

/-- **Lagrangian sections are smooth sections.** For local Lagrangian sections `s i`, the inclusion
`Z¹/Λ → Ω¹/Λ` sends their torsor cocycle, with values in `Z¹/Λ`, to their smooth torsor cocycle. -/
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
sections `s i` and `s' i` over the same family of opens `U i`, the smooth torsor cochain of the
`s i` minus that of the `s' i` is the coboundary of the differences `s i -ᵥ s' i`. -/
theorem exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b) :
    ∃ β, Topology.CechOne.d₀₁ (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U β =
      h.smoothTorsorCochain hσc hsm hs - h.smoothTorsorCochain hσc hs'm hs' := by
  refine ⟨fun i ↦ formModPresheaf.mk _ (h.fiberVSub_mem_formModSections hσc
    (V := U i) (hs'm i) (hs' i) (hsm i) (hs i)), ?_⟩
  refine funext fun i ↦ funext fun j ↦ formModPresheaf.ext fun y ↦ ?_
  simp only [formModPresheaf_d₀₁_apply, formModPresheaf.val_mk, Pi.sub_apply,
    formModPresheaf_sub_apply, smoothTorsorCochain_apply]
  exact h.fiberVSub_sub_fiberVSub_comm hσc _ _ _ _

/-- **The smooth torsor cochain of one section is zero**: the differences of a smooth section with
itself vanish. -/
@[simp]
theorem smoothTorsorCochain_const {s₀ : B → M} (hs₀m : ContMDiff J I ∞ s₀)
    (hs₀ : ∀ b, π (s₀ b) = b) :
    h.smoothTorsorCochain hσc (U := U) (fun _ ↦ hs₀m.contMDiffOn) (fun _ b _ ↦ hs₀ b) = 0 := by
  refine funext fun i ↦ funext fun j ↦ formModPresheaf.ext fun y ↦ ?_
  let _ := h.fiberAddTorsor hσc (y : B)
  rw [smoothTorsorCochain_apply, ← fiberAddTorsor_vsub, vsub_self, Pi.zero_apply, Pi.zero_apply,
    formModPresheaf_zero_apply]

/-- A coboundary `t = δβ` of the smooth torsor cochain of smooth local sections `s i` glues the
points at difference `-β_i` from `s i` into a smooth global section of `π`. -/
private theorem exists_section_of_d₀₁_eq_smoothTorsorCochain (hU : ∀ b, ∃ i, b ∈ U i)
    {β : ∀ i, (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)).obj (op (U i))}
    (hβ : Topology.CechOne.d₀₁ (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U β =
      h.smoothTorsorCochain hσc hsm hs) :
    ∃ s' : B → M, ContMDiff J I ∞ s' ∧ ∀ b, π (s' b) = b := by
  choose idx hidx using hU
  -- Glue the points at difference `-β_i` from `s i`, by the relation `β_k - β_i = t_ik`.
  obtain ⟨s', hs', hβs⟩ := h.exists_fiberVSub_eq_of_sub_eq_fiberVSub hσc
    (fun b ↦ ⟨idx b, hidx b⟩) hs (fun i y hy ↦ formModPresheaf.val (-β i) ⟨y, hy⟩)
    fun i k y hi hk ↦ by
      have hik := congrArg (formModPresheaf.val · (⟨y, Opens.mem_inf.2 ⟨hi, hk⟩⟩ :
        ((U i ⊓ U k : Opens (TopCat.of B)) : Set B))) (congrFun (congrFun hβ i) k)
      simp only [formModPresheaf_d₀₁_apply, smoothTorsorCochain_apply] at hik
      rw [← hik, formModPresheaf_neg_apply, formModPresheaf_neg_apply, neg_sub_neg]
  refine ⟨s', fun b ↦ ?_, hs'⟩
  -- Near `b`, `-β_i` is the class of a one-form, so `s'` is `s i` moved by that one-form.
  obtain ⟨γ, -, hγ⟩ := formModPresheaf.exists_eventually_val_eq (-β (idx b)) ⟨b, hidx b⟩
  rw [nhds_subtype_eq_comap, Filter.eventually_comap] at hγ
  exact h.contMDiffAt_of_eventually_fiberVSub_eq_mk hσc (V := U (idx b)) (hsm _) (hs _) hs' γ
    (hidx b) (hγ.mono fun y hy hyV ↦ (hβs _ y hyV).trans (hy ⟨y, hyV⟩ rfl))

/-- **The smooth torsor cochain is a coboundary exactly when `π` has a smooth section.** For smooth
local sections `s i` of `π` over the members of an open cover `(U i)` of `B`, `π` has a smooth
global section exactly when their smooth torsor cochain is the coboundary of sections `β i` of
`Ω¹/Λ` over the `U i`: a coboundary `t = δβ` glues the points at difference `-β_i` from `s i`. -/
theorem exists_section_iff_exists_d₀₁_eq_smoothTorsorCochain (hU : ∀ b, ∃ i, b ∈ U i) :
    (∃ s' : B → M, ContMDiff J I ∞ s' ∧ ∀ b, π (s' b) = b) ↔
      ∃ β, Topology.CechOne.d₀₁ (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U β =
        h.smoothTorsorCochain hσc hsm hs := by
  refine ⟨fun ⟨s₀, hs₀m, hs₀⟩ ↦ ?_, fun ⟨_, hβ⟩ ↦
    h.exists_section_of_d₀₁_eq_smoothTorsorCochain hσc hsm hs hU hβ⟩
  -- Compare with the smooth torsor cochain of the global section, which is zero.
  obtain ⟨β, hβ⟩ := h.exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain hσc hsm hs
    (fun _ ↦ hs₀m.contMDiffOn) (fun _ b _ ↦ hs₀ b)
  rw [h.smoothTorsorCochain_const hσc hs₀m hs₀, sub_zero] at hβ
  exact ⟨β, hβ⟩

end Torsor

/-! ### Refining the smooth torsor cocycle -/

section Refinement

variable {ι κ : Type w} {U : ι → Opens (TopCat.of B)} {V : κ → Opens (TopCat.of B)}
  {s : ι → B → M} (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)
  (φ : Limits.FormalCoproduct.mk κ V ⟶ Limits.FormalCoproduct.mk ι U)

/-- **The smooth torsor cocycle is natural under refinement**: restricted along a refinement `φ`,
the smooth torsor cocycle of local sections `s i` over the `U i` is the smooth torsor cocycle of
the sections `s (φ k)` over the members `V k` of the refinement. -/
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

/-! ### The torus-bundle class -/

section Class

variable {ι : Type u} {U : ι → Opens (TopCat.of B)} {s : ι → B → M}
  (hsm : ∀ i, ContMDiffOn J I ∞ (s i) (U i)) (hs : ∀ i, ∀ b ∈ U i, π (s i b) = b)

/-- **The smooth torus-bundle class does not depend on the local sections.** Two families of smooth
local sections `s i` and `s' i` over the same open cover have smooth torsor cocycles with the same
class in the degree one Čech cohomology of the cover with values in `Ω¹/Λ`. -/
theorem toHomology_smoothTorsorCocycle_eq {s' : ι → B → M}
    (hs'm : ∀ i, ContMDiffOn J I ∞ (s' i) (U i)) (hs' : ∀ i, ∀ b ∈ U i, π (s' i b) = b) :
    Topology.CechOne.toHomology (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hsm hs) =
      Topology.CechOne.toHomology (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hs'm hs') := by
  rw [Topology.CechOne.toHomology_eq_iff]
  exact h.exists_d₀₁_eq_smoothTorsorCochain_sub_smoothTorsorCochain hσc hsm hs hs'm hs'

include h hσc in
/-- **Smooth local sections over an open cover.** The base of a regular Lagrangian torus fibration
`π` has an open cover `(U b)`, indexed by its points, together with smooth sections `s b` of `π`
over the `U b`. -/
theorem exists_isOpenCover_contMDiffOn_section :
    ∃ (U : B → Opens (TopCat.of B)) (s : B → B → M), IsOpenCover U ∧
      (∀ i, ContMDiffOn J I ∞ (s i) (U i)) ∧ ∀ i, ∀ b ∈ U i, π (s i b) = b := by
  obtain ⟨U, s, hU, hsm, hs, -⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  exact ⟨U, s, hU, hsm, hs⟩

/-- Two open covers with smooth local sections give the same class in `H¹(B; Ω¹/Λ)`: both restrict
to the cover by the pairwise intersections, where the restricted torsor cocycles have the same
class. -/
private theorem toCechCohomology_toHomology_smoothTorsorCocycle_eq {κ : Type u}
    {V : κ → Opens (TopCat.of B)} (hU : IsOpenCover U) (hV : IsOpenCover V) {s' : κ → B → M}
    (hs'm : ∀ k, ContMDiffOn J I ∞ (s' k) (V k)) (hs' : ∀ k, ∀ b ∈ V k, π (s' k b) = b) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.smoothTorsorCocycle hσc hsm hs)) =
      (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 V hV).app
        (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ V (h.smoothTorsorCocycle hσc hs'm hs')) :=
  Topology.CechOne.toCechCohomology_toHomology_eq_of_toHomology_inf_eq hU hV <| by
    rw [cocyclesMap₁_smoothTorsorCocycle, cocyclesMap₁_smoothTorsorCocycle,
      h.toHomology_smoothTorsorCocycle_eq hσc]

/-- **The torus-bundle class** of a regular Lagrangian torus fibration `π` in the Čech cohomology
`H¹(B; Ω¹/Λ)` of `B` with values in the sheaf of smooth sections of the torus bundle `T*B/Λ`: the
image of the class of the torsor cocycle `s j -ᵥ s i` of smooth local sections `s i` of `π` over an
open cover of `B`. It is the class of `π` as an affine bundle over `T*B/Λ`: it uses the action of
`T*B/Λ` on the fibres, but not Lagrangian sections. Every such cover and every choice of the
sections give this class
(`IsLagrangianTorusFibration.toCechCohomology_toHomology_smoothTorsorCocycle`). -/
def torusBundleClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).obj
      (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) :=
  have hc := h.exists_isOpenCover_contMDiffOn_section hσc
  (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 _ hc.choose_spec.choose_spec.1).app _
    (Topology.CechOne.toHomology _ _ (h.smoothTorsorCocycle hσc hc.choose_spec.choose_spec.2.1
      hc.choose_spec.choose_spec.2.2))

/-- **Every cover computes the torus-bundle class.** For smooth local sections `s i` of `π` over the
members of an open cover `(U i)` of `B`, the image of the class of their smooth torsor cocycle in
`H¹(B; Ω¹/Λ)` is the torus-bundle class of `π`. -/
theorem toCechCohomology_toHomology_smoothTorsorCocycle (hU : IsOpenCover U) :
    (Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U hU).app
        (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc))
        (Topology.CechOne.toHomology _ U (h.smoothTorsorCocycle hσc hsm hs)) =
      h.torusBundleClass hσc :=
  h.toCechCohomology_toHomology_smoothTorsorCocycle_eq hσc hsm hs hU _ _ _

/-- **The torus-bundle class vanishes for a fibration with a smooth section.** If `π` has a smooth
section `s₀`, then computing with `s₀` on the cover of `B` by itself, all transition sections
`s₀ -ᵥ s₀` vanish. -/
theorem torusBundleClass_eq_zero_of_section {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) : h.torusBundleClass hσc = 0 := by
  have hU : IsOpenCover fun _ : PUnit.{u + 1} ↦ (⊤ : Opens (TopCat.of B)) :=
    IsOpenCover.of_forall_exists_mem fun _ ↦ ⟨PUnit.unit, trivial⟩
  have hzero : h.smoothTorsorCocycle hσc (U := fun _ : PUnit.{u + 1} ↦ ⊤)
      (fun _ ↦ hs₀m.contMDiffOn) (fun _ b _ ↦ hs₀ b) = 0 :=
    Subtype.ext <| funext fun _ ↦ funext fun _ ↦ formModPresheaf.ext fun y ↦ by
      let _ := h.fiberAddTorsor hσc (y : B)
      rw [coe_smoothTorsorCocycle, smoothTorsorCochain_apply, ← fiberAddTorsor_vsub, vsub_self]
      simp
  rw [← h.toCechCohomology_toHomology_smoothTorsorCocycle hσc (fun _ ↦ hs₀m.contMDiffOn)
    (fun _ b _ ↦ hs₀ b) hU, hzero, map_zero, map_zero]

/-- **The torus-bundle class vanishes exactly when the smooth torsor cocycle is a coboundary**, on
any open cover carrying smooth local sections: since `Ω¹/Λ` is a sheaf, the map from the Čech
cohomology of the cover to `H¹(B; Ω¹/Λ)` is injective. -/
theorem torusBundleClass_eq_zero_iff (hU : IsOpenCover U) :
    h.torusBundleClass hσc = 0 ↔
      Topology.CechOne.toHomology (formModPresheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) U
        (h.smoothTorsorCocycle hσc hsm hs) = 0 := by
  rw [← h.toCechCohomology_toHomology_smoothTorsorCocycle hσc hsm hs hU,
    Topology.CechOne.toHomology_eq_zero_iff]
  exact Topology.CechOne.toCechCohomology_toHomology_eq_zero_iff
    (formModSheaf J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)) hU _

/-- **The torus-bundle class is the obstruction to a smooth section.** A regular Lagrangian torus
fibration `π` has a smooth global section exactly when its torus-bundle class in `H¹(B; Ω¹/Λ)`
vanishes, that is, exactly when `π` is trivial as an affine bundle over the torus bundle `T*B/Λ`:
a coboundary `t = δβ` of the smooth torsor cochain glues the points at difference `-β_i` from the
local sections `s i`. No compactness of `B` is needed. -/
theorem exists_section_iff_torusBundleClass_eq_zero :
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔ h.torusBundleClass hσc = 0 := by
  obtain ⟨U, s, hU, hsm, hs⟩ := h.exists_isOpenCover_contMDiffOn_section hσc
  rw [h.torusBundleClass_eq_zero_iff hσc hsm hs hU, Topology.CechOne.toHomology_eq_zero_iff,
    coe_smoothTorsorCocycle]
  exact h.exists_section_iff_exists_d₀₁_eq_smoothTorsorCochain hσc hsm hs hU.exists_mem

/-- **The inclusion `Z¹/Λ → Ω¹/Λ` sends the Lagrangian class to the torus-bundle class.** Local
Lagrangian sections over an open cover compute both classes, the first through their torsor cocycle
with values in `Z¹/Λ` and the second through its image in `Ω¹/Λ`. -/
theorem cechCohomology_map_formModPresheafInclusion_lagrangianClass_eq_torusBundleClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat.{max u v} ℤ) 1).map
        (formModPresheafInclusion J (h.periodLatticeFamily hσc) fun _ ↦ le_top)
        (h.lagrangianClass hσc) =
      h.torusBundleClass hσc := by
  obtain ⟨U, s, hU, hsm, hs, hL⟩ :=
    h.exists_isOpenCover_contMDiffOn_section_eval₂_mfderiv_eq_zero hσc
  rw [← h.toCechCohomology_toHomology_torsorCocycle hσc hsm hs hL hU,
    ← h.toCechCohomology_toHomology_smoothTorsorCocycle hσc hsm hs hU,
    ← h.cocyclesMap₁OfHom_torsorCocycle hσc hsm hs hL,
    Topology.CechOne.toHomology_cocyclesMap₁OfHom]
  -- `toCechCohomology` is natural in the presheaf.
  exact (ConcreteCategory.congr_hom ((Topology.toCechCohomology (ModuleCat.{max u v} ℤ) 1 U
    hU).naturality (formModPresheafInclusion J (h.periodLatticeFamily hσc) fun _ ↦ le_top))
    (Topology.CechOne.toHomology _ U (h.torsorCocycle hσc hsm hs hL))).symm

end Class

end General

/-! ### The Chern class -/

section Chern

variable {E H M H' : Type*} {F : Type} {B : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F] [TopologicalSpace H']
  {J : ModelWithCorners ℝ F H'} [TopologicalSpace B] [ChartedSpace H' B] [IsManifold J ∞ B]
  {σ : SmoothTwoForm I M} {hσ : σ.IsNondegenerate} {π : M → B}
  [T2Space M] [BoundarylessManifold I M] [I.Boundaryless] [T2Space B] [BoundarylessManifold J B]
  [ParacompactSpace B] (h : hσ.IsLagrangianTorusFibration J π) (hσc : σ.IsClosed)

/-- **The Chern class** of a regular Lagrangian torus fibration `π` over a paracompact base, in
`H²(B; Λ)`: the negative `-δ[t]` of the image of the torus-bundle class `[t]` under the connecting
map `δ : H¹(B; Ω¹/Λ) → H²(B; Λ)` of `0 → Λ → Ω¹ → Ω¹/Λ → 0`, for the transition sections
`s_j = s_i + t_ij` of smooth local sections of `π`. -/
def chernClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) 2).obj
      (formModSequence J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)).X₁.obj :=
  -(formModSequence_shortExact J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc)).cechCohomologyδ 1
    (h.torusBundleClass hσc)

/-- The Chern class is `-δ[t]`, for `[t]` the torus-bundle class and `δ` the connecting map of
`0 → Λ → Ω¹ → Ω¹/Λ → 0`. -/
theorem chernClass_def :
    h.chernClass hσc = -(formModSequence_shortExact J (fun _ ↦ ⊤)
      (h.periodLatticeFamily hσc)).cechCohomologyδ 1 (h.torusBundleClass hσc) :=
  (rfl)

/-- **The Chern class vanishes for a fibration with a smooth section.** -/
theorem chernClass_eq_zero_of_section {s₀ : B → M} (hs₀ : ∀ b, π (s₀ b) = b)
    (hs₀m : ContMDiff J I ∞ s₀) : h.chernClass hσc = 0 := by
  rw [chernClass_def, h.torusBundleClass_eq_zero_of_section hσc hs₀ hs₀m]
  exact neg_eq_zero.2 (map_zero _)

/-- **The connecting map sends the Lagrangian class to minus the Chern class.** For a regular
Lagrangian torus fibration `π` over a paracompact base, the image of the Lagrangian class under the
connecting map `H¹(B; Z¹/Λ) → H²(B; Λ)` of Duistermaat's sequence `0 → Λ → Z¹ → Z¹/Λ → 0` is minus
the Chern class, once the copy of `Λ` in this sequence is compared with the one in
`0 → Λ → Ω¹ → Ω¹/Λ → 0` by the first component of `TauCeti.formModSequenceMap`. -/
theorem cechCohomology_map_cechCohomologyδ_lagrangianClass_eq_neg_chernClass :
    (Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) 2).map
        (formModSequenceMap J (h.periodLatticeFamily hσc) fun _ ↦ le_top).τ₁.hom
        ((formModSequence_shortExact J (closedAtForms J 1)
          (h.periodLatticeFamily hσc)).cechCohomologyδ 1 (h.lagrangianClass hσc)) =
      -h.chernClass hσc := by
  rw [chernClass_def, neg_neg,
    ← h.cechCohomology_map_formModPresheafInclusion_lagrangianClass_eq_torusBundleClass hσc]
  -- Naturality of the connecting maps along the morphism of short exact sequences.
  have hnat := ConcreteCategory.congr_hom
    ((formModSequence_shortExact J (closedAtForms J 1)
      (h.periodLatticeFamily hσc)).cechCohomologyδ_naturality
      (formModSequence_shortExact J (fun _ ↦ ⊤) (h.periodLatticeFamily hσc))
      (formModSequenceMap J (h.periodLatticeFamily hσc) fun _ ↦ le_top) 1)
    (h.lagrangianClass hσc)
  simp only [formModSequenceMap_τ₃, formModSheafInclusion_hom] at hnat
  -- The two sides are composites applied to the Lagrangian class, and `1 + 1` is `2`.
  exact hnat

/-- **The connecting map kills the Lagrangian class exactly when the Chern class vanishes.** The
map between the cohomologies of the two sheaves `Λ` is an isomorphism, the period lattice being a
closed lattice family
(`TauCeti.CotangentBundle.IsClosedLatticeFamily.isIso_formModSequenceMap_τ₁`), and it sends the
image of the Lagrangian class under the connecting map to minus the Chern class. -/
theorem cechCohomologyδ_lagrangianClass_eq_zero_iff_chernClass_eq_zero :
    (formModSequence_shortExact J (closedAtForms J 1) (h.periodLatticeFamily hσc)).cechCohomologyδ 1
        (h.lagrangianClass hσc) = 0 ↔
      h.chernClass hσc = 0 := by
  -- The map between the cohomologies of the two sheaves `Λ` is an isomorphism.
  have := (h.isClosedLatticeFamily_periodLatticeFamily hσc).isIso_formModSequenceMap_τ₁
  have : IsIso (formModSequenceMap J (h.periodLatticeFamily hσc) (P := closedAtForms J 1)
      (P' := fun _ ↦ ⊤) fun _ ↦ le_top).τ₁.hom :=
    (sheafToPresheaf _ _).map_isIso _
  have hinj := (ConcreteCategory.bijective_of_isIso
    ((Topology.cechCohomology (TopCat.of B) (ModuleCat ℤ) 2).map
      (formModSequenceMap J (h.periodLatticeFamily hσc) (P := closedAtForms J 1)
        (P' := fun _ ↦ ⊤) fun _ ↦ le_top).τ₁.hom)).1
  rw [← neg_eq_zero (a := h.chernClass hσc),
    ← h.cechCohomology_map_cechCohomologyδ_lagrangianClass_eq_neg_chernClass hσc]
  exact ⟨fun h0 ↦ h0 ▸ map_zero _, fun h0 ↦ hinj (h0.trans (map_zero _).symm)⟩

/-- **The Chern class is the obstruction to a section.** A regular Lagrangian torus fibration over
a paracompact σ-compact base has a smooth section exactly when its Chern class vanishes. -/
theorem exists_section_iff_chernClass_eq_zero [SigmaCompactSpace B] :
    (∃ s₀ : B → M, ContMDiff J I ∞ s₀ ∧ ∀ b, π (s₀ b) = b) ↔ h.chernClass hσc = 0 :=
  (h.exists_section_iff_cechCohomologyδ_lagrangianClass_eq_zero hσc).trans
    (h.cechCohomologyδ_lagrangianClass_eq_zero_iff_chernClass_eq_zero hσc)

end Chern

end TauCeti.SmoothTwoForm.IsNondegenerate.IsLagrangianTorusFibration

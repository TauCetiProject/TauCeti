/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Geometry.Symplectic.Liouville.IdealBoundary.Basic
import TauCeti.Geometry.Manifold.Gluing.Basic

/-!
# The contact structure of the ideal contact boundary

Let `Z` be a complete smooth vector field on `M` with skeleton `𝔠`, and let `α` be a Liouville form
with Liouville field `Z`. A section `ι : S → M` of the flow, with `S` boundaryless
(`TauCeti.IsLiouvilleSection`), such as the boundary of a Liouville domain with completion `M`, is
homeomorphic to the ideal contact boundary `∂∞M = (M \ 𝔠) / ℝ`
(`TauCeti.IsLiouvilleSection.idealBoundaryHomeomorph`). This file transports the smooth structure of
`S` and the contact form `ι^* α` along this homeomorphism, to a manifold structure
(`TauCeti.IsLiouvilleSection.chartedSpace`) and a contact form `β_ι`
(`TauCeti.IsLiouvilleSection.idealContactForm`) on `∂∞M`, and shows that the resulting cooriented
contact manifold does not depend on the section.

* The smooth structure does not depend on the section: the identity of `∂∞M` is a diffeomorphism
  between the structures of two sections (`TauCeti.IsLiouvilleSection.idDiffeomorph`), which for
  sections modelled on the same space have the same maximal atlas
  (`TauCeti.IsLiouvilleSection.maximalAtlas_chartedSpace_eq`).
* With this structure `∂∞M` is itself a section of the flow, by the map sending the class of `ι s`
  to `ι s` (`TauCeti.IsLiouvilleSection.isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm`).
* The cooriented contact structure `ker β_ι` does not depend on the section: the identity preserves
  it (`TauCeti.IsLiouvilleSection.preservesCoorientation_idDiffeomorph`), and the contact forms of
  two sections differ by the transition factor
  (`TauCeti.IsLiouvilleSection.mpullback_idDiffeomorph_idealContactForm_apply`).
* The projection `M \ 𝔠 → ∂∞M` is smooth
  (`TauCeti.IsLiouvilleSection.contMDiff_idealContactBoundaryMk_comp`) and pulls `β_ι` back to a
  positive multiple `e^{-c} α` of the Liouville form, where `c` is the crossing time of the section
  (`TauCeti.IsLiouvilleSection.mpullback_idealContactBoundaryMk_comp_idealContactForm_apply`). So
  the contact structure is the one induced by `ker α`. Both statements also hold at a single point,
  for a map into `∂∞M` which only near that point is the class of a map into `M`
  (`TauCeti.IsLiouvilleSection.contMDiffAt_of_eventually_eq_idealContactBoundaryMk`,
  `TauCeti.IsLiouvilleSection.idealContactForm_apply_mfderiv`).

A map out of `∂∞M` is smooth exactly when it is smooth along the section
(`TauCeti.IsLiouvilleSection.contMDiff_lift_iff`).

The type `∂∞M` depends only on `Z`, and it carries no preferred charts, only a preferred maximal
atlas. The manifold structure is therefore a definition and not an instance, which is used by
choosing a section and writing `let := hσ.chartedSpace hZ hc`.

## Main definitions

* `TauCeti.IsLiouvilleSection.chartedSpace`: the charts of a section, on the ideal contact boundary.
* `TauCeti.IsLiouvilleSection.idealBoundaryDiffeomorph`: the diffeomorphism from a section.
* `TauCeti.IsLiouvilleSection.idealContactForm`: the contact form of a section, on the ideal contact
  boundary.
* `TauCeti.IsLiouvilleSection.idDiffeomorph`: the identity, as a diffeomorphism between the
  structures of two sections.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.2.
* J. Hedicke, E. Shelukhin, *Non-orderability and the contact Hofer norm*, Duke Math. J. 175
  (2026), Section 2.3.
-/

public section

open Function Set
open scoped Manifold Topology

namespace TauCeti

open IdealContactBoundary

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x}
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M]
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]

namespace IsLiouvilleSection

variable (hσ : IsLiouvilleSection J Z ι) (hZ : ContMDiff I I.tangent (⊤ : ℕ∞) (T% Z))
  (hc : IsCompleteVectorField Z)

section Structure

variable [BoundarylessManifold I M]

/-! ### The smooth structure -/

/-- The charted space structure on the ideal contact boundary transported from a boundaryless
section of the flow. Its maximal atlas does not depend on the section
(`TauCeti.IsLiouvilleSection.maximalAtlas_chartedSpace_eq`). -/
@[instance_reducible]
noncomputable def chartedSpace : ChartedSpace H' (IdealContactBoundary Z) :=
  (hσ.idealBoundaryHomeomorph hZ hc).symm.pullbackChartedSpace

/-- The ideal contact boundary is a smooth manifold, for the charts of a section. -/
theorem isManifold_chartedSpace :
    letI := hσ.chartedSpace hZ hc
    IsManifold J (⊤ : ℕ∞) (IdealContactBoundary Z) :=
  (hσ.idealBoundaryHomeomorph hZ hc).symm.pullback_isManifold J _

/-- **A boundaryless section of the flow is diffeomorphic to the ideal contact boundary**, for the
charts of the section, by the map sending `s` to the class of `ι s`. -/
noncomputable def idealBoundaryDiffeomorph :
    letI := hσ.chartedSpace hZ hc
    S ≃ₘ^(⊤ : ℕ∞)⟮J, J⟯ IdealContactBoundary Z :=
  letI := hσ.chartedSpace hZ hc
  ((hσ.idealBoundaryHomeomorph hZ hc).symm.pullbackDiffeomorph J _).symm

/-- The ideal contact boundary has no boundary, for the charts of a boundaryless section. -/
theorem boundarylessManifold_chartedSpace :
    letI := hσ.chartedSpace hZ hc
    BoundarylessManifold J (IdealContactBoundary Z) :=
  letI := hσ.chartedSpace hZ hc
  (hσ.idealBoundaryDiffeomorph hZ hc).symm.isLocalDiffeomorph.boundarylessManifold (by simp)

/-- The diffeomorphism from a section to the ideal contact boundary sends a point to its class. -/
@[simp]
theorem idealBoundaryDiffeomorph_apply (s : S) :
    letI := hσ.chartedSpace hZ hc
    hσ.idealBoundaryDiffeomorph hZ hc s = .mk ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ :=
  (congrFun (Homeomorph.coe_pullbackDiffeomorph_symm J _ _) s).trans
    (hσ.idealBoundaryHomeomorph_apply hZ hc s)

/-- The inverse of the diffeomorphism from a section to the ideal contact boundary is induced by the
projection to the section. -/
@[simp]
theorem idealBoundaryDiffeomorph_symm_mk (x : ↥(liouvilleSkeleton Z)ᶜ) :
    letI := hσ.chartedSpace hZ hc
    (hσ.idealBoundaryDiffeomorph hZ hc).symm (.mk x) = hσ.projection x :=
  (congrFun (Homeomorph.coe_pullbackDiffeomorph J _ _) (IdealContactBoundary.mk x)).trans
    (hσ.idealBoundaryHomeomorph_symm_mk hZ hc x)

section Projection

variable {E₁ H₁ N : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N] {g : N → M}
  {m : ℕ∞}

omit [TopologicalSpace N] in
/-- The class of `x` in the ideal contact boundary is the class of its projection to a section. -/
private theorem idealContactBoundaryMk_comp_eq (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) :
    letI := hσ.chartedSpace hZ hc
    (fun n ↦ (.mk ⟨g n, hgZ n⟩ : IdealContactBoundary Z)) =
      hσ.idealBoundaryDiffeomorph hZ hc ∘ fun n ↦ hσ.projection ⟨g n, hgZ n⟩ := by
  let := hσ.chartedSpace hZ hc
  funext n
  rw [comp_apply, idealBoundaryDiffeomorph_apply, idealContactBoundaryMk_projection]

/-- **The projection to the ideal contact boundary is smooth**, for the charts of every section: its
composite with a `C^m` map `g : N → M` which avoids the skeleton is `C^m`. -/
theorem contMDiff_idealContactBoundaryMk_comp (hg : ContMDiff K I m g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) :
    letI := hσ.chartedSpace hZ hc
    ContMDiff K J m fun n ↦ (.mk ⟨g n, hgZ n⟩ : IdealContactBoundary Z) := by
  let := hσ.chartedSpace hZ hc
  rw [hσ.idealContactBoundaryMk_comp_eq hZ hc hgZ]
  exact ((hσ.idealBoundaryDiffeomorph hZ hc).contMDiff.of_le (by exact_mod_cast le_top)).comp
    (hσ.contMDiff_projection_comp hZ hc hg hgZ)

omit [TopologicalSpace N] in
include hσ hZ hc in
/-- The projection to the ideal contact boundary is smooth on the open submanifold off the skeleton,
for the charts of every section. -/
theorem contMDiff_openMk :
    letI := hσ.chartedSpace hZ hc
    ContMDiff I J (⊤ : ℕ∞) (openMk (Z := Z)) := by
  let := hσ.chartedSpace hZ hc
  exact (hσ.contMDiff_idealContactBoundaryMk_comp hZ hc contMDiff_subtypeVal
    fun x : liouvilleSkeletonCompl Z ↦
      notMem_liouvilleSkeleton_of_mem_liouvilleSkeletonCompl x.property).congr openMk_apply

/-- The projection to the ideal contact boundary extends to a map on `M` which is smooth at a given
point off the skeleton. The extension allows the chain rule to be applied to maps into `M`. -/
private theorem exists_extend_idealContactBoundaryMk (x : ↥(liouvilleSkeleton Z)ᶜ) :
    letI := hσ.chartedSpace hZ hc
    ∃ p : M → IdealContactBoundary Z, (∀ y : ↥(liouvilleSkeleton Z)ᶜ, p y = .mk y) ∧
      ContMDiffAt I J (⊤ : ℕ∞) p x := by
  classical
  let := hσ.chartedSpace hZ hc
  let U : TopologicalSpace.Opens M := ⟨_, hσ.isOpen_compl_liouvilleSkeleton hZ hc⟩
  let p : M → IdealContactBoundary Z := fun y ↦
    if h : y ∈ (liouvilleSkeleton Z)ᶜ then .mk ⟨y, h⟩ else .mk x
  have hp (y : ↥(liouvilleSkeleton Z)ᶜ) : p y = .mk y := dite_eq_left y.property
  have hpU : (fun y : U ↦ (.mk ⟨y, y.property⟩ : IdealContactBoundary Z)) =
      p ∘ (Subtype.val : U → M) := funext fun y ↦ (hp y).symm
  have hs := hσ.contMDiff_idealContactBoundaryMk_comp hZ hc (m := ⊤)
    (contMDiff_subtypeVal (U := U)) fun y ↦ y.property
  exact ⟨p, hp, (contMDiffAt_subtype_iff (x := (⟨x, x.property⟩ : U))).1 ((hpU ▸ hs) _)⟩

include hσ hZ hc in
/-- A map `δ` into the ideal contact boundary which near `n` is the class of a map `g` into `M` is
the composite of `g` with an extension `p` of the projection. -/
private theorem eventuallyEq_comp_of_eventually_eq_idealContactBoundaryMk
    {δ : N → IdealContactBoundary Z} {n : N} (hg : ContinuousAt g n)
    (hgZ : g n ∉ liouvilleSkeleton Z)
    (hδ : ∀ᶠ n' in 𝓝 n, ∀ h : g n' ∉ liouvilleSkeleton Z, δ n' = .mk ⟨g n', h⟩)
    {p : M → IdealContactBoundary Z} (hp : ∀ y : ↥(liouvilleSkeleton Z)ᶜ, p y = .mk y) :
    δ =ᶠ[𝓝 n] p ∘ g := by
  filter_upwards [hδ, hg.eventually
    ((hσ.isOpen_compl_liouvilleSkeleton hZ hc).eventually_mem hgZ)] with n' hn hn'
  exact (hn hn').trans (hp ⟨g n', hn'⟩).symm

/-- **The projection to the ideal contact boundary is smooth, at a point**: a map `δ` into the ideal
contact boundary is `C^m` at `n` if near `n` it is the class of a map `g` into `M`, where `g` is
`C^m` at `n` and `g n` lies off the skeleton. -/
theorem contMDiffAt_of_eventually_eq_idealContactBoundaryMk {δ : N → IdealContactBoundary Z}
    {n : N} (hg : ContMDiffAt K I m g n) (hgZ : g n ∉ liouvilleSkeleton Z)
    (hδ : ∀ᶠ n' in 𝓝 n, ∀ h : g n' ∉ liouvilleSkeleton Z, δ n' = .mk ⟨g n', h⟩) :
    letI := hσ.chartedSpace hZ hc
    ContMDiffAt K J m δ n := by
  let := hσ.chartedSpace hZ hc
  obtain ⟨p, hp, hps⟩ := hσ.exists_extend_idealContactBoundaryMk hZ hc ⟨g n, hgZ⟩
  exact ((hps.of_le (by exact_mod_cast le_top)).comp n hg).congr_of_eventuallyEq
    (hσ.eventuallyEq_comp_of_eventually_eq_idealContactBoundaryMk hZ hc hg.continuousAt hgZ hδ hp)

/-- **Smooth maps out of the ideal contact boundary**: a function constant along the trajectories
induces a `C^m` map on the ideal contact boundary, for the charts of a section, exactly when it is
`C^m` along the section. -/
theorem contMDiff_lift_iff {f : ↥(liouvilleSkeleton Z)ᶜ → N}
    {hf : ∀ (x y : ↥(liouvilleSkeleton Z)ᶜ) (t : ℝ), flowOf Z t x = y → f x = f y} :
    letI := hσ.chartedSpace hZ hc
    ContMDiff J K m (lift f hf) ↔
      ContMDiff J K m fun s ↦ f ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ := by
  let := hσ.chartedSpace hZ hc
  rw [← (hσ.idealBoundaryDiffeomorph hZ hc).contMDiff_comp_diffeomorph_iff
    (by exact_mod_cast le_top)]
  simp only [comp_def, idealBoundaryDiffeomorph_apply, lift_mk]

end Projection

/-! ### The contact form -/

variable {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}

/-- **The contact form of a section on the ideal contact boundary**: the restriction `ι^* α` of the
Liouville form to the section, transported to the ideal contact boundary. The contact forms of two
sections define the same cooriented contact structure
(`TauCeti.IsLiouvilleSection.preservesCoorientation_idDiffeomorph`). -/
noncomputable def idealContactForm (α : SmoothForm I M ℝ 1) :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    SmoothForm J (IdealContactBoundary Z) ℝ 1 :=
  letI := hσ.chartedSpace hZ hc
  haveI := hσ.isManifold_chartedSpace hZ hc
  SmoothForm.mpullback (hσ.idealBoundaryDiffeomorph hZ hc).symm
    (hσ.idealBoundaryDiffeomorph hZ hc).symm.contMDiff (SmoothForm.mpullback ι hσ.contMDiff α)

/-- **The ideal contact boundary is a section of the flow**, for the charts of a section `ι`: the
map `∂∞M → M` which sends the class of `ι s` to `ι s`. -/
theorem isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm :
    letI := hσ.chartedSpace hZ hc
    IsLiouvilleSection J Z (ι ∘ (hσ.idealBoundaryDiffeomorph hZ hc).symm) :=
  letI := hσ.chartedSpace hZ hc
  hσ.comp_diffeomorph (hσ.idealBoundaryDiffeomorph hZ hc).symm

/-- The projection to the ideal contact boundary, as a section of the flow, is the quotient map. -/
theorem openProjection_comp_idealBoundaryDiffeomorph_symm :
    letI := hσ.chartedSpace hZ hc
    (hσ.isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm hZ hc).openProjection =
      openMk (Z := Z) := by
  let := hσ.chartedSpace hZ hc
  funext x
  rw [hσ.openProjection_comp_diffeomorph, Diffeomorph.symm_symm, idealBoundaryDiffeomorph_apply,
    openProjection_apply, idealContactBoundaryMk_projection, openMk_apply]

/-- The contact form of a section on the ideal contact boundary is the restriction of the Liouville
form to the ideal contact boundary, as a section of the flow. -/
theorem mpullback_comp_idealBoundaryDiffeomorph_symm :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    SmoothForm.mpullback _
        (hσ.isLiouvilleSection_comp_idealBoundaryDiffeomorph_symm hZ hc).contMDiff α =
      hσ.idealContactForm hZ hc α := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  rw [idealContactForm, SmoothForm.mpullback_mpullback]

/-- The diffeomorphism from a section to the ideal contact boundary is a strict contactomorphism: it
pulls the contact form of the section back to the restriction `ι^* α` of the Liouville form. -/
theorem isStrictContactomorphism_idealBoundaryDiffeomorph :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    (hσ.idealBoundaryDiffeomorph hZ hc).IsStrictContactomorphism
      (SmoothForm.mpullback ι hσ.contMDiff α) (hσ.idealContactForm hZ hc α) :=
  letI := hσ.chartedSpace hZ hc
  haveI := hσ.isManifold_chartedSpace hZ hc
  Diffeomorph.isStrictContactomorphism_def.2 (SmoothForm.mpullback_mpullback_symm _ _)

/-- **The ideal contact boundary is a contact manifold.** -/
theorem isContactForm_idealContactForm (hω : ω.IsNondegenerate) (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    (hσ.idealContactForm hZ hc α).IsContactForm := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  rw [← (hσ.idealBoundaryDiffeomorph hZ hc).isContactForm_mpullback_iff,
    Diffeomorph.isStrictContactomorphism_def.1
      (hσ.isStrictContactomorphism_idealBoundaryDiffeomorph hZ hc)]
  exact hσ.isContactForm_mpullback hω hα hZα

/-! ### Independence of the section -/

section Independence

variable {E'' H'' S' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J' : ModelWithCorners ℝ E'' H''} [TopologicalSpace S'] [ChartedSpace H'' S'] {ι' : S' → M}
  [IsManifold J' (⊤ : ℕ∞) S'] [BoundarylessManifold J' S'] (hσ' : IsLiouvilleSection J' Z ι')

/-- The diffeomorphisms from two sections to the ideal contact boundary differ by the transition
between the sections. -/
theorem idealBoundaryDiffeomorph_transition (s : S) :
    letI := hσ.chartedSpace hZ hc
    letI := hσ'.chartedSpace hZ hc
    hσ'.idealBoundaryDiffeomorph hZ hc (hσ.transition hσ' hZ hc s) =
      .mk ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ := by
  let := hσ'.chartedSpace hZ hc
  rw [transition_apply, idealBoundaryDiffeomorph_apply, idealContactBoundaryMk_projection]

/-- The map `s ↦ [ι s]` from a section to the ideal contact boundary is a local diffeomorphism for
the charts of every section. -/
theorem isLocalDiffeomorph_idealContactBoundaryMk_comp :
    letI := hσ'.chartedSpace hZ hc
    IsLocalDiffeomorph J J' (⊤ : ℕ∞) fun s ↦
      (.mk ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ : IdealContactBoundary Z) := by
  let := hσ'.chartedSpace hZ hc
  simpa only [← hσ.idealBoundaryDiffeomorph_transition hZ hc hσ', Diffeomorph.coe_trans,
    comp_def] using
    ((hσ.transition hσ' hZ hc).trans (hσ'.idealBoundaryDiffeomorph hZ hc)).isLocalDiffeomorph

omit [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [BoundarylessManifold I M] [IsManifold J (⊤ : ℕ∞) S]
  [BoundarylessManifold J S] in
/-- Every point of the ideal contact boundary is the class of a point of the section. -/
private theorem exists_idealContactBoundaryMk_eq (q : IdealContactBoundary Z) :
    ∃ (_ : Unit) (s : S), .mk ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ = q := by
  induction q with | mk x
  exact ⟨(), hσ.projection x, hσ.idealContactBoundaryMk_projection x⟩

/-- **The smooth structure of the ideal contact boundary does not depend on the section**: the
identity map, as a diffeomorphism from the structure of one section to that of another. -/
noncomputable def idDiffeomorph :
    @Diffeomorph ℝ _ E' _ _ E'' _ _ H' _ H'' _ J J' (IdealContactBoundary Z) _
      (hσ.chartedSpace hZ hc) (IdealContactBoundary Z) _ (hσ'.chartedSpace hZ hc) (⊤ : ℕ∞) :=
  diffeomorphOfForallIsLocalDiffeomorph (U := fun _ : Unit ↦ S) (hσ.chartedSpace hZ hc)
    (hσ'.chartedSpace hZ hc) hσ.exists_idealContactBoundaryMk_eq
    (fun _ ↦ hσ.isLocalDiffeomorph_idealContactBoundaryMk_comp hZ hc hσ)
    fun _ ↦ hσ.isLocalDiffeomorph_idealContactBoundaryMk_comp hZ hc hσ'

/-- The comparison diffeomorphism between the structures of two sections is the identity map. -/
@[simp]
theorem coe_idDiffeomorph :
    letI := hσ.chartedSpace hZ hc
    letI := hσ'.chartedSpace hZ hc
    ⇑(hσ.idDiffeomorph hZ hc hσ') = id :=
  coe_diffeomorphOfForallIsLocalDiffeomorph ..

/-- The comparison diffeomorphism from the structure of a section to itself is the identity. -/
@[simp]
theorem idDiffeomorph_self :
    letI := hσ.chartedSpace hZ hc
    hσ.idDiffeomorph hZ hc hσ = Diffeomorph.refl J (IdealContactBoundary Z) (⊤ : ℕ∞) := by
  let := hσ.chartedSpace hZ hc
  exact Diffeomorph.ext fun q ↦ by simp only [coe_idDiffeomorph, Diffeomorph.coe_refl]

/-- The comparison diffeomorphism in the opposite direction is the inverse. -/
@[simp]
theorem idDiffeomorph_symm :
    letI := hσ.chartedSpace hZ hc
    letI := hσ'.chartedSpace hZ hc
    (hσ.idDiffeomorph hZ hc hσ').symm = hσ'.idDiffeomorph hZ hc hσ := by
  let := hσ.chartedSpace hZ hc
  let := hσ'.chartedSpace hZ hc
  exact Diffeomorph.ext fun q ↦ (diffeomorphOfForallIsLocalDiffeomorph_symm_apply ..).trans
    (congrFun (hσ'.coe_idDiffeomorph hZ hc hσ) q).symm

/-- The comparison diffeomorphisms between the structures of three sections compose. -/
@[simp]
theorem idDiffeomorph_trans {E₃ H₃ S₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {J₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace S₃]
    [ChartedSpace H₃ S₃] {ι₃ : S₃ → M} [IsManifold J₃ (⊤ : ℕ∞) S₃] [BoundarylessManifold J₃ S₃]
    (hσ₃ : IsLiouvilleSection J₃ Z ι₃) :
    letI := hσ.chartedSpace hZ hc
    letI := hσ'.chartedSpace hZ hc
    letI := hσ₃.chartedSpace hZ hc
    (hσ.idDiffeomorph hZ hc hσ').trans (hσ'.idDiffeomorph hZ hc hσ₃) =
      hσ.idDiffeomorph hZ hc hσ₃ := by
  let := hσ.chartedSpace hZ hc
  let := hσ'.chartedSpace hZ hc
  let := hσ₃.chartedSpace hZ hc
  refine Diffeomorph.ext fun q ↦ ?_
  simp only [Diffeomorph.coe_trans, comp_apply, coe_idDiffeomorph, id_eq]

/-- **The maximal atlas of the ideal contact boundary does not depend on the section**, for sections
modelled on the same space. -/
theorem maximalAtlas_chartedSpace_eq {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
    {ι' : S' → M} [IsManifold J (⊤ : ℕ∞) S'] [BoundarylessManifold J S']
    (hσ' : IsLiouvilleSection J Z ι') :
    (letI := hσ.chartedSpace hZ hc; IsManifold.maximalAtlas J (⊤ : ℕ∞) (IdealContactBoundary Z)) =
      (letI := hσ'.chartedSpace hZ hc
       IsManifold.maximalAtlas J (⊤ : ℕ∞) (IdealContactBoundary Z)) :=
  maximalAtlas_eq_of_forall_isLocalDiffeomorph (U := fun _ : Unit ↦ S)
    hσ.exists_idealContactBoundaryMk_eq (hσ.isManifold_chartedSpace hZ hc)
    (hσ'.isManifold_chartedSpace hZ hc)
    (fun _ ↦ hσ.isLocalDiffeomorph_idealContactBoundaryMk_comp hZ hc hσ)
    fun _ ↦ hσ.isLocalDiffeomorph_idealContactBoundaryMk_comp hZ hc hσ'

end Independence

end Structure

/-! ### The contact structure induced by the Liouville form -/

section ContactStructure

variable [I.Boundaryless] {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1}

/-- **The contact structure of the ideal contact boundary is induced by the Liouville form**: the
projection to the ideal contact boundary pulls the contact form of a section back to `e^{-c} α`, for
the crossing time `c` of the section, tested on a smooth map `g : N → M` which avoids the
skeleton. -/
theorem mpullback_idealContactBoundaryMk_comp_idealContactForm_apply {E₁ H₁ N : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N]
    [IsManifold K (⊤ : ℕ∞) N] {g : N → M} (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) (hg : ContMDiff K I (⊤ : ℕ∞) g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) (n : N) :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    (SmoothForm.mpullback _ (hσ.contMDiff_idealContactBoundaryMk_comp hZ hc hg hgZ)
        (hσ.idealContactForm hZ hc α)).val n =
      Real.exp (-hσ.crossingTime ⟨g n, hgZ n⟩) • (SmoothForm.mpullback g hg α).val n := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  rw [← hσ.mpullback_projection_comp_mpullback_apply hZ hc hα hZα hg hgZ,
    ← Diffeomorph.isStrictContactomorphism_def.1
      (hσ.isStrictContactomorphism_idealBoundaryDiffeomorph hZ hc), SmoothForm.mpullback_mpullback]
  simp only [hσ.idealContactBoundaryMk_comp_eq hZ hc hgZ]

/-- **The contact form of a section on a moving direction**: let `δ` be a map into the ideal contact
boundary which near `n` is the class of a map `g` into `M`, differentiable at `n` with `g n` off the
skeleton. Then the contact form of the section on the derivative of `δ` is `e^{-c}` times the
Liouville form on the derivative of `g`, for the crossing time `c` of `g n`. -/
theorem idealContactForm_apply_mfderiv {E₁ H₁ N : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N]
    (hα : mextDeriv α.val = ω.val) (hZα : RoughForm.interior Z ω.val = α.val) {g : N → M}
    {δ : N → IdealContactBoundary Z} {n : N} (hg : MDifferentiableAt K I g n)
    (hgZ : g n ∉ liouvilleSkeleton Z)
    (hδ : ∀ᶠ n' in 𝓝 n, ∀ h : g n' ∉ liouvilleSkeleton Z, δ n' = .mk ⟨g n', h⟩)
    (v : TangentSpace K n) :
    letI := hσ.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    (hσ.idealContactForm hZ hc α).val (δ n) ![mfderiv K J δ n v] =
      Real.exp (-hσ.crossingTime ⟨g n, hgZ⟩) * α.val (g n) ![mfderiv K I g n v] := by
  let := hσ.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  obtain ⟨p, hp, hps⟩ := hσ.exists_extend_idealContactBoundaryMk hZ hc ⟨g n, hgZ⟩
  have he := hσ.eventuallyEq_comp_of_eventually_eq_idealContactBoundaryMk hZ hc hg.continuousAt hgZ
    hδ hp
  rw [he.mfderiv_eq, he.self_of_nhds, mfderiv_comp n (hps.mdifferentiableAt (by simp)) hg,
    ContinuousLinearMap.comp_apply]
  -- It remains to evaluate the form on `dp`. Test the formula for the pullback on the inclusion of
  -- the complement of the skeleton, an open subset of `M`.
  let U : TopologicalSpace.Opens M := ⟨_, hσ.isOpen_compl_liouvilleSkeleton hZ hc⟩
  let x : U := ⟨g n, hgZ⟩
  have hpU : (fun y : U ↦ (.mk ⟨y, y.property⟩ : IdealContactBoundary Z)) =
      p ∘ (Subtype.val : U → M) := funext fun y ↦ (hp ⟨y, y.property⟩).symm
  let w : TangentSpace I x := mfderiv K I g n v
  have h := congrArg (fun φ ↦ φ ![w])
    (hσ.mpullback_idealContactBoundaryMk_comp_idealContactForm_apply
      hZ hc hα hZα (contMDiff_subtypeVal (U := U)) (fun y ↦ y.property) x)
  simp only [hpU] at h
  rw [_root_.smul_apply, smul_eq_mul] at h
  refine ((SmoothForm.mpullback_apply_one _ _ _ x w).trans ?_).symm.trans
    (h.trans (congrArg (Real.exp (-hσ.crossingTime ⟨g n, hgZ⟩) * ·)
      ((SmoothForm.mpullback_apply_one _ _ _ x w).trans ?_)))
  · exact congrArg (fun u ↦ (hσ.idealContactForm hZ hc α).val (p (g n)) ![u])
      (Manifold.mfderiv_comp_subtype_val_apply (f := p) (x := x) w)
  · exact congrArg (fun u ↦ α.val (g n) ![u]) (Manifold.mfderiv_subtype_val_apply x w)

variable {E'' H'' S' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J' : ModelWithCorners ℝ E'' H''} [TopologicalSpace S'] [ChartedSpace H'' S'] {ι' : S' → M}
  [IsManifold J' (⊤ : ℕ∞) S'] [BoundarylessManifold J' S'] (hσ' : IsLiouvilleSection J' Z ι')

/-- **The contact forms of two sections on the ideal contact boundary differ by the transition
factor**: at the class of `x`, the contact form of the second section is `f(π x)` times that of the
first, for the projection `π` to the first section and the transition factor `f`. -/
theorem mpullback_idDiffeomorph_idealContactForm_apply (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) (x : ↥(liouvilleSkeleton Z)ᶜ) :
    letI := hσ.chartedSpace hZ hc
    letI := hσ'.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    haveI := hσ'.isManifold_chartedSpace hZ hc
    (SmoothForm.mpullback (hσ.idDiffeomorph hZ hc hσ') (hσ.idDiffeomorph hZ hc hσ').contMDiff
        (hσ'.idealContactForm hZ hc α)).val (.mk x) =
      hσ.transitionFactor hσ' (hσ.projection x) • (hσ.idealContactForm hZ hc α).val (.mk x) := by
  let := hσ.chartedSpace hZ hc
  let := hσ'.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  have := hσ'.isManifold_chartedSpace hZ hc
  have hcomp : hσ.idDiffeomorph hZ hc hσ' ∘ hσ.idealBoundaryDiffeomorph hZ hc =
      hσ'.idealBoundaryDiffeomorph hZ hc ∘ hσ.transition hσ' hZ hc := funext fun s ↦ by
    rw [comp_apply, comp_apply, coe_idDiffeomorph, id_eq,
      hσ.idealBoundaryDiffeomorph_transition hZ hc hσ', idealBoundaryDiffeomorph_apply]
  -- Pull both sides back to the first section, where this is the statement for the transition.
  rw [← hσ.idealContactBoundaryMk_projection x, ← hσ.idealBoundaryDiffeomorph_apply hZ hc,
    ← SmoothForm.mpullback_apply_eq_smul_iff, Diffeomorph.isStrictContactomorphism_def.1
      (hσ.isStrictContactomorphism_idealBoundaryDiffeomorph hZ hc),
    ← hσ.mpullback_transition_mpullback_apply hσ' hZ hc hα hZα,
    ← Diffeomorph.isStrictContactomorphism_def.1
      (hσ'.isStrictContactomorphism_idealBoundaryDiffeomorph hZ hc),
    SmoothForm.mpullback_mpullback, SmoothForm.mpullback_mpullback]
  simp only [hcomp]

/-- **The cooriented contact structure of the ideal contact boundary does not depend on the
section**: the identity map preserves the cooriented contact structures given by the contact forms
of two sections. -/
theorem preservesCoorientation_idDiffeomorph (hα : mextDeriv α.val = ω.val)
    (hZα : RoughForm.interior Z ω.val = α.val) :
    letI := hσ.chartedSpace hZ hc
    letI := hσ'.chartedSpace hZ hc
    haveI := hσ.isManifold_chartedSpace hZ hc
    haveI := hσ'.isManifold_chartedSpace hZ hc
    (hσ.idDiffeomorph hZ hc hσ').PreservesCoorientation (hσ.idealContactForm hZ hc α)
      (hσ'.idealContactForm hZ hc α) := by
  let := hσ.chartedSpace hZ hc
  let := hσ'.chartedSpace hZ hc
  have := hσ.isManifold_chartedSpace hZ hc
  have := hσ'.isManifold_chartedSpace hZ hc
  refine Diffeomorph.preservesCoorientation_def.2 fun q ↦ ?_
  induction q with | mk x
  exact ⟨_, hσ.transitionFactor_pos hσ' _,
    hσ.mpullback_idDiffeomorph_idealContactForm_apply hZ hc hσ' hα hZα x⟩

end ContactStructure

end IsLiouvilleSection

end TauCeti

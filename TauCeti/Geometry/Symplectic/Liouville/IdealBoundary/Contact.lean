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

Let `M` be a completion of a Liouville domain, with Liouville form `α`, Liouville field `Z` and
skeleton `𝔠`. A section `ι : S → M` of the Liouville flow (`TauCeti.IsLiouvilleSection`), such as
the boundary of a Liouville domain with completion `M`, is homeomorphic to the ideal contact
boundary `∂∞M = (M \ 𝔠) / ℝ` (`TauCeti.IsLiouvilleSection.idealBoundaryHomeomorph`). This file
transports the smooth structure of `S` and the contact form `ι^* α` along this homeomorphism, to a
manifold structure (`TauCeti.IsLiouvilleSection.chartedSpace`) and a contact form `β_ι`
(`TauCeti.IsLiouvilleSection.idealContactForm`) on `∂∞M`, and shows that the resulting cooriented
contact manifold does not depend on the section.

* The smooth structure does not depend on the section: the identity of `∂∞M` is a diffeomorphism
  between the structures of two sections (`TauCeti.IsLiouvilleSection.idDiffeomorph`), which for
  sections modelled on the same space have the same maximal atlas
  (`TauCeti.IsLiouvilleSection.maximalAtlas_chartedSpace_eq`).
* The cooriented contact structure `ker β_ι` does not depend on the section: the identity preserves
  it (`TauCeti.IsLiouvilleSection.preservesCoorientation_idDiffeomorph`).
* The projection `M \ 𝔠 → ∂∞M` is smooth
  (`TauCeti.IsLiouvilleSection.contMDiff_idealContactBoundaryMk_comp`) and pulls `β_ι` back to a
  positive multiple `e^{-c} α` of the Liouville form, where `c` is the crossing time of the section
  (`TauCeti.IsLiouvilleSection.mpullback_idealContactBoundaryMk_comp_idealContactForm_apply`). So
  the contact structure is the one induced by `ker α`.

The type `∂∞M` depends only on `Z`, and it carries no preferred charts, only a preferred maximal
atlas. The manifold structure is therefore a definition and not an instance, which is used by
choosing a section and writing `let := hσ.chartedSpace h hZ`.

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
open scoped Manifold

namespace TauCeti

open IdealContactBoundary

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {Z : (x : M) → TangentSpace I x}
  [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}
  {E' H' S : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} [TopologicalSpace S] [ChartedSpace H' S] {ι : S → M}
  [IsManifold J (⊤ : ℕ∞) S] [BoundarylessManifold J S]

namespace IsLiouvilleSection

variable (hσ : IsLiouvilleSection J Z ι) (h : IsLiouvilleCompletion ω α W)
  (hZ : RoughForm.interior Z ω.val = α.val)

/-! ### The smooth structure -/

/-- The charted space structure on the ideal contact boundary transported from a section of the
Liouville flow. Its maximal atlas does not depend on the section
(`TauCeti.IsLiouvilleSection.maximalAtlas_chartedSpace_eq`). -/
@[instance_reducible]
noncomputable def chartedSpace : ChartedSpace H' (IdealContactBoundary Z) :=
  (hσ.idealBoundaryHomeomorph h hZ).symm.pullbackChartedSpace

/-- The ideal contact boundary is a smooth manifold, for the charts of a section. -/
theorem isManifold_chartedSpace :
    letI := hσ.chartedSpace h hZ
    IsManifold J (⊤ : ℕ∞) (IdealContactBoundary Z) :=
  (hσ.idealBoundaryHomeomorph h hZ).symm.pullback_isManifold J _

/-- **A section of the Liouville flow is diffeomorphic to the ideal contact boundary**, for the
charts of the section, by the map sending `s` to the class of `ι s`. -/
noncomputable def idealBoundaryDiffeomorph :
    letI := hσ.chartedSpace h hZ
    S ≃ₘ^(⊤ : ℕ∞)⟮J, J⟯ IdealContactBoundary Z :=
  letI := hσ.chartedSpace h hZ
  ((hσ.idealBoundaryHomeomorph h hZ).symm.pullbackDiffeomorph J _).symm

/-- The diffeomorphism from a section to the ideal contact boundary sends a point to its class. -/
@[simp]
theorem idealBoundaryDiffeomorph_apply (s : S) :
    letI := hσ.chartedSpace h hZ
    hσ.idealBoundaryDiffeomorph h hZ s = .mk ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ :=
  (congrFun (Homeomorph.coe_pullbackDiffeomorph_symm J _ _) s).trans
    (hσ.idealBoundaryHomeomorph_apply h hZ s)

/-- The inverse of the diffeomorphism from a section to the ideal contact boundary is induced by the
projection to the section. -/
@[simp]
theorem idealBoundaryDiffeomorph_symm_mk (x : ↥(liouvilleSkeleton Z)ᶜ) :
    letI := hσ.chartedSpace h hZ
    (hσ.idealBoundaryDiffeomorph h hZ).symm (.mk x) = hσ.projection x :=
  (congrFun (Homeomorph.coe_pullbackDiffeomorph J _ _) (IdealContactBoundary.mk x)).trans
    (hσ.idealBoundaryHomeomorph_symm_mk h hZ x)

section Projection

variable {E₁ H₁ N : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
  {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N] {g : N → M}

omit [TopologicalSpace N] in
/-- The class of `x` in the ideal contact boundary is the class of its projection to a section. -/
private theorem idealContactBoundaryMk_comp_eq (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) :
    letI := hσ.chartedSpace h hZ
    (fun n ↦ (.mk ⟨g n, hgZ n⟩ : IdealContactBoundary Z)) =
      hσ.idealBoundaryDiffeomorph h hZ ∘ fun n ↦ hσ.projection ⟨g n, hgZ n⟩ := by
  let := hσ.chartedSpace h hZ
  funext n
  rw [comp_apply, ← hσ.idealBoundaryDiffeomorph_symm_mk h hZ, Diffeomorph.apply_symm_apply]

/-- **The projection to the ideal contact boundary is smooth**, for the charts of every section,
tested on a smooth map `g : N → M` which avoids the skeleton. -/
theorem contMDiff_idealContactBoundaryMk_comp (hg : ContMDiff K I (⊤ : ℕ∞) g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) :
    letI := hσ.chartedSpace h hZ
    ContMDiff K J (⊤ : ℕ∞) fun n ↦ (.mk ⟨g n, hgZ n⟩ : IdealContactBoundary Z) := by
  let := hσ.chartedSpace h hZ
  rw [hσ.idealContactBoundaryMk_comp_eq h hZ hgZ]
  exact (hσ.idealBoundaryDiffeomorph h hZ).contMDiff.comp (hσ.contMDiff_projection_comp h hZ hg hgZ)

end Projection

/-! ### The contact form -/

/-- **The contact form of a section on the ideal contact boundary**: the restriction `ι^* α` of the
Liouville form to the section, transported to the ideal contact boundary. The contact forms of two
sections define the same cooriented contact structure
(`TauCeti.IsLiouvilleSection.preservesCoorientation_idDiffeomorph`). -/
noncomputable def idealContactForm :
    letI := hσ.chartedSpace h hZ
    haveI := hσ.isManifold_chartedSpace h hZ
    SmoothForm J (IdealContactBoundary Z) ℝ 1 :=
  letI := hσ.chartedSpace h hZ
  haveI := hσ.isManifold_chartedSpace h hZ
  SmoothForm.mpullback (hσ.idealBoundaryDiffeomorph h hZ).symm
    (hσ.idealBoundaryDiffeomorph h hZ).symm.contMDiff (SmoothForm.mpullback ι hσ.contMDiff α)

/-- The diffeomorphism from a section to the ideal contact boundary is a strict contactomorphism: it
pulls the contact form of the section back to the restriction `ι^* α` of the Liouville form. -/
theorem isStrictContactomorphism_idealBoundaryDiffeomorph :
    letI := hσ.chartedSpace h hZ
    haveI := hσ.isManifold_chartedSpace h hZ
    (hσ.idealBoundaryDiffeomorph h hZ).IsStrictContactomorphism
      (SmoothForm.mpullback ι hσ.contMDiff α) (hσ.idealContactForm h hZ) :=
  letI := hσ.chartedSpace h hZ
  haveI := hσ.isManifold_chartedSpace h hZ
  Diffeomorph.isStrictContactomorphism_def.2 (SmoothForm.mpullback_mpullback_symm _ _)

/-- **The ideal contact boundary is a contact manifold.** -/
theorem isContactForm_idealContactForm :
    letI := hσ.chartedSpace h hZ
    haveI := hσ.isManifold_chartedSpace h hZ
    (hσ.idealContactForm h hZ).IsContactForm := by
  let := hσ.chartedSpace h hZ
  have := hσ.isManifold_chartedSpace h hZ
  rw [← (hσ.idealBoundaryDiffeomorph h hZ).isContactForm_mpullback_iff,
    Diffeomorph.isStrictContactomorphism_def.1
      (hσ.isStrictContactomorphism_idealBoundaryDiffeomorph h hZ)]
  exact hσ.isContactForm_mpullback hZ h.isNondegenerate h.mextDeriv_eq

/-- **The contact structure of the ideal contact boundary is induced by the Liouville form**: the
projection to the ideal contact boundary pulls the contact form of a section back to `e^{-c} α`, for
the crossing time `c` of the section, tested on a smooth map `g : N → M` which avoids the
skeleton. -/
theorem mpullback_idealContactBoundaryMk_comp_idealContactForm_apply {E₁ H₁ N : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] [TopologicalSpace H₁]
    {K : ModelWithCorners ℝ E₁ H₁} [TopologicalSpace N] [ChartedSpace H₁ N]
    [IsManifold K (⊤ : ℕ∞) N] {g : N → M} (hg : ContMDiff K I (⊤ : ℕ∞) g)
    (hgZ : ∀ n, g n ∉ liouvilleSkeleton Z) (n : N) :
    letI := hσ.chartedSpace h hZ
    haveI := hσ.isManifold_chartedSpace h hZ
    (SmoothForm.mpullback _ (hσ.contMDiff_idealContactBoundaryMk_comp h hZ hg hgZ)
        (hσ.idealContactForm h hZ)).val n =
      Real.exp (-hσ.crossingTime ⟨g n, hgZ n⟩) • (SmoothForm.mpullback g hg α).val n := by
  let := hσ.chartedSpace h hZ
  have := hσ.isManifold_chartedSpace h hZ
  rw [← hσ.mpullback_projection_comp_mpullback_apply h hZ hg hgZ,
    ← Diffeomorph.isStrictContactomorphism_def.1
      (hσ.isStrictContactomorphism_idealBoundaryDiffeomorph h hZ), SmoothForm.mpullback_mpullback]
  simp only [hσ.idealContactBoundaryMk_comp_eq h hZ hgZ]

/-! ### Independence of the section -/

section Independence

variable {E'' H'' S' : Type*} [NormedAddCommGroup E''] [NormedSpace ℝ E''] [TopologicalSpace H'']
  {J' : ModelWithCorners ℝ E'' H''} [TopologicalSpace S'] [ChartedSpace H'' S'] {ι' : S' → M}
  [IsManifold J' (⊤ : ℕ∞) S'] [BoundarylessManifold J' S'] (hσ' : IsLiouvilleSection J' Z ι')

/-- The diffeomorphisms from two sections to the ideal contact boundary differ by the transition
between the sections. -/
theorem idealBoundaryDiffeomorph_transition (s : S) :
    letI := hσ.chartedSpace h hZ
    letI := hσ'.chartedSpace h hZ
    hσ'.idealBoundaryDiffeomorph h hZ (hσ.transition hσ' h hZ s) =
      .mk ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩ := by
  let := hσ'.chartedSpace h hZ
  rw [transition_apply, ← hσ'.idealBoundaryDiffeomorph_symm_mk h hZ, Diffeomorph.apply_symm_apply]

/-- **The smooth structure of the ideal contact boundary does not depend on the section**: the
identity map, as a diffeomorphism from the structure of one section to that of another. -/
noncomputable def idDiffeomorph :
    @Diffeomorph ℝ _ E' _ _ E'' _ _ H' _ H'' _ J J' (IdealContactBoundary Z) _
      (hσ.chartedSpace h hZ) (IdealContactBoundary Z) _ (hσ'.chartedSpace h hZ) (⊤ : ℕ∞) :=
  letI := hσ.chartedSpace h hZ
  letI := hσ'.chartedSpace h hZ
  (hσ.idealBoundaryDiffeomorph h hZ).symm.trans
    ((hσ.transition hσ' h hZ).trans (hσ'.idealBoundaryDiffeomorph h hZ))

/-- The comparison diffeomorphism between the structures of two sections is the identity map. -/
@[simp]
theorem coe_idDiffeomorph :
    letI := hσ.chartedSpace h hZ
    letI := hσ'.chartedSpace h hZ
    ⇑(hσ.idDiffeomorph h hZ hσ') = id := by
  let := hσ.chartedSpace h hZ
  let := hσ'.chartedSpace h hZ
  funext q
  simp only [idDiffeomorph, Diffeomorph.coe_trans, comp_apply,
    hσ.idealBoundaryDiffeomorph_transition h hZ hσ', id_eq]
  rw [← hσ.idealBoundaryDiffeomorph_apply h hZ, Diffeomorph.apply_symm_apply]

/-- The comparison diffeomorphism from the structure of a section to itself is the identity. -/
@[simp]
theorem idDiffeomorph_self :
    letI := hσ.chartedSpace h hZ
    hσ.idDiffeomorph h hZ hσ = Diffeomorph.refl J (IdealContactBoundary Z) (⊤ : ℕ∞) := by
  let := hσ.chartedSpace h hZ
  exact Diffeomorph.ext fun q ↦ by simp only [coe_idDiffeomorph, Diffeomorph.coe_refl]

/-- The comparison diffeomorphism in the opposite direction is the inverse. -/
@[simp]
theorem symm_idDiffeomorph :
    letI := hσ.chartedSpace h hZ
    letI := hσ'.chartedSpace h hZ
    (hσ.idDiffeomorph h hZ hσ').symm = hσ'.idDiffeomorph h hZ hσ := by
  let := hσ.chartedSpace h hZ
  let := hσ'.chartedSpace h hZ
  exact Diffeomorph.ext fun q ↦ (hσ.idDiffeomorph h hZ hσ').injective <|
    (Diffeomorph.apply_symm_apply _ q).trans <| .symm <|
      (congrFun (hσ.coe_idDiffeomorph h hZ hσ') _).trans
        (congrFun (hσ'.coe_idDiffeomorph h hZ hσ) q)

/-- The comparison diffeomorphisms between the structures of three sections compose. -/
@[simp]
theorem trans_idDiffeomorph {E₃ H₃ S₃ : Type*} [NormedAddCommGroup E₃] [NormedSpace ℝ E₃]
    [TopologicalSpace H₃] {J₃ : ModelWithCorners ℝ E₃ H₃} [TopologicalSpace S₃]
    [ChartedSpace H₃ S₃] {ι₃ : S₃ → M} [IsManifold J₃ (⊤ : ℕ∞) S₃] [BoundarylessManifold J₃ S₃]
    (hσ₃ : IsLiouvilleSection J₃ Z ι₃) :
    letI := hσ.chartedSpace h hZ
    letI := hσ'.chartedSpace h hZ
    letI := hσ₃.chartedSpace h hZ
    (hσ.idDiffeomorph h hZ hσ').trans (hσ'.idDiffeomorph h hZ hσ₃) =
      hσ.idDiffeomorph h hZ hσ₃ := by
  let := hσ.chartedSpace h hZ
  let := hσ'.chartedSpace h hZ
  let := hσ₃.chartedSpace h hZ
  refine Diffeomorph.ext fun q ↦ ?_
  simp only [Diffeomorph.coe_trans, comp_apply, coe_idDiffeomorph, id_eq]

/-- **The maximal atlas of the ideal contact boundary does not depend on the section**, for sections
modelled on the same space. -/
theorem maximalAtlas_chartedSpace_eq {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
    {ι' : S' → M} [IsManifold J (⊤ : ℕ∞) S'] [BoundarylessManifold J S']
    (hσ' : IsLiouvilleSection J Z ι') :
    (letI := hσ.chartedSpace h hZ; IsManifold.maximalAtlas J (⊤ : ℕ∞) (IdealContactBoundary Z)) =
      (letI := hσ'.chartedSpace h hZ
       IsManifold.maximalAtlas J (⊤ : ℕ∞) (IdealContactBoundary Z)) := by
  -- The map from the first section is a local diffeomorphism for both structures.
  refine maximalAtlas_eq_of_forall_isLocalDiffeomorph (U := fun _ : Unit ↦ S)
    (φ := fun _ s ↦ IdealContactBoundary.mk ⟨ι s, hσ.notMem_liouvilleSkeleton s⟩) (fun q ↦ ?_)
    (hσ.isManifold_chartedSpace h hZ) (hσ'.isManifold_chartedSpace h hZ) (fun _ ↦ ?_) fun _ ↦ ?_
  · obtain ⟨s, rfl⟩ := (hσ.idealBoundaryHomeomorph h hZ).surjective q
    exact ⟨(), s, (hσ.idealBoundaryHomeomorph_apply h hZ s).symm⟩
  · let := hσ.chartedSpace h hZ
    simpa only [← hσ.idealBoundaryDiffeomorph_apply h hZ] using
      (hσ.idealBoundaryDiffeomorph h hZ).isLocalDiffeomorph
  · let := hσ'.chartedSpace h hZ
    simpa only [← hσ.idealBoundaryDiffeomorph_transition h hZ hσ', Diffeomorph.coe_trans,
      comp_def] using
      ((hσ.transition hσ' h hZ).trans (hσ'.idealBoundaryDiffeomorph h hZ)).isLocalDiffeomorph

/-- **The cooriented contact structure of the ideal contact boundary does not depend on the
section**: the identity map preserves the cooriented contact structures given by the contact forms
of two sections. -/
theorem preservesCoorientation_idDiffeomorph :
    letI := hσ.chartedSpace h hZ
    letI := hσ'.chartedSpace h hZ
    haveI := hσ.isManifold_chartedSpace h hZ
    haveI := hσ'.isManifold_chartedSpace h hZ
    (hσ.idDiffeomorph h hZ hσ').PreservesCoorientation (hσ.idealContactForm h hZ)
      (hσ'.idealContactForm h hZ) :=
  letI := hσ.chartedSpace h hZ
  letI := hσ'.chartedSpace h hZ
  haveI := hσ.isManifold_chartedSpace h hZ
  haveI := hσ'.isManifold_chartedSpace h hZ
  (hσ.isStrictContactomorphism_idealBoundaryDiffeomorph h hZ).preservesCoorientation.symm.trans
    ((hσ.preservesCoorientation_transition hσ' h hZ).trans
      (hσ'.isStrictContactomorphism_idealBoundaryDiffeomorph h hZ).preservesCoorientation)

end Independence

end IsLiouvilleSection

end TauCeti

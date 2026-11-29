/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.SchottkyDouble.Basic
public import TauCeti.Geometry.Manifold.VectorBundle.Pullback
import TauCeti.Topology.Constructions.DoubleAlong.Separation

/-!
# Gluing native sections across a Schottky seam

Given `C^n` sections over open neighbourhoods of the two sheets, a common section germ
along the seam suffices to glue the two original-sheet restrictions. This applies directly
to native pullbacks of a given bundle on the double, such as a determinant line, without
choosing bundle trivializations on either sheet.
-/

public section

open Bundle Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology

namespace TauCeti.SchottkyDouble

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ClosedUpperHalfPlane M]
  [IsManifold closedUpperHalfPlaneModel 1 M]

local notation "A" => (borderedInterior M : Set M)ᶜ
local notation "D" => SchottkyDouble M
local notation "ID" => 𝓘(ℝ, ℂ)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : SchottkyDouble M → Type*} [∀ z, Nonempty (E z)] [∀ z, TopologicalSpace (E z)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] {n : ℕ∞ω}

private theorem isOpen_union_of_closed_cover {X : Type*} [TopologicalSpace X]
    {L R : Set X} {W : Opens X}
    (hCover : ∀ z, z ∈ L ∨ z ∈ R) (hLR : L ∩ R ⊆ W) (hR : IsClosed R) :
    IsOpen (L ∪ (W : Set X)) := by
  have heq : L ∪ (W : Set X) = Rᶜ ∪ (W : Set X) := by
    ext z
    constructor
    · rintro (hz | hz)
      · by_cases hr : z ∈ R
        · exact Or.inr (hLR ⟨hz, hr⟩)
        · exact Or.inl hr
      · exact Or.inr hz
    · rintro (hz | hz)
      · exact Or.inl ((hCover z).resolve_right hz)
      · exact Or.inr hz
  rw [heq]
  exact hR.isOpen_compl.union W.isOpen

private theorem contMDiffAt_of_open_section_eq {U : Opens D} {O : Set D} (ho : IsOpen O)
    (hOU : O ⊆ U)
    (s : Cₛ^n⟮ID; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, D)) *ᵖ E⟯)
    {g : ∀ z, E z} (heq : ∀ z (hz : z ∈ O), g z = s ⟨z, hOU hz⟩) {z : D} (hz : z ∈ O) :
    ContMDiffAt ID ((ID).prod 𝓘(ℝ, F)) n (T% g) z := by
  let u : U := ⟨z, hOU hz⟩
  let b : C(U, D) := ⟨Subtype.val, continuous_subtypeVal⟩
  have hs : ContMDiff ID ((ID).prod 𝓘(ℝ, F)) n
      (fun x : U ↦ TotalSpace.mk' F (x : D) (s x)) :=
    (Pullback.contMDiff_lift b contMDiff_subtypeVal).comp s.contMDiff
  apply (contMDiffAt_subtype_iff (x := u)).1
  apply hs.contMDiffAt.congr_of_eventuallyEq
  filter_upwards [(ho.preimage continuous_subtypeVal).mem_nhds (show u.val ∈ O from hz)] with x hx
  exact congrArg (TotalSpace.mk' F (x : D)) (heq x hx)

/-- Native sections over open neighbourhoods of both original sheets glue uniquely if they
agree on one common open neighbourhood of the seam. The global section retains all original
sheet values and agrees with the common section on the chosen seam neighbourhood. -/
theorem existsUnique_section_of_seam_germ
    {U V W : Opens D}
    (hU : range (DoubleAlong.inl A) ⊆ U) (hV : range (DoubleAlong.inr A) ⊆ V)
    (hW : DoubleAlong.inl A '' A ⊆ W) (hWU : W ≤ U) (hWV : W ≤ V)
    (s₁ : Cₛ^n⟮ID; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(U, D)) *ᵖ E⟯)
    (s₂ : Cₛ^n⟮ID; F, (⟨Subtype.val, continuous_subtypeVal⟩ : C(V, D)) *ᵖ E⟯)
    (hEq : ∀ z (hz : z ∈ W), s₁ ⟨z, hWU hz⟩ = s₂ ⟨z, hWV hz⟩) :
    ∃! s : Cₛ^n⟮ID; F, E⟯,
      (∀ x, s (DoubleAlong.inl A x) = s₁ ⟨_, hU (mem_range_self x)⟩) ∧
      (∀ x, s (DoubleAlong.inr A x) = s₂ ⟨_, hV (mem_range_self x)⟩) ∧
      ∀ z (hz : z ∈ W), s z = s₁ ⟨z, hWU hz⟩ := by
  classical
  let L := range (DoubleAlong.inl A)
  let R := range (DoubleAlong.inr A)
  have hc (z : D) : z ∈ L ∨ z ∈ R := by
    induction z using DoubleAlong.induction_on with
    | hl x => exact Or.inl (mem_range_self x)
    | hr x => exact Or.inr (mem_range_self x)
  have hi : L ∩ R ⊆ W := by
    rintro _ ⟨⟨x, rfl⟩, y, hy⟩
    exact hW ⟨x, ((DoubleAlong.inl_eq_inr_iff A).1 hy.symm).2, rfl⟩
  have hA : IsClosed A := (borderedInterior M).isOpen.isClosed_compl
  have hoL := isOpen_union_of_closed_cover hc hi
    (DoubleAlong.isClosedEmbedding_inr A hA).isClosed_range
  have hoR := isOpen_union_of_closed_cover (fun z ↦ (hc z).symm)
    (fun _ hz ↦ hi ⟨hz.2, hz.1⟩) (DoubleAlong.isClosedEmbedding_inl A hA).isClosed_range
  have hLU : L ∪ (W : Set D) ⊆ U := union_subset hU hWU
  have hRV : R ∪ (W : Set D) ⊆ V := union_subset hV hWV
  have hvalues (z : D) : ∃ v : E z,
      (∀ hz : z ∈ L, v = s₁ ⟨z, hU hz⟩) ∧ (∀ hz : z ∈ R, v = s₂ ⟨z, hV hz⟩) := by
    rcases hc z with hl | hr
    · exact ⟨s₁ ⟨z, hU hl⟩, fun _ ↦ rfl, fun hr ↦ hEq z (hi ⟨hl, hr⟩)⟩
    · exact ⟨s₂ ⟨z, hV hr⟩, fun hl ↦ (hEq z (hi ⟨hl, hr⟩)).symm, fun _ ↦ rfl⟩
  choose g hg₁ hg₂ using hvalues
  have hgL (z) (hz : z ∈ L ∪ (W : Set D)) : g z = s₁ ⟨z, hLU hz⟩ := by
    rcases hz with hl | hw
    · exact hg₁ z hl
    · exact (hc z).elim (hg₁ z) (fun hr ↦ (hg₂ z hr).trans (hEq z hw).symm)
  have hgR (z) (hz : z ∈ R ∪ (W : Set D)) : g z = s₂ ⟨z, hRV hz⟩ := by
    rcases hz with hr | hw
    · exact hg₂ z hr
    · exact (hc z).elim (fun hl ↦ (hg₁ z hl).trans (hEq z hw)) (hg₂ z)
  have hg : ContMDiff ID ((ID).prod 𝓘(ℝ, F)) n (T% g) := fun z ↦
    (hc z).elim
      (fun hz ↦ contMDiffAt_of_open_section_eq hoL hLU s₁ hgL (Or.inl hz))
      (fun hz ↦ contMDiffAt_of_open_section_eq hoR hRV s₂ hgR (Or.inl hz))
  refine ⟨⟨g, hg⟩, ⟨fun x ↦ hgL _ (Or.inl (mem_range_self x)),
    fun x ↦ hgR _ (Or.inl (mem_range_self x)), fun z hz ↦ hgL z (Or.inr hz)⟩, ?_⟩
  rintro t ⟨htL, htR, -⟩
  ext z
  rcases hc z with ⟨x, rfl⟩ | ⟨x, rfl⟩
  · exact (htL x).trans (hgL _ (Or.inl (mem_range_self x))).symm
  · exact (htR x).trans (hgR _ (Or.inl (mem_range_self x))).symm

end TauCeti.SchottkyDouble

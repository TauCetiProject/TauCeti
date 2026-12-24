/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.LieAlgebroid.Hom
public import TauCeti.Geometry.Manifold.VectorBundle.Subbundle.Section

/-!
# Lie subalgebroids

A Lie subalgebroid of a Lie algebroid `A` on a smooth vector bundle `V → M` is a smooth subbundle
`W ⊆ V` over the same base whose smooth sections are closed under the bracket of `A`
(`TauCeti.LieAlgebroid.IsSubalgebroid`). The subbundle is spanned near every point by a smooth
local frame of a fixed finite size (`TauCeti.HasLocalContMDiffSubbundleFrames`), which makes `W` a
smooth vector bundle in its own right, and the bracket of two smooth sections of `V` with values
in `W` again takes values in `W`.

A subalgebroid inherits a Lie algebroid structure
(`TauCeti.LieAlgebroid.IsSubalgebroid.toLieAlgebroid`): its anchor is the restriction of the
anchor of `A`, and its bracket is the bracket of `A` on sections with values in `W`. The
inclusion `W → V` is then a morphism of Lie algebroids over the identity
(`TauCeti.LieAlgebroid.IsSubalgebroid.inclusion`), and the inherited structure is the only Lie
algebroid structure on `W` with this property
(`TauCeti.LieAlgebroid.IsSubalgebroid.eq_toLieAlgebroid_of_toBundleMap_eq`). Conversely, a smooth
subbundle is a subalgebroid as soon as some Lie algebroid structure on it makes the inclusion a
morphism (`TauCeti.LieAlgebroid.isSubalgebroid_iff_exists_hom`).

Involutive distributions are the subalgebroids of the tangent algebroid
over a Hausdorff base (`TauCeti.LieAlgebroid.isSubalgebroid_tangent_iff`, in the module
`TauCeti.Geometry.Manifold.LieAlgebroid.Distribution`).

## Main definitions

* `TauCeti.LieAlgebroid.IsSubalgebroid`: a smooth subbundle closed under the bracket.
* `TauCeti.LieAlgebroid.IsSubalgebroid.toLieAlgebroid`: the inherited Lie algebroid structure.
* `TauCeti.LieAlgebroid.IsSubalgebroid.inclusion`: the inclusion, a morphism over the identity.

## Main results

* `TauCeti.LieAlgebroid.IsSubalgebroid.eq_toLieAlgebroid_of_toBundleMap_eq`: the inherited
  structure is the unique one for which the inclusion is a morphism.
* `TauCeti.LieAlgebroid.isSubalgebroid_iff_exists_hom`: a smooth subbundle is a subalgebroid
  exactly when some Lie algebroid structure on it makes the inclusion a morphism.

## References

* K. C. H. Mackenzie, *General theory of Lie groupoids and Lie algebroids*, London Math. Soc.
  Lecture Note Ser. 213, Cambridge University Press (2005), Chapter 3.
* M. Crainic and R. L. Fernandes, *Lectures on integrability of Lie brackets*, Geom. Topol.
  Monogr. 17 (2011), 1–107.
-/

public section

noncomputable section

open Bundle Manifold
open scoped ContDiff

namespace TauCeti.LieAlgebroid

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {V : M → Type*}
  [TopologicalSpace (TotalSpace F V)] [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V] [VectorBundle ℝ F V]

/-- A Lie subalgebroid of a Lie algebroid `A` on `V`: a family `W` of subspaces of the fibres of
`V` that is a smooth subbundle, spanned near every point by a smooth local frame indexed by `ι`,
and whose smooth sections are closed under the bracket: the bracket of two smooth sections of `V`
with values in `W` takes values in `W`. -/
structure IsSubalgebroid (A : LieAlgebroid I F V) (ι : Type*) (W : Π x, Submodule ℝ (V x)) :
    Prop where
  /-- `W` is a smooth subbundle of `V`, with smooth local frames indexed by `ι`. -/
  hasLocalContMDiffSubbundleFrames : HasLocalContMDiffSubbundleFrames I ∞ F ι W
  /-- The bracket of two smooth sections with values in `W` takes values in `W`. -/
  bracket_mem ⦃a b : Cₛ^∞⟮I; F, V⟯⦄ (ha : ∀ x, a x ∈ W x) (hb : ∀ x, b x ∈ W x) (x : M) :
    A.bracket a b x ∈ W x

namespace IsSubalgebroid

variable [ContMDiffVectorBundle ∞ F V I] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] {ι : Type*} [Fintype ι] {A : LieAlgebroid I F V}
  {W : Π x, Submodule ℝ (V x)} (hW : A.IsSubalgebroid ι W)

/-- The bracket of the sections of a subalgebroid: the bracket of `A` of their images in `V`. -/
private def bracketAux :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯ → Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯ → Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯ :=
  letI := subbundleTopology F (F' := ι → ℝ) W
  letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
  letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
  fun a b ↦ hW.hasLocalContMDiffSubbundleFrames.mkSection
    (A.bracket (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply a)
      (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply b))
    (hW.bracket_mem (hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_mem a)
      (hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_mem b))

private theorem clmApply_bracketAux :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    ∀ a b : Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯,
      hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply (hW.bracketAux a b) =
        A.bracket (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply a)
          (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply b) :=
  fun _ _ ↦ hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_mkSection _ _

private theorem coe_bracketAux_apply :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    ∀ (a b : Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯) (x : M),
      (hW.bracketAux a b x : V x) =
        A.bracket (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply a)
          (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply b) x :=
  fun _ _ ↦ hW.hasLocalContMDiffSubbundleFrames.coe_mkSection_apply _ _

private theorem clmApply_const_smul :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    ∀ (c : ℝ) (a : Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯),
      hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply (c • a) =
        c • hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply a := by
  intro c a
  ext x
  simp

/-- The Lie algebroid structure of a subalgebroid `W` of `A`: the anchor is the restriction of the
anchor of `A` to `W`, and the bracket of two smooth sections of `W` is their bracket in `A`. -/
def toLieAlgebroid :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    LieAlgebroid I (ι → ℝ) (fun x ↦ W x) :=
  letI := subbundleTopology F (F' := ι → ℝ) W
  letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
  letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
  { anchor := A.anchor.clmComp hW.hasLocalContMDiffSubbundleFrames.inclusionHom
    bracket := LinearMap.mk₂ ℝ hW.bracketAux
      (fun _ _ _ ↦ hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective <| by
        simp [clmApply_bracketAux])
      (fun _ _ _ ↦ hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective <| by
        simp [clmApply_bracketAux, clmApply_const_smul hW])
      (fun _ _ _ ↦ hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective <| by
        simp [clmApply_bracketAux])
      (fun _ _ _ ↦ hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective <| by
        simp [clmApply_bracketAux, clmApply_const_smul hW])
    bracket_self a := hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective <| by
      simp [clmApply_bracketAux, A.bracket_self]
    bracket_bracket a b c :=
      hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective <| by
        simp only [LinearMap.mk₂_apply, clmApply_bracketAux, ContMDiffSection.clmApply_add]
        exact A.bracket_bracket _ _ _
    bracket_smul_apply a b f x := Subtype.ext <| by
      simp [coe_bracketAux_apply] }

@[simp]
theorem toLieAlgebroid_anchor_apply (x : M) (v : W x) :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    hW.toLieAlgebroid.anchor x v = A.anchor x v := by
  simp [toLieAlgebroid]

/-- The anchor of a subalgebroid is the anchor of `A` composed with the inclusion. -/
theorem toLieAlgebroid_anchor :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    hW.toLieAlgebroid.anchor = A.anchor.clmComp hW.hasLocalContMDiffSubbundleFrames.inclusionHom :=
  (rfl)

/-- The inclusion maps the bracket of two sections of a subalgebroid to the bracket in `A` of
their images. -/
@[simp]
theorem clmApply_inclusionHom_toLieAlgebroid_bracket :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    ∀ a b : Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯,
      hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply (hW.toLieAlgebroid.bracket a b) =
        A.bracket (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply a)
          (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply b) :=
  clmApply_bracketAux hW

@[simp]
theorem coe_toLieAlgebroid_bracket_apply :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    ∀ (a b : Cₛ^∞⟮I; ι → ℝ, fun x ↦ W x⟯) (x : M),
      (hW.toLieAlgebroid.bracket a b x : V x) =
        A.bracket (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply a)
          (hW.hasLocalContMDiffSubbundleFrames.inclusionHom.clmApply b) x :=
  coe_bracketAux_apply hW

/-- The inclusion of a subalgebroid, a morphism of Lie algebroids over the identity. -/
def inclusion :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    hW.toLieAlgebroid.Hom A :=
  letI := subbundleTopology F (F' := ι → ℝ) W
  letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
  letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
  { toBundleMap := hW.hasLocalContMDiffSubbundleFrames.inclusionHom
    anchor_toBundleMap x v := by simp
    clmApply_bracket a b := hW.clmApply_inclusionHom_toLieAlgebroid_bracket a b }

@[simp]
theorem inclusion_toBundleMap :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    hW.inclusion.toBundleMap = hW.hasLocalContMDiffSubbundleFrames.inclusionHom :=
  (rfl)

/-- **Uniqueness of the inherited structure.** A Lie algebroid structure on a subalgebroid `W` of
`A` for which the inclusion `W → V` underlies a morphism to `A` is the inherited structure. -/
theorem eq_toLieAlgebroid_of_toBundleMap_eq :
    letI := subbundleTopology F (F' := ι → ℝ) W
    letI := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
    letI := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
    ∀ {B : LieAlgebroid I (ι → ℝ) (fun x ↦ W x)} (φ : B.Hom A),
      φ.toBundleMap = hW.hasLocalContMDiffSubbundleFrames.inclusionHom → B = hW.toLieAlgebroid := by
  let := subbundleTopology F (F' := ι → ℝ) W
  let := hW.hasLocalContMDiffSubbundleFrames.fiberBundle
  let := hW.hasLocalContMDiffSubbundleFrames.vectorBundle
  intro B φ hφ
  refine LieAlgebroid.ext (ContMDiffSection.ext fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_)
    (LinearMap.ext fun a ↦ LinearMap.ext fun b ↦
      hW.hasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_injective ?_)
  · rw [toLieAlgebroid_anchor_apply, ← φ.anchor_toBundleMap, hφ,
      HasLocalContMDiffSubbundleFrames.inclusionHom_apply, Submodule.subtypeL_apply]
  · rw [clmApply_inclusionHom_toLieAlgebroid_bracket, ← hφ, φ.clmApply_bracket]

end IsSubalgebroid

/-- **Subalgebroids through morphisms.** A smooth subbundle `W` of `V` is a subalgebroid of `A`
exactly when some Lie algebroid structure on `W` makes the inclusion `W → V` a morphism to `A`. -/
theorem isSubalgebroid_iff_exists_hom [ContMDiffVectorBundle ∞ F V I]
    [∀ x, IsTopologicalAddGroup (V x)] [∀ x, ContinuousSMul ℝ (V x)] {ι : Type*} [Fintype ι]
    {A : LieAlgebroid I F V} {W : Π x, Submodule ℝ (V x)}
    (hW : HasLocalContMDiffSubbundleFrames I ∞ F ι W) :
    A.IsSubalgebroid ι W ↔
      letI := subbundleTopology F (F' := ι → ℝ) W
      letI := hW.fiberBundle; letI := hW.vectorBundle
      ∃ (B : LieAlgebroid I (ι → ℝ) (fun x ↦ W x)) (φ : B.Hom A),
        φ.toBundleMap = hW.inclusionHom := by
  refine ⟨fun hA ↦ ⟨hA.toLieAlgebroid, hA.inclusion, hA.inclusion_toBundleMap⟩,
    fun ⟨B, φ, hφ⟩ ↦ ⟨hW, ?_⟩⟩
  let := subbundleTopology F (F' := ι → ℝ) W
  let := hW.fiberBundle; let := hW.vectorBundle
  intro a b ha hb x
  have h := congr($(φ.clmApply_bracket (hW.mkSection a ha) (hW.mkSection b hb)) x)
  rw [hφ, HasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_mkSection,
    HasLocalContMDiffSubbundleFrames.clmApply_inclusionHom_mkSection] at h
  exact h ▸ hW.clmApply_inclusionHom_mem _ x

end TauCeti.LieAlgebroid

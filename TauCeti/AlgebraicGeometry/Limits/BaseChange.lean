/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import TauCeti.CategoryTheory.Comma.Over
public import TauCeti.CategoryTheory.Limits.Shapes.Pullback.Cofiltered

/-!
# Base change of a cofiltered diagram of schemes

Let `D : I ⥤ Scheme` be a diagram, `i : I`, and `r : Z ⟶ Dᵢ`. The base change
`D.pullbackOver r : Over i ⥤ Scheme`, `j ↦ Dⱼ ×_{Dᵢ} Z`, has limit `S ×_{Dᵢ} Z` when `D` is
cofiltered with limit `S` (Stacks, Section 32.10 (01ZL)). This file records that affine
transition maps, quasi-compactness and quasi-separation of the members pass to the base change, so
that the descent results for such limits apply to it.

Two quasi-compact opens of a scheme `Z` over `Dᵢ` whose inverse images in `Z ×_{Dᵢ} S` agree
already have equal inverse images in `Z ×_{Dᵢ} Dⱼ` for some `Dⱼ` over `Dᵢ`
(`CategoryTheory.Limits.IsLimit.exists_pullbackFst_preimage_eq_pullbackFst_preimage`), by
Mathlib's `AlgebraicGeometry.exists_map_preimage_eq_map_preimage` for the base-changed diagram.

Inheritance of a morphism property may be reduced to the diagram base changed along its target
using `CategoryTheory.MorphismProperty.exists_pullbackMap_of_pullbackOver`. The transport is
available through this module and applies to arbitrary categories with pullbacks, without a
cofilteredness or limit assumption.
-/

public section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.Scheme

variable {I : Type*} [Category* I] (D : I ⥤ Scheme.{u}) {i : I} {Z : Scheme.{u}}
  (r : Z ⟶ D.obj i)

instance [∀ {j k : I} (f : j ⟶ k), IsAffineHom (D.map f)] {j k : Over i} (f : j ⟶ k) :
    IsAffineHom ((D.pullbackOver r).map f) := by
  have sq := Over.isPullback_pullback_map_left r ((Over.post D).map f)
  -- Identify the over-category and diagram transition maps by their pullback projections.
  rw [show ((Over.pullback r).map ((Over.post D).map f)).left = (D.pullbackOver r).map f by
    apply pullback.hom_ext <;> simp] at sq
  exact MorphismProperty.of_isPullback sq.flip (inferInstance : IsAffineHom (D.map f.left))

instance [∀ j, CompactSpace (D.obj j)] [QuasiCompact r] (j : Over i) :
    CompactSpace ((D.pullbackOver r).obj j) := by
  dsimp; infer_instance

instance [∀ j, QuasiSeparatedSpace (D.obj j)] [QuasiSeparated r] (j : Over i) :
    QuasiSeparatedSpace ((D.pullbackOver r).obj j) := by
  dsimp; exact quasiSeparatedSpace_of_quasiSeparated (pullback.fst _ _)

end TauCeti.AlgebraicGeometry.Scheme

namespace CategoryTheory.Limits.IsLimit

variable {I : Type u} [Category.{u} I] [IsCofiltered I] {D : I ⥤ Scheme.{u}}
  [∀ {i j} (f : i ⟶ j), IsAffineHom (D.map f)] {c : Cone D}

/-- Let `S = lim Dⱼ` be a cofiltered limit of schemes with affine transition maps and `Z` a
scheme over a member `Dᵢ`. If two quasi-compact opens of `Z` have the same inverse image in
`Z ×_{Dᵢ} S`, then they have the same inverse image in `Z ×_{Dᵢ} Dⱼ` for some `Dⱼ` over `Dᵢ`.
Stacks, Lemma 32.4.11 (01Z4). -/
theorem exists_pullbackFst_preimage_eq_pullbackFst_preimage (hc : IsLimit c) {i : I}
    {Z : Scheme.{u}} (q : Z ⟶ D.obj i) {U V : Z.Opens} (hU : IsCompact (U : Set Z))
    (hV : IsCompact (V : Set Z))
    (H : pullback.fst q (c.π.app i) ⁻¹ᵁ U = pullback.fst q (c.π.app i) ⁻¹ᵁ V) :
    ∃ (j : I) (t : j ⟶ i), pullback.fst q (D.map t) ⁻¹ᵁ U = pullback.fst q (D.map t) ⁻¹ᵁ V := by
  -- Pull `U` and `V` back to the member `Dᵢ ×_{Dᵢ} Z` of the base change of `D` along `q`.
  let r := pullback.snd (D.map (𝟙 i)) q
  have hr {W : Z.Opens} (hW : IsCompact (W : Set Z)) :
      IsCompact ((r ⁻¹ᵁ W : Scheme.Opens _) : Set ↑(pullback (D.map (𝟙 i)) q)) :=
    r.isCompact_preimage hW
  have hπ : (c.pullbackOver q).π.app (Over.mk (𝟙 i)) ≫ r =
      (pullbackSymmetry _ _).hom ≫ pullback.fst q (c.π.app i) := by
    simp [r]
  obtain ⟨j, t, e⟩ := exists_map_preimage_eq_map_preimage _ _ (hc.pullbackOver q)
    (i := Over.mk (𝟙 i)) (hr hU) (hr hV) (by
      simp only [← Scheme.Hom.comp_preimage, hπ]
      simp only [Scheme.Hom.comp_preimage, H])
  have ht : pullback.fst q (D.map j.hom) =
      (pullbackSymmetry _ _).hom ≫ (D.pullbackOver q).map t ≫ r := by
    simp [r]
  refine ⟨j.left, j.hom, ?_⟩
  simp only [ht, Scheme.Hom.comp_preimage, e]

end CategoryTheory.Limits.IsLimit

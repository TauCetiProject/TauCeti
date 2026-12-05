/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.IdealSheaf.VanishingIdeal
public import TauCeti.AlgebraicGeometry.Morphisms.MaximallyDominating

import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.Topology.Sober

/-!
# The maximally dominating part of a scheme over a base

For a morphism `f : X ⟶ S`, its maximally dominating part is the reduced closed subscheme
on the closure of the inverse image of the component-generic points of `S`. If `X` is
locally noetherian, its structure map is maximally dominating. Every map over `S` from a
reduced maximally dominating scheme factors uniquely through this closed subscheme.

This construction discards vertical components of ordinary fibre products, as needed for
fibre products in the alteration category. It does not impose generic finiteness: for
example, the maximally dominating part of the affine line over a field is the whole line.

## References

* F. Orgogozo, *Topologies adaptées à l'uniformisation locale*, Exposé II,
  Proposition 1.2.5, in *Travaux de Gabber*, Astérisque **363–364** (2014).
-/

public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Set

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z S : Scheme.{u}}

/-- The ideal of the reduced closure of the generic fibre of `f`. -/
noncomputable def dominantPartIdeal (f : X ⟶ S) : X.IdealSheafData :=
  IdealSheafData.vanishingIdeal (.closure (f ⁻¹' genericPoints S))

/-- The reduced closure of the generic fibre of a scheme over a base. -/
noncomputable abbrev dominantPart (f : X ⟶ S) : Scheme.{u} :=
  f.dominantPartIdeal.subscheme

/-- The inclusion of the maximally dominating part in the original scheme. -/
noncomputable def dominantPartι (f : X ⟶ S) : f.dominantPart ⟶ X :=
  f.dominantPartIdeal.subschemeι

/-- The structure morphism of the maximally dominating part. -/
noncomputable def dominantPartHom (f : X ⟶ S) : f.dominantPart ⟶ S :=
  f.dominantPartι ≫ f

/-- The structure map is the inclusion followed by the original morphism. -/
@[reassoc (attr := simp)]
lemma dominantPartι_comp (f : X ⟶ S) : f.dominantPartι ≫ f = f.dominantPartHom :=
  (rfl)

instance (f : X ⟶ S) : IsReduced f.dominantPart :=
  IdealSheafData.isReduced_subscheme_vanishingIdeal _

instance (f : X ⟶ S) : IsClosedImmersion f.dominantPartι :=
  inferInstanceAs (IsClosedImmersion f.dominantPartIdeal.subschemeι)

instance (f : X ⟶ S) [IsLocallyNoetherian X] : IsLocallyNoetherian f.dominantPart :=
  LocallyOfFiniteType.isLocallyNoetherian f.dominantPartι

instance (f : X ⟶ S) [LocallyOfFiniteType f] : LocallyOfFiniteType f.dominantPartHom := by
  rw [← dominantPartι_comp]
  infer_instance

instance (f : X ⟶ S) [QuasiCompact f] : QuasiCompact f.dominantPartHom := by
  rw [← dominantPartι_comp]
  infer_instance

/-- The maximally dominating part has precisely the closure of the generic fibre as image. -/
@[simp]
lemma range_dominantPartι (f : X ⟶ S) :
    range f.dominantPartι = closure (f ⁻¹' genericPoints S) := by
  exact f.dominantPartIdeal.range_subschemeι.trans
    (IdealSheafData.coe_support_vanishingIdeal _)

/-- The generic fibre is dense in the maximally dominating part. -/
lemma dense_preimage_genericPoints_dominantPartHom (f : X ⟶ S) :
    Dense (f.dominantPartHom ⁻¹' genericPoints S) := by
  have himage : f.dominantPartι '' (f.dominantPartHom ⁻¹' genericPoints S) =
      f ⁻¹' genericPoints S := by
    rw [← dominantPartι_comp, comp_base, TopCat.coe_comp, preimage_comp,
      image_preimage_eq_of_subset]
    rw [range_dominantPartι]
    exact subset_closure
  rw [dense_iff_closure_eq,
    f.dominantPartι.isClosedEmbedding.isEmbedding.closure_eq_preimage_closure_image, himage,
    ← range_dominantPartι, preimage_range]

/-- Over a locally noetherian source, the reduced closure of the generic fibre is maximally
dominating. No generic finiteness hypothesis is needed. -/
lemma isMaximallyDominating_dominantPartHom (f : X ⟶ S) [IsLocallyNoetherian X] :
    f.dominantPartHom.IsMaximallyDominating := by
  have hinterior : ∀ C ∈ irreducibleComponents f.dominantPart, (interior C).Nonempty :=
    fun _ hC ↦ TauCeti.AlgebraicGeometry.nonempty_interior_of_mem_irreducibleComponents hC
  apply (isMaximallyDominating_iff _).mpr
  exact (f.dense_preimage_genericPoints_dominantPartHom.genericPoints_subset_of_nonempty_interior
    (fun _ hx ↦ hinterior _ hx)
    (TauCeti.stableUnderGeneralization_genericPoints.preimage
      f.dominantPartHom.continuous))

/-- A map over `S` from a maximally dominating scheme has image in the closure of the generic
fibre. This topological containment does not require the source to be reduced. -/
lemma range_subset_closure_preimage_genericPoints (f : X ⟶ S) (g : Y ⟶ X)
    (hg : (g ≫ f).IsMaximallyDominating) :
    range g ⊆ closure (f ⁻¹' genericPoints S) := by
  have hgen : g '' genericPoints Y ⊆ f ⁻¹' genericPoints S := by
    rintro _ ⟨y, hy, rfl⟩
    exact (isMaximallyDominating_iff _).mp hg y hy
  calc
    range g = g '' closure (genericPoints Y) := by rw [genericPoints.closure, image_univ]
    _ ⊆ closure (g '' genericPoints Y) := image_closure_subset_closure_image g.continuous
    _ ⊆ closure (f ⁻¹' genericPoints S) := closure_mono hgen

/-- The unique lift to the maximally dominating part of a map from a reduced scheme whose
composite with the structure map is maximally dominating. -/
noncomputable def liftDominantPart (f : X ⟶ S) (g : Y ⟶ X) [IsReduced Y]
    (hg : (g ≫ f).IsMaximallyDominating) : Y ⟶ f.dominantPart :=
  IsClosedImmersion.lift f.dominantPartι g
    ((IdealSheafData.ker_subschemeι f.dominantPartIdeal).le.trans
      (IdealSheafData.vanishingIdeal_le_ker_of_range_subset g
        (Z := .closure (f ⁻¹' genericPoints S))
        (f.range_subset_closure_preimage_genericPoints g hg)))

/-- The lift to the maximally dominating part factors the original map. -/
@[reassoc (attr := simp)]
lemma liftDominantPart_ι (f : X ⟶ S) (g : Y ⟶ X) [IsReduced Y]
    (hg : (g ≫ f).IsMaximallyDominating) :
    f.liftDominantPart g hg ≫ f.dominantPartι = g :=
  IsClosedImmersion.lift_fac _ _ _

/-- The lift commutes with the structure maps to the base. -/
@[reassoc (attr := simp)]
lemma liftDominantPart_hom (f : X ⟶ S) (g : Y ⟶ X) [IsReduced Y]
    (hg : (g ≫ f).IsMaximallyDominating) :
    f.liftDominantPart g hg ≫ f.dominantPartHom = g ≫ f := by
  rw [← dominantPartι_comp, ← Category.assoc, liftDominantPart_ι]

/-- Morphisms to a maximally dominating part are determined by their composite with its
closed immersion. -/
@[ext]
lemma dominantPart_hom_ext (f : X ⟶ S) {g h : Y ⟶ f.dominantPart}
    (heq : g ≫ f.dominantPartι = h ≫ f.dominantPartι) : g = h :=
  (cancel_mono f.dominantPartι).mp heq

/-- The universal property of the maximally dominating part. -/
lemma existsUnique_liftDominantPart (f : X ⟶ S) (g : Y ⟶ X) [IsReduced Y]
    (hg : (g ≫ f).IsMaximallyDominating) :
    ∃! h : Y ⟶ f.dominantPart, h ≫ f.dominantPartι = g := by
  exact ⟨f.liftDominantPart g hg, f.liftDominantPart_ι g hg,
    fun h hh ↦ f.dominantPart_hom_ext (hh.trans (f.liftDominantPart_ι g hg).symm)⟩

/-- A reduced maximally dominating scheme is already its own maximally dominating part. -/
lemma isIso_dominantPartι (f : X ⟶ S) [IsReduced X]
    (hf : f.IsMaximallyDominating) : IsIso f.dominantPartι := by
  have : Surjective f.dominantPartι := by
    constructor
    apply Set.range_eq_univ.mp
    rw [range_dominantPartι]
    exact ((dense_iff_closure_eq.mpr (genericPoints.closure (α := X))).mono
      (fun x hx ↦ (isMaximallyDominating_iff _).mp hf x hx)).closure_eq
  exact isIso_of_isClosedImmersion_of_surjective _

end AlgebraicGeometry.Scheme.Hom

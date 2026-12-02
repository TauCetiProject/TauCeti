/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
public import TauCeti.AlgebraicGeometry.AbelianVariety.Image
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension
import TauCeti.Topology.KrullDimension.Irreducible

/-!
# Isogenies and the dimension of abelian varieties

A surjective homomorphism between abelian varieties of equal dimension is an isogeny.
In particular a surjective endomorphism is an isogeny over any ground field. Conversely an
isogeny is finite, flat and surjective, so isogenous abelian varieties have the same dimension.

Surjectivity can also be read off a composite. If `f : A ⟶ B` and `g : B ⟶ C` are homomorphisms
with `f ≫ g` surjective and `B` and `C` of the same dimension, then `f` is surjective: the image of
`f` is an abelian subvariety of `B` that maps onto `C` by a surjective, hence flat, homomorphism, so
it has dimension at least that of `B`; and a closed irreducible subset of `B` of full finite
dimension is all of `B`. Consequently, when `B` and `C` have the same dimension, `f ≫ g` is an
isogeny exactly when both `f` and `g` are.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8, Proposition 8.1.
-/

public section

open CategoryTheory AlgebraicGeometry Topology

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

/-- A surjective homomorphism between abelian varieties of the same dimension is an isogeny. -/
theorem isIsogeny_of_surjective_of_dim_eq {K : Type u} [Field K] {A B : AbelianVariety K}
    (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)] (hdim : A.dim = B.dim) : IsIsogeny f := by
  let : B.toScheme.Over (Spec (.of K)) := OverClass.fromOver B.toOver
  have : LocallyOfFiniteType (B.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType B.toOver.hom)
  have : IsProper (Hom.toSchemeHom f) := isProper_toSchemeHom f
  have : Flat (Hom.toSchemeHom f) := flat_of_surjective f
  exact (isIsogeny_iff f).mpr
    ⟨(Hom.toSchemeHom f).isFinite_of_generalizingMap_of_topologicalKrullDim_le K
      (Flat.generalizingMap _) hdim.le, inferInstance⟩

variable {K : Type u} [Field K] {A B C : AbelianVariety K}

/-- **Isogenous abelian varieties have the same dimension.** -/
theorem IsIsogeny.dim_eq {f : A ⟶ B} (hf : IsIsogeny f) : A.dim = B.dim := by
  have := hf.isFinite
  have := hf.surjective
  have := hf.flat
  exact (Hom.toSchemeHom f).topologicalKrullDim_eq_of_flat_of_surjective_of_locallyQuasiFinite

/-- **Surjectivity from a composite.** If `f ≫ g` is surjective and the abelian varieties `B` and
`C` have the same dimension, then `f : A ⟶ B` is surjective. -/
theorem surjective_of_surjective_comp_of_dim_eq (f : A ⟶ B) (g : B ⟶ C)
    [Surjective (Hom.toSchemeHom (f ≫ g))] (hBC : B.dim = C.dim) :
    Surjective (Hom.toSchemeHom f) := by
  -- The composite of the inclusion of the image of `f` with `g` is surjective, hence flat.
  have : Surjective (Hom.toSchemeHom (toImage f) ≫ Hom.toSchemeHom (imageι f ≫ g)) := by
    rwa [← Hom.toSchemeHom_comp, ← Category.assoc, toImage_imageι]
  have : Surjective (Hom.toSchemeHom (imageι f ≫ g)) :=
    Surjective.of_comp (Hom.toSchemeHom (toImage f)) _
  have := flat_of_surjective (imageι f ≫ g)
  have hle : C.dim ≤ (image f).dim :=
    (Hom.toSchemeHom (imageι f ≫ g)).topologicalKrullDim_le_of_flat_of_surjective
  -- The image is a closed irreducible subset of `B` of full finite dimension, so it is all of `B`.
  have hι : IsClosedEmbedding (Hom.toSchemeHom (imageι f)) :=
    (Hom.toSchemeHom (imageι f)).isClosedEmbedding
  have hfin : (image f).dim ≠ ⊤ := ne_top_of_le_ne_top
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType B.toOver.hom)
    hι.isInducing.topologicalKrullDim_le
  have hdense : DenseRange (Hom.toSchemeHom (imageι f)) := by
    by_contra h
    exact (hι.isInducing.topologicalKrullDim_lt h hfin).not_ge (hBC.le.trans hle)
  have : Surjective (Hom.toSchemeHom (imageι f)) :=
    ⟨by rw [← Set.range_eq_univ, ← hι.isClosed_range.closure_eq]; exact hdense.closure_range⟩
  rw [← toImage_imageι f, Hom.toSchemeHom_comp]
  infer_instance

/-- **Composites of isogenies.** For homomorphisms `f : A ⟶ B` and `g : B ⟶ C` with `B` and `C`
of the same dimension, `f ≫ g` is an isogeny exactly when both `f` and `g` are. -/
theorem isIsogeny_comp_iff {f : A ⟶ B} {g : B ⟶ C} (hBC : B.dim = C.dim) :
    IsIsogeny (f ≫ g) ↔ IsIsogeny f ∧ IsIsogeny g := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.1.comp h.2⟩
  have := h.surjective
  have : Surjective (Hom.toSchemeHom g) := by
    rw [Hom.toSchemeHom_comp] at this
    exact Surjective.of_comp (Hom.toSchemeHom f) _
  have := surjective_of_surjective_comp_of_dim_eq f g hBC
  exact ⟨isIsogeny_of_surjective_of_dim_eq f (h.dim_eq.trans hBC.symm),
    isIsogeny_of_surjective_of_dim_eq g hBC⟩

end TauCeti.AlgebraicGeometry.AbelianVariety

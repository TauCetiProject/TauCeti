/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.LocallyQuasiFinite
import TauCeti.AlgebraicGeometry.Scheme.KrullDimension

/-!
# Isogenies and the dimension of abelian varieties

The source and target of an isogeny have the same dimension, and the target of a surjective
homomorphism of abelian varieties has dimension at most that of the source. Conversely, a
surjective homomorphism between abelian varieties of equal dimension is an isogeny; in particular
a surjective endomorphism is an isogeny over any ground field. A finite homomorphism is an isogeny
if the source dimension is at least the target dimension.

## References

* J. S. Milne, *Abelian Varieties* (2022), §8, Proposition 8.1.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

/-- The target of a surjective homomorphism of abelian varieties has dimension at most that of
the source. -/
theorem dim_le_of_surjective {K : Type u} [Field K] {A B : AbelianVariety K} (f : A ⟶ B)
    [Surjective (Hom.toSchemeHom f)] : B.dim ≤ A.dim := by
  have := flat_of_surjective f
  exact (Hom.toSchemeHom f).topologicalKrullDim_le_of_flat_of_surjective

/-- A surjective homomorphism between abelian varieties of the same dimension is an isogeny. -/
theorem isIsogeny_of_surjective_of_dim_eq {K : Type u} [Field K] {A B : AbelianVariety K}
    (f : A ⟶ B) [Surjective (Hom.toSchemeHom f)] (hdim : A.dim = B.dim) : IsIsogeny f := by
  let : B.toScheme.Over (Spec (.of K)) := OverClass.fromOver B.toOver
  have : LocallyOfFiniteType (B.toScheme ↘ Spec (.of K)) :=
    inferInstanceAs (LocallyOfFiniteType B.toOver.hom)
  have : Flat (Hom.toSchemeHom f) := flat_of_surjective f
  exact (isIsogeny_iff f).mpr
    ⟨(Hom.toSchemeHom f).isFinite_of_generalizingMap_of_topologicalKrullDim_le K
      (Flat.generalizingMap _) hdim.le, inferInstance⟩

/-- The source and target of an isogeny have the same dimension. -/
theorem IsIsogeny.dim_eq {K : Type u} [Field K] {A B : AbelianVariety K} {f : A ⟶ B}
    (hf : IsIsogeny f) : A.dim = B.dim := by
  have := hf.isFinite
  have := hf.surjective
  exact (Hom.toSchemeHom f).topologicalKrullDim_eq_of_isClosedMap_of_surjective
    (Hom.toSchemeHom f).isClosedMap

/-- A finite homomorphism of abelian varieties is an isogeny if the source dimension is at least
the target dimension. -/
theorem isIsogeny_of_isFinite {K : Type u} [Field K] {A B : AbelianVariety K} (f : A ⟶ B)
    [IsFinite (Hom.toSchemeHom f)] (hdim : B.dim ≤ A.dim) : IsIsogeny f := by
  have : CompactSpace B.toScheme := QuasiCompact.compactSpace_of_compactSpace B.toOver.hom
  have := (Hom.toSchemeHom f).isDominant_of_locallyQuasiFinite_of_topologicalKrullDim_le
    (topologicalKrullDim_ne_top_of_locallyOfFiniteType B.toOver.hom) hdim
  exact (isIsogeny_iff f).mpr ⟨inferInstance, surjective_of_isDominant_of_isClosed_range _
    (Hom.toSchemeHom f).isClosedMap.isClosed_range⟩

/-- A finite homomorphism of abelian varieties is surjective exactly when source and target have the
same dimension. -/
theorem surjective_iff_dim_eq_of_isFinite {K : Type u} [Field K] {A B : AbelianVariety K}
    (f : A ⟶ B) [IsFinite (Hom.toSchemeHom f)] : Surjective (Hom.toSchemeHom f) ↔ A.dim = B.dim :=
  ⟨fun _ ↦ (isIsogeny_of_isFinite f (dim_le_of_surjective f)).dim_eq,
    fun h ↦ (isIsogeny_of_isFinite f h.ge).surjective⟩

end TauCeti.AlgebraicGeometry.AbelianVariety

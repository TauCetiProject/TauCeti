/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.FaithfullyFlat
import TauCeti.AlgebraicGeometry.Morphisms.Finite.Dimension
import TauCeti.AlgebraicGeometry.Morphisms.Flat.Dimension

/-!
# Surjective homomorphisms of abelian varieties and dimension

The target of a surjective homomorphism of abelian varieties has dimension at most that of the
source, and a surjective homomorphism between abelian varieties of equal dimension is an isogeny.
In particular a surjective endomorphism is an isogeny over any ground field.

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

end TauCeti.AlgebraicGeometry.AbelianVariety

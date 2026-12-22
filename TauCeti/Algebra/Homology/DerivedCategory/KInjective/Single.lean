/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.KInjective
import TauCeti.Algebra.Homology.Homotopy

/-!
# Morphisms from an object placed in one degree into a K-injective complex

Let `L` be a K-injective cochain complex in an abelian category `C` and `X` an object of `C`.
Morphisms in the derived category from `X` placed in degree `n` to `L` are homotopy classes of
chain maps, that is, morphisms `X ⟶ Lⁿ` killed by the differential, modulo those factoring through
the differential `Lⁿ⁻¹ ⟶ Lⁿ`. Hence all of them vanish exactly when every morphism `X ⟶ Lⁿ`
killed by the differential factors through `Lⁿ⁻¹ ⟶ Lⁿ`
(`CochainComplex.IsKInjective.forall_singleFunctor_hom_eq_zero_iff`): in other words, when the
complex `Hom_C(X, L)` is exact in degree `n`.
-/

public section

open CategoryTheory Limits DerivedCategory

universe w v u

namespace CochainComplex.IsKInjective

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- For a K-injective complex `L`, every morphism in the derived category from `X` placed in degree
`n` to `L` vanishes if and only if every morphism `X ⟶ Lⁿ` killed by the differential factors
through the differential `Lⁿ⁻¹ ⟶ Lⁿ`. -/
theorem forall_singleFunctor_hom_eq_zero_iff (L : CochainComplex C ℤ) [L.IsKInjective] (X : C)
    (n : ℤ) :
    (∀ φ : (DerivedCategory.singleFunctor C n).obj X ⟶ Q.obj L, φ = 0) ↔
      ∀ f : X ⟶ L.X n, f ≫ L.d n (n + 1) = 0 → ∃ g : X ⟶ L.X (n - 1), g ≫ L.d (n - 1) n = f := by
  constructor
  · intro h f hf
    let χ : (HomologicalComplex.single C (.up ℤ) n).obj X ⟶ L :=
      HomologicalComplex.mkHomFromSingle f (by rintro _ rfl; exact hf)
    obtain ⟨g, hg⟩ := (nonempty_homotopy_zero_iff_of_single L (sub_add_cancel n 1) χ).1
      ((Q_map_eq_zero_iff χ).1 (h (Q.map χ)))
    exact ⟨g, by simpa [χ] using hg⟩
  · intro h φ
    obtain ⟨χ, rfl⟩ := Q_map_surjective _ L φ
    rw [Q_map_eq_zero_iff, nonempty_homotopy_zero_iff_of_single L (sub_add_cancel n 1)]
    exact h _ (by simp)

end CochainComplex.IsKInjective

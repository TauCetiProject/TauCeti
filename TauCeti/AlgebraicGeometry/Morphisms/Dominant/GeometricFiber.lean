/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
import TauCeti.Algebra.Field.Subfield.Basic
import TauCeti.AlgebraicGeometry.Morphisms.Alteration.GenericFiniteness
import TauCeti.AlgebraicGeometry.Scheme.Stalk.Basic
import TauCeti.FieldTheory.SeparableDegree

/-!
# Geometric points over the generic point of a generically finite morphism

Let `f : X ⟶ Y` be a dominant morphism of integral schemes whose pullback of rational functions
`f^* : K(Y) → K(X)` is integral, for instance a finite dominant morphism. A point `y` of `Y` with
values in an algebraically closed field `Ω` which is dominant, that is, supported at the generic
point, is an embedding `K(Y) → Ω`. Its lifts to `X` are supported at the generic point of `X`, the
only point over that of `Y`, so they are the extensions of this embedding to `K(X)`. Hence there are
as many of them as the separable degree `[K(X) : f^* K(Y)]_s`
(`AlgebraicGeometry.Scheme.Hom.natCard_comp_eq_finSepDegree_of_isDominant`), while the rank of a
finite flat `f` is the full degree `[K(X) : f^* K(Y)]`
(`AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap`). The two
differ by a power of the characteristic exponent of `K(X)`, the inseparable degree
(`AlgebraicGeometry.Scheme.Hom.exists_finInsepDegree_fieldRange_functionFieldMap_eq_pow`).
-/

public section

open CategoryTheory Limits TauCeti.AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

/-- **The number of geometric points over the generic point is the separable degree.** Let
`f : X ⟶ Y` be a dominant morphism of integral schemes such that `K(X)` is integral over `f^* K(Y)`,
and let `y` be a dominant point of `Y` with values in an algebraically closed field `Ω`. Then `y`
has `[K(X) : f^* K(Y)]_s` lifts to `X`. If there are infinitely many lifts then both sides are
`0`. -/
theorem Hom.natCard_comp_eq_finSepDegree_of_isDominant (f : X ⟶ Y) [IsDominant f]
    (hf : f.functionFieldMap.hom.IsIntegral) {Ω : Type u} [Field Ω] [IsAlgClosed Ω]
    (y : Spec (.of Ω) ⟶ Y) [IsDominant y] :
    Nat.card {x : Spec (.of Ω) ⟶ X // x ≫ f = y} =
      Field.finSepDegree f.functionFieldMap.hom.fieldRange X.functionField := by
  have hy : y (IsLocalRing.closedPoint Ω) = genericPoint Y := by
    rw [← y.genericPoint_eq_of_isDominant]
    exact congrArg y (Subsingleton.elim _ _)
  obtain ⟨b, hb⟩ := exists_eq_SpecMap_comp_fromSpecStalk y hy
  let := f.functionFieldMap.hom.toAlgebra
  let := b.hom.toAlgebra
  let := f.functionFieldMap.hom.rangeRestrictField.toAlgebra
  have : Algebra.IsIntegral Y.functionField X.functionField :=
    algebraMap_isIntegral_iff.mp (by rwa [RingHom.algebraMap_toAlgebra])
  -- the two algebra structures are both given by `f^*`
  have : IsScalarTower Y.functionField f.functionFieldMap.hom.fieldRange X.functionField :=
    .of_algebraMap_eq' rfl
  rw [Field.finSepDegree_eq_of_surjective (K := Y.functionField)
    f.functionFieldMap.hom.rangeRestrictField_bijective.surjective,
    Field.finSepDegree_eq_of_isAlgClosed _ _ Ω]
  -- morphisms `Spec Ω ⟶ Spec K(X)` over `Spec K(Y)` are the lifts of `y` along `f`
  let ξ : Spec (.of X.functionField) ⟶ X := X.fromSpecStalk (genericPoint X)
  have h (g : Spec (.of Ω) ⟶ Spec (.of X.functionField)) :
      g ≫ Spec.algebraMap Y.functionField X.functionField = Spec.algebraMap Y.functionField Ω ↔
        (g ≫ ξ) ≫ f = y := by
    rw [Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk, hb, ← Category.assoc,
      cancel_mono]
    simp only [Spec.algebraMap, RingHom.algebraMap_toAlgebra, CommRingCat.ofHom_hom]
  refine Nat.card_congr ((Equiv.ofBijective (Subtype.map (· ≫ ξ) fun g ↦ (h g).mp)
    ⟨Subtype.map_injective _ fun _ _ ↦ (cancel_mono ξ).mp, ?_⟩).symm.trans Spec.homEquivAlgHom)
  rintro ⟨x, hx⟩
  obtain ⟨a, ha⟩ := exists_eq_SpecMap_comp_fromSpecStalk x
    (f.eq_genericPoint_of_apply_eq_genericPoint hf
      ((Scheme.Hom.comp_apply x f _).symm.trans (hx ▸ hy)))
  exact ⟨⟨Spec.map a, (h _).mpr (ha ▸ hx)⟩, Subtype.ext ((Subtype.map_coe ..).trans ha.symm)⟩

/-- **The inseparable degree of a generically finite morphism is a power of the characteristic
exponent.** For a dominant morphism `f : X ⟶ Y` of integral schemes with `K(X)` finite over
`f^* K(Y)`, the inseparable degree `[K(X) : f^* K(Y)]_i` is a power of the characteristic exponent
`q` of `K(X)`. If `X` is a scheme over a field, `q` is also the characteristic exponent of this
field. -/
theorem Hom.exists_finInsepDegree_fieldRange_functionFieldMap_eq_pow (f : X ⟶ Y) [IsDominant f]
    (hf : f.functionFieldMap.hom.Finite) (q : ℕ) [ExpChar X.functionField q] :
    ∃ n : ℕ,
      Field.finInsepDegree f.functionFieldMap.hom.fieldRange X.functionField = q ^ n := by
  -- `f^*` is a surjection onto its image followed by the inclusion of the image
  have : Module.Finite f.functionFieldMap.hom.fieldRange X.functionField :=
    RingHom.finite_algebraMap.mp (.of_comp_finite (f := f.functionFieldMap.hom.rangeRestrictField)
      (by rwa [RingHom.algebraMap_fieldRange_comp_rangeRestrictField]))
  exact finInsepDegree_eq_pow f.functionFieldMap.hom.fieldRange X.functionField q

end AlgebraicGeometry.Scheme

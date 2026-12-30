/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableDegree
public import TauCeti.AlgebraicGeometry.Morphisms.Dominant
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
(`AlgebraicGeometry.Scheme.Hom.finrank_eq_finrank_fieldRange_functionFieldMap`).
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
  have : Algebra.IsIntegral Y.functionField X.functionField := ⟨hf⟩
  -- the two algebra structures are both given by `f^*`
  have : IsScalarTower Y.functionField f.functionFieldMap.hom.fieldRange X.functionField :=
    .of_algebraMap_eq' rfl
  rw [Field.finSepDegree_eq_of_surjective (K := Y.functionField)
    f.functionFieldMap.hom.rangeRestrictField_bijective.surjective,
    Field.finSepDegree_eq_of_isAlgClosed _ _ Ω]
  refine (Nat.card_congr (.ofBijective (fun a : X.functionField →ₐ[Y.functionField] Ω ↦
    (⟨Spec.map (CommRingCat.ofHom a.toRingHom) ≫ X.fromSpecStalk (genericPoint X), ?_⟩ :
      {x : Spec (.of Ω) ⟶ X // x ≫ f = y})) ⟨fun a a' h ↦ ?_, ?_⟩)).symm
  · have ha : f.functionFieldMap ≫ CommRingCat.ofHom a.toRingHom = b :=
      CommRingCat.hom_ext (RingHom.ext a.commutes)
    rw [Category.assoc, ← f.SpecMap_functionFieldMap_fromSpecStalk, ← Spec.map_comp_assoc]
    exact congr(Spec.map $ha ≫ _).trans hb.symm
  · have h' := Spec.map_injective ((cancel_mono _).mp congr(($h).val))
    exact AlgHom.ext fun r ↦ congr($h' r)
  · rintro ⟨x, rfl⟩
    obtain ⟨a, ha⟩ := exists_eq_SpecMap_comp_fromSpecStalk x
      (f.eq_genericPoint_of_apply_eq_genericPoint hf
        ((Scheme.Hom.comp_apply x f _).symm.trans hy))
    have hab : f.functionFieldMap ≫ a = b := by
      apply Spec.map_injective
      rw [← cancel_mono (Y.fromSpecStalk (genericPoint Y)), ← hb]
      simp [ha, f.SpecMap_functionFieldMap_fromSpecStalk]
    exact ⟨{ a.hom with commutes' r := congr($hab r) }, Subtype.ext ha.symm⟩

end AlgebraicGeometry.Scheme

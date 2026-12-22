/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.AlgebraicGeometry.Rigidity.Relative
public import TauCeti.CategoryTheory.Monoidal.Cartesian.Action
import TauCeti.CategoryTheory.Monoidal.Grp.Difference

/-!
# Actions on maps to group schemes

Let a geometrically integral monoid scheme `G` act on a proper geometrically integral scheme
`X` over a field. A morphism `f : X ⟶ A` to a separated group scheme, normalized to send a
rational point `x₀` to the identity, satisfies
`f(g • x) = f(g • x₀) * f(x)`. This is an identity on points valued in every test scheme,
including nonreduced test schemes. In particular, the orbit morphism followed by `f` is a
homomorphism, and an element fixing `x₀` preserves `f`.

Applied to the pointed Abel–Jacobi map of a smooth proper curve, the formula says that an
algebraic family of automorphisms through the identity changes the Abel–Jacobi map only by
translation. It is the rigidity input in the study of automorphism groups of curves.

Neither commutativity nor properness of the target group is needed. The geometrically integral
hypothesis on `G` applies, in particular, to the reduced identity component of an algebraic group
over an algebraically closed field.

## References

* M. Rosenlicht, *Automorphisms of function fields*, Trans. Amer. Math. Soc. 79 (1955), 1–11,
  §2, proof of the Theorem, p. 4.
* D. Mumford, *Abelian Varieties*, §4, the rigidity lemma.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj ModObj
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

universe u

variable {k : Type u} [Field k]
  {G X A : Over (Spec (.of k))} [GrpObj A]
  [IsProper X.hom] [GeometricallyIntegral X.hom] [GeometricallyIntegral G.hom]
  [IsSeparated A.hom]

section Monoid

variable [MonObj G] [ModObj G X]

/-- An algebraic action changes a pointed morphism from a proper geometrically integral scheme
to a separated group scheme only by translation by the image of the base-point orbit.
The identity holds on points valued in any test scheme. -/
theorem smul_comp_eq_mul_of_isProper (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (f : X ⟶ A) (hf : x₀ ≫ f = η[A]) {T : Over (Spec (.of k))}
    (g : T ⟶ G) (x : T ⟶ X) :
    (g • x) ≫ f = (g ≫ orbitMap G x₀ ≫ f) * (x ≫ f) := by
  -- Rigidity makes the defect independent of the point of the proper scheme.
  let d : X ⊗ G ⟶ A :=
    ((snd X G • fst X G) ≫ f) / (fst X G ≫ f)
  have key {Z : Over (Spec (.of k))} (a : Z ⟶ X) (b : Z ⟶ G) :
      lift a b ≫ d = ((b • a) ≫ f) / (a ≫ f) := by
    simp only [d, GrpObj.comp_div, ← Category.assoc, comp_smul, lift_snd, lift_fst]
  have hd := eq_snd_comp_lift_comp d x₀ η[G] η[A] (by
    rw [key]
    simp only [← Hom.one_def, _root_.one_smul, Category.id_comp, div_self'])
  have hbase : (toUnit G ≫ x₀) ≫ f = 1 := by
    rw [Category.assoc, hf, Hom.one_def]
  rw [key, hbase, div_one] at hd
  have h := congrArg (fun z ↦ lift x g ≫ z) hd
  rw [key] at h
  simp only [← Category.assoc, lift_snd, ← comp_orbitMap] at h
  exact (div_eq_iff_eq_mul).mp h

/-- The orbit of the base point, followed by a pointed map to a separated group scheme, is a
homomorphism. The source of the action is proper and geometrically integral; the acting monoid
scheme is geometrically integral. -/
theorem isMonHom_orbitMap_comp_of_isProper (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X)
    (f : X ⟶ A) (hf : x₀ ≫ f = η[A]) : IsMonHom (orbitMap G x₀ ≫ f) := by
  constructor
  · simpa [comp_orbitMap_assoc, MonObj.one_eq_one] using hf
  · rw [← lift_fst_comp_snd_comp, ← Hom.mul_def]
    rw [MonObj.mul_eq_mul, comp_orbitMap_assoc, SemigroupAction.mul_smul,
      smul_comp_eq_mul_of_isProper x₀ f hf]
    simp only [comp_orbitMap_assoc]

end Monoid

section Group

variable [GrpObj G] [ModObj G X]

/-- On a proper geometrically integral scheme, translation by a rational point of a geometrically
integral acting group changes a pointed map to a separated group by left translation in the
target. This is an equality of scheme morphisms. -/
theorem translation_hom_comp_eq_mul_of_isProper
    (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X) (f : X ⟶ A) (hf : x₀ ≫ f = η[A])
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) :
    (translation X g).hom ≫ f = (toUnit X ≫ (g • x₀) ≫ f) * f := by
  rw [← Category.id_comp (translation X g).hom, comp_translation_hom,
    smul_comp_eq_mul_of_isProper x₀ f hf]
  simp only [Category.id_comp, ← Category.assoc, comp_orbitMap, ModObj.comp_smul]

/-- An element of a geometrically integral acting group that fixes a rational point preserves
every map from the proper geometrically integral scheme to a separated group scheme. -/
theorem translation_hom_comp_eq_of_smul_eq_of_isProper
    (x₀ : 𝟙_ (Over (Spec (.of k))) ⟶ X) (f : X ⟶ A)
    (g : 𝟙_ (Over (Spec (.of k))) ⟶ G) (hg : g • x₀ = x₀) :
    (translation X g).hom ≫ f = f := by
  have h := translation_hom_comp_eq_mul_of_isProper x₀ (GrpObj.pointedTranslate x₀ f)
    (GrpObj.comp_pointedTranslate_eq_one x₀ f) g
  rw [hg, GrpObj.comp_pointedTranslate_eq_one, ← Hom.one_def, _root_.one_mul] at h
  simpa only [GrpObj.pointedTranslate_eq_div, GrpObj.comp_div,
    ← Category.assoc, comp_toUnit, div_left_inj] using h

end Group

end TauCeti.AlgebraicGeometry

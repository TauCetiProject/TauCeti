/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.CategoryTheory.ObjectProperty.FactorsThrough
public import TauCeti.CategoryTheory.Preadditive.Compact
public import TauCeti.CategoryTheory.Triangulated.LocalizingClosure
import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.LocalizingGenerator
import TauCeti.Algebra.Homology.ModuleCat.Perfect.Compact
import TauCeti.CategoryTheory.Triangulated.Compact.Factorization

/-!
# Checks for the factorization through a localizing closure

A morphism from a compact object to an object of `Q` itself factors through `Q`, as an instance
of `CategoryTheory.ObjectProperty.factorsThrough_of_prop_localizingClosure`.

The compactness of the source cannot be dropped. In the derived category of abelian groups, take
for `Q` the perfect objects, which are compact. The rational numbers `ℚ` in degree zero lie in
the localizing closure of `Q`, since the integers in degree zero already generate the whole
derived category (`TauCeti.localizingClosure_singleton_ring_eq_top`). But the identity of `ℚ`
does not factor through a perfect object: the cohomology modules of a perfect object over the
Noetherian ring `ℤ` are finitely generated, a factorization would make `ℚ` a direct summand of
such a module, and `ℚ` is not a finitely generated abelian group, because `1 / 2` is not
integral over `ℤ`. Consequently `ℚ` in degree zero is not compact in the derived category of
abelian groups.
-/

public section

open CategoryTheory Limits DerivedCategory TauCeti TauCeti.DerivedDeRham

/-- An object of `Q` receives only factorizable morphisms from compact objects. -/
example {T : Type*} [Category T] [Preadditive T] [HasZeroObject T] [HasShift T ℤ]
    [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T] (Q : ObjectProperty T)
    [Q.IsTriangulated] (hQ : ∀ X, Q X → IsCompactForCoproducts X) {E N : T}
    (hE : IsCompactForCoproducts E) (hN : Q N) (f : E ⟶ N) : Q.FactorsThrough f :=
  ObjectProperty.factorsThrough_of_prop_localizingClosure hQ hE (Q.le_localizingClosure _ hN) f

namespace TauCeti.DerivedDeRham

/-- The rational numbers in degree zero lie in the localizing closure of the perfect objects of
the derived category of abelian groups. -/
theorem prop_localizingClosure_isPerfect_single_rat :
    ObjectProperty.localizingClosure (IsPerfect ℤ)
      ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℚ)) :=
  ObjectProperty.monotone_localizingClosure
    (ObjectProperty.singleton_le_iff.2 (ModuleCat.isPerfect_single (ModuleCat.of ℤ ℤ) 0)) _
    ((localizingClosure_singleton_ring_eq_top ℤ).ge _ trivial)

/-- The identity of the rational numbers in degree zero does not factor through a perfect
object of the derived category of abelian groups. -/
theorem not_factorsThrough_isPerfect_id_single_rat :
    ¬ ObjectProperty.FactorsThrough (IsPerfect ℤ)
      (𝟙 ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℚ))) := by
  intro h
  obtain ⟨P, hP, i, p, hip⟩ := (ObjectProperty.factorsThrough_iff _ _).1 h
  let H := homologyFunctor (ModuleCat.{0} ℤ) 0
  let e := (singleFunctorCompHomologyFunctorIso (ModuleCat.{0} ℤ) 0).app (ModuleCat.of ℤ ℚ)
  have := hP.moduleFinite_homology 0
  -- In degree zero, `ℚ` is a direct summand of the finitely generated cohomology of `P`.
  have hsec : (e.inv ≫ H.map i) ≫ H.map p ≫ e.hom = 𝟙 _ := by
    simp [← H.map_comp_assoc, ← hip]
  have : Module.Finite ℤ ℚ := Module.Finite.of_surjective (H.map p ≫ e.hom).hom fun x ↦
    ⟨(e.inv ≫ H.map i).hom x, by simpa using ConcreteCategory.congr_hom hsec x⟩
  -- A finitely generated `ℤ`-algebra is integral, but `1 / 2` is not integral over `ℤ`.
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1
    (Algebra.IsIntegral.isIntegral (R := ℤ) (1 / 2 : ℚ))
  rw [eq_intCast] at hy
  have : (2 * y : ℚ) = 1 := by
    rw [hy]
    norm_num
  have : 2 * y = 1 := by exact_mod_cast this
  omega

end TauCeti.DerivedDeRham

namespace TauCeti

/-- The rational numbers in degree zero are not compact in the derived category of abelian
groups: otherwise their identity would factor through a perfect object. -/
theorem not_isCompactForCoproducts_single_rat :
    ¬ IsCompactForCoproducts ((singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℚ)) :=
  fun h ↦ not_factorsThrough_isPerfect_id_single_rat
    (ObjectProperty.factorsThrough_of_prop_localizingClosure
      (fun _ hK ↦ hK.isCompactForCoproducts) h prop_localizingClosure_isPerfect_single_rat _)

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.FGModuleCat.Abelian
public import Mathlib.RingTheory.HopkinsLevitzki
public import TauCeti.Algebra.Category.FGModuleCat.Approximation
public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Special
public import TauCeti.CategoryTheory.ObjectProperty.Approximation.Wakamatsu
import TauCeti.CategoryTheory.ObjectProperty.Approximation.Salce
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Special minimal approximations of finitely generated modules

Over a left Artinian ring, including an Artin algebra, a contravariantly finite resolving
subcategory provides a minimal right approximation of every finitely generated module. This
approximation is an epimorphism, and its kernel lies in the positive right Ext orthogonal of the
subcategory. The dual result gives a monomorphic minimal left approximation whose cokernel lies
in the positive left Ext orthogonal of a covariantly finite coresolving subcategory.

These special approximations identify each subcategory with its positive double orthogonal.
Salce's construction also gives the complementary short exact sequences. When the category
has enough injectives, every module embeds into an object of the positive right orthogonal
with cokernel in the resolving subcategory. When the category has enough projectives, every
module is a quotient of an object of the positive left orthogonal with kernel in the coresolving
subcategory. The first embedding and the second quotient map are approximations.

The statements work in any universe in which `Ext` is available. `HasExt.standard` always
supplies such a universe. For an Artin algebra, `IsArtinianRing.of_finite` supplies the left
Artinian ring hypothesis from the base ring. Matlis duality supplies enough injectives in a
module universe containing both rings. If the ring is `Small` in the module universe, the
instance `FGModuleCat.enoughProjectives` in `TauCeti.Algebra.Category.FGModuleCat.Projective`
supplies enough projectives.

## References

* M. Auslander and I. Reiten, *Applications of contravariantly finite subcategories*,
  Advances in Mathematics 86 (1991), 111–152, Sections 1 and 3.
* Henning Krause, *Homological Theory of Representations* (2021), Lemma 7.1.14 and
  Corollaries 7.1.15–7.1.16.
-/

public section

namespace FGModuleCat

open CategoryTheory CategoryTheory.Limits TauCeti

universe u v w

section ArtinianRing

variable {A : Type u} [Ring A] [IsArtinianRing A] [HasExt.{w} (FGModuleCat.{v} A)]
  (P : ObjectProperty (FGModuleCat.{v} A))

/-- A contravariantly finite resolving subcategory admits a minimal right approximation with
short exact kernel sequence and kernel in its positive right Ext orthogonal. -/
theorem exists_isRightApproximation_isRightMinimal_positiveExtRightOrthogonal [P.IsARResolving]
    (hP : P.IsContravariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X : FGModuleCat.{v} A) (f : X ⟶ M),
      P.IsRightApproximation f ∧ IsRightMinimal f ∧
        (ShortComplex.kernelSequence f).ShortExact ∧
        P.positiveExtRightOrthogonal.{w} (kernel f) := by
  obtain ⟨X, f, hf⟩ := ObjectProperty.isContravariantlyFinite_iff.mp hP M
  obtain ⟨Y, r, _, ha, hm⟩ :=
    exists_isRightApproximation_isRightMinimal hf (isFiniteLength_of_finite A X)
  exact ⟨Y, r.i ≫ f, ha, hm, ha.shortExact_kernel_and_positiveExtRightOrthogonal hm⟩

/-- A covariantly finite coresolving subcategory admits a minimal left approximation with
short exact cokernel sequence and cokernel in its positive left Ext orthogonal. -/
theorem exists_isLeftApproximation_isLeftMinimal_positiveExtLeftOrthogonal [P.IsARCoresolving]
    (hP : P.IsCovariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X : FGModuleCat.{v} A) (f : M ⟶ X),
      P.IsLeftApproximation f ∧ IsLeftMinimal f ∧
        (ShortComplex.cokernelSequence f).ShortExact ∧
        P.positiveExtLeftOrthogonal.{w} (cokernel f) := by
  obtain ⟨X, f, hf⟩ := ObjectProperty.isCovariantlyFinite_iff.mp hP M
  obtain ⟨Y, r, _, ha, hm⟩ :=
    exists_isLeftApproximation_isLeftMinimal hf (isFiniteLength_of_finite A X)
  exact ⟨Y, f ≫ r.r, ha, hm, ha.shortExact_cokernel_and_positiveExtLeftOrthogonal hm⟩

/-- Every module admits an epimorphism whose domain belongs to the contravariantly finite
resolving subcategory and whose kernel lies in the positive right Ext orthogonal. -/
theorem exists_special_epi_positiveExtRightOrthogonal [P.IsARResolving]
    (hP : P.IsContravariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X : FGModuleCat.{v} A) (f : X ⟶ M),
      P X ∧ Epi f ∧ P.positiveExtRightOrthogonal.{w} (kernel f) := by
  obtain ⟨X, f, hf, _, hS, hK⟩ :=
    exists_isRightApproximation_isRightMinimal_positiveExtRightOrthogonal P hP M
  exact ⟨X, f, hf.prop, hS.epi_g, hK⟩

/-- Every module admits a monomorphism whose codomain belongs to the covariantly finite
coresolving subcategory and whose cokernel lies in the positive left Ext orthogonal. -/
theorem exists_special_mono_positiveExtLeftOrthogonal [P.IsARCoresolving]
    (hP : P.IsCovariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X : FGModuleCat.{v} A) (f : M ⟶ X),
      P X ∧ Mono f ∧ P.positiveExtLeftOrthogonal.{w} (cokernel f) := by
  obtain ⟨X, f, hf, _, hS, hK⟩ :=
    exists_isLeftApproximation_isLeftMinimal_positiveExtLeftOrthogonal P hP M
  exact ⟨X, f, hf.prop, hS.mono_f, hK⟩

/-- A contravariantly finite resolving subcategory is the positive left orthogonal of its
positive right orthogonal. -/
theorem positiveExtLeftOrthogonal_positiveExtRightOrthogonal_eq [P.IsARResolving]
    (hP : P.IsContravariantlyFinite) :
    P.positiveExtRightOrthogonal.{w}.positiveExtLeftOrthogonal = P :=
  P.positiveExtLeftOrthogonal_positiveExtRightOrthogonal_eq_of_exists_epi
    (exists_special_epi_positiveExtRightOrthogonal P hP)

/-- A covariantly finite coresolving subcategory is the positive right orthogonal of its
positive left orthogonal. -/
theorem positiveExtRightOrthogonal_positiveExtLeftOrthogonal_eq [P.IsARCoresolving]
    (hP : P.IsCovariantlyFinite) :
    P.positiveExtLeftOrthogonal.{w}.positiveExtRightOrthogonal = P :=
  P.positiveExtRightOrthogonal_positiveExtLeftOrthogonal_eq_of_exists_mono
    (exists_special_mono_positiveExtLeftOrthogonal P hP)

/-- For a covariantly finite coresolving subcategory over a left Artinian ring whose
finite-module category has enough projectives, every module ends a short exact sequence.
Its last map is a right approximation by the positive left orthogonal, and its first term
belongs to the subcategory. -/
theorem exists_shortExact_isRightApproximation_positiveExtLeftOrthogonal
    [EnoughProjectives (FGModuleCat.{v} A)] [P.IsARCoresolving]
    (hP : P.IsCovariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X Y : FGModuleCat.{v} A) (f : Y ⟶ X) (g : X ⟶ M) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
        P.positiveExtLeftOrthogonal.{w}.IsRightApproximation g ∧ P Y := by
  obtain ⟨X, Y, f, g, w, hS, hX, hY⟩ :=
    P.positiveExtLeftOrthogonal.exists_shortExact_of_special_monos P
      (exists_special_mono_positiveExtLeftOrthogonal P hP)
      (ObjectProperty.IsARResolving.exists_epi (P := P.positiveExtLeftOrthogonal)) M
  exact ⟨X, Y, f, g, w, hS, hS.isRightApproximation hX
    (P.le_extRightOrthogonal_positiveExtLeftOrthogonal 0 Y hY), hY⟩

/-- For a contravariantly finite resolving subcategory over a left Artinian ring whose
finite-module category has enough injectives, every module starts a short exact sequence.
Its first map is a left approximation by the positive right orthogonal, and its last term
belongs to the subcategory. -/
theorem exists_shortExact_isLeftApproximation_positiveExtRightOrthogonal
    [EnoughInjectives (FGModuleCat.{v} A)] [P.IsARResolving]
    (hP : P.IsContravariantlyFinite) (M : FGModuleCat.{v} A) :
    ∃ (X Y : FGModuleCat.{v} A) (f : M ⟶ Y) (g : Y ⟶ X) (w : f ≫ g = 0),
      (ShortComplex.mk f g w).ShortExact ∧
        P.positiveExtRightOrthogonal.{w}.IsLeftApproximation f ∧ P X := by
  obtain ⟨X, Y, f, g, w, hS, hY, hX⟩ :=
    P.exists_shortExact_of_special_epis P.positiveExtRightOrthogonal
      (exists_special_epi_positiveExtRightOrthogonal P hP)
      (ObjectProperty.IsARCoresolving.exists_mono (P := P.positiveExtRightOrthogonal)) M
  exact ⟨X, Y, f, g, w, hS, hS.isLeftApproximation hY
    (P.le_extLeftOrthogonal_positiveExtRightOrthogonal 0 X hX), hX⟩

end ArtinianRing

end FGModuleCat

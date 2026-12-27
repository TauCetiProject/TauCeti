/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Plus.Acyclic
public import TauCeti.AlgebraicGeometry.Cohomology.EulerCharacteristic.Twist
public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Basic
public import TauCeti.AlgebraicGeometry.Modules.Sections
import TauCeti.Algebra.Homology.EulerCharacteristic.RightDerivedFunctor
import TauCeti.AlgebraicGeometry.Cohomology.Flasque
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.GlobalSections
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.Cohomology.QuasiSeparated
import TauCeti.AlgebraicGeometry.Modules.Derived.GlobalSections
import TauCeti.AlgebraicGeometry.Modules.FinitePresentation.Instances
import TauCeti.AlgebraicGeometry.Modules.Tensor.Product
import TauCeti.AlgebraicGeometry.Morphisms.Proper
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.RingTheory.Artinian.FiniteLength

/-!
# Euler characteristics and higher direct images

Let `f : X ⟶ Y` be a morphism of schemes over a commutative ring `R` and `M` a sheaf of modules
on `X`. If the higher direct images `R^q f_* M` vanish for large `q` and have cohomology of finite
length over `R` which vanishes in large degrees, then

`χ_R(X, M) = ∑_q (-1)^q χ_R(Y, R^q f_* M)`

(`AlgebraicGeometry.Scheme.Hom.lengthEulerChar_eq_finsum_higherDirectImage`). This is the Euler
characteristic form of the Leray spectral sequence `H^p(Y, R^q f_* M) ⇒ H^{p+q}(X, M)`. The direct
image of an injective sheaf of modules need not be injective, but it is flasque, so it is acyclic
for global sections, which is what the composite of right derived functors needs.

For proper schemes `X` and `Y` over a field `k` and a coherent `M` the finiteness conditions hold,
by the coherence of higher direct images and their uniform vanishing in large degrees. Together
with the projection formula for higher direct images this gives, for the class `c` of a line bundle
on `Y`,

`χ(X, M ⊗ f^* c) = ∑_q (-1)^q χ(Y, R^q f_* M ⊗ c)`

(`AlgebraicGeometry.Scheme.Hom.twistedEulerChar_pullback_eq_finsum_higherDirectImage`).

## Main results

* `AlgebraicGeometry.Scheme.Hom.lengthEulerChar_eq_finsum_higherDirectImage`: the formula for
  modules over a scheme over a commutative ring, under finiteness conditions.
* `AlgebraicGeometry.Scheme.Hom.lengthEulerChar_eq_finsum_higherDirectImage_of_isProper`: the
  formula for a coherent module, for proper schemes over a field.
* `AlgebraicGeometry.Scheme.Hom.twistedEulerChar_pullback_eq_finsum_higherDirectImage`: the formula
  for twists by the pullback of a line bundle.

## References

* [Stacks Project, Lemma 33.45.7 (Tag 0BET)](https://stacks.math.columbia.edu/tag/0BET), whose
  proof uses these formulas.
* [Stacks Project, Lemma 20.13.4 (Tag 01F2)](https://stacks.math.columbia.edu/tag/01F2), the
  Leray spectral sequence.
-/

public section

noncomputable section

open CategoryTheory Limits MonoidalCategory TopologicalSpace
open TauCeti TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (R : Type u) [CommRing R] (X : Scheme.{u}) [X.Over (Spec (.of R))]

/-- Global sections as modules over the base ring preserve finite limits. -/
instance preservesFiniteLimits_globalSectionsBaseFunctor :
    PreservesFiniteLimits (globalSectionsBaseFunctor R X) := by
  have : PreservesFiniteLimits
      (globalSectionsBaseFunctor R X ⋙ forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u}) :=
    -- Both functors send `M` to the abelian group `Γ(X, M)`, by definition.
    inferInstanceAs (PreservesFiniteLimits
      (sectionsFunctor (⊤ : X.Opens) ⋙ forget₂ (ModuleCat Γ(X, ⊤)) AddCommGrpCat.{u}))
  exact preservesFiniteLimits_of_reflects_of_preserves _
    (forget₂ (ModuleCat.{u} R) AddCommGrpCat.{u})

variable {X} in
/-- A sheaf of modules without cohomology in positive degrees is right acyclic for global sections,
as modules over the base ring. -/
theorem isRightAcyclic_globalSectionsBaseFunctor [HasDerivedCategory X.Modules]
    [HasDerivedCategory (ModuleCat.{u} R)] (M : X.Modules)
    [h : ∀ n, Subsingleton (Cohomology M (n + 1))] :
    (globalSectionsBaseFunctor R X).IsRightAcyclic M :=
  (Functor.isRightAcyclic_iff _ _).2 fun n ↦
    (@ModuleCat.isZero_of_subsingleton R _ (.of R (Cohomology M (n + 1))) (h n)).of_iso
      ((rightDerivedGlobalSectionsBaseFunctorIso R X (n + 1)).app M)

end AlgebraicGeometry.Scheme.Modules

namespace AlgebraicGeometry.Scheme.Hom

open Scheme.Modules

section Ring

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]

/-- **Euler characteristics and higher direct images.** Let `f : X ⟶ Y` be a morphism of schemes
over a commutative ring `R` and `M` a sheaf of modules on `X`. If `R^q f_* M` vanishes for large
`q`, and for every `q` the cohomology of `R^q f_* M` has finite length over `R` and vanishes in
large degrees, then `χ_R(X, M) = ∑_q (-1)^q χ_R(Y, R^q f_* M)`. -/
theorem lengthEulerChar_eq_finsum_higherDirectImage (M : X.Modules)
    (h : ∀ p q, IsFiniteLength R (Cohomology ((f.higherDirectImage q).obj M) p))
    (hp : ∀ q, ∃ N, ∀ p, N ≤ p → Subsingleton (Cohomology ((f.higherDirectImage q).obj M) p))
    {N : ℕ} (hq : ∀ q, N ≤ q → IsZero ((f.higherDirectImage q).obj M)) :
    lengthEulerChar R M =
      ∑ᶠ q : ℕ, (-1) ^ q * lengthEulerChar R ((f.higherDirectImage q).obj M) := by
  let := HasDerivedCategory.standard X.Modules
  let := HasDerivedCategory.standard Y.Modules
  let := HasDerivedCategory.standard (ModuleCat.{u} R)
  have e (K : Y.Modules) (p : ℕ) :
      ((globalSectionsBaseFunctor R Y).rightDerived p).obj K ≃ₗ[R] Cohomology K p :=
    ((rightDerivedGlobalSectionsBaseFunctorIso R Y p).app K).toLinearEquiv
  have e' (n : ℕ) : ((pushforward f ⋙ globalSectionsBaseFunctor R Y).rightDerived n).obj M ≃ₗ[R]
      Cohomology M n :=
    ((NatIso.rightDerived (pushforwardCompGlobalSectionsBaseIso f) n).app M ≪≫
      (rightDerivedGlobalSectionsBaseFunctorIso R X n).app M).toLinearEquiv
  have key := (pushforward f).finsum_length_rightDerived_comp (globalSectionsBaseFunctor R Y)
    (X := M)
    (fun p q ↦ (e _ p).symm.isFiniteLength (h p q))
    (fun q ↦ (hp q).imp fun N hN p hNp ↦ (ModuleCat.isZero_of_iff_subsingleton).2
      ((e _ p).toEquiv.subsingleton_congr.2 (hN p hNp))) hq
    (fun I _ ↦ isRightAcyclic_globalSectionsBaseFunctor R ((pushforward f).obj I))
  simp only [fun n ↦ (e' n).length_eq, fun K p ↦ (e K p).length_eq] at key
  simp only [lengthEulerChar_def]
  exact key

end Ring

section Field

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))]
  [Y.Over (Spec (.of k))] [IsProper (X ↘ Spec (.of k))] [IsProper (Y ↘ Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

/-- **Euler characteristics and higher direct images of coherent modules.** For a morphism
`f : X ⟶ Y` of proper schemes over a field `k` and a coherent `𝒪_X`-module `M`,
`χ(X, M) = ∑_q (-1)^q χ(Y, R^q f_* M)`. -/
theorem lengthEulerChar_eq_finsum_higherDirectImage_of_isProper (M : X.Modules)
    [M.IsFinitePresentation] :
    lengthEulerChar k M =
      ∑ᶠ q : ℕ, (-1) ^ q * lengthEulerChar k ((f.higherDirectImage q).obj M) := by
  have := f.isProper_of_isOver (Spec (.of k))
  have : IsNoetherian Y := isNoetherian_of_finiteType (Y ↘ Spec (.of k))
  have (q : ℕ) := f.isFinitePresentation_higherDirectImage_of_isProper M q
  obtain ⟨N, hN⟩ := f.exists_isZero_higherDirectImage
  obtain ⟨N', hN'⟩ := exists_subsingleton_cohomology Y
  exact f.lengthEulerChar_eq_finsum_higherDirectImage k M
    (fun p q ↦ have := finite_cohomology_of_isProper k ((f.higherDirectImage q).obj M) p
      isFiniteLength_of_finite k _)
    (fun q ↦ ⟨N', hN' _⟩) (hN M)

/-- **Twists by a pulled-back line bundle and higher direct images.** For a morphism `f : X ⟶ Y` of
proper schemes over a field `k`, a coherent `𝒪_X`-module `M` and the class `c` of a line bundle on
`Y`, `χ(X, M ⊗ f^* c) = ∑_q (-1)^q χ(Y, R^q f_* M ⊗ c)`. -/
theorem twistedEulerChar_pullback_eq_finsum_higherDirectImage (M : X.Modules)
    [M.IsFinitePresentation] (c : LineBundleClass Y) :
    twistedEulerChar k M (LineBundleClass.pullback f c) =
      ∑ᶠ q : ℕ, (-1) ^ q * twistedEulerChar k ((f.higherDirectImage q).obj M) c := by
  obtain ⟨L, rfl⟩ := LineBundleClass.mk_surjective c
  rw [LineBundleClass.pullback_mk, twistedEulerChar_mk,
    f.lengthEulerChar_eq_finsum_higherDirectImage_of_isProper k]
  refine finsum_congr fun q ↦ ?_
  rw [twistedEulerChar_mk]
  let E := (InvertibleSheaf.toFiniteLocallyFree Y).obj L
  exact congrArg _ (lengthEulerChar_congr k
    ((f.higherDirectImage q).mapIso (β_ _ _ ≪≫
        whiskerRightIso (eqToIso ((InvertibleSheaf.pullback_obj_obj f L).trans
          (FiniteLocallyFreeSheaf.pullback_obj_obj f E).symm)) M) ≪≫
      ((FiniteLocallyFreeSheaf.higherDirectImageTensorLeftIso f E q).app M).symm ≪≫ β_ _ _))

end Field

end AlgebraicGeometry.Scheme.Hom

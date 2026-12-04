/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.HigherDirectImage.ProjectionFormula
public import TauCeti.AlgebraicGeometry.Cohomology.PushforwardAcyclic.Linear
public import TauCeti.AlgebraicGeometry.LineBundle.EulerCharacteristic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Cohomology of pullbacks along morphisms with trivial direct images

Let `f : X ⟶ Y` be a morphism of schemes which induces isomorphisms on functions over every open
of `Y`, so that `𝒪_Y ≅ f_* 𝒪_X`, and whose positive higher direct images `Rⁿf_* 𝒪_X` vanish. By
the projection formula, a finite locally free sheaf `E` on `Y` is then the direct image of its
pullback, and `f^*E` has no positive higher direct images either. The Leray comparison for acyclic
direct images then identifies `Hⁿ(Y, E)` with `Hⁿ(X, f^*E)` in every degree. In particular `f`
preserves the Euler characteristics of line bundles. Blowups of regular surfaces at closed points
are the motivating examples.

## Main results

* `AlgebraicGeometry.Scheme.Hom.isIso_unitToPushforwardObjUnit_of_isIso_app`: a morphism inducing
  isomorphisms on functions over every open identifies `𝒪_Y` with `f_* 𝒪_X`.
* `AlgebraicGeometry.Scheme.Hom.nonempty_linearEquiv_cohomology_pullback`: if moreover the
  positive higher direct images of `𝒪_X` vanish, `Hⁿ(Y, E) ≃ Hⁿ(X, f^*E)` linearly over any base
  ring, for every finite locally free sheaf `E` on `Y`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerCharBelow_pullback_of_isIso_app`: such an `f`
  preserves the truncated Euler characteristics of line-bundle classes.

## References

* The Stacks Project, [Lemma 20.54.2](https://stacks.math.columbia.edu/tag/01E8), the projection
  formula.
* R. Hartshorne, *Algebraic Geometry*, III, Exercise 8.1 (acyclic direct images) and
  Exercise 8.3 (the projection formula).
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Modules/Pullback/FiniteLocallyFree.lean` and
  `QPainleve/AlgebraicGeometry/Blowup/Point/Cohomology.lean`.
-/

public section

open CategoryTheory Limits MonoidalCategory
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- A morphism inducing isomorphisms on functions over every open of its target identifies the
structure sheaf of the target with the direct image of the structure sheaf of the source. -/
theorem isIso_unitToPushforwardObjUnit_of_isIso_app (hf : ∀ U, IsIso (f.app U)) :
    IsIso (SheafOfModules.unitToPushforwardObjUnit f.toRingCatSheafHom) := by
  refine Scheme.Modules.Hom.isIso_iff_isIso_app.mpr fun U ↦ ?_
  have := hf U
  exact (ConcreteCategory.isIso_iff_bijective _).mpr
    (ConcreteCategory.bijective_of_isIso (f.app U))

/-- If `f` induces isomorphisms on functions over every open of `Y`, a finite locally free sheaf
`E` on `Y` is the direct image of its pullback: `E ≅ E ⊗ f_* 𝒪_X ≅ f_* f^* E` by the projection
formula. -/
private def pushforwardPullbackIsoOfIsIsoApp (hf : ∀ U, IsIso (f.app U))
    (E : FiniteLocallyFreeSheaf Y) :
    E.obj ≅ (pushforward f).obj ((FiniteLocallyFreeSheaf.pullback f).obj E).obj :=
  (ρ_ E.obj).symm ≪≫
    whiskerLeftIso E.obj (@asIso _ _ _ _ (SheafOfModules.unitToPushforwardObjUnit
      f.toRingCatSheafHom) (f.isIso_unitToPushforwardObjUnit_of_isIso_app hf)) ≪≫
    FiniteLocallyFreeSheaf.tensorPushforwardUnitIso f E

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- **Pullback along a morphism with trivial direct images preserves cohomology.** Let `f : X ⟶ Y`
be a morphism over a commutative ring `R` which induces isomorphisms on functions over every open
of `Y` and whose positive higher direct images of `𝒪_X` vanish. Then for every finite locally free
sheaf `E` on `Y`, `Hⁿ(Y, E)` and `Hⁿ(X, f^*E)` are isomorphic `R`-modules. -/
theorem nonempty_linearEquiv_cohomology_pullback (hf : ∀ U, IsIso (f.app U))
    (hR : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (E : FiniteLocallyFreeSheaf Y) (n : ℕ) :
    Nonempty (Cohomology E.obj n ≃ₗ[R]
      Cohomology ((FiniteLocallyFreeSheaf.pullback f).obj E).obj n) :=
  -- `Hⁿ(Y, E) ≅ Hⁿ(Y, f_* f^*E) ≅ Hⁿ(X, f^*E)`, the second step by the Leray comparison.
  ⟨(cohomologyBaseLinearEquivOfIso R (f.pushforwardPullbackIsoOfIsIsoApp hf E) n).trans
    (f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage R _
      (fun q ↦ FiniteLocallyFreeSheaf.isZero_higherDirectImage_pullback f E (q + 1) (hR q)) n)⟩

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (f : X ⟶ Y) [f.IsOver (Spec (.of k))]

/-- Pullback along a morphism over a field which induces isomorphisms on functions over every
open and has no positive higher direct images of the structure sheaf preserves the truncated
Euler characteristics of line-bundle classes. -/
theorem eulerCharBelow_pullback_of_isIso_app (hf : ∀ U, IsIso (f.app U))
    (hR : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (a : LineBundleClass Y) (n : ℕ) :
    eulerCharBelow k (pullback f a) n = eulerCharBelow k a n := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, eulerCharBelow_mk, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_def,
    Scheme.Modules.eulerCharBelow_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := (f.nonempty_linearEquiv_cohomology_pullback k hf hR
    ((InvertibleSheaf.toFiniteLocallyFree Y).obj L) i).some.finrank_eq
  rw [FiniteLocallyFreeSheaf.pullback_obj_obj] at h
  rw [InvertibleSheaf.pullback_obj_obj]
  exact congrArg (fun m : ℕ ↦ (-1 : ℤ) ^ i * (m : ℤ)) h.symm

end TauCeti.AlgebraicGeometry.LineBundleClass

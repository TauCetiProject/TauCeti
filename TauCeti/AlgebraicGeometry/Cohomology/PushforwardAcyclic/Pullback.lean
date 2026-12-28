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
public import TauCeti.AlgebraicGeometry.VectorBundle.ProjectionFormula

/-!
# Cohomology of pullbacks along morphisms with trivial direct images

Let `f : X ⟶ Y` be a morphism of schemes which induces isomorphisms on functions over every open
of `Y`, so that `𝒪_Y ≅ f_* 𝒪_X`, and whose positive higher direct images `Rⁿf_* 𝒪_X` vanish. By
the projection formula, a finite locally free sheaf `E` on `Y` is then the direct image of its
pullback, and `f^*E` has no positive higher direct images either. The Leray comparison for acyclic
direct images then identifies `Hⁿ(Y, E)` with `Hⁿ(X, f^*E)` in every degree. In particular `f`
preserves the truncated Euler characteristics `Σ_{i<n} (−1)ⁱ dim Hⁱ` of line bundles for every
`n`; these are the ordinary Euler characteristics when the cohomology is finite-dimensional and
vanishes in degrees `≥ n`. Blowups of regular surfaces at closed points are the motivating
examples.

## Main results

* `AlgebraicGeometry.Scheme.Hom.cohomologyPullbackLinearEquivOfIsIsoApp`: if `f` induces
  isomorphisms on functions over every open of `Y` and the positive higher direct images of `𝒪_X`
  vanish, `Hⁿ(Y, E) ≃ Hⁿ(X, f^*E)` linearly over any base ring, for every finite locally free
  sheaf `E` on `Y`.
* `TauCeti.AlgebraicGeometry.LineBundleClass.eulerCharBelow_pullback_of_isIso_app`: such an `f`
  preserves the truncated Euler characteristics of line-bundle classes.

## References

* The Stacks Project, [Lemma 20.54.2](https://stacks.math.columbia.edu/tag/01E8), the projection
  formula.
* R. Hartshorne, *Algebraic Geometry*, III, Exercise 8.1 (acyclic direct images) and
  Exercise 8.3 (the projection formula).
* Adapted from [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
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

variable (R : Type u) [CommRing R] [X.Over (Spec (.of R))] [Y.Over (Spec (.of R))]
  [f.IsOver (Spec (.of R))]

/-- **Pullback along a morphism with trivial direct images preserves cohomology.** Let `f : X ⟶ Y`
be a morphism over a commutative ring `R` which induces isomorphisms on functions over every open
of `Y` and whose positive higher direct images of `𝒪_X` vanish. For every finite locally free
sheaf `E` on `Y`, the projection formula and the Leray comparison give this `R`-linear equivalence
from `Hⁿ(Y, E)` to `Hⁿ(X, f^*E)`. -/
def cohomologyPullbackLinearEquivOfIsIsoApp (hf : ∀ U, IsIso (f.app U))
    (hR : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (E : FiniteLocallyFreeSheaf Y) (n : ℕ) :
    Cohomology E.obj n ≃ₗ[R] Cohomology ((FiniteLocallyFreeSheaf.pullback f).obj E).obj n :=
  -- `Hⁿ(Y, E) ≅ Hⁿ(Y, f_* f^*E) ≅ Hⁿ(X, f^*E)`, the second step by the Leray comparison.
  (cohomologyBaseLinearEquivOfIso R (f.pushforwardPullbackIsoOfIsIsoApp hf E) n).trans
    (f.cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage R _
      (fun q ↦ FiniteLocallyFreeSheaf.isZero_higherDirectImage_pullback f E (q + 1) (hR q)) n)

/-- The forward map is the cohomology map of the projection-formula isomorphism followed
by the acyclic direct-image comparison. -/
theorem cohomologyPullbackLinearEquivOfIsIsoApp_apply (hf : ∀ U, IsIso (f.app U))
    (hR : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (E : FiniteLocallyFreeSheaf Y) (n : ℕ) (z : Cohomology E.obj n) :
    f.cohomologyPullbackLinearEquivOfIsIsoApp R hf hR E n z =
      (f.cohomologyPushforwardIsoOfIsZeroHigherDirectImage
        ((FiniteLocallyFreeSheaf.pullback f).obj E).obj
        (fun q ↦ FiniteLocallyFreeSheaf.isZero_higherDirectImage_pullback f E (q + 1) (hR q)) n).hom
        (cohomologyMapBaseLinear R Y (f.pushforwardPullbackIsoOfIsIsoApp hf E).hom n z) := by
  simp only [cohomologyPullbackLinearEquivOfIsIsoApp, LinearEquiv.trans_apply,
    cohomologyBaseLinearEquivOfIso_apply,
    cohomologyPushforwardBaseLinearEquivOfIsZeroHigherDirectImage_apply]

end AlgebraicGeometry.Scheme.Hom

namespace TauCeti.AlgebraicGeometry.LineBundleClass

open _root_.AlgebraicGeometry

variable (k : Type u) [Field k] {X Y : Scheme.{u}} [X.Over (Spec (.of k))] [Y.Over (Spec (.of k))]
  (f : X ⟶ Y)

/-- If the cohomology of every finite locally free sheaf is linearly equivalent to that of
its pullback in each degree, pullback preserves the truncated Euler characteristics of
line-bundle classes. -/
theorem eulerCharBelow_pullback_of_nonempty_linearEquiv
    (h : ∀ (E : FiniteLocallyFreeSheaf Y) i,
      Nonempty (Cohomology E.obj i ≃ₗ[k]
        Cohomology ((FiniteLocallyFreeSheaf.pullback f).obj E).obj i))
    (a : LineBundleClass Y) (n : ℕ) :
    eulerCharBelow k (pullback f a) n = eulerCharBelow k a n := by
  obtain ⟨L, rfl⟩ := mk_surjective a
  rw [pullback_mk, eulerCharBelow_mk, eulerCharBelow_mk, Scheme.Modules.eulerCharBelow_def,
    Scheme.Modules.eulerCharBelow_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨e⟩ := h ((InvertibleSheaf.toFiniteLocallyFree Y).obj L) i
  rw [InvertibleSheaf.pullback_toFiniteLocallyFree_obj_obj] at e
  exact congrArg (fun m : ℕ ↦ (-1 : ℤ) ^ i * (m : ℤ)) e.finrank_eq.symm

/-- Pullback along a morphism over a field which induces isomorphisms on functions over every
open and has no positive higher direct images of the structure sheaf preserves the truncated
Euler characteristics of line-bundle classes. -/
theorem eulerCharBelow_pullback_of_isIso_app [f.IsOver (Spec (.of k))] (hf : ∀ U, IsIso (f.app U))
    (hR : ∀ q, IsZero ((f.higherDirectImage (q + 1)).obj (𝟙_ X.Modules)))
    (a : LineBundleClass Y) (n : ℕ) :
    eulerCharBelow k (pullback f a) n = eulerCharBelow k a n :=
  eulerCharBelow_pullback_of_nonempty_linearEquiv k f
    (fun E i ↦ ⟨f.cohomologyPullbackLinearEquivOfIsIsoApp k hf hR E i⟩) a n

end TauCeti.AlgebraicGeometry.LineBundleClass

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import TauCeti.Algebra.Homology.Ext.Presentation
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Cotangent.Sequence
public import TauCeti.AlgebraicGeometry.Modules.Linear

/-!
# The Kodaira–Spencer class of a morphism

Let `f : X ⟶ Y` be a morphism of schemes over `Spec R` whose cotangent map
`f^* Ω_{Y/R} ⟶ Ω_{X/R}` is a monomorphism. This holds for smooth morphisms
(`TauCeti.AlgebraicGeometry.mono_cotangentMap_of_smooth`), but also for
some ramified morphisms, such as generically étale morphisms of smooth curves over a field. The
*Kodaira–Spencer class* of `f` is the class in `Ext¹(Ω_{X/Y}, f^* Ω_{Y/R})` of the cotangent
sequence

`0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0`.

It is the obstruction to lifting vector fields along `f`. A homomorphism `v : f^* Ω_{Y/R} ⟶ 𝒪_X`
is a vector field on `Y` with coefficients in `𝒪_X`, and the contraction of the class with `v` is
an element of `Ext¹(Ω_{X/Y}, 𝒪_X)`, which vanishes if and only if `v` extends to a vector field
`Ω_{X/R} ⟶ 𝒪_X` on `X`. The statement holds for coefficients in every `𝒪_X`-module.

## Main declarations

* `TauCeti.AlgebraicGeometry.kodairaSpencerClass`: the Kodaira–Spencer class, characterized by
  `TauCeti.AlgebraicGeometry.kodairaSpencerClass_def`.
* `TauCeti.AlgebraicGeometry.kodairaSpencerMap`: the `R`-linear contraction of the class with
  homomorphisms, the Hom boundary of the cotangent sequence
  (`TauCeti.AlgebraicGeometry.kodairaSpencerMap_def`).
* `TauCeti.AlgebraicGeometry.kodairaSpencerMap_eq_zero_iff`: its kernel consists of the
  homomorphisms that extend to `Ω_{X/R}`.
* `TauCeti.AlgebraicGeometry.kodairaSpencerClass_eq_zero_iff`: the class vanishes if and only if
  the cotangent sequence splits.

## References

* N. M. Katz, *Algebraic solutions of differential equations (`p`-curvature and the Hodge
  filtration)*, Invent. Math. 18 (1972), §1.1.
* K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Definition 2.1.7.1.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Abelian

namespace TauCeti.AlgebraicGeometry

universe u

noncomputable section

variable (R : Type u) [CommRing R] {X Y : Scheme.{u}} [X.Over (Spec (.of R))]
  [Y.Over (Spec (.of R))] (f : X ⟶ Y) [f.IsOver (Spec (.of R))]
  [Mono (cotangentMap R f)]

/-- The **Kodaira–Spencer class** of a morphism `f : X ⟶ Y` over `Spec R` whose cotangent map is a
monomorphism, for instance of a smooth morphism: the extension class of the cotangent sequence
`0 ⟶ f^* Ω_{Y/R} ⟶ Ω_{X/R} ⟶ Ω_{X/Y} ⟶ 0`. -/
def kodairaSpencerClass : Ext.{u} (cokernel (cotangentMap R f))
    ((Scheme.Modules.pullback f).obj (Y.relativeDifferentials R)) 1 :=
  (shortExact_cotangentMap R f).extClass

/-- Defining formula for `kodairaSpencerClass`. -/
theorem kodairaSpencerClass_def :
    kodairaSpencerClass R f = (shortExact_cotangentMap R f).extClass :=
  (rfl)

/-- The **Kodaira–Spencer map** with coefficients in an `𝒪_X`-module `M`: the `R`-linear
contraction of the Kodaira–Spencer class with homomorphisms `f^* Ω_{Y/R} ⟶ M`. -/
def kodairaSpencerMap (M : X.Modules) :
    ((Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) ⟶ M) →ₗ[R]
      Ext.{u} (cokernel (cotangentMap R f)) M 1 :=
  TauCeti.homBoundary R (shortExact_cotangentMap R f) M

/-- Defining formula for `kodairaSpencerMap`, through which it inherits the results on
`TauCeti.homBoundary`. -/
theorem kodairaSpencerMap_def (M : X.Modules) :
    kodairaSpencerMap R f M = TauCeti.homBoundary R (shortExact_cotangentMap R f) M :=
  (rfl)

/-- The value of the Kodaira–Spencer map on `v` is the contraction of the class with `v`. -/
@[simp]
theorem kodairaSpencerMap_apply {M : X.Modules}
    (v : (Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) ⟶ M) :
    kodairaSpencerMap R f M v = (kodairaSpencerClass R f).comp (Ext.mk₀ v) (add_zero 1) :=
  TauCeti.homBoundary_apply R (shortExact_cotangentMap R f) M v

/-- **The Kodaira–Spencer class is the obstruction to lifting vector fields.** The contraction of
the class with `v : f^* Ω_{Y/R} ⟶ M` vanishes if and only if `v` extends to `Ω_{X/R}`. -/
theorem kodairaSpencerMap_eq_zero_iff {M : X.Modules}
    (v : (Scheme.Modules.pullback f).obj (Y.relativeDifferentials R) ⟶ M) :
    kodairaSpencerMap R f M v = 0 ↔ ∃ w, cotangentMap R f ≫ w = v := by
  rw [kodairaSpencerMap_apply, kodairaSpencerClass_def]
  exact (shortExact_cotangentMap R f).extClass_comp_mk₀_eq_zero_iff v

/-- The Kodaira–Spencer class vanishes if and only if the cotangent sequence splits. -/
theorem kodairaSpencerClass_eq_zero_iff :
    kodairaSpencerClass R f = 0 ↔ IsSplitMono (cotangentMap R f) :=
  (shortExact_cotangentMap R f).extClass_eq_zero_iff_isSplitMono

end

end TauCeti.AlgebraicGeometry

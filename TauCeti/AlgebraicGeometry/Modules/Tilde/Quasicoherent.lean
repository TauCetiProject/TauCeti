/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Modules.Tilde.Monoidal

/-!
# Tensor compatibility of the functor `M ↦ M~` to quasi-coherent modules

The functor `M ↦ M~` from modules over a commutative ring `R` to quasi-coherent modules on `Spec R`
is braided. Its comparison morphisms are those of `AlgebraicGeometry.tilde.functor R`, which takes
values in all modules on `Spec R`.

## Main results

* `TauCeti.AlgebraicGeometry.tildeEquivFunctorBraided`: the braided structure on the functor of
  `AlgebraicGeometry.tildeEquiv`, and `TauCeti.AlgebraicGeometry.tildeEquivFunctorBraidedOf` for
  an unbundled ring.
* `TauCeti.AlgebraicGeometry.tildeEquiv_functor_ε_hom`,
  `TauCeti.AlgebraicGeometry.tildeEquiv_functor_μ_hom` and their inverses
  `tildeEquiv_functor_η_hom`, `tildeEquiv_functor_δ_hom`: the underlying comparison morphisms.
-/

public section

noncomputable section

universe u

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace TauCeti.AlgebraicGeometry

open _root_.AlgebraicGeometry

section

variable (R : CommRingCat.{u})

-- Mathlib defines the functor of `tildeEquiv` as `ObjectProperty.lift _ (tilde.functor R) _`. The
-- instance and the four lemmas below use this, to apply the results on `ObjectProperty.lift`.
/-- The functor `M ↦ M~` from `R`-modules to quasi-coherent modules on `Spec R` is braided, with
the comparison morphisms of `tilde.functor R`. -/
@[no_expose]
instance tildeEquivFunctorBraided : (tildeEquiv (R := R)).functor.Braided :=
  ObjectProperty.braidedLift _ (tilde.functor R) _

-- In the next four lemmas `no_index` hides the category of modules from the index of `simp`. At
-- `R = .of S` it contains the carrier of `CommRingCat.of S`, which `simp` reduces to `S` before it
-- looks for a lemma.
/-- The unit comparison of `M ↦ M~` with values in quasi-coherent modules is that with values in
all modules. -/
@[simp]
theorem tildeEquiv_functor_ε_hom :
    (ε (C := no_index _) (tildeEquiv (R := R)).functor).hom = ε (tilde.functor R) :=
  ObjectProperty.lift_ε_hom (C := (Spec R).Modules) _ (tilde.functor R) _

/-- The inverse unit comparison of `M ↦ M~` with values in quasi-coherent modules is that with
values in all modules. -/
@[simp]
theorem tildeEquiv_functor_η_hom :
    (η (C := no_index _) (tildeEquiv (R := R)).functor).hom = η (tilde.functor R) :=
  ObjectProperty.lift_η_hom (C := (Spec R).Modules) _ (tilde.functor R) _

variable {R}

/-- The tensor comparison of `M ↦ M~` with values in quasi-coherent modules is that with values in
all modules. -/
@[simp]
theorem tildeEquiv_functor_μ_hom (M N : ModuleCat.{u} R) :
    (μ (C := no_index _) (tildeEquiv (R := R)).functor M N).hom = μ (tilde.functor R) M N :=
  ObjectProperty.lift_μ_hom (C := (Spec R).Modules) _ (tilde.functor R) _ M N

/-- The inverse tensor comparison of `M ↦ M~` with values in quasi-coherent modules is that with
values in all modules. -/
@[simp]
theorem tildeEquiv_functor_δ_hom (M N : ModuleCat.{u} R) :
    (δ (C := no_index _) (tildeEquiv (R := R)).functor M N).hom = δ (tilde.functor R) M N :=
  ObjectProperty.lift_δ_hom (C := (Spec R).Modules) _ (tilde.functor R) _ M N

end

/-- `tildeEquivFunctorBraided` for an unbundled ring `R`. Instance search does not find the bundled
form at `CommRingCat.of R`, since the module categories agree only after unfolding
`CommRingCat.of`. -/
instance tildeEquivFunctorBraidedOf (R : Type u) [CommRing R] :
    (tildeEquiv (R := .of R)).functor.Braided :=
  tildeEquivFunctorBraided (.of R)

end TauCeti.AlgebraicGeometry

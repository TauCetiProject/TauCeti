/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Gauge.Model
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic

/-!
# The models of equal F-symbols and R-symbols

For equal F-symbols `P` and `Q`, the functor `Model P ⥤ Model Q` keeping graded bases and matrices
is monoidal, with identities as comparisons (`TauCeti.FSymbols.Model.changeMonoidal`). If the models
are braided by R-symbols with the same matrices, this functor is braided. This is used when the two
systems are equal by a theorem and not by definition.

## Main definitions

* `TauCeti.FSymbols.Model.changeBraided`: for equal F-symbols and R-symbols with equal matrices, the
  functor keeping graded bases and matrices is braided.
-/

public section

noncomputable section

open CategoryTheory

universe v u

namespace TauCeti.FSymbols.Model

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} [CommSemiring R]
  {N : FusionRules ι}

/-- For equal F-symbols `P` and `Q`, and R-symbols for them with the same matrices, the functor
`Model P ⥤ Model Q` keeping graded bases and matrices is braided. Its monoidal structure is
`TauCeti.FSymbols.Model.changeMonoidal`. -/
@[instance_reducible]
def changeBraided {P Q : FSymbols R N} (h : P = Q) (X : RSymbols P) (Y : RSymbols Q)
    (hR : X.R = Y.R) :
    letI := X.braidedCategory
    letI := Y.braidedCategory
    (changeFunctor P.toPreFSymbols Q.toPreFSymbols).Braided :=
  letI := X.braidedCategory
  letI := Y.braidedCategory
  { changeMonoidal h with
    braided V W := by
      subst h
      obtain rfl : X = Y := RSymbols.ext hR
      rw [changeMonoidal_μ, changeMonoidal_μ]
      simp only [changeFunctor_self, Functor.id_obj, Functor.id_map, Category.id_comp,
        Category.comp_id] }

/-- The monoidal structure of `TauCeti.FSymbols.Model.changeBraided` is
`TauCeti.FSymbols.Model.changeMonoidal`. -/
@[simp]
theorem changeBraided_toMonoidal {P Q : FSymbols R N} (h : P = Q) (X : RSymbols P)
    (Y : RSymbols Q) (hR : X.R = Y.R) :
    letI := X.braidedCategory
    letI := Y.braidedCategory
    (changeBraided h X Y hR).toMonoidal = changeMonoidal h :=
  (rfl)

end TauCeti.FSymbols.Model

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.BaseChange
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic
import all TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic
import TauCeti.LinearAlgebra.Matrix.Kronecker.Basic

/-!
# Base change of the braided model of F- and R-symbols

Let `P` be F-symbols over a commutative semiring `R`, and let `f : R →+* S` be a ring homomorphism.
Base change `TauCeti.FSymbols.Model.baseChange` from the model of `P` to the model of `P.map f`
applies `f` to the matrix entries of morphisms.

Pre-R-symbols `X` for `P` give isomorphisms `V ⊗ W ≅ W ⊗ V` in the model of `P`, whose matrices are
built from the R-matrices and their inverses. Base change sends them to the isomorphisms given by
`X.map f`. This does not use the hexagons, and for pre-R-symbols the isomorphisms need not form a
braiding.

R-symbols `Q` for `P` satisfy the hexagons, so they make the model of `P` a braided category, and
`Q.map f` does so for the model of `P.map f`. For these braidings base change is a braided functor.

For a ring isomorphism `f : R ≃+* S` the functor of the equivalence
`TauCeti.FSymbols.Model.baseChangeEquivalence P f` is base change along `f.toRingHom` by definition.
So `baseChangeBraided Q f.toRingHom` is also a braided structure on the functor of this equivalence.
To get the braided structure on the inverse, import
`TauCeti.CategoryTheory.Monoidal.Braided.Adjunction`, install the structure on the functor with
`letI : (baseChangeEquivalence P f).functor.Braided := baseChangeBraided Q f.toRingHom`, and use
`(baseChangeEquivalence P f).inverseBraided` (`CategoryTheory.Equivalence.inverseBraided`).

## Main definitions

* `TauCeti.FSymbols.Model.baseChangeBraided`: for R-symbols, base change is a braided functor.

## Main results

* `TauCeti.FSymbols.Model.baseChange_map_braiding_hom` and
  `TauCeti.FSymbols.Model.baseChange_map_braiding_inv`: base change sends the forward morphism of
  the isomorphism `V ⊗ W ≅ W ⊗ V` given by pre-R-symbols `X`, and its inverse, to those given by
  `X.map f`.
-/

public section

noncomputable section

open CategoryTheory Matrix
open scoped MonoidalCategory

namespace TauCeti.FSymbols.Model

universe u v w

variable {ι : Type u} [Fintype ι] [DecidableEq ι] {R : Type v} {S : Type w} [CommSemiring R]
  [CommSemiring S] {N : FusionRules ι} {P : FSymbols R N}

section PreRSymbols

variable (X : PreRSymbols P) (f : R →+* S)

/-- Base change sends the inverse of the isomorphism `V ⊗ W ≅ W ⊗ V` given by pre-R-symbols `X` to
the inverse of the one given by `X.map f`. The bases of the objects `(baseChange P f).obj V` are
those of `V`, so both sides are morphisms between the same objects. -/
@[simp]
theorem baseChange_map_braiding_inv (V W : Model P.toPreFSymbols) :
    (baseChange P f).map (X.braiding V W).inv =
      ((X.map f).braiding ((baseChange P f).obj V) ((baseChange P f).obj W)).inv := by
  funext c
  refine Eq.trans ?_ (PreRSymbols.braiding_inv_apply (X.map f) ((baseChange P f).obj V)
    ((baseChange P f).obj W) c).symm
  -- In grade `c`, base change applies `f` to the matrix, by definition.
  refine (congrArg (fun M ↦ M.map f) (X.braiding_inv_apply V W c)).trans ?_
  rw [← submatrix_map, blockDiagonal'_map _ _ (map_zero f)]
  simp only [blockDiagonal'_map _ _ (map_zero f), map_kronecker,
    Matrix.map_one _ (map_zero f) (map_one f), transpose_map, PreRSymbols.map_R]
  -- The two sides differ only in how the bases of the images are written.
  rfl

/-- Base change sends the forward morphism of the isomorphism `V ⊗ W ≅ W ⊗ V` given by pre-R-symbols
`X` to the forward morphism of the one given by `X.map f`. -/
@[simp]
theorem baseChange_map_braiding_hom (V W : Model P.toPreFSymbols) :
    (baseChange P f).map (X.braiding V W).hom =
      ((X.map f).braiding ((baseChange P f).obj V) ((baseChange P f).obj W)).hom :=
  congrArg Iso.hom (Iso.ext_inv (baseChange_map_braiding_inv X f V W) :
    (baseChange P f).mapIso (X.braiding V W) =
      (X.map f).braiding ((baseChange P f).obj V) ((baseChange P f).obj W))

end PreRSymbols

variable (Q : RSymbols P) (f : R →+* S)

/-- **Base change of the model of F- and R-symbols is a braided functor**, for the braidings given
by R-symbols `Q` and by `Q.map f`. Its monoidal structure is
`TauCeti.FSymbols.Model.baseChangeMonoidal`. This is not an instance, because the braidings of the
models depend on the R-symbols. -/
@[instance_reducible]
def baseChangeBraided :
    letI := Q.braidedCategory
    letI := (Q.map f).braidedCategory
    (baseChange P f).Braided :=
  letI := Q.braidedCategory
  letI := (Q.map f).braidedCategory
  { baseChangeMonoidal P f with
    braided X Y := by
      have h := baseChange_map_braiding_hom Q.toPreRSymbols f X Y
      rw [← RSymbols.toPreRSymbols_map, ← RSymbols.braidedCategory_braiding,
        ← RSymbols.braidedCategory_braiding] at h
      -- The tensorator of base change is the identity.
      exact (Category.id_comp _).trans (h.trans (Category.comp_id _).symm) }

/-- The monoidal structure of `TauCeti.FSymbols.Model.baseChangeBraided` is the one of base
change. -/
@[simp]
theorem baseChangeBraided_toMonoidal :
    letI := Q.braidedCategory
    letI := (Q.map f).braidedCategory
    (baseChangeBraided Q f).toMonoidal = baseChangeMonoidal P f :=
  (rfl)

end TauCeti.FSymbols.Model

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.BaseChange
public import TauCeti.CategoryTheory.Monoidal.FSymbols.Model.Braiding.Basic

/-!
# Base change of the braided model of F- and R-symbols

Let `P` be F-symbols with R-symbols `Q` over a commutative semiring `R`, and let `f : R →+* S` be a
ring homomorphism. Base change `TauCeti.FSymbols.Model.baseChange` from the model of `P` to the
model of `P.map f` applies `f` to the matrix entries of morphisms. Each entry of the braiding given
by `Q` is zero or an entry of an inverse R-matrix, so base change sends it to the braiding given by
`Q.map f`. This holds for pre-R-symbols, without the hexagons. Hence base change is a braided
functor, and a ring isomorphism gives a braided equivalence of models. Over commutative rings it is
semilinear along `f` (`TauCeti.FSymbols.Model.baseChange_map_smul`).

## Main definitions

* `TauCeti.FSymbols.Model.baseChangeBraided`: base change is a braided functor.
* `TauCeti.FSymbols.Model.baseChangeEquivalenceBraided`: the equivalence of a ring isomorphism is
  braided. Its inverse is then braided by `CategoryTheory.Equivalence.inverseBraided`.

## Main results

* `TauCeti.FSymbols.Model.baseChange_map_braiding_hom` and
  `TauCeti.FSymbols.Model.baseChange_map_braiding_inv`: base change sends the isomorphism
  `V ⊗ W ≅ W ⊗ V` given by pre-R-symbols to the one given by their base change.
-/

public section

noncomputable section

open CategoryTheory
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
  ext ⟨b, a, w, v, j⟩ ⟨a', b', v', w', i⟩
  -- Base change applies `f` to the matrix entries, by definition.
  change f ((X.braiding V W).inv c ⟨b, a, w, v, j⟩ ⟨a', b', v', w', i⟩) = _
  by_cases h : a = a' ∧ b = b'
  · obtain ⟨rfl, rfl⟩ := h
    refine (congrArg f (X.braiding_inv_entry V W v v' w w' j i)).trans (Eq.trans ?_
      ((X.map f).braiding_inv_entry ((baseChange P f).obj V)
        ((baseChange P f).obj W) v v' w w' j i).symm)
    by_cases hvw : v = v' ∧ w = w'
    · refine (congrArg f (ite_eq_left hvw)).trans (Eq.trans ?_ (ite_eq_left hvw).symm)
      rw [PreRSymbols.map_R, Matrix.map_apply]
    · exact (congrArg f (ite_eq_right hvw)).trans ((map_zero f).trans (ite_eq_right hvw).symm)
  · have h := not_and_or.mp h
    exact (congrArg f (X.braiding_inv_entry_of_grade_ne V W v v' w w' j i h)).trans
      ((map_zero f).trans ((X.map f).braiding_inv_entry_of_grade_ne
        ((baseChange P f).obj V) ((baseChange P f).obj W) v v' w w' j i h).symm)

/-- Base change sends the isomorphism `V ⊗ W ≅ W ⊗ V` given by pre-R-symbols `X` to the one given by
`X.map f`. -/
@[simp]
theorem baseChange_map_braiding_hom (V W : Model P.toPreFSymbols) :
    (baseChange P f).map (X.braiding V W).hom =
      ((X.map f).braiding ((baseChange P f).obj V) ((baseChange P f).obj W)).hom :=
  congrArg Iso.hom (Iso.ext_inv (baseChange_map_braiding_inv X f V W) :
    (baseChange P f).mapIso (X.braiding V W) =
      (X.map f).braiding ((baseChange P f).obj V) ((baseChange P f).obj W))

end PreRSymbols

variable (Q : RSymbols P)

section RingHom

variable (f : R →+* S)

/-- **Base change of the model of F- and R-symbols is a braided functor.** Its monoidal structure is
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

end RingHom

variable (f : R ≃+* S)

/-- **A ring isomorphism gives a braided equivalence of models.** The functor of
`TauCeti.FSymbols.Model.baseChangeEquivalence` is base change, so it is braided. -/
@[instance_reducible]
def baseChangeEquivalenceBraided :
    letI := Q.braidedCategory
    letI := (Q.map f.toRingHom).braidedCategory
    (baseChangeEquivalence P f).functor.Braided :=
  baseChangeBraided Q f.toRingHom

/-- The monoidal structure of `TauCeti.FSymbols.Model.baseChangeEquivalenceBraided` is the one of
base change. -/
@[simp]
theorem baseChangeEquivalenceBraided_toMonoidal :
    letI := Q.braidedCategory
    letI := (Q.map f.toRingHom).braidedCategory
    (baseChangeEquivalenceBraided Q f).toMonoidal = baseChangeEquivalenceMonoidal P f :=
  (rfl)

end TauCeti.FSymbols.Model

end

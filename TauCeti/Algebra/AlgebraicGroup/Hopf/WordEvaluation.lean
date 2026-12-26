/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Basic
public import TauCeti.Algebra.AlgebraicGroup.FunctorOfPoints
public import TauCeti.RingTheory.PiTensorProduct.Equiv
public import TauCeti.RingTheory.PiTensorProduct.Map

/-!
# Evaluation of words on powers of an affine group

Let `B` be a commutative Hopf algebra over `R`, so that `B` represents an affine group `H`.
A word in the free group on `I` evaluates on a tuple of points of `H` indexed by `I`. The
universal tuple lives on the tensor power `⨂[R] _ : I, B`: its `i`-th point is the inclusion of
`B` in the `i`-th factor. For finite `I`, the algebra maps from this tensor power to `A` are the
`I`-indexed families of `A`-points of `H`. Evaluating a family of words `w : J → FreeGroup I`
on the universal tuple gives one `⨂[R] _ : I, B`-point of `H` for each `j : J`, hence an
algebra map `⨂[R] _ : J, B → ⨂[R] _ : I, B`. On points it sends a tuple `(g_i)` to the tuple
of values `(w_j (g))`. In general it is not a map of Hopf algebras.

## Main definitions

* `TauCeti.HopfAlgebra.universalWordPoint`: the evaluation of a word on the universal tuple of
  points, as a group homomorphism.
* `TauCeti.HopfAlgebra.wordEvalAlgHom`: the algebra map induced by a finite family of words.

## Main results

* `TauCeti.HopfAlgebra.wordEvalAlgHom_tprod`: the value of `wordEvalAlgHom` on a pure tensor.
* `TauCeti.HopfAlgebra.wordEvalAlgHom_comp_singleAlgHom`: the restriction of `wordEvalAlgHom`
  to the `j`-th factor is the evaluation of the `j`-th word.
* `TauCeti.HopfAlgebra.comp_wordEvalAlgHom_comp_singleAlgHom`: after an algebra map `g` out
  of the tensor power, the `j`-th factor of the result is the `j`-th word evaluated on the
  tuple of points given by `g`.
* `TauCeti.HopfAlgebra.universalWordPoint_lift`: evaluation of a substituted word.
* `TauCeti.HopfAlgebra.wordEvalAlgHom_of_eq_id`: the family of generators gives the identity.
* `TauCeti.HopfAlgebra.wordEvalAlgHom_comp_wordEvalAlgHom`: composition of word maps is the word
  map of the substituted words.
* `TauCeti.HopfAlgebra.wordEvalAlgHom_of_isEmpty`: the empty family gives the unit map.

## References

L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
arXiv:2102.13459 (2021), Section VIII.3.
-/

public section

open scoped TensorProduct
open PiTensorProduct WithConv

namespace TauCeti

namespace HopfAlgebra

variable (R B : Type*) [CommSemiring R] [CommSemiring B] [_root_.HopfAlgebra R B]
  {I J K : Type*} [DecidableEq I]

/-- The evaluation of a word of the free group on `I` on the universal tuple of points of the
affine group represented by `B`. The `i`-th point of the universal tuple is the inclusion of
`B` in the `i`-th factor of `⨂[R] _ : I, B`. -/
noncomputable def universalWordPoint :
    FreeGroup I →* WithConv (B →ₐ[R] (⨂[R] _i : I, B)) :=
  FreeGroup.lift fun i ↦ toConv (singleAlgHom (R := R) (A := fun _ : I ↦ B) i)

variable {R B}

/-- The universal word point of a generator is the inclusion of the corresponding factor. -/
@[simp]
theorem universalWordPoint_of (i : I) :
    universalWordPoint R B (FreeGroup.of i) =
      toConv (singleAlgHom (R := R) (A := fun _ : I ↦ B) i) :=
  FreeGroup.lift_apply_of

/-- Evaluating a substituted word on the universal tuple is evaluating the original word on the
tuple of the evaluated substituents. -/
@[simp]
theorem universalWordPoint_lift (w : J → FreeGroup I) (x : FreeGroup J) :
    universalWordPoint R B (FreeGroup.lift w x) =
      FreeGroup.lift (fun j ↦ universalWordPoint R B (w j)) x := by
  exact FreeGroup.lift_unique ((universalWordPoint R B).comp (FreeGroup.lift w)) fun j ↦ by
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of]

/-- Change of the value algebra along `g` sends the evaluation of a word on the universal tuple
to the evaluation of the word on the tuple of points given by `g`. -/
@[simp↓]
theorem mapValue_universalWordPoint {A : Type*} [CommSemiring A] [Algebra R A]
    (g : (⨂[R] _i : I, B) →ₐ[R] A) (x : FreeGroup I) :
    AlgHom.mapValue (H := B) g (universalWordPoint R B x) =
      FreeGroup.lift
        (fun i ↦ toConv (g.comp (singleAlgHom (R := R) (A := fun _ : I ↦ B) i))) x := by
  exact FreeGroup.lift_unique ((AlgHom.mapValue (H := B) g).comp (universalWordPoint R B))
    fun i ↦ by
      rw [MonoidHom.comp_apply, universalWordPoint_of, AlgHom.mapValue_apply,
        WithConv.ofConv_toConv]

/-- The universal word point after scalar extension is the universal word point for the
base-changed coordinate Hopf algebra. -/
theorem baseChangePointsMulEquiv_mapValue_universalWordPoint
    (S : Type*) [CommSemiring S] [Algebra R S] [Fintype I] (w : FreeGroup I) :
    AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := B)
      (AlgHom.mapValue
        (((baseChangeAlgEquiv (R := R) S (fun _ : I ↦ B)).toAlgHom.restrictScalars R).comp
          Algebra.TensorProduct.includeRight) (universalWordPoint R B w)) =
      universalWordPoint S (S ⊗[R] B) w := by
  let f := ((baseChangeAlgEquiv (R := R) S (fun _ : I ↦ B)).toAlgHom.restrictScalars R).comp
    Algebra.TensorProduct.includeRight
  have h : (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := B)).toMonoidHom.comp
      ((AlgHom.mapValue (H := B) f).comp (universalWordPoint R B)) =
        universalWordPoint S (S ⊗[R] B) := by
    apply FreeGroup.ext_hom
    intro i
    apply (AlgHom.baseChangePointsMulEquiv (k := R) (K := S) (A := B)).symm.injective
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply,
      universalWordPoint_of]
    apply ofConv_injective
    ext b
    simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, f,
      AlgHom.restrictScalars_apply, Algebra.TensorProduct.includeRight_apply,
      AlgEquiv.coe_toAlgHom, baseChangeAlgEquiv_one_tmul_singleAlgHom,
      AlgHom.baseChangePointsMulEquiv_symm_apply]
  exact DFunLike.congr_fun h w

variable (R B) in
/-- The algebra map `⨂[R] _ : J, B → ⨂[R] _ : I, B` induced by a finite family of words `w` in
the free group on `I`. Its `j`-th component is the evaluation of `w j` on the universal tuple of
points. -/
noncomputable def wordEvalAlgHom [Fintype J] (w : J → FreeGroup I) :
    (⨂[R] _j : J, B) →ₐ[R] (⨂[R] _i : I, B) :=
  productMap fun j ↦ (universalWordPoint R B (w j)).ofConv

/-- The value of `wordEvalAlgHom` on a pure tensor is the product of the values of the words on the
factors. -/
@[simp]
theorem wordEvalAlgHom_tprod [Fintype J] (w : J → FreeGroup I) (b : J → B) :
    wordEvalAlgHom R B w (tprod R b) = ∏ j, (universalWordPoint R B (w j)).ofConv (b j) :=
  productMap_tprod _ _

section Eval

variable [DecidableEq J] [Fintype J]

/-- The restriction of `wordEvalAlgHom` to the `j`-th factor is the evaluation of the `j`-th
word on the universal tuple. -/
@[simp]
theorem wordEvalAlgHom_comp_singleAlgHom (w : J → FreeGroup I) (j : J) :
    (wordEvalAlgHom R B w).comp (singleAlgHom (R := R) (A := fun _ : J ↦ B) j) =
      (universalWordPoint R B (w j)).ofConv :=
  productMap_comp_singleAlgHom _ j

/-- The value of `wordEvalAlgHom` on the `j`-th factor is the evaluation of the `j`-th word on
the universal tuple. -/
@[simp↓]
theorem wordEvalAlgHom_apply_singleAlgHom (w : J → FreeGroup I) (j : J) (b : B) :
    wordEvalAlgHom R B w (singleAlgHom (R := R) (A := fun _ : J ↦ B) j b) =
      (universalWordPoint R B (w j)).ofConv b := by
  rw [← AlgHom.comp_apply, wordEvalAlgHom_comp_singleAlgHom]

/-- For an algebra map `g` out of the tensor power `⨂[R] _ : I, B`, the `j`-th factor of
`g ∘ wordEvalAlgHom w` is the `j`-th word evaluated on the tuple of points
`i ↦ g ∘ singleAlgHom i`. So `wordEvalAlgHom w` sends a tuple of points to the tuple of the
values of the words. -/
theorem comp_wordEvalAlgHom_comp_singleAlgHom {A : Type*} [CommSemiring A] [Algebra R A]
    (g : (⨂[R] _i : I, B) →ₐ[R] A) (w : J → FreeGroup I) (j : J) :
    (g.comp (wordEvalAlgHom R B w)).comp (singleAlgHom (R := R) (A := fun _ : J ↦ B) j) =
      (FreeGroup.lift
        (fun i ↦ toConv (g.comp (singleAlgHom (R := R) (A := fun _ : I ↦ B) i)))
        (w j)).ofConv := by
  have h := mapValue_universalWordPoint g (w j)
  rw [AlgHom.mapValue_apply] at h
  rw [AlgHom.comp_assoc, wordEvalAlgHom_comp_singleAlgHom, ← h, WithConv.ofConv_toConv]

/-- The family of generators gives the identity algebra map. -/
@[simp]
theorem wordEvalAlgHom_of_eq_id :
    wordEvalAlgHom R B (FreeGroup.of (α := J)) = AlgHom.id R (⨂[R] _j : J, B) :=
  algHom_ext fun i ↦ by
    rw [wordEvalAlgHom_comp_singleAlgHom, universalWordPoint_of, WithConv.ofConv_toConv,
      AlgHom.id_comp]

/-- Composition of word maps is the word map of the substituted words: the words `v k` in the
free group on `J` are rewritten by substituting `w j` for each letter `j`. The decidable equality
of `J` is necessary to form `wordEvalAlgHom R B v`, because the words `v k` have their letters
in `J`. -/
theorem wordEvalAlgHom_comp_wordEvalAlgHom [Fintype K] (v : K → FreeGroup J)
    (w : J → FreeGroup I) :
    (wordEvalAlgHom R B w).comp (wordEvalAlgHom R B v) =
      wordEvalAlgHom R B (fun k ↦ FreeGroup.lift w (v k)) := by
  classical
  exact algHom_ext fun k ↦ by
    have h : (fun j ↦ toConv ((wordEvalAlgHom R B w).comp
        (singleAlgHom (R := R) (A := fun _ : J ↦ B) j))) =
        fun j ↦ universalWordPoint R B (w j) :=
      funext fun j ↦ by rw [wordEvalAlgHom_comp_singleAlgHom, WithConv.toConv_ofConv]
    rw [comp_wordEvalAlgHom_comp_singleAlgHom, wordEvalAlgHom_comp_singleAlgHom, h,
      universalWordPoint_lift]

omit [DecidableEq J] in
/-- The empty family of words gives the unit map: the composite of the identification of the
empty tensor power with `R` and the structure map of `⨂[R] _ : I, B`. -/
theorem wordEvalAlgHom_of_isEmpty [IsEmpty J] (w : J → FreeGroup I) :
    wordEvalAlgHom R B w = (Algebra.ofId R (⨂[R] _i : I, B)).comp
      (isEmptyAlgEquiv (R := R) J (fun _ : J ↦ B)).toAlgHom := by
  classical
  exact algHom_ext fun j ↦ isEmptyElim j

end Eval

end HopfAlgebra

end TauCeti

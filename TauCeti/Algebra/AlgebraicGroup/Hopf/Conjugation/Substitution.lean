/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.Conjugation.Tuple
public import TauCeti.Algebra.AlgebraicGroup.Hopf.WordEvaluation
public import TauCeti.GroupTheory.FreeGroup.Substitution.Induction
import TauCeti.GroupTheory.FreeGroup.Basic

/-!
# Substitution of words in invariant functions

Let `C` be a commutative Hopf algebra over a commutative semiring `O`. It represents an affine group
`H`. A family of words `t : κ → FreeGroup ι` gives a map `H^ι → H^κ` that commutes with simultaneous
conjugation by `H`. This file defines the pullback `O[H^κ]^H → O[H^ι]^H` of invariant functions
along this map. The reindexing of the coordinates and the multiplication of the last two coordinates
are special cases.

## Main definitions and results

* `TauCeti.HopfAlgebra.substituteInvariants`: the pullback of invariant functions along a
  substitution of words.
* `TauCeti.HopfAlgebra.tupleEval_substituteInvariants`: its value at a tuple of points.
* `TauCeti.HopfAlgebra.substituteInvariants_substituteInvariants`: its composition law.
* `TauCeti.HopfAlgebra.substituteInvariants_of_comp`,
  `TauCeti.HopfAlgebra.substituteInvariants_mulLast`: the two special cases.
-/

public section

noncomputable section

open PiTensorProduct TensorProduct WithConv

namespace TauCeti.HopfAlgebra

universe u v w

variable {O : Type u} {C : Type v} [CommSemiring O] [CommSemiring C] [HopfAlgebra O C]
variable {ι : Type w} {κ τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype τ] [DecidableEq τ] {S : Type*} [CommSemiring S] [Algebra O S]

omit [DecidableEq κ] in
/-- The word map followed by the evaluation at a tuple `x` is the evaluation at the values of the
words in `x`. -/
@[simp]
theorem tupleEval_comp_wordEvalAlgHom (x : ι → WithConv (C →ₐ[O] S)) (t : κ → FreeGroup ι) :
    (tupleEval x).comp (wordEvalAlgHom O C t) = tupleEval (FreeGroup.lift x ∘ t) := by
  classical
  exact algHom_ext fun j ↦ by
    rw [comp_wordEvalAlgHom_comp_singleAlgHom]
    simp only [tupleEval_comp_singleAlgHom, WithConv.toConv_ofConv, Function.comp_apply]

omit [DecidableEq κ] in
/-- The value of `wordEvalAlgHom O C t f` at a tuple `x` is the value of `f` at the words `t` in
`x`. -/
@[simp]
theorem tupleEval_wordEvalAlgHom (x : ι → WithConv (C →ₐ[O] S)) (t : κ → FreeGroup ι)
    (f : ⨂[O] _ : κ, C) :
    tupleEval x (wordEvalAlgHom O C t f) = tupleEval (FreeGroup.lift x ∘ t) f :=
  AlgHom.congr_fun (tupleEval_comp_wordEvalAlgHom x t) f

/-- The pullback `O[H^κ]^H → O[H^ι]^H` along the map `H^ι → H^κ` that evaluates the words `t`. -/
def substituteInvariants (t : κ → FreeGroup ι) :
    tupleInvariants O C κ →ₐ[O] tupleInvariants O C ι :=
  ((wordEvalAlgHom O C t).comp (tupleInvariants O C κ).val).codRestrict _ fun f ↦
    mem_tupleInvariants_iff.mpr fun S _ _ g x ↦ by
      have e : FreeGroup.lift (fun i ↦ g * x i * g⁻¹) ∘ t =
          fun j ↦ g * (FreeGroup.lift x ∘ t) j * g⁻¹ := funext fun j ↦ by
        simpa [Function.comp_def] using
          (FreeGroup.hom_map_lift (MulAut.conj g).toMonoidHom x (t j)).symm
      simp only [AlgHom.comp_apply, Subalgebra.val_apply, tupleEval_wordEvalAlgHom]
      rw [e, tupleEval_conj f.property]

/-- The pullback along the words `t` is the word map on the tensor powers. -/
theorem coe_substituteInvariants (t : κ → FreeGroup ι) (f : tupleInvariants O C κ) :
    (substituteInvariants t f : ⨂[O] _ : ι, C) = wordEvalAlgHom O C t f.val := by
  rw [substituteInvariants, AlgHom.coe_codRestrict, AlgHom.comp_apply, Subalgebra.val_apply]

/-- The value of the pullback of `f` along the words `t` at `x` is the value of `f` at the words `t`
in `x`. -/
@[simp]
theorem tupleEval_substituteInvariants (t : κ → FreeGroup ι) (f : tupleInvariants O C κ)
    (x : ι → WithConv (C →ₐ[O] S)) :
    tupleEval x (substituteInvariants t f : ⨂[O] _ : ι, C) =
      tupleEval (FreeGroup.lift x ∘ t) f.val := by
  rw [coe_substituteInvariants, tupleEval_wordEvalAlgHom]

/-- The substitution of generators is the reindexing of the coordinates. -/
@[simp]
theorem substituteInvariants_of_comp (ζ : κ → ι) :
    substituteInvariants (O := O) (C := C) (FreeGroup.of ∘ ζ) = reindexInvariants ζ :=
  AlgHom.ext fun f ↦ Subtype.ext <| tupleEval_univTuple_injective <| by
    rw [tupleEval_substituteInvariants, tupleEval_reindexInvariants]
    exact congrArg (tupleEval · f.val) (funext fun _ ↦ FreeGroup.lift_apply_of)

/-- The substitution of each generator for itself is the identity. -/
@[simp]
theorem substituteInvariants_of :
    substituteInvariants FreeGroup.of = AlgHom.id O (tupleInvariants O C ι) :=
  (substituteInvariants_of_comp id).trans reindexInvariants_id

/-- Two successive substitutions of words are the substitution of the composite words. -/
@[simp]
theorem substituteInvariants_substituteInvariants (s : κ → FreeGroup ι) (t : τ → FreeGroup κ)
    (f : tupleInvariants O C τ) :
    substituteInvariants s (substituteInvariants t f) =
      substituteInvariants (FreeGroup.lift s ∘ t) f :=
  Subtype.ext <| tupleEval_univTuple_injective <| by
    simp only [tupleEval_substituteInvariants, FreeGroup.lift_comp_lift_comp]

/-- The substitution of the product of the last two letters is the pullback along the
multiplication of the last two coordinates. -/
@[simp]
theorem substituteInvariants_mulLast (n : ℕ) :
    substituteInvariants (O := O) (C := C) (FreeGroup.mulLast n) = mergeInvariants :=
  AlgHom.ext fun f ↦ Subtype.ext <| tupleEval_univTuple_injective <| by
    rw [tupleEval_substituteInvariants, tupleEval_mergeInvariants, FreeGroup.lift_comp_mulLast]

/-- A reindexing followed by a substitution of words is the substitution of the reindexed words. -/
@[simp]
theorem substituteInvariants_reindexInvariants (s : κ → FreeGroup ι) (ζ : τ → κ)
    (f : tupleInvariants O C τ) :
    substituteInvariants s (reindexInvariants ζ f) = substituteInvariants (s ∘ ζ) f := by
  rw [← substituteInvariants_of_comp, substituteInvariants_substituteInvariants]
  exact congrArg (substituteInvariants · f) (funext fun _ ↦ FreeGroup.lift_apply_of)

/-- A substitution of words followed by a reindexing renames the letters of the words. -/
@[simp]
theorem reindexInvariants_substituteInvariants (ζ : κ → ι) (t : τ → FreeGroup κ)
    (f : tupleInvariants O C τ) :
    reindexInvariants ζ (substituteInvariants t f) =
      substituteInvariants (FreeGroup.lift (FreeGroup.of ∘ ζ) ∘ t) f := by
  rw [← substituteInvariants_of_comp, substituteInvariants_substituteInvariants]

/-- The pullback along the words `s` after the multiplication of the last two coordinates is the
pullback along the family `s` with its last two words multiplied. -/
@[simp]
theorem substituteInvariants_mergeInvariants {n : ℕ} (s : Fin (n + 2) → FreeGroup ι)
    (f : tupleInvariants O C (Fin (n + 1))) :
    substituteInvariants s (mergeInvariants f) =
      substituteInvariants (FreeGroup.lift s ∘ FreeGroup.mulLast n) f := by
  rw [← substituteInvariants_mulLast, substituteInvariants_substituteInvariants]

/-- The multiplication of the last two coordinates after the pullback along the words `t` is the
pullback along the words `t` in which the last letter is replaced by the product of the last two
letters of `Fin (n + 2)`. -/
@[simp]
theorem mergeInvariants_substituteInvariants {n : ℕ} (t : τ → FreeGroup (Fin (n + 1)))
    (f : tupleInvariants O C τ) :
    mergeInvariants (substituteInvariants t f) =
      substituteInvariants (FreeGroup.lift (FreeGroup.mulLast n) ∘ t) f := by
  rw [← substituteInvariants_mulLast, substituteInvariants_substituteInvariants]

end TauCeti.HopfAlgebra

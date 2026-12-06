/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Projective maps given by homogeneous forms

An equal-degree family of polynomials that does not vanish simultaneously on any nonzero
tuple induces a map on the projectivizations of the coordinate spaces.
-/

public section

open MvPolynomial

namespace TauCeti

variable {K σ ι : Type*} [Field K] {d : ℕ}

/-- An equal-degree family of forms with no common nonzero zero gives a map on projective
points over the coefficient field. -/
def projectiveFormsMap (F : ι → MvPolynomial σ K) (hF : ∀ j, (F j).IsHomogeneous d)
    (hbase : ∀ x : σ → K, x ≠ 0 → (fun j => eval x (F j)) ≠ 0) :
    Projectivization K (σ → K) → Projectivization K (ι → K) := by
  let f (x : {x : σ → K // x ≠ 0}) : Projectivization K (ι → K) :=
    Projectivization.mk K (fun j => eval x.val (F j)) (hbase x.val x.property)
  refine Projectivization.lift f fun a b t hab => ?_
  change Projectivization.mk K (fun j => eval a.val (F j)) (hbase a.val a.property) =
    Projectivization.mk K (fun j => eval b.val (F j)) (hbase b.val b.property)
  rw [Projectivization.mk_eq_mk_iff']
  refine ⟨t ^ d, funext fun j => ?_⟩
  change t ^ d * eval b.val (F j) = eval a.val (F j)
  rw [hab, (hF j).eval_smul]

/-- On a nonzero coordinate representative, `projectiveFormsMap` evaluates each form. -/
@[simp] theorem projectiveFormsMap_mk (F : ι → MvPolynomial σ K) (hF : ∀ j, (F j).IsHomogeneous d)
    (hbase : ∀ x : σ → K, x ≠ 0 → (fun j => eval x (F j)) ≠ 0)
    (x : σ → K) (hx : x ≠ 0) :
    projectiveFormsMap F hF hbase (Projectivization.mk K x hx) =
      Projectivization.mk K (fun j => eval x (F j)) (hbase x hx) := by
  rw [projectiveFormsMap, Projectivization.lift_mk]

end TauCeti

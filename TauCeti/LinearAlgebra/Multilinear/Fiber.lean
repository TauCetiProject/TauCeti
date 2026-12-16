/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# Multilinear expansion over fibers

Pulling back a point indicator and substituting it into each argument of a multilinear map
expands as a sum over independent lifts of the points. This allows operators linear in finite
residue data to be composed after pulling the data back to a common finer level.
-/

public section

namespace MultilinearMap

open Finset Fintype

/-- Evaluating a multilinear map on pulled-back point indicators gives a sum over their fibers.
The product of scalar weights is independent of the choices of lifts. -/
theorem map_smul_comp_single_eq_sum {R ι N : Type*} [CommSemiring R] [Fintype ι] [DecidableEq ι]
    [AddCommMonoid N] [Module R N] {A B : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, DecidableEq (B i)]
    (F : (Π i, A i → R) →ₘₗ[R] N) (f : ∀ i, A i → B i) (b : ∀ i, B i) (w : ι → R) :
    F (fun i ↦ w i • (Pi.single (b i) (1 : R) ∘ f i)) =
      (∏ i, w i) • ∑ a ∈ piFinset (fun i ↦ univ.filter (fun x ↦ f i x = b i)),
        F (fun i ↦ Pi.single (a i) (1 : R)) := by
  rw [F.map_smul_univ, ← F.map_sum_finset (fun _ a ↦ Pi.single a (1 : R))]
  simp only [RingHom.id_apply]
  congr 1
  apply congrArg F
  funext i x
  simp [Pi.single_apply]

end MultilinearMap

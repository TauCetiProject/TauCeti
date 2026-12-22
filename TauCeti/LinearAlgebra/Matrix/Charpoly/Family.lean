/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.LinearAlgebra.Matrix.Charpoly.Amitsur
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Characteristic coefficients of families of matrix representations

Let `O` be a commutative ring, `L` a commutative `O`-algebra, `B` a commutative `L`-algebra, `Y`
a type, and `u_x : G →* M_σ(L)` (`x ∈ Y`) a family of matrix representations of a monoid `G` over
`L`. Let `S` be an `O`-subalgebra of the families `Y → B`. If `S` contains the families of the
coefficients of the characteristic polynomials of the `u_x(g)`, mapped to `B`, then it contains
those of the images `u_x(w)` of every element `w` of the monoid algebra `O[G]`
(`TauCeti.algebraMap_charpoly_coeff_lift_mem`), and in particular the families of the determinants
`x ↦ det (∑_g θ_g (u_x(g) - 1))` (`TauCeti.algebraMap_det_linearCombination_sub_one_mem`).

The proof applies Amitsur's theorem for the image of a monoid algebra
(`TauCeti.charpoly_coeff_lift_mem`) to the family of the `u_x` as one representation by matrices
over the product ring `Y → B` (`TauCeti.familyMatrixRep`), whose characteristic polynomials are
the families of the componentwise characteristic polynomials
(`TauCeti.charpoly_coeff_lift_familyMatrixRep`).

## Main definitions

* `TauCeti.familyMatrixRep`: the family of the `u_x` as one representation of `G` by matrices
  over `Y → B`.

## Main results

* `TauCeti.map_evalRingHom_lift_familyMatrixRep`: evaluating the image of `w` under
  `familyMatrixRep u` at `x` gives `u_x(w)` mapped to `B`.
* `TauCeti.trace_lift_familyMatrixRep`, `TauCeti.det_lift_familyMatrixRep`: the traces and
  determinants of `familyMatrixRep u` are the families of the traces and determinants of the
  `u_x(w)`.
* `TauCeti.charpoly_coeff_lift_familyMatrixRep`: the characteristic polynomials of
  `familyMatrixRep u` are the families of the characteristic polynomials of the `u_x(w)`.

* `TauCeti.algebraMap_charpoly_coeff_lift_mem`,
  `TauCeti.algebraMap_det_linearCombination_sub_one_mem`: the
  families of characteristic coefficients and of determinants of `u_x(w)`, `w` in the monoid
  algebra, lie in `S`.
* `TauCeti.exists_prod_sub_det_one_sub_eq_zero`: if the determinants `(1 - u x g).det` of a family
  of matrices indexed by a finite type `Y` lie in a subsemiring `A`, there exist finitely many
  pairs `(elt i, val i)` with `val i ∈ A \ {0}` whose product
  `∏ i, (val i - det (1 - u x (elt i)))` vanishes whenever `1` is not a root of the characteristic
  polynomial of some `u x g` (that is, `(1 - u x g).det ≠ 0`). By
  `Matrix.det_one_sub_mem_of_charpoly_coeff_mem`, the determinants lie in `A` when the
  coefficients of the characteristic polynomials do.

## References

* S. A. Amitsur, *On the characteristic polynomial of a sum of matrices*, Linear and Multilinear
  Algebra **8** (1980), no. 3, 177–182.
* The determinant families follow `New.Selmer.C_det_linearCombination_mem`
  (`src/New/Congruences/FirstOrder/RibetLemma.lean`) in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace TauCeti

variable {O L B Y G σ : Type*} [CommRing O] [CommRing L] [Algebra O L] [CommRing B] [Algebra L B]
  [Algebra O B] [IsScalarTower O L B] [Fintype σ] [DecidableEq σ] [Monoid G]
  {S : Subalgebra O (Y → B)}

/-- The family `x ↦ u_x` of matrix representations, with entries mapped to `B`, as one
representation of `G` by matrices over the families `Y → B`. -/
noncomputable def familyMatrixRep (u : Y → G →* Matrix σ σ L) :
    G →* Matrix σ σ (Y → B) :=
  (Matrix.piRingEquiv.symm : _ ≃+* Matrix σ σ (Y → B)).toMonoidHom.comp
    (MonoidHom.pi fun x ↦ ((algebraMap L B).mapMatrix : Matrix σ σ L →+* _).toMonoidHom.comp (u x))

/-- The entries of `familyMatrixRep u g` are, at each `x`, those of `u_x(g)` mapped to `B`. -/
@[simp]
theorem familyMatrixRep_apply (u : Y → G →* Matrix σ σ L) (g : G) (i j : σ) (x : Y) :
    familyMatrixRep (B := B) u g i j x = algebraMap L B (u x g i j) := by
  simp [familyMatrixRep]

/-- The entries of the image of `w ∈ O[G]` under `familyMatrixRep u` are, at each `x`, those of
`u_x(w)` mapped to `B`. -/
@[simp]
theorem lift_familyMatrixRep_apply (u : Y → G →* Matrix σ σ L) (w : MonoidAlgebra O G)
    (i j : σ) (x : Y) :
    MonoidAlgebra.lift O _ G (familyMatrixRep (B := B) u) w i j x =
      algebraMap L B (MonoidAlgebra.lift O _ G (u x) w i j) := by
  have hC (b : O) (l : L) : algebraMap L B (b • l) = b • algebraMap L B l := by
    simp only [Algebra.smul_def, map_mul, IsScalarTower.algebraMap_apply O L B]
  induction w using MonoidAlgebra.induction with
  | zero => simp
  | single_add a b f _ _ ih => simp [ih, hC]

/-- Evaluating the image of `w ∈ O[G]` under `familyMatrixRep u` at `x` gives `u_x(w)` mapped to
`B`. -/
theorem map_evalRingHom_lift_familyMatrixRep (u : Y → G →* Matrix σ σ L)
    (w : MonoidAlgebra O G) (x : Y) :
    (MonoidAlgebra.lift O _ G (familyMatrixRep (B := B) u) w).map (Pi.evalRingHom _ x) =
      (MonoidAlgebra.lift O _ G (u x) w).map (algebraMap L B) :=
  Matrix.ext fun i j ↦ lift_familyMatrixRep_apply u w i j x

/-- The trace of the image of `w ∈ O[G]` under `familyMatrixRep u` is the family of the traces
of the `u_x(w)`, mapped to `B`. -/
theorem trace_lift_familyMatrixRep (u : Y → G →* Matrix σ σ L) (w : MonoidAlgebra O G) :
    (MonoidAlgebra.lift O _ G (familyMatrixRep (B := B) u) w).trace =
      fun x ↦ algebraMap L B (MonoidAlgebra.lift O _ G (u x) w).trace := by
  funext x
  simp [Matrix.trace]

/-- The determinant of the image of `w ∈ O[G]` under `familyMatrixRep u` is the family of the
determinants of the `u_x(w)`, mapped to `B`. -/
theorem det_lift_familyMatrixRep (u : Y → G →* Matrix σ σ L) (w : MonoidAlgebra O G) :
    (MonoidAlgebra.lift O _ G (familyMatrixRep (B := B) u) w).det =
      fun x ↦ algebraMap L B (MonoidAlgebra.lift O _ G (u x) w).det := by
  funext x
  have h := RingHom.map_det (Pi.evalRingHom (fun _ : Y ↦ B) x)
    (MonoidAlgebra.lift O _ G (familyMatrixRep (B := B) u) w)
  rwa [RingHom.mapMatrix_apply, map_evalRingHom_lift_familyMatrixRep, ← RingHom.mapMatrix_apply,
    ← RingHom.map_det, Pi.evalRingHom_apply] at h

/-- The characteristic polynomial of the image of `w ∈ O[G]` under `familyMatrixRep u` is the
family of the characteristic polynomials of the `u_x(w)`, mapped to `B`. -/
theorem charpoly_coeff_lift_familyMatrixRep (u : Y → G →* Matrix σ σ L)
    (w : MonoidAlgebra O G) (n : ℕ) :
    (MonoidAlgebra.lift O _ G (familyMatrixRep (B := B) u) w).charpoly.coeff n =
      fun x ↦ algebraMap L B ((MonoidAlgebra.lift O _ G (u x) w).charpoly.coeff n) := by
  funext x
  have h := congrArg (·.coeff n)
    (charpoly_map (MonoidAlgebra.lift O _ G (familyMatrixRep (B := B) u) w) (Pi.evalRingHom _ x))
  rw [map_evalRingHom_lift_familyMatrixRep, charpoly_map] at h
  simpa [Polynomial.coeff_map] using h.symm

/-- If `S` contains the families of the coefficients of the characteristic polynomials of the
`u_x(g)`, mapped to `B`, then it contains those of the image `u_x(w)` of every element
`w` of the monoid algebra `O[G]`. -/
theorem algebraMap_charpoly_coeff_lift_mem (u : Y → G →* Matrix σ σ L)
    (hS : ∀ g n, (fun x ↦ algebraMap L B ((u x g).charpoly.coeff n)) ∈ S)
    (w : MonoidAlgebra O G) (n : ℕ) :
    (fun x ↦ algebraMap L B ((MonoidAlgebra.lift O _ G (u x) w).charpoly.coeff n)) ∈ S := by
  rw [← charpoly_coeff_lift_familyMatrixRep]
  refine charpoly_coeff_lift_mem (fun g k ↦ ?_) w n
  have h := charpoly_coeff_lift_familyMatrixRep (B := B) u (MonoidAlgebra.of O G g) k
  rw [MonoidAlgebra.lift_of] at h
  rw [h]
  simpa only [MonoidAlgebra.lift_of] using hS g k

/-- If `S` contains the families of the coefficients of the characteristic polynomials of the
`u_x(g)`, mapped to `B`, then it contains the families of the determinants
`x ↦ det (∑_g θ_g (u_x(g) - 1))` of all `O`-linear combinations. -/
theorem algebraMap_det_linearCombination_sub_one_mem (u : Y → G →* Matrix σ σ L)
    (hS : ∀ g n, (fun x ↦ algebraMap L B ((u x g).charpoly.coeff n)) ∈ S) (θ : G →₀ O) :
    (fun x ↦ algebraMap L B
      (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det) ∈ S := by
  have hw (x : Y) : Finsupp.linearCombination O (fun g ↦ u x g - 1) θ =
      MonoidAlgebra.lift O _ G (u x)
        (Finsupp.linearCombination O (fun g ↦ MonoidAlgebra.of O G g - 1) θ) := by
    rw [← AlgHom.toLinearMap_apply, Finsupp.apply_linearCombination]
    exact congrArg (fun v ↦ Finsupp.linearCombination O v θ) (funext fun g ↦ by simp)
  have hdet : (fun x ↦ algebraMap L B
      (Finsupp.linearCombination O (fun g ↦ u x g - 1) θ).det) =
      ((-1) ^ Fintype.card σ : O) • fun x ↦ algebraMap L B ((MonoidAlgebra.lift O _ G (u x)
        (Finsupp.linearCombination O (fun g ↦ MonoidAlgebra.of O G g - 1) θ)).charpoly.coeff 0) :=
    funext fun x ↦ by
      simp [hw, det_eq_sign_charpoly_coeff, Algebra.smul_def, IsScalarTower.algebraMap_apply O L B]
  rw [hdet]
  exact Subalgebra.smul_mem S (algebraMap_charpoly_coeff_lift_mem u hS _ 0) _

end TauCeti

namespace TauCeti

/-- Let `u x g` be matrices over a commutative ring `R` indexed by a finite type `Y`, such that the
determinants `(1 - u x g).det` lie in a subsemiring `A`. Then there exist finitely many `elt i : G`
and nonzero `val i : A` such that `∏ i, (val i - (1 - u x (elt i)).det) = 0` at every `x : Y` for
which `1` is not a root of the characteristic polynomial of some `u x g`.

Adapted from `New.Selmer.exists_det_one_sub_ne_zero` and
`New.Selmer.exists_prod_sub_det_one_sub_eq_zero` in
`grh/src/New/Congruences/FirstOrder/DenominatorBound.lean` of
[grh-lean](https://github.com/lsernau/grh-lean) at revision `72fead1`
(Apache 2.0, Copyright 2026 Anthropic, PBC). -/
theorem exists_prod_sub_det_one_sub_eq_zero {Y G n R : Type*} [Finite Y] [Fintype n]
    [DecidableEq n] [CommRing R] {A : Subsemiring R} (u : Y → G → Matrix n n R)
    (h_det : ∀ (x : Y) (g : G), (1 - u x g).det ∈ A) :
    ∃ (k : ℕ) (elt : Fin k → G) (val : Fin k → A),
      (∀ i : Fin k, val i ≠ 0) ∧
      ∀ x : Y, (∃ g : G, ¬(u x g).charpoly.IsRoot 1) →
        ∏ i : Fin k, ((val i : R) - (1 - u x (elt i)).det) = 0 := by
  let Reg := {x : Y // ∃ g : G, ¬(u x g).charpoly.IsRoot 1}
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin Reg
  -- For each regular `x`, choose `g` with `det (1 - u x g) ≠ 0`, and record that determinant.
  choose elt h_elt using fun x : Reg ↦ x.property
  let val (x : Reg) : A := ⟨(1 - u x.val (elt x)).det, h_det _ _⟩
  -- The coercion of the element `⟨d, _⟩` of `A` is `d`.
  have h_val (x : Reg) : (val x : R) = (1 - u x.val (elt x)).det := rfl
  refine ⟨k, elt ∘ e.symm, val ∘ e.symm, fun i h_zero ↦ ?_, fun x hx ↦ ?_⟩
  · refine h_elt (e.symm i) ((Matrix.isRoot_one_charpoly_iff _).2 ?_)
    rw [← h_val, ZeroMemClass.coe_eq_zero]
    exact h_zero
  · refine Finset.prod_eq_zero (Finset.mem_univ (e ⟨x, hx⟩)) ?_
    simp [h_val, sub_self]

end TauCeti

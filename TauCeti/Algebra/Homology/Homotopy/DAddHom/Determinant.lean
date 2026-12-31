/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.LinearAlgebra.Determinant
public import TauCeti.Algebra.Homology.Homotopy.DAddHom.Basic
import TauCeti.Algebra.Homology.Homotopy
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.Determinant.Pi.Triangular
import TauCeti.LinearAlgebra.Determinant.Projective.Basic
import TauCeti.LinearAlgebra.Pi.Map

/-!
# Determinants from contracting homotopies

For an integer-indexed chain complex, take the sum of the differential and a contracting
homotopy between two finite products of terms. In applications these are the odd terms and
the even terms, in that order. We compare two homotopies without requiring either to square
to zero. Over a commutative ring the mixed composite has determinant one when
the intermediate degrees include every nonzero neighbor
of a source degree. In bases with a common finite index this gives independence of the
contraction.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
The mixed triangular product and Sylvester argument follow The Tau Ceti contributors
and Richard Eager, *Resultants and determinantal complexes* (unpublished),
“The determinant of a generically exact complex”.
-/

public section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace Homotopy

variable {R : Type u} [CommRing R] {C : ChainComplex (ModuleCat.{v} R) ℤ}
  (h h' : Homotopy (𝟙 C) 0) (s t : Finset ℤ)

open LinearMap

private theorem det_mixed_diagonal (i : s)
    [Module.Free R ((j : s) → C.X j)] [Module.Finite R ((j : s) → C.X j)] :
    LinearMap.det (1 + single R (fun j : s => C.X j) i ∘ₗ
      ((C.d i (i - 1) ≫ h'.hom (i - 1) i + h.hom i (i + 1) ≫ C.d (i + 1) i).hom - 1) ∘ₗ
      proj i) = 1 := by
  -- In ordinary composition order A = hd and B = h'd. For N = B - A we have
  -- AN = 0 and NA = N, so Sylvester’s identity gives det(1 + N) = 1.
  let A := C.d i (i - 1) ≫ h.hom (i - 1) i
  let B := C.d i (i - 1) ≫ h'.hom (i - 1) i
  have ha : (B - A) ≫ A = 0 := by
    simp only [A, B, Preadditive.sub_comp, Category.assoc, d_comp_hom_comp_d_assoc, sub_self]
  have hb : A ≫ (B - A) = B - A := by
    simp only [A, B, Preadditive.comp_sub, Category.assoc, d_comp_hom_comp_d_assoc]
  have he : B + h.hom i (i + 1) ≫ C.d (i + 1) i = 𝟙 _ + (B - A) := by
    rw [h.hom_comp_d (i' := i - 1) (by simp) (by simp), id_f, zero_f, sub_zero]
    dsimp only [A]
    abel
  rw [he, ModuleCat.hom_add, ModuleCat.hom_id, ← Module.End.one_eq_id, add_sub_cancel_left]
  let e := single R (fun j : s => C.X j) i
  have hp := det_one_add_comp_comm (e ∘ₗ (B - A).hom ∘ₗ proj i) (e ∘ₗ A.hom ∘ₗ proj i)
  simp only [LinearMap.comp_assoc] at hp
  simp only [← LinearMap.comp_assoc _ (single R (fun j : s => C.X j) i) (proj i),
    e, proj_comp_single_same, LinearMap.id_comp] at hp
  simp only [← LinearMap.comp_assoc _ A.hom (B - A).hom,
    ← LinearMap.comp_assoc _ (B - A).hom A.hom] at hp
  rw [← ModuleCat.hom_comp, ← ModuleCat.hom_comp, ha, hb] at hp
  simpa only [ModuleCat.hom_zero, LinearMap.zero_comp, LinearMap.comp_zero, add_zero, map_one,
    e] using hp

/-- Over a commutative ring, suppose `t` contains every
nonzero neighbor of a degree in `s`. Applying `d + h` from `s` to `t` and then `d + h'` back
to `s` gives an endomorphism of determinant one. If the source product has no finite
basis, `LinearMap.det` is one by convention. -/
theorem det_dAddHom_comp_dAddHom_eq_one
    (hst : ∀ i ∈ s, ∀ j : ℤ, j = i + 1 ∨ i = j + 1 → j ∈ t ∨ IsZero (C.X j)) :
    (h'.dAddHom t s ∘ₗ h.dAddHom s t).det = 1 := by
  by_contra hne
  have := LinearMap.finite_of_det_ne_one hne
  have := LinearMap.free_of_det_ne_one hne
  apply hne
  -- Extend to a product of copies of the whole source, so every block is finite free.
  let σ := piMap (fun i : s => single R (fun j : s => C.X j) i)
  let π : (s → ((j : s) → C.X j)) →ₗ[R] ((j : s) → C.X j) :=
    piMap fun i : s => proj i
  have hs : π ∘ₗ σ = LinearMap.id := by
    ext x i
    simp [π, σ]
  rw [← projectiveDet_eq_det, projectiveDet_eq_det_of_comp_eq_id π σ hs,
    ← splitEnd_apply π σ hs, splitEnd_eq_one_add]
  let f := h'.dAddHom t s ∘ₗ h.dAddHom s t
  have hp (i : s) (x : (j : s) → C.X j) : π (Pi.single i x) = Pi.single i (x i) := by
    simpa only [π, LinearMap.comp_apply, single_apply, proj_apply] using
      LinearMap.congr_fun (piMap_comp_single (fun i : s =>
        (proj i : ((j : s) → C.X j) →ₗ[R] C.X i)) i) x
  have htri : ∀ k i : s, k < i → ∀ x, (1 + σ ∘ₗ (f - 1) ∘ₗ π :
      Module.End R (s → ((j : s) → C.X j))) (Pi.single i x) k = 0 := by
    intro k i hik x
    simp [σ, f, hp, Pi.single_eq_of_ne hik.ne,
      dAddHom_comp_dAddHom_single_eq_zero_of_lt h h' s t s i k (x i) hik]
  -- Order the degrees downwards, retaining the equality test used by `Pi.single`.
  let o : LinearOrder s := inferInstanceAs (LinearOrder (OrderDual s))
  have hdec : o.toDecidableEq = (inferInstance : DecidableEq s) := Subsingleton.elim _ _
  have hd := det_eq_prod_det_of_apply_single_eq_zero
    (M := fun _ : s => ((j : s) → C.X j)) (1 + σ ∘ₗ (f - 1) ∘ₗ π)
  rw [hdec] at hd
  refine (hd htri).trans ?_
  refine Finset.prod_eq_one fun (i : s) _ => ?_
  refine Eq.trans ?_ (h.det_mixed_diagonal h' s i)
  congr 1
  refine LinearMap.ext fun x => ?_
  simp [σ, f, hp,
    dAddHom_comp_dAddHom_single_same h h' s t s i i.property (x i) (hst _ i.property)]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (b : Module.Basis ι R ((i : s) → C.X i)) (c : Module.Basis ι R ((j : t) → C.X j))

/-- Over a commutative ring, suppose `t` contains every
nonzero neighbor of a degree in `s`. The determinant from `s` to `t` for `h` times the
determinant from `t` to `s` for `h'` is one in fixed bases with a common finite index. -/
theorem det_toMatrix_dAddHom_mul_det_toMatrix_dAddHom_eq_one
    (hst : ∀ i ∈ s, ∀ j : ℤ, j = i + 1 ∨ i = j + 1 → j ∈ t ∨ IsZero (C.X j)) :
    (LinearMap.toMatrix b c (h.dAddHom s t)).det *
      (LinearMap.toMatrix c b (h'.dAddHom t s)).det = 1 := by
  rw [mul_comm, ← Matrix.det_mul, ← LinearMap.toMatrix_comp, LinearMap.det_toMatrix]
  exact h.det_dAddHom_comp_dAddHom_eq_one h' s t hst

/-- Over a commutative ring, suppose `t` contains every
nonzero neighbor of a degree in `s`. The determinant of `d + h`
in fixed bases with a common finite index is a unit. -/
theorem isUnit_det_toMatrix_dAddHom
    (hst : ∀ i ∈ s, ∀ j : ℤ, j = i + 1 ∨ i = j + 1 → j ∈ t ∨ IsZero (C.X j)) :
    IsUnit (LinearMap.toMatrix b c (h.dAddHom s t)).det := by
  exact IsUnit.of_mul_eq_one _
    (h.det_toMatrix_dAddHom_mul_det_toMatrix_dAddHom_eq_one h s t b c hst)

/-- Over a commutative ring, suppose `t` contains every
nonzero neighbor of a degree in `s`. The determinant of `d + h`
in fixed bases with a common finite index is independent of the contraction. -/
theorem det_toMatrix_dAddHom_eq
    (hst : ∀ i ∈ s, ∀ j : ℤ, j = i + 1 ∨ i = j + 1 → j ∈ t ∨ IsZero (C.X j)) :
    (LinearMap.toMatrix b c (h.dAddHom s t)).det =
      (LinearMap.toMatrix b c (h'.dAddHom s t)).det := by
  apply left_inv_eq_right_inv (h.det_toMatrix_dAddHom_mul_det_toMatrix_dAddHom_eq_one h s t b c hst)
  rw [mul_comm, h'.det_toMatrix_dAddHom_mul_det_toMatrix_dAddHom_eq_one h s t b c hst]

end Homotopy

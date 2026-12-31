/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.Homotopy
import TauCeti.LinearAlgebra.Pi.Blocks

/-!
# The differential plus a homotopy on finite products

For a homotopy between endomorphisms of a complex of modules over a ring,
`Homotopy.dAddHom` adds the differential and the homotopy between finite products
of terms. For integer-indexed chain complexes, we also compute the columns of the
composite of two such maps when the intermediate product includes all nonzero
neighbors of the source degree.

Adapted from Richard Eager's unpublished Lean formalization of Grassmannians.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v

namespace Homotopy

variable {R : Type*} [Ring R]

section

variable {ι : Type*} {c : ComplexShape ι} {C : HomologicalComplex (ModuleCat.{v} R) c}
  {f g : C ⟶ C} (h : Homotopy f g) (s t : Finset ι)

/-- For a homotopy `h` between endomorphisms of a homological complex of modules over a ring,
the linear map between the finite products of terms in degrees `s` and `t` with block
`C.d i j + h.hom i j` from degree `i` to degree `j`. -/
noncomputable def dAddHom :
    ((i : s) → C.X i) →ₗ[R] ((j : t) → C.X j) :=
  LinearMap.ofBlocks fun i j => (C.d i j + h.hom i j).hom

/-- The degree `j` coordinate of `(d + h) x` is the sum over `i ∈ s` of the images of `x i`
under the blocks from `i` to `j`. -/
theorem dAddHom_apply (x : (i : s) → C.X i) (j : t) :
    h.dAddHom s t x j = ∑ i : s, (C.d i j + h.hom i j) (x i) := by
  rw [dAddHom, LinearMap.ofBlocks_apply]

/-- For input supported in degree `i`, the degree `j` coordinate of `d + h` is the image
of the input value under the single block `C.d i j + h.hom i j`. -/
@[simp]
theorem dAddHom_single [DecidableEq ↥s] (i : s) (x : C.X i) (j : t) :
    h.dAddHom s t (Pi.single i x) j = (C.d i j + h.hom i j) x := by
  have e := LinearMap.proj_comp_ofBlocks_comp_single
    (fun (a : s) (b : t) => (C.d a b + h.hom a b).hom) i j
  simpa only [dAddHom, LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.single_apply]
    using LinearMap.congr_fun e x

end

variable {C : ChainComplex (ModuleCat.{v} R) ℤ}

section

variable {f g f' g' : C ⟶ C} (h : Homotopy f g) (h' : Homotopy f' g') (s t u : Finset ℤ)

/-- Suppose `t` contains each neighbor of `i` with nonzero term. On an input supported
in degree `i`, applying `d + h` from `s` to `t` and then `d + h'` to `u` gives in degree
`k` the sum of the three contributions through `i - 1` and `i + 1` involving a homotopy. -/
theorem dAddHom_comp_dAddHom_single (i : s) (k : u) (x : C.X i)
    (ht : ∀ j : ℤ, j = i.val + 1 ∨ i.val = j + 1 → j ∈ t ∨ IsZero (C.X j)) :
    h'.dAddHom t u (h.dAddHom s t (Pi.single i x)) k =
      (C.d i (i - 1) ≫ h'.hom (i - 1) k + h.hom i (i + 1) ≫ C.d (i + 1) k +
        h.hom i (i + 1) ≫ h'.hom (i + 1) k) x := by
  let f (j : ℤ) := (C.d i j + h.hom i j) ≫ (C.d j k + h'.hom j k)
  have hp : ∑ j ∈ t, f j x = ∑ j ∈ ({i.val - 1, i.val + 1} : Finset ℤ), f j x := by
    refine Finset.sum_congr_of_eq_on_inter ?_ ?_ fun _ _ _ => rfl
    · intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      have hd := C.shape i j (by rw [ComplexShape.down_Rel]; omega)
      have hh := h.zero i j (by rw [ComplexShape.down_Rel]; omega)
      simp [f, hd, hh]
    · intro j hj hjt
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      have hz := (ht j (by omega)).resolve_left hjt
      simp [f, hz.eq_of_tgt (C.d i j) 0, hz.eq_of_tgt (h.hom i j) 0]
  rw [dAddHom_apply]
  simp only [dAddHom_single, ← ModuleCat.comp_apply]
  refine (Finset.sum_finset_coe (fun j => f j x) t).trans (hp.trans ?_)
  rw [Finset.sum_pair (by omega)]
  have hh := h.zero i (i - 1) (by rw [ComplexShape.down_Rel]; omega)
  simp [f, hh, Preadditive.comp_add, add_assoc]

/-- In an integer-indexed chain complex, the composite of `d + h` and `d + h'` has zero
block from degree `i` to any lower degree, for any choice of intermediate degrees. -/
theorem dAddHom_comp_dAddHom_single_eq_zero_of_lt (i : s) (k : u) (x : C.X i)
    (hki : k.val < i.val) :
    h'.dAddHom t u (h.dAddHom s t (Pi.single i x)) k = 0 := by
  rw [dAddHom_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [dAddHom_single, ← ModuleCat.comp_apply]
  by_cases hij : i.val = j.val + 1
  · have ha := h.zero i j (by rw [ComplexShape.down_Rel]; omega)
    have hb := h'.zero j k (by rw [ComplexShape.down_Rel]; omega)
    simp [ha, hb]
  have hd := C.shape i j (by rw [ComplexShape.down_Rel]; omega)
  by_cases hji : j.val = i.val + 1
  · have ha := C.shape j k (by rw [ComplexShape.down_Rel]; omega)
    have hb := h'.zero j k (by rw [ComplexShape.down_Rel]; omega)
    simp [ha, hb]
  have hh := h.zero i j (by rw [ComplexShape.down_Rel]; omega)
  simp [hd, hh]

/-- Suppose `t` contains each nonzero neighbor of `i` and `u` contains `i`. The block from
degree `i` to itself through `t` is the sum of the two paths involving one differential and one
homotopy. -/
theorem dAddHom_comp_dAddHom_single_same (i : s) (hi : i.val ∈ u) (x : C.X i)
    (ht : ∀ j : ℤ, j = i.val + 1 ∨ i.val = j + 1 → j ∈ t ∨ IsZero (C.X j)) :
    h'.dAddHom t u (h.dAddHom s t (Pi.single i x)) ⟨i.val, hi⟩ =
      (C.d i (i - 1) ≫ h'.hom (i - 1) i + h.hom i (i + 1) ≫ C.d (i + 1) i) x := by
  rw [dAddHom_comp_dAddHom_single h h' s t u i ⟨i.val, hi⟩ x ht]
  rw [h'.zero (i + 1) i (by rw [ComplexShape.down_Rel]; omega), comp_zero, add_zero]

end

end Homotopy

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Homology.TotalComplex.ModuleCat
public import TauCeti.Algebra.Homology.TotalComplex.Product
public import TauCeti.Algebra.Homology.TotalComplex.UpNat

/-!
# Elements of total complexes of first-quadrant bicomplexes of modules

Let `K` be a bicomplex of modules indexed by `ℕ × ℕ` with cohomological differentials. This file
describes the elements of its total complex.

* The differential on an element `x` of bidegree `(s, t)` is `d_h x + (-1)ˢ d_v x`
  (`HomologicalComplex₂.total_d_ιTotal_apply`), the elementwise form of
  `HomologicalComplex₂.ιTotal_total_d_up`.
* An element of degree `n` is the sum of its components, given by the comparison map
  `HomologicalComplex₂.totalToTotalProduct` to the product total complex followed by the projections
  `HomologicalComplex₂.πTotalProduct`
  (`HomologicalComplex₂.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply`).
-/

public section

noncomputable section

open CategoryTheory Limits ComplexShape

universe v u

namespace HomologicalComplex₂

variable {R : Type u} [Ring R] (K : HomologicalComplex₂ (ModuleCat.{v} R) (up ℕ) (up ℕ))

/-- The differential of the total complex on an element `x` of bidegree `(s, t)` is
`d_h x + (-1)ˢ d_v x`. -/
theorem total_d_ιTotal_apply (s t n : ℕ) (h : s + t = n) (x : (K.X s).X t) :
    ((K.total (up ℕ)).d n (n + 1)).hom ((K.ιTotal (up ℕ) s t n h).hom x) =
      (K.ιTotal (up ℕ) (s + 1) t (n + 1) (by simp; omega)).hom (((K.d s (s + 1)).f t).hom x) +
        (-1 : ℤ) ^ s • (K.ιTotal (up ℕ) s (t + 1) (n + 1) (by simp; omega)).hom
          (((K.X s).d t (t + 1)).hom x) :=
  congrArg (fun f ↦ f.hom x) (K.ιTotal_total_d_up s t n h)

/-- An element of the total complex is the sum of its components. -/
theorem sum_ιTotal_πTotalProduct_totalToTotalProduct_apply (n : ℕ) (x : (K.total (up ℕ)).X n) :
    ∑ i : Finset.antidiagonal n,
      (K.ιTotal (up ℕ) i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
        ((K.πTotalProduct (up ℕ) i.val.1 i.val.2 n (Finset.mem_antidiagonal.1 i.property)).hom
          ((K.totalToTotalProduct.f n).hom x)) = x := by
  induction x using K.total_induction with
  | zero => simp
  | add x y hx hy => simp only [map_add, Finset.sum_add_distrib, hx, hy]
  | ι s t h x =>
    rw [Finset.sum_eq_single ⟨(s, t), Finset.mem_antidiagonal.2 h⟩]
    · rw [ιTotal_totalToTotalProduct_f_πTotalProduct_self_apply]
    · rintro ⟨⟨s', t'⟩, h'⟩ - hne
      rw [K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne_apply _ _ _ _ _ _ _
        fun he ↦ hne (Subtype.ext he.symm)]
      simp only [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
    · simp

end HomologicalComplex₂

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
describes the differential of its total complex on elements: on an element `x` of bidegree `(s, t)`
it is `d_h x + (-1)ˢ d_v x` (`HomologicalComplex₂.total_d_ιTotal_apply`), the elementwise form of
`HomologicalComplex₂.ιTotal_total_d_up`. The decomposition of an element into its components holds
for bicomplexes of other shapes too, see
`HomologicalComplex₂.sum_ιTotal_πTotalProduct_totalToTotalProduct_apply`.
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

end HomologicalComplex₂

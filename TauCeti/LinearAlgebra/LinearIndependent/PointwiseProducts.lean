/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.PiTensorProduct.Generators

/-!
# Independence of products of functions on separate factors

Independent families of functions on the factors of a finite Cartesian product give an
independent family of product functions. No finiteness of the domains of the individual
functions is needed.
-/

public section

private theorem linearIndependent_prod_apply_of_finite {K I : Type*} [Field K] [Fintype I]
    {J X : I → Type*} [∀ i, Finite (J i)] {f : ∀ i, J i → X i → K}
    (hf : ∀ i, LinearIndependent K (f i)) :
    LinearIndependent K (fun (j : ∀ i, J i) (x : ∀ i, X i) ↦ ∏ i, f i (j i) (x i)) := by
  classical
  let (i : I) : Fintype (J i) := Fintype.ofFinite _
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  let M : (∀ i, J i → K) →ₘₗ[K] K := ∑ a, c a •
    (MultilinearMap.mkPiAlgebra K I K).compLinearMap (fun i ↦ LinearMap.proj (a i))
  have hM : M = 0 := by
    apply MultilinearMap.ext_of_span_eq_top
      (g := fun {i} x j ↦ f i j x) (fun i ↦ span_flip_eq_top_iff_linearIndependent.mpr (hf i))
    intro x
    simpa [M] using congrFun hc x
  -- Testing on one coordinate vector at each factor extracts just the coefficient at `j`.
  have h := DFunLike.congr_fun hM (fun i ↦ Pi.single (j i) (1 : K))
  simpa [M, Pi.single_apply, Fintype.prod_ite_zero, ← funext_iff, mul_ite] using h

/-- Products of independent families of functions in separate arguments are linearly
independent. The functions in each family may have different domains at different factors. -/
theorem LinearIndependent.prod_apply {K I : Type*} [Field K] [Fintype I]
    {J X : I → Type*} {f : ∀ i, J i → X i → K}
    (hf : ∀ i, LinearIndependent K (f i)) :
    LinearIndependent K (fun (j : ∀ i, J i) (x : ∀ i, X i) ↦ ∏ i, f i (j i) (x i)) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  -- A finite relation uses only the labels in these finite projections of `s`.
  let t (i : I) := s.image (fun j ↦ j i)
  let e (j : s) (i : I) : t i := ⟨j.val i, Finset.mem_image_of_mem _ j.property⟩
  have he : Function.Injective e := fun a b h ↦ Subtype.ext (funext fun i ↦
    congrArg Subtype.val (congrFun h i))
  exact (linearIndependent_prod_apply_of_finite
    (J := fun i ↦ t i) (f := fun i j ↦ f i j.val)
    (fun i ↦ (hf i).comp Subtype.val Subtype.val_injective)).comp e he

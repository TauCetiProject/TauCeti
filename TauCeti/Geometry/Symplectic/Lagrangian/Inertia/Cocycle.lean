/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Prod
public import TauCeti.Geometry.Symplectic.Lagrangian.Inertia.Leray
import TauCeti.LinearAlgebra.QuadraticForm.Signature

/-!
# The inertia cocycle for complementary opposite pairs

Write a vector in two ways as `a + c = b + d`. The two decompositions give different
coordinates for the same quadratic form, half of `σ(a,b) + σ(c,d) = σ(b,c) + σ(d,a)`.
Splitting it into Leray graph forms in each coordinate system gives the four-term relation
of Kashiwara and Schapira, *Sheaves on manifolds*, Theorem A.3.2, in this transverse case.
-/

public section

open LinearMap Submodule QuadraticMap

namespace TauCeti.SymplecticForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (σ : SymplecticForm V)
  {A B C D : Submodule ℝ V}

private theorem twice_graph_sum (hA : σ.IsIsotropic A) (hC : σ.IsIsotropic C)
    (h : IsCompl A C) (a : A) (b : B) (c : C) (d : D)
    (hs : (a : V) + c = (b : V) + d) :
    2 * (σ.toBilinForm.lerayGraphForm h B b + σ.toBilinForm.lerayGraphForm h.symm D d) =
      σ a b + σ c d := by
  let x := A.projectionOnto C h d
  let y := C.projectionOnto A h.symm b
  have ha := congrArg (A.projectionOnto C h) hs
  have hc := congrArg (C.projectionOnto A h.symm) hs
  simp only [map_add, projectionOnto_apply_left, projectionOnto_apply_right, add_zero,
    zero_add] at ha hc
  have hb : σ x b = σ x y := by
    nth_rw 1 [← projection_add_projection_eq_self h (b : V)]
    simp only [map_add, isIsotropic_iff.mp hA _ x.property _ (projection_apply_mem h b),
      zero_add]
    rfl
  have hd : σ y d = σ y x := by
    nth_rw 1 [← projection_add_projection_eq_self h (d : V)]
    simp only [map_add, isIsotropic_iff.mp hC _ y.property _ (projection_apply_mem h.symm d),
      add_zero]
    rfl
  rw [ha, hc]
  simp only [BilinForm.lerayGraphForm_apply, lerayGraphMap_apply, Submodule.coe_neg,
    Submodule.coe_add, map_neg, map_add, LinearMap.add_apply, invOf_eq_inv]
  linarith [hb, hd, σ.neg_eq x y, σ.neg_eq b (A.projectionOnto C h b),
    σ.neg_eq d (C.projectionOnto A h.symm d)]

/-- Switching the decomposition of a vector from one complementary pair to the other
identifies the two orthogonal sums of Leray graph forms. -/
theorem lerayGraphForm_prod_equivalent (hA : σ.IsIsotropic A) (hB : σ.IsIsotropic B)
    (hC : σ.IsIsotropic C) (hD : σ.IsIsotropic D) (h : IsCompl A C) (k : IsCompl B D) :
    ((σ.toBilinForm.lerayGraphForm h B).prod
      (σ.toBilinForm.lerayGraphForm h.symm D)).Equivalent
      ((σ.toBilinForm.lerayGraphForm k.symm A).prod
        (σ.toBilinForm.lerayGraphForm k C)) := by
  let e := B.prodEquivOfIsCompl D k ≪≫ₗ (A.prodEquivOfIsCompl C h).symm
  refine ⟨⟨e, fun ⟨b, d⟩ ↦ ?_⟩⟩
  let a := (e (b, d)).1
  let c := (e (b, d)).2
  have hs : (a : V) + c = (b : V) + d :=
    (A.prodEquivOfIsCompl C h).apply_symm_apply ((b : V) + d)
  have hz : σ ((a : V) + c) ((b : V) + d) = 0 := by
    rw [hs]
    linarith [σ.neg_eq ((b : V) + d) ((b : V) + d)]
  simp only [map_add, LinearMap.add_apply] at hz
  have ht : (d : V) + b = (a : V) + c := (add_comm _ _).trans hs.symm
  change σ.toBilinForm.lerayGraphForm k.symm A a + σ.toBilinForm.lerayGraphForm k C c =
    σ.toBilinForm.lerayGraphForm h B b + σ.toBilinForm.lerayGraphForm h.symm D d
  linarith [σ.twice_graph_sum hA hC h a b c d hs, σ.twice_graph_sum hD hB k.symm d a b c ht,
    σ.neg_eq a d, σ.neg_eq c b]

/-- The inertia index satisfies the cocycle identity when opposite pairs are complementary.
Adjacent pairs may have nontrivial intersection. -/
theorem inertiaIndex_cocycle_of_isCompl [FiniteDimensional ℝ V] (hA : σ.IsIsotropic A)
    (hB : σ.IsIsotropic B) (hC : σ.IsIsotropic C) (hD : σ.IsIsotropic D)
    (h : IsCompl A C) (k : IsCompl B D) :
    σ.inertiaIndex A B C - σ.inertiaIndex B C D +
      σ.inertiaIndex C D A - σ.inertiaIndex D A B = 0 := by
  have he := σ.lerayGraphForm_prod_equivalent hA hB hC hD h k
  have hp := he.sigPos_eq
  have hn := he.sigNeg_eq
  simp only [QuadraticForm.sigPos_prod, QuadraticForm.sigNeg_prod] at hp hn
  rw [σ.inertiaIndex_eq_signature_lerayGraphForm hA hC h,
    σ.inertiaIndex_eq_signature_lerayGraphForm hB hD k,
    σ.inertiaIndex_eq_signature_lerayGraphForm hC hA h.symm,
    σ.inertiaIndex_eq_signature_lerayGraphForm hD hB k.symm]
  omega

end TauCeti.SymplecticForm

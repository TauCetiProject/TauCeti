/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.LinearAlgebra.Pi

/-!
# Independence of products of functions on separate factors

Independent families of functions on the factors of a finite Cartesian product give an
independent family of product functions. No finiteness of the domains of the individual
functions is needed.
-/

public section

namespace TauCeti

private theorem linearIndependent_mul_comp_fst_snd {R A B X Y : Type*} [CommSemiring R]
    [Finite A] [Finite B] {f : A → X → R} {g : B → Y → R}
    (hf : LinearIndependent R f) (hg : LinearIndependent R g) :
    LinearIndependent R (fun (j : A × B) (x : X × Y) ↦ f j.1 x.1 * g j.2 x.2) := by
  classical
  let := Fintype.ofFinite A
  let := Fintype.ofFinite B
  rw [Fintype.linearIndependent_iffₛ] at hf hg ⊢
  intro c d h
  have hsum (a : A) (y : Y) : (∑ b, c (a, b) * g b y) = ∑ b, d (a, b) * g b y := by
    refine hf (fun a ↦ ∑ b, c (a, b) * g b y)
      (fun a ↦ ∑ b, d (a, b) * g b y) ?_ a
    funext x
    have hxy := congrFun h (x, y)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Fintype.sum_prod_type] at hxy
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul, mul_right_comm,
      mul_assoc] using hxy
  intro j
  refine hg (fun b ↦ c (j.1, b)) (fun b ↦ d (j.1, b)) ?_ j.2
  funext y
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hsum j.1 y

private theorem linearIndependent_prod_comp_eval_of_finite {R I : Type*} [CommSemiring R]
    [Fintype I] {J : I → Type u} {X : I → Type v} [∀ i, Finite (J i)] {f : ∀ i, J i → X i → R}
    (hf : ∀ i, LinearIndependent R (f i)) :
    LinearIndependent R (fun (j : ∀ i, J i) (x : ∀ i, X i) ↦ ∏ i, f i (j i) (x i)) := by
  classical
  let P (I : Type _) [Fintype I] :=
    ∀ (J : I → Type u) (X : I → Type v) [∀ i, Finite (J i)] (f : ∀ i, J i → X i → R),
      (∀ i, LinearIndependent R (f i)) →
        LinearIndependent R (fun (j : ∀ i, J i) (x : ∀ i, X i) ↦ ∏ i, f i (j i) (x i))
  have h : P I := Fintype.induction_empty_option (P := @P) ?_ ?_ ?_ I
  · exact h J X f hf
  · intro A B _ e ih J X _ f hf
    let := Fintype.ofEquiv B e.symm
    let eJ := Equiv.piCongrLeft J e
    let eX := Equiv.piCongrLeft X e
    apply LinearIndependent.of_comp (LinearMap.funLeft R R eX)
    have h := (ih (fun a ↦ J (e a)) (fun a ↦ X (e a)) (fun a ↦ f (e a)) (fun a ↦ hf (e a))).comp
      eJ.symm eJ.symm.injective
    convert h using 1
    funext j x
    change (∏ b, f b (j b) (eX x b)) = ∏ a, f (e a) (eJ.symm j a) (x a)
    rw [← e.prod_comp]
    simp [eJ, eX, Equiv.piCongrLeft_apply_apply]
  · intro J X _ f _
    let (i : PEmpty) := Fintype.ofFinite (J i)
    rw [Fintype.linearIndependent_iffₛ]
    intro c d h j
    have := congrFun h (fun i ↦ PEmpty.elim i)
    simpa [Fintype.prod_empty, Fintype.sum_unique, Subsingleton.elim (default : ∀ i, J i) j]
      using this
  · intro A _ ih J X _ f hf
    let eX : (∀ i, X i) ≃ X none × (∀ i : A, X (some i)) := Equiv.piOptionEquivProd
    apply LinearIndependent.of_comp (LinearMap.funLeft R R eX.symm)
    have ht := ih (fun i ↦ J (some i)) (fun i ↦ X (some i)) (fun i ↦ f (some i))
      (fun i ↦ hf (some i))
    have h := (linearIndependent_mul_comp_fst_snd (hf none) ht).comp
      (Equiv.piOptionEquivProd (β := J)) Equiv.piOptionEquivProd.injective
    convert h using 1
    funext j x
    rcases x with ⟨x, y⟩
    exact Fintype.prod_option (fun i ↦ f i (j i) (eX.symm (x, y) i))

/-- Products of independent families of functions in separate arguments are linearly
independent. The functions in each family may have different domains at different factors. -/
theorem linearIndependent_prod_comp_eval {R I : Type*} [CommSemiring R] [Fintype I]
    {J X : I → Type*} {f : ∀ i, J i → X i → R}
    (hf : ∀ i, LinearIndependent R (f i)) :
    LinearIndependent R (fun (j : ∀ i, J i) (x : ∀ i, X i) ↦ ∏ i, f i (j i) (x i)) := by
  classical
  rw [linearIndependent_iff_finset_linearIndependent]
  intro s
  -- A finite relation uses only the labels in these finite projections of `s`.
  let t (i : I) := s.image (fun j ↦ j i)
  let e (j : s) (i : I) : t i := ⟨j.val i, Finset.mem_image_of_mem _ j.property⟩
  have he : Function.Injective e := fun a b h ↦ Subtype.ext (funext fun i ↦
    congrArg Subtype.val (congrFun h i))
  exact (linearIndependent_prod_comp_eval_of_finite
    (J := fun i ↦ t i) (f := fun i j ↦ f i j.val)
    (fun i ↦ (hf i).comp Subtype.val Subtype.val_injective)).comp e he

end TauCeti

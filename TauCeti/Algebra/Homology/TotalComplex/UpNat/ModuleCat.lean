/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import TauCeti.Algebra.Homology.TotalComplex.Product
public import TauCeti.Algebra.Homology.TotalComplex.UpNat

/-!
# Elements of total complexes of first-quadrant bicomplexes of modules

Let `K` be a bicomplex of modules indexed by `ℕ × ℕ` with cohomological differentials. This file
describes the elements of its total complex.

* The differential on an element `x` of bidegree `(s, t)` is `d_h x + (-1)ˢ d_v x`
  (`HomologicalComplex₂.total_d_ιTotal_apply`), the elementwise form of
  `HomologicalComplex₂.ιTotal_total_d_up`.
* An element of degree `n` is a sum of elements of bidegree `(s, t)` with `s + t = n`
  (`HomologicalComplex₂.total_induction`).
* It is the sum of its components, given by the comparison map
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

/-- A property of the elements of degree `n` of the total complex which is additive holds for all of
them as soon as it holds for the elements of each bidegree `(s, t)` with `s + t = n`. -/
@[elab_as_elim]
theorem total_induction {n : ℕ} {motive : (K.total (up ℕ)).X n → Prop}
    (zero : motive 0) (add : ∀ x y, motive x → motive y → motive (x + y))
    (ι : ∀ (s t : ℕ) (h : s + t = n) (x : (K.X s).X t),
      motive ((K.ιTotal (up ℕ) s t n h).hom x)) (x : (K.total (up ℕ)).X n) : motive x := by
  let S : Submodule R ((K.total (up ℕ)).X n) :=
    ⨆ i : {i : ℕ × ℕ // i.1 + i.2 = n},
      LinearMap.range (K.ιTotal (up ℕ) i.val.1 i.val.2 n i.property).hom
  have hS : S = ⊤ := by
    rw [← S.ker_mkQ, LinearMap.ker_eq_top]
    have : ModuleCat.ofHom S.mkQ = 0 := by
      refine total.hom_ext _ fun s t h ↦ ?_
      ext x
      exact (Submodule.Quotient.mk_eq_zero _).2
        (Submodule.mem_iSup_of_mem ⟨(s, t), h⟩ ⟨x, rfl⟩)
    exact congrArg ModuleCat.Hom.hom this
  have hx : x ∈ S := hS ▸ Submodule.mem_top
  refine Submodule.iSup_induction _ (motive := motive) hx ?_ zero add
  rintro ⟨⟨s, t⟩, h⟩ _ ⟨y, rfl⟩
  exact ι s t h y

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
    · have e := congrArg (fun f ↦ f.hom x)
        (K.ιTotal_totalToTotalProduct_f_πTotalProduct_self n s t h h)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] at e
      rw [e]
    · rintro ⟨⟨s', t'⟩, h'⟩ - hne
      rw [Finset.mem_antidiagonal] at h'
      have e := congrArg (fun f ↦ f.hom x)
        (K.ιTotal_totalToTotalProduct_f_πTotalProduct_of_ne n s t s' t' h h' fun he ↦ hne ?_)
      · simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_zero,
          LinearMap.zero_apply] at e
        rw [e, map_zero]
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
        rfl
    · simp

end HomologicalComplex₂

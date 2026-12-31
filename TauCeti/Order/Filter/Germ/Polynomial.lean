/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Splits
public import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Finite

/-!
# Polynomials and germs of functions

A polynomial with coefficients in `S` evaluated at the germ of a function `f : α → T`, where the
coefficients act on germs through a ring homomorphism `S →+* (α → T)` followed by the coercion to
germs, is the germ of the pointwise evaluations (`Filter.Germ.eval₂_coeRingHom_comp_coe`).
Two polynomials whose coefficients are functions agree on germs exactly when they agree at almost
every point (`Filter.Germ.map_coeRingHom_eq_map_coeRingHom_iff`). So a polynomial over a ring of
germs splits if at almost every point it is a product of linear factors whose roots are the values
of functions with germs in that ring (`Filter.Germ.splits_of_eventually_map_eq_prod`).
-/

public section

open Polynomial

namespace Filter.Germ

/-- Evaluating a polynomial with coefficients in `S` at the germ of `f : α → T`, where the
coefficients act on germs through `u : S →+* (α → T)` followed by the coercion to germs, gives the
germ of the pointwise evaluations: at `y`, the coefficients are evaluated by `u · y`. -/
theorem eval₂_coeRingHom_comp_coe {α S T : Type*} [Semiring S] [Semiring T]
    (l : Filter α) (u : S →+* (α → T)) (P : S[X]) (f : α → T) :
    P.eval₂ ((coeRingHom l).comp u) (f : Germ l T) =
      ((fun y ↦ (P.map ((Pi.evalRingHom (fun _ : α ↦ T) y).comp u)).eval (f y) : α → T) :
        Germ l T) := by
  have heval : P.eval₂ u f =
      (fun y ↦ (P.map ((Pi.evalRingHom (fun _ : α ↦ T) y).comp u)).eval (f y)) := by
    funext y
    rw [eval_map]
    exact hom_eval₂ P u (Pi.evalRingHom (fun _ : α ↦ T) y) f
  rw [← heval, ← coe_coeRingHom, hom_eval₂]

/-- Two polynomials whose coefficients are functions have the same image over the germs exactly when
their specializations at `y` agree for almost every `y`. -/
theorem map_coeRingHom_eq_map_coeRingHom_iff {α T : Type*} [Semiring T] {l : Filter α}
    {P Q : (α → T)[X]} : P.map (coeRingHom l) = Q.map (coeRingHom l) ↔
      ∀ᶠ y in l, P.map (Pi.evalRingHom (fun _ ↦ T) y) = Q.map (Pi.evalRingHom (fun _ ↦ T) y) := by
  constructor <;> intro h
  · have hcoeff (i : ℕ) : P.coeff i =ᶠ[l] Q.coeff i := by
      simpa only [coeff_map, coe_coeRingHom, coe_eq] using congrArg (fun R ↦ R.coeff i) h
    filter_upwards [(Finset.eventually_all (P.support ∪ Q.support)).mpr fun i _ ↦ hcoeff i]
      with y hy
    ext i
    by_cases hi : i ∈ P.support ∪ Q.support
    · simpa using hy i hi
    · rw [Finset.mem_union, not_or, notMem_support_iff, notMem_support_iff] at hi
      simp [hi.1, hi.2]
  · ext i : 2
    rw [coeff_map, coeff_map, coe_coeRingHom, coe_eq]
    exact h.mono fun y hy ↦ by simpa using congrArg (fun R ↦ R.coeff i) hy

/-- Let `p` be a polynomial over a ring `A` of germs, represented by a polynomial `Q` whose
coefficients are functions. If for almost every `y` the specialization of `Q` at `y` is the product
of the linear factors `X - v i y`, for finitely many functions `v i` with germs in `A`, then `p`
splits. -/
theorem splits_of_eventually_map_eq_prod {α T : Type*} [CommRing T] {l : Filter α}
    {A : Subring (Germ l T)} {p : A[X]} {Q : (α → T)[X]}
    (hQ : p.map A.subtype = Q.map (coeRingHom l)) {ι : Type*} {s : Finset ι} {v : ι → α → T}
    (hv : ∀ i ∈ s, (v i : Germ l T) ∈ A)
    (h : ∀ᶠ y in l, Q.map (Pi.evalRingHom (fun _ ↦ T) y) = ∏ i ∈ s, (X - C (v i y))) :
    p.Splits := by
  suffices p = ∏ i : s, (X - C ⟨v i, hv i i.property⟩) by
    rw [this]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C _
  refine Polynomial.map_injective _ A.subtype_injective ?_
  have hr : (∏ i : s, (X - C (⟨v i, hv i i.property⟩ : A))).map A.subtype =
      (∏ i ∈ s, (X - C (v i))).map (coeRingHom l) := by
    simp [Polynomial.map_prod, Finset.prod_attach s fun i ↦ X - C (v i : Germ l T)]
  rw [hQ, hr, map_coeRingHom_eq_map_coeRingHom_iff]
  filter_upwards [h] with y hy
  simp [hy, Polynomial.map_prod]

end Filter.Germ

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Coalgebra.Comodule.SymmetricAlgebra.Polynomial

/-!
# Homogeneous components of polynomial functions on a comodule

Let `V` be a comodule over a commutative Hopf algebra `H`, with a finite basis `b`. The polynomial
functions on `V` form the comodule `TauCeti.Comodule.polynomial H b` on `MvPolynomial ι R`, and the
homogeneous polynomials of each degree form a subcomodule of it
(`TauCeti.Comodule.polynomialHomogeneousSubcomodule`). This file records the consequence that
taking the homogeneous component of degree `d` is a morphism of comodules: the affine group scheme
represented by `H` acts on polynomial functions by linear substitutions, which preserve degrees.

In particular a nonzero morphism of comodules into the polynomial functions has a nonzero
homogeneous component (`TauCeti.Comodule.exists_polynomialHomogeneousComponentHom_comp_ne_zero`),
which reduces questions about simple subcomodules of the polynomial functions to the homogeneous
polynomials of a single degree.

## Main declarations

* `TauCeti.Comodule.polynomialHomogeneousComponentHom`: the homogeneous component of degree `d`,
  as an endomorphism of the comodule of polynomial functions.
* `TauCeti.Comodule.exists_polynomialHomogeneousComponentHom_comp_ne_zero`: a nonzero morphism
  into the polynomial functions has a nonzero homogeneous component.
-/

public section

open Module
open scoped TensorProduct

namespace TauCeti

namespace Comodule

variable {R H V ι : Type*} [CommSemiring R] [CommSemiring H] [HopfAlgebra R H]
  [AddCommMonoid V] [Module R V] [Comodule R H V] [Fintype ι] [DecidableEq ι]

/-- The coaction of a homogeneous polynomial of degree `e` is a sum of tensors with first factor
homogeneous of degree `e`, so the degree-`d` component of the first factor keeps it when `d = e`
and kills it otherwise. -/
private theorem map_homogeneousComponent_coact_of_isHomogeneous (b : Basis ι R V) (d : ℕ) {e : ℕ}
    {f : MvPolynomial ι R} (hf : f.IsHomogeneous e) :
    letI := polynomial H b
    TensorProduct.map (MvPolynomial.homogeneousComponent d) LinearMap.id
        (coact (R := R) (C := H) f) =
      if d = e then coact (R := R) (C := H) f else 0 := by
  let _ := polynomial H b
  obtain ⟨x, hx⟩ := (polynomialHomogeneousSubcomodule H b e).coact_mem
    ((mem_polynomialHomogeneousSubcomodule b).mpr hf)
  have hcomp : MvPolynomial.homogeneousComponent d ∘ₗ
      (polynomialHomogeneousSubcomodule H b e).carrier.subtype =
        if d = e then (polynomialHomogeneousSubcomodule H b e).carrier.subtype else 0 := by
    refine LinearMap.ext fun y ↦ ?_
    have hy := MvPolynomial.homogeneousComponent_of_mem (m := d)
      ((MvPolynomial.mem_homogeneousSubmodule ..).mpr
        ((mem_polynomialHomogeneousSubcomodule b).mp y.property))
    split_ifs with h <;> simpa [h] using hy
  rw [← hx, ← LinearMap.comp_apply, ← TensorProduct.map_comp, hcomp, LinearMap.comp_id]
  split_ifs
  · rfl
  · rw [TensorProduct.map_zero_left, LinearMap.zero_apply]

variable (H) in
/-- **Taking a homogeneous component is a morphism of comodules.** The homogeneous component of
degree `d` of a polynomial function on `V`, as an endomorphism of the comodule of polynomial
functions `polynomial H b`: the coaction is by linear substitutions, which preserve degrees. -/
noncomputable def polynomialHomogeneousComponentHom (b : Basis ι R V) (d : ℕ) :
    letI := polynomial H b
    Hom R H (MvPolynomial ι R) (MvPolynomial ι R) :=
  letI := polynomial H b
  { toLinearMap := MvPolynomial.homogeneousComponent d
    map_coact := by
      refine LinearMap.ext fun f ↦ ?_
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      conv_lhs => rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum]
      simp_rw [map_homogeneousComponent_coact_of_isHomogeneous b d
        (MvPolynomial.homogeneousComponent_isHomogeneous _ f)]
      rw [Finset.sum_ite_eq]
      split_ifs with hd
      · rfl
      · rw [MvPolynomial.homogeneousComponent_eq_zero d f (by simpa using hd), map_zero] }

/-- The morphism `polynomialHomogeneousComponentHom` takes the homogeneous component. -/
@[simp]
theorem polynomialHomogeneousComponentHom_apply (b : Basis ι R V) (d : ℕ)
    (f : MvPolynomial ι R) :
    letI := polynomial H b
    polynomialHomogeneousComponentHom H b d f = MvPolynomial.homogeneousComponent d f :=
  (rfl)

/-- **A nonzero morphism into the polynomial functions has a nonzero homogeneous component.** -/
theorem exists_polynomialHomogeneousComponentHom_comp_ne_zero (b : Basis ι R V) {M : Type*}
    [AddCommMonoid M] [Module R M] [Comodule R H M]
    {g : letI := polynomial H b; Hom R H M (MvPolynomial ι R)}
    (hg : letI := polynomial H b; g ≠ 0) :
    letI := polynomial H b
    ∃ d, (polynomialHomogeneousComponentHom H b d).comp g ≠ 0 := by
  let _ := polynomial H b
  by_contra! h
  refine hg (Hom.ext fun m ↦ ?_)
  rw [Hom.zero_apply, ← MvPolynomial.sum_homogeneousComponent (g m)]
  refine Finset.sum_eq_zero fun d _ ↦ ?_
  have hd := congrArg (fun p : Hom R H M (MvPolynomial ι R) ↦ p m) (h d)
  simpa using hd

end Comodule

end TauCeti

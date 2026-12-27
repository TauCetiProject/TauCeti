/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.SeparableClosure
public import TauCeti.FieldTheory.Separable.AlgHom

/-!
# The relative separable closure

For a separable `F`-algebra `A`, the inclusion of the relative separable closure of `F` in
`E` induces a bijection on algebra maps from `A`. Its inverse changes only the codomain.
For example an embedding of a finite extension of `ℚ_p` into an algebraic closure of
`ℚ_p` labels the same map into the separable closure used for the absolute Galois group.

The direction of `TauCeti.separableClosure.algHomEquiv` follows `normalClosure.algHomEquiv`.

## Roots of `X ^ N - t X - b` lie in the separable closure

Let `L / K` be a field extension and `N` a natural number that is zero in `K`, as `N = p ^ n` is
in characteristic `p`. For `t ∈ K` nonzero and `b ∈ L` separable over `K`, the polynomial
`X ^ N - t X - b` has derivative `-t`, a unit, so it is separable over the separable closure of
`K` in `L`. Its roots in `L` are therefore separable over `K`.

This is the step that perturbs a purely inseparable element `a`, with `a ^ N` separable, into
nearby separable elements.
-/

public section

section

variable {F A E : Type*} [Field F] [Ring A] [Algebra F A] [Algebra.IsSeparable F A]
  [Field E] [Algebra F E]

/-- Algebra maps from a separable algebra factor uniquely through the relative separable
closure. The source need not be a field and the maps need not be injective. -/
def TauCeti.separableClosure.algHomEquiv :
    (A →ₐ[F] separableClosure F E) ≃ (A →ₐ[F] E) where
  toFun := (separableClosure F E).val.comp
  invFun f := f.codRestrict _ fun x ↦
    mem_separableClosure_iff.mpr (IsSeparable.algHom f (Algebra.IsSeparable.isSeparable F x))

open TauCeti.separableClosure

/-- The forward equivalence is composition with the inclusion. -/
theorem AlgHom.separableClosureAlgHomEquiv_apply (f : A →ₐ[F] separableClosure F E) :
    algHomEquiv f = (separableClosure F E).val.comp f :=
  (rfl)

@[simp]
theorem AlgHom.separableClosureAlgHomEquiv_apply_apply
    (f : A →ₐ[F] separableClosure F E) (x : A) :
    algHomEquiv f x = (f x : E) :=
  (rfl)

/-- The lift factors the original map through the separable closure. -/
@[simp]
theorem AlgHom.val_comp_separableClosureAlgHomEquiv_symm (f : A →ₐ[F] E) :
    (separableClosure F E).val.comp (algHomEquiv.symm f) = f :=
  (rfl)

@[simp]
theorem AlgHom.coe_separableClosureAlgHomEquiv_symm_apply (f : A →ₐ[F] E) (x : A) :
    (algHomEquiv.symm f x : E) = f x :=
  (rfl)

/-- Restricting a label along an algebra map commutes with changing its codomain. -/
theorem AlgHom.separableClosureAlgHomEquiv_symm_comp
    {B : Type*} [Ring B] [Algebra F B] [Algebra.IsSeparable F B]
    (f : A →ₐ[F] E) (g : B →ₐ[F] A) :
    algHomEquiv.symm (f.comp g) = (algHomEquiv.symm f).comp g :=
  (rfl)

/-- Transporting a label by a field isomorphism acts on its factorization by the induced
isomorphism of relative separable closures. -/
theorem AlgEquiv.separableClosureAlgHomEquiv_symm_comp
    {K : Type*} [Field K] [Algebra F K]
    (e : E ≃ₐ[F] K) (f : A →ₐ[F] E) :
    algHomEquiv.symm (e.toAlgHom.comp f) =
      e.separableClosure.toAlgHom.comp (algHomEquiv.symm f) :=
  (rfl)

end

open Polynomial

namespace TauCeti

/-- In an extension `L` of a field `K`, a root of `X ^ N - t X - b`, for `N` zero in `K`, `t ∈ K`
nonzero and `b` separable over `K`, is separable over `K`. -/
theorem mem_separableClosure_of_pow_sub_mul_sub_eq_zero {K L : Type*} [Field K] [Field L]
    [Algebra K L] {N : ℕ} (hN : (N : K) = 0) {t : K} (ht : t ≠ 0) {b y : L}
    (hb : b ∈ separableClosure K L) (hy : y ^ N - algebraMap K L t * y - b = 0) :
    y ∈ separableClosure K L := by
  set E := separableClosure K L
  set c := algebraMap K E t
  have hc : c ≠ 0 := (_root_.map_ne_zero _).2 ht
  let g : E[X] := X ^ N - C c * X - C ⟨b, hb⟩
  have hNE : (N : E) = 0 := by simpa using congr(algebraMap K E $hN)
  have hg : g.Separable := by
    simpa [g, sub_eq_add_neg] using
      separable_C_mul_X_pow_add_C_mul_X_add_C (1 : E) (-c) (-⟨b, hb⟩) hNE hc.isUnit.neg
  have hgy : aeval y g = 0 := by simpa [g, c] using hy
  have hsep : IsSeparable E y := hg.of_dvd (minpoly.dvd E y hgy)
  exact mem_separableClosure_iff.2 (IsSeparable.of_algebra_isSeparable_of_isSeparable K hsep)

end TauCeti

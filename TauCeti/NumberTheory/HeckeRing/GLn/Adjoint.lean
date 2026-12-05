/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.DoubleCoset.Inv
public import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring

/-!
# Adjoints of spherical Hecke operators over `ℂ`

Let `O : ValuationSubring F` be a valuation subring of a field `F`, and let
`K = HeckeRing.GLn.integralGL O F n` be the subgroup of `O`-integral matrices in `GL n F`.
For a complex-valued function `f` on `GL n F`, its adjoint function is
`f* g = conj (f g⁻¹)` (`HeckeRing.GLn.heckeStar`). We establish:

* `Subgroup.IsHeckeFunction.heckeStar_integralGL`: the adjoint of a Hecke function for
  `integralGL O F n` is again a Hecke function; this is the case `σ = conj` of the dual
  of `Subgroup.IsHeckeFunction.dual_integralGL`.
* `HeckeRing.GLn.heckeStar_heckeStar`: the adjoint is an involution, `(f*)* = f`.
* `HeckeRing.GLn.heckeStar_indicator_doubleCoset`: the adjoint of the indicator function
  of the double coset `K g K` is the indicator function of `K g⁻¹ K`. This is the
  specialization to `K = integralGL O F n` of `DoubleCoset.indicator_doubleCoset_star_inv`,
  the same identity for a subgroup of an arbitrary group.
* `Subgroup.IsHeckeFunction.heckeOp_adjoint_heckeStar_integralGL`: for a representation
  `π` of `GL n F` over `ℂ` and a `π`-invariant sesquilinear form `B` on its space,
  conjugate-linear in the first variable, the Hecke operator of `f*` is the adjoint of
  the Hecke operator of `f` on `K`-fixed vectors:
  `B (π.heckeOp K f v) v' = B v (π.heckeOp K f* v')`. For `B` hermitian this is the
  adjoint formula for spherical Hecke operators on fixed vectors.

## References

* J. Tits, *Reductive groups over local fields*, Automorphic Forms, Representations and
  L-Functions, Proc. Sympos. Pure Math. 33 (1979), §3.3.3.
* T. Tamagawa, *On the ζ-functions of a division algebra*, Ann. of Math. **77** (1963),
  387–405.
-/

public section

noncomputable section

open Matrix Matrix.GeneralLinearGroup HeckeRing.GLn

universe u

/-- The adjoint function `f*` of a complex-valued function `f` on `GL n F`:
`f* g = conj (f g⁻¹)`. -/
def HeckeRing.GLn.heckeStar {n : Type u} [Fintype n] [DecidableEq n] {F : Type*} [Field F]
    (f : GL n F → ℂ) : GL n F → ℂ :=
  fun g ↦ star (f g⁻¹)

@[simp]
theorem HeckeRing.GLn.heckeStar_apply {n : Type u} [Fintype n] [DecidableEq n] {F : Type*}
    [Field F] (f : GL n F → ℂ) (g : GL n F) :
    HeckeRing.GLn.heckeStar f g = star (f g⁻¹) := by
  simp only [HeckeRing.GLn.heckeStar]

/-- The adjoint is an involution: `(f*)* = f`. -/
@[simp]
theorem HeckeRing.GLn.heckeStar_heckeStar {n : Type u} [Fintype n] [DecidableEq n]
    {F : Type*} [Field F] (f : GL n F → ℂ) :
    HeckeRing.GLn.heckeStar (HeckeRing.GLn.heckeStar f) = f := by
  funext g
  simp [HeckeRing.GLn.heckeStar]

/-- The conjugate-inversion of the indicator function of a double coset `K g K`, for a
subgroup `K` of an arbitrary group, is the indicator function of the double coset
`K g⁻¹ K`. The membership step is `DoubleCoset.inv_mem_doubleCoset_inv_iff`. -/
theorem DoubleCoset.indicator_doubleCoset_star_inv {G : Type*} [Group G] (K : Subgroup G)
    (g : G) :
    (fun x ↦ star ((DoubleCoset.doubleCoset g (K : Set G) K).indicator (1 : G → ℂ) x⁻¹)) =
      (DoubleCoset.doubleCoset g⁻¹ (K : Set G) K).indicator (1 : G → ℂ) := by
  classical
  funext x
  have hmem : x⁻¹ ∈ DoubleCoset.doubleCoset g (K : Set G) K ↔
      x ∈ DoubleCoset.doubleCoset g⁻¹ (K : Set G) K := by
    have h := DoubleCoset.inv_mem_doubleCoset_inv_iff (Γ₁ := K) (Γ₂ := K) (g := g⁻¹) (x := x)
    simpa using h
  by_cases hx : x ∈ DoubleCoset.doubleCoset g⁻¹ (K : Set G) K
  · rw [Set.indicator_of_mem (hmem.2 hx), Set.indicator_of_mem hx]
    simp
  · rw [Set.indicator_of_notMem (fun h ↦ hx (hmem.1 h)), Set.indicator_of_notMem hx]
    simp

section GLnValuation

variable {n : Type u} [Fintype n] [DecidableEq n]

/-- The adjoint function of a Hecke function, as a function, is the dual of
`Subgroup.IsHeckeFunction.dual_integralGL` at `σ = conj`. -/
theorem HeckeRing.GLn.heckeStar_eq_dual {F : Type*} [Field F] (f : GL n F → ℂ) :
    HeckeRing.GLn.heckeStar f = fun g ↦ (starRingEnd ℂ) (f g⁻¹) :=
  funext fun g ↦ by simp [HeckeRing.GLn.heckeStar]

/-- The adjoint `f*` of a Hecke function for `(GL n F, integralGL O F n)` over `ℂ` is
again a Hecke function. -/
theorem Subgroup.IsHeckeFunction.heckeStar_integralGL {F : Type*} [Field F]
    (O : ValuationSubring F) {f : GL n F → ℂ}
    (hf : (integralGL O F n).IsHeckeFunction f) :
    (integralGL O F n).IsHeckeFunction (HeckeRing.GLn.heckeStar f) := by
  rw [HeckeRing.GLn.heckeStar_eq_dual]
  exact hf.dual_integralGL O (starRingEnd ℂ)

/-- **Adjointness of spherical Hecke operators over `ℂ`.** Let `O` be a valuation subring
of the field `F`, `π` a representation of `GL n F` over `ℂ` on `W`, and
`B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ` a `π`-invariant sesquilinear form, conjugate-linear
in the first variable. For a Hecke function `f` for `integralGL O F n` and
`integralGL O F n`-fixed vectors `v, v'`, the Hecke operator of the adjoint function
`f* g = conj (f g⁻¹)` is the adjoint of the Hecke operator of `f`:
`B (π.heckeOp K f v) v' = B v (π.heckeOp K f* v')`. -/
theorem Subgroup.IsHeckeFunction.heckeOp_adjoint_heckeStar_integralGL {W F : Type*}
    [AddCommMonoid W] [Module ℂ W] [Field F] (O : ValuationSubring F) {f : GL n F → ℂ}
    (hf : (integralGL O F n).IsHeckeFunction f)
    {π : Representation ℂ (GL n F) W}
    (B : W →ₛₗ[starRingEnd ℂ] W →ₗ[ℂ] ℂ) {v v' : W}
    (hv : ∀ k ∈ integralGL O F n, π k v = v)
    (hv' : ∀ k ∈ integralGL O F n, π k v' = v')
    (hB : ∀ (g : GL n F) (x y : W), B (π g x) (π g y) = B x y) :
    B (π.heckeOp (integralGL O F n) f v) v' =
      B v (π.heckeOp (integralGL O F n) (HeckeRing.GLn.heckeStar f) v') := by
  rw [HeckeRing.GLn.heckeStar_eq_dual]
  exact hf.heckeOp_adjoint_integralGL O B hv hv' hB

/-- The adjoint of the indicator function of the double coset `K g K`, for
`K = integralGL O F n`, is the indicator function of the double coset `K g⁻¹ K`. -/
theorem HeckeRing.GLn.heckeStar_indicator_doubleCoset {F : Type*} [Field F]
    (O : ValuationSubring F) (g : GL n F) :
    HeckeRing.GLn.heckeStar
        ((DoubleCoset.doubleCoset g ((integralGL O F n : Subgroup (GL n F)) : Set (GL n F))
          (integralGL O F n)).indicator (1 : GL n F → ℂ)) =
      (DoubleCoset.doubleCoset g⁻¹ ((integralGL O F n : Subgroup (GL n F)) : Set (GL n F))
        (integralGL O F n)).indicator (1 : GL n F → ℂ) := by
  funext x
  rw [HeckeRing.GLn.heckeStar_apply]
  exact congrFun (DoubleCoset.indicator_doubleCoset_star_inv (integralGL O F n) g) x

end GLnValuation

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.LinearAlgebra.TensorProduct.Pi

/-!
# Polynomial annihilation of base-changed endomorphisms

Let `R₀` be a commutative ring, `B` a flat commutative `R₀`-algebra, and `T`, `S i` (`i : κ`, `κ`
finite) modules over `R₀` carrying compatible actions of coefficient semirings `R'`, `R` related by
a ring homomorphism `φ : R' →+* R`. Scalar multiplication on the second factor of `B ⊗[R₀] T`
induces the `R₀`-algebra homomorphism
`(Module.End.baseChangeHom R₀ B T).comp (Algebra.lsmul R₀ R₀ T)` into
`Module.End B (B ⊗[R₀] T)`.

This file establishes that polynomial annihilation of `B`-linear endomorphisms is reflected by
jointly injective families of intertwining maps, and in particular by base-changed finite jointly
injective families of `φ`-semilinear maps:

* `AddMonoidHom.map_eval₂_apply`: an additive map intertwining endomorphisms `β`, `β'` and
  coefficient actions `c'`, `c ∘ φ` intertwines `Polynomial.eval₂ c' β Q` with
  `Polynomial.eval₂ c β' (Q.map φ)`.
* `Polynomial.eval₂_eq_zero_of_jointly_injective`: a jointly injective family of such additive
  maps reflects `Polynomial.eval₂ c' β Q = 0`.
* `LinearMap.baseChange_jointly_injective_of_flat`: over a flat `R₀`-algebra `B`, base change
  preserves joint injectivity of any finite family of `R₀`-linear maps.
* `Polynomial.eval₂_baseChange_eq_zero_of_jointly_injective`: combining the above, if a finite
  jointly injective family of `φ`-semilinear maps `f i : T →ₗ[R₀] S i` base-changes to maps
  intertwining `β` with `β' i`, and `Q.map φ` annihilates `β' i` for every `i`, then `Q`
  annihilates `β`.

## References

* J.-M. Fontaine, *Représentations ℓ-adiques potentiellement semi-stables*, Astérisque 223 (1994),
  Exp. VIII.
* Adapted and generalized from `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC), file `src/Lib/PadicHodge/Crystalline/Regularity.lean`
  (`New.Period.IsKilledBy.of_jointly_injective`).
-/

public section

open scoped TensorProduct

section PolynomialIntertwine

variable {R' R B M : Type*} [Semiring R'] [Semiring R] [Semiring B] [AddCommMonoid M] [Module B M]

/-- An additive map intertwining two endomorphisms `β`, `β'` and their coefficient actions `c'`,
`c ∘ φ` intertwines `Polynomial.eval₂ c' β Q` with `Polynomial.eval₂ c β' (Q.map φ)`. -/
theorem AddMonoidHom.map_eval₂_apply {B' N : Type*} [Semiring B'] [AddCommMonoid N] [Module B' N]
    {φ : R' →+* R} {c' : R' →+* Module.End B M} {c : R →+* Module.End B' N}
    {β : Module.End B M} {β' : Module.End B' N} (ψ : M →+ N)
    (hβ : ∀ x : M, ψ (β x) = β' (ψ x)) (hc : ∀ a x, ψ (c' a x) = c (φ a) (ψ x))
    (Q : Polynomial R') (x : M) :
    ψ (Polynomial.eval₂ c' β Q x) = Polynomial.eval₂ c β' (Q.map φ) (ψ x) := by
  induction Q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add, Polynomial.map_add, LinearMap.add_apply, map_add, hp, hq]
  | monomial n a =>
    have hpow (k : ℕ) : ∀ y : M, ψ ((β ^ k) y) = (β' ^ k) (ψ y) := by
      induction k with
      | zero => intro y; simp
      | succ k ih => intro y; simp only [pow_succ', mul_apply_eq_comp, hβ, ih]
    simp only [Polynomial.eval₂_monomial, Polynomial.map_monomial, mul_apply_eq_comp, hc, hpow]

/-- If a jointly injective family of additive maps `ψ i : M →+ N i` intertwines `(c', β)` with
`(c i ∘ φ, β' i)` and `Q.map φ` annihilates `(c i, β' i)` for every `i`, then `Q` annihilates
`(c', β)`. -/
theorem Polynomial.eval₂_eq_zero_of_jointly_injective {κ : Sort*} {B' N : κ → Type*}
    [∀ i, Semiring (B' i)] [∀ i, AddCommMonoid (N i)] [∀ i, Module (B' i) (N i)]
    {φ : R' →+* R} {c' : R' →+* Module.End B M} {c : ∀ i, R →+* Module.End (B' i) (N i)}
    {β : Module.End B M} {β' : ∀ i, Module.End (B' i) (N i)}
    (ψ : ∀ i, M →+ N i) (hinj : ∀ x : M, (∀ i, ψ i x = 0) → x = 0)
    (hβ : ∀ i x, ψ i (β x) = β' i (ψ i x)) (hc : ∀ i a x, ψ i (c' a x) = c i (φ a) (ψ i x))
    {Q : Polynomial R'} (hQ : ∀ i, Polynomial.eval₂ (c i) (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂ c' β Q = 0 :=
  LinearMap.ext fun x ↦ hinj _ fun i ↦ by
    rw [AddMonoidHom.map_eval₂_apply (ψ i) (hβ i) (hc i), hQ i, LinearMap.zero_apply]

end PolynomialIntertwine

section FlatBaseChange

variable {R₀ B T κ : Type*} {S : κ → Type*} [CommRing R₀] [CommRing B] [Algebra R₀ B]
  [Module.Flat R₀ B] [AddCommGroup T] [Module R₀ T] [Finite κ]
  [∀ i, AddCommGroup (S i)] [∀ i, Module R₀ (S i)]

/-- Over a flat `R₀`-algebra `B`, base change preserves joint injectivity of any finite family of
`R₀`-linear maps `f i : T →ₗ[R₀] S i`. -/
theorem LinearMap.baseChange_jointly_injective_of_flat (f : ∀ i : κ, T →ₗ[R₀] S i)
    (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0)
    {x : B ⊗[R₀] T} (hx : ∀ i : κ, (f i).baseChange B x = 0) : x = 0 := by
  classical
  cases nonempty_fintype κ
  have hpi : Function.Injective (LinearMap.pi f) :=
    (injective_iff_map_eq_zero _).mpr fun t ht ↦ hinj t fun i ↦ congrFun ht i
  apply Module.Flat.lTensor_preserves_injective_linearMap (LinearMap.pi f) hpi
  rw [map_zero]
  apply (TensorProduct.piRight R₀ B B S).injective
  rw [map_zero]
  ext i
  have hcomp (y : B ⊗[R₀] T) :
      TensorProduct.piRight R₀ B B S ((LinearMap.pi f).lTensor B y) i =
        (f i).baseChange B y := by
    induction y with
    | tmul b t => simp
    | add y₁ y₂ hy₁ hy₂ => rw [map_add, map_add, Pi.add_apply, map_add, hy₁, hy₂]
  simpa only [hcomp, Pi.zero_apply] using hx i

/-- Over a flat `R₀`-algebra `B`, let `f i : T →ₗ[R₀] S i` (`i : κ`, `κ` finite) be a jointly
injective family of `φ`-semilinear maps for `φ : R' →+* R`. If `(f i).baseChange B` intertwines
`β` with `β' i` and `Q.map φ` annihilates `β' i` for every `i`, then `Q` annihilates `β`. -/
theorem Polynomial.eval₂_baseChange_eq_zero_of_jointly_injective {R' R : Type*}
    [Semiring R'] [Semiring R] [Algebra R₀ R'] [Algebra R₀ R]
    [Module R' T] [IsScalarTower R₀ R' T] [∀ i, Module R (S i)] [∀ i, IsScalarTower R₀ R (S i)]
    {φ : R' →+* R} (f : ∀ i : κ, T →ₗ[R₀] S i) (hinj : ∀ x : T, (∀ i, f i x = 0) → x = 0)
    (hφ : ∀ i a x, f i (a • x) = φ a • f i x)
    {β : Module.End B (B ⊗[R₀] T)} {β' : ∀ i, Module.End B (B ⊗[R₀] S i)}
    (hβ : ∀ i x, (f i).baseChange B (β x) = β' i ((f i).baseChange B x)) {Q : Polynomial R'}
    (hQ : ∀ i, Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B (S i)).toRingHom.comp (Algebra.lsmul R₀ R₀ (S i)).toRingHom)
      (β' i) (Q.map φ) = 0) :
    Polynomial.eval₂
      ((Module.End.baseChangeHom R₀ B T).toRingHom.comp (Algebra.lsmul R₀ R₀ T).toRingHom)
      β Q = 0 := by
  refine Polynomial.eval₂_eq_zero_of_jointly_injective
    (fun i ↦ ((f i).baseChange B).toAddMonoidHom)
    (fun x hx ↦ LinearMap.baseChange_jointly_injective_of_flat f hinj hx) hβ (fun i a y ↦ ?_) hQ
  induction y with
  | tmul b t => simp [Module.End.baseChangeHom, AlgHom.ofLinearMap, LinearMap.baseChangeHom, hφ]
  | add y₁ y₂ hy₁ hy₂ =>
    simp only [LinearMap.toAddMonoidHom_coe, map_add] at hy₁ hy₂ ⊢; rw [hy₁, hy₂]

end FlatBaseChange

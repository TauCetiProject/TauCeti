/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.RingTheory.MvPolynomial.AlgHom
import Mathlib.FieldTheory.Galois.Infinite
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.RingTheory.Multiplicity

/-!
# Products of conjugate linear forms

Let `b` be a basis of a field `E` over a field `K` indexed by a finite type `ι`, and let `L` be a
field extension of `K`. Each `K`-algebra map `σ : E →ₐ[K] L` gives the linear form
`∑ j, C (σ (b j)) * X j` in `MvPolynomial ι L` (see `TauCeti.RingTheory.MvPolynomial.AlgHom`).
When `E / K` is separable and `L` contains a normal closure of `E`, the product of these forms over
all `σ` is the norm form of `E / K`. Under the same condition, products of their powers are the
determinant polynomials of modules over `E ⊗ L` with `L`-coefficients.

For a normal extension `L / K`, this file shows that such a product of powers has coefficients in
`K` only when the exponents are constant. This is the step that makes a determinant condition with
coefficients in the base field constant along the orbits of the Galois group.

## Main results

* `Module.Basis.forall_map_prod_pow_eq_self_iff`: for `L / K` normal,
  `∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ` is fixed by all `K`-algebra automorphisms of `L` if and
  only if `a` is constant.
* `Module.Basis.forall_eq_of_coeff_prod_pow_mem_range`: for `L / K` normal, if
  `∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ` has all coefficients in `K`, then `a` is constant.
* `Module.Basis.coeff_prod_pow_mem_range_iff`: for `L / K` Galois, this holds exactly when `a`
  is constant.

## References

* R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math. Soc. 5
  (1992), §5, for the determinant condition.
* S. Bijakowski, *Classicité de formes modulaires surconvergentes*, arXiv:1212.2035v2, §5.1 and
  Proposition 5.8, for the constancy of the exponents along an orbit.
-/

public section

open MvPolynomial

namespace Module.Basis

variable {ι K E L : Type*} [Fintype ι]

section Fields

variable [Field K] [Field E] [Algebra K E] [Field L] [Algebra K L] [Fintype (E →ₐ[K] L)]

/-- **Invariant products of conjugate linear forms.** Let `L / K` be normal and `a` a function
on the `K`-embeddings of the field `E` into `L`. Then every `K`-algebra automorphism of `L` fixes
`∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ` if and only if `a σ = a τ` for all `σ` and `τ`. -/
theorem forall_map_prod_pow_eq_self_iff [Normal K L] (b : Basis ι K E)
    {a : (E →ₐ[K] L) → ℕ} : (∀ g : L ≃ₐ[K] L,
      map (g : L →+* L) (∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ) =
        ∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ) ↔ ∀ σ τ, a σ = a τ := by
  refine ⟨fun h σ τ ↦ ?_, fun ha ↦ b.map_prod_pow_eq_self_of_forall_eq ha⟩
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) σ τ
  have hP := h g
  simp only [map_prod, map_pow, b.map_sum_C_mul_X_smul] at hP
  rw [← Equiv.prod_comp (MulAction.toPerm g⁻¹)] at hP
  simp only [MulAction.toPerm_apply, smul_inv_smul] at hP
  have hp (τ : E →ₐ[K] L) : Prime (∑ j, C (τ (b j)) * X j : MvPolynomial ι L) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (b.irreducible_sum_C_mul_X τ)
  have he (e : (E →ₐ[K] L) → ℕ) : emultiplicity (∑ j, C ((g • σ) (b j)) * X j : MvPolynomial ι L)
      (∏ τ, (∑ j, C (τ (b j)) * X j) ^ e τ) = e (g • σ) :=
    Prime.emultiplicity_prod_pow (f := fun τ : E →ₐ[K] L ↦ ∑ j, C (τ (b j)) * X j)
      (hp (g • σ)) (Finset.mem_univ _) (fun _ _ hne hd ↦ hne (b.sum_C_mul_X_dvd_iff.mp hd).symm) e
  have h1 := congrArg (emultiplicity (∑ j, C ((g • σ) (b j)) * X j)) hP
  rw [he, he, inv_smul_smul, Nat.cast_inj] at h1
  exact h1

/-- **Constant exponents.** Let `L / K` be normal and `a` a function on the `K`-embeddings of the
field `E` into `L`. If `∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ` has all coefficients in `K`, then
`a σ = a τ` for all `σ` and `τ`. -/
theorem forall_eq_of_coeff_prod_pow_mem_range [Normal K L] (b : Basis ι K E)
    {a : (E →ₐ[K] L) → ℕ} (h : ∀ m, (∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ).coeff m ∈
      Set.range (algebraMap K L)) : ∀ σ τ, a σ = a τ :=
  b.forall_map_prod_pow_eq_self_iff.mp fun g ↦ MvPolynomial.ext _ _ fun m ↦ by
    obtain ⟨x, hx⟩ := h m
    rw [coeff_map, ← hx]
    exact g.commutes x

/-- **Galois-rational products of conjugate linear forms.** Let `L / K` be Galois and `a` a
function on the `K`-embeddings of the field `E` into `L`. Then
`∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ` has all coefficients in `K` if and only if `a` is
constant. -/
theorem coeff_prod_pow_mem_range_iff [IsGalois K L] (b : Basis ι K E)
    {a : (E →ₐ[K] L) → ℕ} : (∀ m, (∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ).coeff m ∈
      Set.range (algebraMap K L)) ↔ ∀ σ τ, a σ = a τ := by
  refine ⟨b.forall_eq_of_coeff_prod_pow_mem_range, fun ha m ↦ ?_⟩
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun g ↦ ?_
  exact (coeff_map (g : L →+* L) _ m).symm.trans
    (congrArg (fun p : MvPolynomial ι L ↦ p.coeff m) (b.map_prod_pow_eq_self_of_forall_eq ha g))

end Fields

end Module.Basis

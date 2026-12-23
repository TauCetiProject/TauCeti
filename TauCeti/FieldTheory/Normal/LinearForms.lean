/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Basic
public import TauCeti.Algebra.GroupAction.AlgHom
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
import TauCeti.Algebra.BigOperators.Associated
import TauCeti.FieldTheory.Normal.Embeddings

/-!
# Products of conjugate linear forms

Let `b` be a basis of a `K`-algebra `E` indexed by a finite type `ι`, and let `L` be a field. Each
`K`-algebra map `σ : E →ₐ[K] L` gives the linear form `∑ j, C (σ (b j)) * X j` in
`MvPolynomial ι L`. Its value at the coordinates of `x : E` is `σ x`. For a field `E`, the product
of these forms over all `σ` is the norm form of `E / K`, and products of their powers are the
determinant polynomials of modules over `E ⊗ L` with `L`-coefficients.

This file shows that such a product of powers has coefficients in `K` only when the exponents are
constant: the forms are irreducible and pairwise not associated, and an automorphism `g` of `L`
sends the form of `σ` to the form of `g • σ`. This is the step that makes a determinant condition
with coefficients in the base field constant along the orbits of the Galois group.

## Main results

* `Module.Basis.eval_repr_sum_C_mul_X`: the form of `σ` takes the value `σ x` at the coordinates
  of `x`.
* `Module.Basis.irreducible_sum_C_mul_X`: the form of `σ` is irreducible.
* `Module.Basis.sum_C_mul_X_dvd_iff`: the form of `σ` divides the form of `τ` only if `σ = τ`.
* `Module.Basis.map_sum_C_mul_X`: an automorphism `g` of `L` sends the form of `σ` to the form of
  `g • σ`.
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

section Semiring

variable {ι K E L : Type*} [Fintype ι] [CommSemiring K] [Semiring E] [Algebra K E] [Field L]
  [Algebra K L]

/-- The linear form `∑ j, C (σ (b j)) * X j` takes the value `σ x` at the coordinates of `x`
in the basis `b`. -/
theorem eval_repr_sum_C_mul_X (b : Basis ι K E) (σ : E →ₐ[K] L) (x : E) :
    eval (fun j ↦ algebraMap K L (b.repr x j)) (∑ j, C (σ (b j)) * X j) = σ x := by
  conv_rhs => rw [← b.sum_repr x]
  simp [Algebra.smul_def, mul_comm]

/-- The linear form `∑ j, C (σ (b j)) * X j` is not zero. -/
theorem sum_C_mul_X_ne_zero (b : Basis ι K E) (σ : E →ₐ[K] L) :
    (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) ≠ 0 := fun h ↦ by
  simpa [h] using b.eval_repr_sum_C_mul_X σ 1

/-- The linear form `∑ j, C (σ (b j)) * X j` is irreducible. -/
theorem irreducible_sum_C_mul_X (b : Basis ι K E) (σ : E →ₐ[K] L) :
    Irreducible (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) := by
  have hne := b.sum_C_mul_X_ne_zero σ
  refine irreducible_of_totalDegree_eq_one ?_ fun r hr ↦ ?_
  · exact (IsHomogeneous.sum _ _ _ fun j _ ↦
      (isHomogeneous_C _ _).mul (isHomogeneous_X L j)).totalDegree hne
  · obtain ⟨m, hm⟩ := ne_zero_iff.mp hne
    exact isUnit_iff_ne_zero.mpr fun hr0 ↦ hm (zero_dvd_iff.mp (hr0 ▸ hr m))

/-- The linear form of `σ` divides the linear form of `τ` if and only if `σ = τ`. -/
theorem sum_C_mul_X_dvd_iff (b : Basis ι K E) {σ τ : E →ₐ[K] L} :
    (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) ∣ ∑ j, C (τ (b j)) * X j ↔ σ = τ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
  obtain ⟨u, hu⟩ :=
    (b.irreducible_sum_C_mul_X σ).associated_of_dvd (b.irreducible_sum_C_mul_X τ) h
  obtain ⟨r, -, hr⟩ := isUnit_iff_eq_C_of_isReduced.mp u.isUnit
  have key (x : E) : σ x * r = τ x := by
    have := congrArg (eval fun j ↦ algebraMap K L (b.repr x j)) hu
    rwa [map_mul, eval_repr_sum_C_mul_X, eval_repr_sum_C_mul_X, hr, eval_C] at this
  have hr1 : r = 1 := by simpa using key 1
  exact AlgHom.ext fun x ↦ by simpa [hr1] using key x

/-- An automorphism `g` of `L` sends the linear form of `σ` to the linear form of `g • σ`. -/
theorem map_sum_C_mul_X (b : Basis ι K E) (σ : E →ₐ[K] L) (g : L ≃ₐ[K] L) :
    map (g : L →+* L) (∑ j, C (σ (b j)) * X j) = ∑ j, C ((g • σ) (b j)) * X j := by
  simp [AlgEquiv.smul_algHom_apply]

end Semiring

variable {ι K E L : Type*} [Fintype ι] [Field K] [Field E] [Algebra K E] [Field L]
  [Algebra K L] [Fintype (E →ₐ[K] L)]

/-- **Constant exponents.** Let `L / K` be normal and `a` a function on the `K`-embeddings of the
field `E` into `L`. If `∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ` has all coefficients in `K`, then
`a σ = a τ` for all `σ` and `τ`. -/
theorem forall_eq_of_coeff_prod_pow_mem_range [Normal K L] (b : Basis ι K E)
    {a : (E →ₐ[K] L) → ℕ} (h : ∀ m, (∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ).coeff m ∈
      Set.range (algebraMap K L)) (σ τ : E →ₐ[K] L) : a σ = a τ := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq (L ≃ₐ[K] L) σ τ
  have hP : map (g : L →+* L) (∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ) =
      ∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ := MvPolynomial.ext _ _ fun m ↦ by
    obtain ⟨x, hx⟩ := h m
    rw [coeff_map, ← hx]
    exact g.commutes x
  simp only [map_prod, map_pow, b.map_sum_C_mul_X] at hP
  rw [← Equiv.prod_comp (MulAction.toPerm g⁻¹)] at hP
  simp only [MulAction.toPerm_apply, smul_inv_smul] at hP
  have hp (τ : E →ₐ[K] L) : Prime (∑ j, C (τ (b j)) * X j : MvPolynomial ι L) :=
    UniqueFactorizationMonoid.irreducible_iff_prime.mp (b.irreducible_sum_C_mul_X τ)
  have he (e : (E →ₐ[K] L) → ℕ) : emultiplicity (∑ j, C ((g • σ) (b j)) * X j : MvPolynomial ι L)
      (∏ τ, (∑ j, C (τ (b j)) * X j) ^ e τ) = e (g • σ) :=
    Finset.emultiplicity_prod_pow_of_pairwise_not_dvd (fun τ _ ↦ hp τ)
      (fun _ _ _ _ hne hd ↦ hne (b.sum_C_mul_X_dvd_iff.mp hd)) e (Finset.mem_univ _)
  have h1 := congrArg (emultiplicity (∑ j, C ((g • σ) (b j)) * X j)) hP
  rw [he, he, inv_smul_smul, Nat.cast_inj] at h1
  exact h1

/-- **Galois-rational products of conjugate linear forms.** Let `L / K` be Galois and `a` a
function on the `K`-embeddings of the field `E` into `L`. Then
`∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ` has all coefficients in `K` if and only if `a` is
constant. -/
theorem coeff_prod_pow_mem_range_iff [IsGalois K L] (b : Basis ι K E)
    {a : (E →ₐ[K] L) → ℕ} : (∀ m, (∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ).coeff m ∈
      Set.range (algebraMap K L)) ↔ ∀ σ τ, a σ = a τ := by
  refine ⟨b.forall_eq_of_coeff_prod_pow_mem_range, fun ha m ↦ ?_⟩
  refine (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr fun g ↦ ?_
  refine (coeff_map (g : L →+* L) _ m).symm.trans ?_
  simp only [map_prod, map_pow, b.map_sum_C_mul_X]
  rw [← Equiv.prod_comp (MulAction.toPerm g) fun τ ↦ (∑ j, C (τ (b j)) * X j) ^ a τ]
  exact congrArg (fun p : MvPolynomial ι L ↦ p.coeff m)
    (Finset.prod_congr rfl fun τ _ ↦ by simp [ha (g • τ) τ])

end Module.Basis

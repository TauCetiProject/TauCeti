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
import TauCeti.FieldTheory.Normal.Embeddings
import TauCeti.RingTheory.Multiplicity

/-!
# Products of conjugate linear forms

Let `b` be a basis of a `K`-algebra `E` indexed by a finite type `ι`, and let `L` be a commutative
`K`-algebra. Each `K`-algebra map `σ : E →ₐ[K] L` gives the linear form `∑ j, C (σ (b j)) * X j`
in `MvPolynomial ι L`. Its value at the coordinates of `x : E` is `σ x`. When `E / K` is a
separable field extension and the field `L` contains a normal closure of `E`, the product of
these forms over all `σ` is the norm form of `E / K`. Under the same condition, products of their
powers are the determinant polynomials of modules over `E ⊗ L` with `L`-coefficients.

For a field `E` and a normal extension `L / K` of fields, this file shows that such a product of
powers has coefficients in `K` only when the exponents are constant. The forms are irreducible and
pairwise not associated over a domain `L`. A `K`-algebra map `g : L →ₐ[K] L'` sends the form of `σ`
to the form of `g.comp σ`; for an automorphism `g` of `L` this is the form of `g • σ`. This is the
step that makes a determinant condition with coefficients in the base field constant along the
orbits of the Galois group.

## Main results

* `Module.Basis.eval_repr_sum_C_mul_X`: the form of `σ` takes the value `σ x` at the coordinates
  of `x`.
* `Module.Basis.irreducible_sum_C_mul_X`: over a domain `L`, the form of `σ` is irreducible.
* `Module.Basis.sum_C_mul_X_dvd_iff`: the form of `σ` divides the form of `τ` only if `σ = τ`.
* `Module.Basis.map_sum_C_mul_X`: a `K`-algebra map `g : L →ₐ[K] L'` sends the form of `σ` to the
  form of `g.comp σ`.
* `Module.Basis.map_sum_C_mul_X_smul`: a `K`-algebra automorphism `g` of `L` sends the form of `σ`
  to the form of `g • σ`.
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

section CommSemiring

variable [CommSemiring K] [Semiring E] [Algebra K E] [CommSemiring L] [Algebra K L]

/-- The linear form `∑ j, C (σ (b j)) * X j` takes the value `σ x` at the coordinates of `x`
in the basis `b`. -/
theorem eval_repr_sum_C_mul_X (b : Basis ι K E) (σ : E →ₐ[K] L) (x : E) :
    eval (fun j ↦ algebraMap K L (b.repr x j)) (∑ j, C (σ (b j)) * X j) = σ x := by
  conv_rhs => rw [← b.sum_repr x]
  simp [Algebra.smul_def, mul_comm]

/-- The linear form `∑ j, C (σ (b j)) * X j` is not zero. -/
theorem sum_C_mul_X_ne_zero [Nontrivial L] (b : Basis ι K E) (σ : E →ₐ[K] L) :
    (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) ≠ 0 := fun h ↦ by
  simpa [h] using b.eval_repr_sum_C_mul_X σ 1

/-- A `K`-algebra map `g : L →ₐ[K] L'` sends the linear form of `σ` to the linear form of
`g.comp σ`. -/
theorem map_sum_C_mul_X {L' : Type*} [CommSemiring L'] [Algebra K L'] (b : Basis ι K E)
    (σ : E →ₐ[K] L) (g : L →ₐ[K] L') :
    map (g : L →+* L') (∑ j, C (σ (b j)) * X j) = ∑ j, C ((g.comp σ) (b j)) * X j := by
  simp

/-- A `K`-algebra automorphism `g` of `L` sends the linear form of `σ` to the linear form of
`g • σ`. -/
theorem map_sum_C_mul_X_smul (b : Basis ι K E) (σ : E →ₐ[K] L) (g : L ≃ₐ[K] L) :
    map (g : L →+* L) (∑ j, C (σ (b j)) * X j) = ∑ j, C ((g • σ) (b j)) * X j := by
  simp [AlgEquiv.smul_algHom_apply]

/-- If `a` is constant, then every `K`-algebra automorphism `g` of `L` fixes
`∏ σ, (∑ j, C (σ (b j)) * X j) ^ a σ`. -/
theorem map_prod_pow_eq_self_of_forall_eq [Fintype (E →ₐ[K] L)] (b : Basis ι K E)
    {a : (E →ₐ[K] L) → ℕ} (ha : ∀ σ τ, a σ = a τ) (g : L ≃ₐ[K] L) :
    map (g : L →+* L) (∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ) =
      ∏ σ : E →ₐ[K] L, (∑ j, C (σ (b j)) * X j) ^ a σ := by
  simp only [map_prod, map_pow, b.map_sum_C_mul_X_smul]
  rw [← Equiv.prod_comp (MulAction.toPerm g) fun τ ↦ (∑ j, C (τ (b j)) * X j) ^ a τ]
  exact Finset.prod_congr rfl fun τ _ ↦ by simp [ha (g • τ) τ]

end CommSemiring

section Domain

variable [CommSemiring K] [Semiring E] [Algebra K E] [CommRing L] [IsDomain L] [Algebra K L]

/-- The linear form `∑ j, C (σ (b j)) * X j` is irreducible. -/
theorem irreducible_sum_C_mul_X (b : Basis ι K E) (σ : E →ₐ[K] L) :
    Irreducible (∑ j, C (σ (b j)) * X j : MvPolynomial ι L) := by
  have hne := b.sum_C_mul_X_ne_zero σ
  refine irreducible_of_totalDegree_eq_one ?_ fun r hr ↦ ?_
  · exact (IsHomogeneous.sum _ _ _ fun j _ ↦
      (isHomogeneous_C _ _).mul (isHomogeneous_X L j)).totalDegree hne
  · obtain ⟨q, hq⟩ := (C_dvd_iff_dvd_coeff r _).mpr hr
    have h1 := congrArg (eval fun j ↦ algebraMap K L (b.repr 1 j)) hq
    simp only [eval_repr_sum_C_mul_X, map_one, map_mul, eval_C] at h1
    exact isUnit_of_dvd_one ⟨_, h1⟩

/-- The linear form of `σ` divides the linear form of `τ` if and only if `σ = τ`. -/
@[simp]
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

end Domain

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

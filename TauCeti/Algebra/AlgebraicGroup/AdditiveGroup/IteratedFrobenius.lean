/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.ConjugationWeight
public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Frobenius
import Mathlib.Data.Nat.Choose.Lucas

/-!
# The iterated Frobenius endomorphisms of the additive group

Let `R` be a commutative ring of exponential characteristic `p`. The `n`-th power of the Frobenius
endomorphism of `𝔾ₐ` is `a ↦ a ^ p ^ n`. In characteristic zero `p = 1`, and all these
endomorphisms are the identity.

They describe the lowest term of a homomorphism `x : 𝔾ₐ → G` to an affine monoid. Let `m` be the
lowest positive degree in which some function `a ∘ x` on `𝔾ₐ` has a nonzero coefficient. Over a
domain `m` is a power of `p`. Indeed the coefficients of `x` form a divided power system, so
`(m choose i)` times the coefficient in degree `m` is a sum of products of coefficients in the
degrees `i` and `m - i`. These vanish for `0 < i < m`, so `(m choose i) = 0` in `R`.

## Main declarations

* `TauCeti.AdditiveGroup.iterateFrobeniusBialgHom`: the endomorphism `a ↦ a ^ p ^ n` of `𝔾ₐ`, on
  the coordinate bialgebra.
* `TauCeti.AdditiveGroup.mapDomain_iterateFrobeniusBialgHom_comp`: its composite with a homomorphism
  `x : 𝔾ₐ → G` is `a ↦ x(a ^ p ^ n)`.
* `TauCeti.AdditiveGroup.coeff_iterateFrobeniusBialgHom`: its effect on coefficients.
* `BialgHom.HasConjugationWeight.iterateFrobeniusBialgHom_comp`: if a torus acts on `x` through
  `α ^ p ^ n`, then it acts on `a ↦ x(a ^ p ^ n)` through `α`.
* `BialgHom.exists_coeff_pow_expChar_ne_zero`: **the lowest positive degree of a nontrivial
  homomorphism `𝔾ₐ → G` is a power of the exponential characteristic**.

## References

* M. Demazure, P. Gabriel, *Groupes algébriques*, II, §3, no. 4 (endomorphisms of `𝔾ₐ`).
-/

public section

open SymmetricAlgebra WithConv

namespace TauCeti.AdditiveGroup

variable (R : Type*) [CommSemiring R] (p : ℕ) [ExpChar R p]

/-- **The iterated Frobenius endomorphism of `𝔾ₐ`**: the bialgebra endomorphism `x ↦ x ^ p ^ n` of
the coordinate bialgebra `R[x]`, which is the `n`-th power of `frobeniusBialgHom`. -/
noncomputable def iterateFrobeniusBialgHom (n : ℕ) :
    SymmetricAlgebra R R →ₐc[R] SymmetricAlgebra R R :=
  frobeniusBialgHom R p ^ n

@[simp]
theorem iterateFrobeniusBialgHom_zero :
    iterateFrobeniusBialgHom R p 0 = BialgHom.id R (SymmetricAlgebra R R) :=
  pow_zero _

/-- The iterated Frobenius endomorphisms, one step at a time. -/
theorem iterateFrobeniusBialgHom_succ (n : ℕ) :
    iterateFrobeniusBialgHom R p (n + 1) =
      (iterateFrobeniusBialgHom R p n).comp (frobeniusBialgHom R p) :=
  pow_succ _ _

@[simp]
theorem iterateFrobeniusBialgHom_one : iterateFrobeniusBialgHom R p 1 = frobeniusBialgHom R p :=
  pow_one _

theorem iterateFrobeniusBialgHom_ι_one (n : ℕ) :
    iterateFrobeniusBialgHom R p n (ι R R 1) = ι R R 1 ^ p ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterateFrobeniusBialgHom_succ, BialgHom.comp_apply, frobeniusBialgHom_ι_one, map_pow, ih,
      ← pow_mul, pow_succ]

@[simp]
theorem iterateFrobeniusBialgHom_ι (n : ℕ) (r : R) :
    iterateFrobeniusBialgHom R p n (ι R R r) = r • ι R R 1 ^ p ^ n := by
  rw [← iterateFrobeniusBialgHom_ι_one, ← map_smul, ← map_smul, smul_eq_mul, mul_one]

/-- If `p ^ n = 1`, that is, if `n = 0` or `R` has characteristic zero, then the iterated Frobenius
endomorphism is the identity. -/
theorem iterateFrobeniusBialgHom_eq_id {n : ℕ} (h : p ^ n = 1) :
    iterateFrobeniusBialgHom R p n = BialgHom.id R (SymmetricAlgebra R R) := by
  refine BialgHom.coe_toAlgHom_injective (SymmetricAlgebra.algHom_ext (LinearMap.ext_ring ?_))
  simp [h]

/-- The coefficient of `a(x ^ p ^ n)` in degree `m` is that of `a(x)` in degree `m / p ^ n` if
`p ^ n` divides `m`, and zero otherwise. -/
theorem coeff_iterateFrobeniusBialgHom (n m : ℕ) (a : SymmetricAlgebra R R) :
    coeff R m (iterateFrobeniusBialgHom R p n a) =
      if p ^ n ∣ m then coeff R (m / p ^ n) a else 0 := by
  have hp : 0 < p ^ n := pow_pos (expChar_pos R p) n
  rw [← (monomialBasis R).linearCombination_repr a, Finsupp.linearCombination_apply, Finsupp.sum]
  simp only [map_sum, map_smul, monomialBasis_apply, map_pow, iterateFrobeniusBialgHom_ι_one,
    ← pow_mul, coeff_pow]
  split_ifs with h
  · obtain ⟨d, rfl⟩ := h
    simp [Nat.mul_div_cancel_left _ hp, expChar_ne_zero R p]
  · exact Finset.sum_eq_zero fun i _ ↦ by
      rw [ite_eq_right fun hi ↦ h ⟨i, hi.symm⟩, smul_zero]

variable {R} {H : Type*} [Semiring H] [Bialgebra R H]

/-- The composite of a homomorphism `x : 𝔾ₐ → G` with the iterated Frobenius endomorphism is
`a ↦ x(a ^ p ^ n)` on points. -/
theorem mapDomain_iterateFrobeniusBialgHom_comp {A : Type*} [CommSemiring A] [Algebra R A]
    (x : H →ₐc[R] SymmetricAlgebra R R) (n : ℕ) (a : A) :
    ((iterateFrobeniusBialgHom R p n).comp x).mapDomain
        ((gaPointsMulEquiv (R := R)).symm (.ofAdd a)) =
      x.mapDomain (gaPointsMulEquiv.symm (.ofAdd (a ^ p ^ n))) := by
  rw [BialgHom.mapDomain_comp, MonoidHom.comp_apply]
  congr 1
  rw [MulEquiv.eq_symm_apply, ← ofAdd_toAdd (gaPointsMulEquiv _), toAdd_gaPointsMulEquiv,
    BialgHom.mapDomain_apply_apply, iterateFrobeniusBialgHom_ι_one, map_pow,
    ← toAdd_gaPointsMulEquiv, MulEquiv.apply_symm_apply, toAdd_ofAdd]

end TauCeti.AdditiveGroup

namespace BialgHom

open TauCeti TauCeti.AdditiveGroup

/-- If a diagonalizable monoid acts on `x : 𝔾ₐ → G` through the character `α ^ p ^ n`, then it acts
on the composite `a ↦ x(a ^ p ^ n)` with the iterated Frobenius endomorphism through `α`. -/
theorem HasConjugationWeight.iterateFrobeniusBialgHom_comp {R H X : Type*} [CommSemiring R]
    [Semiring H] [Bialgebra R H] [CommMonoid X] (p : ℕ) [ExpChar R p]
    {x : H →ₐc[R] SymmetricAlgebra R R} {π : H →ₐc[R] MonoidAlgebra R X} {α : X} {n : ℕ}
    (h : x.HasConjugationWeight π (α ^ p ^ n)) :
    ((iterateFrobeniusBialgHom R p n).comp x).HasConjugationWeight π α := by
  refine hasConjugationWeight_iff_forall.mpr fun A _ _ t a ↦ ?_
  rw [mapDomain_iterateFrobeniusBialgHom_comp, mapDomain_iterateFrobeniusBialgHom_comp,
    h.mapDomain_mul_mapDomain, mul_pow, ← map_pow, MonoidAlgebra.single_pow, one_pow]

/-- **The lowest positive degree of a nontrivial homomorphism `x : 𝔾ₐ → G` is a power of the
exponential characteristic `p`.** Here `G` is an affine monoid over a domain `R`. In characteristic
zero `p = 1`, and the differential of `x` is nonzero. -/
theorem exists_coeff_pow_expChar_ne_zero {R H : Type*} [CommRing R] [IsDomain R] (p : ℕ)
    [ExpChar R p] [Semiring H] [Bialgebra R H] {x : H →ₐc[R] SymmetricAlgebra R R}
    (hx : x ≠ (Bialgebra.unitBialgHom R _).comp (Bialgebra.counitBialgHom R H)) :
    ∃ n, (∃ a, coeff R (p ^ n) (x a) ≠ 0) ∧ ∀ m ≠ 0, m < p ^ n → ∀ a, coeff R m (x a) = 0 := by
  classical
  have hex : ∃ m ≠ 0, ∃ a, coeff R m (x a) ≠ 0 := by
    simpa only [ne_eq, eq_unitBialgHom_comp_counitBialgHom_iff_coeff_eq_zero, not_forall,
      exists_prop] using hx
  obtain ⟨hm, a, ha⟩ := Nat.find_spec hex
  have hlt (i : ℕ) (hi : i ≠ 0) (h : i < Nat.find hex) (b : H) : coeff R i (x b) = 0 := by
    by_contra hc
    exact Nat.find_min hex h ⟨hi, b, hc⟩
  generalize Nat.find hex = m at hm ha hlt
  have hchoose (i : ℕ) (hi : i ∈ Finset.Icc 1 (m - 1)) : (m.choose i : R) = 0 := by
    obtain ⟨hi, hi'⟩ := Finset.mem_Icc.mp hi
    obtain ⟨j, rfl⟩ : ∃ j, m = i + j := ⟨m - i, by lia⟩
    -- The coefficients in the degrees `i` and `j` vanish.
    have h0 : LinearMap.tensorComponent (coeff R j) (Coalgebra.comul (R := R) (x a)) = 0 := by
      rw [← CoalgHomClass.map_comp_comul_apply]
      induction Coalgebra.comul (R := R) a using TensorProduct.inductionOn with
      | tmul b c => simp [hlt j (by lia) (by lia)]
      | add b c hb hc => rw [map_add, map_add, hb, hc, add_zero]
    have h := LinearMap.congr_fun (coeff_comp_tensorComponent_comp_comul R i j) (x a)
    simp only [LinearMap.comp_apply, h0, map_zero, LinearMap.smul_apply, nsmul_eq_mul] at h
    exact (mul_eq_zero.mp h.symm).resolve_right ha
  obtain ⟨n, rfl⟩ : ∃ n, m = p ^ n := by
    obtain _ | hp := ‹ExpChar R p›
    · refine ⟨0, by_contra fun h1 ↦ hm ?_⟩
      rw [pow_zero] at h1
      simpa using hchoose 1 (Finset.mem_Icc.mpr ⟨le_rfl, by lia⟩)
    · have := Fact.mk hp
      exact ⟨_, Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat (Nat.pos_of_ne_zero hm)
        fun i hi ↦ Nat.modEq_zero_iff_dvd.mpr <|
          (CharP.cast_eq_zero_iff R p _).mp (hchoose i hi)⟩
  exact ⟨n, ⟨a, ha⟩, hlt⟩

end BialgHom

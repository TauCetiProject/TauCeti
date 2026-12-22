/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.Cohomology
public import TauCeti.FieldTheory.GaloisCohomology.Cyclic
import TauCeti.RepresentationTheory.Homological.ContCohomology.CarryCocycle

/-!
# Cyclic cocycles and the powers of `u_g`

Let `L` be a commutative `K`-algebra and `g` an automorphism of `L/K`. A `2`-cocycle `c` of
`Aut_K(L)` with values in `Lˣ` has the **carry values** of `b ∈ Kˣ` at `g` below `d` if

`c(gⁱ, gʲ) = b` if `i + j ≥ d`, and `1` otherwise, for `0 ≤ i, j < d`.

In the crossed product of such a cocycle, `u_1 = 1` when `d > 0`, the powers of `u_g` below `d`
are the basis elements `u_{gᵏ}`, and `u_g ^ d = b` when `d > 1` and `g ^ d = 1`. When `g` has
order `d > 1` and generates `Aut_K(L)`, the crossed product is therefore generated over `L` by
`u_g`, with `u_g ^ d = b` and `u_g x = g(x) u_g`: classically, it is the cyclic algebra
`(L/K, g, b)`.

For a generator `g` of `Aut_K(L)`, the **cyclic cocycle** `TauCeti.TwoCocycle.cyclic hg b` has the
carry values of `b` at `g` below `orderOf g` (`TauCeti.TwoCocycle.cyclic_toFun_pow`). It is `b`
raised to the carry `TauCeti.ContCohomology.characterCarry χ` of the character `χ` of `Aut_K(L)`
sending `g` to `1 / orderOf g`, so its cocycle identity is that of the carry
(`TauCeti.ContCohomology.characterCarry_mul_add`). For `K L : Type` and `L/K` a finite field
extension, its class in `H²(Gal(L/K), Lˣ)` is the class `TauCeti.cyclicClass` of `b` at `g`
(`TauCeti.TwoCocycle.cohomologyClass_cyclic`).

## Main definitions

* `TauCeti.TwoCocycle.cyclic hg`: the cyclic cocycle of `b ∈ Kˣ` at a generator `g` of
  `Aut_K(L)`, as a homomorphism `Kˣ →* TwoCocycle K L`.

## Main results

* `TauCeti.AlgEquiv.mem_zpowers_autCongr`: an isomorphism `L ≃ₐ[K] M` carries a generator of
  `Aut_K(L)` to a generator of `Aut_K(M)`.
* `TauCeti.TwoCocycle.cyclic_toFun_pow`: the cyclic cocycle of `b` has the carry values of `b` at
  `g` below `orderOf g`.
* `TauCeti.TwoCocycle.cyclic_toFun_autCongr`: an isomorphism `L ≃ₐ[K] M` carries cyclic cocycles to
  cyclic cocycles.
* `TauCeti.TwoCocycle.cohomologyClass_cyclic`: its class is the cyclic class of `b` at `g`.
* `TauCeti.CrossedProduct.basis_one_eq_one_of_carry`, `TauCeti.CrossedProduct.basis_pow_of_lt`,
  `TauCeti.CrossedProduct.basis_pow_eq_algebraMap`: for a cocycle with the carry values of `b` at
  `g` below `d`, `u_1 = 1` when `0 < d`, `u_g ^ k = u_{gᵏ}` for `k < d`, and `u_g ^ d = b` when
  `1 < d` and `g ^ d = 1`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §2.5 and §4.7.
-/

public section

noncomputable section

namespace TauCeti

open ContCohomology

/-- An isomorphism `e : A ≃ₐ[K] B` carries a generator `g` of `Aut_K(A)` to the generator
`e g e⁻¹` of `Aut_K(B)`. -/
theorem AlgEquiv.mem_zpowers_autCongr {K A B : Type*} [CommSemiring K] [Semiring A] [Semiring B]
    [Algebra K A] [Algebra K B] (e : A ≃ₐ[K] B) {g : A ≃ₐ[K] A}
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g) (τ : B ≃ₐ[K] B) :
    τ ∈ Subgroup.zpowers (e.autCongr g) := by
  obtain ⟨σ, rfl⟩ := e.autCongr.surjective τ
  obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hg σ)
  exact Subgroup.mem_zpowers_iff.2 ⟨n, (map_zpow e.autCongr g n).symm⟩

section Cocycle

variable {K L : Type*} [CommSemiring K] [CommRing L] [Algebra K L]

namespace TwoCocycle

variable {g : L ≃ₐ[K] L} (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

/-- **The cyclic cocycle** of `b ∈ Kˣ` at a generator `g` of `Aut_K(L)`: `b` raised to the carry of
the character of `Aut_K(L)` sending `g` to `1 / orderOf g`. At `(gⁱ, gʲ)` with
`0 ≤ i, j < orderOf g`, it is `b` if `i + j ≥ orderOf g` and `1` otherwise (`cyclic_toFun_pow`).
It is multiplicative in `b`, a homomorphism `Kˣ →* TwoCocycle K L`. -/
def cyclic : Kˣ →* TwoCocycle K L where
  toFun b :=
    { toFun σ τ := Units.map (algebraMap K L : K →* L) b ^ characterCarry
        (MonoidHom.toAdditiveLeft (monoidHomOfForallMemZpowers hg
          (g' := .ofAdd ((1 / orderOf g : ℚ) : AddCircle (1 : ℚ))) (by
            -- the class of `1 / orderOf g` has order `orderOf g`, or is `0` if `orderOf g = 0`
            rcases (orderOf g).eq_zero_or_pos with h | h
            · simp [h]
            · rw [orderOf_ofAdd_eq_addOrderOf, AddCircle.addOrderOf_period_div h]))) σ τ
      isMulCocycle₂ σ τ ρ := by
        -- `b` is fixed by `Aut_K(L)`, and the carry is an integer `2`-cocycle
        have hb (σ : L ≃ₐ[K] L) : σ • Units.map (algebraMap K L : K →* L) b =
            Units.map (algebraMap K L : K →* L) b :=
          Units.ext (AlgEquiv.commutes σ b)
        simp only [smul_zpow', hb, ← zpow_add, characterCarry_mul_add] }
  map_one' := TwoCocycle.ext <| funext₂ fun σ τ ↦ by simp
  map_mul' a b := TwoCocycle.ext <| funext₂ fun σ τ ↦ by simp [mul_zpow]

/-- **The values of the cyclic cocycle**: for `0 ≤ i, j < orderOf g`, the cyclic cocycle of `b` at
`(gⁱ, gʲ)` is `b` if `i + j ≥ orderOf g` and `1` otherwise. -/
@[simp]
theorem cyclic_toFun_pow (b : Kˣ) {i j : ℕ} (hi : i < orderOf g) (hj : j < orderOf g) :
    (cyclic hg b).toFun (g ^ i) (g ^ j) =
      if orderOf g ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1 := by
  simp only [cyclic, MonoidHom.coe_mk, OneHom.coe_mk]
  -- the character sends `gᵏ` to `k / orderOf g`
  rw [characterCarry_eq_ite _ hi hj ?_ ?_]
  · split_ifs <;> simp
  all_goals simp [div_eq_mul_inv]

/-- An isomorphism `e : L ≃ₐ[K] M` carries the cyclic cocycle of `b` at `g` to the cyclic cocycle
of `b` at the generator `e g e⁻¹` of `Aut_K(M)`. -/
theorem cyclic_toFun_autCongr {M : Type*} [CommRing M] [Algebra K M] [Finite (L ≃ₐ[K] L)]
    (e : L ≃ₐ[K] M) (hg' : ∀ σ, σ ∈ Subgroup.zpowers (e.autCongr g)) (b : Kˣ)
    (σ τ : L ≃ₐ[K] L) :
    (cyclic hg' b).toFun (e.autCongr σ) (e.autCongr τ) =
      Units.map e.toMonoidHom ((cyclic hg b).toFun σ τ) := by
  classical
  have hpow (ρ : L ≃ₐ[K] L) : ∃ i < orderOf g, g ^ i = ρ := by
    obtain ⟨i, hi, h⟩ := Finset.mem_image.1
      ((isOfFinOrder_of_finite g).mem_zpowers_iff_mem_range_orderOf.1 (hg ρ))
    exact ⟨i, Finset.mem_range.1 hi, h⟩
  obtain ⟨i, hi, rfl⟩ := hpow σ
  obtain ⟨j, hj, rfl⟩ := hpow τ
  have ho : orderOf (e.autCongr g) = orderOf g := e.autCongr.orderOf_eq g
  rw [map_pow, map_pow, cyclic_toFun_pow hg' b (by rwa [ho]) (by rwa [ho]),
    cyclic_toFun_pow hg b hi hj, ho]
  split_ifs
  · ext
    simp
  · rw [map_one]

end TwoCocycle

namespace CrossedProduct

variable {c : TwoCocycle K L} {g : L ≃ₐ[K] L} {d : ℕ} {b : Kˣ}
  (hc : ∀ i j, i < d → j < d → c.toFun (g ^ i) (g ^ j) =
    if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
include hc

/-- A cocycle with the carry values of `b` at `g` below `d > 0` is normalized, `c(1, 1) = 1`: this
is its value at `(g ^ 0, g ^ 0)`. So `u_1 = 1`. -/
theorem basis_one_eq_one_of_carry (hd : 0 < d) : basis c 1 = 1 := by
  have h : c.toFun 1 1 = 1 := by simpa [hd.ne'] using hc 0 0 hd hd
  rw [basis_one, h, Units.val_one, map_one]

/-- For a cocycle with the carry values of `b` at `g` below `d`, the powers of `u_g` below `d` are
the basis elements `u_{g ^ k}`. -/
theorem basis_pow_of_lt {k : ℕ} (hk : k < d) : basis c g ^ k = basis c (g ^ k) := by
  induction k with
  | zero => rw [pow_zero, pow_zero, basis_one_eq_one_of_carry hc hk]
  | succ k ih =>
    -- `k + 1 < d` does not carry, so `c(gᵏ, g) = 1`
    have h : c.toFun (g ^ k) g = 1 := by
      simpa [show ¬d ≤ k + 1 by omega] using hc k 1 (by omega) (by omega)
    rw [pow_succ, ih (by omega), basis_mul_basis, h, ← pow_succ]
    simp

/-- For a cocycle with the carry values of `b` at `g` below `d > 1`, where `g ^ d = 1`, the
`d`-th power of `u_g` is `b`. -/
theorem basis_pow_eq_algebraMap (hd : 1 < d) (hgd : g ^ d = 1) :
    basis c g ^ d = algebraMap K (CrossedProduct c) b := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  -- `k + 1 = d` carries, so `c(gᵏ, g) = b`
  have h : c.toFun (g ^ k) g = Units.map (algebraMap K L : K →* L) b := by
    simpa using hc k 1 (by omega) (by omega)
  rw [pow_succ, basis_pow_of_lt hc k.lt_succ_self, basis_mul_basis, h, ← pow_succ, hgd,
    basis_one_eq_one_of_carry hc (by omega), mul_one]
  simp

end CrossedProduct

end Cocycle

section Cohomology

variable {K L : Type} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] {g : L ≃ₐ[K] L}
  (hg : ∀ σ, σ ∈ Subgroup.zpowers g)

namespace TwoCocycle

/-- **The cyclic cocycle represents the cyclic class**: the class of the cyclic cocycle of `b` in
`H²(Gal(L/K), Lˣ)` is the class `TauCeti.cyclicClass` of `b` at `g`, the image of `b` under
two-periodicity of the cohomology of the cyclic group `Gal(L/K)`. -/
theorem cohomologyClass_cyclic (b : Kˣ) :
    (cyclic hg b).cohomologyClass = cyclicClass hg (Additive.ofMul b) := by
  rw [cohomologyClass_def]
  refine H2π_eq_cyclicClass hg _ b fun i j hi hj ↦ ?_
  rw [coe_toCocycles₂]
  -- the carrier of the representation is `Additive Lˣ` only up to unfolding
  -- `Rep.ofMulDistribMulAction`, so `toMul_ofMul` does not fire; the value is that of the cocycle
  exact cyclic_toFun_pow hg b hi hj

end TwoCocycle

end Cohomology

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.BrauerClass
public import TauCeti.Algebra.SymbolAlgebra.CentralSimple
import TauCeti.Algebra.Algebra.Hom
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.Algebra.SymbolAlgebra.Split
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Cyclic algebras as crossed products

Let `L/K` be a field extension of degree `d`, let `ζ ∈ K` be a primitive `d`-th root of unity, and
let `s ∈ L` and an automorphism `g` of `L/K` satisfy `s ^ d = c ≠ 0` and `g s = ζ s`. Then `L/K`
is Galois (`TauCeti.isGalois_of_apply_eq_mul`). For `b ∈ Kˣ`, let `z` be a `2`-cocycle of
`Gal(L/K)` with the values of the carry cocycle of `b` at `g`:

`z(gⁱ, gʲ) = b` if `i + j ≥ d`, and `1` otherwise, for `0 ≤ i, j < d`.

For `d > 1`, the crossed product `(L, Gal(L/K), z)` contains `s` and `u_g` with `s ^ d = c`,
`u_g ^ d = b` and `u_g s = g(s) u_g = ζ s u_g`, which are the relations of the cyclic algebra
`(c, b)_ζ`. So `x ↦ s`, `y ↦ u_g` defines an algebra map `(c, b)_ζ → (L, Gal(L/K), z)`
(`TauCeti.SymbolAlgebra.toCrossedProduct`), and since `(c, b)_ζ` is simple and both algebras have
dimension `d²`, it is an isomorphism (`TauCeti.SymbolAlgebra.algEquivCrossedProduct`): the
cyclic algebra `(c, b)_ζ` is the cyclic crossed product `(L/K, g, b)`. In the Brauer group, the
class of `(c, b)_ζ` is the class of the crossed product of `z`
(`TauCeti.SymbolAlgebra.brauerClass_eq_crossedProductClass`); for `d = 1` both classes are
trivial. The carry cocycle represents the class `TauCeti.cyclicClass` of `b` at `g`
(`TauCeti.H2π_eq_cyclicClass`), which is how a cyclic algebra meets Galois cohomology.

## Main definitions

* `TauCeti.SymbolAlgebra.toCrossedProduct`: the algebra map `(c, b)_ζ → (L, Gal(L/K), z)`,
  `x ↦ s`, `y ↦ u_g`.
* `TauCeti.SymbolAlgebra.algEquivCrossedProduct`: the same map as an algebra equivalence.

## Main results

* `TauCeti.SymbolAlgebra.bijective_toCrossedProduct`: the map is bijective.
* `TauCeti.SymbolAlgebra.brauerClass_eq_crossedProductClass`: the Brauer class of `(c, b)_ζ` is
  the class of the crossed product of the carry cocycle of `b` at `g`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §2.5 and §4.7.
* C. A. Weibel, *The K-book*, III.6.9.
-/

public section

open Module TauCeti.CrossedProduct

universe u v

namespace TauCeti.SymbolAlgebra

section CrossedProduct

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] {d : ℕ} {ζ c : K} {b : Kˣ}
  {s : L} {g : L ≃ₐ[K] L} {z : TwoCocycle K L}

/-- Below `d`, the powers of `u_g` in the crossed product of a carry cocycle at `g` are the
basis elements `u_{g ^ k}`. -/
private theorem basis_pow_of_lt
    (hz : ∀ i j, i < d → j < d → z.toFun (g ^ i) (g ^ j) =
      if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
    {k : ℕ} (hk : k < d) : CrossedProduct.basis z g ^ k = CrossedProduct.basis z (g ^ k) := by
  induction k with
  | zero =>
    have h := hz 0 0 hk hk
    rw [pow_zero, ite_eq_right (by omega)] at h
    rw [pow_zero, pow_zero, basis_one, h, Units.val_one, map_one]
  | succ k ih =>
    have h := hz k 1 (by omega) (by omega)
    rw [pow_one, ite_eq_right (by omega)] at h
    rw [pow_succ, ih (by omega), basis_mul_basis, h, Units.val_one, map_one, one_mul, pow_succ]

/-- In the crossed product of a carry cocycle of `b` at `g`, with `1 < d` and `g ^ d = 1`, the
`d`-th power of `u_g` is `b`. -/
private theorem basis_pow_eq_algebraMap
    (hz : ∀ i j, i < d → j < d → z.toFun (g ^ i) (g ^ j) =
      if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
    (hd : 1 < d) (hgd : g ^ d = 1) :
    CrossedProduct.basis z g ^ d = algebraMap K (CrossedProduct z) b := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  have h := hz k 1 (by omega) (by omega)
  rw [pow_one, ite_eq_left le_rfl] at h
  rw [pow_succ, basis_pow_of_lt hz (Nat.lt_succ_self k), basis_mul_basis, h, ← pow_succ, hgd,
    ← pow_zero g, ← basis_pow_of_lt hz (by omega), pow_zero, mul_one, Units.coe_map,
    MonoidHom.coe_ofClass, AlgHom.commutes]

variable (hs : s ^ d = algebraMap K L c) (hgs : g s = algebraMap K L ζ * s)
  (hz : ∀ i j, i < d → j < d → z.toFun (g ^ i) (g ^ j) =
    if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
  (hd : 1 < d)

include hs hgs in
/-- If `ζ` is a primitive `d`-th root of unity, `c ≠ 0` and `[L : K] = d ≠ 0`, then `L/K` is a
finite Galois extension. -/
private theorem finiteDimensional_and_isGalois (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) (hd0 : d ≠ 0) : FiniteDimensional K L ∧ IsGalois K L := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (by omega)
  exact ⟨this, isGalois_of_apply_eq_mul (hL ▸ hζ) (ne_zero_pow hd0 (hs ▸ (map_ne_zero _).2 hc)) hgs⟩

include hs hgs in
/-- If `ζ` is a primitive `d`-th root of unity, `c ≠ 0` and `[L : K] = d ≠ 0`, then `g ^ d = 1`,
as `Gal(L/K)` has order `d`. -/
private theorem pow_eq_one_of_apply_eq (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) (hd0 : d ≠ 0) : g ^ d = 1 := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isGalois hs hgs hζ hc hL hd0
  rw [← hL, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']

/-- **The cyclic algebra `(c, b)_ζ` maps to the crossed product of a carry cocycle.** If `s ∈ L`
has `s ^ d = c` and `g s = ζ s`, with `g ^ d = 1`, and `z` takes the values of the carry cocycle
of `b` at `g` (`b` at `(g ^ i, g ^ j)` if `i + j ≥ d`, and `1` otherwise, for `i, j < d`), then
`x ↦ s`, `y ↦ u_g` defines an algebra map `(c, b)_ζ → (L, Aut_K(L), z)`. The hypothesis `1 < d`
is needed: for `d = 1` the carry cocycle makes `u_g = u_1` the identity, while `y = b`. -/
noncomputable def toCrossedProduct (hgd : g ^ d = 1) :
    SymbolAlgebra d ζ c b →ₐ[K] CrossedProduct z :=
  lift (inc z s) (CrossedProduct.basis z g) (by rw [← map_pow, hs, AlgHom.commutes])
    (basis_pow_eq_algebraMap hz hd hgd)
    (by rw [basis_mul_inc, hgs, map_mul, AlgHom.commutes, Algebra.smul_def, mul_assoc])

/-- `toCrossedProduct` sends `x` to `s`. -/
@[simp]
theorem toCrossedProduct_x (hgd : g ^ d = 1) : toCrossedProduct hs hgs hz hd hgd x = inc z s :=
  lift_x ..

/-- `toCrossedProduct` sends `y` to `u_g`. -/
@[simp]
theorem toCrossedProduct_y (hgd : g ^ d = 1) :
    toCrossedProduct hs hgs hz hd hgd y = CrossedProduct.basis z g :=
  lift_y ..

/-- `toCrossedProduct` is bijective when `ζ` is a primitive `d`-th root of unity, `c ≠ 0` and
`[L : K] = d`: then `L/K` is Galois, the cyclic algebra `(c, b)_ζ` is simple, and both algebras
have dimension `d²`. -/
theorem bijective_toCrossedProduct (hgd : g ^ d = 1) (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : Function.Bijective (toCrossedProduct hs hgs hz hd hgd) := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨_, _⟩ := finiteDimensional_and_isGalois hs hgs hζ hc hL (NeZero.ne d)
  have := isSimpleRing hζ hc b.ne_zero
  have := finite (a := c) (b := (b : K)) hζ.pow_eq_one
  exact AlgHom.bijective_of_finrank_eq _ (by
    rw [finrank_eq hζ.pow_eq_one, CrossedProduct.finrank_eq_finrank_sq, hL])

/-- **The cyclic algebra `(c, b)_ζ` is the crossed product of the carry cocycle of `b` at `g`**,
for `s ∈ L` with `s ^ d = c ≠ 0` and `g s = ζ s`, where `ζ` is a primitive `d`-th root of unity
and `1 < d = [L : K]`: `toCrossedProduct`, `x ↦ s`, `y ↦ u_g`, is an algebra isomorphism. -/
noncomputable def algEquivCrossedProduct (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : SymbolAlgebra d ζ c b ≃ₐ[K] CrossedProduct z :=
  AlgEquiv.ofBijective _ (bijective_toCrossedProduct hs hgs hz hd
    (pow_eq_one_of_apply_eq hs hgs hζ hc hL (by omega)) hζ hc hL)

/-- `algEquivCrossedProduct` sends `x` to `s`. -/
@[simp]
theorem algEquivCrossedProduct_x (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : algEquivCrossedProduct hs hgs hz hd hζ hc hL x = inc z s :=
  toCrossedProduct_x hs hgs hz hd (pow_eq_one_of_apply_eq hs hgs hζ hc hL (by omega))

/-- `algEquivCrossedProduct` sends `y` to `u_g`. -/
@[simp]
theorem algEquivCrossedProduct_y (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) :
    algEquivCrossedProduct hs hgs hz hd hζ hc hL y = CrossedProduct.basis z g :=
  toCrossedProduct_y hs hgs hz hd (pow_eq_one_of_apply_eq hs hgs hζ hc hL (by omega))

end CrossedProduct

/-- **The Brauer class of the cyclic algebra `(c, b)_ζ` is the class of the carry cocycle of `b`
at `g`**, for `s ∈ L` with `s ^ d = c ≠ 0` and `g s = ζ s`, where `ζ` is a primitive `d`-th root
of unity and `d = [L : K]`. For `d > 1` the two algebras are isomorphic
(`algEquivCrossedProduct`); for `d = 1` both classes are trivial. -/
theorem brauerClass_eq_crossedProductClass {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {d : ℕ} [NeZero d] {ζ c : K} {b : Kˣ} {s : L}
    {g : L ≃ₐ[K] L} {z : TwoCocycle K L} (hs : s ^ d = algebraMap K L c)
    (hgs : g s = algebraMap K L ζ * s)
    (hz : ∀ i j, i < d → j < d → z.toFun (g ^ i) (g ^ j) =
      if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
    (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0) (hL : finrank K L = d) :
    brauerClass hζ hc b.ne_zero = BrauerGroup.crossedProductClass z := by
  obtain rfl | hd := (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).eq_or_lt
  · -- `d = 1`: `Gal(L/K)` is trivial, so `z` is the trivial cocycle, and both classes are trivial
    have : Subsingleton (L ≃ₐ[K] L) :=
      Fintype.card_le_one_iff_subsingleton.1 (hL ▸ AlgEquiv.card_le)
    have h11 := hz 0 0 one_pos one_pos
    rw [pow_zero, ite_eq_right (by omega)] at h11
    have hz1 : z = 1 := TwoCocycle.ext <| funext₂ fun σ τ ↦ by
      rw [Subsingleton.elim σ 1, Subsingleton.elim τ 1, h11, TwoCocycle.toFun_one]
    rw [hz1, BrauerGroup.crossedProductClass_one,
      brauerClass_eq_one_of_pow_eq hζ (pow_one c) hc b.ne_zero]
  have := isCentral hζ hc b.ne_zero
  have := isSimpleRing hζ hc b.ne_zero
  have := finite (a := c) (b := (b : K)) hζ.pow_eq_one
  rw [brauerClass_eq_mk, BrauerGroup.crossedProductClass_def]
  exact BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of K (SymbolAlgebra d ζ c b))
    (B := CSA.of K (CrossedProduct z)) (algEquivCrossedProduct hs hgs hz hd hζ hc hL)

end TauCeti.SymbolAlgebra

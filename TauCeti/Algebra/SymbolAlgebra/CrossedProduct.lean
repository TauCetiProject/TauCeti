/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.BrauerClass
public import TauCeti.Algebra.SymbolAlgebra.CentralSimple
import TauCeti.Algebra.CrossedProduct.Injectivity
import TauCeti.Algebra.SymbolAlgebra.Split
import TauCeti.FieldTheory.Kummer.Cyclic

/-!
# Cyclic algebras as crossed products

Let `L/K` be a field extension of degree `d > 0`, let `ζ ∈ K` be a primitive `d`-th root of unity,
and let `s ∈ L` and an automorphism `g` of `L/K` satisfy `s ^ d = c ≠ 0` and `g s = ζ s`. Then
`L/K` is Galois (`TauCeti.isGalois_of_apply_eq_mul`). If `z` is a `2`-cocycle of `Gal(L/K)` whose
crossed product `(L, Gal(L/K), z)` has `u_g ^ d = b` for some `b ∈ Kˣ`, then `s` and `u_g` satisfy
`s ^ d = c`, `u_g ^ d = b` and `u_g s = g(s) u_g = ζ s u_g`, the relations of the cyclic algebra
`(c, b)_ζ`. So `x ↦ s`, `y ↦ u_g` defines an algebra map `(c, b)_ζ → (L, Gal(L/K), z)`
(`TauCeti.SymbolAlgebra.toCrossedProduct`), and since `(c, b)_ζ` is simple and both algebras have
dimension `d²`, it is an isomorphism (`TauCeti.SymbolAlgebra.algEquivCrossedProduct`).

As `g ^ d = 1`, the relation `u_g ^ d = b` holds for `d > 1` when `z` has the values of the carry
cocycle of `b` at `g` (`TauCeti.CrossedProduct.basis_pow_eq_algebraMap`):

`z(gⁱ, gʲ) = b` if `i + j ≥ d`, and `1` otherwise, for `0 ≤ i, j < d`.

Then the cyclic algebra `(c, b)_ζ` is the cyclic crossed product `(L/K, g, b)`, and in the Brauer
group the class of `(c, b)_ζ` is the class of the crossed product of `z`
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
  (hs : s ^ d = algebraMap K L c) (hgs : g s = algebraMap K L ζ * s)
  (hb : CrossedProduct.basis z g ^ d = algebraMap K (CrossedProduct z) b)

include hs hgs in
/-- If `ζ` is a primitive `d`-th root of unity, `c ≠ 0` and `[L : K] = d ≠ 0`, then `L/K` is a
finite Galois extension. -/
private theorem finiteDimensional_and_isGalois [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : FiniteDimensional K L ∧ IsGalois K L := by
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hL ▸ NeZero.pos d)
  exact ⟨this, isGalois_of_apply_eq_mul (hL ▸ hζ)
    (ne_zero_pow (NeZero.ne d) (hs ▸ (map_ne_zero _).2 hc)) hgs⟩

/-- **The cyclic algebra `(c, b)_ζ` maps to a crossed product.** If `s ∈ L` has `s ^ d = c` and
`g s = ζ s`, and `u_g ^ d = b` in the crossed product of `z`, then `x ↦ s`, `y ↦ u_g` defines an
algebra map `(c, b)_ζ → (L, Aut_K(L), z)`. -/
noncomputable def toCrossedProduct : SymbolAlgebra d ζ c b →ₐ[K] CrossedProduct z :=
  lift (inc z s) (CrossedProduct.basis z g) (by rw [← map_pow, hs, AlgHom.commutes]) hb
    (by rw [basis_mul_inc, hgs, map_mul, AlgHom.commutes, Algebra.smul_def, mul_assoc])

/-- `toCrossedProduct` sends `x` to `s`. -/
@[simp]
theorem toCrossedProduct_x : toCrossedProduct hs hgs hb x = inc z s :=
  lift_x ..

/-- `toCrossedProduct` sends `y` to `u_g`. -/
@[simp]
theorem toCrossedProduct_y : toCrossedProduct hs hgs hb y = CrossedProduct.basis z g :=
  lift_y ..

/-- `toCrossedProduct` is bijective when `ζ` is a primitive `d`-th root of unity, `c ≠ 0` and
`[L : K] = d ≠ 0`: then `L/K` is Galois, the cyclic algebra `(c, b)_ζ` is simple, and both
algebras have dimension `d²`. -/
theorem bijective_toCrossedProduct [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : Function.Bijective (toCrossedProduct hs hgs hb) := by
  obtain ⟨_, _⟩ := finiteDimensional_and_isGalois hs hgs hζ hc hL
  have := isSimpleRing hζ hc b.ne_zero
  have := finite (a := c) (b := (b : K)) hζ.pow_eq_one
  exact AlgHom.bijective_of_finrank_eq _ (by
    rw [finrank_eq hζ.pow_eq_one, CrossedProduct.finrank_eq_finrank_sq, hL])

/-- **The cyclic algebra `(c, b)_ζ` is a crossed product**: for `s ∈ L` with `s ^ d = c ≠ 0` and
`g s = ζ s`, where `ζ` is a primitive `d`-th root of unity and `0 < d = [L : K]`, and a cocycle `z`
with `u_g ^ d = b`, the map `toCrossedProduct`, `x ↦ s`, `y ↦ u_g`, is an algebra isomorphism. -/
noncomputable def algEquivCrossedProduct [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : SymbolAlgebra d ζ c b ≃ₐ[K] CrossedProduct z :=
  AlgEquiv.ofBijective _ (bijective_toCrossedProduct hs hgs hb hζ hc hL)

/-- `algEquivCrossedProduct` sends `x` to `s`. -/
@[simp]
theorem algEquivCrossedProduct_x [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : algEquivCrossedProduct hs hgs hb hζ hc hL x = inc z s :=
  toCrossedProduct_x hs hgs hb

/-- `algEquivCrossedProduct` sends `y` to `u_g`. -/
@[simp]
theorem algEquivCrossedProduct_y [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) :
    algEquivCrossedProduct hs hgs hb hζ hc hL y = CrossedProduct.basis z g :=
  toCrossedProduct_y hs hgs hb

end CrossedProduct

/-- **The Brauer class of the cyclic algebra `(c, b)_ζ` is the class of the carry cocycle of `b`
at `g`**, for `s ∈ L` with `s ^ d = c ≠ 0` and `g s = ζ s`, where `ζ` is a primitive `d`-th root
of unity and `d = [L : K]`. For `d > 1` the two algebras are isomorphic
(`algEquivCrossedProduct`, with `u_g ^ d = b` by `TauCeti.CrossedProduct.basis_pow_eq_algebraMap`);
for `d = 1` both classes are trivial. -/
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
    have hz1 : z = 1 := TwoCocycle.ext <| funext₂ fun σ τ ↦ by
      rw [Subsingleton.elim σ 1, Subsingleton.elim τ 1, z.toFun_one_one_eq_one_of_carry hz one_pos,
        TwoCocycle.toFun_one]
    rw [hz1, BrauerGroup.crossedProductClass_one,
      brauerClass_eq_one_of_pow_eq hζ (pow_one c) hc b.ne_zero]
  have hgd : g ^ d = 1 := by rw [← hL, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have := isCentral hζ hc b.ne_zero
  have := isSimpleRing hζ hc b.ne_zero
  have := finite (a := c) (b := (b : K)) hζ.pow_eq_one
  rw [brauerClass_eq_mk, BrauerGroup.crossedProductClass_def]
  exact BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of K (SymbolAlgebra d ζ c b))
    (B := CSA.of K (CrossedProduct z))
    (algEquivCrossedProduct hs hgs (basis_pow_eq_algebraMap hz hd hgd) hζ hc hL)

end TauCeti.SymbolAlgebra

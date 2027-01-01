/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.CrossedProduct.BrauerClass
public import TauCeti.Algebra.CrossedProduct.Cyclic.Basic
public import TauCeti.Algebra.SymbolAlgebra.CentralSimple
import TauCeti.Algebra.CrossedProduct.Cyclic.Norm
import TauCeti.Algebra.SymbolAlgebra.MatrixCorner
import TauCeti.Algebra.SymbolAlgebra.Split
import TauCeti.FieldTheory.Kummer.Cyclic
import TauCeti.RingTheory.Norm.Equiv

/-!
# Cyclic algebras as crossed products

Let `L` be a commutative `K`-algebra, and let `s ∈ L` and an automorphism `g` of `L/K` satisfy
`s ^ d = c` and `g s = ζ s` for some `c, ζ ∈ K`. If `z` is a `2`-cocycle of `Aut_K(L)` whose
crossed product `(L, Aut_K(L), z)` has `u_g ^ d = b` for some `b ∈ K`, then `s` and `u_g` satisfy
`s ^ d = c`, `u_g ^ d = b` and `u_g s = g(s) u_g = ζ s u_g`, the relations of the symbol algebra
`(c, b)_ζ`. So `x ↦ s`, `y ↦ u_g` defines an algebra map `(c, b)_ζ → (L, Aut_K(L), z)`
(`TauCeti.SymbolAlgebra.toCrossedProduct`).

Now let `L/K` be a field extension of degree `d > 0`, let `ζ ∈ K` be a primitive `d`-th root of
unity, and let `c ≠ 0`. Then `L/K` is finite, and Galois (`TauCeti.isGalois_of_apply_eq_mul`),
`b ≠ 0` because `u_g` is invertible, and since `(c, b)_ζ` is simple and both algebras have
dimension `d²`, the map is an isomorphism (`TauCeti.SymbolAlgebra.algEquivCrossedProduct`).

As `g ^ d = 1`, the relation `u_g ^ d = b` holds for `d > 1` when `z` has the carry values of `b`
at `g` (`TauCeti.CrossedProduct.basis_pow_eq_algebraMap`). Since `g` generates `Gal(L/K)`
(`TauCeti.forall_mem_zpowers_of_apply_eq_mul`), the cyclic cocycle `TauCeti.TwoCocycle.cyclic` of
`b` at `g` is such a cocycle:

`z(gⁱ, gʲ) = b` if `i + j ≥ d`, and `1` otherwise, for `0 ≤ i, j < d`.

Then the cyclic algebra `(c, b)_ζ` is the cyclic crossed product `(L/K, g, b)`, and in the Brauer
group the class of `(c, b)_ζ` is the class of the crossed product of `z`
(`TauCeti.SymbolAlgebra.brauerClass_eq_crossedProductClass`); for `d = 1` both algebras have
dimension one, so both classes are trivial. For `K L : Type`, the class of `z.toCocycles₂` in
Mathlib's group cohomology is then the class `TauCeti.cyclicClass` of `b` at `g`
(`TauCeti.H2π_eq_cyclicClass`), which is how a cyclic algebra meets Galois cohomology.

For a primitive `n`-th root of unity `ζ`, let `L = K(s)` with `s ^ n = a ≠ 0`. The degree `d` of
`L/K` divides `n` and may be smaller. Then `(a, b)_ζ` is a matrix algebra over a cyclic algebra of
degree `d` (`TauCeti.SymbolAlgebra.algEquivMatrixOfPow`), and its class is again the class of
the cyclic cocycle of `b`, at the generator `g` with `g s = ζ ^ (n / d) s`. So `(a, b)_ζ` is split
exactly when `b` is a norm from `L = K(ⁿ√a)`. This last statement does not mention a Brauer class of
`L`, and there `L` may lie in another universe than `K`.

## Main definitions

* `TauCeti.SymbolAlgebra.toCrossedProduct`: the algebra map `(c, b)_ζ → (L, Aut_K(L), z)`,
  `x ↦ s`, `y ↦ u_g`.
* `TauCeti.SymbolAlgebra.algEquivCrossedProduct`: the same map as an algebra equivalence.

## Main results

* `TauCeti.SymbolAlgebra.bijective_toCrossedProduct`: the map is bijective.
* `TauCeti.SymbolAlgebra.brauerClass_eq_crossedProductClass`: the Brauer class of `(c, b)_ζ` is
  the class of the crossed product of the carry cocycle of `b` at `g`.
* `IsPrimitiveRoot.brauerClass_eq_crossedProductClass_cyclic`: the Brauer class of `(a, b)_ζ` is
  the class of the cyclic cocycle of `b`, for `L = K(ⁿ√a)` of any degree.
* `IsPrimitiveRoot.brauerClass_eq_one_iff_mem_normGroup`: `(a, b)_ζ` is split exactly when
  `b` is a norm from `K(ⁿ√a)`.

## References

* P. Gille and T. Szamuely, *Central Simple Algebras and Galois Cohomology* (2006), §2.5 and §4.7.
* C. A. Weibel, *The K-book*, III.6.9.
-/

public section

open IntermediateField Module TauCeti.CrossedProduct

universe u v

namespace TauCeti.SymbolAlgebra

section CrossedProduct

variable {K : Type u} [CommSemiring K] {L : Type v} [CommRing L] [Algebra K L] {d : ℕ}
  {ζ c b : K} {s : L} {g : L ≃ₐ[K] L} {z : TwoCocycle K L}
  (hs : s ^ d = algebraMap K L c) (hgs : g s = algebraMap K L ζ * s)
  (hb : CrossedProduct.basis z g ^ d = algebraMap K (CrossedProduct z) b)

/-- **The symbol algebra `(c, b)_ζ` maps to a crossed product.** If `s ∈ L` has `s ^ d = c` and
`g s = ζ s`, and `u_g ^ d = b` in the crossed product of `z`, then `x ↦ s`, `y ↦ u_g` defines an
algebra map `(c, b)_ζ → (L, Aut_K(L), z)`. -/
noncomputable def toCrossedProduct : SymbolAlgebra d ζ c b →ₐ[K] CrossedProduct z :=
  lift (inc z s) (CrossedProduct.basis z g) (by rw [← map_pow, hs, AlgHom.commutes]) hb
    (by rw [basis_mul_inc, hgs, map_mul, AlgHom.commutes, Algebra.smul_def, mul_assoc])

/-- `toCrossedProduct` sends `x` to `s`. -/
@[simp]
theorem toCrossedProduct_x : toCrossedProduct hs hgs hb x = inc z s := by
  rw [toCrossedProduct, lift_x]

/-- `toCrossedProduct` sends `y` to `u_g`. -/
@[simp]
theorem toCrossedProduct_y : toCrossedProduct hs hgs hb y = CrossedProduct.basis z g := by
  rw [toCrossedProduct, lift_y]

end CrossedProduct

section Field

variable {K : Type u} [Field K] {L : Type v} [Field L] [Algebra K L] {d : ℕ} {ζ c b : K}
  {s : L} {g : L ≃ₐ[K] L} {z : TwoCocycle K L}
  (hs : s ^ d = algebraMap K L c) (hgs : g s = algebraMap K L ζ * s)
  (hb : CrossedProduct.basis z g ^ d = algebraMap K (CrossedProduct z) b)

/-- `toCrossedProduct` is bijective when `ζ` is a primitive `d`-th root of unity, `c ≠ 0` and
`[L : K] = d ≠ 0`: then `L/K` is Galois, `b ≠ 0` because `u_g` is invertible, the cyclic algebra
`(c, b)_ζ` is simple, and both algebras have dimension `d²`. -/
theorem bijective_toCrossedProduct [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : Function.Bijective (toCrossedProduct hs hgs hb) := by
  have hs0 : s ≠ 0 := ne_zero_pow (NeZero.ne d) (hs ▸ (map_ne_zero _).2 hc)
  have : FiniteDimensional K L := Module.finite_of_finrank_pos (hL ▸ NeZero.pos d)
  have := isGalois_of_apply_eq_mul (hL ▸ hζ) hs0 hgs
  -- `u_g` is a unit, so `b = u_g ^ d` is not `0`
  have hb0 : b ≠ 0 := by
    rintro rfl
    simpa [hb] using (isUnit_basis z g).pow d
  have := isSimpleRing hζ hc hb0
  have := finite (a := c) (b := b) hζ.pow_eq_one
  exact AlgHom.bijective_of_finrank_eq _ (by
    rw [finrank_eq hζ.pow_eq_one, CrossedProduct.finrank_eq_finrank_sq, hL])

/-- **The cyclic algebra `(c, b)_ζ` is a crossed product**: for `s ∈ L` with `s ^ d = c ≠ 0` and
`g s = ζ s`, where `ζ` is a primitive `d`-th root of unity and `0 < d = [L : K]`, and a cocycle `z`
with `u_g ^ d = b`, the map `toCrossedProduct`, `x ↦ s`, `y ↦ u_g`, is an algebra isomorphism. -/
noncomputable def algEquivCrossedProduct [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : SymbolAlgebra d ζ c b ≃ₐ[K] CrossedProduct z :=
  AlgEquiv.ofBijective _ (bijective_toCrossedProduct hs hgs hb hζ hc hL)

/-- The algebra homomorphism underlying `algEquivCrossedProduct` is `toCrossedProduct`. -/
@[simp]
theorem algEquivCrossedProduct_toAlgHom [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) :
    (algEquivCrossedProduct hs hgs hb hζ hc hL).toAlgHom = toCrossedProduct hs hgs hb := by
  rw [algEquivCrossedProduct, AlgEquiv.toAlgHom_ofBijective]

/-- `algEquivCrossedProduct` sends `x` to `s`. -/
@[simp]
theorem algEquivCrossedProduct_x [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) : algEquivCrossedProduct hs hgs hb hζ hc hL x = inc z s := by
  rw [algEquivCrossedProduct, AlgEquiv.ofBijective_apply, toCrossedProduct_x]

/-- `algEquivCrossedProduct` sends `y` to `u_g`. -/
@[simp]
theorem algEquivCrossedProduct_y [NeZero d] (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0)
    (hL : finrank K L = d) :
    algEquivCrossedProduct hs hgs hb hζ hc hL y = CrossedProduct.basis z g := by
  rw [algEquivCrossedProduct, AlgEquiv.ofBijective_apply, toCrossedProduct_y]

end Field

/-- **The Brauer class of the cyclic algebra `(c, b)_ζ` is the class of the carry cocycle of `b`
at `g`**, for `s ∈ L` with `s ^ d = c ≠ 0` and `g s = ζ s`, where `ζ` is a primitive `d`-th root
of unity and `d = [L : K]`. For `d > 1` the two algebras are isomorphic
(`algEquivCrossedProduct`, with `u_g ^ d = b` by `TauCeti.CrossedProduct.basis_pow_eq_algebraMap`);
for `d = 1` both algebras are one-dimensional, so both classes are trivial. -/
theorem brauerClass_eq_crossedProductClass {K L : Type u} [Field K] [Field L] [Algebra K L]
    [FiniteDimensional K L] [IsGalois K L] {d : ℕ} [NeZero d] {ζ c : K} {b : Kˣ} {s : L}
    {g : L ≃ₐ[K] L} {z : TwoCocycle K L} (hs : s ^ d = algebraMap K L c)
    (hgs : g s = algebraMap K L ζ * s)
    (hz : ∀ i j, i < d → j < d → z.toFun (g ^ i) (g ^ j) =
      if d ≤ i + j then Units.map (algebraMap K L : K →* L) b else 1)
    (hζ : IsPrimitiveRoot ζ d) (hc : c ≠ 0) (hL : finrank K L = d) :
    brauerClass hζ hc b.ne_zero = BrauerGroup.crossedProductClass z := by
  obtain rfl | hd := (Nat.one_le_iff_ne_zero.2 (NeZero.ne d)).eq_or_lt
  · -- `d = 1`: both algebras are one-dimensional, so both classes are trivial
    rw [brauerClass_eq_one_of_pow_eq hζ (pow_one c) hc b.ne_zero,
      BrauerGroup.crossedProductClass_def, BrauerGroup.mk_eq_one_of_finrank_eq_one]
    exact (CrossedProduct.finrank_eq_finrank_sq z).trans (by rw [hL, one_pow])
  have hgd : g ^ d = 1 := by rw [← hL, ← IsGalois.card_aut_eq_finrank, pow_card_eq_one']
  have := isCentral hζ hc b.ne_zero
  have := isSimpleRing hζ hc b.ne_zero
  have := finite (a := c) (b := (b : K)) hζ.pow_eq_one
  rw [brauerClass_eq_mk, BrauerGroup.crossedProductClass_def]
  exact BrauerGroup.mk_eq_mk_of_algEquiv (A := CSA.of K (SymbolAlgebra d ζ c b))
    (B := CSA.of K (CrossedProduct z))
    (algEquivCrossedProduct hs hgs (basis_pow_eq_algebraMap hz hd hgd) hζ hc hL)

end TauCeti.SymbolAlgebra

namespace IsPrimitiveRoot

open TauCeti TauCeti.SymbolAlgebra

variable {K L : Type u} [Field K] [Field L] [Algebra K L] {n : ℕ} [NeZero n] {ζ a : K} {b : Kˣ}
  {s : L} (hζ : IsPrimitiveRoot ζ n) (ha : a ≠ 0)

/-- **The Brauer class of `(a, b)_ζ` is the class of the cyclic cocycle of `b`** at a generator `g`
of `Gal(L/K)`, for `L = K(s)` with `s ^ n = a` and `g s = ζ ^ (n / [L : K]) s`. The degree of `L/K`
can be a proper divisor of `n`. Such a `g` exists by
`TauCeti.exists_forall_mem_zpowers_apply_eq`. -/
theorem brauerClass_eq_crossedProductClass_cyclic [FiniteDimensional K L] [IsGalois K L]
    (hs : s ^ n = algebraMap K L a) (hgen : K⟮s⟯ = ⊤) {g : L ≃ₐ[K] L}
    (hg : ∀ σ, σ ∈ Subgroup.zpowers g)
    (hgs : g s = algebraMap K L (ζ ^ (n / finrank K L)) * s) :
    brauerClass hζ ha b.ne_zero = BrauerGroup.crossedProductClass (TwoCocycle.cyclic hg b) := by
  obtain ⟨-, -, hdvd, -⟩ := exists_forall_mem_zpowers_apply_eq hζ hs hgen
  obtain ⟨c, hsc, hca⟩ := exists_pow_finrank_eq_algebraMap hζ hs hgen
  -- the cyclic cocycle of `b` at `g` has the carry values of `b` below `d = [L : K]`
  have hz := fun i j ↦ TwoCocycle.cyclic_toFun_pow_of_lt_finrank hg b (i := i) (j := j)
  -- with `n = d * m` and `c = s ^ d`, `(a, b)_ζ` has the class of `(c, b)_{ζ ^ m}`
  have hd : 0 < finrank K L := finrank_pos
  generalize hL : finrank K L = d at *
  obtain ⟨m, rfl⟩ := hdvd
  have : NeZero d := ⟨hd.ne'⟩
  have : NeZero m := ⟨right_ne_zero_of_mul (NeZero.ne (d * m))⟩
  rw [Nat.mul_div_cancel_left m hd] at hgs hca
  subst hca
  have hc : c ≠ 0 := ne_zero_pow (NeZero.ne m) ha
  rw [brauerClass_eq_of_pow d m hζ hc b.ne_zero,
    brauerClass_eq_crossedProductClass hsc hgs hz _ hc hL]

/-- **The cyclic algebra `(a, b)_ζ` is split exactly when `b` is a norm from `K(ⁿ√a)`.** Here
`ζ ∈ K` is a primitive `n`-th root of unity, `a` and `b` are units of `K`, and `L = K(s)` with
`s ^ n = a`. The fields `K` and `L` may lie in different universes. -/
theorem brauerClass_eq_one_iff_mem_normGroup {L : Type v} [Field L] [Algebra K L] {s : L}
    (hs : s ^ n = algebraMap K L a) (hgen : K⟮s⟯ = ⊤) :
    brauerClass hζ ha b.ne_zero = 1 ↔ b ∈ normGroup K L := by
  -- replace `L` by a splitting field `M` of `X ^ n - a` in the universe of `K`
  have := isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ hs hgen
  obtain ⟨M, _, _, ⟨e⟩⟩ : ∃ (M : Type u) (_ : Field M) (_ : Algebra K M), Nonempty (L ≃ₐ[K] M) :=
    ⟨_, _, _, ⟨Polynomial.IsSplittingField.algEquiv L (.X ^ n - .C a)⟩⟩
  have hs' : e s ^ n = algebraMap K M a := by rw [← map_pow, hs, e.commutes]
  have hgen' : K⟮e s⟯ = ⊤ := by
    simpa [adjoin_map, ← AlgHom.fieldRange_eq_map] using
      congrArg (IntermediateField.map (e : L →ₐ[K] M)) hgen
  have := isSplittingField_X_pow_sub_C_of_adjoin_eq_top hζ hs' hgen'
  have := Polynomial.IsSplittingField.finiteDimensional M (.X ^ n - .C a)
  have := isGalois_of_pow_eq_of_adjoin_eq_top hζ hs' hgen'
  obtain ⟨g, hg, -, hgs⟩ := exists_forall_mem_zpowers_apply_eq hζ hs' hgen'
  rw [e.normGroup_eq, hζ.brauerClass_eq_crossedProductClass_cyclic ha hs' hgen' hg hgs,
    BrauerGroup.crossedProductClass_cyclic_eq_one_iff]

end IsPrimitiveRoot

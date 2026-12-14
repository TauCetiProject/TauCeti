/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
public import TauCeti.NumberTheory.NumberField.RingOfIntegers.Transport
public import TauCeti.RingTheory.DedekindDomain.Ideal.Basic

/-!
# Arithmetic functions on nonzero ideals

For the intended number-field applications, an ideal-indexed Dirichlet series should not assign an
arithmetic coefficient to the zero ideal. Excluding it ensures that ideal convolution never
considers factorizations through the zero ideal. This file introduces the carrier on which the
norm regrouping, ideal convolution, Euler products, and summatory functions of
`TauCeti/NumberTheory/ArithmeticDirichletSeries/` are built, parameterized over an arbitrary field:

* `TauCeti.IdealArithmeticFunction K` is a complex-valued function on the nonzero ideals of
  `𝓞 K`;
* `TauCeti.IdealArithmeticFunction.zeroExtend` is its canonical extension to all integral ideals,
  with value zero at the zero ideal;
* `TauCeti.IdealArithmeticFunction.restrict` restricts a function on all ideals to the nonzero
  ideals;
* `TauCeti.IdealArithmeticFunction.map`: functoriality under an isomorphism `K ≃+* L` of the
  ambient fields, as a `ℂ`-algebra isomorphism of the pointwise algebras.

It also carries the multiplicativity predicate
`TauCeti.IdealArithmeticFunction.IsMultiplicative` — value `1` at the unit ideal, multiplicative on
relatively prime nonzero ideals — together with its two factorization consequences:
`IsMultiplicative.map_prod` for a pairwise relatively prime finite product, and, over a number
field, `IsMultiplicative.map_prod_pow` for a prime-power factorization of a nonzero ideal, the
factorizations themselves being supplied by `Ideal.exists_eq_prod_pow`. Two comparison
principles follow: multiplicative functions agreeing on all prime powers are equal
(`IsMultiplicative.eq_of_forall_primeIdealPow`), and a bound on the prime-power values in norm
bounds every value (`IsMultiplicative.norm_apply_le`).

The two operations are inverse precisely on functions vanishing at the zero ideal. The resulting
existence-and-uniqueness API is recorded without exposing the implementation of `zeroExtend`:
`TauCeti.IdealArithmeticFunction.existsUnique_zeroExtend_eq` characterizes its image, while
`TauCeti.IdealArithmeticFunction.zeroExtend_injective` says that no information is lost.

The extension respects the pointwise additive, scalar, and multiplicative operations. It does not
preserve the pointwise unit: the constant-one function on all ideals takes value one at the zero
ideal, and therefore cannot be a zero extension. The theorem
`TauCeti.IdealArithmeticFunction.not_exists_zeroExtend_eq_one` records this as a rejection test.

The completely multiplicative and unitary weights of
`TauCeti/NumberTheory/ArithmeticDirichletSeries/Weight.lean` are special coefficient systems on
this general carrier, not replacements for it.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VII.
* G. Tenenbaum, *Introduction to Analytic and Probabilistic Number Theory*, Chapters II--III.
-/

public section

namespace TauCeti

open NumberField nonZeroDivisors

variable (K : Type*) [Field K]

/-- An **ideal arithmetic function** over a field `K`: a complex-valued function on the nonzero
ideals of `𝓞 K`.

The domain is `(Ideal (𝓞 K))⁰`, Mathlib's non-zero-divisor submonoid. Since the ring of integers is
a domain, its elements are exactly the ideals different from `⊥`. For number fields, keeping `⊥`
out of the carrier ensures that later divisor sums use only the nonzero-ideal factorization
theory. -/
abbrev IdealArithmeticFunction := (Ideal (𝓞 K))⁰ → ℂ

namespace IdealArithmeticFunction

variable {K}

/-- An ideal arithmetic function is multiplicative when it takes the unit ideal to `1` and
respects products of relatively prime nonzero ideals. This is weaker than the complete
multiplicativity carried by `MultiplicativeIdealWeight`. -/
structure IsMultiplicative (f : IdealArithmeticFunction K) : Prop where
  /-- A multiplicative ideal arithmetic function takes the unit ideal to `1`. -/
  map_one : f 1 = 1
  /-- A multiplicative ideal arithmetic function respects products of relatively prime ideals. -/
  map_mul_of_isRelPrime {I J : (Ideal (𝓞 K))⁰}
    (hIJ : IsRelPrime (I : Ideal (𝓞 K)) (J : Ideal (𝓞 K))) : f (I * J) = f I * f J

/-- The everywhere-one ideal arithmetic function is multiplicative. -/
theorem isMultiplicative_one : IsMultiplicative (1 : IdealArithmeticFunction K) := by
  constructor <;> simp

/-- Pointwise products of multiplicative ideal arithmetic functions are multiplicative. -/
theorem IsMultiplicative.mul {f g : IdealArithmeticFunction K}
    (hf : f.IsMultiplicative) (hg : g.IsMultiplicative) : (f * g).IsMultiplicative := by
  refine ⟨by simp [hf.map_one, hg.map_one], fun hIJ ↦ ?_⟩
  rw [Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hf.map_mul_of_isRelPrime hIJ,
    hg.map_mul_of_isRelPrime hIJ]
  ring

/-- Complex conjugation preserves multiplicativity of ideal arithmetic functions. -/
theorem IsMultiplicative.star {f : IdealArithmeticFunction K} (hf : f.IsMultiplicative) :
    (star f).IsMultiplicative := by
  refine ⟨by simp [hf.map_one], fun hIJ ↦ ?_⟩
  simp only [Pi.star_apply, hf.map_mul_of_isRelPrime hIJ, star_mul']

section Factorization

open IsDedekindDomain (HeightOneSpectrum)

variable {f : IdealArithmeticFunction K}

/-- **A multiplicative ideal arithmetic function factors over pairwise relatively prime
products.** This is the ideal analogue of Mathlib's
`ArithmeticFunction.IsMultiplicative.map_prod`.

Passing from a pairwise hypothesis to relative primality against the whole product is exactly
Mathlib's `IsRelPrime.prod_right`, which needs `DecompositionMonoid (Ideal (𝓞 K))`; that is all
the ambient arithmetic this statement uses, and `[NumberField K]` supplies it. -/
theorem IsMultiplicative.map_prod [DecompositionMonoid (Ideal (𝓞 K))] (hf : f.IsMultiplicative)
    {ι : Type*} (g : ι → (Ideal (𝓞 K))⁰)
    (s : Finset ι) (hs : (s : Set ι).Pairwise fun i j ↦ IsRelPrime (g i : Ideal (𝓞 K)) (g j)) :
    f (∏ i ∈ s, g i) = ∏ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hf.map_one
  | insert i s hi ih =>
      have hrel : IsRelPrime ((g i : Ideal (𝓞 K)))
          ((∏ j ∈ s, g j : (Ideal (𝓞 K))⁰) : Ideal (𝓞 K)) := by
        rw [Submonoid.coe_finsetProd]
        exact IsRelPrime.prod_right fun j hj ↦
          hs (by simp) (by simp [hj]) (by rintro rfl; exact hi hj)
      rw [Finset.prod_insert hi, Finset.prod_insert hi, hf.map_mul_of_isRelPrime hrel,
        ih (hs.mono (by rw [Finset.coe_insert]; exact Set.subset_insert i s))]

variable [NumberField K]

/-- **A multiplicative ideal arithmetic function factors over a prime-power factorization.**
Unique factorization writes every nonzero ideal as a product `∏ P ∈ S, P ^ e P` over a finite set
of height-one primes (`Ideal.exists_eq_prod_pow`), and a multiplicative `f` takes such a product to
the product of its values on the prime powers. -/
theorem IsMultiplicative.map_prod_pow (hf : f.IsMultiplicative)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (e : HeightOneSpectrum (𝓞 K) → ℕ)
    (A : (Ideal (𝓞 K))⁰) (hA : (A : Ideal (𝓞 K)) = ∏ P ∈ S, P.asIdeal ^ e P) :
    f A = ∏ P ∈ S,
      f ⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩ := by
  -- The hypothesis is an equality of ideals; `Subtype.ext` turns it into one of nonzero ideals.
  have hAeq : A = ∏ P ∈ S,
      (⟨P.asIdeal ^ e P, mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _ P.ne_bot)⟩ :
        (Ideal (𝓞 K))⁰) :=
    Subtype.ext (by rw [hA, Submonoid.coe_finsetProd])
  rw [hAeq]
  -- Powers of distinct height-one primes are relatively prime.
  refine hf.map_prod _ S fun P _ Q _ hPQ ↦ ?_
  exact ((Ideal.isPrimeTo_asIdeal_iff.mpr (by simpa using hPQ)).pow (e P)).isRelPrime
    (Ideal.isPrimeTo_compl_singleton_iff.mpr ⟨e Q, rfl⟩)

/-- `IsMultiplicative.map_prod_pow` with the prime powers written as
`IsDedekindDomain.HeightOneSpectrum.primeIdealPow`. -/
theorem IsMultiplicative.map_prod_primeIdealPow (hf : f.IsMultiplicative)
    (S : Finset (HeightOneSpectrum (𝓞 K))) (e : HeightOneSpectrum (𝓞 K) → ℕ)
    (A : (Ideal (𝓞 K))⁰) (hA : (A : Ideal (𝓞 K)) = ∏ P ∈ S, P.asIdeal ^ e P) :
    f A = ∏ P ∈ S, f (P.primeIdealPow (e P)) :=
  (hf.map_prod_pow S e A hA).trans <| Finset.prod_congr rfl fun P _ ↦
    congrArg f (Subtype.ext (P.coe_primeIdealPow (e P)).symm)

variable {g : IdealArithmeticFunction K}

/-- **Multiplicative functions are determined by their prime-power values.** -/
theorem IsMultiplicative.eq_of_forall_primeIdealPow (hf : f.IsMultiplicative)
    (hg : g.IsMultiplicative)
    (h : ∀ (P : HeightOneSpectrum (𝓞 K)) (n : ℕ), f (P.primeIdealPow n) = g (P.primeIdealPow n)) :
    f = g := by
  funext I
  obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
  rw [hf.map_prod_primeIdealPow S e I hI, hg.map_prod_primeIdealPow S e I hI]
  exact Finset.prod_congr rfl fun P _ ↦ h P (e P)

/-- **A bound at the prime powers bounds a multiplicative function everywhere.** If every
prime-power value of `f` is at most the corresponding value of `g` in norm, then so is every
value. -/
theorem IsMultiplicative.norm_apply_le (hf : f.IsMultiplicative) (hg : g.IsMultiplicative)
    (h : ∀ (P : HeightOneSpectrum (𝓞 K)) (n : ℕ),
      ‖f (P.primeIdealPow n)‖ ≤ ‖g (P.primeIdealPow n)‖) (I : (Ideal (𝓞 K))⁰) :
    ‖f I‖ ≤ ‖g I‖ := by
  obtain ⟨S, e, hI⟩ := Ideal.exists_eq_prod_pow (nonZeroDivisors.coe_ne_zero I)
  rw [hf.map_prod_primeIdealPow S e I hI, hg.map_prod_primeIdealPow S e I hI, norm_prod,
    norm_prod]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun P _ ↦ h P (e P)

end Factorization

/-- Extend an ideal arithmetic function to all integral ideals by assigning zero to `⊥`.

Use `zeroExtend_bot` and `zeroExtend_coe` to simplify its two characteristic cases, rather than
unfolding this definition. -/
noncomputable def zeroExtend (f : IdealArithmeticFunction K) : Ideal (𝓞 K) → ℂ := fun I =>
  Function.extend Subtype.val f 0 I

private theorem zeroExtend_eq_extend (f : IdealArithmeticFunction K) :
    f.zeroExtend = Function.extend Subtype.val f 0 := (rfl)

/-- Restrict a function on all integral ideals to the nonzero ideals. -/
def restrict (g : Ideal (𝓞 K) → ℂ) : IdealArithmeticFunction K := fun I => g I

@[simp]
theorem restrict_apply (g : Ideal (𝓞 K) → ℂ) (I : (Ideal (𝓞 K))⁰) : restrict g I = g I := by
  simp [restrict]

/-- The zero extension is zero at the zero ideal. -/
@[simp]
theorem zeroExtend_bot (f : IdealArithmeticFunction K) : f.zeroExtend ⊥ = 0 := by
  simp [zeroExtend]

/-- Away from `⊥`, the zero extension is the original ideal arithmetic function. -/
@[simp]
theorem zeroExtend_of_ne (f : IdealArithmeticFunction K) {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    f.zeroExtend I = f ⟨I, by simpa using hI⟩ := by
  rw [zeroExtend]
  exact Function.extend_val_apply (by simpa using hI)

/-- The zero extension agrees with the original function on every nonzero ideal. -/
@[simp]
theorem zeroExtend_coe (f : IdealArithmeticFunction K) (I : (Ideal (𝓞 K))⁰) :
    f.zeroExtend I = f I := by
  exact Subtype.val_injective.extend_apply f 0 I

/-- Restricting a zero extension recovers the original ideal arithmetic function. -/
@[simp]
theorem restrict_zeroExtend (f : IdealArithmeticFunction K) : restrict f.zeroExtend = f := by
  funext I
  simp

/-- Extending a restriction recovers a function on all ideals exactly when it vanishes at `⊥`. -/
@[simp]
theorem zeroExtend_restrict {g : Ideal (𝓞 K) → ℂ} (hg : g ⊥ = 0) :
    (restrict g).zeroExtend = g := by
  funext I
  by_cases hI : I = ⊥
  · simpa [hI] using hg.symm
  · simp [hI]

/-- A function on all ideals is a zero extension if and only if it vanishes at `⊥`. -/
theorem exists_zeroExtend_eq_iff {g : Ideal (𝓞 K) → ℂ} :
    (∃ f : IdealArithmeticFunction K, f.zeroExtend = g) ↔ g ⊥ = 0 := by
  constructor
  · rintro ⟨f, rfl⟩
    exact zeroExtend_bot f
  · intro hg
    exact ⟨restrict g, zeroExtend_restrict hg⟩

/-- Zero extension is injective: its values on nonzero ideals retain the entire function. -/
theorem zeroExtend_injective :
    Function.Injective (zeroExtend : IdealArithmeticFunction K → Ideal (𝓞 K) → ℂ) :=
  Function.extend_injective
    (f := (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K))) Subtype.val_injective
      (0 : Ideal (𝓞 K) → ℂ)

/-- Two zero extensions agree exactly when the underlying ideal arithmetic functions agree. -/
@[simp]
theorem zeroExtend_eq_iff {f g : IdealArithmeticFunction K} :
    f.zeroExtend = g.zeroExtend ↔ f = g := zeroExtend_injective.eq_iff

/-- A function on all ideals that vanishes at `⊥` is the zero extension of a unique ideal
arithmetic function. -/
theorem existsUnique_zeroExtend_eq {g : Ideal (𝓞 K) → ℂ} (hg : g ⊥ = 0) :
    ∃! f : IdealArithmeticFunction K, f.zeroExtend = g := by
  refine ⟨restrict g, zeroExtend_restrict hg, fun f hf => ?_⟩
  exact zeroExtend_injective (hf.trans (zeroExtend_restrict hg).symm)

/-- The zero extension is zero exactly at `⊥` when the original function has no zero values. -/
theorem zeroExtend_eq_zero_iff (f : IdealArithmeticFunction K)
    (hf : ∀ I, f I ≠ 0) {I : Ideal (𝓞 K)} : f.zeroExtend I = 0 ↔ I = ⊥ := by
  constructor
  · intro h
    by_contra hI
    exact hf ⟨I, by simpa using hI⟩ ((zeroExtend_of_ne f hI).symm.trans h)
  · rintro rfl
    exact zeroExtend_bot f

/-- If the original function does not vanish, its zero extension is nonzero at every nonzero
ideal. -/
theorem zeroExtend_ne_zero (f : IdealArithmeticFunction K) (hf : ∀ I, f I ≠ 0)
    {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) : f.zeroExtend I ≠ 0 := by
  intro hzero
  exact hI ((zeroExtend_eq_zero_iff f hf).mp hzero)

/-! ## Compatibility with pointwise operations -/

/-- Zero extension preserves the pointwise zero function. -/
@[simp]
theorem zeroExtend_zero : zeroExtend (0 : IdealArithmeticFunction K) = 0 := by
  simp [zeroExtend_eq_extend]

/-- Zero extension preserves pointwise addition. -/
@[simp]
theorem zeroExtend_add (f g : IdealArithmeticFunction K) :
    zeroExtend (f + g) = f.zeroExtend + g.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_add (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f g 0 0)

/-- Zero extension preserves pointwise negation. -/
@[simp]
theorem zeroExtend_neg (f : IdealArithmeticFunction K) : zeroExtend (-f) = -f.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_neg (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f 0)

/-- Zero extension preserves pointwise subtraction. -/
@[simp]
theorem zeroExtend_sub (f g : IdealArithmeticFunction K) :
    zeroExtend (f - g) = f.zeroExtend - g.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_sub (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f g 0 0)

/-- Zero extension preserves pointwise complex scalar multiplication. -/
@[simp]
theorem zeroExtend_smul (c : ℂ) (f : IdealArithmeticFunction K) :
    zeroExtend (c • f) = c • f.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_smul c (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f 0)

/-- Zero extension preserves pointwise multiplication. -/
@[simp]
theorem zeroExtend_mul (f g : IdealArithmeticFunction K) :
    zeroExtend (f * g) = f.zeroExtend * g.zeroExtend := by
  simpa [zeroExtend_eq_extend] using
    (Function.extend_mul (Subtype.val : (Ideal (𝓞 K))⁰ → Ideal (𝓞 K)) f g 0 0)

/-- **The constant `1` on all ideals is not a zero extension.** The everywhere-one function on
*all* integral ideals is not the zero extension of any ideal arithmetic function, since its value
at `⊥` is one rather than zero. Compare `TauCeti.IdealArithmeticFunction.zeroExtend_one_apply`,
which computes the zero extension of the constant function `1` on the *nonzero* ideals. -/
theorem not_exists_zeroExtend_eq_one :
    ¬ ∃ f : IdealArithmeticFunction K, f.zeroExtend = (1 : Ideal (𝓞 K) → ℂ) := by
  rw [exists_zeroExtend_eq_iff]
  exact one_ne_zero

/-- The constant-one function on nonzero ideals extends to the indicator of ideals unequal to
`⊥`. -/
theorem zeroExtend_one_apply (I : Ideal (𝓞 K)) :
    (1 : IdealArithmeticFunction K).zeroExtend I = if I = ⊥ then 0 else 1 := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · simp
  · simp [hI]

/-!
### Functoriality under an isomorphism of fields
-/

section Transport

variable {L M : Type*} [Field L] [Field M]

/-- The zero extension of the pulled-back function `J ↦ f.zeroExtend (comap σ J)` is the
pullback of the zero extension of `f`, at the zero ideal too. -/
private theorem zeroExtend_comap (e : K ≃+* L) (f : IdealArithmeticFunction K)
    (I : Ideal (𝓞 L)) :
    zeroExtend (fun J : (Ideal (𝓞 L))⁰ ↦
        f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 L)))) I =
      f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) I) := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · rw [zeroExtend_bot, Ideal.comap_bot_of_injective
      (RingOfIntegers.mapRingEquiv e : 𝓞 K →+* 𝓞 L) (RingOfIntegers.mapRingEquiv e).injective,
      zeroExtend_bot]
  · rw [zeroExtend_of_ne _ hI]

/-- **Transport along an isomorphism of fields.** An isomorphism `e : K ≃+* L` carries an ideal
arithmetic function for `K` to one for `L`: the value at a nonzero ideal of `𝓞 L` is the value
of `f` at its preimage in `𝓞 K` under `NumberField.RingOfIntegers.mapRingEquiv e`. It is an
isomorphism of the pointwise `ℂ`-algebras, with inverse the transport along `e.symm`, so
`map_zero`, `map_one`, `map_add`, `map_mul`, `map_sub`, `map_neg` and `map_smul` apply. -/
noncomputable def map (e : K ≃+* L) :
    IdealArithmeticFunction K ≃ₐ[ℂ] IdealArithmeticFunction L where
  toFun f J := f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 L)))
  invFun g I := g.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e.symm) (I : Ideal (𝓞 K)))
  left_inv f := zeroExtend_injective <| funext fun I ↦ by
    rw [zeroExtend_comap, zeroExtend_comap, Ideal.comap_mapRingEquiv_trans,
      e.self_trans_symm, Ideal.comap_mapRingEquiv_refl]
  right_inv g := zeroExtend_injective <| funext fun I ↦ by
    rw [zeroExtend_comap, zeroExtend_comap, Ideal.comap_mapRingEquiv_trans,
      e.symm_trans_self, Ideal.comap_mapRingEquiv_refl]
  map_mul' f g := by
    ext J
    simp
  map_add' f g := by
    ext J
    simp
  map_smul' c f := by
    ext J
    simp

/-- Defining equation of `TauCeti.IdealArithmeticFunction.map`: the value at a nonzero ideal
of `𝓞 L` is the zero extension of `f` at its preimage in `𝓞 K`. -/
@[simp]
theorem map_apply (e : K ≃+* L) (f : IdealArithmeticFunction K) (J : (Ideal (𝓞 L))⁰) :
    map e f J = f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) (J : Ideal (𝓞 L))) :=
  (rfl)

/-- The inverse of transport along `e` is transport along `e.symm`. -/
@[simp]
theorem map_symm (e : K ≃+* L) :
    (map e).symm = map e.symm := (rfl)

/-- **Transport is compatible with extension by zero**: both extensions send an ideal of `𝓞 L`
to the value of `f` at its preimage in `𝓞 K`, the zero ideal included. -/
@[simp]
theorem zeroExtend_map (e : K ≃+* L) (f : IdealArithmeticFunction K) (I : Ideal (𝓞 L)) :
    (map e f).zeroExtend I =
      f.zeroExtend (Ideal.comap (RingOfIntegers.mapRingEquiv e) I) :=
  zeroExtend_comap e f I

/-- Transporting along the identity field isomorphism is the identity. -/
@[simp]
theorem map_id (f : IdealArithmeticFunction K) : map (RingEquiv.refl K) f = f :=
  zeroExtend_injective <| funext fun I ↦ by
    rw [zeroExtend_map, Ideal.comap_mapRingEquiv_refl]

/-- **Transport is functorial**: transporting along `e` and then along `e'` is the same as
transporting along `e.trans e'`. -/
theorem map_map (e : K ≃+* L) (e' : L ≃+* M) (f : IdealArithmeticFunction K) :
    map e' (map e f) = map (e.trans e') f :=
  zeroExtend_injective <| funext fun I ↦ by
    rw [zeroExtend_map, zeroExtend_map, zeroExtend_map, Ideal.comap_mapRingEquiv_trans]

end Transport

end IdealArithmeticFunction

end TauCeti

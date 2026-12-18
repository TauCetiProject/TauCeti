/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Finite.PrimitivePolynomial.Order
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.RingTheory.Norm.Basic
import TauCeti.FieldTheory.Finite.Irreducible
import TauCeti.FieldTheory.Finite.Irreducible.Order
import TauCeti.RingTheory.AdjoinRoot.Card

/-!
# Primitive polynomials and their constant term

Let `K` be a finite field with `q` elements and `f` a monic polynomial of degree `m` over `K`.
Write `R = (q ^ m - 1) / (q - 1)` and let `r` be the least `r ≥ 1` such that `X ^ r` is congruent
to a constant modulo `f`. Then `f` is primitive exactly when `(-1) ^ m f(0)` has order `q - 1` in
`K` and `r = R`, and in that case `X ^ R ≡ (-1) ^ m f(0)` modulo `f`.

The congruence holds for every monic irreducible `f`: the norm from `K[X]/(f)` to `K` of the class
`α` of `X` is `(-1) ^ m f(0)`, and it is `α ^ R` (`FiniteField.algebraMap_norm_eq_pow`). A first
step is the identity `order f = orderOf a * r` when `X ^ r ≡ a` modulo `f` with `r` least. For the
converse, `f` then has order dividing `q ^ m - 1`, prime to the characteristic, so it is separable;
if `f = g h` with `g`, `h` of positive degree, an exponent `d` with `f ∣ X ^ d - 1` and
`(q - 1) d ≤ (q ^ deg g - 1) (q ^ deg h - 1) < q ^ m - 1` contradicts the choice of `r`.

## Main results

* `Polynomial.order_eq_orderOf_mul`: if `r ≥ 1` is least with `X ^ r ≡ a` modulo `f` for a
  constant `a`, then the order of `f` is `orderOf a * r`.
* `Polynomial.Monic.dvd_X_pow_sub_C_of_irreducible`: a monic irreducible `f` of degree `m` divides
  `X ^ R - (-1) ^ m f(0)`.
* `Polynomial.isPrimitivePolynomial_iff_orderOf_coeff_zero`: the characterization of primitive
  polynomials by the constant term.

## References

* R. Lidl and H. Niederreiter, *Finite Fields*, 2nd ed., 1997, Lemma 3.17 and Theorem 3.18,
  pp. 89–91.
-/

public section

namespace Polynomial

/-- `f ∣ X ^ n - c` says that the root of `f` in `R[X]/(f)` has `n`-th power `c`. -/
private theorem dvd_X_pow_sub_C_iff {R : Type*} [CommRing R] {f : R[X]} (n : ℕ) (c : R) :
    f ∣ X ^ n - C c ↔ AdjoinRoot.root f ^ n = AdjoinRoot.of f c := by
  rw [← AdjoinRoot.mk_eq_zero, map_sub, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, sub_eq_zero]

/-- If `X ^ r ≡ c` modulo `f` with `r ≥ 1` dividing the order of `f`, the order of `f` is
`orderOf c * r`. -/
private theorem orderOf_mul_eq_order {R : Type*} [CommRing R] [IsDomain R] {f : R[X]}
    (hf : 0 < f.natDegree) {r : ℕ} {c : R} (hr : 0 < r) (hc : f ∣ X ^ r - C c)
    (hdvd : r ∣ f.order) : orderOf c * r = f.order := by
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (natDegree_pos_iff_degree_pos.mp hf).ne'
  have ho : orderOf (AdjoinRoot.of f c) = orderOf c :=
    orderOf_injective (AdjoinRoot.of f).toMonoidHom hinj c
  rw [order_eq_orderOf_root] at hdvd ⊢
  rw [← ho, ← (dvd_X_pow_sub_C_iff r c).mp hc, orderOf_pow_of_dvd hr.ne' hdvd,
    Nat.div_mul_cancel hdvd]

/-- If `g` and `h` are coprime with orders dividing `(q - 1) e₁` and `(q - 1) e₂`, the order of
`g h` divides `(q - 1) e₁ e₂`. -/
private theorem order_mul_dvd {R : Type*} [CommRing R] {g h : R[X]} (hco : IsCoprime g h)
    {e₁ e₂ : ℕ} (h₁ : g.order ∣ (Nat.card R - 1) * e₁) (h₂ : h.order ∣ (Nat.card R - 1) * e₂) :
    (g * h).order ∣ (Nat.card R - 1) * (e₁ * e₂) := by
  rw [← dvd_X_pow_sub_one_iff_order_dvd]
  refine hco.mul_dvd ?_ ?_ <;> rw [dvd_X_pow_sub_one_iff_order_dvd]
  · exact h₁.trans (by rw [← mul_assoc]; exact dvd_mul_right _ _)
  · exact h₂.trans (by rw [mul_left_comm]; exact dvd_mul_left _ _)

/-- If the least `r ≥ 1` with `X ^ r` congruent to a constant modulo a monic `f` is
`(q ^ m - 1) / (q - 1)`, then `m ≥ 1`: for `m = 0` the polynomial is `1`, with `r = 1`. -/
private theorem one_le_natDegree_of_sInf_eq {R : Type*} [CommRing R] {f : R[X]} (hf : f.Monic)
    (hr : sInf {r : ℕ | 0 < r ∧ ∃ c : R, f ∣ X ^ r - C c} =
      (Nat.card R ^ f.natDegree - 1) / (Nat.card R - 1)) :
    1 ≤ f.natDegree := by
  by_contra! h
  have h0 : f.natDegree = 0 := by omega
  rw [h0, pow_zero, Nat.sub_self, Nat.zero_div] at hr
  have hmem := Nat.sInf_mem (s := {r : ℕ | 0 < r ∧ ∃ c : R, f ∣ X ^ r - C c})
    ⟨1, one_pos, 0, eq_one_of_monic_natDegree_zero hf h0 ▸ one_dvd _⟩
  rw [hr] at hmem
  exact lt_irrefl 0 hmem.1

variable {K : Type*} [Field K] {f : K[X]}

/-- **Lidl–Niederreiter, Lemma 3.17.** If `r ≥ 1` is least such that `X ^ r` is congruent to a
constant modulo `f`, and `X ^ r ≡ a` modulo `f`, then the order of `f` is `orderOf a * r`. -/
theorem order_eq_orderOf_mul (hf : 0 < f.natDegree) {r : ℕ} {a : K}
    (hr : IsLeast {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} r) (ha : f ∣ X ^ r - C a) :
    f.order = orderOf a * r := by
  obtain ⟨⟨hr0, -⟩, hmin⟩ := hr
  have hinj := AdjoinRoot.of.injective_of_degree_ne_zero (natDegree_pos_iff_degree_pos.mp hf).ne'
  have := hinj.nontrivial
  have hα := (dvd_X_pow_sub_C_iff r a).mp ha
  have h1 : AdjoinRoot.root f ^ f.order = 1 := by
    rw [order_eq_orderOf_root]
    exact pow_orderOf_eq_one _
  rcases Nat.eq_zero_or_pos f.order with h0 | hpos
  · -- If `X` has infinite order modulo `f`, so has `X ^ r ≡ a`.
    have ho : orderOf (AdjoinRoot.of f a) = orderOf a :=
      orderOf_injective (AdjoinRoot.of f).toMonoidHom hinj a
    rw [order_eq_orderOf_root, orderOf_eq_zero_iff] at h0
    rw [order_eq_orderOf_root, orderOf_eq_zero_iff.mpr h0, eq_comm, mul_eq_zero, ← ho, ← hα,
      orderOf_eq_zero_iff]
    exact Or.inl fun h ↦ h0 (h.of_pow hr0.ne')
  refine (orderOf_mul_eq_order hf hr0 ha ?_).symm
  -- The remainder `s` of the order modulo `r` has `X ^ s` congruent to a constant, so `s = 0`.
  set n := f.order
  rw [← Nat.div_add_mod n r, pow_add, pow_mul, hα, ← map_pow] at h1
  have hu : a ^ (n / r) ≠ 0 := by
    rintro h
    rw [h, map_zero, zero_mul] at h1
    exact zero_ne_one h1
  by_contra hnd
  refine (Nat.mod_lt n hr0).not_ge (hmin ⟨Nat.pos_of_ne_zero fun h ↦ hnd
    (Nat.dvd_of_mod_eq_zero h), (a ^ (n / r))⁻¹, (dvd_X_pow_sub_C_iff _ _).mpr ?_⟩)
  calc AdjoinRoot.root f ^ (n % r)
      = AdjoinRoot.of f ((a ^ (n / r))⁻¹ * a ^ (n / r)) * AdjoinRoot.root f ^ (n % r) := by
        rw [inv_mul_cancel₀ hu, map_one, one_mul]
    _ = AdjoinRoot.of f (a ^ (n / r))⁻¹ := by rw [map_mul, mul_assoc, h1, mul_one]

/-- A monic irreducible polynomial `f` of degree `m` over a field with `q` elements divides
`X ^ ((q ^ m - 1) / (q - 1)) - (-1) ^ m f(0)`: the right side is the norm of the class of `X` in
`K[X]/(f)`. -/
theorem Monic.dvd_X_pow_sub_C_of_irreducible [Finite K] (hf : f.Monic) (hi : Irreducible f) :
    f ∣ X ^ ((Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) -
      C ((-1) ^ f.natDegree * f.coeff 0) := by
  have := Fact.mk hi
  have := AdjoinRoot.finite_of_ne_zero hf.ne_zero
  rw [dvd_X_pow_sub_C_iff, ← AdjoinRoot.natCard_eq_pow_natDegree_of_monic hf,
    ← AdjoinRoot.algebraMap_eq, ← FiniteField.algebraMap_norm_eq_pow,
    ← AdjoinRoot.powerBasis_gen hf.ne_zero, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly,
    AdjoinRoot.minpoly_powerBasis_gen_of_monic hf, AdjoinRoot.powerBasis_dim]

/-- A polynomial of positive degree over a field that is not irreducible is a product of two
polynomials of positive degree. -/
private theorem exists_eq_mul_of_not_irreducible {g : K[X]} (hg : 0 < g.natDegree)
    (hi : ¬Irreducible g) :
    ∃ g₁ g₂ : K[X], g = g₁ * g₂ ∧ 0 < g₁.natDegree ∧ 0 < g₂.natDegree := by
  obtain ⟨g₁, g₂, rfl, h₁, h₂⟩ : ∃ g₁ g₂, g = g₁ * g₂ ∧ ¬IsUnit g₁ ∧ ¬IsUnit g₂ := by
    simpa [irreducible_iff, not_isUnit_of_natDegree_pos g hg] using hi
  have hne := mul_ne_zero_iff.mp (ne_zero_of_natDegree_gt hg)
  exact ⟨g₁, g₂, rfl, natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hne.1 h₁),
    natDegree_pos_iff_degree_pos.mpr (degree_pos_of_ne_zero_of_nonunit hne.2 h₂)⟩

/-- Over a field with `q` elements, an element of finite order has order dividing `q - 1`. For
an infinite field `q - 1 = 0`. -/
private theorem orderOf_dvd_card_sub_one {c : K} (hc : orderOf c ≠ 0) :
    orderOf c ∣ Nat.card K - 1 := by
  rcases finite_or_infinite K with _ | _
  swap
  · rw [Nat.card_eq_zero_of_infinite]
    exact dvd_zero _
  have := Fintype.ofFinite K
  rw [Nat.card_eq_fintype_card]
  exact orderOf_dvd_of_pow_eq_one
    (FiniteField.pow_card_sub_one_eq_one c (orderOf_ne_zero_iff.mp hc).isUnit.ne_zero)

variable [Finite K]

/-- For `a + b ≥ 1`, `x ≤ q ^ a - 1` and `y ≤ q ^ b - 1` give `x y < q ^ (a + b) - 1`. -/
private theorem mul_lt_card_pow_add_sub_one {a b x y : ℕ} (hab : 0 < a + b)
    (hx : x ≤ Nat.card K ^ a - 1) (hy : y ≤ Nat.card K ^ b - 1) :
    x * y < Nat.card K ^ (a + b) - 1 := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rw [pow_zero, Nat.sub_self, Nat.le_zero] at hx
    rw [hx, zero_mul, zero_add]
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow (by omega) hq)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rw [pow_zero, Nat.sub_self, Nat.le_zero] at hy
    rw [hy, mul_zero, add_zero]
    exact Nat.sub_pos_of_lt (Nat.one_lt_pow ha.ne' hq)
  have hqa : 2 ≤ Nat.card K ^ a := (Nat.le_self_pow ha.ne' _).trans' hq
  have hqb : 2 ≤ Nat.card K ^ b := (Nat.le_self_pow hb.ne' _).trans' hq
  rw [pow_add]
  calc x * y ≤ (Nat.card K ^ a - 1) * (Nat.card K ^ b - 1) := Nat.mul_le_mul hx hy
    _ < Nat.card K ^ a * Nat.card K ^ b - 1 := by
      zify [(by omega : 1 ≤ Nat.card K ^ a), (by omega : 1 ≤ Nat.card K ^ b),
        (by nlinarith : 1 ≤ Nat.card K ^ a * Nat.card K ^ b)]
      nlinarith

/-- A separable polynomial `g` of degree `k ≥ 1` with `g(0) ≠ 0` over a field with `q` elements
divides `X ^ ((q - 1) e) - 1` for some `e ≥ 1` with `(q - 1) e ≤ q ^ k - 1`. -/
private theorem exists_order_dvd_card_sub_one_mul {g : K[X]} (hs : g.Separable)
    (hc : g.coeff 0 ≠ 0) (hg : 0 < g.natDegree) :
    ∃ e, 0 < e ∧ g.order ∣ (Nat.card K - 1) * e ∧
      (Nat.card K - 1) * e ≤ Nat.card K ^ g.natDegree - 1 := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  induction hn : g.natDegree using Nat.strong_induction_on generalizing g with
  | _ n ih =>
  subst hn
  by_cases hi : Irreducible g
  · -- An irreducible `g` has order dividing `q ^ k - 1 = (q - 1) R`.
    have hdvd : Nat.card K - 1 ∣ Nat.card K ^ g.natDegree - 1 := by
      simpa using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 g.natDegree
    refine ⟨(Nat.card K ^ g.natDegree - 1) / (Nat.card K - 1), Nat.div_pos ?_ (by omega), ?_,
      (Nat.mul_div_cancel' hdvd).le⟩
    · exact Nat.sub_le_sub_right (Nat.le_self_pow hg.ne' _) 1
    rw [Nat.mul_div_cancel' hdvd]
    exact hi.order_dvd_card_pow_sub_one hc
  obtain ⟨g₁, g₂, rfl, hd₁, hd₂⟩ := exists_eq_mul_of_not_irreducible hg hi
  have hne := mul_ne_zero_iff.mp hs.ne_zero
  rw [mul_coeff_zero] at hc
  rw [natDegree_mul hne.1 hne.2] at ih ⊢
  obtain ⟨e₁, he₁, ho₁, hb₁⟩ :=
    ih _ (by omega) hs.of_mul_left (left_ne_zero_of_mul hc) hd₁ rfl
  obtain ⟨e₂, he₂, ho₂, hb₂⟩ :=
    ih _ (by omega) hs.of_mul_right (right_ne_zero_of_mul hc) hd₂ rfl
  refine ⟨e₁ * e₂, Nat.mul_pos he₁ he₂, order_mul_dvd hs.isCoprime ho₁ ho₂, ?_⟩
  calc (Nat.card K - 1) * (e₁ * e₂) ≤ ((Nat.card K - 1) * e₁) * ((Nat.card K - 1) * e₂) := by
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left e₂ (by omega)))
    _ ≤ Nat.card K ^ (g₁.natDegree + g₂.natDegree) - 1 :=
        (mul_lt_card_pow_add_sub_one (by omega) hb₁ hb₂).le

/-- Over a field with `q` elements, a polynomial whose order divides `q ^ n - 1`, `n ≥ 1`, is
separable: it divides `X ^ e - 1` with `e` prime to the characteristic. -/
private theorem separable_of_order_dvd {n : ℕ} (hn : 0 < n)
    (h : f.order ∣ Nat.card K ^ n - 1) : f.Separable := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  refine (separable_X_pow_sub_C 1 (fun h0 ↦ ?_) one_ne_zero).of_dvd
    (by rw [map_one]; exact dvd_X_pow_order_sub_one f)
  obtain ⟨k, hk⟩ := h
  have := Fintype.ofFinite K
  have h1 : ((Nat.card K ^ n - 1 : ℕ) : K) = 0 := by rw [hk, Nat.cast_mul, h0, zero_mul]
  rw [Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_pow, Nat.card_eq_fintype_card,
    Nat.cast_card_eq_zero, zero_pow hn.ne', Nat.cast_one, zero_sub, neg_eq_zero] at h1
  exact one_ne_zero h1

/-- The forward direction of `Polynomial.isPrimitivePolynomial_iff_orderOf_coeff_zero`. -/
private theorem orderOf_coeff_zero_of_isPrimitivePolynomial (hm : 1 ≤ f.natDegree)
    (hp : f.IsPrimitivePolynomial) :
    orderOf ((-1) ^ f.natDegree * f.coeff 0) = Nat.card K - 1 ∧
      sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} =
        (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1) := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hdvd : Nat.card K - 1 ∣ Nat.card K ^ f.natDegree - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 f.natDegree
  have hRmul := Nat.mul_div_cancel' hdvd
  set R := (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)
  have hpow : Nat.card K ≤ Nat.card K ^ f.natDegree := Nat.le_self_pow (by omega) _
  have hR : 0 < R := Nat.div_pos (Nat.sub_le_sub_right hpow 1) (by omega)
  have hord := (isPrimitivePolynomial_iff_order_eq.mp hp).2.2
  have hdiv := hp.monic.dvd_X_pow_sub_C_of_irreducible hp.irreducible
  refine ⟨Nat.eq_of_mul_eq_mul_right hR ?_, ?_⟩
  · rw [orderOf_mul_eq_order hm hR hdiv (by rw [hord, ← hRmul]; exact dvd_mul_left _ _), hord,
      ← hRmul, mul_comm]
  -- By Lemma 3.17, `q ^ m - 1 = orderOf c * r ≤ (q - 1) r` for the least `r`.
  have hl : IsLeast {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c}
      (sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c}) :=
    ⟨Nat.sInf_mem ⟨_, hR, _, hdiv⟩, fun _ h ↦ Nat.sInf_le h⟩
  set r := sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c}
  obtain ⟨-, c, hc⟩ := hl.1
  have h317 := order_eq_orderOf_mul hm hl hc
  have hc0 : orderOf c ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h317
    omega
  have hle := Nat.le_of_dvd (by omega) (orderOf_dvd_card_sub_one hc0)
  refine le_antisymm (hl.2 ⟨hR, _, hdiv⟩)
    (Nat.le_of_mul_le_mul_left ?_ (by omega : 0 < Nat.card K - 1))
  rw [hRmul, ← hord, h317, mul_comm _ r, mul_comm _ r]
  exact Nat.mul_le_mul_left r hle

/-- The converse direction of `Polynomial.isPrimitivePolynomial_iff_orderOf_coeff_zero`. -/
private theorem isPrimitivePolynomial_of_orderOf_coeff_zero (hf : f.Monic) (hm : 1 ≤ f.natDegree)
    (hb : orderOf ((-1) ^ f.natDegree * f.coeff 0) = Nat.card K - 1)
    (hr : sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} =
      (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) :
    f.IsPrimitivePolynomial := by
  have hq : 1 < Nat.card K := Finite.one_lt_card
  have hdvd : Nat.card K - 1 ∣ Nat.card K ^ f.natDegree - 1 := by
    simpa using Nat.sub_dvd_pow_sub_pow (Nat.card K) 1 f.natDegree
  have hRmul := Nat.mul_div_cancel' hdvd
  set R := (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)
  have hpow : Nat.card K ≤ Nat.card K ^ f.natDegree := Nat.le_self_pow (by omega) _
  have hR : 0 < R := Nat.div_pos (Nat.sub_le_sub_right hpow 1) (by omega)
  have hl : IsLeast {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} R :=
    hr ▸ ⟨Nat.sInf_mem (Nat.nonempty_of_pos_sInf (hr ▸ hR)), fun _ h ↦ Nat.sInf_le h⟩
  obtain ⟨-, a, ha⟩ := hl.1
  have h317 := order_eq_orderOf_mul hm hl ha
  have hb0 : orderOf ((-1) ^ f.natDegree * f.coeff 0) ≠ 0 := by omega
  have hc : f.coeff 0 ≠ 0 := right_ne_zero_of_mul (orderOf_ne_zero_iff.mp hb0).isUnit.ne_zero
  have ho : f.order ≠ 0 := by rwa [Ne, order_eq_zero_iff]
  -- The order of `f` divides `q ^ m - 1`, so `f` divides a separable `X ^ e - 1`.
  have hodvd : f.order ∣ Nat.card K ^ f.natDegree - 1 := by
    rw [h317, ← hRmul]
    exact Nat.mul_dvd_mul_right (orderOf_dvd_card_sub_one (left_ne_zero_of_mul (h317 ▸ ho))) _
  have hsep := separable_of_order_dvd hm hodvd
  -- A factorization `f = g h` gives an exponent `d < R` with `f ∣ X ^ d - 1`.
  have hirr : Irreducible f := by
    by_contra hi
    obtain ⟨g, h, rfl, hdg, hdh⟩ := exists_eq_mul_of_not_irreducible hm hi
    have hne := mul_ne_zero_iff.mp hsep.ne_zero
    rw [mul_coeff_zero] at hc
    obtain ⟨e₁, he₁, ho₁, hb₁⟩ :=
      exists_order_dvd_card_sub_one_mul hsep.of_mul_left (left_ne_zero_of_mul hc) hdg
    obtain ⟨e₂, he₂, ho₂, hb₂⟩ :=
      exists_order_dvd_card_sub_one_mul hsep.of_mul_right (right_ne_zero_of_mul hc) hdh
    have hN : R ≤ (Nat.card K - 1) * (e₁ * e₂) := hl.2 ⟨Nat.mul_pos (by omega)
      (Nat.mul_pos he₁ he₂), 1, by
      rw [map_one, dvd_X_pow_sub_one_iff_order_dvd]
      exact order_mul_dvd hsep.isCoprime ho₁ ho₂⟩
    have hlt := mul_lt_card_pow_add_sub_one (by omega) hb₁ hb₂
    rw [← natDegree_mul hne.1 hne.2, ← hRmul] at hlt
    have := Nat.mul_le_mul_left (Nat.card K - 1) hN
    have hring : (Nat.card K - 1) * ((Nat.card K - 1) * (e₁ * e₂)) =
        (Nat.card K - 1) * e₁ * ((Nat.card K - 1) * e₂) := by ring
    omega
  -- Then `X ^ R ≡ (-1) ^ m f(0)`, so `a = (-1) ^ m f(0)` and `order f = (q - 1) R`.
  have hdiv := hf.dvd_X_pow_sub_C_of_irreducible hirr
  have hab := eq_zero_of_dvd_of_natDegree_lt (dvd_sub ha hdiv) (by
    rw [sub_sub_sub_cancel_left, ← C_sub, natDegree_C]
    exact hm)
  rw [sub_sub_sub_cancel_left, ← C_sub, C_eq_zero, sub_eq_zero] at hab
  rw [isPrimitivePolynomial_iff_order_eq]
  exact ⟨hf, hc, by rw [h317, ← hab, hb, hRmul]⟩

/-- **Lidl–Niederreiter, Theorem 3.18.** Over a field with `q` elements, a monic polynomial `f`
of degree `m` is primitive exactly when `(-1) ^ m f(0)` has order `q - 1` and the least
`r ≥ 1` such that `X ^ r` is congruent to a constant modulo `f` is `(q ^ m - 1) / (q - 1)`; then
`X ^ ((q ^ m - 1) / (q - 1)) ≡ (-1) ^ m f(0)` modulo `f`. -/
theorem isPrimitivePolynomial_iff_orderOf_coeff_zero (hf : f.Monic) :
    (IsPrimitivePolynomial f ↔
      orderOf ((-1) ^ f.natDegree * f.coeff 0) = Nat.card K - 1 ∧
        sInf {r : ℕ | 0 < r ∧ ∃ c : K, f ∣ X ^ r - C c} =
          (Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) ∧
    (IsPrimitivePolynomial f →
      f ∣ X ^ ((Nat.card K ^ f.natDegree - 1) / (Nat.card K - 1)) -
        C ((-1) ^ f.natDegree * f.coeff 0)) :=
  ⟨⟨fun hp ↦ orderOf_coeff_zero_of_isPrimitivePolynomial hp.irreducible.natDegree_pos hp,
      fun h ↦ isPrimitivePolynomial_of_orderOf_coeff_zero hf (one_le_natDegree_of_sInf_eq hf h.2)
        h.1 h.2⟩,
    fun hp ↦ hf.dvd_X_pow_sub_C_of_irreducible hp.irreducible⟩

end Polynomial

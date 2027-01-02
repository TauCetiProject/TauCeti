/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.WeilDivisor.LinearSystem.Basic
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Inv
public import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
public import TauCeti.FieldTheory.FunctionField.AffineModel.Place
public import TauCeti.AlgebraicGeometry.WeilDivisor.PicZeroQuotient
public import TauCeti.FieldTheory.FunctionField.Divisor.Principal
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal
import TauCeti.Algebra.Group.Hom.Int
import TauCeti.Data.Nat.MulSucc
import TauCeti.RingTheory.Algebraic.Basic

/-!
# The product formula for algebraic function fields

This file proves that the principal divisor of every nonzero function has degree zero.  More
precisely, for a function `z` transcendental over `k`, both its zero divisor and its pole divisor
have degree `[F : k(z)]`.  This is Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed.,
Theorem 1.4.11.

Here `k` is not assumed to be the exact constant field of `F`, so a function outside `k` may still
be algebraic over `k`.  Accordingly `degree_zeros` and `degree_poles` assume transcendence over
`k`, which is strictly stronger than nonconstancy; the degree bounds built on them
(`finrank_adjoin_le_degree_of_mem_riemannRochSpace`, `finrank_adjoin_eq_mul_degree_of_ord_eq_neg`)
also cover algebraic functions, where the degree is `0` by convention.

## Main results

* `TauCeti.Divisor.degree_zeros` and `TauCeti.Divisor.degree_poles` compute the two effective
  parts of the principal divisor of a function transcendental over `k`.
  Consequently `TauCeti.Divisor.finrank_adjoin_le_degree_of_mem_riemannRochSpace` bounds
  `[F : k(x)]` by `deg W` for `x` in `L(W)` with `W` effective; for `x` algebraic over `k` the
  degree is `0` by convention (`IsAlgebraic.finrank_adjoin_eq_zero`).
* `TauCeti.ord_eq_zero_of_mem_riemannRochSpace_of_degree_lt`: a nonzero
  function of `L(W)`, for `W` effective, has neither a zero nor a pole at a place of degree larger
  than `deg W`, and
  `TauCeti.mem_integers_of_mem_riemannRochSpace_of_degree_lt` is the consequence that it is regular
  there.
* `TauCeti.Divisor.degree_principal` is the product formula, and
  `TauCeti.Divisor.degree_zeros_eq_degree_poles` restates it as equality of the degrees of the
  zero and pole divisors. `TauCeti.Divisor.finsum_ord_mul_degree` states it as a sum over all
  places, `Σ_P ord_P(z) deg(P) = 0`.
* `TauCeti.Divisor.finrank_adjoin_div_le_degree` bounds the degree of a quotient of two
  elements of `L(D)` by `deg D` when the denominator is nonzero.
* `TauCeti.Place.finrank_adjoin_eq_mul_degree_of_ord_eq_neg`: `[F : k(z)] = n * deg P` for a
  function `z` whose only pole is `P`, of order `n`.
* `TauCeti.Place.ord_eq_zero_of_forall_ne_ord_eq_zero`: a function with neither zeros nor poles
  away from a place `P` has neither at `P`.
* `TauCeti.Divisor.degreeClass` descends degree to the divisor class group, with
  `TauCeti.Divisor.ker_degreeClass_eq_picZero` identifying its kernel `Cl⁰(F)` with the abstract
  `Pic⁰`, and `TauCeti.Divisor.degree_eq_of_linearlyEquivalent` records invariance under linear
  equivalence.
* `TauCeti.Divisor.exists_degreeClass_mem_Ico_and_sub_mem_zmultiples` bounds the degree of a
  representative modulo the class of a place, using the integer-character lemma
  `AddMonoidHom.exists_apply_mem_Ico_and_sub_mem_zmultiples`.
* `TauCeti.Divisor.exists_degreeClass_mem_Ico_and_eq_of_surjective_of_map_eq_zero` transfers this
  degree bound to any surjection that kills the place class.
* `TauCeti.Divisor.finite_quotient_zmultiples_divisorClass_ofPoint` proves that quotienting the
  divisor class group by the class of a place gives a finite group when `Cl⁰(F)` is finite.
* `finite_of_finite_ker_degreeClass_of_surjective_of_map_divisorClass_ofPoint_eq_zero`:
  when `Cl⁰(F)` is finite, so is any quotient of `Cl(F)` that kills a place class.
* `TauCeti.riemannRochSpace_eq_bot_of_degree_neg` and
  `TauCeti.Divisor.dim_eq_zero_of_degree_neg` are the negative-degree consequence, and
  `TauCeti.Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot` bounds `ℓ(D)` by
  `deg D + [algebraicClosure k F : k]` whenever `L(D)` is nonzero, and
  `TauCeti.Divisor.exists_mem_dim_sub_ofPoint_lt` shows that such an `L(D)` drops when some place
  of a set of sufficiently large total degree is removed.
* `TauCeti.exists_nonneg_and_degree_eq_finrank_and_two_le_dim`: the pole divisor of a
  transcendental `x` is effective, of degree `[F : k(x)]`, with `ℓ ≥ 2`.
* `TauCeti.exists_transcendental_finrank_adjoin_le_degree_of_two_le_dim`: over an exact constant
  field, a divisor `D` with `ℓ(D) ≥ 2` gives a rational subfield of index at most `deg D`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Proposition 1.4.9, Theorem 1.4.11, and Corollary 1.4.12.
-/

public section

open IntermediateField

namespace TauCeti

open AlgebraicGeometry
open scoped IntermediateField.algebraAdjoinAdjoin

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The existing bound on the weighted number of zeros, expressed as the degree of the zero
divisor. -/
private theorem degree_zeros_le_finrank_adjoin (hF : IsFunctionField k F) {z : F} (hz : z ≠ 0)
    [FiniteDimensional k⟮z⟯ F] :
    Divisor.degree (Divisor.zeros hF (Units.mk0 z hz)) ≤ (Module.finrank k⟮z⟯ F : ℤ) := by
  have hsupport : ∀ P ∈ (Divisor.zeros hF (Units.mk0 z hz)).support, 0 < P.ord z :=
    fun P hP ↦ (Divisor.mem_support_zeros_iff hF).mp hP
  have hbound := Place.sum_ord_mul_degree_le_finrank hsupport
  calc
    Divisor.degree (Divisor.zeros hF (Units.mk0 z hz)) =
        ∑ P ∈ (Divisor.zeros hF (Units.mk0 z hz)).support,
          (Divisor.zeros hF (Units.mk0 z hz)) P * P.degree :=
      Divisor.degree_eq_sum_support _
    _ = ∑ P ∈ (Divisor.zeros hF (Units.mk0 z hz)).support,
          P.ord z * P.degree := Finset.sum_congr rfl fun P hP ↦ by
      -- Expose function application as `coeff` so the zeros coefficient theorem rewrites it.
      change (Divisor.zeros hF (Units.mk0 z hz)).coeff P * P.degree =
        P.ord z * P.degree
      rw [Divisor.coeff_zeros, Units.val_mk0]
      rw [max_eq_left (hsupport P hP).le]
    _ ≤ (Module.finrank k⟮z⟯ F : ℤ) := hbound

/-- **The growth estimate** behind Stichtenoth's proofs of Theorems 1.4.11 and 1.4.14, in divisor
form: if the functions `c i` are linearly independent over `k⟮x⟯` and all their poles are
dominated by one divisor `C`, then the `#ι * (l + 1)` products `c i * x ^ j` with `j ≤ l` are
linearly independent elements of `L(l (x)_∞ + C)`. -/
theorem Divisor.card_mul_succ_le_dim_nsmul_poles_add (hF : IsFunctionField k F) (x : Fˣ)
    (hx : Transcendental k (x : F)) {ι : Type*} [Fintype ι]
    (c : ι → Fˣ) (hc : LinearIndependent k⟮(x : F)⟯ fun i ↦ (c i : F)) {C : Divisor k F}
    (hC : ∀ i, Divisor.poles hF (c i) ≤ C) (l : ℕ) :
    Fintype.card ι * (l + 1) ≤ Divisor.dim (l • Divisor.poles hF x + C) := by
  classical
  have hmem : ∀ p : ι × Fin (l + 1),
      (c p.1 : F) * (x : F) ^ (p.2 : ℕ) ∈ riemannRochSpace (l • Divisor.poles hF x + C) := by
    rintro ⟨i, j⟩
    rw [add_comm (l • Divisor.poles hF x) C, ← natCast_zsmul]
    exact mul_mem_riemannRochSpace_add (riemannRochSpace_mono (hC i)
      (mem_riemannRochSpace_poles hF (c i))) (pow_mem_riemannRochSpace_zsmul_poles_of_le hF x
        (Int.ofNat_le.mpr (Nat.lt_succ_iff.mp j.isLt)))
  have hfam := Transcendental.linearIndependent_mul_pow_fin hx hc (l + 1)
  have hv : LinearIndependent k fun p : ι × Fin (l + 1) ↦
      (⟨(c p.1 : F) * (x : F) ^ (p.2 : ℕ), hmem p⟩ :
        riemannRochSpace (l • Divisor.poles hF x + C)) := by
    refine LinearIndependent.of_comp (riemannRochSpace (l • Divisor.poles hF x + C)).subtype ?_
    simpa [Function.comp_def] using hfam
  have _ := finiteDimensional_riemannRochSpace hF (l • Divisor.poles hF x + C)
  have hcard := hv.fintype_card_le_finrank
  rw [Divisor.dim_def]
  simpa using hcard

/-- The pole divisor of a nonzero transcendental function has degree at most the degree of the
resulting rational subfield. It is the zero divisor of the inverse function. -/
private theorem degree_poles_le_finrank_adjoin (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) :
    Divisor.degree (Divisor.poles hF (Units.mk0 x hx.ne_zero)) ≤ (Module.finrank k⟮x⟯ F : ℤ) := by
  let _ : FiniteDimensional k⟮x⁻¹⟯ F := by
    rw [IntermediateField.adjoin_simple_inv]
    exact hF.finiteDimensional_adjoin hx
  have hdegree_le := degree_zeros_le_finrank_adjoin hF (inv_ne_zero hx.ne_zero)
  have hunit : Units.mk0 x⁻¹ (inv_ne_zero hx.ne_zero) = (Units.mk0 x hx.ne_zero)⁻¹ := by
    ext
    simp only [Units.val_mk0, Units.val_inv_eq_inv_val]
  rw [hunit, ← Divisor.poles_eq_zeros_inv hF (Units.mk0 x hx.ne_zero),
    IntermediateField.adjoin_simple_inv] at hdegree_le
  exact hdegree_le

/-- The pole divisor of a transcendental function has degree equal to the degree of the resulting
rational subfield.  This is the growth argument in Stichtenoth's proof of Theorem 1.4.11. -/
private theorem degree_poles_eq_finrank_adjoin (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) :
    Divisor.degree (Divisor.poles hF (Units.mk0 x hx.ne_zero)) =
      (Module.finrank k⟮x⟯ F : ℤ) := by
  classical
  let _ : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
  let b := Module.finBasis k⟮x⟯ F
  let c : Fin (Module.finrank k⟮x⟯ F) → Fˣ := fun i ↦ Units.mk0 (b i) (b.ne_zero i)
  have hcLI : LinearIndependent k⟮x⟯ fun i ↦ (c i : F) := by
    simpa only [c, Units.val_mk0] using b.linearIndependent
  let B : Divisor k F := Divisor.poles hF (Units.mk0 x hx.ne_zero)
  let C : Divisor k F := ∑ i, Divisor.poles hF (c i)
  have hC : 0 ≤ C := Finset.sum_nonneg fun i _ ↦ Divisor.poles_nonneg hF (c i)
  have hCi (i) : Divisor.poles hF (c i) ≤ C :=
    Finset.single_le_sum (fun j _ ↦ Divisor.poles_nonneg hF (c j)) (Finset.mem_univ i)
  have hlower (n : ℕ) :
      Module.finrank k⟮x⟯ F * (n + 1) ≤
        Divisor.dim (n • B + C) := by
    simpa only [B, Fintype.card_fin] using
      Divisor.card_mul_succ_le_dim_nsmul_poles_add hF (Units.mk0 x hx.ne_zero) hx c hcLI hCi n
  have hB : 0 ≤ B := Divisor.poles_nonneg hF _
  have hBdeg : 0 ≤ Divisor.degree B := Divisor.degree_nonneg hB
  let d := (Divisor.degree B).toNat
  have hd : (d : ℤ) = Divisor.degree B := by
    exact Int.toNat_of_nonneg hBdeg
  have hCdeg : 0 ≤ Divisor.degree C := Divisor.degree_nonneg hC
  let e := (Divisor.degree C).toNat
  have he : (e : ℤ) = Divisor.degree C := Int.toNat_of_nonneg hCdeg
  let q := Module.finrank k (algebraicClosure k F)
  let n := e + q
  let E : Divisor k F := n • B + C
  have hE : 0 ≤ E := add_nonneg (nsmul_nonneg hB _) hC
  have hlow : Module.finrank k⟮x⟯ F * (n + 1) ≤ Divisor.dim E := by
    simpa only [E] using hlower n
  have hupp := Divisor.dim_le_degree_posPart_add_finrank hF E
  rw [posPart_eq_self.mpr hE, Divisor.degree_add, map_nsmul] at hupp
  have hineq : ((Module.finrank k⟮x⟯ F * (n + 1) : ℕ) : ℤ) ≤
      (n : ℤ) * d + e + q := by
    calc
      ((Module.finrank k⟮x⟯ F * (n + 1) : ℕ) : ℤ) ≤ Divisor.dim E := by
        exact_mod_cast hlow
      _ ≤ (n : ℤ) * Divisor.degree B + Divisor.degree C + q := by
        simpa only [E, q, nsmul_eq_mul] using hupp
      _ = (n : ℤ) * d + e + q := by rw [← hd, ← he]
  have hle : Module.finrank k⟮x⟯ F ≤ d := by
    refine Nat.le_of_mul_succ_le_mul_add (n := e + q) ?_
    rw [← add_assoc]
    exact_mod_cast hineq
  have hdegree_ge : (Module.finrank k⟮x⟯ F : ℤ) ≤ Divisor.degree B := by
    rw [← hd]
    exact_mod_cast hle
  exact le_antisymm (degree_poles_le_finrank_adjoin hF hx) hdegree_ge

namespace Divisor

/-- **Stichtenoth, Theorem 1.4.11**: the pole divisor of a function `z` transcendental over `k`
has degree `[F : k(z)]`.  No exact-constant-field hypothesis is needed; correspondingly the
hypothesis is transcendence over `k`, not mere nonconstancy. -/
@[simp]
theorem degree_poles (hF : IsFunctionField k F) (z : Fˣ)
    (hz : ¬ IsAlgebraic k (z : F)) :
    degree (poles hF z) = (Module.finrank k⟮(z : F)⟯ F : ℤ) := by
  simpa only [Units.mk0_val] using degree_poles_eq_finrank_adjoin hF hz

/-- **Stichtenoth, Theorem 1.4.11**: the zero divisor of a function `z` transcendental over `k`
has degree `[F : k(z)]`.  No exact-constant-field hypothesis is needed; correspondingly the
hypothesis is transcendence over `k`, not mere nonconstancy. -/
@[simp]
theorem degree_zeros (hF : IsFunctionField k F) (z : Fˣ)
    (hz : ¬ IsAlgebraic k (z : F)) :
    degree (zeros hF z) = (Module.finrank k⟮(z : F)⟯ F : ℤ) := by
  have hzinv : ¬IsAlgebraic k (z⁻¹ : F) := Transcendental.inv hz
  have hzinv' : ¬IsAlgebraic k ((z⁻¹ : Fˣ) : F) := by
    simpa only [Units.val_inv_eq_inv_val] using hzinv
  have h := degree_poles hF z⁻¹ hzinv'
  rw [poles_eq_zeros_inv, inv_inv, Units.val_inv_eq_inv_val,
    IntermediateField.adjoin_simple_inv] at h
  exact h

/-- A function `x` in the Riemann–Roch space `L(W)` of an effective divisor `W` has degree
`[F : k(x)] ≤ deg W`: its pole divisor lies below `W`. For `x` algebraic over `k` the degree is
`0` by convention. -/
theorem finrank_adjoin_le_degree_of_mem_riemannRochSpace (hF : IsFunctionField k F)
    {W : Divisor k F} (hW : 0 ≤ W) {x : F} (hxW : x ∈ riemannRochSpace W) :
    (Module.finrank k⟮x⟯ F : ℤ) ≤ degree W := by
  by_cases hxt : Transcendental k x
  · have hdeg := degree_le_of_le
      ((poles_le_iff_mem_riemannRochSpace hF hW (Units.mk0 x hxt.ne_zero)).mpr hxW)
    rwa [degree_poles hF (Units.mk0 x hxt.ne_zero) hxt, Units.val_mk0] at hdeg
  · have : Algebra.Transcendental k F := ⟨hF.exists_transcendental⟩
    rw [(not_not.mp hxt).finrank_adjoin_eq_zero, Nat.cast_zero]
    exact degree_nonneg hW

/-- A function of `L(W)`, for `W` effective, has order zero at every place of degree larger than
`deg W`. So it has neither a zero nor a pole there, unless it is the zero function, whose order is
`0` by convention. -/
theorem _root_.TauCeti.ord_eq_zero_of_mem_riemannRochSpace_of_degree_lt (hF : IsFunctionField k F)
    {W : Divisor k F} (hW : 0 ≤ W) {x : F} (hxW : x ∈ riemannRochSpace W) {P : Place k F}
    (hP : degree W < P.degree) : P.ord x = 0 := by
  by_contra h
  -- a place at which the order of `x` is not zero has degree at most `[F : k(x)]`
  have := hF.finiteDimensional_adjoin (P.transcendental_of_ord_ne_zero h)
  have := P.degree_le_finrank_over_adjoin h
  have := finrank_adjoin_le_degree_of_mem_riemannRochSpace hF hW hxW
  omega

/-- A function of `L(W)`, for `W` effective, is regular at every place of degree larger than
`deg W`. -/
theorem _root_.TauCeti.mem_integers_of_mem_riemannRochSpace_of_degree_lt
    (hF : IsFunctionField k F) {W : Divisor k F} (hW : 0 ≤ W) {x : F}
    (hxW : x ∈ riemannRochSpace W) {P : Place k F} (hP : degree W < P.degree) : x ∈ P.integers :=
  P.mem_integers_iff_ord_nonneg.2
    (ord_eq_zero_of_mem_riemannRochSpace_of_degree_lt hF hW hxW hP).ge

/-- **The product formula for an algebraic function field** (Stichtenoth, Theorem 1.4.11):
every principal divisor has degree zero. -/
@[simp]
theorem degree_principal (hF : IsFunctionField k F) (z : Fˣ) :
    degree (principal hF z) = 0 := by
  by_cases hz : IsAlgebraic k (z : F)
  · rw [principal_eq_zero_of_isAlgebraic hF hz, degree_zero]
  · rw [← zeros_sub_poles hF z, degree_sub, degree_zeros hF z hz, degree_poles hF z hz,
      sub_self]

/-- The ratio of two elements of the same Riemann–Roch space has degree at most the degree of
the divisor when the denominator is nonzero. -/
theorem finrank_adjoin_div_le_degree
    (hF : IsFunctionField k F) {D : Divisor k F} {a b : F} (ha : a ∈ riemannRochSpace D)
    (hb : b ∈ riemannRochSpace D) (hb₀ : b ≠ 0) :
    (Module.finrank k⟮a / b⟯ F : ℤ) ≤ D.degree := by
  let v := Units.mk0 b hb₀
  have he := (mem_riemannRochSpace_units_iff hF (z := v)).mp hb
  have hm := mul_mem_riemannRochSpace_sub_principal hF v⁻¹ ha
  have hmem : a / b ∈ riemannRochSpace (principal hF v + D) := by
    simpa only [principal_inv, sub_neg_eq_add, add_comm D, Units.val_inv_eq_inv_val,
      Units.val_mk0, div_eq_inv_mul, v] using hm
  simpa only [degree_add, degree_principal, zero_add] using
    finrank_adjoin_le_degree_of_mem_riemannRochSpace hF he hmem

/-- **The product formula as a sum over places**: `Σ_P ord_P(z) deg(P) = 0` for a unit `z` of an
algebraic function field, the sum over all places, of which only finitely many contribute. -/
theorem finsum_ord_mul_degree (hF : IsFunctionField k F) (z : Fˣ) :
    ∑ᶠ P : Place k F, P.ord (z : F) * P.degree = 0 := by
  rw [← degree_principal_eq_finsum hF, degree_principal]

/-- The zero and pole divisors of every nonzero function have the same degree. -/
theorem degree_zeros_eq_degree_poles (hF : IsFunctionField k F) (z : Fˣ) :
    degree (zeros hF z) = degree (poles hF z) := by
  rw [← sub_eq_zero, ← degree_sub, zeros_sub_poles, degree_principal]

end Divisor

namespace Place

/-- The function-field order system satisfies the weighted degree-zero condition required to
descend degree to divisor classes. -/
theorem isWeightedDegreeZero_orderSystem (hF : IsFunctionField k F) :
    (Place.orderSystem hF).IsWeightedDegreeZero fun P ↦ (P.degree : ℤ) := by
  intro g
  rw [Divisor.principalDivisor_eq, ← Divisor.degree_eq_weightedDegree,
    Divisor.degree_principal]

/-- **The degree of the rational subfield generated by a function with a single pole**: a function
`z` with a pole of order `n` at `P` that is regular at every other place has
`[F : k(z)] = n * deg P`, the degree of its pole divisor `nP` (Stichtenoth, Theorem 1.4.11). For
`n = 0` both sides are `0`: `z` has no poles, so it is algebraic over `k`. -/
theorem finrank_adjoin_eq_mul_degree_of_ord_eq_neg (hF : IsFunctionField k F) {z : F}
    {P : Place k F} {n : ℕ} (hP : P.ord z = -(n : ℤ))
    (hQ : ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord z) :
    Module.finrank k⟮z⟯ F = n * P.degree := by
  by_cases halg : IsAlgebraic k z
  · have hn : n = 0 := by
      have := P.ord_eq_zero_of_isAlgebraic halg
      omega
    have : Algebra.Transcendental k F := ⟨hF.exists_transcendental⟩
    rw [halg.finrank_adjoin_eq_zero, hn, zero_mul]
  have hz : z ≠ 0 := fun h0 ↦ halg (h0 ▸ isAlgebraic_zero)
  have hdeg := Divisor.degree_poles hF (Units.mk0 z hz) halg
  rw [Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg hF (z := Units.mk0 z hz) hP hQ,
    Divisor.degree_zsmul, Divisor.degree_ofPoint, Units.val_mk0] at hdeg
  exact_mod_cast hdeg.symm

/-- **A function with neither zeros nor poles away from a place `P` has neither at `P`**: its
divisor is a multiple of `P` of degree zero, by the product formula, and `P` has positive
degree. -/
theorem ord_eq_zero_of_forall_ne_ord_eq_zero (hF : IsFunctionField k F) {P : Place k F}
    {z : Fˣ} (h : ∀ Q : Place k F, Q ≠ P → Q.ord (z : F) = 0) : P.ord (z : F) = 0 := by
  have hdiv : Divisor.principal hF z = P.ord (z : F) • WeilDivisor.ofPoint P := by
    ext Q
    rw [Divisor.coeff_principal, WeilDivisor.coeff_zsmul]
    by_cases hQ : Q = P
    · rw [hQ, WeilDivisor.coeff_ofPoint_self, mul_one]
    · rw [h Q hQ, WeilDivisor.coeff_ofPoint_of_ne hQ, mul_zero]
  have hdeg := Divisor.degree_principal hF z
  rw [hdiv, Divisor.degree_zsmul, Divisor.degree_ofPoint] at hdeg
  have hP : (1 : ℤ) ≤ P.degree := mod_cast P.one_le_degree_of_isFunctionField hF
  exact (mul_eq_zero.mp hdeg).resolve_right (by omega)

end Place

namespace Divisor

/-- The degree homomorphism on the divisor class group of an algebraic function field. -/
noncomputable def degreeClass (hF : IsFunctionField k F) :
    (Place.orderSystem hF).ClassGroup →+ ℤ :=
  (Place.orderSystem hF).weightedDegreeClass (fun P ↦ (P.degree : ℤ))
    (Place.isWeightedDegreeZero_orderSystem hF)

/-- The degree of a divisor class is the degree of any representative. -/
@[simp]
theorem degreeClass_divisorClass (hF : IsFunctionField k F) (D : Divisor k F) :
    degreeClass hF ((Place.orderSystem hF).divisorClass D) = degree D := by
  rw [degreeClass, (Place.orderSystem hF).weightedDegreeClass_divisorClass,
    ← degree_eq_weightedDegree]

/-- Every divisor class can be shifted by a multiple of the class of `P` to have degree in
`[0, deg P)`. -/
theorem exists_degreeClass_mem_Ico_and_sub_mem_zmultiples (hF : IsFunctionField k F)
    (P : Place k F) (c : (Place.orderSystem hF).ClassGroup) :
    ∃ c', degreeClass hF c' ∈ Set.Ico (0 : ℤ) (P.degree : ℤ) ∧
      c - c' ∈ AddSubgroup.zmultiples
        ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) := by
  have hd : (0 : ℤ) < (P.degree : ℤ) := by
    exact_mod_cast P.one_le_degree_of_isFunctionField hF
  have hp : degreeClass hF ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) =
      (P.degree : ℤ) :=
    (degreeClass_divisorClass hF _).trans (degree_ofPoint P)
  obtain ⟨c', hc, hdiff⟩ :=
    (degreeClass hF).exists_apply_mem_Ico_and_sub_mem_zmultiples _ c (hp ▸ hd) 0
  rw [zero_add, hp] at hc
  exact ⟨c', hc, hdiff⟩

/-- A surjective class-group homomorphism that kills a place class has representatives in the
degree interval `[0, deg P)` for that place `P`. -/
theorem exists_degreeClass_mem_Ico_and_eq_of_surjective_of_map_eq_zero
    (hF : IsFunctionField k F) {P : Place k F} {G : Type*} [AddMonoid G]
    {f : (Place.orderSystem hF).ClassGroup →+ G} (hf : Function.Surjective f)
    (hP : f ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) = 0) (x : G) :
    ∃ c, degreeClass hF c ∈ Set.Ico (0 : ℤ) (P.degree : ℤ) ∧ f c = x := by
  obtain ⟨c, hc⟩ := hf x
  obtain ⟨d, hdeg, hdiff⟩ := exists_degreeClass_mem_Ico_and_sub_mem_zmultiples hF P c
  have hle : AddSubgroup.zmultiples
      ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) ≤ f.ker :=
    AddSubgroup.zmultiples_le.mpr (AddMonoidHom.mem_ker.mpr hP)
  have heq : f (c - d) = 0 := AddMonoidHom.mem_ker.mp (hle hdiff)
  have hmap : f c = f d := by
    calc
      f c = f (c - d + d) := congrArg f (sub_add_cancel c d).symm
      _ = f d := by rw [map_add, heq, zero_add]
  exact ⟨d, hdeg, hmap.symm.trans hc⟩

/-- The divisor class group modulo the cyclic subgroup generated by a place class is finite
if the degree-zero class group is finite. -/
theorem finite_quotient_zmultiples_divisorClass_ofPoint (hF : IsFunctionField k F)
    (P : Place k F) (hker : Finite (degreeClass hF).ker) :
    Finite ((Place.orderSystem hF).ClassGroup ⧸ AddSubgroup.zmultiples
      ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P))) := by
  apply (degreeClass hF).finite_quotient_zmultiples_of_finite_ker hker
  rw [degreeClass_divisorClass, degree_ofPoint]
  exact_mod_cast (Nat.one_le_iff_ne_zero.mp (P.one_le_degree_of_isFunctionField hF))

/-- A surjective class-group homomorphism killing a place class has finite target when the
kernel of the degree map is finite. -/
theorem finite_of_finite_ker_degreeClass_of_surjective_of_map_divisorClass_ofPoint_eq_zero
    (hF : IsFunctionField k F)
    (hker : Finite (degreeClass hF).ker) {P : Place k F} {G : Type*} [AddMonoid G]
    {f : (Place.orderSystem hF).ClassGroup →+ G} (hf : Function.Surjective f)
    (hP : f ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) = 0) :
    Finite G := by
  have := finite_quotient_zmultiples_divisorClass_ofPoint hF P hker
  have hle : AddSubgroup.zmultiples
      ((Place.orderSystem hF).divisorClass (WeilDivisor.ofPoint P)) ≤ f.ker :=
    AddSubgroup.zmultiples_le.mpr (AddMonoidHom.mem_ker.mpr hP)
  exact Finite.of_surjective _ (QuotientAddGroup.lift_surjective_of_surjective _ f hf hle)

/-- **`Cl⁰(F)` is the abstract `Pic⁰` of the function-field order system**: the kernel of the
degree map on divisor classes is the weighted-degree-zero part of the class group, for the
residue-degree weights. -/
theorem ker_degreeClass_eq_picZero (hF : IsFunctionField k F) :
    (degreeClass hF).ker = (Place.orderSystem hF).picZero (fun P ↦ (P.degree : ℤ))
      (Place.isWeightedDegreeZero_orderSystem hF) := (rfl)

/-- **The degree-zero divisors map onto `Cl⁰(F)`**, a divisor going to its class. This is the
order system's `weightedDegreeZeroClassHom` at the residue-degree weights, precomposed with the
identification of the two degree-zero subgroups; no divisor-class reasoning is redone here. -/
noncomputable def degreeZeroClassHom (hF : IsFunctionField k F) :
    (degree (k := k) (F := F)).ker →+ (degreeClass hF).ker :=
  ((Place.orderSystem hF).weightedDegreeZeroClassHom (fun P ↦ (P.degree : ℤ))
      (Place.isWeightedDegreeZero_orderSystem hF)).comp
    (AddSubgroup.inclusion ker_degree_eq_weightedDegreeZeroSubgroup.le)

/-- The class of a degree-zero divisor is its divisor class, read in the full class group. -/
@[simp]
theorem coe_degreeZeroClassHom_apply (hF : IsFunctionField k F)
    (D : (degree (k := k) (F := F)).ker) :
    (degreeZeroClassHom hF D : (Place.orderSystem hF).ClassGroup) =
      (Place.orderSystem hF).divisorClass (D : Divisor k F) := (rfl)

/-- **Every degree-zero class is the class of a degree-zero divisor.** The surjectivity is the
order system's, transported along the identification of the two degree-zero subgroups. -/
theorem degreeZeroClassHom_surjective (hF : IsFunctionField k F) :
    Function.Surjective (degreeZeroClassHom hF) := fun c ↦ by
  obtain ⟨D, hD⟩ := (Place.orderSystem hF).weightedDegreeZeroClassHom_surjective
    (Place.isWeightedDegreeZero_orderSystem hF) c
  refine ⟨⟨D, ker_degree_eq_weightedDegreeZeroSubgroup.ge D.property⟩, Subtype.ext ?_⟩
  rw [coe_degreeZeroClassHom_apply, ← hD,
    (Place.orderSystem hF).coe_weightedDegreeZeroClassHom_apply]

/-- **A degree-zero divisor has trivial class exactly when it is principal.** -/
@[simp]
theorem degreeZeroClassHom_eq_zero_iff (hF : IsFunctionField k F)
    {D : (degree (k := k) (F := F)).ker} :
    degreeZeroClassHom hF D = 0 ↔ ∃ z : Fˣ, principal hF z = (D : Divisor k F) := by
  rw [Subtype.ext_iff, coe_degreeZeroClassHom_apply, ZeroMemClass.coe_zero,
    divisorClass_eq_zero_iff hF]

/-- Linearly equivalent divisors have the same degree (Stichtenoth, Corollary 1.4.12(a)). -/
theorem degree_eq_of_linearlyEquivalent (hF : IsFunctionField k F) {A B : Divisor k F}
    (h : (Place.orderSystem hF).LinearlyEquivalent A B) : degree A = degree B := by
  simpa only [← degree_eq_weightedDegree] using
    (Place.orderSystem hF).weightedDegree_eq_of_linearlyEquivalent
      (fun P ↦ (P.degree : ℤ)) (Place.isWeightedDegreeZero_orderSystem hF) h

end Divisor

/-- A divisor of negative degree has no nonzero functions in its Riemann–Roch space
(Stichtenoth, Corollary 1.4.12(b)). -/
theorem riemannRochSpace_eq_bot_of_degree_neg (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : Divisor.degree D < 0) : riemannRochSpace D = ⊥ := by
  apply not_ne_iff.mp
  rw [riemannRochSpace_ne_bot_iff hF]
  rintro ⟨D', hD', hlin⟩
  have hmem : D' ∈ (Place.orderSystem hF).completeLinearSystem D :=
    (Place.orderSystem hF).mem_completeLinearSystem.mpr ⟨hD', hlin⟩
  have hempty := (Place.orderSystem hF).completeLinearSystem_eq_empty_of_weightedDegree_neg
    (fun P ↦ by positivity) (Place.isWeightedDegreeZero_orderSystem hF)
    (by simpa only [← Divisor.degree_eq_weightedDegree] using hD)
  rw [hempty] at hmem
  exact hmem

/-- A divisor of negative degree has Riemann–Roch dimension zero. -/
theorem Divisor.dim_eq_zero_of_degree_neg (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : Divisor.degree D < 0) : Divisor.dim D = 0 := by
  exact (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF D).mpr
    (riemannRochSpace_eq_bot_of_degree_neg hF hD)

/-- A divisor with a nonzero Riemann–Roch space satisfies
`ℓ(D) ≤ deg D + [algebraicClosure k F : k]` (Stichtenoth, Proposition 1.4.9 with
Corollary 1.4.12(a)). -/
theorem Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot (hF : IsFunctionField k F)
    {D : Divisor k F} (hD : riemannRochSpace D ≠ ⊥) :
    (Divisor.dim D : ℤ) ≤ Divisor.degree D + Module.finrank k (algebraicClosure k F) := by
  obtain ⟨D', hD', hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp hD
  rw [Divisor.dim_eq_of_linearlyEquivalent hF hlin,
    Divisor.degree_eq_of_linearlyEquivalent hF hlin]
  simpa only [posPart_eq_self.mpr hD'] using Divisor.dim_le_degree_posPart_add_finrank hF D'

/-- **A nonzero Riemann–Roch space drops along a set of large degree.**  If `ℓ(D) > 0` and the
places of a finite set `T` have total degree exceeding `deg D + [algebraicClosure k F : k] - ℓ(D)`,
then removing some place of `T` strictly shrinks `L(D)`.  Over an exact constant field the
threshold is `deg D + 1 - ℓ(D)`. -/
theorem Divisor.exists_mem_dim_sub_ofPoint_lt (hF : IsFunctionField k F) {D : Divisor k F}
    {T : Finset (Place k F)} (hD : 0 < Divisor.dim D)
    (hdeg : Divisor.degree D + Module.finrank k (algebraicClosure k F) <
      Divisor.dim D + ∑ P ∈ T, (P.degree : ℤ)) :
    ∃ P ∈ T, Divisor.dim (D - WeilDivisor.ofPoint P) < Divisor.dim D := by
  by_contra! h
  have := finiteDimensional_riemannRochSpace hF D
  have heq : riemannRochSpace (D - WeilDivisor.ofFinset T) = riemannRochSpace D :=
    riemannRochSpace_sub_ofFinset_eq fun P hP ↦
      Submodule.eq_of_le_of_finrank_le
        (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofPoint_nonneg P)))
        (by rw [← Divisor.dim_def, ← Divisor.dim_def]; exact h P hP)
  have hne : riemannRochSpace (D - WeilDivisor.ofFinset T) ≠ ⊥ := by
    rw [heq, ← Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF]
    exact hD
  have hle := Divisor.dim_le_degree_add_finrank_of_riemannRochSpace_ne_bot hF hne
  rw [Divisor.dim_def, heq, ← Divisor.dim_def, Divisor.degree_sub,
    Divisor.degree_eq_weightedDegree (WeilDivisor.ofFinset T),
    WeilDivisor.weightedDegree_ofFinset] at hle
  omega

/-- **A transcendental `x` gives an effective divisor of degree `[F : k(x)]` with `ℓ ≥ 2`**: the
pole divisor `(x)_∞`, whose Riemann–Roch space contains `1` and `x`. No exactness of the constant
field is needed. -/
theorem exists_nonneg_and_degree_eq_finrank_and_two_le_dim (hF : IsFunctionField k F) {x : F}
    (hx : Transcendental k x) : ∃ D : Divisor k F,
      0 ≤ D ∧ Divisor.degree D = Module.finrank k⟮x⟯ F ∧ 2 ≤ Divisor.dim D :=
  ⟨Divisor.poles hF (Units.mk0 x hx.ne_zero), Divisor.poles_nonneg hF _,
    Divisor.degree_poles hF _ hx, by
      simpa using le_dim_zsmul_poles hF (Units.mk0 x hx.ne_zero) hx (n := 2) (m := 1) (by norm_num)⟩

/-- **A divisor with `ℓ(D) ≥ 2` gives a rational subfield of index at most `deg D`**, over an exact
constant field: some transcendental `x` has `[F : k(x)] ≤ deg D`. -/
theorem exists_transcendental_finrank_adjoin_le_degree_of_two_le_dim (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hdim : 2 ≤ Divisor.dim D) :
    ∃ x : F, Transcendental k x ∧ (Module.finrank k⟮x⟯ F : ℤ) ≤ Divisor.degree D := by
  -- Move `D` inside its class to an effective divisor `B`, which has the same degree and `ℓ`.
  obtain ⟨B, hBeff, hDB⟩ := (riemannRochSpace_ne_bot_iff hF).mp
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF D).mp (by omega))
  have hBdeg := Divisor.degree_eq_of_linearlyEquivalent hF hDB
  have hBdim : 2 ≤ Divisor.dim B := Divisor.dim_eq_of_linearlyEquivalent hF hDB ▸ hdim
  -- `L(B)` holds a transcendental `x`, whose poles are bounded by `B`, so `[F : k(x)] ≤ deg B`.
  obtain ⟨x, hxB, hx⟩ := Divisor.exists_mem_riemannRochSpace_transcendental hF hex hBdim
  exact ⟨x, hx, hBdeg.symm ▸ Divisor.finrank_adjoin_le_degree_of_mem_riemannRochSpace hF hBeff hxB⟩

end TauCeti

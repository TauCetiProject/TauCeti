/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.SModEq.Basic
public import Mathlib.NumberTheory.GaussSum
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.RingTheory.Valuation.Basic
import Mathlib.Algebra.CharP.Quotient
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Basic
import TauCeti.RingTheory.Valuation.Basic

/-!
# Gauss sums over finite fields and finite rings

This file extends Mathlib's theory of Gauss sums `g(χ, ψ)` in `Mathlib.NumberTheory.GaussSum`:
writing a Gauss sum as a sum over the units (`MulChar.gaussSum_eq_sum_units`), pushing it along a
ring homomorphism of the coefficients (`MulChar.gaussSum_ringHomComp`, the counterpart of
`jacobiSum_ringHomComp`), and four properties over finite fields and rings of prime
characteristic.

Let `χ` be a nontrivial multiplicative character and `ψ` a primitive additive character, both
with complex values. Mathlib's `gaussSum_mul_gaussSum_eq_card` computes
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #F`, and `star_gaussSum_eq` identifies `g(χ⁻¹, ψ⁻¹)` with the complex
conjugate of `g(χ, ψ)`. Together they give the classical absolute value `|g(χ, ψ)| = √#F`.

Over a finite commutative ring `R` that is not a field the same absolute value holds once the
shifted sums `g(χ, x ↦ ψ (b * x))` are `χ⁻¹ b` times `g(χ, ψ)` for every `b`, nonunits included.
For a unit `b` this is Mathlib's `gaussSum_mulShift_eq`; for a nonunit `b` it says that the shifted
sum vanishes, which follows from a unit `u` with `b * (u - 1) = 0` and `χ u ≠ 1`. Such units exist
when `χ` is primitive: for Dirichlet characters, and for the residue characters of Hecke
characters of a number field.

Let `l` be a prime and `χ` a character with `χ ^ l = 1`, with values in a domain `R`. Raising to
the `l`-th power is additive modulo `l`, so `g(χ, ψ)^l ≡ g(χ^l, ψ^l) = g(1, ψ^l) ≡ -1` modulo
`l R` as soon as `ψ ^ l` is nontrivial. This is the congruence behind `Φ(P) ≡ -1 (mod l)` for the
`l`-th power `Φ(P)` of the Gauss sum of the `l`-th power residue character.

If instead the coefficients have characteristic `p`, then raising to the power `q = p ^ n` is
additive, so `g(χ, ψ) ^ q = g(χ ^ q, ψ ^ q)`; when `χ ^ q = χ` and `q` is invertible in `F`,
reindexing gives `g(χ, ψ) ^ q = χ⁻¹ (q) g(χ, ψ)`. Read modulo a prime of residue
characteristic `p`, this computes the power residue symbol of `Φ(P)` at a second prime.

If `F` has characteristic `p` and `ψ` is invariant under the Frobenius `x ↦ x ^ p`, as every
additive character factoring through the trace to `𝔽_p` is (`TauCeti.apply_pow_char_of_trace`),
then reindexing the Gauss sum by the Frobenius gives `g(χ ^ p, ψ) = g(χ, ψ)`.

## Main results

* `MulChar.gaussSum_eq_sum_units`: `g(χ, ψ) = ∑_{x ∈ Rˣ} χ(x) ψ(x)`, as `χ` vanishes off the
  units.
* `TauCeti.norm_gaussSum_of_mul_gaussSum_inv_eq`: `‖g(χ, ψ)‖ = √n` when
  `g(χ, ψ) g(χ⁻¹, ψ⁻¹) = n`.
* `TauCeti.norm_gaussSum`: `‖g(χ, ψ)‖ = √#F`.
* `MulChar.norm_gaussSum_inv`: `‖g(χ⁻¹, ψ)‖ = ‖g(χ, ψ)‖` for complex characters of a finite ring.
* `TauCeti.gaussSum_ne_zero`: `g(χ, ψ) ≠ 0` for every `χ` when `ψ` is primitive and `#F ≠ 0` in
  the coefficients.
* `TauCeti.sum_prod_eq_prod_gaussSum`, `TauCeti.sum_prod_neg_eq_prod_gaussSum`: a sum over `A^ι`
  of products of one-variable factors `ψ(±xᵢ) χᵢ(xᵢ)` is a product of Gauss sums.
* `MulChar.gaussSum_mulShift_eq_zero_of_mul_sub_one_eq_zero`: the Gauss sum against a shift
  `x ↦ ψ (b * x)` vanishes if `b * (u - 1) = 0` for a unit `u` with `χ u ≠ 1`.
* `MulChar.gaussSum_mulShift_eq_inv_mul_gaussSum`: `g(χ, x ↦ ψ (b * x)) = χ⁻¹ b * g(χ, ψ)` for
  every `b` when the characters take values in an integral domain and `χ` is primitive, that is,
  nontrivial on some unit `1 + c * a` for each `a ≠ 0`.
* `MulChar.sum_gaussSum_mulShift`: the sum over all shift parameters factors as
  `(∑ x, χ x) * ∑ a, ψ a`.
* `MulChar.gaussSum_mulShift_eq_ite`: over a finite field the usual shift formula extends
  to zero, with a single exceptional value for the trivial multiplicative character.
* `TauCeti.gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift` and
  `TauCeti.norm_gaussSum_of_forall_mulShift`: `g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #R` and `‖g(χ, ψ)‖ = √#R`
  over a finite ring, when the shifted sums are proportional to `χ⁻¹`.
* `TauCeti.gaussSum_pow_modEq_neg_one`: `g(χ, ψ)^l ≡ -1 (mod l)` when `χ ^ l = 1` and
  `ψ ^ l ≠ 1`.
* `TauCeti.gaussSum_pow_char_pow`: `g(χ, ψ) ^ q = χ⁻¹ (q) g(χ, ψ)` when the coefficients have
  characteristic `p`, `q = p ^ n` and `χ ^ q = χ`.
* `TauCeti.apply_pow_char_of_trace`: `ψ (x ^ p) = ψ x` when `ψ` factors through the trace to
  `𝔽_p`.
* `MulChar.gaussSum_ringHomComp`: `g(f ∘ χ, f ∘ ψ) = f (g(χ, ψ))` for a ring homomorphism `f` of
  the coefficients.
* `TauCeti.map_gaussSum_of_compAddChar_eq_pow`: `σ (g(χ, ψ)) = χ'⁻¹ (c) g(χ', ψ)` if a ring
  endomorphism `σ` of the coefficients satisfies `σ ∘ χ = χ'` and `σ ∘ ψ = ψ ^ c`, and `c` is a
  unit.
* `MulChar.gaussSum_pow_eq_sum`: `g(χ, ψ) ^ k = ∑_{x : Fin k → R} χ (∏ xᵢ) ψ (∑ xᵢ)`.
* `MulChar.gaussSum_pow_char_left`: `g(χ ^ p, ψ) = g(χ, ψ)` when `ψ (x ^ p) = ψ x`.
* `Valuation.map_gaussSum_le_one`, `Valuation.map_gaussSum_eq_one`: a Gauss sum has valuation at
  most `1` for every valuation of the coefficients, and valuation `1`, that is, it is a unit, when
  the valuation is trivial on the characteristic `p` of the finite field and `ψ` is primitive.
* `Valuation.map_gaussSum_mul_div_sub_one_lt_one`: for `ψ` primitive, if `η` is congruent to
  `1` at a valuation `v` on the units, then so is `g(χ η, ψ) / g(χ, ψ)`. Above `p` this is trivial,
  since there the congruence forces `η = 1`.

## References

* K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*, Chapter 8, §2,
  Proposition 8.2.2, and Chapter 14, §5.
-/

public section

namespace TauCeti

variable {F : Type*} [Field F] [Fintype F]

/-- **The absolute value of a complex Gauss sum from its product with the conjugate sum.** If
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = n` for characters of a finite ring `R` with values in `ℂ`, then
`‖g(χ, ψ)‖ = √n`, as `g(χ⁻¹, ψ⁻¹)` is the complex conjugate of `g(χ, ψ)`. -/
theorem norm_gaussSum_of_mul_gaussSum_inv_eq {R : Type*} [CommRing R] [Fintype R]
    {χ : MulChar R ℂ} {ψ : AddChar R ℂ} {n : ℕ} (h : gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = n) :
    ‖gaussSum χ ψ‖ = √n := by
  rw [← star_gaussSum_eq, ← starRingEnd_apply, Complex.mul_conj'] at h
  rw [← Real.sqrt_sq (norm_nonneg _)]
  exact congrArg Real.sqrt (by exact_mod_cast h)

/-- **A complex Gauss sum has absolute value `√#F`.** If `χ` is a nontrivial multiplicative
character and `ψ` a primitive additive character of a finite field `F`, both with values in `ℂ`,
then `‖g(χ, ψ)‖ = √#F`. -/
theorem norm_gaussSum {χ : MulChar F ℂ} (hχ : χ ≠ 1) {ψ : AddChar F ℂ} (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = √(Fintype.card F) :=
  norm_gaussSum_of_mul_gaussSum_inv_eq (gaussSum_mul_gaussSum_eq_card hχ hψ)

/-- **Inverting the multiplicative character preserves the absolute value of a complex Gauss
sum.** For characters of a finite ring with values in `ℂ`, `‖g(χ⁻¹, ψ)‖ = ‖g(χ, ψ)‖`, as
`g(χ⁻¹, ψ) = χ (-1) · conj g(χ, ψ)` and `χ (-1) = ±1`. Mathlib's
`DirichletCharacter.norm_gaussSum_inv` is the case of Dirichlet characters. -/
theorem _root_.MulChar.norm_gaussSum_inv {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R ℂ)
    (ψ : AddChar R ℂ) : ‖gaussSum χ⁻¹ ψ‖ = ‖gaussSum χ ψ‖ := by
  have h : ‖χ (-1)‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one (by rw [← map_pow, neg_one_sq, map_one]) two_ne_zero
  rw [gaussSum_inv_eq_conj, norm_mul, h, one_mul, Complex.norm_conj]

/-- **Gauss sums with a primitive additive character do not vanish.** Over a finite field `F`,
if `ψ` is primitive and `#F` is nonzero in the domain `R` of values, then `g(χ, ψ) ≠ 0` for every
multiplicative character `χ`, the trivial one included, whose Gauss sum is `-1`. Mathlib's
`gaussSum_ne_zero_of_nontrivial` is the case of nontrivial `χ`. -/
theorem gaussSum_ne_zero {R : Type*} [CommRing R] [IsDomain R] (h : (Fintype.card F : R) ≠ 0)
    (χ : MulChar F R) {ψ : AddChar F R} (hψ : ψ.IsPrimitive) : gaussSum χ ψ ≠ 0 := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · rw [gaussSum_one_left (by simpa using hψ one_ne_zero)]
    exact neg_ne_zero.mpr one_ne_zero
  · exact gaussSum_ne_zero_of_nontrivial h hχ hψ

/-- **A product of Gauss sums as one sum.** Over a finite ring `A`, the sum over `A^ι` of the
product of the one-variable factors `ψ(xᵢ) χᵢ(xᵢ)` is the product of the Gauss sums
`g(χᵢ, ψ)`. -/
theorem sum_prod_eq_prod_gaussSum {A R ι : Type*} [CommRing A] [Fintype A] [CommRing R]
    [Fintype ι] [DecidableEq ι] (ψ : AddChar A R) (χ : ι → MulChar A R) :
    ∑ x : ι → A, ∏ i, ψ (x i) * χ i (x i) = ∏ i, gaussSum (χ i) ψ := by
  rw [← Fintype.prod_sum (fun i z ↦ ψ z * χ i z)]
  simp [gaussSum, mul_comm]

/-- **A product of Gauss sums at `-x` as one sum.** Over a finite ring `A`, the sum over `A^ι` of
the product of the one-variable factors `ψ(-xᵢ) χᵢ(xᵢ)` is the product of the
`χᵢ(-1) g(χᵢ, ψ)`. -/
theorem sum_prod_neg_eq_prod_gaussSum {A R ι : Type*} [CommRing A] [Fintype A] [CommRing R]
    [Fintype ι] [DecidableEq ι] (ψ : AddChar A R) (χ : ι → MulChar A R) :
    ∑ x : ι → A, ∏ i, ψ (-x i) * χ i (x i) = ∏ i, χ i (-1) * gaussSum (χ i) ψ := by
  rw [← Fintype.prod_sum (fun i z ↦ ψ (-z) * χ i z)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [← gaussSum_inv_right, gaussSum]
  simp [AddChar.inv_apply, mul_comm]

/-- **The `l`-th power of a Gauss sum modulo `l`.** Let `l` be a prime, `χ` a multiplicative
character with `χ ^ l = 1` and `ψ` an additive character with `ψ ^ l ≠ 1` of a finite field `F`,
both with values in a domain `R`. Then `g(χ, ψ)^l ≡ -1` modulo `l R`. -/
theorem gaussSum_pow_modEq_neg_one {R : Type*} [CommRing R] [IsDomain R] {l : ℕ} [Fact l.Prime]
    {χ : MulChar F R} (hχ : χ ^ l = 1) {ψ : AddChar F R} (hψ : ψ ^ l ≠ 1) :
    gaussSum χ ψ ^ l ≡ -1 [SMOD Ideal.span {(l : R)}] := by
  by_cases hl : IsUnit (l : R)
  · rw [Ideal.span_singleton_eq_top.mpr hl]
    exact SModEq.top
  have := CharP.quotient R l hl
  -- In `R ⧸ l R`, of characteristic `l`, the `l`-th power of `g(χ, ψ)` is `g(χ ^ l, ψ ^ l)`.
  rw [SModEq.sub_mem, ← Ideal.Quotient.eq, ← gaussSum_one_left hψ, ← hχ, map_pow, gaussSum,
    gaussSum, map_sum, map_sum, sum_pow_char]
  simp only [map_mul, mul_pow, ← map_pow, ← MulChar.pow_apply' χ (Fact.out : l.Prime).ne_zero,
    _root_.pow_apply]

/-- **The Frobenius on a Gauss sum.** Let `R` have prime characteristic `p` and let `q = p ^ n` be
invertible in the finite ring `A`. If the multiplicative character `χ` satisfies `χ ^ q = χ`,
for instance because its order divides `q - 1`, then `g(χ, ψ) ^ q = χ⁻¹ (q) g(χ, ψ)` for every
additive character `ψ`. For a quadratic character this is Mathlib's
`MulChar.IsQuadratic.gaussSum_frob_iter`. -/
theorem gaussSum_pow_char_pow {A : Type*} [CommRing A] [Fintype A] {R : Type*} [CommRing R]
    {p : ℕ} [Fact p.Prime] [CharP R p] {n : ℕ} {χ : MulChar A R} (hχ : χ ^ p ^ n = χ)
    (ψ : AddChar A R) (hq : IsUnit ((p : A) ^ n)) :
    gaussSum χ ψ ^ p ^ n = χ⁻¹ ((p : A) ^ n) * gaussSum χ ψ := by
  have h : gaussSum χ ψ ^ p ^ n = gaussSum χ (ψ ^ p ^ n) := by
    rw [gaussSum, gaussSum, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [mul_pow, ← MulChar.pow_apply' χ (pow_ne_zero n (Fact.out : p.Prime).ne_zero), hχ,
      _root_.pow_apply]
  rw [h, AddChar.pow_mulShift, Nat.cast_pow, ← hq.unit_spec, gaussSum_mulShift_eq]

section FiniteRing

variable {R : Type*} [CommRing R] [Fintype R]

/-- **The product of a Gauss sum and its conjugate sum is `#R`** whenever the shifted Gauss sums
are proportional to `χ⁻¹`. Let `ψ` be a primitive additive character of the finite ring `R`, and
suppose that `g(χ, x ↦ ψ (b * x)) = χ⁻¹ b * g(χ, ψ)` for every `b ∈ R`, nonunits included. Then
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #R`. Over a finite field this is Mathlib's
`gaussSum_mul_gaussSum_eq_card`; over `ZMod n` the hypothesis holds for primitive Dirichlet
characters (`gaussSum_mulShift_of_isPrimitive`). -/
theorem gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift {R' : Type*} [CommRing R']
    [IsDomain R'] {χ : MulChar R R'} {ψ : AddChar R R'}
    (hχ : ∀ b, gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ) (hψ : ψ.IsPrimitive) :
    gaussSum χ ψ * gaussSum χ⁻¹ ψ⁻¹ = Fintype.card R := by
  classical
  simp only [gaussSum]
  rw [Finset.mul_sum]
  calc
    ∑ b, gaussSum χ ψ * (χ⁻¹ b * ψ⁻¹ b) = ∑ b, gaussSum χ (ψ.mulShift b) * ψ⁻¹ b := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hχ b]
      ring
    _ = ∑ b, ∑ a, χ a * ψ (b * a) * ψ (-b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [gaussSum, AddChar.mulShift_apply, AddChar.inv_apply, Finset.sum_mul]
    _ = ∑ a, χ a * ∑ b, ψ (b * (a - 1)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [mul_assoc, ← ψ.map_add_eq_mul]
      congr 2
      ring
    _ = Fintype.card R := by
      simp_rw [AddChar.sum_mulShift _ hψ]
      rw [Finset.sum_eq_single 1]
      · simp
      · intro b _ hb
        simp [sub_eq_zero, hb]
      · simp

/-- **A complex Gauss sum has absolute value `√#R`** whenever the shifted Gauss sums are
proportional to `χ⁻¹`: if `ψ` is a primitive additive character of the finite ring `R` and
`g(χ, x ↦ ψ (b * x)) = χ⁻¹ b * g(χ, ψ)` for every `b ∈ R`, then `‖g(χ, ψ)‖ = √#R`. -/
theorem norm_gaussSum_of_forall_mulShift {χ : MulChar R ℂ} {ψ : AddChar R ℂ}
    (hχ : ∀ b, gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ) (hψ : ψ.IsPrimitive) :
    ‖gaussSum χ ψ‖ = √(Fintype.card R) :=
  norm_gaussSum_of_mul_gaussSum_inv_eq (gaussSum_mul_gaussSum_inv_eq_card_of_forall_mulShift hχ hψ)

end FiniteRing

omit [Fintype F] in
/-- An additive character factoring through the trace to `𝔽_p` is invariant under the Frobenius:
if `ψ x = g (Tr x)` for all `x`, then `ψ (x ^ p) = ψ x`. -/
theorem apply_pow_char_of_trace {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {R : Type*} [Monoid R] {ψ : AddChar F R} {g : ZMod p → R}
    (hψ : ∀ x, ψ x = g (Algebra.trace (ZMod p) F x)) (x : F) :
    ψ (x ^ p) = ψ x := by
  by_cases hF : Finite F
  swap
  · -- an infinite field is not finite over `ZMod p`, so the trace vanishes
    have hb : ¬∃ s : Finset F, Nonempty (Module.Basis s (ZMod p) F) := by
      rintro ⟨s, ⟨b⟩⟩
      have := Module.Finite.of_basis b
      exact hF (Module.finite_of_finite (ZMod p))
    have h0 (y : F) : Algebra.trace (ZMod p) F y = 0 := by
      rw [Algebra.trace_eq_zero_of_not_exists_basis _ hb]
      rfl
    rw [hψ, hψ, h0, h0]
  have h : x ^ p = FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod p) F x := by
    rw [FiniteField.coe_frobeniusAlgEquivOfAlgebraic, ZMod.card]
  rw [hψ, hψ, h, Algebra.trace_eq_of_algEquiv]

end TauCeti

namespace MulChar

/-- **A Gauss sum over the units.** `g(χ, ψ) = ∑_{x ∈ Rˣ} χ(x) ψ(x)`: the terms off the units
vanish because `χ` does (`MulChar.sum_mul_eq_sum_units`). -/
theorem gaussSum_eq_sum_units {R R' : Type*} [CommRing R] [Fintype R] [Fintype Rˣ] [CommRing R']
    (χ : MulChar R R') (ψ : AddChar R R') : gaussSum χ ψ = ∑ x : Rˣ, χ x * ψ x := by
  rw [gaussSum, sum_mul_eq_sum_units]

/-- Summing a Gauss sum over all shifts of its additive character gives the product of
the two character sums. In particular the result vanishes when the coefficient ring `S`
is a domain and either character is nontrivial. -/
theorem sum_gaussSum_mulShift {R S : Type*} [CommRing R] [Fintype R] [CommRing S]
    (χ : MulChar R S) (ψ : AddChar R S) :
    ∑ a : R, gaussSum χ (ψ.mulShift a) = (∑ x, χ x) * ∑ a, ψ a := by
  simp only [gaussSum, AddChar.mulShift_apply]
  rw [Finset.sum_comm, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [← Finset.mul_sum]
  by_cases hx : IsUnit x
  · rw [(IsUnit.isUnit_iff_mulRight_bijective.mp hx).sum_comp ψ]
  · simp [χ.map_nonunit hx]

/-- Over a domain of coefficients, the sum over all shifts of a nontrivial additive
character vanishes for any multiplicative character. -/
theorem sum_gaussSum_mulShift_eq_zero_of_ne_one_right {R S : Type*} [CommRing R] [Fintype R]
    [CommRing S] [IsDomain S] (χ : MulChar R S) {ψ : AddChar R S} (hψ : ψ ≠ 1) :
    ∑ a : R, gaussSum χ (ψ.mulShift a) = 0 := by
  rw [χ.sum_gaussSum_mulShift, AddChar.sum_eq_zero_of_ne_one hψ, mul_zero]

/-- **A Gauss sum against a degenerate shift vanishes.** Let `u` be a unit of the finite ring `R`
and `b` an element with `b * (u - 1) = 0`, so that the shifted additive character
`x ↦ ψ (b * x)` is invariant under multiplication by `u`. If `χ u ≠ 1`, then the Gauss sum of `χ`
against that shifted character is `0`. -/
theorem gaussSum_mulShift_eq_zero_of_mul_sub_one_eq_zero {R : Type*} [CommRing R] [Fintype R]
    {R' : Type*} [CommRing R'] [IsDomain R'] (χ : MulChar R R') (ψ : AddChar R R') {b : R}
    {u : Rˣ} (hbu : b * (u - 1) = 0) (hu : χ u ≠ 1) : gaussSum χ (ψ.mulShift b) = 0 := by
  have hb : b * u = b := by linear_combination hbu
  have h := gaussSum_mulShift χ (ψ.mulShift b) u
  rw [AddChar.mulShift_mulShift, hb] at h
  by_contra hne
  exact hu ((mul_eq_right₀ hne).mp h)

/-- **Shifted Gauss sums of a primitive character.** Let `χ` be a multiplicative character of
the finite ring `R`, with values in an integral domain `R'`, that is primitive in the sense that
for every `a ≠ 0` some unit `1 + c * a` has `χ (1 + c * a) ≠ 1`, and `ψ` an additive character
of `R` with values in `R'`. Then `g(χ, x ↦ ψ (b * x)) = χ⁻¹ b * g(χ, ψ)` for every `b`: for a unit
`b` this is `gaussSum_mulShift_eq`, and for a nonunit `b` both sides vanish. This is the
hypothesis of `TauCeti.norm_gaussSum_of_forall_mulShift`; for Dirichlet characters it is
Mathlib's `gaussSum_mulShift_of_isPrimitive`. -/
theorem gaussSum_mulShift_eq_inv_mul_gaussSum {R : Type*} [CommRing R] [Fintype R]
    {R' : Type*} [CommRing R'] [IsDomain R'] {χ : MulChar R R'}
    (hχ : ∀ a : R, a ≠ 0 → ∃ c : R, IsUnit (1 + c * a) ∧ χ (1 + c * a) ≠ 1)
    (ψ : AddChar R R') (b : R) : gaussSum χ (ψ.mulShift b) = χ⁻¹ b * gaussSum χ ψ := by
  by_cases hb : IsUnit b
  · simpa using gaussSum_mulShift_eq χ ψ hb.unit
  · -- a nonunit of a finite ring is a zero divisor
    obtain ⟨a, hba, ha⟩ : ∃ a : R, b * a = 0 ∧ a ≠ 0 := by
      by_contra! h
      exact hb (isLeftRegular_iff_right_eq_zero_of_mul.mpr h).isUnit_of_finite
    obtain ⟨c, hc, hχc⟩ := hχ a ha
    rw [χ⁻¹.map_nonunit hb, zero_mul]
    refine gaussSum_mulShift_eq_zero_of_mul_sub_one_eq_zero χ ψ (u := hc.unit) ?_ (by simpa)
    rw [hc.unit_spec, add_sub_cancel_left, mul_left_comm, hba, mul_zero]

/-- Pushing a multiplicative and an additive character along a ring homomorphism `f` of the
coefficients pushes their Gauss sum along `f`: `g(f ∘ χ, f ∘ ψ) = f (g(χ, ψ))`. This is the
Gauss-sum counterpart of `jacobiSum_ringHomComp`. -/
theorem gaussSum_ringHomComp {R R' R'' : Type*} [CommRing R] [Fintype R] [CommRing R']
    [CommRing R''] (χ : MulChar R R') (ψ : AddChar R R') (f : R' →+* R'') :
    gaussSum (χ.ringHomComp f) (f.toMonoidHom.compAddChar ψ) = f (gaussSum χ ψ) := by
  simp [gaussSum, MonoidHom.coe_compAddChar]

/-- **The Galois action on a Gauss sum.** If a ring endomorphism `σ` of the values sends `χ` to
`χ'` and `ψ` to `ψ ^ c`, and `c` is a unit, then `σ (g(χ, ψ)) = χ'⁻¹ (c) g(χ', ψ)`. -/
theorem _root_.TauCeti.map_gaussSum_of_compAddChar_eq_pow {R R' : Type*} [CommRing R] [Fintype R]
    [CommRing R'] {χ χ' : MulChar R R'} {ψ : AddChar R R'} {σ : R' →+* R'} {c : ℕ}
    (hχ : χ.ringHomComp σ = χ') (hψ : σ.toMonoidHom.compAddChar ψ = ψ ^ c)
    (hc : IsUnit (c : R)) : σ (gaussSum χ ψ) = χ'⁻¹ c * gaussSum χ' ψ := by
  rw [← gaussSum_ringHomComp, hχ, hψ, AddChar.pow_mulShift, ← hc.unit_spec,
    gaussSum_mulShift_eq]

/-- The `k`-th power of a Gauss sum, expanded over `k`-tuples:
`g(χ, ψ) ^ k = ∑_{x : Fin k → R} χ (x₁ ⋯ xₖ) ψ (x₁ + ⋯ + xₖ)`. -/
theorem gaussSum_pow_eq_sum {R R' : Type*} [CommRing R] [Fintype R] [CommRing R']
    (χ : MulChar R R') (ψ : AddChar R R') (k : ℕ) :
    gaussSum χ ψ ^ k = ∑ x : Fin k → R, χ (∏ i, x i) * ψ (∑ i, x i) := by
  rw [gaussSum, Fintype.sum_pow]
  refine Fintype.sum_congr _ _ fun x ↦ ?_
  rw [Finset.prod_mul_distrib, map_prod, AddChar.map_sum_eq_prod]

variable {F : Type*} [Field F] [Fintype F]

open scoped Classical in
/-- For a multiplicative shift by `a` in a finite field, the shifted Gauss sum is the
unshifted sum times `χ⁻¹ a`, except at `a = 0` for the trivial character, where it is
`Nat.card F - 1` cast into `S`. -/
theorem gaussSum_mulShift_eq_ite {S : Type*} [CommRing S] [NoZeroDivisors S]
    (χ : MulChar F S) (ψ : AddChar F S) (a : F) :
    gaussSum χ (ψ.mulShift a) =
      if a = 0 ∧ χ = 1 then ↑(Nat.card F - 1) else χ⁻¹ a * gaussSum χ ψ := by
  nontriviality S
  have : IsDomain S := NoZeroDivisors.to_isDomain S
  by_cases ha : a = 0
  · subst a
    by_cases hχ : χ = 1
    · simp [hχ, Fintype.card_units]
    · simp [hχ, gaussSum_one_right hχ]
  · simpa [ha] using gaussSum_mulShift_eq χ ψ (Units.mk0 a ha)

/-- **Gauss sums are invariant under the Frobenius.** If `F` has characteristic `p` and the
additive character `ψ` satisfies `ψ (x ^ p) = ψ x`, then `g(χ ^ p, ψ) = g(χ, ψ)` for every
multiplicative character `χ`. -/
theorem gaussSum_pow_char_left {R : Type*} [CommRing R] {p : ℕ} [CharP F p]
    (χ : MulChar F R) {ψ : AddChar F R} (hψ : ∀ x, ψ (x ^ p) = ψ x) :
    gaussSum (χ ^ p) ψ = gaussSum χ ψ := by
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  conv_rhs => rw [gaussSum, ← (frobeniusEquiv F p).toEquiv.sum_comp]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp [frobenius_def, hψ, MulChar.pow_apply' χ (Fact.out : p.Prime).ne_zero]

end MulChar

namespace Valuation

section Ring

variable {R' Γ₀ : Type*} [CommRing R'] [LinearOrderedCommMonoidWithZero Γ₀]
  (v : Valuation R' Γ₀)

/-- A Gauss sum over a finite ring has valuation at most `1` for every valuation of the
coefficients. -/
theorem map_gaussSum_le_one {R : Type*} [CommRing R] [Fintype R] (χ : MulChar R R')
    (ψ : AddChar R R') : v (gaussSum χ ψ) ≤ 1 :=
  v.map_sum_le fun a _ ↦ by
    rw [map_mul, v.map_addChar_eq_one, mul_one]
    exact v.map_mulChar_le_one χ a

variable {F : Type*} [Field F] [Fintype F]

/-- **Gauss sums are units away from the characteristic.** For a primitive additive character
`ψ` of a finite field `F` and a valuation `v` with `v p = 1`, `p` the characteristic of `F`, every
Gauss sum `g(χ, ψ)` has valuation `1`. For `χ ≠ 1`, both factors of
`g(χ, ψ) g(χ⁻¹, ψ⁻¹) = #F` have valuation at most `1`; for `χ = 1`, `g(1, ψ) = -1`. -/
theorem map_gaussSum_eq_one [IsDomain R'] (hv : v (ringChar F : R') = 1) (χ : MulChar F R')
    {ψ : AddChar F R'} (hψ : ψ.IsPrimitive) : v (gaussSum χ ψ) = 1 := by
  rcases eq_or_ne χ 1 with rfl | hχ
  · rw [gaussSum_one_left (by simpa using hψ one_ne_zero), map_neg, map_one]
  obtain ⟨n, -, hn⟩ := FiniteField.card F (ringChar F)
  have h := congrArg v (gaussSum_mul_gaussSum_eq_card hχ hψ)
  rw [map_mul, hn, Nat.cast_pow, map_pow, hv, one_pow] at h
  exact le_antisymm (v.map_gaussSum_le_one χ ψ)
    (h ▸ mul_le_of_le_one_right' (v.map_gaussSum_le_one χ⁻¹ ψ⁻¹))

end Ring

section Field

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation K Γ₀)
  {F : Type*} [Field F] [Fintype F]

/-- For a primitive additive character `ψ`, changing `χ` by a character `η` that is congruent to
`1` at `v` on the units changes the Gauss sum by a factor congruent to `1` at `v`. When `v p = 1`
for the characteristic `p`, the difference `g(χ η, ψ) - g(χ, ψ) = ∑ χ(a) (η(a) - 1) ψ(a)` is small
and `g(χ, ψ)` is a unit. When `v p < 1`, the values of `η` are roots of unity of order `q - 1`
prime to `p`, so the congruence forces `η = 1`. -/
theorem map_gaussSum_mul_div_sub_one_lt_one (χ : MulChar F K) {η : MulChar F K}
    (hη : ∀ a : Fˣ, v (η a - 1) < 1) {ψ : AddChar F K} (hψ : ψ.IsPrimitive) :
    v (gaussSum (χ * η) ψ / gaussSum χ ψ - 1) < 1 := by
  rcases (v.map_natCast_le_one (ringChar F)).eq_or_lt with hv | hv
  · have hg : v (gaussSum χ ψ) = 1 := v.map_gaussSum_eq_one hv χ hψ
    have hg0 : gaussSum χ ψ ≠ 0 := by rintro h; simp [h] at hg
    have hdiff : gaussSum (χ * η) ψ - gaussSum χ ψ = ∑ a, χ a * (η a - 1) * ψ a := by
      simp only [gaussSum, ← Finset.sum_sub_distrib, MulChar.coeToFun_mul, Pi.mul_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [div_sub_one hg0, map_div₀, hg, div_one, hdiff]
    refine v.map_sum_lt one_ne_zero fun a _ ↦ ?_
    rcases eq_or_ne a 0 with rfl | ha
    · simp [MulChar.map_zero]
    · rw [map_mul, map_mul, v.map_addChar_eq_one, mul_one, ← Units.val_mk0 ha]
      exact (mul_le_of_le_one_left' (v.map_mulChar_le_one χ _)).trans_lt (hη _)
  -- Above `p`, `v (q - 1) = 1`, so the root of unity `η a` of order `q - 1` is `1`.
  have hq : v ((Fintype.card F - 1 : ℕ) : K) = 1 := by
    obtain ⟨n, -, hn⟩ := FiniteField.card F (ringChar F)
    rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one, ← neg_sub, map_neg, v.map_one_sub_of_lt]
    rw [hn, Nat.cast_pow, map_pow]
    exact pow_lt_one₀ zero_le hv n.ne_zero
  have hη1 : η = 1 := MulChar.ext fun a ↦ by
    rw [MulChar.one_apply_coe]
    refine v.eq_one_of_pow_eq_one_of_sub_one_lt_one ?_ hq (hη a)
    rw [← MulChar.pow_apply_coe, η.pow_card_sub_one_eq_one, MulChar.one_apply_coe]
  rw [hη1, mul_one, div_self (TauCeti.gaussSum_ne_zero hψ.natCast_card_ne_zero χ hψ), sub_self,
    map_zero]
  exact zero_le.trans_lt hv

end Field

end Valuation

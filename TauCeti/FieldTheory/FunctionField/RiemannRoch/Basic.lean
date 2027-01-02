/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.RingTheory.Finiteness.Finsupp
public import TauCeti.FieldTheory.FunctionField.ConstantField
public import TauCeti.FieldTheory.FunctionField.Divisor.Basic
public import TauCeti.FieldTheory.FunctionField.Place.Existence
public import TauCeti.FieldTheory.FunctionField.Place.Filtration
import Mathlib.Algebra.Module.Submodule.Union
import TauCeti.LinearAlgebra.Dimension.Submodule

/-!
# Riemann–Roch spaces

The **Riemann–Roch space** of a divisor `D` of an algebraic function field `F / k` is the
`k`-subspace

`L(D) = {f : F | div f + D ≥ 0}`

of functions whose poles are bounded by `D`, and `ℓ(D) = dim_k L(D)` is its dimension.  This
file constructs `L(D)`, proves the two computations that pin it down at the bottom of the
divisor order, and proves that it is always finite-dimensional with the sharp bound
`ℓ(D) ≤ deg D⁺ + 1` over an exact constant field.  It is Stichtenoth, *Algebraic Function
Fields and Codes*, 2nd ed., Definition 1.4.4 through Definition 1.4.10.

## Main definitions

* `TauCeti.riemannRochSpace`: the Riemann–Roch space `L(D) : Submodule k F` (Definition 1.4.4).
  Its membership condition is the multiplicative `v_P f ≤ exp (D P)`, which is junk-free at
  `f = 0` — no separate `∪ {0}` clause is needed, unlike in the additive `ord_P` form.
* `TauCeti.Divisor.dim`: the dimension `ℓ(D) = dim_k L(D)` (Definition 1.4.10).

## Main results

* `TauCeti.mem_riemannRochSpace_of_pow_mem`: if `f ^ n ∈ L(D)` and `D < n (E + 1)`, then
  `f ∈ L(E)`.
* `TauCeti.one_mem_riemannRochSpace_iff`: `1 ∈ L(D)` exactly when `D` is effective.
* `TauCeti.mul_mem_riemannRochSpace_add`: multiplication maps `L(A) × L(B)` into `L(A + B)`.
* `TauCeti.exists_linearMap_mul_riemannRochSpace`: multiplication by a section of `L(D)` is a
  `k`-linear map `L(B) → L(E)` when `D + B ≤ E`.
* `TauCeti.riemannRochSpace_mul_le_riemannRochSpace_add` and
  `TauCeti.riemannRochSpace_pow_le_riemannRochSpace_nsmul`: as products of subspaces,
  `L(A) · L(B) ⊆ L(A + B)` and `L(A)ⁿ ⊆ L(n A)`.
* `TauCeti.riemannRochSpace_zero`: `L(0)` is the field of constants `algebraicClosure k F` — over
  an exact constant field, `L(0) = k` (`TauCeti.riemannRochSpace_zero_of_isIntegrallyClosedIn`,
  Lemma 1.4.7(a)).
* `TauCeti.riemannRochSpace_eq_bot_of_lt_zero`: `L(D) = 0` for `D < 0` (Lemma 1.4.7(b)).
* `TauCeti.riemannRochSpace_sub_ofFinset_eq`: if removing any single place of a finite set `T`
  leaves `L(D)` unchanged, so does removing all of `T` at once.
* `TauCeti.Divisor.dim_add_card_le_dim_add_ofFinset`: if adding each place of a finite set `T`
  to `D` raises `ℓ`, then adding all of `T` raises `ℓ` by at least `#T`.
* `TauCeti.finrank_riemannRochSpace_add_ofPoint_le`: adding one place to a divisor raises `ℓ`
  by at most the degree of that place (Lemma 1.4.8, the one-place-at-a-time estimate).
* `TauCeti.finrank_quotient_riemannRochSpace_le_degree_sub`: for `D ≤ E` the quotient
  `L(E)/L(D)` has dimension at most `deg E - deg D`, equivalently
  `TauCeti.Divisor.dim_le_dim_add_degree_sub`: `ℓ(E) ≤ ℓ(D) + (deg E - deg D)` (Lemma 1.4.8).
* `TauCeti.rank_quotient_riemannRochSpace_add_dim`: the rank of `L(E)/L(D)` is exactly
  `ℓ(E) - ℓ(D)`, in the subtraction-free form `rank (L(E)/L(D)) + ℓ(D) = ℓ(E)`.
* `TauCeti.finiteDimensional_riemannRochSpace` and
  `TauCeti.Divisor.dim_le_degree_posPart_add_one`: `L(D)` is finite-dimensional, with
  `ℓ(D) ≤ deg D⁺ + [algebraicClosure k F : k]` and hence `ℓ(D) ≤ deg D⁺ + 1` over an exact
  constant field (Proposition 1.4.9).
* `TauCeti.natCard_riemannRochSpace`: `#L(D) = q ^ ℓ(D)`.
* `TauCeti.exists_sum_smul_eq_of_mem_riemannRochSpace`: `ℓ(D)` nonzero functions in `L(D)` with
  pairwise distinct orders at a place span `L(D)`.
* `TauCeti.mem_algebraicClosure_of_mul_mem_riemannRochSpace`: a section `x` of `L(B)` with
  `z * x ∈ L(D)`, for `z` of the exact order `-D.coeff P` on the support of `B`, is algebraic
  over the constants.
* `TauCeti.dim_add_le_one_add_dim_add_of_finrank_ker_eq_one`: a map `L(B) → L(A + B) / L(A)` with
  one-dimensional kernel gives `ℓ(A) + ℓ(B) ≤ 1 + ℓ(A + B)`.
* `TauCeti.riemannRochSpace_le_of_sub_ofPoint_le`: a subspace containing `L(X - Q)`, for a
  rational place `Q`, and one section of `L(X)` with the exact pole order `X(Q)` contains `L(X)`.
* `TauCeti.exists_mem_riemannRochSpace_forall_ord_eq`: over a large enough field, a nonzero
  section of `L(D)` has the exact pole order `D(P)` at finitely many places `P` that are not base
  points.

Finite-dimensionality and the estimates leading to it are proved with no hypothesis on the
constant field; only the sharp `+ 1` needs `IsIntegrallyClosedIn k F`.  For a non-exact constant
field the bound genuinely degrades: over `ℝ ⊂ ℂ(x)` already `ℓ(0) = 2`.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Section I.4.
-/

public section

open scoped WithZero

namespace TauCeti

open AlgebraicGeometry

variable {k F : Type*} [Field k] [Field F] [Algebra k F]

/-- The **Riemann–Roch space** `L(D)` of a divisor `D` of `F / k` (Stichtenoth,
Definition 1.4.4): the `k`-subspace of functions whose poles are bounded by `D`, that is
`div f + D ≥ 0`.

The membership condition is stated multiplicatively as `v_P f ≤ exp (D P)`.  This is junk-free
at `f = 0`, where the valuation is `0` and the condition holds at every place, so no separate
`∪ {0}` clause is needed; the additive form is
`TauCeti.mem_riemannRochSpace_iff_neg_le_ord`. -/
noncomputable def riemannRochSpace (D : Divisor k F) : Submodule k F where
  carrier := {f : F | ∀ P : Place k F, P.valuation f ≤ WithZero.exp (D.coeff P)}
  add_mem' {a b} ha hb P := (P.valuation.map_add a b).trans (max_le (ha P) (hb P))
  zero_mem' P := by simp
  smul_mem' c f hf P := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    · rw [Algebra.smul_def, map_mul, P.isTrivialOn.eq_one c hc, one_mul]
      exact hf P

/-- `ℓ(D) = dim_k L(D)` (Stichtenoth, Definition 1.4.10).  Its finiteness, which guards the
junk value of `Module.finrank`, is `TauCeti.finiteDimensional_riemannRochSpace`. -/
noncomputable def Divisor.dim (D : Divisor k F) : ℕ :=
  Module.finrank k (riemannRochSpace D)

/-- `ℓ(D)` unfolded to the dimension of `L(D)`. -/
theorem Divisor.dim_def (D : Divisor k F) :
    Divisor.dim D = Module.finrank k (riemannRochSpace D) := (rfl)

/-- Membership in `L(D)`, unfolded: the poles of `f` are bounded by `D` at every place. -/
@[simp]
theorem mem_riemannRochSpace_iff {D : Divisor k F} {f : F} :
    f ∈ riemannRochSpace D ↔ ∀ P : Place k F, P.valuation f ≤ WithZero.exp (D.coeff P) :=
  (Iff.rfl)

/-- The additive form of membership in `L(D)`: away from the junk value `ord_P 0 = 0`, the
functions of `L(D)` are those with `ord_P f ≥ -D P` at every place. -/
theorem mem_riemannRochSpace_iff_neg_le_ord {D : Divisor k F} {f : F} (hf : f ≠ 0) :
    f ∈ riemannRochSpace D ↔ ∀ P : Place k F, -D.coeff P ≤ P.ord f := by
  rw [mem_riemannRochSpace_iff]
  refine forall_congr' fun P ↦ ?_
  rw [P.valuation_eq_exp_neg_ord hf, WithZero.exp_le_exp]
  omega

/-- **Roots of functions in a Riemann–Roch space.** If `f ^ n ∈ L(D)` and `D < n (E + 1)` at
every place, then `f ∈ L(E)`: the pole orders of `f` are those of `f ^ n` divided by `n`. For
instance `E = ⌊D / n⌋`. For `n = 0` the hypotheses are contradictory as soon as there is a place,
and otherwise `L(E)` is all of `F`. -/
theorem mem_riemannRochSpace_of_pow_mem {n : ℕ} {D E : Divisor k F}
    (hDE : ∀ P : Place k F, D.coeff P < n * (E.coeff P + 1)) {f : F}
    (hf : f ^ n ∈ riemannRochSpace D) : f ∈ riemannRochSpace E := by
  rcases eq_or_ne f 0 with rfl | h0
  · exact zero_mem _
  rw [mem_riemannRochSpace_iff_neg_le_ord h0]
  intro P
  -- `n · ord_P f = ord_P (f ^ n) ≥ -D(P) > -n (E(P) + 1)`.
  have hord := (mem_riemannRochSpace_iff_neg_le_ord (pow_ne_zero n h0)).mp hf P
  rw [P.ord_pow] at hord
  have := hDE P
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp at hord this
    omega
  nlinarith

/-- Membership in `L(nP)` for a single place `P`: a nonzero function lies in `L(nP)` exactly when
its order at `P` is at least `-n` and it is regular at every other place. -/
theorem mem_riemannRochSpace_zsmul_ofPoint_iff {P : Place k F} {n : ℤ} {f : F} (hf : f ≠ 0) :
    f ∈ riemannRochSpace (n • WeilDivisor.ofPoint P) ↔
      -n ≤ P.ord f ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord f := by
  rw [mem_riemannRochSpace_iff_neg_le_ord hf]
  constructor
  · refine fun h ↦ ⟨by simpa using h P, fun Q hQ ↦ ?_⟩
    simpa [WeilDivisor.coeff_ofPoint_of_ne hQ] using h Q
  · rintro ⟨hP, hQ⟩ Q
    rcases eq_or_ne Q P with rfl | hQP
    · simpa using hP
    · simpa [WeilDivisor.coeff_ofPoint_of_ne hQP] using hQ Q hQP

/-- Enlarging a divisor enlarges its Riemann–Roch space (Stichtenoth, Lemma 1.4.8, first
part). -/
theorem riemannRochSpace_mono {D E : Divisor k F} (h : D ≤ E) :
    riemannRochSpace D ≤ riemannRochSpace E := by
  intro f hf
  rw [mem_riemannRochSpace_iff] at hf ⊢
  exact fun P ↦ (hf P).trans (WithZero.exp_le_exp.mpr (WeilDivisor.coeff_le_coeff h P))

/-- The bundled form of `TauCeti.riemannRochSpace_mono`. -/
theorem riemannRochSpace_monotone :
    Monotone (riemannRochSpace : Divisor k F → Submodule k F) :=
  fun _ _ ↦ riemannRochSpace_mono

/-- Taking the minimum of two pole bounds intersects their Riemann–Roch spaces. -/
@[simp]
theorem riemannRochSpace_inf (D E : Divisor k F) :
    riemannRochSpace (D ⊓ E) = riemannRochSpace D ⊓ riemannRochSpace E := by
  ext f
  by_cases hf : f = 0
  · simp [hf]
  rw [Submodule.mem_inf, mem_riemannRochSpace_iff_neg_le_ord hf,
    mem_riemannRochSpace_iff_neg_le_ord hf, mem_riemannRochSpace_iff_neg_le_ord hf]
  simp only [WeilDivisor.coeff_inf, ← forall_and]
  exact forall_congr' fun P ↦ by omega

/-- If removing any single place of a finite set `T` leaves `L(D)` unchanged, then so does
removing all of `T` at once: `L(D - ∑_{P ∈ T} P) = L(D)`. -/
theorem riemannRochSpace_sub_ofFinset_eq {D : Divisor k F} {T : Finset (Place k F)}
    (hT : ∀ P ∈ T, riemannRochSpace (D - WeilDivisor.ofPoint P) = riemannRochSpace D) :
    riemannRochSpace (D - WeilDivisor.ofFinset T) = riemannRochSpace D := by
  classical
  refine le_antisymm (riemannRochSpace_mono (sub_le_self _ (WeilDivisor.ofFinset_nonneg T)))
    fun f hf ↦ ?_
  refine mem_riemannRochSpace_iff.mpr fun Q ↦ ?_
  by_cases hQ : Q ∈ T
  · rw [← hT Q hQ, mem_riemannRochSpace_iff] at hf
    simpa [hQ] using hf Q
  · simpa [hQ] using mem_riemannRochSpace_iff.mp hf Q

/-- The constant function `1` belongs to `L(D)` exactly when `D` is effective.

Not a `simp` lemma: `TauCeti.mem_riemannRochSpace_iff` already rewrites the left-hand side
place by place, so this statement is not in `simp`-normal form. -/
theorem one_mem_riemannRochSpace_iff {D : Divisor k F} :
    (1 : F) ∈ riemannRochSpace D ↔ 0 ≤ D := by
  rw [mem_riemannRochSpace_iff, WeilDivisor.le_iff]
  simp only [map_one, WeilDivisor.coeff_zero, WithZero.one_le_exp_iff]

/-- The product of a section of `L(A)` and a section of `L(B)` is a section of `L(A + B)`.
The pole orders of a product add, as do the coefficients of its bounding divisors. -/
theorem mul_mem_riemannRochSpace_add {A B : Divisor k F} {f g : F}
    (hf : f ∈ riemannRochSpace A) (hg : g ∈ riemannRochSpace B) :
    f * g ∈ riemannRochSpace (A + B) := by
  rcases eq_or_ne f 0 with rfl | hf0
  · simp
  rcases eq_or_ne g 0 with rfl | hg0
  · simp
  rw [mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hf0 hg0)]
  intro P
  rw [P.ord_mul hf0 hg0, WeilDivisor.coeff_add]
  have hfP := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
  have hgP := (mem_riemannRochSpace_iff_neg_le_ord hg0).mp hg P
  omega

/-- Multiplication by a section `z` of `L(D)` is a `k`-linear map `L(B) → L(E)` whenever
`D + B ≤ E`. -/
theorem exists_linearMap_mul_riemannRochSpace {B D E : Divisor k F} (hDBE : D + B ≤ E)
    {z : F} (hz : z ∈ riemannRochSpace D) :
    ∃ f : riemannRochSpace B →ₗ[k] riemannRochSpace E, ∀ x, (f x : F) = z * x :=
  ⟨((LinearMap.mulLeft k z).domRestrict (riemannRochSpace B)).codRestrict (riemannRochSpace E)
    fun x ↦ riemannRochSpace_mono hDBE (mul_mem_riemannRochSpace_add hz x.property), fun _ ↦ rfl⟩

/-- The `n`-th power of a section of `L(A)` is a section of `L(n A)`. -/
theorem pow_mem_riemannRochSpace_zsmul {A : Divisor k F} {f : F} (hf : f ∈ riemannRochSpace A)
    (n : ℕ) : f ^ n ∈ riemannRochSpace ((n : ℤ) • A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Nat.cast_succ, add_smul, one_smul]
    exact mul_mem_riemannRochSpace_add ih hf

/-- Products of sections of `L(A)` and `L(B)` span a subspace of `L(A + B)`. -/
theorem riemannRochSpace_mul_le_riemannRochSpace_add (A B : Divisor k F) :
    riemannRochSpace A * riemannRochSpace B ≤ riemannRochSpace (A + B) :=
  Submodule.mul_le.mpr fun _ hf _ hg ↦ mul_mem_riemannRochSpace_add hf hg

/-- Products of `n` sections of `L(A)` span a subspace of `L(n A)`. -/
theorem riemannRochSpace_pow_le_riemannRochSpace_nsmul (A : Divisor k F) (n : ℕ) :
    riemannRochSpace A ^ n ≤ riemannRochSpace (n • A) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, succ_nsmul]
    exact (mul_le_mul_left ih _).trans (riemannRochSpace_mul_le_riemannRochSpace_add _ _)

namespace Divisor

/-- A section of `L(D)` outside `L(D-P)` has order exactly `-D(P)` at `P`. -/
theorem ord_eq_neg_coeff_of_not_mem_sub_ofPoint {D : Divisor k F}
    {P : Place k F} {z : F} (hz : z ∈ riemannRochSpace D)
    (hzsub : z ∉ riemannRochSpace (D - WeilDivisor.ofPoint P)) :
    P.ord z = -D.coeff P := by
  have hz0 : z ≠ 0 := by
    rintro rfl
    exact hzsub (Submodule.zero_mem _)
  have hlower := (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz P
  have hnot : ¬-(D - WeilDivisor.ofPoint P).coeff P ≤ P.ord z := by
    intro hP
    apply hzsub
    rw [mem_riemannRochSpace_iff_neg_le_ord hz0]
    intro Q
    rcases eq_or_ne Q P with rfl | hQP
    · exact hP
    · simpa [hQP] using (mem_riemannRochSpace_iff_neg_le_ord hz0).mp hz Q
  simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at hnot
  omega

end Divisor

/-! ### The two ends of the divisor order -/

/-- **Stichtenoth, Lemma 1.4.7(a)**, without a hypothesis on the constant field: the functions
with no poles at all are exactly the constants `algebraicClosure k F`. -/
theorem mem_riemannRochSpace_zero_iff (hF : IsFunctionField k F) {f : F} :
    f ∈ riemannRochSpace (0 : Divisor k F) ↔ f ∈ algebraicClosure k F := by
  rw [mem_riemannRochSpace_iff, Place.mem_algebraicClosure_iff_forall_mem_integers hF]
  simp [Place.mem_integers_iff]

/-- **Stichtenoth, Lemma 1.4.7(a)**, as an equality of `k`-subspaces of `F`:
`L(0) = algebraicClosure k F`. -/
theorem riemannRochSpace_zero (hF : IsFunctionField k F) :
    riemannRochSpace (0 : Divisor k F) =
      Subalgebra.toSubmodule (algebraicClosure k F).toSubalgebra := by
  ext f
  rw [Subalgebra.mem_toSubmodule, IntermediateField.mem_toSubalgebra]
  exact mem_riemannRochSpace_zero_iff hF

/-- **Stichtenoth, Lemma 1.4.7(a)**: over an exact constant field, `L(0) = k`. -/
theorem riemannRochSpace_zero_of_isIntegrallyClosedIn (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) :
    riemannRochSpace (0 : Divisor k F) = LinearMap.range (Algebra.linearMap k F) := by
  rw [riemannRochSpace_zero hF, algebraicClosure_eq_bot_iff_isIntegrallyClosedIn.mpr hex]
  ext f
  simp [Algebra.mem_bot, eq_comm]

/-- **Stichtenoth, Lemma 1.4.7(b)**: a divisor that is negative — everywhere at most zero, and
somewhere strictly negative — has no functions at all.  A nonzero `f ∈ L(D)` would have no pole,
hence be a constant, hence have `div f = 0`, contradicting `D < 0`. -/
theorem riemannRochSpace_eq_bot_of_lt_zero (hF : IsFunctionField k F) {D : Divisor k F}
    (hD : D < 0) : riemannRochSpace D = ⊥ := by
  refine (Submodule.eq_bot_iff _).mpr fun f hf ↦ ?_
  by_contra hf0
  have hmem : f ∈ algebraicClosure k F :=
    (mem_riemannRochSpace_zero_iff hF).mp (riemannRochSpace_mono hD.le hf)
  have hzero : ∀ P : Place k F, P.ord f = 0 := fun P ↦
    P.ord_eq_zero_of_isAlgebraic (mem_algebraicClosure_iff.mp hmem)
  refine hD.ne (le_antisymm hD.le (WeilDivisor.le_iff.mpr fun P ↦ ?_))
  have h1 := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hf P
  rw [hzero P] at h1
  exact neg_nonpos.mp h1

/-! ### The one-place estimate -/

section OnePlace

variable {D : Divisor k F} {P : Place k F} {t : F}

/-- `L(D)` bounds the pole at any single place: it sits inside the step `𝔪_P^(-D P)` of the
order filtration at `P`. -/
private lemma riemannRochSpace_le_filtration (D : Divisor k F) (P : Place k F) :
    riemannRochSpace D ≤ P.filtration (-D.coeff P) := fun f hf ↦ by
  rw [Place.mem_filtration_iff, neg_neg]
  exact mem_riemannRochSpace_iff.mp hf P

/-- The special case of `TauCeti.riemannRochSpace_le_filtration` used to build
`TauCeti.residueEval`, with the coefficient of `D + P` at `P` computed. -/
private lemma riemannRochSpace_add_ofPoint_le_filtration (D : Divisor k F) (P : Place k F) :
    riemannRochSpace (D + WeilDivisor.ofPoint P) ≤ P.filtration (-(D.coeff P + 1)) := by
  have h := riemannRochSpace_le_filtration (D + WeilDivisor.ofPoint P) P
  rwa [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_self] at h

/-- Inside `L(D + P)`, belonging to `L(D)` is a condition at `P` alone: away from `P` the two
divisors agree, so only the pole order at `P` can differ. -/
private lemma mem_riemannRochSpace_iff_mem_filtration {x : F}
    (hx : x ∈ riemannRochSpace (D + WeilDivisor.ofPoint P)) :
    x ∈ riemannRochSpace D ↔ x ∈ P.filtration (-D.coeff P) := by
  refine ⟨fun h ↦ riemannRochSpace_le_filtration D P h, fun h ↦ ?_⟩
  rw [Place.mem_filtration_iff, neg_neg] at h
  rw [mem_riemannRochSpace_iff]
  intro Q
  rcases eq_or_ne Q P with rfl | hQ
  · exact h
  · have hQ' := mem_riemannRochSpace_iff.mp hx Q
    rwa [WeilDivisor.coeff_add, WeilDivisor.coeff_ofPoint_of_ne hQ, add_zero] at hQ'

/-- The evaluation map of Stichtenoth's proof of Lemma 1.4.8: for `t` of order `D P + 1` at `P`,
the map `x ↦ (t · x)(P)` sends `L(D + P)` to the residue field of `P`, and its kernel is `L(D)`.
It is the local map `TauCeti.Place.filtrationResidue` restricted along
`L(D + P) ≤ 𝔪_P^(-(D P + 1))`. -/
private noncomputable def residueEval (D : Divisor k F) (P : Place k F) {t : F}
    (ht : P.ord t = D.coeff P + 1) :
    riemannRochSpace (D + WeilDivisor.ofPoint P) →ₗ[k] P.ResidueField :=
  (Place.filtrationResidue (a := -(D.coeff P + 1)) (by rw [neg_neg]; exact ht)).comp
    (Submodule.inclusion (riemannRochSpace_add_ofPoint_le_filtration D P))

/-- The kernel of `TauCeti.residueEval` is `L(D)`, sitting inside `L(D + P)` as the comap of the
inclusion `TauCeti.riemannRochSpace_mono`.  This is the structural heart of Stichtenoth's proof of
Lemma 1.4.8, and here it is `TauCeti.Place.ker_filtrationResidue` read inside `L(D + P)`. -/
private lemma ker_residueEval (ht : P.ord t = D.coeff P + 1) (ht0 : t ≠ 0) :
    LinearMap.ker (residueEval D P ht) =
      Submodule.comap (riemannRochSpace (D + WeilDivisor.ofPoint P)).subtype
        (riemannRochSpace D) := by
  have hidx : -(D.coeff P + 1) + 1 = -D.coeff P := by ring
  ext x
  rw [LinearMap.mem_ker, residueEval, LinearMap.comp_apply,
    Place.filtrationResidue_eq_zero_iff _ ht0, Submodule.coe_inclusion, hidx,
    Submodule.mem_comap, Submodule.subtype_apply, mem_riemannRochSpace_iff_mem_filtration
        x.property]

/-- Stichtenoth's proof of Lemma 1.4.8 in its one-place form, carrying both conclusions the two
public statements below project out of: `L(D + P)` stays finite-dimensional, and its dimension
exceeds that of `L(D)` by at most `deg P`.  The evaluation map `x ↦ (t · x)(P)` embeds the
quotient `L(D + P) / L(D)` in the residue field of `P`, for `t` of order `D P + 1` there. -/
private lemma finiteDimensional_and_finrank_add_ofPoint_le (hF : IsFunctionField k F)
    (D : Divisor k F) (P : Place k F) (h : FiniteDimensional k (riemannRochSpace D)) :
    FiniteDimensional k (riemannRochSpace (D + WeilDivisor.ofPoint P)) ∧
      Module.finrank k (riemannRochSpace (D + WeilDivisor.ofPoint P)) ≤
        Module.finrank k (riemannRochSpace D) + P.degree := by
  have : FiniteDimensional k P.ResidueField := Place.finiteDimensional_residueField P hF
  obtain ⟨t, ht0, ht⟩ := P.exists_ne_zero_ord_eq (D.coeff P + 1)
  have hle : riemannRochSpace D ≤ riemannRochSpace (D + WeilDivisor.ofPoint P) :=
    riemannRochSpace_mono (WeilDivisor.le_add_ofPoint D P)
  have hkerfin : FiniteDimensional k (LinearMap.ker (residueEval D P ht)) := by
    rw [ker_residueEval ht ht0]
    exact Module.Finite.equiv (Submodule.comapSubtypeEquivOfLe hle).symm
  have hkerrank : Module.finrank k (LinearMap.ker (residueEval D P ht)) =
      Module.finrank k (riemannRochSpace D) := by
    rw [ker_residueEval ht ht0]
    exact (Submodule.comapSubtypeEquivOfLe hle).finrank_eq
  have hquotfin : FiniteDimensional k
      (riemannRochSpace (D + WeilDivisor.ofPoint P) ⧸ LinearMap.ker (residueEval D P ht)) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (residueEval D P ht)).symm
  have hfin : FiniteDimensional k (riemannRochSpace (D + WeilDivisor.ofPoint P)) :=
    Module.Finite.of_submodule_quotient (LinearMap.ker (residueEval D P ht))
  refine ⟨hfin, ?_⟩
  have hquot := Submodule.finrank_quotient_add_finrank (LinearMap.ker (residueEval D P ht))
  have hrange : Module.finrank k
      (riemannRochSpace (D + WeilDivisor.ofPoint P) ⧸ LinearMap.ker (residueEval D P ht)) ≤
        P.degree := by
    rw [(LinearMap.quotKerEquivRange (residueEval D P ht)).finrank_eq, Place.degree_eq_finrank]
    exact Submodule.finrank_le _
  omega

/-- Adding one place to a divisor keeps its Riemann–Roch space finite-dimensional. -/
theorem finiteDimensional_riemannRochSpace_add_ofPoint (hF : IsFunctionField k F)
    (D : Divisor k F) (P : Place k F) (h : FiniteDimensional k (riemannRochSpace D)) :
    FiniteDimensional k (riemannRochSpace (D + WeilDivisor.ofPoint P)) :=
  (finiteDimensional_and_finrank_add_ofPoint_le hF D P h).1

/-- **Stichtenoth, Lemma 1.4.8**, in its one-place form: passing from `D` to `D + P` raises the
dimension of the Riemann–Roch space by at most `deg P`.  The proof embeds the quotient
`L(D + P) / L(D)` in the residue field of `P` by evaluating `t · f` at `P`, for `t` a function
of order `D P + 1` there. -/
theorem finrank_riemannRochSpace_add_ofPoint_le (hF : IsFunctionField k F) (D : Divisor k F)
    (P : Place k F) (h : FiniteDimensional k (riemannRochSpace D)) :
    Module.finrank k (riemannRochSpace (D + WeilDivisor.ofPoint P)) ≤
      Module.finrank k (riemannRochSpace D) + P.degree :=
  (finiteDimensional_and_finrank_add_ofPoint_le hF D P h).2

end OnePlace

/-! ### Finite-dimensionality -/

/-- `ℓ(0) = [algebraicClosure k F : k]`: the functions without poles are the constants. -/
theorem Divisor.dim_zero (hF : IsFunctionField k F) :
    Divisor.dim (0 : Divisor k F) = Module.finrank k (algebraicClosure k F) := by
  rw [Divisor.dim_def, riemannRochSpace_zero hF, Subalgebra.finrank_toSubmodule]
  rfl

/-- If `k'` is the exact field of constants of a function field `F / k`, then `ℓ(0)` is the
degree of `k' / k`. -/
theorem Divisor.dim_zero_eq_finrank_of_isIntegrallyClosedIn {k' : Type*} [Field k']
    [Algebra k k'] [Algebra k' F] [IsScalarTower k k' F]
    (hF : IsFunctionField k F) (hF' : IsFunctionField k' F)
    (hex : IsIntegrallyClosedIn k' F) :
    Divisor.dim (0 : Divisor k F) = Module.finrank k k' := by
  rw [Divisor.dim_zero hF, hF.algebraicClosure_eq_restrictScalars_bot hF' hex]
  -- Restricting scalars preserves the underlying `k`-module of the bottom field.
  calc
    Module.finrank k ((⊥ : IntermediateField k' F).restrictScalars k) =
        Module.finrank k (⊥ : IntermediateField k' F) := by rfl
    _ = Module.finrank k k' :=
      ((IntermediateField.botEquiv k' F).toLinearEquiv.restrictScalars k).finrank_eq

/-- `L(0) = algebraicClosure k F` is finite-dimensional: the constants form a finite extension of
`k` (Stichtenoth, Corollary 1.1.16). -/
theorem finiteDimensional_riemannRochSpace_zero (hF : IsFunctionField k F) :
    FiniteDimensional k (riemannRochSpace (0 : Divisor k F)) := by
  have := hF.finiteDimensional_algebraicClosure
  rw [riemannRochSpace_zero hF]
  exact inferInstanceAs (FiniteDimensional k (algebraicClosure k F))

/-- The engine of Stichtenoth's Lemma 1.4.8 and Proposition 1.4.9: an induction that walks from
`D` up to `E` one place at a time, the number of steps being controlled by the difference of the
degrees because every place has degree at least one. -/
private lemma finiteDimensional_and_finrank_le_of_le (hF : IsFunctionField k F) :
    ∀ (m : ℕ) (D E : Divisor k F), D ≤ E → (Divisor.degree E - Divisor.degree D).toNat ≤ m →
      FiniteDimensional k (riemannRochSpace D) →
        FiniteDimensional k (riemannRochSpace E) ∧
          (Module.finrank k (riemannRochSpace E) : ℤ) ≤
            Module.finrank k (riemannRochSpace D) +
              (Divisor.degree E - Divisor.degree D) := by
  intro m
  induction m with
  | zero =>
    intro D E hDE hm hfin
    have hd : Divisor.degree D ≤ Divisor.degree E := Divisor.degree_le_of_le hDE
    have hDE' : D = E := Divisor.eq_of_le_of_degree_eq hF hDE (by omega)
    subst hDE'
    exact ⟨hfin, by omega⟩
  | succ m ih =>
    intro D E hDE hm hfin
    have hd : Divisor.degree D ≤ Divisor.degree E := Divisor.degree_le_of_le hDE
    rcases eq_or_ne D E with rfl | hne
    · exact ⟨hfin, by omega⟩
    obtain ⟨P, hP⟩ : ∃ P : Place k F, D.coeff P < E.coeff P := by
      by_contra hcon
      simp only [not_exists, not_lt] at hcon
      exact hne (WeilDivisor.ext fun P ↦ le_antisymm (WeilDivisor.coeff_le_coeff hDE P) (hcon P))
    have hPdeg : 1 ≤ (P.degree : ℤ) := by
      exact_mod_cast P.one_le_degree_of_isFunctionField hF
    have hstep : D + WeilDivisor.ofPoint P ≤ E := WeilDivisor.add_ofPoint_le_of_coeff_lt hDE hP
    have hdeg : Divisor.degree (D + WeilDivisor.ofPoint P) =
        Divisor.degree D + (P.degree : ℤ) := by
      rw [Divisor.degree_add, Divisor.degree_ofPoint]
    have hfin' := finiteDimensional_riemannRochSpace_add_ofPoint hF D P hfin
    have hrank := finrank_riemannRochSpace_add_ofPoint_le hF D P hfin
    obtain ⟨hfinE, hleE⟩ := ih (D + WeilDivisor.ofPoint P) E hstep (by omega) hfin'
    exact ⟨hfinE, by omega⟩

/-- **Stichtenoth, Proposition 1.4.9**: the Riemann–Roch space of any divisor is
finite-dimensional over the constants.  No hypothesis on the constant field is needed here: the
constants `algebraicClosure k F` form a finite extension of `k` and
`L(0) = algebraicClosure k F`, and the estimate walking up from `0` to `D⁺` is hypothesis-free. -/
theorem finiteDimensional_riemannRochSpace (hF : IsFunctionField k F) (D : Divisor k F) :
    FiniteDimensional k (riemannRochSpace D) := by
  have := (finiteDimensional_and_finrank_le_of_le hF
    (Divisor.degree D⁺ - Divisor.degree (0 : Divisor k F)).toNat 0 D⁺
    (posPart_nonneg D) le_rfl
    (finiteDimensional_riemannRochSpace_zero hF)).1
  exact Submodule.finiteDimensional_of_le (riemannRochSpace_mono (le_posPart D))

/-- **Functions of pairwise distinct orders span a Riemann–Roch space of matching dimension**: if
`ℓ(D)` nonzero functions in `L(D)` have pairwise distinct orders at some place `P`, every element
of `L(D)` is a `k`-linear combination of them. -/
theorem exists_sum_smul_eq_of_mem_riemannRochSpace (hF : IsFunctionField k F) {D : Divisor k F}
    {P : Place k F} {ι : Type*} [Fintype ι] {v : ι → F} (hv0 : ∀ i, v i ≠ 0)
    (hinj : Function.Injective fun i ↦ P.ord (v i)) (hmem : ∀ i, v i ∈ riemannRochSpace D)
    (hdim : Divisor.dim D = Fintype.card ι) {z : F} (hz : z ∈ riemannRochSpace D) :
    ∃ c : ι → k, ∑ i, c i • v i = z := by
  have := finiteDimensional_riemannRochSpace hF D
  -- The family is linearly independent in `L(D)`, of length `ℓ(D)`, hence a spanning family.
  let v' : ι → riemannRochSpace D := fun i ↦ ⟨v i, hmem i⟩
  have hli : LinearIndependent k v' :=
    .of_comp (riemannRochSpace D).subtype (P.linearIndependent_of_injective_ord hv0 hinj)
  have hspan := hli.span_eq_top_of_card_eq_finrank' (by rw [← Divisor.dim_def, hdim])
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun k).mp
    (hspan ▸ Submodule.mem_top : (⟨z, hz⟩ : riemannRochSpace D) ∈ Submodule.span k (Set.range v'))
  exact ⟨c, by simpa [v'] using congrArg Subtype.val hc⟩

/-- **A Riemann–Roch space has `q ^ ℓ(D)` elements**, where `q` is the number of elements of the
constant field `k`. -/
theorem natCard_riemannRochSpace (hF : IsFunctionField k F) (D : Divisor k F) :
    Nat.card (riemannRochSpace D) = Nat.card k ^ Divisor.dim D :=
  have := finiteDimensional_riemannRochSpace hF D
  Divisor.dim_def D ▸ Module.natCard_eq_pow_finrank

/-- The Riemann–Roch dimension is zero exactly when the Riemann–Roch space is zero. -/
theorem Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot (hF : IsFunctionField k F)
    (D : Divisor k F) : Divisor.dim D = 0 ↔ riemannRochSpace D = ⊥ := by
  let _ := finiteDimensional_riemannRochSpace hF D
  rw [Divisor.dim_def, Submodule.finrank_eq_zero]

/-- The Riemann–Roch dimension is positive exactly when the Riemann–Roch space is nonzero. -/
theorem Divisor.one_le_dim_iff_riemannRochSpace_ne_bot (hF : IsFunctionField k F)
    (D : Divisor k F) : 1 ≤ Divisor.dim D ↔ riemannRochSpace D ≠ ⊥ := by
  let _ := finiteDimensional_riemannRochSpace hF D
  rw [Divisor.dim_def, Submodule.one_le_finrank_iff]

/-- `ℓ` is monotone in the divisor (Stichtenoth, Lemma 1.4.8, first part). -/
theorem Divisor.dim_mono (hF : IsFunctionField k F) {D E : Divisor k F} (h : D ≤ E) :
    Divisor.dim D ≤ Divisor.dim E := by
  have := finiteDimensional_riemannRochSpace hF E
  exact Submodule.finrank_mono (riemannRochSpace_mono h)

/-- `ℓ` strictly increases along a strict inclusion of Riemann–Roch spaces. -/
theorem Divisor.dim_lt_dim_of_riemannRochSpace_lt (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : riemannRochSpace D < riemannRochSpace E) : Divisor.dim D < Divisor.dim E := by
  have := finiteDimensional_riemannRochSpace hF E
  rw [Divisor.dim_def, Divisor.dim_def]
  exact Submodule.finrank_lt_finrank_of_lt h

/-- For nested Riemann–Roch spaces, a strict increase of `ℓ` forces a strict inclusion. -/
theorem Divisor.riemannRochSpace_lt_of_dim_lt {D E : Divisor k F}
    (h : riemannRochSpace D ≤ riemannRochSpace E) (hlt : Divisor.dim D < Divisor.dim E) :
    riemannRochSpace D < riemannRochSpace E :=
  h.lt_of_ne fun heq ↦ hlt.ne (by rw [Divisor.dim_def, Divisor.dim_def, heq])

/-- For nested Riemann–Roch spaces, `ℓ` drops strictly exactly when the inclusion is strict. -/
theorem Divisor.dim_lt_dim_iff_riemannRochSpace_lt (hF : IsFunctionField k F)
    {D E : Divisor k F} (h : riemannRochSpace D ≤ riemannRochSpace E) :
    Divisor.dim D < Divisor.dim E ↔ riemannRochSpace D < riemannRochSpace E :=
  ⟨Divisor.riemannRochSpace_lt_of_dim_lt h, Divisor.dim_lt_dim_of_riemannRochSpace_lt hF⟩

/-- If adding each place `P` of a finite set `T` to the divisor `D` raises `ℓ`, then adding all
of `T` raises `ℓ` by at least the number of places: `ℓ(D) + #T ≤ ℓ(D + ∑_{P ∈ T} P)`. -/
theorem Divisor.dim_add_card_le_dim_add_ofFinset (hF : IsFunctionField k F) {D : Divisor k F}
    {T : Finset (Place k F)}
    (hT : ∀ P ∈ T, Divisor.dim D < Divisor.dim (D + WeilDivisor.ofPoint P)) :
    Divisor.dim D + T.card ≤ Divisor.dim (D + WeilDivisor.ofFinset T) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert P T hPT ih =>
    have ih := ih fun Q hQ ↦ hT Q (Finset.mem_insert_of_mem hQ)
    -- a section `f ∈ L(D + P)` outside `L(D)`, with a pole of order `D(P) + 1` at `P`
    obtain ⟨f, hf, hfD⟩ := exists_mem_notMem_of_lt (Divisor.riemannRochSpace_lt_of_dim_lt
      (riemannRochSpace_mono (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg P)))
      (hT P (Finset.mem_insert_self P T)))
    have hord : P.ord f = -(D + WeilDivisor.ofPoint P).coeff P :=
      Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hf (by rwa [add_sub_cancel_right])
    have hf0 : f ≠ 0 := by
      rintro rfl
      exact hfD (Submodule.zero_mem _)
    -- it lies in `L(D + P + ∑_{T} P')` but not in `L(D + ∑_{T} P')`
    have hlt : riemannRochSpace (D + WeilDivisor.ofFinset T) <
        riemannRochSpace (D + WeilDivisor.ofFinset (insert P T)) := by
      rw [WeilDivisor.ofFinset_insert hPT]
      refine lt_iff_le_and_exists_mem_notMem.mpr ⟨riemannRochSpace_mono ?_, f, ?_, fun hfT ↦ ?_⟩
      · rw [← add_assoc]
        exact add_le_add_left (le_add_of_nonneg_right (WeilDivisor.ofPoint_nonneg P)) _
      · refine riemannRochSpace_mono ?_ hf
        rw [← add_assoc]
        exact le_add_of_nonneg_right (WeilDivisor.ofFinset_nonneg T)
      · have h := (mem_riemannRochSpace_iff_neg_le_ord hf0).mp hfT P
        simp only [WeilDivisor.coeff_add, WeilDivisor.coeff_ofFinset, hPT, ite_false,
          WeilDivisor.coeff_ofPoint_self] at h hord
        omega
    have := Divisor.dim_lt_dim_of_riemannRochSpace_lt hF hlt
    rw [Finset.card_insert_of_notMem hPT]
    omega

/-- **Stichtenoth, Lemma 1.4.8**: enlarging a divisor raises `ℓ` by at most the increase in
degree.  Stichtenoth states this as `dim (L(E)/L(D)) ≤ deg E - deg D`; the two forms agree
because `L(D)` is finite-dimensional. -/
theorem Divisor.dim_le_dim_add_degree_sub (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : D ≤ E) :
    (Divisor.dim E : ℤ) ≤ Divisor.dim D + (Divisor.degree E - Divisor.degree D) :=
  (finiteDimensional_and_finrank_le_of_le hF (Divisor.degree E - Divisor.degree D).toNat D E h
    le_rfl (finiteDimensional_riemannRochSpace hF D)).2

/-- **Stichtenoth, Lemma 1.4.8** in the quotient form Stichtenoth states it in: for `D ≤ E` the
quotient `L(E) / L(D)` has dimension at most `deg E - deg D`.  Inside `L(E)` the subspace `L(D)`
is the trace `Submodule.submoduleOf` of the inclusion `TauCeti.riemannRochSpace_mono`; the
arithmetic form of the same bound is `TauCeti.Divisor.dim_le_dim_add_degree_sub`. -/
theorem finrank_quotient_riemannRochSpace_le_degree_sub (hF : IsFunctionField k F)
    {D E : Divisor k F} (h : D ≤ E) :
    (Module.finrank k (riemannRochSpace E ⧸
        (riemannRochSpace D).submoduleOf (riemannRochSpace E)) : ℤ) ≤
      Divisor.degree E - Divisor.degree D := by
  have := finiteDimensional_riemannRochSpace hF E
  have hsub : Module.finrank k
      ((riemannRochSpace D).submoduleOf (riemannRochSpace E)) = Divisor.dim D :=
    (Submodule.submoduleOfEquivOfLe (riemannRochSpace_mono h)).finrank_eq.trans
      (Divisor.dim_def D).symm
  have hquot := Submodule.finrank_quotient_add_finrank
    ((riemannRochSpace D).submoduleOf (riemannRochSpace E))
  have hE : Module.finrank k (riemannRochSpace E) = Divisor.dim E := (Divisor.dim_def E).symm
  have hle := Divisor.dim_le_dim_add_degree_sub hF h
  omega

/-- **Lemma 1.4.8 as an exact count of ranks**: for `D ≤ E` the rank of the quotient
`L(E) / L(D)` is `ℓ(E) - ℓ(D)`, stated without subtraction as

`rank (L(E)/L(D)) + ℓ(D) = ℓ(E)`.

This is the `Module.rank`-valued companion of
`TauCeti.finrank_quotient_riemannRochSpace_le_degree_sub`, for use where the ambient module is
not yet known to be finite-dimensional. -/
theorem rank_quotient_riemannRochSpace_add_dim (hF : IsFunctionField k F) {D E : Divisor k F}
    (h : D ≤ E) :
    Module.rank k (riemannRochSpace E ⧸ (riemannRochSpace D).submoduleOf (riemannRochSpace E)) +
        (Divisor.dim D : Cardinal) = (Divisor.dim E : Cardinal) := by
  have hfinE := finiteDimensional_riemannRochSpace hF E
  have hfinD := finiteDimensional_riemannRochSpace hF D
  have hsub : Module.rank k ((riemannRochSpace D).submoduleOf (riemannRochSpace E)) =
      (Divisor.dim D : Cardinal) := by
    rw [(Submodule.submoduleOfEquivOfLe (riemannRochSpace_mono h)).rank_eq, Divisor.dim_def,
      Module.finrank_eq_rank]
  have hdimE : (Divisor.dim E : Cardinal) = Module.rank k (riemannRochSpace E) := by
    rw [Divisor.dim_def, Module.finrank_eq_rank]
  have hquot := Submodule.rank_quotient_add_rank
    ((riemannRochSpace D).submoduleOf (riemannRochSpace E))
  rw [hsub] at hquot
  rw [hdimE]
  exact hquot

/-- **Stichtenoth, Proposition 1.4.9**, with the bound for a general constant field:
`ℓ(D) ≤ deg D⁺ + [algebraicClosure k F : k]`. -/
theorem Divisor.dim_le_degree_posPart_add_finrank (hF : IsFunctionField k F) (D : Divisor k F) :
    (Divisor.dim D : ℤ) ≤
      Divisor.degree D⁺ + Module.finrank k (algebraicClosure k F) := by
  have hmono : Divisor.dim D ≤ Divisor.dim D⁺ := Divisor.dim_mono hF (le_posPart D)
  have h := Divisor.dim_le_dim_add_degree_sub hF (posPart_nonneg D)
  rw [Divisor.dim_zero hF, Divisor.degree_zero] at h
  omega

/-- **Stichtenoth, Proposition 1.4.9**: over an exact constant field the Riemann–Roch space of
`D` has dimension at most `deg D⁺ + 1`.  In particular `ℓ(D) ≤ deg D + 1` for effective `D`. -/
theorem Divisor.dim_le_degree_posPart_add_one (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (D : Divisor k F) :
    (Divisor.dim D : ℤ) ≤ Divisor.degree D⁺ + 1 := by
  have h := Divisor.dim_le_degree_posPart_add_finrank hF D
  rwa [isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex] at h

/-- Over an exact constant field `ℓ(0) = 1`: the only functions without poles are the
constants. -/
theorem Divisor.dim_zero_of_isIntegrallyClosedIn (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) : Divisor.dim (0 : Divisor k F) = 1 := by
  rw [Divisor.dim_zero hF]
  exact isIntegrallyClosedIn_iff_finrank_algebraicClosure_eq_one.mp hex

/-- Over an exact constant field, a Riemann–Roch space of dimension at least two contains a
transcendental function: the algebraic functions are the constants, which lie in `L(0)`, of
dimension one. -/
theorem Divisor.exists_mem_riemannRochSpace_transcendental (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {D : Divisor k F} (hD : 2 ≤ Divisor.dim D) :
    ∃ x ∈ riemannRochSpace D, Transcendental k x := by
  by_contra! h
  have hle : riemannRochSpace D ≤ riemannRochSpace 0 := fun x hx ↦
    (mem_riemannRochSpace_zero_iff hF).mpr (mem_algebraicClosure_iff.mpr (h x hx))
  have := finiteDimensional_riemannRochSpace hF (0 : Divisor k F)
  have := Submodule.finrank_mono hle
  rw [← Divisor.dim_def, ← Divisor.dim_def,
    Divisor.dim_zero_of_isIntegrallyClosedIn hF hex] at this
  omega

/-- `ℓ(D) = 0` for a negative divisor (Stichtenoth, Lemma 1.4.7(b)). -/
theorem Divisor.dim_eq_zero_of_lt_zero (hF : IsFunctionField k F) {D : Divisor k F} (hD : D < 0) :
    Divisor.dim D = 0 := by
  exact (Divisor.dim_eq_zero_iff_riemannRochSpace_eq_bot hF D).mpr
    (riemannRochSpace_eq_bot_of_lt_zero hF hD)

/-- A section `x` of `L(B)` such that `z * x ∈ L(D)`, where `z` has the exact order `-D.coeff P` at
every place `P` in the support of `B`, is algebraic over the constants. -/
theorem mem_algebraicClosure_of_mul_mem_riemannRochSpace (hF : IsFunctionField k F)
    {B D : Divisor k F} {z x : F}
    (hz0 : z ≠ 0) (hzord : ∀ P ∈ B.support, P.ord z = -D.coeff P)
    (hxB : x ∈ riemannRochSpace B) (hxz : z * x ∈ riemannRochSpace D) :
    x ∈ algebraicClosure k F := by
  apply (Place.mem_algebraicClosure_iff_forall_mem_integers hF).mpr
  intro P
  rw [P.mem_integers_iff_ord_nonneg]
  rcases eq_or_ne x 0 with hx0 | hx0
  · simp [hx0]
  by_cases hPB : P ∈ B.support
  · have hbound := (mem_riemannRochSpace_iff_neg_le_ord (mul_ne_zero hz0 hx0)).mp
      hxz P
    rw [P.ord_mul hz0 hx0, hzord P hPB] at hbound
    omega
  · have hxbound := (mem_riemannRochSpace_iff_neg_le_ord hx0).mp hxB P
    have hcoeff : B.coeff P = 0 := by
      simpa only [WeilDivisor.mem_support_iff, not_not] using hPB
    rw [hcoeff] at hxbound
    omega

/-- Rank-nullity for a map `L(B) → L(A + B) / L(A)` with one-dimensional kernel gives the
dimension inequality. -/
theorem dim_add_le_one_add_dim_add_of_finrank_ker_eq_one (hF : IsFunctionField k F)
    {A B : Divisor k F} (hB : 0 ≤ B)
    (T : riemannRochSpace B →ₗ[k]
      (riemannRochSpace (A + B) ⧸ (riemannRochSpace A).submoduleOf (riemannRochSpace (A + B))))
    (hker : Module.finrank k T.ker = 1) :
    Divisor.dim A + Divisor.dim B ≤ 1 + Divisor.dim (A + B) := by
  let _ := finiteDimensional_riemannRochSpace hF B
  let _ := finiteDimensional_riemannRochSpace hF (A + B)
  have hrank := LinearMap.finrank_range_add_finrank_ker T
  have hrange := Submodule.finrank_le T.range
  have hquotRank := rank_quotient_riemannRochSpace_add_dim hF
    (D := A) (E := A + B) (le_add_of_nonneg_right hB)
  have hquot : Module.finrank k (riemannRochSpace (A + B) ⧸
      (riemannRochSpace A).submoduleOf (riemannRochSpace (A + B))) + Divisor.dim A =
      Divisor.dim (A + B) := by
    rw [← Module.finrank_eq_rank] at hquotRank
    exact_mod_cast hquotRank
  rw [hker, Nat.add_comm] at hrank
  rw [← Divisor.dim_def B] at hrank
  omega

/-- **Adding back a rational place.** If a subspace `M` contains `L(X - Q)` for a rational place
`Q`, and a section `x` of `L(X)` with the exact pole order `X(Q)` at `Q`, then `M` contains `L(X)`:
`L(X - Q)` has codimension at most one in `L(X)`, and `x` lies outside it. -/
theorem riemannRochSpace_le_of_sub_ofPoint_le (hF : IsFunctionField k F)
    {M : Submodule k F} {X : Divisor k F} {Q : Place k F} (hQ : Q.degree = 1)
    (hM : riemannRochSpace (X - WeilDivisor.ofPoint Q) ≤ M) {x : F} (hxM : x ∈ M)
    (hxX : x ∈ riemannRochSpace X) (hx0 : x ≠ 0) (hxQ : Q.ord x = -X.coeff Q) :
    riemannRochSpace X ≤ M := by
  have hxQ' : x ∉ riemannRochSpace (X - WeilDivisor.ofPoint Q) := by
    rw [mem_riemannRochSpace_iff_neg_le_ord hx0]
    intro h
    have := h Q
    simp only [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self] at this
    omega
  have hXQ : X - WeilDivisor.ofPoint Q ≤ X := sub_le_self X (WeilDivisor.ofPoint_nonneg Q)
  have hNX : riemannRochSpace (X - WeilDivisor.ofPoint Q) ⊔ k ∙ x ≤ riemannRochSpace X :=
    sup_le (riemannRochSpace_mono hXQ) ((Submodule.span_singleton_le_iff_mem _ _).mpr hxX)
  -- `ℓ(X) ≤ ℓ(X - Q) + 1`, the dimension of `L(X - Q) + k x`, so the two agree.
  have hle := Divisor.dim_le_dim_add_degree_sub hF hXQ
  rw [Divisor.degree_sub, Divisor.degree_ofPoint, hQ, Divisor.dim_def, Divisor.dim_def] at hle
  have := finiteDimensional_riemannRochSpace hF X
  have := finiteDimensional_riemannRochSpace hF (X - WeilDivisor.ofPoint Q)
  have hN := Submodule.eq_of_le_of_finrank_le hNX (by
    rw [finrank_sup_span_singleton_eq_add_one hxQ']
    push_cast at hle
    omega)
  exact hN ▸ sup_le hM ((Submodule.span_singleton_le_iff_mem _ _).mpr hxM)

/-- **A section with exact pole orders at finitely many places.** Let `S` be a finite set of
places, none of them a base point of `L(D) ≠ 0`, that is `L(D - P) < L(D)` for `P ∈ S`. If `k` has
more than `#S + 1` elements, some nonzero `f ∈ L(D)` has the exact pole order `D(P)` at every
`P ∈ S`: it avoids the finitely many proper subspaces `0` and `L(D - P)`. -/
theorem exists_mem_riemannRochSpace_forall_ord_eq {D : Divisor k F} (S : Finset (Place k F))
    (hD : riemannRochSpace D ≠ ⊥)
    (hS : ∀ P ∈ S, riemannRochSpace (D - WeilDivisor.ofPoint P) < riemannRochSpace D)
    (hcard : (S.card + 1 : ℕ∞) < ENat.card k) :
    ∃ f ∈ riemannRochSpace D, f ≠ 0 ∧ ∀ P ∈ S, P.ord f = -D.coeff P := by
  classical
  let U : Option S → Submodule k (riemannRochSpace D)
    | none => ⊥
    | some P =>
      (riemannRochSpace (D - WeilDivisor.ofPoint P.val)).submoduleOf (riemannRochSpace D)
  have hU : ∀ P, U P ≠ ⊤ := by
    rintro (_ | P) htop
    · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hD
      have : (⟨x, hx⟩ : riemannRochSpace D) ∈ U none := htop ▸ Submodule.mem_top
      exact hx0 (by simpa [U] using this)
    · have hP := hS P P.property
      exact hP.ne (le_antisymm hP.le (Submodule.submoduleOf_eq_top.mp htop))
  obtain ⟨z, hzU⟩ : ∃ z, ∀ P, z ∉ U P := by
    simpa [Set.ssubset_univ_iff, Set.iUnion_eq_univ_iff] using
      Submodule.iUnion_ssubset_of_forall_ne_top_of_card_lt Finset.univ U hU (by simpa using hcard)
  have hz0 : (z : F) ≠ 0 := by
    intro hz0
    apply hzU none
    simpa only [U, Submodule.mem_bot] using Subtype.ext hz0
  refine ⟨z, z.property, hz0, fun P hP ↦ ?_⟩
  apply Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint z.property
  intro hmem
  apply hzU (some ⟨P, hP⟩)
  simpa only [U, Submodule.submoduleOf, Submodule.mem_comap, Submodule.subtype_apply] using hmem

namespace Place

/-- If the Riemann--Roch dimensions of `(n - 1)P` and `nP` differ, there is a nonzero function
with order exactly `-n` at `P` that is regular at every other place. -/
theorem exists_ord_eq_neg_and_forall_ne_ord_nonneg_of_dim_lt
    (P : Place k F) {n : ℕ}
    (hdimlt : Divisor.dim (((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P) <
      Divisor.dim ((n : ℤ) • WeilDivisor.ofPoint P)) :
    ∃ x : F, x ≠ 0 ∧ P.ord x = -(n : ℤ) ∧ ∀ Q : Place k F, Q ≠ P → 0 ≤ Q.ord x := by
  -- The strict inequality already forces `n` to be positive: for `n = 0` the two divisors agree.
  have hnpos : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl | h
    · simp at hdimlt
    · exact h
  let D : Divisor k F := (n : ℤ) • WeilDivisor.ofPoint P
  let E : Divisor k F := ((n - 1 : ℕ) : ℤ) • WeilDivisor.ofPoint P
  have hnsub : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by
    omega
  have hED : E ≤ D := by
    refine WeilDivisor.le_iff.mpr fun Q ↦ ?_
    rcases eq_or_ne Q P with rfl | hQP
    · simp only [E, D, WeilDivisor.coeff_zsmul, WeilDivisor.coeff_ofPoint_self, mul_one,
        hnsub]
      omega
    · simp [E, D, WeilDivisor.coeff_ofPoint_of_ne hQP]
  have hlt : riemannRochSpace E < riemannRochSpace D :=
    Divisor.riemannRochSpace_lt_of_dim_lt (riemannRochSpace_mono hED) hdimlt
  obtain ⟨x, hxD, hxE⟩ := exists_mem_notMem_of_lt hlt
  have hx0 : x ≠ 0 := fun hx ↦ hxE (hx ▸ Submodule.zero_mem _)
  have hEeq : E = D - WeilDivisor.ofPoint P := by
    simp only [D, E, hnsub, sub_smul, one_smul]
  have hord := Divisor.ord_eq_neg_coeff_of_not_mem_sub_ofPoint hxD (hEeq ▸ hxE)
  refine ⟨x, hx0, ?_, ((mem_riemannRochSpace_zsmul_ofPoint_iff hx0).mp hxD).2⟩
  simpa [D] using hord

end Place

end TauCeti

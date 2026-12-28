/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.SkewPolynomial.LinearOver
import TauCeti.Algebra.SkewPolynomial.Division
import TauCeti.FieldTheory.Finite.FrobeniusFixed
import TauCeti.FieldTheory.Galois.AdditivePolynomial

/-!
# Kernels and right divisors of twisted polynomials

Let `K` be a finite field with `q` elements, `L` a field containing `K`, and `L{τ}` the ring of
twisted polynomials, with `τ * a = a ^ q * τ`. A twisted polynomial `f = ∑ aᵢ τⁱ` acts on every
commutative `L`-algebra `A` by the `K`-linear map `x ↦ ∑ aᵢ x ^ q ^ i`
(`SkewPolynomial.twistedEval`). This file studies its kernel, a `K`-subspace of `A`.

The polynomial `∑ aᵢ X ^ q ^ i` has derivative `a₀`, so it is separable exactly when `a₀ ≠ 0`. In
this case the kernel of `f` in a separable closure `E` of `L` has dimension the degree of `f`, and
it is stable under `Gal(E/L)`. These kernels classify the twisted polynomials with constant term
`1`: every finite-dimensional Galois-stable `K`-subspace `V` of `E` is the kernel of exactly one of
them, the one with polynomial `X * ∏_{v ∈ V, v ≠ 0} (1 - v⁻¹ X)`. They also detect divisibility: if
`a₀ ≠ 0`, then `f` divides `g` on the right exactly when the kernel of `f` is contained in the
kernel of `g`.

A condition on the constant term is needed, since `f`, `c f` for `c ≠ 0`, and `τ f` have the same
kernel (`SkewPolynomial.twistedKer_smul`, `SkewPolynomial.twistedKer_X_mul`). The kernel of `f τ` is
different in general: it consists of the `x` with `x ^ q` in the kernel of `f`
(`SkewPolynomial.twistedKer_mul`).

The degree of `f` is written `f.support.sup id`, the largest exponent in the support, which is how
`TauCeti.OreExtension.natDegree` is defined.

## Main definitions

* `SkewPolynomial.twistedKer K A f`: the kernel of `f` on `A`, as a `K`-subspace.
* `SkewPolynomial.twistedKerEquiv K L E`: the bijection between twisted polynomials over `L` with
  constant term `1` and finite-dimensional Galois-stable `K`-subspaces of a separable closure `E`.

## Main statements

* `SkewPolynomial.separable_twistedEval_natCard_X_right_iff`: `∑ aᵢ X ^ q ^ i` is separable exactly
  when `a₀ ≠ 0`.
* `SkewPolynomial.finrank_twistedKer`: if `a₀ ≠ 0`, the kernel in a separably closed field has
  dimension the degree of `f`.
* `SkewPolynomial.map_twistedEval_twistedKerEquiv_symm_apply`: the twisted polynomial with kernel
  `V` is `X * ∏_{v ∈ V, v ≠ 0} (1 - v⁻¹ X)`.
* `SkewPolynomial.exists_mul_eq_iff_twistedKer_le`: right divisibility is inclusion of kernels.
* `SkewPolynomial.twistedKer_one_sub_X`: the kernel of `1 - τ` is `K`.

## References

* C. Armana, E. Berardini, X. Caruso, A. Leudière, J. Nardi, F. Pazuki, *A computational approach to
  Drinfeld modules*, arXiv:2601.02162 (2026), Propositions 3.2 and 3.3.
* D. Goss, *Basic Structures of Function Field Arithmetic*, Springer, 1996, §1.2.
-/

public section

noncomputable section

open Multiplicative Module
open scoped Polynomial

namespace SkewPolynomial

section Degree

variable {R : Type*} [CommSemiring R] {p : ℕ} {f : SkewPolynomial R}

/-- The polynomial `∑ aᵢ X ^ p ^ i` of a twisted polynomial `f` of degree `n` has degree `p ^ n`. -/
theorem natDegree_twistedEval_X_right (hp : 1 < p) (hf : f ≠ 0) :
    (twistedEval p f (Polynomial.X : R[X])).natDegree = p ^ f.support.sup id := by
  have hs : f.support.Nonempty := Finset.ne_empty_iff_nonempty.1 (support_eq_empty.not.2 hf)
  obtain ⟨n, hn, hsup⟩ := Finset.exists_mem_eq_sup f.support hs id
  refine Polynomial.natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · rw [twistedEval_X_right_eq_sum]
    exact Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦
      (Polynomial.natDegree_monomial_le _).trans
        (Nat.pow_le_pow_right hp.le (Finset.le_sup (f := id) hi))
  · rw [coeff_twistedEval_X_right_pow p hp, hsup]
    exact mem_support_iff.1 hn

end Degree

section Kernel

variable (K : Type*) {R : Type*} (A : Type*) [Field K] [Finite K] [CommSemiring R] [CommRing A]
  [Algebra R A] [Algebra K A]

/-- The **kernel of a twisted polynomial** `f = ∑ aᵢ τⁱ` on a commutative algebra `A`: the
`K`-subspace of the `x` with `∑ aᵢ x ^ q ^ i = 0`, for `q` the number of elements of the finite
field `K`. -/
def twistedKer (f : SkewPolynomial R) : Submodule K A :=
  (isLinearMap_twistedEval K f).mk'.ker

variable {K A} {f g : SkewPolynomial R} {x : A}

@[simp]
theorem mem_twistedKer : x ∈ twistedKer K A f ↔ twistedEval (Nat.card K) f x = 0 :=
  .rfl

@[simp]
theorem twistedKer_zero : twistedKer K A (0 : SkewPolynomial R) = ⊤ := by
  ext; simp

@[simp]
theorem twistedKer_one : twistedKer K A (1 : SkewPolynomial R) = ⊥ := by
  ext; simp

/-- Multiplying by a unit of the coefficient ring does not change the kernel. -/
theorem twistedKer_smul {a : R} (ha : IsUnit a) :
    twistedKer K A (a • f) = twistedKer K A f := by
  ext x
  rw [mem_twistedKer, mem_twistedKer, twistedEval_smul, ha.smul_eq_zero]

/-- Algebra maps preserve kernels of twisted polynomials. In particular the kernel of `f` in an
extension of `R` is stable under the automorphisms over `R`. -/
theorem map_mem_twistedKer {B : Type*} [CommRing B] [Algebra R B] [Algebra K B] (φ : A →ₐ[R] B)
    (hx : x ∈ twistedKer K A f) : φ x ∈ twistedKer K B f := by
  rw [mem_twistedKer] at hx ⊢
  rw [twistedEval_algHom_apply, hx, map_zero]

section Action

variable [MulSemiringAction (Multiplicative ℕ) R]
  (hτ : ∀ a : R, (ofAdd 1 : Multiplicative ℕ) • a = a ^ Nat.card K)

include hτ

/-- The kernel of `f` is the kernel of its action `SkewPolynomial.twistedEnd`. -/
theorem ker_twistedEnd (f : SkewPolynomial R) :
    (twistedEnd K A hτ f).ker = twistedKer K A f := by
  ext; simp

/-- The kernel of `f * g` consists of the points that `g` sends to the kernel of `f`. -/
theorem twistedKer_mul (f g : SkewPolynomial R) :
    twistedKer K A (f * g) = (twistedKer K A f).comap (twistedEnd K A hτ g) := by
  ext; simp [twistedEval_natCard_mul K hτ]

/-- The kernel of a right factor is contained in the kernel of the product. -/
theorem twistedKer_le_twistedKer_mul (f g : SkewPolynomial R) :
    twistedKer K A g ≤ twistedKer K A (f * g) := fun x hx ↦ by
  have : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  rw [mem_twistedKer] at hx ⊢
  rw [twistedEval_natCard_mul K hτ, hx, twistedEval_zero_right]

/-- Multiplying by `τ` on the left does not change the kernel in a reduced algebra. -/
theorem twistedKer_X_mul [IsReduced A] (f : SkewPolynomial R) :
    twistedKer K A (X * f) = twistedKer K A f := by
  ext x
  simp [twistedEval_natCard_mul K hτ, Nat.card_pos.ne']

end Action

end Kernel

section CommRing

variable {K R A : Type*} [Field K] [Finite K] [CommRing R] [CommRing A] [Algebra R A]
  [Algebra K A] {f : SkewPolynomial R}

/-- The kernel of `1 - τ` is the finite field `K` itself, on every algebra whose prime spectrum is
connected, such as a domain. -/
@[simp]
theorem twistedKer_one_sub_X [PreconnectedSpace (PrimeSpectrum A)] :
    twistedKer K A (1 - X : SkewPolynomial R) = LinearMap.range (Algebra.linearMap K A) := by
  have := Fintype.ofFinite K
  ext x
  rw [mem_twistedKer, twistedEval_sub, twistedEval_one, twistedEval_X, sub_eq_zero, eq_comm,
    Nat.card_eq_fintype_card, TauCeti.FiniteField.pow_card_eq_self_iff_mem_range_algebraMap]
  rfl

variable [IsDomain A] [FaithfulSMul R A]

/-- The kernel of `f ≠ 0` in a domain is the set of roots of its polynomial `∑ aᵢ X ^ q ^ i`. -/
theorem coe_twistedKer_eq_rootSet (hf : f ≠ 0) :
    (twistedKer K A f : Set A) =
      (twistedEval (Nat.card K) f (Polynomial.X : R[X])).rootSet A := by
  have h0 : twistedEval (Nat.card K) f (Polynomial.X : R[X]) ≠ 0 := fun h ↦
    hf (twistedEval_X_right_injective _ Finite.one_lt_card (h.trans (twistedEval_zero _).symm))
  ext x
  rw [Polynomial.mem_rootSet_of_injective (FaithfulSMul.algebraMap_injective R A) h0,
    aeval_twistedEval_X_right]
  rfl

/-- The kernel of `f ≠ 0` in a domain is finite. -/
theorem finite_twistedKer (hf : f ≠ 0) : Finite (twistedKer K A f) := by
  have h : (twistedKer K A f : Set A).Finite :=
    coe_twistedKer_eq_rootSet (K := K) (A := A) hf ▸ Polynomial.rootSet_finite _ A
  exact h

/-- The dimension of the kernel of `f ≠ 0` in a domain is at most the degree of `f`. -/
theorem finrank_twistedKer_le (hf : f ≠ 0) :
    finrank K (twistedKer K A f) ≤ f.support.sup id := by
  have := finite_twistedKer (K := K) (A := A) hf
  have hq : 1 < Nat.card K := Finite.one_lt_card
  rw [← Nat.pow_le_pow_iff_right hq, ← Module.natCard_eq_pow_finrank,
    ← natDegree_twistedEval_X_right hq hf]
  exact (congrArg Set.ncard (coe_twistedKer_eq_rootSet (K := K) (A := A) hf)).trans_le
    (Polynomial.ncard_rootSet_le _ A)

end CommRing

section Separable

variable {K R : Type*} [Field K] [Finite K]

/-- The derivative of `∑ aᵢ X ^ q ^ i` is the constant `a₀`. -/
@[simp]
theorem derivative_twistedEval_natCard_X_right [CommRing R] [Algebra K R] (f : SkewPolynomial R) :
    Polynomial.derivative (twistedEval (Nat.card K) f (Polynomial.X : R[X])) =
      Polynomial.C (f.coeff 0) := by
  have hq : (Nat.card K : R) = 0 := by
    have := Fintype.ofFinite K
    rw [← map_natCast (algebraMap K R), Nat.card_eq_fintype_card, Nat.cast_card_eq_zero,
      map_zero]
  induction f using SkewPolynomial.induction with
  | h0 => simp
  | ha n a f _ _ ih =>
    rw [twistedEval_add, Polynomial.derivative_add, ih, twistedEval_monomial, coeff_add,
      Polynomial.C_add, Polynomial.algebraMap_eq, Polynomial.derivative_C_mul_X_pow,
      coeff_monomial]
    rcases n with _ | n <;> simp [hq]

/-- Over a field, the polynomial `∑ aᵢ X ^ q ^ i` is separable exactly when `a₀ ≠ 0`. -/
theorem separable_twistedEval_natCard_X_right_iff [Field R] [Algebra K R] {f : SkewPolynomial R} :
    (twistedEval (Nat.card K) f (Polynomial.X : R[X])).Separable ↔ f.coeff 0 ≠ 0 := by
  rw [Polynomial.separable_def, derivative_twistedEval_natCard_X_right]
  have : NeZero (Nat.card K) := ⟨Nat.card_pos.ne'⟩
  constructor
  · rintro h h0
    rw [h0, Polynomial.C_0, isCoprime_zero_right, Polynomial.isUnit_iff] at h
    obtain ⟨c, hc, h⟩ := h
    have h' := congrArg (Polynomial.aeval (0 : R)) h
    rw [aeval_twistedEval_X_right, twistedEval_zero_right, Polynomial.aeval_C] at h'
    exact hc.ne_zero h'
  · exact fun h ↦ ⟨0, Polynomial.C (f.coeff 0)⁻¹, by simp [← Polynomial.C_mul, h]⟩

end Separable

section Field

variable {K L E : Type*} [Field K] [Finite K] [Field L] [Algebra K L] [Field E] [Algebra L E]
  [Algebra K E] {f : SkewPolynomial L}

/-- If `a₀ ≠ 0` and `∑ aᵢ X ^ q ^ i` splits in the extension `E`, the kernel of `f` in `E` has
dimension the degree of `f`. -/
theorem finrank_twistedKer_of_splits (hf : f.coeff 0 ≠ 0)
    (hs : ((twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E)).Splits) :
    finrank K (twistedKer K E f) = f.support.sup id := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have := finite_twistedKer (K := K) (A := E) hf0
  have hq : 1 < Nat.card K := Finite.one_lt_card
  refine Nat.pow_right_injective hq ?_
  dsimp only
  rw [← Module.natCard_eq_pow_finrank, ← natDegree_twistedEval_X_right hq hf0,
    ← Polynomial.card_rootSet_eq_natDegree (K := E)
      (separable_twistedEval_natCard_X_right_iff.2 hf) hs, ← Nat.card_eq_fintype_card]
  exact congrArg Set.ncard (coe_twistedKer_eq_rootSet (K := K) (A := E) hf0)

/-- If `a₀ ≠ 0` and `∑ aᵢ X ^ q ^ i` splits in the extension `E`, it is
`a₀ X * ∏_{v ≠ 0} (1 - v⁻¹ X)`, the product being over the nonzero elements of the kernel of `f`
in `E`. -/
theorem map_twistedEval_X_right_of_splits (hf : f.coeff 0 ≠ 0)
    (hs : ((twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E)).Splits) :
    (twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E) =
      Polynomial.C (algebraMap L E (f.coeff 0)) *
        (Polynomial.X * ∏ᶠ v : {v : twistedKer K E f // v ≠ 0},
          (1 - Polynomial.C (v : E)⁻¹ * Polynomial.X)) := by
  have hf0 : f ≠ 0 := by rintro rfl; simp at hf
  have := finite_twistedKer (K := K) (A := E) hf0
  let V := (twistedKer K E f).toAddSubgroup
  have : Fintype V := .ofFinite (twistedKer K E f)
  set P := (twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E)
  have hP : P = Polynomial.C P.leadingCoeff * V.additivePolynomial :=
    V.eq_C_leadingCoeff_mul_additivePolynomial hs
      (separable_twistedEval_natCard_X_right_iff.2 hf).map fun x ↦ by
        rw [Polynomial.eval_map_algebraMap, aeval_twistedEval_X_right]
        rfl
  have h1 : algebraMap L E (f.coeff 0) = P.leadingCoeff * V.additivePolynomial.coeff 1 := by
    have h := congrArg (fun Q : E[X] ↦ Q.coeff 1) hP
    simp only [Polynomial.coeff_C_mul] at h
    rw [← h, Polynomial.coeff_map, ← coeff_twistedEval_X_right_pow _ (Finite.one_lt_card (α := K)),
      pow_zero]
  have h := V.C_inv_coeff_one_mul_additivePolynomial
  -- The nonzero elements of the kernel and those of its underlying additive subgroup `V` form the
  -- same type by definition.
  change _ = Polynomial.C _ * (Polynomial.X * ∏ᶠ v : {v : V // v ≠ 0},
    (1 - Polynomial.C (v : E)⁻¹ * Polynomial.X))
  rw [← h, h1, ← mul_assoc, ← Polynomial.C_mul,
    mul_inv_cancel_right₀ V.coeff_one_additivePolynomial_ne_zero, ← hP]

/-- **A twisted polynomial is determined by its constant term and its kernel**, if the constant term
is nonzero and the kernel is taken in an extension in which the polynomial splits. -/
theorem eq_of_twistedKer_eq_of_splits {g : SkewPolynomial L} (hf : f.coeff 0 ≠ 0)
    (hfg : f.coeff 0 = g.coeff 0)
    (hsf : ((twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E)).Splits)
    (hsg : ((twistedEval (Nat.card K) g (Polynomial.X : L[X])).map (algebraMap L E)).Splits)
    (h : twistedKer K E f = twistedKer K E g) : f = g := by
  refine twistedEval_X_right_injective _ (Finite.one_lt_card (α := K))
    (Polynomial.map_injective _ (algebraMap L E).injective ?_)
  dsimp only
  rw [map_twistedEval_X_right_of_splits hf hsf, map_twistedEval_X_right_of_splits (hfg ▸ hf) hsg, h,
    hfg]

/-- **Galois-stable subspaces are kernels.** A finite `K`-subspace `V` of a Galois extension `E` of
`L` that is stable under the Galois group is the kernel of a twisted polynomial over `L` with
constant term `1` whose polynomial splits in `E`. -/
theorem exists_coeff_zero_eq_one_and_twistedKer_eq [IsGalois L E]
    (V : Submodule K E) [Finite V] (hV : ∀ σ : Gal(E/L), ∀ x ∈ V, σ x ∈ V) :
    ∃ f : SkewPolynomial L, f.coeff 0 = 1 ∧ twistedKer K E f = V ∧
      ((twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E)).Splits := by
  have : Fintype V.toAddSubgroup := .ofFinite V
  set W := V.toAddSubgroup
  -- The additive polynomial of `V` descends to `P` over `L`, and `P` is again `K`-linear.
  obtain ⟨P, hP⟩ := (Polynomial.mem_lifts _).1 (W.additivePolynomial_mem_lifts_iff.2 hV)
  have hinj := (algebraMap L E).injective
  have hP1 : P.coeff 1 ≠ 0 := fun h ↦ W.coeff_one_additivePolynomial_ne_zero <| by
    rw [← hP, Polynomial.coeff_map, h, map_zero]
  have hlin : P.IsLinearOver K := by
    have h := V.isLinearOver_additivePolynomial
    rw [Polynomial.isLinearOver_iff_forall_mem_support] at h ⊢
    rwa [← hP, Polynomial.support_map_of_injective _ hinj] at h
  obtain ⟨f, hf⟩ := Polynomial.isLinearOver_iff_exists_twistedEval_X_right_eq.1
    (hlin.C_mul (P.coeff 1)⁻¹)
  have hmap : (twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E) =
      Polynomial.C (algebraMap L E (P.coeff 1)⁻¹) * W.additivePolynomial := by
    rw [hf, Polynomial.map_mul, Polynomial.map_C, hP]
  refine ⟨f, ?_, ?_, ?_⟩
  · rw [← coeff_twistedEval_X_right_pow _ (Finite.one_lt_card (α := K)), hf, pow_zero,
      Polynomial.coeff_C_mul, inv_mul_cancel₀ hP1]
  · ext x
    rw [mem_twistedKer, ← aeval_twistedEval_X_right, ← Polynomial.eval_map_algebraMap, hmap,
      Polynomial.eval_mul, Polynomial.eval_C, mul_eq_zero, or_iff_right (by simpa using hP1),
      ← Polynomial.coe_aeval_eq_eval, W.aeval_additivePolynomial_eq_zero_iff]
    simp [W]
  · rw [hmap]
    refine .mul (.C _) ?_
    simpa using W.splits_additivePolynomial_sub_C (A := E) (u := 0) (y := 0)
      (by simpa using W.aeval_additivePolynomial_algebraMap (A := E) W.zero_mem)

omit [Algebra K E] in
/-- If `a₀ ≠ 0`, the polynomial `∑ aᵢ X ^ q ^ i` splits in every separably closed extension. -/
theorem splits_map_twistedEval_X_right [IsSepClosed E] (hf : f.coeff 0 ≠ 0) :
    ((twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E)).Splits :=
  IsSepClosed.splits_codomain _ (separable_twistedEval_natCard_X_right_iff.2 hf)

/-- **The dimension of the kernel.** If `a₀ ≠ 0`, the kernel of `f = ∑ aᵢ τⁱ` in a separably closed
extension has dimension the degree of `f`. -/
theorem finrank_twistedKer [IsSepClosed E] (hf : f.coeff 0 ≠ 0) :
    finrank K (twistedKer K E f) = f.support.sup id :=
  finrank_twistedKer_of_splits hf (splits_map_twistedEval_X_right hf)

/-- **Right divisibility is inclusion of kernels**, in any extension `E` in which `∑ aᵢ X ^ q ^ i`
splits: if `a₀ ≠ 0`, then `f = ∑ aᵢ τⁱ` divides `g` on the right exactly when the kernel of `f` in
`E` is contained in that of `g`. -/
theorem exists_mul_eq_iff_twistedKer_le_of_splits [MulSemiringAction (Multiplicative ℕ) L]
    (hτ : ∀ a : L, (ofAdd 1 : Multiplicative ℕ) • a = a ^ Nat.card K) (hf : f.coeff 0 ≠ 0)
    (hs : ((twistedEval (Nat.card K) f (Polynomial.X : L[X])).map (algebraMap L E)).Splits)
    {g : SkewPolynomial L} :
    (∃ h, h * f = g) ↔ twistedKer K E f ≤ twistedKer K E g := by
  refine ⟨fun ⟨h, hg⟩ ↦ hg ▸ twistedKer_le_twistedKer_mul hτ h f, fun hle ↦ ?_⟩
  have hne : f.support.Nonempty := ⟨0, mem_support_iff.2 hf⟩
  obtain ⟨n, hn, hsup⟩ := Finset.exists_mem_eq_sup f.support hne id
  obtain ⟨⟨q, r⟩, ⟨rfl, hr⟩, -⟩ := existsUnique_eq_mul_left_add_of_isUnit_coeff (g := f) (n := n)
    (fun i hi ↦ by
      by_contra h
      exact hi.not_ge ((Finset.le_sup (f := id) (mem_support_iff.2 h)).trans_eq hsup))
    (mem_support_iff.1 hn).isUnit g
  suffices r = 0 from ⟨q, by rw [this, add_zero]⟩
  -- Otherwise the kernel of `r` contains that of `f`, although `r` has smaller degree.
  by_contra hr0
  have := finite_twistedKer (K := K) (A := E) hr0
  have hker : twistedKer K E f ≤ twistedKer K E r := fun x hx ↦ by
    have h1 := hle hx
    have h2 := twistedKer_le_twistedKer_mul hτ q f hx
    rw [mem_twistedKer] at h1 h2 ⊢
    rwa [twistedEval_add, h2, zero_add] at h1
  have hrank := (Submodule.finrank_mono hker).trans (finrank_twistedKer_le hr0)
  rw [finrank_twistedKer_of_splits hf hs, hsup] at hrank
  obtain ⟨m, hm, hmsup⟩ := Finset.exists_mem_eq_sup r.support
    (Finset.ne_empty_iff_nonempty.1 (support_eq_empty.not.2 hr0)) id
  rw [hmsup] at hrank
  exact mem_support_iff.1 hm (hr m hrank)

/-- **Right divisibility is inclusion of kernels.** If `f = ∑ aᵢ τⁱ` has `a₀ ≠ 0`, then `f` divides
`g` on the right exactly when the kernel of `f` in a separably closed extension is contained in that
of `g`. -/
theorem exists_mul_eq_iff_twistedKer_le [IsSepClosed E] [MulSemiringAction (Multiplicative ℕ) L]
    (hτ : ∀ a : L, (ofAdd 1 : Multiplicative ℕ) • a = a ^ Nat.card K) (hf : f.coeff 0 ≠ 0)
    {g : SkewPolynomial L} :
    (∃ h, h * f = g) ↔ twistedKer K E f ≤ twistedKer K E g :=
  exists_mul_eq_iff_twistedKer_le_of_splits hτ hf (splits_map_twistedEval_X_right hf)

variable (K L E) in
/-- **Twisted polynomials with constant term `1` are Galois-stable subspaces.** For a separable
closure `E` of `L`, sending `f` to its kernel in `E` is a bijection from the twisted polynomials
over `L` with constant term `1` onto the finite-dimensional `K`-subspaces of `E` that are stable
under `Gal(E/L)`. -/
def twistedKerEquiv [IsSepClosure L E] :
    {f : SkewPolynomial L // f.coeff 0 = 1} ≃
      {V : Submodule K E // FiniteDimensional K V ∧ ∀ σ : Gal(E/L), ∀ x ∈ V, σ x ∈ V} :=
  .ofBijective (fun f ↦ ⟨twistedKer K E f.val, by
      have := finite_twistedKer (K := K) (A := E) (f := f.val) fun h ↦ by simpa [h] using f.property
      infer_instance, fun σ _ ↦ map_mem_twistedKer (σ : E →ₐ[L] E)⟩) <| by
    have : IsSepClosed E := IsSepClosure.sep_closed L
    constructor
    · intro f g hfg
      have h0 (f : {f : SkewPolynomial L // f.coeff 0 = 1}) : f.val.coeff 0 ≠ 0 :=
        f.property.trans_ne one_ne_zero
      exact Subtype.ext (eq_of_twistedKer_eq_of_splits (h0 f) (f.property.trans g.property.symm)
        (splits_map_twistedEval_X_right (h0 f)) (splits_map_twistedEval_X_right (h0 g))
        (congrArg Subtype.val hfg))
    · rintro ⟨V, hfin, hV⟩
      have : Finite V := Module.finite_of_finite K
      obtain ⟨f, hf, hker, -⟩ := exists_coeff_zero_eq_one_and_twistedKer_eq (L := L) V hV
      exact ⟨⟨f, hf⟩, Subtype.ext hker⟩

section Equiv

variable [IsSepClosure L E]

@[simp]
theorem coe_twistedKerEquiv_apply (f : {f : SkewPolynomial L // f.coeff 0 = 1}) :
    (twistedKerEquiv K L E f : Submodule K E) = twistedKer K E f.val :=
  (rfl)

variable (V : {V : Submodule K E // FiniteDimensional K V ∧ ∀ σ : Gal(E/L), ∀ x ∈ V, σ x ∈ V})

/-- The twisted polynomial attached to `V` has kernel `V`. -/
@[simp]
theorem twistedKer_twistedKerEquiv_symm_apply :
    twistedKer K E ((twistedKerEquiv K L E).symm V).val = V.val := by
  rw [← coe_twistedKerEquiv_apply, Equiv.apply_symm_apply]

/-- **The twisted polynomial with a given kernel.** The polynomial of the twisted polynomial
attached to `V` is `X * ∏_{v ∈ V, v ≠ 0} (1 - v⁻¹ X)`. -/
theorem map_twistedEval_twistedKerEquiv_symm_apply :
    (twistedEval (Nat.card K) ((twistedKerEquiv K L E).symm V).val
      (Polynomial.X : L[X])).map (algebraMap L E) =
      Polynomial.X * ∏ᶠ v : {v : V.val // v ≠ 0}, (1 - Polynomial.C (v : E)⁻¹ * Polynomial.X) := by
  have : IsSepClosed E := IsSepClosure.sep_closed L
  have h0 : ((twistedKerEquiv K L E).symm V).val.coeff 0 ≠ 0 := by
    rw [((twistedKerEquiv K L E).symm V).property]
    exact one_ne_zero
  rw [map_twistedEval_X_right_of_splits (K := K) h0 (splits_map_twistedEval_X_right h0),
    ((twistedKerEquiv K L E).symm V).property, map_one, Polynomial.C_1, one_mul,
    twistedKer_twistedKerEquiv_symm_apply]

end Equiv

end Field

end SkewPolynomial

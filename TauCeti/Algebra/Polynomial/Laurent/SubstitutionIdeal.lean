/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.RingTheory.Ideal.Extended

/-!
# Laurent coefficient ideals under power substitutions

To descend identities modulo a Laurent ideal to identities modulo an ideal of the base,
first intersect the inverse images under all integer power substitutions. Taking coefficients
of this intersection preserves nilpotence bounds (`Ideal.laurentCoeffIdeal_pow_eq_bot`).
This is the coefficient argument in Scholze, *On torsion in the cohomology of locally
symmetric varieties*, proof of Lemma 5.3.7, pp. 1051–1052.

We separate two supports at a time. This gives a product inclusion for different ideals,
from which the power bound follows by induction.
-/

public section

open AddMonoidAlgebra LaurentPolynomial

noncomputable section

namespace TauCeti

variable {R : Type*} [Semiring R]

/-- Substitute `T^a` for `T`, including evaluation at one when `a = 0`. -/
def laurentSubst (a : ℤ) : LaurentPolynomial R →+* LaurentPolynomial R :=
  mapDomainRingHom R (AddMonoidHom.mulLeft a)

theorem laurentSubst_apply (a : ℤ) (f : LaurentPolynomial R) :
    laurentSubst a f = mapDomain (a * ·) f := (rfl)

theorem laurentSubst_single (a n : ℤ) (r : R) :
    laurentSubst a (single n r) = single (a * n) r := by
  rw [laurentSubst_apply, mapDomain_single]

@[simp]
theorem laurentSubst_C (a : ℤ) (r : R) : laurentSubst a (C r) = C r := by
  rw [← single_eq_C, laurentSubst_single, mul_zero]

@[simp]
theorem laurentSubst_T (a n : ℤ) : laurentSubst a (T n : LaurentPolynomial R) = T (a * n) := by
  simp only [T, laurentSubst_single]

@[simp]
theorem laurentSubst_one (f : LaurentPolynomial R) : laurentSubst 1 f = f := by
  induction f using LaurentPolynomial.induction_on' <;> simp_all

theorem laurentSubst_laurentSubst (a b : ℤ) (f : LaurentPolynomial R) :
    laurentSubst a (laurentSubst b f) = laurentSubst (a * b) f := by
  induction f using LaurentPolynomial.induction_on' <;> simp_all [mul_assoc]

end TauCeti

open TauCeti

namespace LaurentPolynomial

variable {R : Type*} [Semiring R]

/-- A sufficiently large dilation of the second factor isolates any prescribed pair
of coefficients in the product. The dilation may be chosen independently of `g` and `j`. -/
theorem exists_coeff_mul_laurentSubst (f : LaurentPolynomial R) (i : ℤ) :
    ∃ a : ℤ, ∀ (g : LaurentPolynomial R) (j : ℤ),
      (f * laurentSubst a g).coeff (i + a * j) = f.coeff i * g.coeff j := by
  obtain ⟨n, hn⟩ := (f.coeff.support.image fun k ↦ (k - i).natAbs).exists_nat_subset_range
  let a : ℤ := n + 1
  have ha : a ≠ 0 := by omega
  refine ⟨a, fun g j ↦ ?_⟩
  have hexp : g = ∑ k ∈ g.coeff.support, single k (g.coeff k) := (sum_coeff_single g).symm
  conv_lhs => rw [hexp]
  rw [map_sum, Finset.mul_sum, coeff_sum, sum_apply, Finset.sum_eq_single j]
  · rw [laurentSubst_single, coeff_mul_single_apply, add_neg_cancel_right]
  · intro k _ hkj
    rw [laurentSubst_single, coeff_mul_single_apply]
    apply mul_eq_zero_of_left
    by_contra h
    have hb := Finset.mem_range.mp (hn (Finset.mem_image_of_mem _ (Finsupp.mem_support_iff.mpr h)))
    -- Only the zero displacement in this support window is divisible by a.
    have hd : a ∣ (i + a * j + -(a * k)) - i := ⟨j - k, by ring⟩
    have hz := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by omega)
    exact hkj (mul_left_cancel₀ ha (by omega))
  · intro hj
    simp [Finsupp.notMem_support_iff.mp hj]

end LaurentPolynomial

namespace Ideal

variable {R : Type*} [CommSemiring R] (I K : Ideal (LaurentPolynomial R))

/-- The largest subideal of `I` stable under every integer power substitution. -/
def substStableIdeal : Ideal (LaurentPolynomial R) :=
  ⨅ a : ℤ, I.comap (laurentSubst a)

theorem substStableIdeal_def :
    I.substStableIdeal = ⨅ a : ℤ, I.comap (laurentSubst a) := (rfl)

theorem mem_substStableIdeal_iff {f : LaurentPolynomial R} :
    f ∈ I.substStableIdeal ↔ ∀ a : ℤ, laurentSubst a f ∈ I :=
  Ideal.mem_iInf

/-- Test containment in the stable part by mapping the whole test ideal. -/
theorem le_substStableIdeal_iff :
    K ≤ I.substStableIdeal ↔ ∀ a : ℤ, K.map (laurentSubst a) ≤ I := by
  simp only [substStableIdeal_def, le_iInf_iff, Ideal.map_le_iff_le_comap]

theorem substStableIdeal_le : I.substStableIdeal ≤ I := by
  intro f hf
  simpa using (I.mem_substStableIdeal_iff.mp hf) 1

@[simp]
theorem substStableIdeal_bot : (⊥ : Ideal (LaurentPolynomial R)).substStableIdeal = ⊥ :=
  bot_unique (substStableIdeal_le _)

theorem laurentSubst_mem_substStableIdeal {f : LaurentPolynomial R}
    (hf : f ∈ I.substStableIdeal) (a : ℤ) : laurentSubst a f ∈ I.substStableIdeal := by
  rw [mem_substStableIdeal_iff] at hf ⊢
  intro b
  rw [laurentSubst_laurentSubst]
  exact hf _

/-- The ideal generated by all coefficients of Laurent polynomials whose power
substitutions lie in `I`. -/
def laurentCoeffIdeal : Ideal R :=
  Ideal.span {c | ∃ f ∈ I.substStableIdeal, ∃ k : ℤ, f.coeff k = c}

theorem laurentCoeffIdeal_def :
    I.laurentCoeffIdeal = Ideal.span {c | ∃ f ∈ I.substStableIdeal, ∃ k : ℤ, f.coeff k = c} :=
  (rfl)

theorem coeff_mem_laurentCoeffIdeal {f : LaurentPolynomial R} (hf : f ∈ I.substStableIdeal)
    (k : ℤ) : f.coeff k ∈ I.laurentCoeffIdeal :=
  Ideal.subset_span ⟨f, hf, k, rfl⟩

/-- The coefficient ideal is the least base ideal whose extension contains the stable part. -/
theorem laurentCoeffIdeal_le_iff {J : Ideal R} :
    I.laurentCoeffIdeal ≤ J ↔ I.substStableIdeal ≤ J.map (algebraMap R (LaurentPolynomial R)) := by
  rw [laurentCoeffIdeal_def, Ideal.span_le]
  constructor
  · intro h f hf
    rw [J.mem_map_algebraMap_iff, AddMonoidAlgebra.mem_ideal_smul_top_iff]
    exact fun k ↦ h ⟨f, hf, k, rfl⟩
  · rintro h _ ⟨f, hf, k, rfl⟩
    have hm := h hf
    rw [J.mem_map_algebraMap_iff, AddMonoidAlgebra.mem_ideal_smul_top_iff] at hm
    exact hm k

theorem substStableIdeal_le_map_laurentCoeffIdeal :
    I.substStableIdeal ≤ I.laurentCoeffIdeal.map (algebraMap R (LaurentPolynomial R)) :=
  I.laurentCoeffIdeal_le_iff.mp le_rfl

/-- Constant errors already in the Laurent ideal belong to the descended error ideal. -/
theorem comap_C_le_laurentCoeffIdeal : I.comap C ≤ I.laurentCoeffIdeal := by
  intro r hr
  have h : C r ∈ I.substStableIdeal := I.mem_substStableIdeal_iff.mpr fun a ↦ by
    rw [laurentSubst_C]
    exact hr
  simpa using I.coeff_mem_laurentCoeffIdeal h 0

/-- Products of coefficient errors descend from the product ideal. -/
theorem laurentCoeffIdeal_mul_le :
    I.laurentCoeffIdeal * K.laurentCoeffIdeal ≤ (I * K).laurentCoeffIdeal := by
  rw [laurentCoeffIdeal_def, laurentCoeffIdeal_def, Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨f, hf, i, rfl⟩, _, ⟨g, hg, j, rfl⟩, rfl⟩
  obtain ⟨a, ha⟩ := exists_coeff_mul_laurentSubst f i
  dsimp only
  rw [← ha g j]
  apply coeff_mem_laurentCoeffIdeal
  rw [mem_substStableIdeal_iff]
  intro b
  rw [map_mul, laurentSubst_laurentSubst]
  exact Ideal.mul_mem_mul (I.mem_substStableIdeal_iff.mp hf b) (K.mem_substStableIdeal_iff.mp hg _)

theorem laurentCoeffIdeal_pow_le (n : ℕ) :
    I.laurentCoeffIdeal ^ n ≤ (I ^ n).laurentCoeffIdeal := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, Ideal.one_eq_top]
    simpa using (comap_C_le_laurentCoeffIdeal (⊤ : Ideal (LaurentPolynomial R)))
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact le_trans (Ideal.mul_mono_left ih) (laurentCoeffIdeal_mul_le _ _)

@[simp]
theorem laurentCoeffIdeal_bot : (⊥ : Ideal (LaurentPolynomial R)).laurentCoeffIdeal = ⊥ :=
  bot_unique (by rw [laurentCoeffIdeal_le_iff, Ideal.map_bot]; exact substStableIdeal_le _)

/-- Descent preserves the given nilpotence exponent, including zero. -/
theorem laurentCoeffIdeal_pow_eq_bot {N : ℕ} (hI : I ^ N = ⊥) :
    I.laurentCoeffIdeal ^ N = ⊥ :=
  bot_unique ((I.laurentCoeffIdeal_pow_le N).trans_eq (by rw [hI, laurentCoeffIdeal_bot]))

end Ideal

namespace Ideal

variable {R : Type*} [CommRing R] (I : Ideal (LaurentPolynomial R))

/-- Reduce coefficients modulo the descended ideal, starting from the quotient by
the substitution-stable part of the original ideal. -/
def laurentCoeffQuotient :
    LaurentPolynomial R ⧸ I.substStableIdeal →+* LaurentPolynomial (R ⧸ I.laurentCoeffIdeal) :=
  Ideal.Quotient.lift _ (mapRingHom ℤ (Ideal.Quotient.mk I.laurentCoeffIdeal)) fun f hf ↦ by
    rw [AddMonoidAlgebra.mapRingHom_eq_zero_iff, Ideal.mk_ker,
      AddMonoidAlgebra.mem_ideal_smul_top_iff]
    exact I.coeff_mem_laurentCoeffIdeal hf

@[simp]
theorem laurentCoeffQuotient_mk (f : LaurentPolynomial R) :
    I.laurentCoeffQuotient (Ideal.Quotient.mk I.substStableIdeal f) =
      mapRingHom ℤ (Ideal.Quotient.mk I.laurentCoeffIdeal) f :=
  Ideal.Quotient.lift_mk _ _ _

end Ideal

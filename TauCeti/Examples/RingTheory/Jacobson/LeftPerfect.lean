/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.RingTheory.DualNumber
public import Mathlib.RingTheory.PowerSeries.Inverse
public import TauCeti.CategoryTheory.Preadditive.LeftPerfect
public import TauCeti.CategoryTheory.Preadditive.ModCat.LeftPerfect.SingleObj
public import TauCeti.RingTheory.Jacobson.Commutative
public import TauCeti.RingTheory.Jacobson.MulOpposite
public import TauCeti.RingTheory.MvPolynomial.Quotient.Local

/-!
# Tests: semiperfect, semiprimary and left perfect rings

A ring is left perfect (`TauCeti.IsLeftPerfectRing`) when it is semilocal and its Jacobson radical
is left T-nilpotent. Every semiprimary ring, in particular every Artinian ring, is left and right
perfect, and every left perfect ring is semiperfect. This file tests these notions on the
following rings over a field `k`.

* The power series ring `k⟦X⟧` is local, hence semiperfect, but its maximal ideal `(X)` is not
  left T-nilpotent, so it is not left perfect.
* The ring `ℤ` is not semiperfect: its Jacobson radical is zero and `ℤ` is not semisimple.
* The dual numbers `k[ε]`, a local ring with square zero maximal ideal, and the upper triangular
  matrices `T₂(k)`, an Artinian ring, are left and right perfect.
* The ring `k[x₀, x₁, …] ⧸ (xᵢxⱼ : i, j)` is semiprimary, as its maximal ideal has square zero,
  but it is not Noetherian.
* **Bass's ring** `k[x₀, x₁, …] ⧸ (xᵢ^{i+2}, xᵢxⱼ : i ≠ j)` is left and right perfect without
  being semiprimary: its maximal ideal is the sum of the nilpotent ideals `(xᵢ)`, of unbounded
  nilpotency indices. Being perfect, it satisfies the descending chain condition on principal
  ideals (Bass's Theorem P), although it is not Noetherian.

## References

* H. Bass, *Finitistic dimension and a homological generalization of semi-primary rings*,
  Trans. Amer. Math. Soc. 95 (1960), 466–488: Theorem P, and §3, Examples (1) and (2), p. 475.
* T. Y. Lam, *A First Course in Noncommutative Rings*, 2nd ed., Graduate Texts in Mathematics 131,
  Springer, 2001, §23.
-/

public section

open IsLocalRing MvPolynomial

namespace TauCeti.LeftPerfectChecks

universe u

variable (k : Type u) [Field k]

/-! ### Power series -/

section PowerSeries

/-- *isSemiperfectRing_powerSeries*: the local ring `k⟦X⟧` is semiperfect. -/
example : IsSemiperfectRing (PowerSeries k) := inferInstance

/-- *not_isLeftTNilpotent_span_X*: the ideal `(X)` of `k⟦X⟧` is not left T-nilpotent, since the
constant sequence `X, X, …` has nonzero products `Xⁿ`. -/
theorem not_isLeftTNilpotent_span_X :
    ¬ IsLeftTNilpotent
      ((Ideal.span {PowerSeries.X} : Ideal (PowerSeries k)) : Set (PowerSeries k)) := by
  intro h
  obtain ⟨n, hn⟩ := isLeftTNilpotent_iff.mp h (fun _ ↦ PowerSeries.X) fun _ ↦
    Ideal.mem_span_singleton_self _
  simp [List.map_const', List.prod_replicate, PowerSeries.X_ne_zero] at hn

/-- *not_isLeftPerfectRing_powerSeries*: the local ring `k⟦X⟧` is not left perfect, since its
maximal ideal `(X)` is not left T-nilpotent. -/
example : ¬ IsLeftPerfectRing (PowerSeries k) := by
  rw [isLeftPerfectRing_iff_isLeftTNilpotent_maximalIdeal, PowerSeries.maximalIdeal_eq_span_X]
  exact not_isLeftTNilpotent_span_X k

end PowerSeries

/-! ### The integers -/

/-- *not_isSemiperfectRing_int*: `ℤ` is not semiperfect. Its Jacobson radical is zero, since
`1 + x` and `1 - x` are units only for `x = 0`, so semilocality would make `ℤ` semisimple, hence
Artinian, and an Artinian domain is a field. -/
example : ¬ IsSemiperfectRing ℤ := by
  intro _
  have hJ : Ring.jacobson ℤ = ⊥ := by
    refine eq_bot_iff.mpr fun x hx ↦ ?_
    rw [Ring.mem_jacobson_iff] at hx
    have h₁ := Int.isUnit_iff.mp (hx 1)
    have h₂ := Int.isUnit_iff.mp (hx (-1))
    rw [Ideal.mem_bot]
    omega
  have : IsSemisimpleRing (ℤ ⧸ (⊥ : Ideal ℤ)) := hJ ▸ inferInstance
  have : IsSemisimpleRing ℤ := (RingEquiv.quotientBot ℤ).isSemisimpleRing
  exact Int.not_isField (IsArtinianRing.isField_of_isDomain ℤ)

/-! ### Artinian rings -/

/-- *isLeftPerfectRing_dualNumber*: the dual numbers `k[ε]` are left and right perfect: they form a
local ring whose maximal ideal `(ε)` has square zero. -/
example : IsLeftPerfectRing (DualNumber k) ∧ IsLeftPerfectRing (DualNumber k)ᵐᵒᵖ := by
  have : IsLeftPerfectRing (DualNumber k) := by
    rw [isLeftPerfectRing_iff_isLeftTNilpotent_maximalIdeal,
      DualNumber.maximalIdeal_eq_span_singleton_eps]
    refine IsLeftTNilpotent.of_isNilpotent ⟨2, ?_⟩
    rw [Ideal.span_singleton_pow, sq, DualNumber.eps_mul_eps, Ideal.span_singleton_eq_bot.mpr rfl,
      Submodule.zero_eq_bot]
  exact ⟨this, (RingEquiv.toOpposite (DualNumber k)).isLeftPerfectRing⟩

/-- *isLeftPerfectRing_upperTriangular*: the algebra `T₂(k)` of upper triangular `2 × 2` matrices,
a finite-dimensional algebra, is left and right perfect. -/
example :
    IsLeftPerfectRing (Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)) ∧
      IsLeftPerfectRing (Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2))ᵐᵒᵖ := by
  have : IsArtinianRing (Matrix.blockTriangularSubalgebra k k (id : Fin 2 → Fin 2)) :=
    .of_finite k _
  exact ⟨inferInstance, inferInstance⟩

/-! ### A semiprimary ring which is not Noetherian -/

section SqZero

/-- *isSemiprimaryRing_sqZero*: the ring `k[x₀, x₁, …] ⧸ (xᵢxⱼ : i, j)`, the quotient by the square
of the ideal of the variables, is semiprimary but not Noetherian. Its maximal ideal, the image of
the ideal of the variables, has square zero. -/
example :
    IsSemiprimaryRing (MvPolynomial ℕ k ⧸ idealOfVars ℕ k ^ 2) ∧
      ¬ IsNoetherianRing (MvPolynomial ℕ k ⧸ idealOfVars ℕ k ^ 2) := by
  have hle : idealOfVars ℕ k ^ 2 ≤ idealOfVars ℕ k := Ideal.pow_le_self two_ne_zero
  have := isLocalRing_quotient_of_le_idealOfVars hle fun i ↦
    ⟨2, Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_range_self i)) 2⟩
  have hm := eq_maximalIdeal (isMaximal_map_idealOfVars_quotient hle)
  refine ⟨⟨?_, ⟨2, ?_⟩⟩, not_isNoetherianRing_quotient_of_le_sq_idealOfVars le_rfl⟩
  · have : IsSemisimpleRing ((MvPolynomial ℕ k ⧸ idealOfVars ℕ k ^ 2) ⧸
        maximalIdeal (MvPolynomial ℕ k ⧸ idealOfVars ℕ k ^ 2)) := by
      let := Ideal.Quotient.field (maximalIdeal (MvPolynomial ℕ k ⧸ idealOfVars ℕ k ^ 2))
      exact inferInstance
    exact (Ideal.quotEquivOfEq (ringJacobson_eq_maximalIdeal _)).symm.isSemisimpleRing
  · rw [ringJacobson_eq_maximalIdeal, ← hm, ← Ideal.map_pow, Ideal.map_quotient_self,
      Submodule.zero_eq_bot]

end SqZero

/-! ### Bass's ring -/

section BassRing

/-- The ideal `(xᵢ^{i+2}, xᵢxⱼ : i ≠ j)` of `k[x₀, x₁, …]` defining Bass's ring. -/
noncomputable def bassIdeal : Ideal (MvPolynomial ℕ k) :=
  Ideal.span (Set.range (fun i ↦ X i ^ (i + 2)) ∪ {p | ∃ i j, i ≠ j ∧ p = X i * X j})

/-- **Bass's ring** `k[x₀, x₁, …] ⧸ (xᵢ^{i+2}, xᵢxⱼ : i ≠ j)`. -/
abbrev BassRing : Type u :=
  MvPolynomial ℕ k ⧸ bassIdeal k

/-- The class in Bass's ring of the variable `xᵢ`. -/
noncomputable abbrev bassVar (i : ℕ) : BassRing k :=
  Ideal.Quotient.mk (bassIdeal k) (X i)

/-- The relation `xᵢ^{i+2} = 0` of Bass's ring. -/
theorem bassVar_pow (i : ℕ) : bassVar k i ^ (i + 2) = 0 := by
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inl ⟨i, rfl⟩)

/-- The relation `xᵢxⱼ = 0` of Bass's ring, for `i ≠ j`. -/
theorem bassVar_mul_bassVar {i j : ℕ} (hij : i ≠ j) : bassVar k i * bassVar k j = 0 := by
  rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span (Or.inr ⟨i, j, hij, rfl⟩)

/-- The relations of Bass's ring are monomials of total degree at least two. -/
theorem bassIdeal_le_sq_idealOfVars : bassIdeal k ≤ idealOfVars ℕ k ^ 2 := by
  have hX (i : ℕ) : X i ∈ idealOfVars ℕ k := Ideal.subset_span ⟨i, rfl⟩
  rw [bassIdeal, Ideal.span_le]
  rintro _ (⟨i, rfl⟩ | ⟨i, j, -, rfl⟩)
  · exact Ideal.pow_le_pow_right (by omega) (Ideal.pow_mem_pow (hX i) _)
  · exact sq (idealOfVars ℕ k) ▸ Ideal.mul_mem_mul (hX i) (hX j)

/-- The ideal defining Bass's ring, as a monomial ideal. -/
private theorem bassIdeal_eq_span_monomial :
    bassIdeal k = Ideal.span ((fun s ↦ monomial s (1 : k)) ''
      (Set.range (fun i ↦ Finsupp.single i (i + 2)) ∪
        {s | ∃ i j, i ≠ j ∧ s = Finsupp.single i 1 + Finsupp.single j 1})) := by
  rw [bassIdeal, Set.image_union, ← Set.range_comp]
  congr 2
  · ext i
    simp [X_pow_eq_monomial]
  · ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · rintro ⟨i, j, hij, rfl⟩
      exact ⟨_, ⟨i, j, hij, rfl⟩, by simp [X, monomial_mul_monomial]⟩
    · rintro ⟨_, ⟨i, j, hij, rfl⟩, rfl⟩
      exact ⟨i, j, hij, by simp [X, monomial_mul_monomial]⟩

/-- The monomial `xᵢⁱ` does not vanish in Bass's ring. -/
private theorem X_pow_self_notMem_bassIdeal (i : ℕ) : X i ^ i ∉ bassIdeal k := by
  rw [bassIdeal_eq_span_monomial, X_pow_eq_monomial, mem_ideal_span_monomial_image]
  intro h
  obtain ⟨s, hs, hle⟩ := h (Finsupp.single i i) (by simp)
  rcases hs with ⟨j, rfl⟩ | ⟨j, l, hjl, rfl⟩
  · have := Finsupp.single_le_iff.mp hle
    rw [Finsupp.single_apply] at this
    split_ifs at this <;> omega
  · have hj := hle j
    have hl := hle l
    simp only [Finsupp.add_apply, Finsupp.single_apply] at hj hl
    split_ifs at hj hl <;> omega

/-- Bass's ring is local: its variables are nilpotent. -/
instance : IsLocalRing (BassRing k) :=
  isLocalRing_quotient_of_le_idealOfVars
    ((bassIdeal_le_sq_idealOfVars k).trans (Ideal.pow_le_self two_ne_zero))
    fun i ↦ ⟨i + 2, Ideal.subset_span (Or.inl ⟨i, rfl⟩)⟩

/-- The maximal ideal of Bass's ring is generated by the classes of the variables. -/
theorem maximalIdeal_bassRing :
    maximalIdeal (BassRing k) = Ideal.span (Set.range (bassVar k)) := by
  rw [← eq_maximalIdeal (isMaximal_map_idealOfVars_quotient
      ((bassIdeal_le_sq_idealOfVars k).trans (Ideal.pow_le_self two_ne_zero))),
    Ideal.map_span, ← Set.range_comp]
  rfl

/-- Multiplying `xᵢ` by an element of the maximal ideal of Bass's ring gives a multiple of `xᵢ²`,
since `xᵢxⱼ = 0` for `j ≠ i`. -/
private theorem mul_bassVar_mem_span_sq {b : BassRing k} (hb : b ∈ maximalIdeal (BassRing k))
    (i : ℕ) : b * bassVar k i ∈ Ideal.span {bassVar k i ^ 2} := by
  have : maximalIdeal (BassRing k) ≤ (Ideal.span {bassVar k i ^ 2}).colon {bassVar k i} := by
    rw [maximalIdeal_bassRing, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    obtain rfl | hji := eq_or_ne j i
    · exact sq (bassVar k j) ▸ Ideal.mem_span_singleton_self _
    · rw [bassVar_mul_bassVar k hji]
      exact Ideal.zero_mem _
  simpa [Submodule.mem_colon_singleton] using this hb

/-- A product of `xᵢ` with `n` elements of the maximal ideal of Bass's ring is a multiple of
`xᵢ^{n+1}`. -/
private theorem bassVar_mul_prod_mem_span_pow (i : ℕ) {b : ℕ → BassRing k}
    (hb : ∀ l, b l ∈ maximalIdeal (BassRing k)) (n : ℕ) :
    bassVar k i * ((List.range n).map b).prod ∈ Ideal.span {bassVar k i ^ (n + 1)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp ih
    obtain ⟨d, hd⟩ := Ideal.mem_span_singleton'.mp (mul_bassVar_mem_span_sq k (hb n) i)
    refine Ideal.mem_span_singleton'.mpr ⟨c * d, ?_⟩
    rw [List.prod_range_succ, ← mul_assoc, ← hc]
    linear_combination (c * bassVar k i ^ n) * hd

/-- *isLeftTNilpotent_maximalIdeal_bassRing*: the maximal ideal of Bass's ring is T-nilpotent,
although it is not nilpotent. -/
theorem isLeftTNilpotent_maximalIdeal_bassRing :
    IsLeftTNilpotent (maximalIdeal (BassRing k) : Set (BassRing k)) := by
  -- Every element `a` of the maximal ideal is killed by any `N` further elements, for large `N`:
  -- `a` involves finitely many variables `xᵢ`, `i < N`, and `xᵢ` multiplied with `N` elements of
  -- the maximal ideal is a multiple of `xᵢ^{N+1} = 0`.
  have key (a : BassRing k) (ha : a ∈ maximalIdeal (BassRing k)) : ∃ N, ∀ n, N ≤ n →
      ∀ b : ℕ → BassRing k, (∀ l, b l ∈ maximalIdeal (BassRing k)) →
        a * ((List.range n).map b).prod = 0 := by
    rw [maximalIdeal_bassRing] at ha
    induction ha using Submodule.span_induction with
    | mem _ hx =>
      obtain ⟨i, rfl⟩ := hx
      refine ⟨i + 1, fun n hn b hb ↦ ?_⟩
      have h := bassVar_mul_prod_mem_span_pow k i hb n
      rwa [pow_eq_zero_of_le (by omega) (bassVar_pow k i), Ideal.span_singleton_eq_bot.mpr rfl,
        Ideal.mem_bot] at h
    | zero => exact ⟨0, fun _ _ _ _ ↦ zero_mul _⟩
    | add x y _ _ hx hy =>
      obtain ⟨N, hN⟩ := hx
      obtain ⟨M, hM⟩ := hy
      exact ⟨max N M, fun n hn b hb ↦ by
        rw [add_mul, hN n (le_of_max_le_left hn) b hb, hM n (le_of_max_le_right hn) b hb,
          add_zero]⟩
    | smul c x _ hx =>
      obtain ⟨N, hN⟩ := hx
      exact ⟨N, fun n hn b hb ↦ by rw [smul_eq_mul, mul_assoc, hN n hn b hb, mul_zero]⟩
  rw [isLeftTNilpotent_iff]
  intro a ha
  obtain ⟨N, hN⟩ := key (a 0) (ha 0)
  refine ⟨N + 1, ?_⟩
  rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map]
  exact hN N le_rfl _ fun l ↦ ha _

/-- Bass's ring is left perfect: it is local with T-nilpotent maximal ideal. -/
instance isLeftPerfectRing_bassRing : IsLeftPerfectRing (BassRing k) :=
  isLeftPerfectRing_iff_isLeftTNilpotent_maximalIdeal.mpr
    (isLeftTNilpotent_maximalIdeal_bassRing k)

/-- *isLeftPerfectRing_bassRing*: Bass's ring is left and right perfect. -/
example : IsLeftPerfectRing (BassRing k) ∧ IsLeftPerfectRing (BassRing k)ᵐᵒᵖ :=
  ⟨inferInstance, (RingEquiv.toOpposite (BassRing k)).isLeftPerfectRing⟩

/-- *not_isSemiprimaryRing_bassRing*: Bass's ring is not semiprimary, since its maximal ideal is
not nilpotent: for every `n`, the element `xₙⁿ` of its `n`-th power is nonzero. -/
example : ¬ IsSemiprimaryRing (BassRing k) := by
  rintro ⟨-, n, hn⟩
  rw [ringJacobson_eq_maximalIdeal] at hn
  have h := Ideal.pow_mem_pow ((maximalIdeal_bassRing k).ge (Ideal.subset_span ⟨n, rfl⟩)) n
  rw [hn, Submodule.zero_eq_bot, Ideal.mem_bot, ← map_pow, Ideal.Quotient.eq_zero_iff_mem] at h
  exact X_pow_self_notMem_bassIdeal k n h

/-- *not_isNoetherianRing_bassRing*: Bass's ring is not Noetherian. -/
example : ¬ IsNoetherianRing (BassRing k) :=
  not_isNoetherianRing_quotient_of_le_sq_idealOfVars (bassIdeal_le_sq_idealOfVars k)

/-- *wellFoundedLT_principal_bassRing*: Bass's ring satisfies the descending chain condition on
principal right ideals, which are its principal ideals as it is commutative, by Bass's Theorem P. -/
example : WellFoundedLT {I : Submodule (BassRing k)ᵐᵒᵖ (BassRing k) // I.IsPrincipal} :=
  ((isLeftPerfectRing_tfae (BassRing k)).out 1 7).mp (isLeftPerfectRing_bassRing k)

end BassRing

end TauCeti.LeftPerfectChecks

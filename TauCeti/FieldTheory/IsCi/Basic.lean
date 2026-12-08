/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial

/-!
# `C_i` fields

A field `F` is `C_i` when every homogeneous polynomial of positive degree `d` over `F` in more than
`dⁱ` variables has a nonzero zero. This is the property behind the Tsen–Lang theorem: finite
fields are `C₁`, and an extension of transcendence degree `t` of a `C_i` field is `C_{i+t}`. For
quadratic forms it bounds the dimension of anisotropic forms, which is how it enters the isotropy
of Pfister forms over henselian valued fields with residue field of finite transcendence degree.

## Main definitions and results

* `TauCeti.IsCi i F`: the field `F` is `C_i`.
* `TauCeti.IsCi.exists_ne_zero_eval_eq_zero`: the defining property for polynomials in any finite
  family of variables.
* `TauCeti.IsCi.mono`: a `C_i` field is `C_j` for every `j ≥ i`.
* `TauCeti.isCi_zero_iff`: a field is `C₀` exactly when it is algebraically closed.
* `TauCeti.IsCi.not_anisotropic`: over a `C_i` field, every quadratic form on a space of
  dimension greater than `2ⁱ` is isotropic.

The finite fields, which are `C₁` by the Chevalley–Warning theorem, are in
`TauCeti.FieldTheory.IsCi.Finite`.

## References

* R. Elman, N. Karpenko, A. Merkurjev, *The Algebraic and Geometric Theory of Quadratic Forms*,
  §97.
* S. Lang, *On quasi algebraic closure*, Ann. of Math. (2) **55** (1952), 373–390.
-/

public section

open MvPolynomial Module

namespace TauCeti

/-- A field is `C_i` when every homogeneous polynomial of positive degree `d` in more than `dⁱ`
variables has a nonzero zero (EKM, §97). -/
def IsCi (i : ℕ) (F : Type*) [Field F] : Prop :=
  ∀ (N d : ℕ) (f : MvPolynomial (Fin N) F), 0 < d → f.IsHomogeneous d → d ^ i < N →
    ∃ x : Fin N → F, x ≠ 0 ∧ eval x f = 0

variable {F : Type*} [Field F] {i j : ℕ}

/-- The defining property of a `C_i` field. -/
theorem isCi_iff : IsCi i F ↔ ∀ (N d : ℕ) (f : MvPolynomial (Fin N) F), 0 < d →
    f.IsHomogeneous d → d ^ i < N → ∃ x : Fin N → F, x ≠ 0 ∧ eval x f = 0 := Iff.rfl

/-- Over a `C_i` field, a homogeneous polynomial of positive degree `d` in a finite family of more
than `dⁱ` variables has a nonzero zero. -/
theorem IsCi.exists_ne_zero_eval_eq_zero (hF : IsCi i F) {σ : Type*} [Fintype σ] {d : ℕ}
    {f : MvPolynomial σ F} (hd : 0 < d) (hf : f.IsHomogeneous d) (hσ : d ^ i < Fintype.card σ) :
    ∃ x : σ → F, x ≠ 0 ∧ eval x f = 0 := by
  let e := Fintype.equivFin σ
  obtain ⟨y, hy0, hy⟩ := hF _ d (rename e f) hd hf.rename_isHomogeneous hσ
  refine ⟨y ∘ e, fun h0 ↦ hy0 ?_, by rwa [eval_rename] at hy⟩
  ext k
  simpa using congr_fun h0 (e.symm k)

/-- A `C_i` field is `C_j` for every `j ≥ i`, since `dⁱ ≤ dʲ` for `d ≥ 1`. -/
theorem IsCi.mono (hF : IsCi i F) (hij : i ≤ j) : IsCi j F :=
  fun _ _ _ hd hf hN ↦ hF _ _ _ hd hf ((Nat.pow_le_pow_right hd hij).trans_lt hN)

/-- Over an algebraically closed field, a homogeneous polynomial of positive degree in two
variables has a nonzero zero. -/
private theorem exists_ne_zero_eval_eq_zero_of_fin_two [IsAlgClosed F] {d : ℕ}
    {h : MvPolynomial (Fin 2) F} (hd : 0 < d) (hh : h.IsHomogeneous d) :
    ∃ x : Fin 2 → F, x ≠ 0 ∧ eval x h = 0 := by
  -- Dehomogenize at the second variable: `p t = h (t, 1)`.
  set p : Polynomial F := aeval ![Polynomial.X, 1] h with hp
  by_cases hdeg : p.degree = 0
  · -- `p` is a nonzero constant `c`, so `h = c Y^d` vanishes at `(1, 0)`.
    have hhc : h = C (p.coeff 0) * X 1 ^ d := by
      rw [← Polynomial.homogenize_eq_of_isHomogeneous hh hp.symm,
        Polynomial.eq_C_of_degree_eq_zero hdeg, Polynomial.homogenize_C, Polynomial.coeff_C_zero]
    refine ⟨![1, 0], fun h0 ↦ by simpa using congr_fun h0 0, ?_⟩
    simp [hhc, zero_pow hd.ne']
  · -- Otherwise `p` has a root `t`, and `h` vanishes at `(t, 1)`.
    obtain ⟨t, ht⟩ := IsAlgClosed.exists_root p hdeg
    refine ⟨![t, 1], fun h0 ↦ by simpa using congr_fun h0 1, ?_⟩
    have key := comp_aeval_apply (f := ![Polynomial.X, 1]) (Polynomial.aeval t) h
    rw [← hp, Polynomial.coe_aeval_eq_eval, ht.eq_zero] at key
    rw [key, ← aeval_eq_eval]
    congr 1
    ext k
    fin_cases k <;> simp

/-- An algebraically closed field is `C₀`. -/
theorem isCi_zero_of_isAlgClosed [IsAlgClosed F] : IsCi 0 F := by
  intro N d f hd hf hN
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 2 := ⟨N - 2, by simp at hN; omega⟩
  -- Restrict `f` to the plane spanned by the first two coordinates.
  let g : Fin (M + 2) → MvPolynomial (Fin 2) F := fun k ↦
    if k = 0 then X 0 else if k = 1 then X 1 else 0
  have hg : ∀ k, (g k).IsHomogeneous 1 := fun k ↦ by
    simp only [g]
    split_ifs
    exacts [isHomogeneous_X _ _, isHomogeneous_X _ _, isHomogeneous_zero _ _ _]
  obtain ⟨y, hy0, hy⟩ := exists_ne_zero_eval_eq_zero_of_fin_two hd (by
    simpa using hf.aeval g hg)
  refine ⟨fun k ↦ eval y (g k), fun h0 ↦ hy0 ?_, ?_⟩
  · ext k
    fin_cases k
    · simpa [g] using congr_fun h0 0
    · simpa [g] using congr_fun h0 1
  · rw [← hy]
    exact (comp_aeval_apply (f := g) (aeval y) f).symm

/-- A `C₀` field is algebraically closed: the homogenization of a monic irreducible polynomial
has a nonzero zero, and this zero cannot lie at infinity. -/
theorem IsCi.isAlgClosed (hF : IsCi 0 F) : IsAlgClosed F := by
  refine IsAlgClosed.of_exists_root F fun p hmonic hirr ↦ ?_
  obtain ⟨x, hx0, hx⟩ := hF 2 p.natDegree (p.homogenize p.natDegree) hirr.natDegree_pos
    (Polynomial.isHomogeneous_homogenize p) (by simp)
  by_cases h1 : x 1 = 0
  · -- At infinity the homogenization takes the value `(x 0) ^ n`, as `p` is monic.
    rw [← aeval_eq_eval, Polynomial.aeval_homogenize_of_eq_zero p _ x h1,
      Polynomial.coeff_natDegree, hmonic.leadingCoeff, map_one, one_mul,
      pow_eq_zero_iff hirr.natDegree_pos.ne'] at hx
    exact absurd (by ext k; fin_cases k <;> simp [hx, h1]) hx0
  · refine ⟨x 0 / x 1, ?_⟩
    rw [Polynomial.eval_homogenize le_rfl x h1] at hx
    exact (mul_eq_zero.mp hx).resolve_right (pow_ne_zero _ h1)

/-- A field is `C₀` exactly when it is algebraically closed. -/
theorem isCi_zero_iff : IsCi 0 F ↔ IsAlgClosed F :=
  ⟨IsCi.isAlgClosed, fun _ ↦ isCi_zero_of_isAlgClosed⟩

/-- Over a `C_i` field, a quadratic form on a space of dimension greater than `2ⁱ` is
isotropic. -/
theorem IsCi.not_anisotropic (hF : IsCi i F) {V : Type*} [AddCommGroup V] [Module F V]
    (Q : QuadraticForm F V) (hV : 2 ^ i < finrank F V) : ¬ Q.Anisotropic := by
  have : FiniteDimensional F V := Module.finite_of_finrank_pos ((Nat.zero_le _).trans_lt hV)
  let e := (Module.finBasis F V).equivFun
  obtain ⟨x, hx0, hx⟩ := hF.exists_ne_zero_eval_eq_zero two_pos
    (QuadraticMap.toMvPolynomial_isHomogeneous (Q.comp e.symm.toLinearMap)) (by simpa using hV)
  rw [QuadraticMap.eval_toMvPolynomial] at hx
  exact fun hQ ↦ hx0 (e.symm.injective (by simpa using hQ _ hx))

end TauCeti

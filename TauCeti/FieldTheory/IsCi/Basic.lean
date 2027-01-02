/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.Homogeneous.Anisotropic
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.Algebra.Polynomial.Homogenize.Evaluation
import TauCeti.LinearAlgebra.QuadraticForm.MvPolynomial
import TauCeti.RingTheory.MvPolynomial.CommonZero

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
* `TauCeti.IsCi.card_le_pow_of_anisotropic`: over a `C_i` field, an anisotropic form of degree
  `d ≥ 1` has at most `dⁱ` variables.
* `TauCeti.IsCi.mono`: a `C_i` field is `C_j` for every `j ≥ i`.
* `TauCeti.IsCi.of_ringEquiv`: a field isomorphic to a `C_i` field is `C_i`.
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

/-- Over a `C_i` field, an anisotropic form of degree `d ≥ 1` has at most `dⁱ` variables. -/
theorem IsCi.card_le_pow_of_anisotropic (hF : IsCi i F) {σ : Type*} [Fintype σ] {d : ℕ}
    (hd : 0 < d) {φ : MvPolynomial σ F} (hφ : φ.IsHomogeneous d) (ha : φ.Anisotropic) :
    Fintype.card σ ≤ d ^ i := by
  by_contra h
  obtain ⟨x, hx0, hx⟩ := hF.exists_ne_zero_eval_eq_zero hd hφ (not_le.mp h)
  exact hx0 (ha.eq_zero hx)

/-- A `C_i` field is `C_j` for every `j ≥ i`. -/
theorem IsCi.mono (hF : IsCi i F) (hij : i ≤ j) : IsCi j F :=
  fun _ _ _ hd hf hN ↦ hF _ _ _ hd hf ((Nat.pow_le_pow_right hd hij).trans_lt hN)

/-- A field isomorphic to a `C_i` field is `C_i`. -/
theorem IsCi.of_ringEquiv (hF : IsCi i F) {E : Type*} [Field E] (e : F ≃+* E) : IsCi i E := by
  intro N d f hd hf hN
  obtain ⟨x, hx0, hx⟩ := hF N d (map (e.symm : E →+* F) f) hd (hf.map _) hN
  refine ⟨e ∘ x, fun h ↦ hx0 (funext fun k ↦ by simpa using congrFun h k), ?_⟩
  have h := congrArg (e : F →+* E) hx
  rw [map_zero, eval₂_comp, ← eval_map, map_map] at h
  simpa using h

/-- An algebraically closed field is `C₀`. -/
theorem isCi_zero_of_isAlgClosed [IsAlgClosed F] : IsCi 0 F := by
  intro N d f hd hf hN
  obtain ⟨x, hx0, hx⟩ := exists_ne_zero_forall_aeval_eq_zero (K := F) (s := {f})
    (by simpa using hN) (by simpa using hf.constantCoeff_eq_zero hd.ne')
  exact ⟨x, hx0, by simpa [aeval_eq_eval] using hx f (Finset.mem_singleton_self f)⟩

/-- A `C₀` field is algebraically closed. -/
theorem IsCi.isAlgClosed (hF : IsCi 0 F) : IsAlgClosed F := by
  -- The homogenization of a monic irreducible polynomial has a nonzero zero, and this zero cannot
  -- lie at infinity.
  refine IsAlgClosed.of_exists_root F fun p hmonic hirr ↦ ?_
  obtain ⟨x, hx0, hx⟩ := hF 2 p.natDegree (p.homogenize p.natDegree) hirr.natDegree_pos
    (Polynomial.isHomogeneous_homogenize p) (by simp)
  by_cases h1 : x 1 = 0
  · -- At infinity the homogenization takes the value `(x 0) ^ n`, as `p` is monic.
    rw [← aeval_eq_eval, Polynomial.aeval_homogenize_of_eq_zero p _ x h1] at hx
    have hx0' : x 0 = 0 := by simpa [hmonic.leadingCoeff, hirr.natDegree_pos.ne'] using hx
    exact absurd (by ext k; fin_cases k <;> simp [hx0', h1]) hx0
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

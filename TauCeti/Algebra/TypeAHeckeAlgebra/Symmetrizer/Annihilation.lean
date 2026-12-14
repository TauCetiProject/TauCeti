/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.TypeAHeckeAlgebra.Symmetrizer.Basic

/-!
# Integral annihilation by parabolic symmetrizers

A weighted parabolic sum `C_J(a)` annihilates any element `x` satisfying
`T i * x = b • x` for one `i ∈ J`, provided `a * b = -1`. Pairing the terms indexed by
`w` and `w * s i` proves the identity over every commutative coefficient ring. In particular,
no cancellation of the difference of the two Hecke eigenvalues is needed.

Consequently the row symmetrizer and the opposite antisymmetrizer have zero product when their
parabolics share a simple generator, including at roots of unity and in characteristic two.
These identities are the local cancellation used in row/column dominance arguments for Hecke
Specht modules. The reversed statements follow from the reversal anti-involution.

## References

* R. Dipper and G. James, *Representations of Hecke algebras of general linear groups*,
  Proc. London Math. Soc. (3) 52 (1986), 20–52, Section 3.
* A. Mathas, *Iwahori–Hecke algebras and Schur algebras of the symmetric group*,
  University Lecture Series 15, AMS (1999), Chapter 3.
-/

public section

namespace TauCeti.TypeAHeckeAlgebra

open CoxeterSystem

variable {R : Type*} [CommRing R] {q : Rˣ} {n : ℕ}
variable {W : Type*} [Group W] (cs : CoxeterSystem (CoxeterMatrix.A (n - 1)) W)

private theorem weighted_pair_mul_eq_zero {a b : R} (hab : a * b = -1)
    {x : TypeAHeckeAlgebra R q n} {i : Fin (n - 1)} (hx : T q i * x = b • x)
    {w : W} (hw : ¬cs.IsRightDescent w i) :
    (a ^ cs.length w • Tw q cs w) * x +
      (a ^ cs.length (w * cs.simple i) • Tw q cs (w * cs.simple i)) * x = 0 := by
  rw [cs.not_isRightDescent_iff.mp hw, ← Tw_mul_T_of_not_isRightDescent cs hw]
  simp [mul_assoc, hx, smul_smul, pow_succ, hab]

/-- A weighted parabolic sum annihilates an opposite eigenvector of any one of its generators.
The relation `a * b = -1` suffices; neither weight has to be a distinct Hecke root. -/
theorem parabolicEigenSum_mul_eq_zero_of_T_mul_eq_smul
    {J : Set (Fin (n - 1))} [Finite (cs.parabolic J)] {a b : R}
    (hab : a * b = -1) {i : Fin (n - 1)} (hi : i ∈ J)
    {x : TypeAHeckeAlgebra R q n} (hx : T q i * x = b • x) :
    parabolicEigenSum cs J a * x = 0 := by
  classical
  let := Fintype.ofFinite (cs.parabolic J)
  let g : cs.parabolic J → cs.parabolic J :=
    fun w ↦ ⟨w * cs.simple i, mul_mem w.property (cs.simple_mem_parabolic hi)⟩
  have hgw (w : cs.parabolic J) : (g w : W) = w * cs.simple i := rfl
  have hg (w : cs.parabolic J) : g (g w) = w :=
    Subtype.ext (cs.simple_mul_simple_cancel_right i)
  have hpair (w : cs.parabolic J) :
      (a ^ cs.length w • Tw q cs w) * x +
        (a ^ cs.length (g w) • Tw q cs (g w)) * x = 0 := by
    rw [hgw]
    by_cases hw : cs.IsRightDescent (w : W) i
    · have h := weighted_pair_mul_eq_zero cs hab hx
        (cs.isRightDescent_iff_not_isRightDescent_mul.mp hw)
      simpa only [cs.simple_mul_simple_cancel_right, add_comm] using h
    · exact weighted_pair_mul_eq_zero cs hab hx hw
  rw [parabolicEigenSum_eq_sum, Finset.sum_mul]
  refine Finset.sum_ninvolution g hpair (fun w _ h ↦ ?_) (fun _ ↦ Finset.mem_univ _) hg
  exact cs.length_mul_simple_ne (w : W) i (congrArg cs.length (congrArg Subtype.val h))

/-- The right-handed annihilation identity for an opposite right eigenvector. -/
theorem mul_parabolicEigenSum_eq_zero_of_mul_T_eq_smul
    {J : Set (Fin (n - 1))} [Finite (cs.parabolic J)] {a b : R}
    (hab : a * b = -1) {i : Fin (n - 1)} (hi : i ∈ J)
    {x : TypeAHeckeAlgebra R q n} (hx : x * T q i = b • x) :
    x * parabolicEigenSum cs J a = 0 := by
  apply (reverse_involutive (q := q)).injective
  have hx' : T q i * reverse q x = b • reverse q x := by
    simpa only [reverse_mul, reverse_T, map_smul] using congrArg (reverse q) hx
  simpa only [reverse_mul, reverse_parabolicEigenSum, map_zero] using
    parabolicEigenSum_mul_eq_zero_of_T_mul_eq_smul cs hab hi hx'

/-- Oppositely weighted parabolic sums have zero product if they share a generator and the
second weight satisfies the Hecke quadratic. No scalar is inverted. -/
theorem parabolicEigenSum_mul_parabolicEigenSum_eq_zero
    {J K : Set (Fin (n - 1))} [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
    {a b : R} (hab : a * b = -1) (hb : b * b = ((q : R) - ↑q⁻¹) * b + 1)
    (hJK : (J ∩ K).Nonempty) :
    parabolicEigenSum (q := q) cs J a * parabolicEigenSum cs K b = 0 := by
  obtain ⟨i, hiJ, hiK⟩ := hJK
  exact parabolicEigenSum_mul_eq_zero_of_T_mul_eq_smul cs hab hiJ
    (T_mul_parabolicEigenSum cs K hb hiK)

/-- Opposite parabolic sums annihilate across a PBW element whenever it carries a generator
of the second parabolic to a generator of the first. This is the local double-coset
vanishing identity for row and column symmetrizers. -/
theorem parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_eq_zero
    {J K : Set (Fin (n - 1))} [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
    {a b : R} (hab : a * b = -1) (hb : b * b = ((q : R) - ↑q⁻¹) * b + 1)
    {w : W} {i j : Fin (n - 1)} (hi : i ∈ J) (hj : j ∈ K)
    (h : cs.simple i * w = w * cs.simple j) :
    parabolicEigenSum (q := q) cs J a * Tw q cs w * parabolicEigenSum cs K b = 0 := by
  rw [mul_assoc]
  apply parabolicEigenSum_mul_eq_zero_of_T_mul_eq_smul cs hab hi
  rw [← mul_assoc, T_mul_Tw_eq_Tw_mul_T cs h, mul_assoc,
    T_mul_parabolicEigenSum cs K hb hj, mul_smul_comm]

/-- A row symmetrizer and an antisymmetrizer annihilate across a PBW element that intertwines
one of their simple generators. The identity remains valid when `q = -q⁻¹`. -/
theorem parabolicEigenSum_q_mul_Tw_mul_neg_inv_eq_zero
    {J K : Set (Fin (n - 1))} [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
    {w : W} {i j : Fin (n - 1)} (hi : i ∈ J) (hj : j ∈ K)
    (h : cs.simple i * w = w * cs.simple j) :
    parabolicEigenSum (q := q) cs J (q : R) * Tw q cs w *
      parabolicEigenSum cs K (-(↑q⁻¹ : R)) = 0 := by
  apply parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_eq_zero cs (by simp) _ hi hj h
  simp [sub_mul]

/-- The reversed row/column vanishing identity, with the antisymmetrizer on the left. -/
theorem parabolicEigenSum_neg_inv_mul_Tw_mul_q_eq_zero
    {J K : Set (Fin (n - 1))} [Finite (cs.parabolic J)] [Finite (cs.parabolic K)]
    {w : W} {i j : Fin (n - 1)} (hi : i ∈ J) (hj : j ∈ K)
    (h : cs.simple i * w = w * cs.simple j) :
    parabolicEigenSum (q := q) cs J (-(↑q⁻¹ : R)) * Tw q cs w *
      parabolicEigenSum cs K (q : R) = 0 := by
  apply parabolicEigenSum_mul_Tw_mul_parabolicEigenSum_eq_zero cs (by simp) _ hi hj h
  simp [sub_mul]

end TauCeti.TypeAHeckeAlgebra

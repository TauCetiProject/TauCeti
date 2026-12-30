/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.QuadraticForm.Basic
public import Mathlib.Basic.Real.Basic
public import TauCeti.RingTheory.MvPolynomial.Dunkl.Pairing
import TauCeti.Analysis.Calculus.Dunkl.Kernel.Homogeneous
import TauCeti.RingTheory.MvPolynomial.Dunkl.Euler
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Positive definiteness of the Dunkl pairing

For real nonnegative multiplicity the Dunkl pairing gives an inner product on real
polynomials (see M. Rösler, *Dunkl operators: theory and applications*, §2.3).
`TauCeti.posDef_dunklPairing` proves positivity without a Gaussian integral.

Write `E` for the Dunkl Euler operator. In positive degree, induction makes
`[E p, p] = ∑ i, [Dᵢ p, Dᵢ p]` strictly positive for nonzero `p`. Thus `E` is invertible
in that degree. To treat an arbitrary polynomial of that degree it suffices to treat
`E p`. The Euler identity expresses `[E p, E p]` as a positive multiple of `[E p, p]`
plus nonnegative contributions of the same form for the reflection differences of `p`.
-/

public section

namespace TauCeti

open MvPolynomial

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {k : ℝ} {n : ℕ}

private theorem dunklPairing_dunklEuler_pos (hk : 0 ≤ k)
    (ih : ∀ q : MvPolynomial σ ℝ, q.IsHomogeneous n → q ≠ 0 → 0 < dunklPairing k q q)
    (p : MvPolynomial σ ℝ) (hp : p.IsHomogeneous (n + 1)) (hne : p ≠ 0) :
    0 < dunklPairing k (dunklEuler k p) p := by
  have hex : ∃ i, dunkl k i p ≠ 0 := by
    by_contra! h
    exact hne (eq_zero_of_forall_dunkl_eq_zero (k := k) hk hp n.succ_ne_zero h)
  simp only [dunklEuler_apply, map_sum, LinearMap.sum_apply, dunklPairing_X_mul_left]
  refine Finset.sum_pos' (fun i _ ↦ ?_) ?_
  · by_cases hi : dunkl k i p = 0
    · simp [hi]
    exact (ih _ (dunkl_isHomogeneous k i hp) hi).le
  · obtain ⟨i, hi⟩ := hex
    exact ⟨i, Finset.mem_univ _, ih _ (dunkl_isHomogeneous k i hp) hi⟩

private theorem exists_dunklEuler_eq_of_pos
    (h : ∀ q : MvPolynomial σ ℝ, q.IsHomogeneous n → q ≠ 0 →
      0 < dunklPairing k (dunklEuler k q) q)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous n) :
    ∃ q : MvPolynomial σ ℝ, q.IsHomogeneous n ∧ dunklEuler k q = p := by
  let V := homogeneousSubmodule σ ℝ n
  let E : Module.End ℝ V := (dunklEuler k).restrict fun _ hq ↦ dunklEuler_isHomogeneous k hq
  have hE (q : V) : (E q : MvPolynomial σ ℝ) = dunklEuler k q := by
    exact congrArg Subtype.val (LinearMap.restrict_apply _ q)
  have hinj : Function.Injective E := by
    intro x y he
    have hz : dunklEuler k (x.val - y.val) = 0 := by rw [map_sub, ← hE, ← hE, he, sub_self]
    apply Subtype.ext
    apply sub_eq_zero.mp
    by_contra hne
    have := h _ (V.sub_mem x.property y.property) hne
    simp [hz] at this
  obtain ⟨q, hq⟩ := LinearMap.surjective_of_injective hinj ⟨p, hp⟩
  exact ⟨q, q.property, by rw [← hE, hq]⟩

private theorem dunklPairing_dunklEuler_sub_swap_nonneg
    (h : ∀ q : MvPolynomial σ ℝ, q.IsHomogeneous n → q ≠ 0 →
      0 < dunklPairing k (dunklEuler k q) q)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous n) (i j : σ) :
    0 ≤ dunklPairing k (dunklEuler k p) (p - rename (Equiv.swap i j) p) := by
  let s := Equiv.swap i j
  by_cases he : p - rename s p = 0
  · rw [he, map_zero]
  have hpos := h _ (hp.sub hp.rename_isHomogeneous) he
  rw [map_sub (dunklEuler k), ← rename_dunklEuler] at hpos
  rw [map_sub (dunklPairing k), LinearMap.sub_apply] at hpos
  have hs : dunklPairing k (rename s (dunklEuler k p)) (p - rename s p) =
      -dunklPairing k (dunklEuler k p) (p - rename s p) := by
    rw [dunklPairing_rename_left, map_sub]
    rw [rename_rename, Equiv.symm_comp_self, rename_id, AlgHom.id_apply]
    rw [← map_neg, neg_sub]
    simp [s]
  rw [hs, sub_neg_eq_add] at hpos
  exact le_of_not_gt fun hneg ↦ (add_neg hneg hneg).not_ge hpos.le

private theorem dunklPairing_pos_of_isHomogeneous (hk : 0 ≤ k)
    {p : MvPolynomial σ ℝ} (hp : p.IsHomogeneous n) (hne : p ≠ 0) :
    0 < dunklPairing k p p := by
  induction n generalizing p with
  | zero =>
    have he := totalDegree_eq_zero_iff_eq_C.mp ((totalDegree_zero_iff_isHomogeneous σ).mpr hp)
    have hc : p.coeff 0 ≠ 0 := fun h ↦ hne (he.trans (by rw [h, C_0]))
    rw [he, dunklPairing_C_left, constantCoeff_C]
    exact mul_self_pos.mpr hc
  | succ n ih =>
    have h := dunklPairing_dunklEuler_pos hk (σ := σ) (n := n) (fun _ ↦ ih)
    obtain ⟨q, hq, rfl⟩ := exists_dunklEuler_eq_of_pos h hp
    have hne' : q ≠ 0 := fun he ↦ hne (by rw [he, map_zero])
    have he := congrArg (dunklPairing k (dunklEuler k q)) (two_smul_dunklEuler k hq)
    simp only [map_nsmul, map_add, map_smul, map_sum, smul_eq_mul] at he
    simp only [nsmul_eq_mul] at he
    have hs := Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
      Finset.sum_nonneg (s := Finset.univ) fun j _ ↦
        dunklPairing_dunklEuler_sub_swap_nonneg h hq i j
    have hpos := h q hq hne'
    apply pos_of_mul_pos_right _ (Nat.cast_nonneg (α := ℝ) 2)
    rw [he]
    exact add_pos_of_pos_of_nonneg (by positivity) (mul_nonneg hk hs)

/-- For nonnegative real multiplicity, the type-A Dunkl pairing is positive definite
on the entire polynomial space, including sums of terms of different degrees. -/
theorem posDef_dunklPairing (hk : 0 ≤ k) :
    (dunklPairing (σ := σ) k).toQuadraticMap.PosDef := by
  intro p hp
  rw [LinearMap.BilinMap.toQuadraticMap_apply]
  let q := fun i ↦ homogeneousComponent i p
  let S := Finset.range (p.totalDegree + 1)
  have hq (i) : (q i).IsHomogeneous i := homogeneousComponent_isHomogeneous _ _
  have he : ∑ i ∈ S, q i = p := sum_homogeneousComponent p
  have hex := Finset.exists_ne_zero_of_sum_ne_zero (he.trans_ne hp)
  calc
    0 < ∑ i ∈ S, dunklPairing k (q i) (q i) := by
      refine Finset.sum_pos' (fun i _ ↦ ?_) ?_
      · by_cases hi : q i = 0
        · simp [hi]
        exact (dunklPairing_pos_of_isHomogeneous hk (hq i) hi).le
      · obtain ⟨i, hi, hne⟩ := hex
        exact ⟨i, hi, dunklPairing_pos_of_isHomogeneous hk (hq i) hne⟩
    _ = dunklPairing k p p := by
      rw [← he, map_sum (dunklPairing k), LinearMap.sum_apply]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [map_sum, Finset.sum_eq_single_of_mem i hi fun j _ hji ↦
        dunklPairing_eq_zero_of_isHomogeneous k (hq i) (hq j) hji.symm]

end TauCeti

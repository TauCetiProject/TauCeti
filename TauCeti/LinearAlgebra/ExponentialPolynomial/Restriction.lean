/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExponentialPolynomial.PolynomialTail
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Determinants on invariant subspaces

Let `P` project onto a nonzero invariant subspace. Replace the action
on a complement by the identity. The determinant of the resulting
matrix is polynomial. On a subspace with a single weight, a contracting
weight would force the powers of that determinant to approach zero.
-/

public section

open Matrix Filter Set Topology

namespace TauCeti.ExponentialPolynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem pow_projection {P A : Matrix ι ι ℝ} (hp : P * P = P)
    (ha : P * A * P = A * P) (n : ℕ) :
    (A * P + (1 - P)) ^ n = A ^ n * P + (1 - P) := by
  let B := A * P + (1 - P)
  have he : P * B = A * P := by
    rw [show B = _ from rfl, mul_add, ← mul_assoc, ha, mul_sub, mul_one, hp, sub_self, add_zero]
  have he' : (1 - P) * B = 1 - P := by
    rw [sub_mul, one_mul, he]
    exact add_sub_cancel_left _ _
  induction n with
  | zero => rw [pow_zero, pow_zero, one_mul, add_sub_cancel]
  | succ n ih =>
    rw [pow_succ, ih, add_mul, mul_assoc, he, he', ← mul_assoc, pow_succ]

private theorem pow_weight {P A a s : Matrix ι ι ℝ} {r : ℝ}
    (ha : A = a * s) (hc : Commute s A) (hs : s * P = r • P) (n : ℕ) :
    A ^ n * P = (r ^ n) • (a ^ n * P) := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      _ = a * (A ^ n * (s * P)) := by
        rw [pow_succ' A, ← mul_assoc (A ^ n), ← (hc.pow_right n).eq, ← mul_assoc,
          ← mul_assoc, ← ha]
      _ = _ := by
        rw [hs, Matrix.mul_smul, ih, Matrix.mul_smul, Matrix.mul_smul, ← mul_assoc,
          ← pow_succ', smul_smul, ← pow_succ']

private theorem det_one_sub_eq_zero {P : Matrix ι ι ℝ} (hp : P * P = P) (hne : P ≠ 0) :
    (1 - P).det = 0 := by
  by_contra h
  have hi := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h)
  exact hne (hi.mul_left_cancel (by rw [sub_mul, one_mul, hp, sub_self, mul_zero]))

private theorem ge_one_of_det {P A s : Matrix ι ι ℝ} {r : ℝ}
    (hp : P * P = P) (hne : P ≠ 0) (hA : P * A * P = A * P)
    (a : GeneralLinearGroup ι ℝ) (ha : A = a.val * s) (hc : Commute s A)
    (hs : s * P = r • P) (hr : 0 < r) {K : Set (GeneralLinearGroup ι ℝ)}
    (hk : IsCompact K) (hk' : ∀ n : ℕ, a ^ n ∈ K)
    (hd : 1 ≤ |(A * P + (1 - P)).det|) : 1 ≤ r := by
  by_contra! h
  have : FirstCountableTopology (Matrix ι ι ℝ) :=
    inferInstanceAs (FirstCountableTopology (ι → ι → ℝ))
  have hv (n : ℕ) : a.val ^ n ∈ Units.val '' K :=
    ⟨_, hk' n, Units.val_pow_eq_pow_val _ _⟩
  obtain ⟨x, _, φ, hφ, hlim⟩ := (hk.image Units.continuous_val).tendsto_subseq hv
  have hx : Tendsto (fun n ↦ a.val ^ φ n) atTop (𝓝 x) := hlim
  have ht : Tendsto (fun n ↦ (A * P + (1 - P)) ^ φ n) atTop (𝓝 (1 - P)) := by
    have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one hr.le h).comp hφ.tendsto_atTop
    have hmul := (hz.smul (hx.mul_const P)).add_const (1 - P)
    simpa only [pow_projection hp hA, pow_weight ha hc hs, Function.comp_def, zero_smul,
      zero_add] using hmul
  have hdet : Continuous (fun B : Matrix ι ι ℝ ↦ |B.det|) :=
    continuous_id.matrix_det.abs
  have he : 1 ≤ |(1 - P).det| := by
    apply ge_of_tendsto ((hdet.tendsto _).comp ht)
    filter_upwards with n
    simp only [Function.comp_apply, Matrix.det_pow, abs_pow]
    exact one_le_pow₀ hd
  rw [det_one_sub_eq_zero hp hne, abs_zero] at he
  exact zero_lt_one.not_ge he

omit [DecidableEq ι] in
private theorem exists_projection (W : Submodule ℝ (ι → ℝ)) (hne : W ≠ ⊥) :
    ∃ P : Matrix ι ι ℝ, P * P = P ∧ P ≠ 0 ∧
      (∀ v, P *ᵥ v ∈ W) ∧ ∀ v ∈ W, P *ᵥ v = v := by
  classical
  obtain ⟨L, hL⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let P := LinearMap.toMatrix' (W.subtype ∘ₗ L)
  have hmem (v : ι → ℝ) : P *ᵥ v ∈ W := by
    rw [show P = _ from rfl, LinearMap.toMatrix'_mulVec]
    exact (L v).property
  have hfix (v : ι → ℝ) (hv : v ∈ W) : P *ᵥ v = v := by
    rw [show P = _ from rfl, LinearMap.toMatrix'_mulVec]
    exact congrArg Subtype.val (LinearMap.congr_fun hL (⟨v, hv⟩ : W))
  refine ⟨P, Matrix.ext_iff_mulVec.mpr fun v ↦ ?_, ?_, hmem, hfix⟩
  · rw [← Matrix.mulVec_mulVec]
    exact hfix _ (hmem v)
  · obtain ⟨v, hv, hv'⟩ := (Submodule.ne_bot_iff W).mp hne
    intro hp
    apply hv'
    rw [← hfix v hv, hp, Matrix.zero_mulVec]

variable {T : ℝ} {R a s : ℝ → GeneralLinearGroup ι ℝ}

/-- Every common scalar on a nonzero invariant subspace is at least
one for all sufficiently large times. -/
theorem eventually_weight_ge_one (hp : ∀ i j, OnTail T (fun t ↦ (R t).val i j))
    (h0 : R T = 1) (hprod : ∀ t ≥ T, R t = a t * s t)
    (hc : ∀ t ≥ T, ∃ K : Set (GeneralLinearGroup ι ℝ), IsCompact K ∧
      ∀ n : ℤ, a t ^ n ∈ K)
    (hr : ∀ t ≥ T, Commute (s t) (R t))
    (W : Submodule ℝ (ι → ℝ)) (hne : W ≠ ⊥) (r : ℝ → ℝ)
    (hinv : ∀ t ≥ T, ∀ v ∈ W, (R t).val *ᵥ v ∈ W)
    (hweight : ∀ t ≥ T, ∀ v ∈ W, (s t).val *ᵥ v = r t • v)
    (hpos : ∀ t ≥ T, 0 < r t) : ∀ᶠ t in atTop, 1 ≤ r t := by
  obtain ⟨P, hid, hne, hw, hfix⟩ := exists_projection W hne
  let B := fun t ↦ (R t).val * P + (1 - P)
  have hB (i j : ι) : OnTail T (fun t ↦ B t i j) := by
    have hm := OnTail.matrix_mul (A := fun t ↦ (R t).val) (B := fun _ ↦ P)
      hp (fun _ _ ↦ OnTail.const _ _) i j
    obtain ⟨p, he⟩ := hm
    refine ⟨p + Polynomial.C ((1 - P) i j), fun t ht ↦ ?_⟩
    simp only [B, Matrix.add_apply, he t ht, Polynomial.eval_add, Polynomial.eval_C]
  have he : (B T).det = 1 := by simp [B, h0]
  have hd := (OnTail.det (A := B) hB).eventually_abs_ge_one he
  filter_upwards [eventually_ge_atTop T, hd] with t ht hdet
  obtain ⟨K, hk, hk'⟩ := hc t ht
  refine ge_one_of_det hid hne ?_ (a t) (congrArg Units.val (hprod t ht))
    ((hr t ht).map (Units.coeHom _)) ?_ (hpos t ht) hk ?_ hdet
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    simp only [← Matrix.mulVec_mulVec]
    exact hfix _ (hinv _ ht _ (hw v))
  · apply Matrix.ext_iff_mulVec.mpr
    intro v
    rw [← Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    exact hweight _ ht _ (hw v)
  · exact fun n ↦ by simpa using hk' n

end TauCeti.ExponentialPolynomial

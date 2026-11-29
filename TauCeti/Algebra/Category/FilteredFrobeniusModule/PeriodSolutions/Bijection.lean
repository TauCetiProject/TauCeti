/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.TransferInstance
public import Mathlib.Algebra.Module.TransferInstance
public import Mathlib.FieldTheory.IntermediateField.Basic
public import Mathlib.RingTheory.Valuation.Integers
public import TauCeti.Algebra.Category.FilteredFrobeniusModule.PeriodSolutions.Basic
public import TauCeti.RingTheory.AdicCompletion.Finite
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.IntegralClosure.Basic
public import TauCeti.RingTheory.WittVector.PadicInt
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Valuation.Integral

/-!
# Fontaine's period solutions: Hensel lifting and bijection for algebraic extensions

Let `k` be a perfect field of characteristic `p`, `W(k) = WittVector p k`, `K = Frac W(k)`,
`E` an algebraic field extension of `K` equipped with a valuation `v` extending `(p)` with
`0 < v p < 1`, and `0 ≤ r < p - 1`. Let `M` be a generating `p`-torsion filtered Frobenius module
over `(W(k), σ, p)` supported in `[0, r]` with filtered basis `b` and permitted lift `Λhat`.

This module establishes surjectivity (and hence bijectivity) of
`ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` by reducing a finite datum to a
finite subextension `E₁ / K`, identifying `v.integer ∩ E₁` with the complete DVR
`integralClosure W(k) E₁`, and running multivariable Hensel iteration. It then defines
`ExactPeriodSolutions.equivHom` and transports the `ZMod p`-vector space structure from
`M ⟶ A(E)` to `Ĵ(M, Λhat, E)`.

## Main definitions

* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.equivHom`: Fontaine's bijection
  `Ĵ(M, Λhat, E) ≃ (M ⟶ A(E))`.
* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.addCommGroup`,
  `ExactPeriodSolutions.zmodModule`, and `ExactPeriodSolutions.linearEquivHom`: the transported
  `ZMod p`-vector space structure on `Ĵ(M, Λhat, E)` (note: addition is *not* coordinatewise
  in `v.integer`).

## Main results

* `TauCeti.FilteredFrobeniusModule.ExactPeriodSolutions.toHom_surjective` and
  `ExactPeriodSolutions.toHom_bijective`: surjectivity and bijectivity of `toHom` whenever `E / K`
  is algebraic.

## References

* J.-M. Fontaine, *Schémas propres et lisses sur Z*, Proceedings of the Indo-French Conference on
  Geometry (Bombay, 1989), Hindustan Book Agency (1993), §§3.3–3.4, pp. 8–10.
-/

public section

open CategoryTheory

namespace TauCeti.FilteredFrobeniusModule

/-! ### Hensel lifting in a complete DVR -/

section HenselCompleteDVR

private theorem mem_maximalIdeal_pow_iff_dvd_pow {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] {ϖ : O₁} (hϖ : Irreducible ϖ) (n : ℕ) (x : O₁) :
    x ∈ IsLocalRing.maximalIdeal O₁ ^ n ↔ ϖ ^ n ∣ x := by
  rw [hϖ.maximalIdeal_eq, Ideal.span_singleton_pow, Ideal.mem_span_singleton]

private theorem mul_pow_dvd_of_mem_maximalIdeal_pow {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] {p e w m : ℕ} {ϖ : O₁} (hϖ : Irreducible ϖ) {u_p : O₁ˣ}
    (hp_fac : (p : O₁) = u_p * ϖ ^ e) {y : O₁}
    (hy : y ∈ IsLocalRing.maximalIdeal O₁ ^ (e * w + m)) :
    ∃ q ∈ IsLocalRing.maximalIdeal O₁ ^ m, (-(p : O₁)) ^ w * q = y := by
  rw [mem_maximalIdeal_pow_iff_dvd_pow hϖ] at hy
  obtain ⟨c, rfl⟩ := hy
  refine ⟨(-((u_p⁻¹ : O₁ˣ) : O₁)) ^ w * ϖ ^ m * c, ?_, ?_⟩
  · rw [mem_maximalIdeal_pow_iff_dvd_pow hϖ]
    exact ⟨(-((u_p⁻¹ : O₁ˣ) : O₁)) ^ w * c, by ring⟩
  · have h1 : -(p : O₁) * -((u_p⁻¹ : O₁ˣ) : O₁) = ϖ ^ e := by
      rw [neg_mul_neg, hp_fac, mul_right_comm, Units.mul_inv, one_mul]
    calc (-(p : O₁)) ^ w * ((-((u_p⁻¹ : O₁ˣ) : O₁)) ^ w * ϖ ^ m * c)
        = (-(p : O₁) * -((u_p⁻¹ : O₁ˣ) : O₁)) ^ w * (ϖ ^ m * c) := by rw [mul_pow]; ring
      _ = (ϖ ^ e) ^ w * (ϖ ^ m * c) := by rw [h1]
      _ = ϖ ^ (e * w + m) * c := by rw [← pow_mul, ← mul_assoc, ← pow_add]

private theorem hensel_delta_exp {p r w e m₀ n : ℕ} [hp : Fact p.Prime]
    (hw : w ≤ r) (hm0 : e * r < (p - 1) * m₀) :
    e * w + m₀ + n + 1 ≤ p * (m₀ + n) := by
  have h1 : e * w + 1 ≤ (p - 1) * m₀ := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left e hw) hm0
  have h2 : n ≤ p * n := Nat.le_mul_of_pos_left n hp.out.pos
  zify [hp.out.one_le] at h1 h2 ⊢
  nlinarith

private theorem hensel_cross_exp {p r w e m₀ n k ν : ℕ} [hp : Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) (hw : w ≤ r) (hm0 : e * r < (p - 1) * m₀)
    (hkp : k ≤ p - 1) (hν : e * w ≤ p * ν) :
    e * w + m₀ + n + 1 ≤ e + k * ν + (p - k) * (m₀ + n) := by
  have h_step1 : e * w + 1 ≤ e + (p - 1) * ν := by
    refine Nat.lt_of_mul_lt_mul_left (a := p) ?_
    zify [hp.out.one_le] at he hw hr hν ⊢
    nlinarith [show (w : ℤ) + 2 ≤ p by omega]
  have h_step2 : e * w + 1 ≤ (p - 1) * (m₀ + n) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_left e hw)
      (hm0.trans_le (Nat.mul_le_mul_left _ (Nat.le_add_right m₀ n)))
  have hmul : (p - 1) * (e * w + 1) ≤ (p - 1) * (e + k * ν + (p - 1 - k) * (m₀ + n)) := by
    zify [hp.out.one_le, hkp] at he h_step1 h_step2 ⊢
    nlinarith [show (0 : ℤ) ≤ e from by positivity, show (0 : ℤ) ≤ k from by positivity,
      show (0 : ℤ) ≤ (p : ℤ) - 1 - k from by omega]
  have hle : e * w + 1 ≤ e + k * ν + (p - 1 - k) * (m₀ + n) :=
    Nat.le_of_mul_le_mul_left hmul (Nat.sub_pos_of_lt hp.out.one_lt)
  have hpk : p - k = (p - 1 - k) + 1 := by omega
  rw [hpk, add_mul, one_mul]
  omega

private theorem hensel_cross_mem {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] {p r w e m₀ n : ℕ} [hp : Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) (hw : w ≤ r) (hm0 : e * r < (p - 1) * m₀) {ϖ : O₁} (hϖ : Irreducible ϖ)
    {u_p : O₁ˣ} (hp_fac : (p : O₁) = u_p * ϖ ^ e) {z q δ : O₁}
    (hz : z ^ p = (-(p : O₁)) ^ w * q)
    (hδ : δ ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n)) :
    (z + δ) ^ p - z ^ p ∈ IsLocalRing.maximalIdeal O₁ ^ (e * w + m₀ + n + 1) := by
  have hpow : (z + δ) ^ p - z ^ p = δ ^ p +
      ∑ k ∈ Finset.Ioo 0 p,
        (p : O₁) * (z ^ k * δ ^ (p - k) * ((p.choose k / p : ℕ) : O₁)) := by
    rw [add_pow_prime_eq' hp.out z δ, add_assoc, add_sub_cancel_left, Finset.mul_sum]
  rw [hpow]
  have hδp : δ ^ p ∈ IsLocalRing.maximalIdeal O₁ ^ ((m₀ + n) * p) := by
    rw [pow_mul]
    exact Ideal.pow_mem_pow hδ p
  have hδ_mem : δ ^ p ∈ IsLocalRing.maximalIdeal O₁ ^ (e * w + m₀ + n + 1) :=
    Ideal.pow_le_pow_right ((hensel_delta_exp hw hm0).trans_eq (mul_comm _ _)) hδp
  refine add_mem hδ_mem (Ideal.sum_mem _ fun k hk => ?_)
  obtain ⟨hk0, hkp⟩ := Finset.mem_Ioo.1 hk
  have hp_mem : (p : O₁) ∈ IsLocalRing.maximalIdeal O₁ ^ e := by
    rw [mem_maximalIdeal_pow_iff_dvd_pow hϖ]
    exact ⟨u_p, by rw [hp_fac, mul_comm]⟩
  by_cases hz0 : z = 0
  · subst hz0; simp [hk0.ne']
  · obtain ⟨ν, u_z, rfl⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hz0 hϖ
    have hν_ew : e * w ≤ p * ν := by
      have hdvd : ϖ ^ (e * w) ∣ (-(p : O₁)) ^ w * q := by
        rw [hp_fac, neg_mul_eq_neg_mul, mul_pow, ← pow_mul]
        exact dvd_mul_of_dvd_left (dvd_mul_left _ _) q
      rw [← hz, mul_pow, ← pow_mul] at hdvd
      have hunit : IsUnit ((u_z : O₁) ^ p) := (u_z ^ p).isUnit
      have hdvd' : ϖ ^ (e * w) ∣ ϖ ^ (ν * p) := hunit.dvd_mul_left.mp hdvd
      exact ((pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).1 hdvd').trans_eq (mul_comm ν p)
    have hz_mem : ((u_z : O₁) * ϖ ^ ν) ^ k ∈ IsLocalRing.maximalIdeal O₁ ^ (k * ν) := by
      rw [mem_maximalIdeal_pow_iff_dvd_pow hϖ, mul_pow, ← pow_mul, mul_comm ν k]
      exact dvd_mul_left _ _
    have hδpk : δ ^ (p - k) ∈ IsLocalRing.maximalIdeal O₁ ^ ((p - k) * (m₀ + n)) := by
      rw [mul_comm, pow_mul]
      exact Ideal.pow_mem_pow hδ (p - k)
    have hprod : (p : O₁) * (((u_z : O₁) * ϖ ^ ν) ^ k * δ ^ (p - k)) ∈
        IsLocalRing.maximalIdeal O₁ ^ (e + k * ν + (p - k) * (m₀ + n)) := by
      rw [add_assoc, pow_add, pow_add]
      exact Ideal.mul_mem_mul hp_mem (Ideal.mul_mem_mul hz_mem hδpk)
    have hmem' := Ideal.mul_mem_right ((p.choose k / p : ℕ) : O₁) _ hprod
    rw [mul_assoc] at hmem'
    exact Ideal.pow_le_pow_right
      (hensel_cross_exp hr he hw hm0 (Nat.le_pred_of_lt hkp) hν_ew) hmem'

private structure HenselState {O₁ : Type*} [CommRing O₁] (p e m₀ d : ℕ)
    (weight : Fin d → ℕ) (Amat : Matrix (Fin d) (Fin d) O₁) (n : ℕ) [IsLocalRing O₁] where
  z : Fin d → O₁
  q : Fin d → O₁
  hz : ∀ t, z t ^ p = (-(p : O₁)) ^ weight t * q t
  hu : ∀ t, (∑ s, Amat s t * z s) - q t ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n)

private theorem exists_transpose_mulVec_eq_neg {O₁ : Type*} [CommRing O₁] {d : ℕ}
    {Amat : Matrix (Fin d) (Fin d) O₁} (hAmat : IsUnit Amat.det)
    {I : Ideal O₁} {u : Fin d → O₁} (hu : ∀ t, u t ∈ I) :
    ∃ δ : Fin d → O₁, (∀ t, δ t ∈ I) ∧ (∀ t, ∑ s, Amat s t * δ s = -u t) := by
  have hAT : IsUnit Amat.transpose.det := by rw [Matrix.det_transpose]; exact hAmat
  refine ⟨-(Amat.transpose⁻¹.mulVec u), fun t => ?_, fun t => ?_⟩
  · change -(∑ s, Amat.transpose⁻¹ t s * u s) ∈ I
    exact neg_mem (Ideal.sum_mem _ fun s _ => Ideal.mul_mem_left _ _ (hu s))
  · have hvec : Amat.transpose.mulVec (-(Amat.transpose⁻¹.mulVec u)) = -u := by
      rw [Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hAT,
        Matrix.one_mulVec]
    have ht := congrFun hvec t
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Pi.neg_apply] at ht
    exact ht

private theorem henselStep_err {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] {p r e m₀ n : ℕ} [hp : Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) {w : ℕ} (hw : w ≤ r) (hm0 : e * r < (p - 1) * m₀) {ϖ : O₁}
    (hϖ : Irreducible ϖ) {u_p : O₁ˣ} (hp_fac : (p : O₁) = u_p * ϖ ^ e) {z q δ : O₁}
    (hz : z ^ p = (-(p : O₁)) ^ w * q)
    (hδ : δ ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n)) :
    ∃ err ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n + 1),
      (-(p : O₁)) ^ w * err = (z + δ) ^ p - z ^ p := by
  have hmem :
      (z + δ) ^ p - z ^ p ∈ IsLocalRing.maximalIdeal O₁ ^ (e * w + (m₀ + n + 1)) := by
    rw [← add_assoc, ← add_assoc]
    exact hensel_cross_mem hr he hw hm0 hϖ hp_fac hz hδ
  exact mul_pow_dvd_of_mem_maximalIdeal_pow (m := m₀ + n + 1) hϖ hp_fac hmem

private theorem henselStep_spec {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] {p r e m₀ d : ℕ} [hp : Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) {weight : Fin d → ℕ} (hw : ∀ t, weight t ≤ r)
    (hm0 : e * r < (p - 1) * m₀) {ϖ : O₁} (hϖ : Irreducible ϖ) {u_p : O₁ˣ}
    (hp_fac : (p : O₁) = u_p * ϖ ^ e) {Amat : Matrix (Fin d) (Fin d) O₁}
    (hAmat : IsUnit Amat.det) {n : ℕ} (st : HenselState p e m₀ d weight Amat n) :
    ∃ z' q' : Fin d → O₁,
      (∀ t, z' t ^ p = (-(p : O₁)) ^ weight t * q' t) ∧
      (∀ t, (∑ s, Amat s t * z' s) - q' t ∈
        IsLocalRing.maximalIdeal O₁ ^ (m₀ + (n + 1))) ∧
      (∀ t, z' t - st.z t ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n)) := by
  obtain ⟨δ, hδ_mem, hAδ⟩ := exists_transpose_mulVec_eq_neg hAmat st.hu
  have herr : ∀ t, ∃ err ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n + 1),
      (-(p : O₁)) ^ weight t * err = (st.z t + δ t) ^ p - st.z t ^ p := fun t =>
    henselStep_err hr he (hw t) hm0 hϖ hp_fac (st.hz t) (hδ_mem t)
  choose err herr_mem herr_eq using herr
  refine ⟨fun t => st.z t + δ t, fun t => st.q t + err t,
    fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [mul_add, ← st.hz t, herr_eq t]
    abel
  · have hsub : (∑ s, Amat s t * (st.z s + δ s)) - (st.q t + err t) = -err t := by
      rw [show (∑ s, Amat s t * (st.z s + δ s)) =
          (∑ s, Amat s t * st.z s) + (∑ s, Amat s t * δ s) by
        simp only [mul_add, Finset.sum_add_distrib]]
      rw [hAδ t]
      abel
    have herr_mem' : err t ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + (n + 1)) := by
      rw [← add_assoc]
      exact herr_mem t
    rw [hsub]
    exact neg_mem herr_mem'
  · rw [add_sub_cancel_left]
    exact hδ_mem t

private noncomputable def henselStep {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] {p r e m₀ d : ℕ} [hp : Fact p.Prime] (hr : r + 1 < p)
    (he : 1 ≤ e) {weight : Fin d → ℕ} (hw : ∀ t, weight t ≤ r)
    (hm0 : e * r < (p - 1) * m₀) {ϖ : O₁} (hϖ : Irreducible ϖ) {u_p : O₁ˣ}
    (hp_fac : (p : O₁) = u_p * ϖ ^ e) {Amat : Matrix (Fin d) (Fin d) O₁}
    (hAmat : IsUnit Amat.det) {n : ℕ} (st : HenselState p e m₀ d weight Amat n) :
    { st' : HenselState p e m₀ d weight Amat (n + 1) //
      ∀ t, st'.z t - st.z t ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n) } := by
  choose z' q' hz' hq' hsub using henselStep_spec hr he hw hm0 hϖ hp_fac hAmat st
  exact ⟨⟨z', q', hz', hq'⟩, hsub⟩

private theorem exists_exact_lift_of_isAdicComplete {O₁ : Type*} [CommRing O₁] [IsDomain O₁]
    [IsDiscreteValuationRing O₁] [IsAdicComplete (IsLocalRing.maximalIdeal O₁) O₁]
    {p r e m₀ d : ℕ} [hp : Fact p.Prime] (hr : r + 1 < p) (he : 1 ≤ e)
    {weight : Fin d → ℕ} (hw : ∀ t, weight t ≤ r) (hm0 : e * r < (p - 1) * m₀) {ϖ : O₁}
    (hϖ : Irreducible ϖ) {u_p : O₁ˣ} (hp_fac : (p : O₁) = u_p * ϖ ^ e)
    {Amat : Matrix (Fin d) (Fin d) O₁} (hAmat : IsUnit Amat.det) (z₀ q₀ : Fin d → O₁)
    (hz₀ : ∀ t, z₀ t ^ p = (-(p : O₁)) ^ weight t * q₀ t)
    (hu₀ : ∀ t, (∑ s, Amat s t * z₀ s) - q₀ t ∈ IsLocalRing.maximalIdeal O₁ ^ m₀) :
    ∃ z : Fin d → O₁, (∀ t, z t - z₀ t ∈ IsLocalRing.maximalIdeal O₁ ^ m₀) ∧
      (∀ t, z t ^ p = (-(p : O₁)) ^ weight t * ∑ s, Amat s t * z s) := by
  let init : HenselState p e m₀ d weight Amat 0 :=
    ⟨z₀, q₀, hz₀, fun t => by simpa using hu₀ t⟩
  let seq : ∀ n, HenselState p e m₀ d weight Amat n := fun n =>
    Nat.rec init (fun _ st => (henselStep hr he hw hm0 hϖ hp_fac hAmat st).val) n
  have hstep : ∀ n t,
      (seq (n + 1)).z t - (seq n).z t ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + n) :=
    fun n t => (henselStep hr he hw hm0 hϖ hp_fac hAmat (seq n)).property t
  have hcauchy : ∀ {m n}, m ≤ n → ∀ (t : Fin d),
      (seq n).z t - (seq m).z t ∈ IsLocalRing.maximalIdeal O₁ ^ (m₀ + m) := by
    intro m n hmn t
    refine Nat.le_induction (by simp) (fun k _ ih => ?_) n hmn
    have hsub : (seq (k + 1)).z t - (seq m).z t =
        ((seq (k + 1)).z t - (seq k).z t) + ((seq k).z t - (seq m).z t) := by ring
    rw [hsub]
    exact add_mem (Ideal.pow_le_pow_right (by omega) (hstep k t)) ih
  have hlim_ex : ∀ t : Fin d, ∃ z_t : O₁, ∀ m : ℕ,
      (seq m).z t ≡ z_t
        [SMOD (IsLocalRing.maximalIdeal O₁ ^ m • ⊤ : Submodule O₁ O₁)] := by
    intro t
    refine IsPrecomplete.prec' (fun n => (seq n).z t) fun {m n} hmn => ?_
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top]
    have hmem := Ideal.pow_le_pow_right (Nat.le_add_left m m₀) (hcauchy hmn t)
    exact neg_mem_iff.1 (by simpa using hmem)
  choose zLim hzLim using hlim_ex
  have hzLim_mem : ∀ m t, zLim t - (seq m).z t ∈ IsLocalRing.maximalIdeal O₁ ^ m := by
    intro m t
    have h := hzLim t m
    rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top] at h
    simpa using neg_mem h
  refine ⟨zLim, fun t => ?_, fun t => ?_⟩
  · have h1 : zLim t - (seq m₀).z t ∈ IsLocalRing.maximalIdeal O₁ ^ m₀ := hzLim_mem m₀ t
    have h2 : (seq m₀).z t - z₀ t ∈ IsLocalRing.maximalIdeal O₁ ^ m₀ := by
      simpa [seq, init] using hcauchy (Nat.zero_le m₀) t
    have hsum : zLim t - z₀ t = (zLim t - (seq m₀).z t) + ((seq m₀).z t - z₀ t) := by ring
    exact hsum ▸ add_mem h1 h2
  · rw [← sub_eq_zero]
    refine IsHausdorff.haus' (I := IsLocalRing.maximalIdeal O₁) _ fun n => ?_
    rw [SModEq.zero, smul_eq_mul, Ideal.mul_top, ← Ideal.Quotient.eq_zero_iff_mem]
    let π := Ideal.Quotient.mk (IsLocalRing.maximalIdeal O₁ ^ n)
    have hz_eq : ∀ s, π (zLim s) = π ((seq n).z s) := fun s =>
      Ideal.Quotient.eq.2 (hzLim_mem n s)
    have hu_eq : π ((∑ s, Amat s t * (seq n).z s) - (seq n).q t) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.2
        (Ideal.pow_le_pow_right (Nat.le_add_left n m₀) ((seq n).hu t))
    calc π (zLim t ^ p - (-(p : O₁)) ^ weight t * ∑ s, Amat s t * zLim s)
        = π (zLim t) ^ p - π (-(p : O₁)) ^ weight t * ∑ s, π (Amat s t) * π (zLim s) := by
          simp [map_sub, map_pow, map_mul, map_sum]
      _ = π ((seq n).z t) ^ p -
            π (-(p : O₁)) ^ weight t * ∑ s, π (Amat s t) * π ((seq n).z s) := by
          simp_rw [hz_eq]
      _ = π ((seq n).z t ^ p - (-(p : O₁)) ^ weight t * ∑ s, Amat s t * (seq n).z s) := by
          simp [map_sub, map_pow, map_mul, map_sum]
      _ = π ((-(p : O₁)) ^ weight t * (seq n).q t -
            (-(p : O₁)) ^ weight t * ∑ s, Amat s t * (seq n).z s) := by
          rw [(seq n).hz t]
      _ = -π (-(p : O₁)) ^ weight t * π ((∑ s, Amat s t * (seq n).z s) - (seq n).q t) := by
          rw [← mul_sub]; simp [map_sub, map_mul, map_pow]; ring
      _ = 0 := by rw [hu_eq, mul_zero]

end HenselCompleteDVR

/-! ### Integral closure DVR vs. valuation ring on finite subextensions -/

section ValuationDVRHelpers

private theorem algebraMap_wittVector_eq {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type*} [Field K] [Algebra (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [Algebra (WittVector p k) E₁]
    [IsScalarTower (WittVector p k) K E₁] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    (w : WittVector p k) :
    E₁.val (algebraMap (WittVector p k) E₁ w) = (f w : E) := by
  rw [IsScalarTower.algebraMap_apply (WittVector p k) K E₁ w, hf w]
  exact IntermediateField.coe_algebraMap_apply E₁ (algebraMap (WittVector p k) K w)

private theorem mem_integralClosure_of_mem_integers {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type*} [Field K] [Algebra (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [Algebra (WittVector p k) E₁]
    [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {x : E₁} (hx : x ∈ integralClosure (WittVector p k) E₁) :
    x ∈ (v.comap E₁.val).integer := by
  obtain ⟨P, hP, hPx⟩ := hx
  have hP_eval : (P.map f).eval₂ v.integer.subtype (E₁.val x) = 0 := by
    rw [Polynomial.eval₂_map]
    have hcomp :
        v.integer.subtype.comp f = E₁.val.toRingHom.comp (algebraMap (WittVector p k) E₁) := by
      ext w
      exact (algebraMap_wittVector_eq E₁ f hf w).symm
    rw [hcomp]
    have h_ev :=
      (Polynomial.hom_eval₂ P (algebraMap (WittVector p k) E₁) E₁.val.toRingHom x).symm
    rw [hPx, map_zero] at h_ev
    exact h_ev
  exact (Valuation.integer.integers v).mem_of_integral ⟨P.map f, hP.map f, hP_eval⟩

private theorem valuation_eq_one_of_isUnit {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type*} [Field K] [Algebra (WittVector p k) K]
    {E : Type*} [Field E] [Algebra K E] (E₁ : IntermediateField K E)
    [Algebra (WittVector p k) E₁] [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    (u : (integralClosure (WittVector p k) E₁)ˣ) :
    v (E₁.val ((u : integralClosure (WittVector p k) E₁) : E₁)) = 1 := by
  have hu1 : v (E₁.val ((u : integralClosure (WittVector p k) E₁) : E₁)) ≤ 1 :=
    mem_integralClosure_of_mem_integers E₁ f hf
      (u : integralClosure (WittVector p k) E₁).property
  have hu2 : v (E₁.val (((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
      integralClosure (WittVector p k) E₁) : E₁)) ≤ 1 :=
    mem_integralClosure_of_mem_integers E₁ f hf
      ((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
        integralClosure (WittVector p k) E₁).property
  have hmul :
      E₁.val ((u : integralClosure (WittVector p k) E₁) : E₁) *
        E₁.val (((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
          integralClosure (WittVector p k) E₁) : E₁) = 1 := by
    rw [← map_mul]
    exact congrArg E₁.val (congrArg Subtype.val
      (show (u : integralClosure (WittVector p k) E₁) *
        ((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
          integralClosure (WittVector p k) E₁) = 1 by simp))
  refine le_antisymm hu1 ?_
  by_contra! hlt
  have hprod : v (E₁.val ((u : integralClosure (WittVector p k) E₁) : E₁)) *
      v (E₁.val (((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
        integralClosure (WittVector p k) E₁) : E₁)) < 1 :=
    calc v (E₁.val ((u : integralClosure (WittVector p k) E₁) : E₁)) *
            v (E₁.val (((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
              integralClosure (WittVector p k) E₁) : E₁))
        ≤ v (E₁.val ((u : integralClosure (WittVector p k) E₁) : E₁)) * 1 :=
          mul_le_mul_of_nonneg_left hu2 zero_le
      _ < 1 := by simpa using hlt
  rw [← map_mul, hmul, map_one] at hprod
  exact lt_irrefl 1 hprod

private theorem not_isUnit_prime_of_valuation_lt_one {p : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    {E : Type*} [Field E] [Algebra K E] (E₁ : IntermediateField K E)
    [Algebra (WittVector p k) E₁] [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hp1 : v (p : E) < 1) (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w)) :
    ¬ IsUnit (p : integralClosure (WittVector p k) E₁) := by
  rintro ⟨u, hu⟩
  have hu1 : v (E₁.val ((((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
      integralClosure (WittVector p k) E₁) : E₁))) ≤ 1 :=
    mem_integralClosure_of_mem_integers E₁ f hf
      ((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
        integralClosure (WittVector p k) E₁).property
  have hmul : (p : E₁) * (((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
      integralClosure (WittVector p k) E₁) : E₁) = 1 := by
    have h1 : (p : integralClosure (WittVector p k) E₁) *
        ((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
          integralClosure (WittVector p k) E₁) = 1 := by
      rw [← hu]; simp
    simpa using congrArg (fun z : integralClosure (WittVector p k) E₁ => (z : E₁)) h1
  have hv1 : (1 : Γ₀) < 1 := by
    calc (1 : Γ₀) = v (E₁.val 1) := by simp
      _ = v (p : E) * v (E₁.val (((u⁻¹ : (integralClosure (WittVector p k) E₁)ˣ) :
            integralClosure (WittVector p k) E₁) : E₁)) := by
          rw [← hmul, map_mul]
          simp
      _ ≤ v (p : E) * 1 := mul_le_mul_of_nonneg_left hu1 zero_le
      _ < 1 := by simpa using hp1
  exact lt_irrefl 1 hv1

private theorem mem_integralClosure_iff_mem_integers {p : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [FiniteDimensional K E₁]
    [Algebra (WittVector p k) E₁] [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {x : E₁} :
    x ∈ integralClosure (WittVector p k) E₁ ↔ x ∈ (v.comap E₁.val).integer := by
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k) := by
    rw [(WittVector.irreducible p).maximalIdeal_eq]
    exact WittVector.isAdicCompleteIdealSpanP
  refine ⟨mem_integralClosure_of_mem_integers E₁ f hf, fun hx => ?_⟩
  by_contra hnot
  have hx0 : x ≠ 0 := fun h0 => hnot (h0 ▸ zero_mem _)
  let O₁ := integralClosure (WittVector p k) E₁
  have _ : IsDiscreteValuationRing O₁ :=
    TauCeti.integralClosure.isDiscreteValuationRing (WittVector p k) K E₁
  have _ : IsFractionRing O₁ E₁ :=
    _root_.integralClosure.isFractionRing_of_finite_extension K E₁
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible O₁
  obtain ⟨a, b, hb0, hxab⟩ := IsFractionRing.div_surjective (A := O₁) x
  have hb0' : b ≠ 0 := nonZeroDivisors.ne_zero hb0
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_div] at hxab
    exact hx0 hxab.symm
  obtain ⟨i, u_a, ha⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible ha0 hϖ
  obtain ⟨j, u_b, hb⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hb0' hϖ
  have hij : i < j := by
    by_contra! hji
    have hmem :
        x = algebraMap O₁ E₁ ((u_a : O₁) * ((u_b⁻¹ : O₁ˣ) : O₁) * ϖ ^ (i - j)) := by
      have hb_ne : algebraMap O₁ E₁ b ≠ 0 :=
        IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb0
      rw [← hxab, div_eq_iff hb_ne, ← map_mul]
      congr 1
      rw [ha, hb]
      calc (u_a : O₁) * ϖ ^ i = (u_a : O₁) * (ϖ ^ (i - j) * ϖ ^ j) := by
            rw [← pow_add, Nat.sub_add_cancel hji]
        _ = ((u_a : O₁) * ((u_b⁻¹ : O₁ˣ) : O₁) * ϖ ^ (i - j)) *
              ((u_b : O₁) * ϖ ^ j) := by
            have hu : ((u_b⁻¹ : O₁ˣ) : O₁) * (u_b : O₁) = 1 := by simp
            calc (u_a : O₁) * (ϖ ^ (i - j) * ϖ ^ j)
                = (u_a : O₁) * (((u_b⁻¹ : O₁ˣ) : O₁) * (u_b : O₁)) *
                    ϖ ^ (i - j) * ϖ ^ j := by
                  rw [hu, mul_one]; ring
              _ = ((u_a : O₁) * ((u_b⁻¹ : O₁ˣ) : O₁) * ϖ ^ (i - j)) *
                    ((u_b : O₁) * ϖ ^ j) := by ring
    exact hnot (hmem ▸ ((u_a : O₁) * ((u_b⁻¹ : O₁ˣ) : O₁) * ϖ ^ (i - j)).property)
  have hpO0 : (p : O₁) ≠ 0 := by
    intro hpz
    have : (p : E₁) = 0 := by simpa using congrArg (algebraMap O₁ E₁) hpz
    exact hp0 (by simpa using congrArg E₁.val this)
  obtain ⟨e, u_p, hp_fac⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hpO0 hϖ
  let m := j - i
  have hm : 1 ≤ m := Nat.sub_pos_of_lt hij
  let y : O₁ := (u_b : O₁) * ((u_a⁻¹ : O₁ˣ) : O₁) * ϖ ^ m
  have hy_inv : algebraMap O₁ E₁ y = x⁻¹ := by
    have ha_ne : algebraMap O₁ E₁ a ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero ha0)
    rw [← hxab, inv_div, eq_div_iff ha_ne, ← map_mul]
    congr 1
    rw [ha, hb]
    calc y * ((u_a : O₁) * ϖ ^ i)
        = (u_b : O₁) * (((u_a⁻¹ : O₁ˣ) : O₁) * (u_a : O₁)) * ϖ ^ m * ϖ ^ i := by
          dsimp [y]; ring
      _ = (u_b : O₁) * (ϖ ^ m * ϖ ^ i) := by
          have hu : ((u_a⁻¹ : O₁ˣ) : O₁) * (u_a : O₁) = 1 := by simp
          rw [hu, mul_one]; ring
      _ = (u_b : O₁) * ϖ ^ j := by
          rw [← pow_add, Nat.sub_add_cancel hij.le]
  let w : O₁ˣ := (u_b * u_a⁻¹) ^ e * (u_p⁻¹) ^ m
  have hye : y ^ e = (w : O₁) * (p : O₁) ^ m := by
    dsimp [y, w]
    rw [hp_fac]
    have h1 : ϖ ^ (m * e) = ϖ ^ (e * m) := by rw [mul_comm]
    calc ((u_b : O₁) * ((u_a⁻¹ : O₁ˣ) : O₁) * ϖ ^ m) ^ e
        = ((u_b * u_a⁻¹ : O₁ˣ) : O₁) ^ e * (ϖ ^ m) ^ e := by simp [mul_pow]
      _ = ((u_b * u_a⁻¹ : O₁ˣ) : O₁) ^ e *
            (((u_p⁻¹ : O₁ˣ) : O₁) ^ m * (u_p : O₁) ^ m) * ϖ ^ (e * m) := by
          have hu : ((u_p⁻¹ : O₁ˣ) : O₁) ^ m * (u_p : O₁) ^ m = 1 := by
            rw [← mul_pow]; simp
          rw [hu, mul_one, ← pow_mul, h1]
      _ = ((w : O₁ˣ) : O₁) * ((u_p : O₁) * ϖ ^ e) ^ m := by
          simp only [w, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
          ring
  have hvw : v (E₁.val ((w : O₁) : E₁)) = 1 :=
    valuation_eq_one_of_isUnit E₁ f hf w
  have hv_inv_pow : v (E₁.val x⁻¹) ^ e < 1 := by
    let ψ : O₁ →+* E := E₁.val.toRingHom.comp (algebraMap O₁ E₁)
    have hvw' : v (ψ (w : O₁)) = 1 := hvw
    rw [← map_pow, ← map_pow E₁.val, ← hy_inv, ← map_pow (algebraMap O₁ E₁), hye]
    change v (ψ ((w : O₁) * (p : O₁) ^ m)) < 1
    rw [map_mul, map_mul, hvw', one_mul]
    simp only [ψ, map_pow, map_natCast]
    exact pow_lt_one₀ zero_le hp1 (Nat.ne_zero_of_lt hm)
  have hv_inv : v (E₁.val x⁻¹) < 1 := by
    by_contra! hge
    exact hv_inv_pow.not_ge (one_le_pow₀ hge)
  have h1 : (1 : Γ₀) < 1 := by
    have hxmul : E₁.val x * E₁.val x⁻¹ = 1 := by
      rw [← map_mul, mul_inv_cancel₀ hx0, map_one]
    calc (1 : Γ₀) = v (E₁.val x * E₁.val x⁻¹) := by rw [hxmul, map_one]
      _ = v (E₁.val x) * v (E₁.val x⁻¹) := map_mul _ _ _
      _ ≤ 1 * v (E₁.val x⁻¹) := mul_le_mul_of_nonneg_right hx zero_le
      _ < 1 := by simpa using hv_inv
  exact lt_irrefl 1 h1

private theorem valuation_pow_e_eq_p_pow_addVal {p e n : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    {K : Type*} [Field K] [Algebra (WittVector p k) K]
    {E : Type*} [Field E] [Algebra K E] (E₁ : IntermediateField K E)
    [Algebra (WittVector p k) E₁] [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {ϖ : integralClosure (WittVector p k) E₁}
    {u_p u : (integralClosure (WittVector p k) E₁)ˣ}
    {y : integralClosure (WittVector p k) E₁}
    (hp_fac : (p : integralClosure (WittVector p k) E₁) = (u_p : _) * ϖ ^ e)
    (hy : y = (u : _) * ϖ ^ n) :
    v (E₁.val (y : E₁)) ^ e = v (p : E) ^ n := by
  let O₁ := integralClosure (WittVector p k) E₁
  let w : O₁ˣ := u ^ e * u_p⁻¹ ^ n
  have hye : y ^ e = (w : O₁) * (p : O₁) ^ n := by
    rw [hy, hp_fac]
    have h1 : ϖ ^ (n * e) = ϖ ^ (e * n) := by rw [mul_comm]
    calc ((u : O₁) * ϖ ^ n) ^ e = (u : O₁) ^ e * (ϖ ^ n) ^ e := mul_pow _ _ _
      _ = (u : O₁) ^ e *
            (((u_p⁻¹ : O₁ˣ) : O₁) ^ n * (u_p : O₁) ^ n) * ϖ ^ (e * n) := by
          have hu : ((u_p⁻¹ : O₁ˣ) : O₁) ^ n * (u_p : O₁) ^ n = 1 := by
            rw [← mul_pow]; simp
          rw [hu, mul_one, ← pow_mul, h1]
      _ = (w : O₁) * ((u_p : O₁) * ϖ ^ e) ^ n := by
          simp only [w, Units.val_mul, Units.val_pow_eq_pow_val, mul_pow, ← pow_mul]
          ring
  have hvw : v (E₁.val ((w : O₁) : E₁)) = 1 :=
    valuation_eq_one_of_isUnit E₁ f hf w
  let ψ : O₁ →+* E := E₁.val.toRingHom.comp (algebraMap O₁ E₁)
  have hvw' : v (ψ (w : O₁)) = 1 := hvw
  have hy_pow : v (E₁.val (y : E₁)) ^ e = v (ψ (y ^ e)) := by
    rw [← map_pow, ← map_pow E₁.val]
    change v (E₁.val ((algebraMap O₁ E₁ y) ^ e)) = v (E₁.val (algebraMap O₁ E₁ (y ^ e)))
    rw [← map_pow (algebraMap O₁ E₁) y e]
  rw [hy_pow, hye, map_mul, map_mul, hvw', one_mul]
  simp only [ψ, map_pow, map_natCast]

private theorem mem_periodIdeal_iff_mem_maximalIdeal_pow {p r e : ℕ} [hp : Fact p.Prime]
    {k : Type*} [Field k] {K : Type*} [Field K]
    [Algebra (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [Algebra (WittVector p k) E₁]
    [IsScalarTower (WittVector p k) K E₁]
    {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀}
    (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    [IsDiscreteValuationRing (integralClosure (WittVector p k) E₁)]
    {ϖ : integralClosure (WittVector p k) E₁} (hϖ : Irreducible ϖ)
    {u_p : (integralClosure (WittVector p k) E₁)ˣ}
    (hp_fac : (p : integralClosure (WittVector p k) E₁) = (u_p : _) * ϖ ^ e)
    (he : 1 ≤ e) (x : integralClosure (WittVector p k) E₁) :
    v (E₁.val (x : E₁)) ^ (p - 1) < v (p : E) ^ r ↔
      x ∈ IsLocalRing.maximalIdeal (integralClosure (WittVector p k) E₁) ^
        ((e * r) / (p - 1) + 1) := by
  let m₀ := (e * r) / (p - 1) + 1
  have hp_pos : 0 < v (p : E) := pos_iff_ne_zero.2 (v.ne_zero_iff.2 hp0)
  have hm0_lt : e * r < (p - 1) * m₀ :=
    Nat.lt_mul_div_succ (e * r) (Nat.sub_pos_of_lt hp.out.one_lt)
  have hm0_iff : ∀ n : ℕ, e * r < n * (p - 1) ↔ m₀ ≤ n := by
    intro n
    constructor
    · intro hn
      by_contra! hlt
      have hle : n ≤ (e * r) / (p - 1) := Nat.le_of_lt_succ hlt
      have : n * (p - 1) ≤ (e * r) / (p - 1) * (p - 1) := Nat.mul_le_mul_right _ hle
      exact hn.not_ge (this.trans (Nat.div_mul_le_self _ _))
    · intro hn
      have hmul : (p - 1) * m₀ ≤ (p - 1) * n := Nat.mul_le_mul_left _ hn
      have hlt := hm0_lt.trans_le hmul
      rwa [mul_comm (p - 1) n] at hlt
  by_cases hx0 : x = 0
  · subst hx0
    simp [zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), pow_pos hp_pos]
  · obtain ⟨n, u, rfl⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hx0 hϖ
    have hve := valuation_pow_e_eq_p_pow_addVal (n := n) (u := u) E₁ f hf hp_fac rfl
    have he_pos : e ≠ 0 := by omega
    rw [← pow_lt_pow_iff_left₀ zero_le zero_le he_pos, ← pow_mul, mul_comm (p - 1) e, pow_mul,
      hve, ← pow_mul, ← pow_mul, pow_lt_pow_iff_right_of_lt_one₀ hp_pos hp1,
      mem_maximalIdeal_pow_iff_dvd_pow hϖ]
    constructor
    · intro hlt
      rw [mul_comm r e, hm0_iff n] at hlt
      have hle : m₀ ≤ n := hlt
      exact ⟨u * ϖ ^ (n - m₀), by rw [mul_left_comm, ← pow_add, Nat.add_sub_cancel' hle]⟩
    · rintro ⟨c, hc⟩
      have hdvd : ϖ ^ m₀ ∣ ϖ ^ n :=
        u.isUnit.dvd_mul_left.mp ⟨c, by rw [← hc]⟩
      have hle : m₀ ≤ n := (pow_dvd_pow_iff hϖ.ne_zero hϖ.not_isUnit).1 hdvd
      rw [mul_comm r e]
      exact (hm0_iff n).2 hle

end ValuationDVRHelpers

/-! ### Existence for algebraic `E / K`, bijection `equivHom`, and `ZMod p`-structure -/

section ExistenceAndEquiv

private theorem exists_exact_lift_finite {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    (E₁ : IntermediateField K E) [FiniteDimensional K E₁] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0)
    (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {d : ℕ} {weight : Fin d → ℕ} (hw : ∀ t, weight t ≤ r)
    {Λhat : Matrix (Fin d) (Fin d) v.integer} (hΛ : IsUnit Λhat.det)
    (x₀ q₀ : Fin d → v.integer)
    (hx₀ : ∀ t, x₀ t ^ p = (-(p : v.integer)) ^ weight t * q₀ t)
    (hu₀ : ∀ t, (∑ s, Λhat s t * x₀ s) - q₀ t ∈ v.periodIdeal p r)
    (hx₀_E₁ : ∀ t, (x₀ t : E) ∈ E₁) (hq₀_E₁ : ∀ t, (q₀ t : E) ∈ E₁)
    (hΛ_E₁ : ∀ s t, (Λhat s t : E) ∈ E₁) :
    ∃ x : ExactPeriodSolutions v p weight Λhat,
      ∀ t, Ideal.Quotient.mk (v.periodIdeal p r) (x.val t) =
        Ideal.Quotient.mk (v.periodIdeal p r) (x₀ t) := by
  let _ : Algebra (WittVector p k) E₁ := Algebra.compHom E₁ (algebraMap (WittVector p k) K)
  have _ : IsScalarTower (WittVector p k) K E₁ := IsScalarTower.of_algebraMap_eq' rfl
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal (WittVector p k)) (WittVector p k) := by
    rw [(WittVector.irreducible p).maximalIdeal_eq]
    exact WittVector.isAdicCompleteIdealSpanP
  let O₁ := integralClosure (WittVector p k) E₁
  have _ : IsDiscreteValuationRing O₁ :=
    TauCeti.integralClosure.isDiscreteValuationRing (WittVector p k) K E₁
  have _ : Module.Finite (WittVector p k) O₁ :=
    TauCeti.IsIntegralClosure.finite_of_isAdicComplete (WittVector p k) K E₁ O₁
  have _ : IsAdicComplete (IsLocalRing.maximalIdeal O₁) O₁ :=
    _root_.IsAdicComplete.of_finite_of_isLocalRing (WittVector p k) O₁
  obtain ⟨ϖ, hϖ⟩ := _root_.IsDiscreteValuationRing.exists_irreducible O₁
  have hpO0 : (p : O₁) ≠ 0 := by
    intro hpz
    have : (p : E₁) = 0 := by simpa using congrArg (algebraMap O₁ E₁) hpz
    exact hp0 (by simpa using congrArg E₁.val this)
  have hpO_nu : ¬ IsUnit (p : O₁) :=
    not_isUnit_prime_of_valuation_lt_one E₁ hp1 f hf
  obtain ⟨e, u_p, hp_fac⟩ := _root_.IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hpO0 hϖ
  have he : 1 ≤ e := by
    by_contra! he0
    rw [Nat.lt_one_iff.1 he0, pow_zero, mul_one] at hp_fac
    exact hpO_nu (hp_fac ▸ u_p.isUnit)
  have hm0_lt : e * r < (p - 1) * ((e * r) / (p - 1) + 1) :=
    Nat.lt_mul_div_succ (e * r) (Nat.sub_pos_of_lt hp.out.one_lt)
  let toO₁ : ∀ y : v.integer, (y : E) ∈ E₁ → O₁ := fun y hy =>
    ⟨⟨(y : E), hy⟩, (mem_integralClosure_iff_mem_integers E₁ hp0 hp1 f hf).2 y.property⟩
  let z₀O : Fin d → O₁ := fun t => toO₁ (x₀ t) (hx₀_E₁ t)
  let q₀O : Fin d → O₁ := fun t => toO₁ (q₀ t) (hq₀_E₁ t)
  let Amat : Matrix (Fin d) (Fin d) O₁ := fun s t => toO₁ (Λhat s t) (hΛ_E₁ s t)
  let ψ : O₁ →+* E := E₁.val.toRingHom.comp (algebraMap O₁ E₁)
  have hdet_eq : E₁.val ((Amat.det : O₁) : E₁) = (Λhat.det : E) := by
    change ψ Amat.det = v.integer.subtype Λhat.det
    rw [RingHom.map_det ψ Amat, RingHom.map_det v.integer.subtype Λhat]
    have hmat : ψ.mapMatrix Amat = v.integer.subtype.mapMatrix Λhat := by
      ext s t
      rfl
    rw [hmat]
  have hΛ_mul : (Λhat.det : v.integer) * ((hΛ.unit⁻¹ : v.integerˣ) : v.integer) = 1 := by
    have h := congrArg Units.val (mul_inv_cancel hΛ.unit)
    rwa [Units.val_mul, IsUnit.unit_spec, Units.val_one] at h
  have hΛ_mul_coe : (Λhat.det : E) * (((hΛ.unit⁻¹ : v.integerˣ) : v.integer) : E) = 1 := by
    have h := congrArg (fun z : v.integer => (z : E)) hΛ_mul
    push_cast at h
    exact h
  have hdet_inv : ((hΛ.unit⁻¹ : v.integerˣ) : E) ∈ E₁ := by
    let detE₁ : E₁ := (Amat.det : O₁)
    have hinv : E₁.val (detE₁⁻¹) = (((hΛ.unit⁻¹ : v.integerˣ) : v.integer) : E) := by
      rw [map_inv₀, hdet_eq]
      exact inv_eq_of_mul_eq_one_right hΛ_mul_coe
    rw [← hinv]
    exact (detE₁⁻¹).property
  have hAmat : IsUnit Amat.det := by
    let invO : O₁ := toO₁ ((hΛ.unit⁻¹ : v.integerˣ) : v.integer) hdet_inv
    refine isUnit_iff_exists_inv.2 ⟨invO, Subtype.ext (Subtype.ext ?_)⟩
    change E₁.val ((Amat.det : O₁) : E₁) * E₁.val ((invO : O₁) : E₁) = E₁.val 1
    rw [hdet_eq, map_one]
    exact hΛ_mul_coe
  have hψ_inj : Function.Injective ψ :=
    E₁.val.injective.comp (Subtype.coe_injective)
  have hz₀ : ∀ t, z₀O t ^ p = (-(p : O₁)) ^ weight t * q₀O t := fun t => by
    refine hψ_inj ?_
    have h := congrArg (fun z : v.integer => (z : E)) (hx₀ t)
    have hA : ∀ y hy, ψ (toO₁ y hy) = (y : E) := fun _ _ => rfl
    simp only [map_pow, map_mul, map_neg, map_natCast] at h ⊢
    simpa [z₀O, q₀O, hA] using h
  have hu₀O : ∀ t, (∑ s, Amat s t * z₀O s) - q₀O t ∈
      IsLocalRing.maximalIdeal O₁ ^ ((e * r) / (p - 1) + 1) := fun t => by
    rw [← mem_periodIdeal_iff_mem_maximalIdeal_pow E₁ hp0 hp1 f hf hϖ hp_fac he]
    have hval : E₁.val (((∑ s, Amat s t * z₀O s) - q₀O t : O₁) : E₁) =
        (((∑ s, Λhat s t * x₀ s) - q₀ t : v.integer) : E) := by
      simp [Amat, z₀O, q₀O, toO₁, Subring.coe_mul]
    rw [hval]
    exact (v.mem_periodIdeal hp0).1 (hu₀ t)
  obtain ⟨zLim, hzLim_sub, hzLim_eq⟩ := exists_exact_lift_of_isAdicComplete hr he hw hm0_lt hϖ
    hp_fac hAmat z₀O q₀O hz₀ hu₀O
  refine ⟨⟨fun t => ⟨ψ (zLim t),
      mem_integralClosure_of_mem_integers E₁ f hf (zLim t).property⟩,
    fun t => ?_⟩, fun t => ?_⟩
  · refine Subtype.ext ?_
    have h := congrArg ψ (hzLim_eq t)
    have hA : ∀ s t, ψ (Amat s t) = (Λhat s t : E) := fun _ _ => rfl
    simp only [map_pow, map_mul, map_neg, map_natCast, map_sum, hA] at h
    push_cast
    exact h
  · rw [v.periodTruncation_mk_eq_mk_iff hp0]
    have hsub :
        ((⟨ψ (zLim t), mem_integralClosure_of_mem_integers E₁ f hf (zLim t).property⟩ :
          v.integer) : E) - (x₀ t : E) =
          E₁.val (((zLim t - z₀O t : O₁) : E₁)) := by
      simp [ψ, z₀O, toO₁]
    rw [hsub]
    exact (mem_periodIdeal_iff_mem_maximalIdeal_pow E₁ hp0 hp1 f hf hϖ hp_fac he _).2
      (hzLim_sub t)

/-- Surjectivity of `ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` whenever `E` is
an algebraic extension of `K = Frac W(k)`. -/
theorem ExactPeriodSolutions.toHom_surjective {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat) :
    Function.Surjective (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift) := by
  classical
  intro g
  let tuple := homEquivTuple v hp0 hp1 hr f b g
  have hx₀_ex : ∀ t, ∃ x₀ : v.integer,
      v (x₀ : E) ^ p ≤ v (p : E) ^ b.weight t ∧
        Ideal.Quotient.mk (v.periodIdeal p r) x₀ = tuple.val t := fun t =>
    v.mem_periodFiltration.1 (tuple.mem_fil t)
  choose x₀ hx₀_val hx₀_mk using hx₀_ex
  have hq₀_ex : ∀ t, ∃ q₀ : v.integer,
      (-(p : v.integer)) ^ b.weight t * q₀ = x₀ t ^ p := fun t => by
    have hdvd : (-(p : v.integer)) ^ b.weight t ∣ x₀ t ^ p := by
      refine (Valuation.integer.integers v).dvd_of_le ?_
      simpa [Algebra.algebraMap_ofSubsemiring_apply, map_pow, Valuation.map_neg, map_natCast] using
        hx₀_val t
    obtain ⟨q₀, hq₀⟩ := hdvd
    exact ⟨q₀, hq₀.symm⟩
  choose q₀ hq₀_eq using hq₀_ex
  have hu₀ : ∀ t, (∑ s, Λhat s t * x₀ s) - q₀ t ∈ v.periodIdeal p r := fun t => by
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, map_sum]
    have hphi := tuple.phi_eq t
    have hmem : x₀ t ∈ v.periodFiltrationIdeal p (b.weight t) :=
      v.mem_periodFiltrationIdeal.2 (hx₀_val t)
    have hfro := v.periodFrobenius_eq_mk hp0 hp1 hr (b.weight_le t) hmem
      (a := ⟨tuple.val t, tuple.mem_fil t⟩) (hx₀_mk t) (hq₀_eq t)
    rw [hfro] at hphi
    rw [hphi]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_mul, hlift s t, hx₀_mk s]
  let S : Finset E :=
    Finset.image (fun t => (x₀ t : E)) Finset.univ ∪
      (Finset.image (fun t => (q₀ t : E)) Finset.univ ∪
        Finset.image (fun st : Fin b.dim × Fin b.dim => (Λhat st.fst st.snd : E)) Finset.univ)
  let E₁ := IntermediateField.adjoin K (S : Set E)
  have _ : FiniteDimensional K E₁ := IntermediateField.finiteDimensional_adjoin fun a _ =>
    (Algebra.IsAlgebraic.isAlgebraic (R := K) a).isIntegral
  have hx₀_E₁ : ∀ t, (x₀ t : E) ∈ E₁ := fun t =>
    IntermediateField.subset_adjoin K (S : Set E)
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t)))
  have hq₀_E₁ : ∀ t, (q₀ t : E) ∈ E₁ := fun t =>
    IntermediateField.subset_adjoin K (S : Set E)
      (Finset.mem_union_right _
        (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ t))))
  have hΛ_E₁ : ∀ s t, (Λhat s t : E) ∈ E₁ := fun s t =>
    IntermediateField.subset_adjoin K (S : Set E)
      (Finset.mem_union_right _ (Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(s, t), Finset.mem_univ _, rfl⟩)))
  have hΛ : IsUnit Λhat.det :=
    isUnit_det_of_isPermittedLift (b.isUnit_det_frobMatrix b.isSupportedIn hgen) hlift
  obtain ⟨x, hx_mk⟩ := exists_exact_lift_finite E₁ hp0 hp1 hr f hf b.weight_le hΛ x₀ q₀
    (fun t => (hq₀_eq t).symm) hu₀ hx₀_E₁ hq₀_E₁ hΛ_E₁
  refine ⟨x, (homEquivTuple v hp0 hp1 hr f b).injective (HomTuple.ext (funext fun t => ?_))⟩
  change ((homEquivTuple v hp0 hp1 hr f b) (x.toHom hlift)).val t = tuple.val t
  rw [homEquivTuple_apply_val, ExactPeriodSolutions.toHom_basis, hx_mk t, hx₀_mk t]

/-- Bijectivity of `ExactPeriodSolutions.toHom : Ĵ(M, Λhat, E) → (M ⟶ A(E))` for a generating
`p`-torsion filtered Frobenius module `M` and an algebraic extension `E / K`. -/
theorem ExactPeriodSolutions.toHom_bijective {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat) :
    Function.Bijective (fun x : ExactPeriodSolutions v p b.weight Λhat => x.toHom hlift) :=
  ⟨ExactPeriodSolutions.toHom_injective hp0 hp1 hr f hgen b hlift,
   ExactPeriodSolutions.toHom_surjective hp0 hp1 hr f hf hgen b hlift⟩

/-- Fontaine's unique Hensel lift bijection `Ĵ(M, Λhat, E) ≃ (M ⟶ A(E))` for a generating
`p`-torsion filtered Frobenius module `M` over `W(k)` and an algebraic extension `E / Frac W(k)`. -/
@[expose]
noncomputable def ExactPeriodSolutions.equivHom {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat) :
    ExactPeriodSolutions v p b.weight Λhat ≃
      (M ⟶ v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f) :=
  Equiv.ofBijective (fun x => x.toHom hlift)
    (ExactPeriodSolutions.toHom_bijective hp0 hp1 hr f hf hgen b hlift)

@[simp]
theorem ExactPeriodSolutions.equivHom_apply {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat)
    (x : ExactPeriodSolutions v p b.weight Λhat) :
    ExactPeriodSolutions.equivHom hp0 hp1 hr f hf hgen b hlift x = x.toHom hlift :=
  rfl

/-- The `AddCommGroup` structure on `Ĵ(M, Λhat, E)` transported from `M ⟶ A(E)` along
`ExactPeriodSolutions.equivHom`. Note that this is *not* coordinatewise addition in `v.integer`. -/
@[expose, instance_reducible]
noncomputable def ExactPeriodSolutions.addCommGroup {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat) :
    AddCommGroup (ExactPeriodSolutions v p b.weight Λhat) :=
  (ExactPeriodSolutions.equivHom hp0 hp1 hr f hf hgen b hlift).addCommGroup

/-- The `ZMod p`-vector space structure on `Ĵ(M, Λhat, E)` transported from `M ⟶ A(E)` along
`ExactPeriodSolutions.equivHom`. -/
@[expose, instance_reducible]
noncomputable def ExactPeriodSolutions.zmodModule {p r : ℕ} [Fact p.Prime] {k : Type*} [Field k]
    [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat) :
    @Module (ZMod p) (ExactPeriodSolutions v p b.weight Λhat) _
      (ExactPeriodSolutions.addCommGroup hp0 hp1 hr f hf hgen b hlift).toAddCommMonoid :=
  letI := ExactPeriodSolutions.addCommGroup hp0 hp1 hr f hf hgen b hlift
  letI := zmodModuleHom M
    (v.periodTruncationModule p r hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  ((ExactPeriodSolutions.equivHom hp0 hp1 hr f hf hgen b hlift).addEquiv).module (ZMod p)

/-- Fontaine's `ZMod p`-linear isomorphism `Ĵ(M, Λhat, E) ≃ₗ[ZMod p] (M ⟶ A(E))`. -/
@[expose]
noncomputable def ExactPeriodSolutions.linearEquivHom {p r : ℕ} [Fact p.Prime] {k : Type*}
    [Field k] [CharP k p] [PerfectRing k p] {K : Type*} [Field K] [Algebra (WittVector p k) K]
    [IsFractionRing (WittVector p k) K] {E : Type*} [Field E] [Algebra K E]
    [Algebra.IsAlgebraic K E] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation E Γ₀} (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p)
    (f : WittVector p k →+* v.integer)
    (hf : ∀ w : WittVector p k, (f w : E) = algebraMap K E (algebraMap (WittVector p k) K w))
    {M : FilteredFrobeniusModule WittVector.frobenius (p : WittVector p k)}
    {hpM : ∀ x : M, p • x = 0} (hgen : M.IsGenerating) (b : FilteredBasis M hpM r)
    {Λhat : Matrix (Fin b.dim) (Fin b.dim) v.integer}
    (hlift : IsPermittedLift v hp0 hp1 hr f b.frobMatrix Λhat) :
    letI := ExactPeriodSolutions.addCommGroup hp0 hp1 hr f hf hgen b hlift
    letI := ExactPeriodSolutions.zmodModule hp0 hp1 hr f hf hgen b hlift
    letI := zmodModuleHom M
      (v.periodTruncationModule p r hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
      (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f)
    ExactPeriodSolutions v p b.weight Λhat ≃ₗ[ZMod p]
      (M ⟶ v.periodTruncationModule p r hp0 hp1 hr
        (WittVector.isFrobeniusLift_frobenius p k) f) :=
  letI := ExactPeriodSolutions.addCommGroup hp0 hp1 hr f hf hgen b hlift
  letI := zmodModuleHom M
    (v.periodTruncationModule p r hp0 hp1 hr (WittVector.isFrobeniusLift_frobenius p k) f)
    (Valuation.nsmul_periodTruncationModule_eq_zero hp0 hp1 hr
      (WittVector.isFrobeniusLift_frobenius p k) f)
  ((ExactPeriodSolutions.equivHom hp0 hp1 hr f hf hgen b hlift).addEquiv).linearEquiv (ZMod p)

end ExistenceAndEquiv

/-! ### Concrete checks -/

section Checks

/-- When `dim = 0`, `ExactPeriodSolutions` has a unique (trivial) element. -/
example {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (p : ℕ) (weight : Fin 0 → ℕ) (Λhat : Matrix (Fin 0) (Fin 0) v.integer) :
    Unique (ExactPeriodSolutions v p weight Λhat) :=
  { default := ⟨Fin.elim0, fun t => t.elim0⟩
    uniq _ := ExactPeriodSolutions.ext (funext fun t => t.elim0) }

/-- In dimension `1` with weight `0` and `Λhat = 1`, `ExactPeriodSolutions` asks for
`x ^ p = x`. -/
example {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (p : ℕ) (x : ExactPeriodSolutions v p (fun _ : Fin 1 => 0) 1) :
    x.val 0 ^ p = x.val 0 := by
  simpa using x.eq 0

/-- In dimension `1` with weight `1` and `Λhat = 1`, `ExactPeriodSolutions` asks for
`x ^ p = -p * x`. -/
example {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
    (p : ℕ) (x : ExactPeriodSolutions v p (fun _ : Fin 1 => 1) 1) :
    x.val 0 ^ p = -(p : v.integer) * x.val 0 := by
  simpa using x.eq 0

/-- Coordinatewise addition of exact solutions need not stay a solution: `1 ^ 3 = 1` in `ℤ`,
while `(1 + 1) ^ 3 = 8 ≠ 2`. This is why the `𝔽_p`-structure on `ExactPeriodSolutions` is
transported from `M ⟶ A(E)` rather than defined coordinatewise. -/
example : (1 : ℤ) ^ 3 = 1 ∧ (1 + 1 : ℤ) ^ 3 ≠ 1 + 1 := by
  decide

/-- Concrete `p = 3` Frobenius matrix invertibility check for `Λ = !![1, 1; 0, 1]` over
`ZMod 3`. -/
example : IsUnit (Matrix.of ![![(1 : ZMod 3), 1], ![0, 1]]).det := by
  simp [Matrix.det_fin_two]

end Checks

end TauCeti.FilteredFrobeniusModule

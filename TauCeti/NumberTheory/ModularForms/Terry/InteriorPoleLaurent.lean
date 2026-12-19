/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.InteriorPoleCuspTransport
import TauCeti.Analysis.Complex.UpperHalfPlane.Manifold

public section

/-!
# Native Laurent and local-coordinate reconstruction

This file proves the convergent Laurent dictionary, local elliptic and unramified pole orders,
and the global bounded-numerator partial-fraction equivalence.
-/

open scoped Polynomial UpperHalfPlane Topology

namespace TauCeti
namespace ModularForm

noncomputable section

open Finset Filter
open _root_.Polynomial
open _root_.UpperHalfPlane
open _root_.UpperHalfPlane (I coe_I ofComplex_apply)

/-! ### Native Laurent dictionary for the rational tails -/

/-- The actual level-one function `(j - a)⁻ʰ`.  It is intentionally not packaged as an
`IsWeakForm`: for `h > 0` it has poles on the interior fibre `j = a`. -/
@[expose] def inverseJSubPow (a : ℂ) (h : ℕ) (z : ℍ) : ℂ := 1 / (j z - a) ^ h

/-- The full leading intrinsic principal expression, including its analytic coordinate unit. -/
def InteriorPolePacket.leadingPrincipalAtJ {A : InteriorPoleData}
    (u : InteriorPolePacket A) (a : ↑A.support)
    (H : Fin (A.multiplicity a)) (z : ℍ) : ℂ :=
  (u.localPrincipalUnitPolynomial a H).eval (j z - a.1) *
    inverseJSubPow a.1 (H.1 + 1) z

/-- A largest intrinsic principal coefficient rewrites the full principal part as an analytic
polynomial unit in `j - a` times the actual reciprocal coordinate. -/
theorem InteriorPolePacket.principalPartAtJ_eq_localUnit_mul_inverseJSubPow
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0)
    {z : ℍ} (hz : j z ≠ a.1) :
    u.principalPartAtJ a z = u.leadingPrincipalAtJ a H z := by
  rw [InteriorPolePacket.principalPartAtJ,
    u.principalPartAt_eq_localUnit_div a H hmax
    (sub_ne_zero.mpr hz)]
  simp [leadingPrincipalAtJ, inverseJSubPow, div_eq_mul_inv]

/-- At `ρ`, the analytic unit multiplying the largest `a = 0` principal term evaluates to
that coefficient itself. -/
theorem InteriorPolePacket.localPrincipalUnit_evalJ_zero_ρ
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (ha : a.1 = 0) (H : Fin (A.multiplicity a)) :
    (u.localPrincipalUnitPolynomial a H).eval (j ρ - a.1) = u.principalCoeff ⟨a, H⟩ := by
  rw [j_ρ, ha, sub_zero]
  exact u.localPrincipalUnitPolynomial_eval_zero a H

/-- At `i`, the analytic unit multiplying the largest `a = 1728` principal term evaluates to
that coefficient itself. -/
theorem InteriorPolePacket.localPrincipalUnit_evalJ_1728_I
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (ha : a.1 = 1728) (H : Fin (A.multiplicity a)) :
    (u.localPrincipalUnitPolynomial a H).eval (j I - a.1) = u.principalCoeff ⟨a, H⟩ := by
  rw [j_I, ha, sub_self]
  exact u.localPrincipalUnitPolynomial_eval_zero a H

/-- At any point on the selected fibre, the analytic unit evaluates to the selected leading
coefficient. -/
theorem InteriorPolePacket.localPrincipalUnit_evalJ_value
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (z : ℍ) (ha : a.1 = j z) (H : Fin (A.multiplicity a)) :
    (u.localPrincipalUnitPolynomial a H).eval (j z - a.1) = u.principalCoeff ⟨a, H⟩ := by
  rw [ha, sub_self]
  exact u.localPrincipalUnitPolynomial_eval_zero a H

/-- The cusp germ of `(j - a)⁻ʰ` is meromorphic. -/
theorem meromorphicAt_cuspFunction_inverseJSubPow (a : ℂ) (h : ℕ) :
    MeromorphicAt (cuspFunction 1 (inverseJSubPow a h)) 0 := by
  have hsub : MeromorphicAt (cuspFunction 1 (j - fun _ ↦ a)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_sub meromorphicAt_cuspFunction_j
      (UpperHalfPlane.meromorphicAt_cuspFunction_const a)
  have hpow := UpperHalfPlane.meromorphicAt_cuspFunction_pow hsub h
  rw [show inverseJSubPow a h = ((j - fun _ ↦ a) ^ h)⁻¹ by
    funext z
    simp [inverseJSubPow, one_div]]
  exact UpperHalfPlane.meromorphicAt_cuspFunction_inv hpow

/-- Every reconstructed packet has a native meromorphic cusp germ. -/
theorem InteriorPolePacket.meromorphicAt_cusp_evalJ {A : InteriorPoleData}
    (u : InteriorPolePacket A) :
    MeromorphicAt (cuspFunction 1 u.evalJ) 0 := by
  have hQ : MeromorphicAt (cuspFunction 1
      (fun z : ℍ ↦ u.polynomialPart.eval (j z))) 0 := by
    simpa [Polynomial.aeval_def] using
      Polynomial.meromorphicAt_cuspFunction_aeval_j (R := ℂ) u.polynomialPart
  have hterm (i : A.PrincipalIndex) :
      MeromorphicAt (cuspFunction 1
        (fun z ↦ u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_mul
      (UpperHalfPlane.meromorphicAt_cuspFunction_const (u.principalCoeff i))
      (meromorphicAt_cuspFunction_inverseJSubPow i.1.1 (i.2.1 + 1))
  have hsum : MeromorphicAt (cuspFunction 1
      (fun z ↦ ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z)) 0 := by
    classical
    induction (Finset.univ : Finset A.PrincipalIndex) using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        have hins : (fun z : ℍ ↦ ∑ k ∈ insert i s,
            u.principalCoeff k * inverseJSubPow k.1.1 (k.2.1 + 1) z) =
            (fun z ↦ u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) +
              (fun z ↦ ∑ k ∈ s,
                u.principalCoeff k * inverseJSubPow k.1.1 (k.2.1 + 1) z) := by
          funext z
          simp [Finset.sum_insert hi]
        rw [hins]
        exact UpperHalfPlane.meromorphicAt_cuspFunction_add (hterm i) ih
  have hadd := UpperHalfPlane.meromorphicAt_cuspFunction_add hQ hsum
  have heval : u.evalJ = (fun z ↦ u.polynomialPart.eval (j z)) +
      (fun z ↦ ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) := by
    funext z
    simp [InteriorPolePacket.evalJ, InteriorPolePacket.eval, inverseJSubPow,
      div_eq_mul_inv]
  rw [heval]
  exact hadd

/-- Meromorphy and coefficient linearity for a finite sum of intrinsic rational tails. -/
private theorem meromorphicAt_and_laurentQExpansion_coeff_sum_principal
    {A : InteriorPoleData} (u : InteriorPolePacket A) (n : ℤ)
    (s : Finset A.PrincipalIndex) :
    MeromorphicAt (cuspFunction 1
      (fun z ↦ ∑ i ∈ s,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z)) 0 ∧
    (UpperHalfPlane.laurentQExpansion 1
      (fun z ↦ ∑ i ∈ s,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z)).coeff n =
      ∑ i ∈ s, u.principalCoeff i *
        (UpperHalfPlane.laurentQExpansion 1
          (inverseJSubPow i.1.1 (i.2.1 + 1))).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      constructor
      · simp
      · simp [UpperHalfPlane.laurentQExpansion_const]
  | @insert i s hi ih =>
      have hterm : MeromorphicAt (cuspFunction 1
          (fun z ↦ u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z)) 0 :=
        UpperHalfPlane.meromorphicAt_cuspFunction_mul
          (UpperHalfPlane.meromorphicAt_cuspFunction_const (u.principalCoeff i))
          (meromorphicAt_cuspFunction_inverseJSubPow i.1.1 (i.2.1 + 1))
      constructor
      · have hins : (fun z : ℍ ↦ ∑ k ∈ insert i s,
            u.principalCoeff k * inverseJSubPow k.1.1 (k.2.1 + 1) z) =
            (fun z ↦ u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) +
              (fun z ↦ ∑ k ∈ s,
                u.principalCoeff k * inverseJSubPow k.1.1 (k.2.1 + 1) z) := by
          funext z
          simp [Finset.sum_insert hi]
        rw [hins]
        exact UpperHalfPlane.meromorphicAt_cuspFunction_add hterm ih.1
      · have hins : (fun z : ℍ ↦ ∑ k ∈ insert i s,
            u.principalCoeff k * inverseJSubPow k.1.1 (k.2.1 + 1) z) =
            (fun z ↦ u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) +
              (fun z ↦ ∑ k ∈ s,
                u.principalCoeff k * inverseJSubPow k.1.1 (k.2.1 + 1) z) := by
          funext z
          simp [Finset.sum_insert hi]
        have hscale : (fun z : ℍ ↦
            u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) =
            (fun _ : ℍ ↦ u.principalCoeff i) *
              inverseJSubPow i.1.1 (i.2.1 + 1) := rfl
        rw [hins, Finset.sum_insert hi,
          UpperHalfPlane.laurentQExpansion_add hterm ih.1,
          HahnSeries.coeff_add, ih.2, hscale,
          UpperHalfPlane.laurentQExpansion_mul
            (UpperHalfPlane.meromorphicAt_cuspFunction_const (u.principalCoeff i))
            (meromorphicAt_cuspFunction_inverseJSubPow i.1.1 (i.2.1 + 1)),
          UpperHalfPlane.laurentQExpansion_const]
        simp

/-- Every Laurent coefficient of a reconstructed packet is the polynomial coefficient plus
the finite native convolution dictionary of its rational tails.  This applies at every
integer exponent, not only to the finite principal range at the cusp. -/
theorem InteriorPolePacket.laurentQExpansion_evalJ_coeff {A : InteriorPoleData}
    (u : InteriorPolePacket A) (n : ℤ) :
    (UpperHalfPlane.laurentQExpansion 1 u.evalJ).coeff n =
      (UpperHalfPlane.laurentQExpansion 1
        (fun z : ℍ ↦ u.polynomialPart.eval (j z))).coeff n +
      ∑ i : A.PrincipalIndex, u.principalCoeff i *
        (UpperHalfPlane.laurentQExpansion 1
          (inverseJSubPow i.1.1 (i.2.1 + 1))).coeff n := by
  have hQ : MeromorphicAt (cuspFunction 1
      (fun z : ℍ ↦ u.polynomialPart.eval (j z))) 0 := by
    simpa [Polynomial.aeval_def] using
      Polynomial.meromorphicAt_cuspFunction_aeval_j (R := ℂ) u.polynomialPart
  have hfinite := meromorphicAt_and_laurentQExpansion_coeff_sum_principal
    u n (Finset.univ : Finset A.PrincipalIndex)
  have hsum : MeromorphicAt (cuspFunction 1
      (fun z ↦ ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z)) 0 := by
    simpa using hfinite.1
  have heval : u.evalJ = fun z ↦ u.polynomialPart.eval (j z) +
      ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z := by
    funext z
    simp [InteriorPolePacket.evalJ, InteriorPolePacket.eval, inverseJSubPow,
      div_eq_mul_inv]
  have haddfun : (fun z : ℍ ↦ u.polynomialPart.eval (j z) +
      ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) =
      (fun z ↦ u.polynomialPart.eval (j z)) +
        (fun z ↦ ∑ i : A.PrincipalIndex,
          u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) := rfl
  rw [heval, haddfun, UpperHalfPlane.laurentQExpansion_add hQ hsum,
    HahnSeries.coeff_add]
  congr 1
  simpa using hfinite.2

/-- The all-exponent Laurent dictionary above converges to the actual reconstructed packet
high in the upper half-plane.  Thus its higher coefficients describe the analytic function,
not merely a formal rational expression. -/
theorem InteriorPolePacket.hasSum_laurentQExpansion_evalJ {A : InteriorPoleData}
    (u : InteriorPolePacket A) :
    ∀ᶠ z : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦
        (UpperHalfPlane.laurentQExpansion 1 u.evalJ).coeff n *
          Function.Periodic.qParam 1 z ^ n) (u.evalJ z) := by
  apply UpperHalfPlane.hasSum_laurentQExpansion one_pos
  · intro z
    exact congrArg u.eval (periodic_j_comp_ofComplex z)
  · exact u.meromorphicAt_cusp_evalJ

/-- Subtracting a finite constant does not change the simple cusp pole of `j`. -/
theorem meromorphicOrderAt_cuspFunction_j_sub_const (a : ℂ) :
    meromorphicOrderAt (cuspFunction 1 (j - fun _ ↦ a)) 0 = -1 := by
  have hconst : MeromorphicAt (cuspFunction 1 (fun _ : ℍ ↦ a)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_const a
  have hsub : MeromorphicAt (cuspFunction 1 (j - fun _ ↦ a)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_sub meromorphicAt_cuspFunction_j hconst
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hsub]
  have hcoeff :
      (UpperHalfPlane.laurentQExpansion 1 (j - fun _ ↦ a)).coeff (-1) = 1 := by
    rw [UpperHalfPlane.laurentQExpansion_sub meromorphicAt_cuspFunction_j hconst,
      UpperHalfPlane.laurentQExpansion_const, HahnSeries.coeff_sub,
      laurentQExpansion_j_coeff_neg_one]
    simp
  apply le_antisymm
  · by_contra hle
    have hlt : ((-1 : ℤ) : WithTop ℤ) <
        (UpperHalfPlane.laurentQExpansion 1 (j - fun _ ↦ a)).orderTop :=
      lt_of_not_ge hle
    have hz := HahnSeries.coeff_eq_zero_of_lt_orderTop hlt
    rw [hcoeff] at hz
    exact one_ne_zero hz
  · rw [HahnSeries.le_orderTop_iff_forall]
    intro n hn
    have hn' : n < -1 := WithTop.coe_lt_coe.mp hn
    have hj : (UpperHalfPlane.laurentQExpansion 1 j).coeff n = 0 := by
      simpa using laurentQExpansion_j_pow_coeff_of_lt 1 (by omega)
    have hn0 : n ≠ 0 := by omega
    rw [UpperHalfPlane.laurentQExpansion_sub meromorphicAt_cuspFunction_j hconst,
      UpperHalfPlane.laurentQExpansion_const, HahnSeries.coeff_sub, hj]
    simp [hn0]

/-- A power of a shifted `j`-factor has the expected exact cusp order. -/
theorem meromorphicOrderAt_cuspFunction_j_sub_const_pow (a : ℂ) (m : ℕ) :
    meromorphicOrderAt (cuspFunction 1 ((j - fun _ ↦ a) ^ m)) 0 = -(m : ℤ) := by
  have hsub : MeromorphicAt (cuspFunction 1 (j - fun _ ↦ a)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_sub meromorphicAt_cuspFunction_j
      (UpperHalfPlane.meromorphicAt_cuspFunction_const a)
  have hpow := UpperHalfPlane.meromorphicAt_cuspFunction_pow hsub m
  rw [← UpperHalfPlane.orderTop_laurentQExpansion hpow,
    UpperHalfPlane.laurentQExpansion_pow hsub, HahnSeries.orderTop_pow,
    UpperHalfPlane.orderTop_laurentQExpansion hsub,
    meromorphicOrderAt_cuspFunction_j_sub_const]
  simp

theorem meromorphicOrderAt_cuspFunction_prod_j_sub_const_pow
    (s : Finset ℂ) (m : ℂ → ℕ) :
    meromorphicOrderAt
      (cuspFunction 1 (∏ a ∈ s, (j - fun _ ↦ a) ^ m a)) 0 =
        -(∑ a ∈ s, m a : ℕ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      let f : ℍ → ℂ := (j - fun _ ↦ a) ^ m a
      let g : ℍ → ℂ := ∏ b ∈ s, (j - fun _ ↦ b) ^ m b
      have hsub : MeromorphicAt (cuspFunction 1 (j - fun _ ↦ a)) 0 :=
        UpperHalfPlane.meromorphicAt_cuspFunction_sub meromorphicAt_cuspFunction_j
          (UpperHalfPlane.meromorphicAt_cuspFunction_const a)
      have hf : MeromorphicAt (cuspFunction 1 f) 0 := by
        exact UpperHalfPlane.meromorphicAt_cuspFunction_pow hsub (m a)
      have hg : MeromorphicAt (cuspFunction 1 g) 0 := by
        apply UpperHalfPlane.meromorphicAt_cuspFunction_prod
        intro b hb
        exact UpperHalfPlane.meromorphicAt_cuspFunction_pow
          (UpperHalfPlane.meromorphicAt_cuspFunction_sub meromorphicAt_cuspFunction_j
            (UpperHalfPlane.meromorphicAt_cuspFunction_const b)) (m b)
      have heq : cuspFunction 1 (fun τ ↦ f τ * g τ) =ᶠ[𝓝[≠] 0]
          (cuspFunction 1 f) * (cuspFunction 1 g) :=
        TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (h := 1) (· * ·) f g
      rw [Finset.prod_insert ha, Finset.sum_insert ha]
      change meromorphicOrderAt (cuspFunction 1 (fun τ ↦ f τ * g τ)) 0 = _
      rw [meromorphicOrderAt_congr heq, meromorphicOrderAt_mul hf hg]
      change meromorphicOrderAt (cuspFunction 1 ((j - fun _ ↦ a) ^ m a)) 0 +
          meromorphicOrderAt (cuspFunction 1 (∏ b ∈ s,
            (j - fun _ ↦ b) ^ m b)) 0 = _
      rw [meromorphicOrderAt_cuspFunction_j_sub_const_pow, ih]
      simp [Nat.cast_add, add_comm]

/-- The full Laurent series of the actual rational tail is obtained by inverse and convolution
in the native Laurent-series field. -/
theorem laurentQExpansion_inverseJSubPow (a : ℂ) (h : ℕ) :
    UpperHalfPlane.laurentQExpansion 1 (inverseJSubPow a h) =
      (UpperHalfPlane.laurentQExpansion 1 j - HahnSeries.C a) ⁻¹ ^ h := by
  have hsub : MeromorphicAt (cuspFunction 1 (j - fun _ ↦ a)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_sub meromorphicAt_cuspFunction_j
      (UpperHalfPlane.meromorphicAt_cuspFunction_const a)
  rw [show inverseJSubPow a h = ((j - fun _ ↦ a) ^ h)⁻¹ by
    funext z
    simp [inverseJSubPow, one_div]]
  rw [UpperHalfPlane.laurentQExpansion_inv
      (UpperHalfPlane.meromorphicAt_cuspFunction_pow hsub h),
    UpperHalfPlane.laurentQExpansion_pow hsub,
    UpperHalfPlane.laurentQExpansion_sub meromorphicAt_cuspFunction_j
      (UpperHalfPlane.meromorphicAt_cuspFunction_const a),
    UpperHalfPlane.laurentQExpansion_const, inv_pow]

/-- The rational tail `(j - a)⁻ʰ` has exact native `q`-order `h`. -/
theorem meromorphicOrderAt_cuspFunction_inverseJSubPow (a : ℂ) (h : ℕ) :
    meromorphicOrderAt (cuspFunction 1 (inverseJSubPow a h)) 0 = h := by
  let f : ℍ → ℂ := (j - fun _ ↦ a) ^ h
  rw [show inverseJSubPow a h = f⁻¹ by
    funext z
    simp [f, inverseJSubPow, one_div]]
  change meromorphicOrderAt (cuspFunction 1 (fun z ↦
    (f z)⁻¹)) 0 = _
  rw [meromorphicOrderAt_congr
      (TauCeti.UpperHalfPlane.cuspFunction_map_eventuallyEq (h := 1) (fun x : ℂ ↦ x⁻¹)
        f)]
  change meromorphicOrderAt ((cuspFunction 1 f)⁻¹) 0 = _
  rw [meromorphicOrderAt_inv]
  change -meromorphicOrderAt (cuspFunction 1 ((j - fun _ ↦ a) ^ h)) 0 = _
  rw [meromorphicOrderAt_cuspFunction_j_sub_const_pow]
  simp

/-- All Laurent coefficients below the exact positive order of a rational tail vanish. -/
theorem laurentQExpansion_inverseJSubPow_coeff_eq_zero (a : ℂ) (h : ℕ) {n : ℤ}
    (hn : n < h) :
    (UpperHalfPlane.laurentQExpansion 1 (inverseJSubPow a h)).coeff n = 0 := by
  apply HahnSeries.coeff_eq_zero_of_lt_orderTop
  rw [UpperHalfPlane.orderTop_laurentQExpansion
    (meromorphicAt_cuspFunction_inverseJSubPow a h),
    meromorphicOrderAt_cuspFunction_inverseJSubPow]
  exact WithTop.coe_lt_coe.mpr hn

/-- In particular, every genuine rational tail has zero constant Laurent coefficient. -/
@[simp]
theorem laurentQExpansion_inverseJSubPow_coeff_zero (a : ℂ) {h : ℕ} (hh : 0 < h) :
    (UpperHalfPlane.laurentQExpansion 1 (inverseJSubPow a h)).coeff 0 = 0 :=
  laurentQExpansion_inverseJSubPow_coeff_eq_zero a h (by exact_mod_cast hh)

/-- A bounded polynomial part together with positive-order rational tails has no Laurent
coefficients below `q⁻ᴺ`. -/
theorem InteriorPolePacket.laurentQExpansion_evalJ_coeff_eq_zero_of_natDegree_le
    {A : InteriorPoleData} (u : InteriorPolePacket A) {N : ℕ}
    (hu : u.polynomialPart.natDegree ≤ N) {n : ℤ} (hn : n < -N) :
    (UpperHalfPlane.laurentQExpansion 1 u.evalJ).coeff n = 0 := by
  have hQ : MeromorphicAt (cuspFunction 1
      (fun z : ℍ ↦ u.polynomialPart.eval (j z))) 0 := by
    simpa [Polynomial.aeval_def] using
      Polynomial.meromorphicAt_cuspFunction_aeval_j (R := ℂ) u.polynomialPart
  have hQcoeff := Polynomial.laurentQExpansion_aeval_j_coeff_eq_zero_of_natDegree_le
    u.polynomialPart hu hn
  have hsum := meromorphicAt_and_laurentQExpansion_coeff_sum_principal
    u n (Finset.univ : Finset A.PrincipalIndex)
  have hsumFormula := hsum.2
  have hsumCoeff : (UpperHalfPlane.laurentQExpansion 1
      (fun z ↦ ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z)).coeff n = 0 := by
    rw [hsumFormula]
    apply Finset.sum_eq_zero
    intro i hi
    rw [laurentQExpansion_inverseJSubPow_coeff_eq_zero i.1.1 (i.2.1 + 1)
      (show n < (i.2.1 + 1 : ℕ) by omega), mul_zero]
  have heval : u.evalJ = fun z ↦ u.polynomialPart.eval (j z) +
      ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z := by
    funext z
    simp [InteriorPolePacket.evalJ, InteriorPolePacket.eval, inverseJSubPow,
      div_eq_mul_inv]
  have haddfun : (fun z : ℍ ↦ u.polynomialPart.eval (j z) +
      ∑ i : A.PrincipalIndex,
        u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) =
      (fun z ↦ u.polynomialPart.eval (j z)) +
        (fun z ↦ ∑ i : A.PrincipalIndex,
          u.principalCoeff i * inverseJSubPow i.1.1 (i.2.1 + 1) z) := rfl
  rw [heval, haddfun, UpperHalfPlane.laurentQExpansion_add hQ hsum.1,
    HahnSeries.coeff_add, hQcoeff, hsumCoeff, add_zero]

/-- The degree bound on the polynomial part automatically gives the required packet cusp-order
bound; rational tails can only contribute at strictly positive exponents. -/
theorem InteriorPolePacket.cusp_order_of_natDegree_le {A : InteriorPoleData}
    (u : InteriorPolePacket A) {N : ℕ} (hu : u.polynomialPart.natDegree ≤ N) :
    ((-N : ℤ) : WithTop ℤ) ≤ meromorphicOrderAt (cuspFunction 1 u.evalJ) 0 := by
  rw [← UpperHalfPlane.orderTop_laurentQExpansion u.meromorphicAt_cusp_evalJ,
    HahnSeries.le_orderTop_iff_forall]
  intro n hn
  exact u.laurentQExpansion_evalJ_coeff_eq_zero_of_natDegree_le hu
    (WithTop.coe_lt_coe.mp hn)

/-- At every nonpositive exponent the actual cusp coefficient is independent of all interior
principal data: every rational tail starts in strictly positive degree. -/
theorem InteriorPolePacket.laurentQExpansion_evalJ_coeff_of_nonpos
    {A : InteriorPoleData} (u : InteriorPolePacket A) {n : ℤ} (hn : n ≤ 0) :
    (UpperHalfPlane.laurentQExpansion 1 u.evalJ).coeff n =
      (UpperHalfPlane.laurentQExpansion 1
        (fun z : ℍ ↦ u.polynomialPart.eval (j z))).coeff n := by
  rw [u.laurentQExpansion_evalJ_coeff]
  have htail (i : A.PrincipalIndex) :
      (UpperHalfPlane.laurentQExpansion 1
        (inverseJSubPow i.1.1 (i.2.1 + 1))).coeff n = 0 :=
    laurentQExpansion_inverseJSubPow_coeff_eq_zero i.1.1 (i.2.1 + 1) (by omega)
  simp [htail]

/-- Consequently, two reconstructed packets with the same polynomial part have identical
native cusp coefficients throughout the complete finite range `q⁻ᴺ, ..., q⁰`. -/
theorem InteriorPolePacket.cusp_coeff_eq_of_polynomialPart_eq
    {A : InteriorPoleData} {u v : InteriorPolePacket A}
    (hQ : u.polynomialPart = v.polynomialPart) {n : ℤ} (hn : n ≤ 0) :
    (UpperHalfPlane.laurentQExpansion 1 u.evalJ).coeff n =
      (UpperHalfPlane.laurentQExpansion 1 v.evalJ).coeff n := by
  rw [u.laurentQExpansion_evalJ_coeff_of_nonpos hn,
    v.laurentQExpansion_evalJ_coeff_of_nonpos hn, hQ]

/-- Complete-packet reconstruction recovers every prescribed native cusp coefficient in the
finite range `q⁻ᴺ, ..., q⁰`. -/
theorem InteriorPolePacket.ofComplete_cusp_coeff {A : InteriorPoleData} {N : ℕ}
    (u : CompletePacket A N) (i : Fin (N + 1)) :
    (UpperHalfPlane.laurentQExpansion 1 (InteriorPolePacket.ofComplete u).evalJ).coeff
        (CompletePacket.cuspExponent N i) = u.cusp i := by
  rw [InteriorPolePacket.laurentQExpansion_evalJ_coeff_of_nonpos
    (InteriorPolePacket.ofComplete u) (by
    simp only [CompletePacket.cuspExponent]
    omega), InteriorPolePacket.ofComplete_polynomialPart,
    laurentQExpansion_descendingPolynomial_eval_j_coeff]
  exact congrFun (cuspTransportMatrix_mulVec_inverseCuspTransport N u.cusp) i

/-- Complete data are recovered from their algebraic partial-fraction packet. -/
theorem InteriorPolePacket.ofComplete_injective {A : InteriorPoleData} {N : ℕ} :
    Function.Injective (ofComplete : CompletePacket A N → InteriorPolePacket A) := by
  intro u v huv
  apply CompletePacket.ext
  · change (InteriorPolePacket.ofComplete u).principalCoeff =
      (InteriorPolePacket.ofComplete v).principalCoeff
    rw [huv]
  · funext i
    rw [← InteriorPolePacket.ofComplete_cusp_coeff u i,
      ← InteriorPolePacket.ofComplete_cusp_coeff v i, huv]

/-- The bounded complete-numerator map is injective.  This is the full uniqueness theorem for
the algebraic partial-fraction data. -/
theorem completeNumeratorLinearMap_injective (A : InteriorPoleData) (N : ℕ) :
    Function.Injective (completeNumeratorLinearMap A N) := by
  intro u v huv
  have hnum : (InteriorPolePacket.ofComplete u).numerator =
      (InteriorPolePacket.ofComplete v).numerator := by
    exact congrArg Subtype.val huv
  exact InteriorPolePacket.ofComplete_injective
    (InteriorPolePacket.numerator_injective hnum)

/-- Equal finite dimensions upgrade uniqueness to existence for every bounded numerator. -/
theorem completeNumeratorLinearMap_surjective (A : InteriorPoleData) (N : ℕ) :
    Function.Surjective (completeNumeratorLinearMap A N) := by
  let _ : FiniteDimensional ℂ (boundedNumeratorSubmodule A N) :=
    LinearEquiv.finiteDimensional (boundedNumeratorCoeffLinearEquiv A N).symm
  apply (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (completePacket_finrank_eq_boundedNumerator A N)).1
  exact completeNumeratorLinearMap_injective A N

/-- The exact global algebraic partial-fraction equivalence. -/
noncomputable def completeNumeratorLinearEquiv (A : InteriorPoleData) (N : ℕ) :
    CompletePacket A N ≃ₗ[ℂ] boundedNumeratorSubmodule A N :=
  LinearEquiv.ofBijective (completeNumeratorLinearMap A N)
    ⟨completeNumeratorLinearMap_injective A N,
      completeNumeratorLinearMap_surjective A N⟩

/-- Reconstruct the unique complete packet from an arbitrary polynomial numerator bounded by
`N + M`. -/
noncomputable def CompletePacket.ofBoundedNumerator {A : InteriorPoleData} {N : ℕ}
    (P : boundedNumeratorSubmodule A N) : CompletePacket A N :=
  (completeNumeratorLinearEquiv A N).symm P

@[simp]
theorem CompletePacket.ofBoundedNumerator_numerator {A : InteriorPoleData} {N : ℕ}
    (P : boundedNumeratorSubmodule A N) :
    ((InteriorPolePacket.ofComplete
      (CompletePacket.ofBoundedNumerator P)).numerator : ℂ[X]) = P := by
  exact congrArg Subtype.val ((completeNumeratorLinearEquiv A N).apply_symm_apply P)

@[simp]
theorem CompletePacket.ofBoundedNumerator_complete {A : InteriorPoleData} {N : ℕ}
    (u : CompletePacket A N) :
    CompletePacket.ofBoundedNumerator (completeNumeratorLinearMap A N u) = u :=
  (completeNumeratorLinearEquiv A N).symm_apply_apply u

/-- Every arbitrary bounded numerator has a canonical partial-fraction decomposition. -/
noncomputable def PartialFractionDecomposition.ofBoundedNumerator
    {A : InteriorPoleData} {N : ℕ} (P : boundedNumeratorSubmodule A N) :
    PartialFractionDecomposition A N P where
  packet := InteriorPolePacket.ofComplete (CompletePacket.ofBoundedNumerator P)
  polynomialPart_natDegree_le := by
    rw [InteriorPolePacket.ofComplete_polynomialPart]
    exact descendingPolynomial_natDegree_le N _
  numerator_eq := CompletePacket.ofBoundedNumerator_numerator P
  eval_eq := by
    intro z hz
    rw [← CompletePacket.ofBoundedNumerator_numerator P]
    exact (InteriorPolePacket.ofComplete
      (CompletePacket.ofBoundedNumerator P)).numerator_eval_div_denominator hz

/-- The canonical decomposition is the unique bounded partial-fraction decomposition of its
numerator. -/
theorem PartialFractionDecomposition.packet_unique
    {A : InteriorPoleData} {N : ℕ} {P : ℂ[X]}
    (d e : PartialFractionDecomposition A N P) : d.packet = e.packet :=
  InteriorPolePacket.numerator_injective (d.numerator_eq.trans e.numerator_eq.symm)

/-! ### Elliptic and unramified local coordinates -/

/-- The full `h`-th power of the intrinsic coordinate `j` has zero order exactly `3h` at `ρ`. -/
theorem analyticOrderAt_j_comp_ofComplex_pow_ρ (h : ℕ) :
    analyticOrderAt ((j ∘ ofComplex) ^ h) (ρ : ℂ) = 3 * h := by
  have hj : AnalyticAt ℂ (j ∘ ofComplex) (ρ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable ρ.im_pos
  rw [analyticOrderAt_pow hj, analyticOrderAt_j_comp_ofComplex_ρ]
  simp [mul_comm]

/-- The full `h`-th power of the intrinsic coordinate `j - 1728` has zero order exactly `2h`
at `i`. -/
theorem analyticOrderAt_j_sub_1728_comp_ofComplex_pow_I (h : ℕ) :
    analyticOrderAt (((j - fun _ ↦ 1728) ∘ ofComplex) ^ h) Complex.I = 2 * h := by
  rw [← coe_I]
  have hj : AnalyticAt ℂ ((j - fun _ ↦ 1728) ∘ ofComplex) (I : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (j_mdifferentiable.sub mdifferentiable_const)
      I.im_pos
  have hI : analyticOrderAt ((j - fun _ ↦ 1728) ∘ ofComplex) (I : ℂ) = 2 := by
    rw [coe_I]
    exact analyticOrderAt_j_sub_1728_comp_ofComplex_I
  rw [analyticOrderAt_pow hj, hI]
  simp [mul_comm]

/-- At `ρ`, the reconstructed intrinsic principal coordinate is literally the reciprocal of
the full ramified coordinate power; no arbitrary `τ`-principal coefficient is substituted. -/
theorem inverseJSubPow_zero_comp_ofComplex (h : ℕ) :
    inverseJSubPow 0 h ∘ ofComplex = fun w ↦ 1 / (j (ofComplex w)) ^ h := by
  funext w
  simp [inverseJSubPow]

/-- At `i`, the reconstructed intrinsic principal coordinate retains the full change of
coordinate `j - 1728`. -/
theorem inverseJSubPow_1728_comp_ofComplex (h : ℕ) :
    inverseJSubPow 1728 h ∘ ofComplex =
      fun w ↦ 1 / (j (ofComplex w) - 1728) ^ h := by
  funext w
  simp [inverseJSubPow]

/-- The actual reciprocal tail has analytic pole order exactly `3h` at `ρ`. -/
theorem meromorphicOrderAt_inverseJSubPow_zero_ρ (h : ℕ) :
    meromorphicOrderAt (inverseJSubPow 0 h ∘ ofComplex) (ρ : ℂ) = -(3 * h : ℤ) := by
  have hj : AnalyticAt ℂ (j ∘ ofComplex) (ρ : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable ρ.im_pos
  rw [inverseJSubPow_zero_comp_ofComplex]
  rw [show (fun w ↦ 1 / (j (ofComplex w)) ^ h) =
      (((j ∘ ofComplex) ^ h)⁻¹) by
    funext w
    simp [one_div]]
  rw [meromorphicOrderAt_inv,
    (hj.pow h).meromorphicOrderAt_eq,
    analyticOrderAt_j_comp_ofComplex_pow_ρ]
  simp

/-- The actual reciprocal tail has analytic pole order exactly `2h` at `i`. -/
theorem meromorphicOrderAt_inverseJSubPow_1728_I (h : ℕ) :
    meromorphicOrderAt (inverseJSubPow 1728 h ∘ ofComplex) Complex.I = -(2 * h : ℤ) := by
  have hj : AnalyticAt ℂ ((j - fun _ ↦ 1728) ∘ ofComplex) Complex.I :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (j_mdifferentiable.sub mdifferentiable_const)
      (by simp)
  rw [inverseJSubPow_1728_comp_ofComplex]
  rw [show (fun w ↦ 1 / (j (ofComplex w) - 1728) ^ h) =
      ((((j - fun _ ↦ 1728) ∘ ofComplex) ^ h)⁻¹) by
    funext w
    simp [one_div]]
  rw [meromorphicOrderAt_inv,
    (hj.pow h).meromorphicOrderAt_eq,
    analyticOrderAt_j_sub_1728_comp_ofComplex_pow_I]
  simp

/-- A supplied nonzero derivative makes `j - j(z)` an unramified intrinsic coordinate. -/
theorem analyticOrderAt_j_sub_value_of_deriv_ne_zero (z : ℍ)
    (hderiv : deriv ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) ≠ 0) :
    analyticOrderAt ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) = 1 := by
  have hj : AnalyticAt ℂ ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (j_mdifferentiable.sub mdifferentiable_const)
      z.im_pos
  exact hj.analyticOrderAt_eq_one_of_zero_deriv_ne_zero
    (by simp [ofComplex_apply]) hderiv

/-- At a supplied nonelliptic point, the intrinsic reciprocal coordinate has pole order `h`. -/
theorem meromorphicOrderAt_inverseJSubPow_value_of_deriv_ne_zero (z : ℍ) (h : ℕ)
    (hderiv : deriv ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) ≠ 0) :
    meromorphicOrderAt (inverseJSubPow (j z) h ∘ ofComplex) (z : ℂ) = -(h : ℤ) := by
  have hj : AnalyticAt ℂ ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (j_mdifferentiable.sub mdifferentiable_const)
      z.im_pos
  rw [show inverseJSubPow (j z) h ∘ ofComplex =
      (((j - fun _ ↦ j z) ∘ ofComplex) ^ h)⁻¹ by
    funext w
    simp [inverseJSubPow, one_div]]
  rw [meromorphicOrderAt_inv,
    (hj.pow h).meromorphicOrderAt_eq, analyticOrderAt_pow hj,
    analyticOrderAt_j_sub_value_of_deriv_ne_zero z hderiv]
  simp

/-- Every intrinsic reciprocal coordinate is meromorphic at every interior point. -/
theorem meromorphicAt_inverseJSubPow (a : ℂ) (h : ℕ) (z : ℍ) :
    MeromorphicAt (inverseJSubPow a h ∘ ofComplex) (z : ℂ) := by
  have hj : AnalyticAt ℂ ((j - fun _ ↦ a) ∘ ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (j_mdifferentiable.sub mdifferentiable_const) z.im_pos
  rw [show inverseJSubPow a h ∘ ofComplex =
      (((j - fun _ ↦ a) ∘ ofComplex) ^ h)⁻¹ by
    funext w
    simp [inverseJSubPow, one_div]]
  exact (hj.pow h).meromorphicAt.inv

/-- Once the reciprocal coordinate has finite exact order, the full reconstructed packet has
the same order.  The analytic regular tail is absorbed into the nonvanishing full local unit. -/
theorem InteriorPolePacket.meromorphicOrderAt_evalJ_eq_of_inverseJSubPow
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support) (z : ℍ)
    (hz : j z = a.1) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0)
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0)
    (hinv : MeromorphicAt
      (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) (z : ℂ))
    {k : WithTop ℤ}
    (horder : meromorphicOrderAt
      (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) (z : ℂ) = k)
    (hk : k ≠ ⊤) :
    meromorphicOrderAt (u.evalJ ∘ ofComplex) (z : ℂ) = k := by
  let g : ℍ → ℂ := fun w ↦ u.localFullUnit a H (j w - a.1)
  have hg : AnalyticAt ℂ (g ∘ ofComplex) (z : ℂ) :=
    u.analyticAt_localFullUnit_comp_jSub a H z hz
  have hgz : (g ∘ ofComplex) (z : ℂ) ≠ 0 := by
    rw [show (g ∘ ofComplex) (z : ℂ) = u.localFullUnit a H 0 by
      simp [g, ofComplex_apply, hz]]
    rw [u.localFullUnit_zero a H]
    exact hH
  have hne : ∀ᶠ w in 𝓝[≠] (z : ℂ),
      (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) w ≠ 0 :=
    (meromorphicOrderAt_ne_top_iff_eventually_ne_zero hinv).mp (by
      rw [horder]
      exact hk)
  have heq : u.evalJ ∘ ofComplex =ᶠ[𝓝[≠] (z : ℂ)]
      (g ∘ ofComplex) * (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) := by
    filter_upwards [hne] with w hw
    have hx : j (ofComplex w) - a.1 ≠ 0 := by
      intro hx
      apply hw
      simp [inverseJSubPow, hx]
    change u.eval (j (ofComplex w)) = _
    rw [show j (ofComplex w) = (j (ofComplex w) - a.1) + a.1 by ring,
      u.eval_add_eq_localFullUnit_div a H hmax hx]
    simp [g, inverseJSubPow, div_eq_mul_inv]
  have hmul : meromorphicOrderAt
      ((g ∘ ofComplex) * (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex)) (z : ℂ) =
      meromorphicOrderAt (inverseJSubPow a.1 (H.1 + 1) ∘ ofComplex) (z : ℂ) := by
    exact meromorphicOrderAt_mul_of_ne_zero hg hgz
  rw [meromorphicOrderAt_congr heq, hmul, horder]

/-- Nonvanishing of a positive reciprocal coordinate on a punctured neighbourhood excludes
every allowed fibre there: the selected fibre is excluded algebraically, and all other fibres
are excluded by continuity and distinctness of their values. -/
theorem eventually_j_not_mem_support_of_inverseJSubPow_ne
    (A : InteriorPoleData) (a : ↑A.support) (z : ℍ) (h : ℕ) (hh : 0 < h)
    (hz : j z = a.1)
    (hne : ∀ᶠ w in 𝓝[≠] (z : ℂ),
      (inverseJSubPow a.1 h ∘ ofComplex) w ≠ 0) :
    ∀ᶠ w in 𝓝[≠] (z : ℂ), j (ofComplex w) ∉ A.support := by
  have hj : AnalyticAt ℂ (j ∘ ofComplex) (z : ℂ) :=
    TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex j_mdifferentiable z.im_pos
  have hcoord : ∀ᶠ w in 𝓝[≠] (z : ℂ), j (ofComplex w) ≠ a.1 := by
    filter_upwards [hne] with w hw
    intro hwa
    apply hw
    simp [inverseJSubPow, hwa, Nat.ne_of_gt hh]
  have hvalue (b : ℂ) : ∀ᶠ w in 𝓝[≠] (z : ℂ), j (ofComplex w) ≠ b := by
    by_cases hba : b = a.1
    · simpa [hba] using hcoord
    · have hzb : (j ∘ ofComplex) (z : ℂ) ≠ b := by
        simpa [ofComplex_apply, hz] using Ne.symm hba
      exact (hj.continuousAt.eventually_ne hzb).filter_mono nhdsWithin_le_nhds
  induction A.support using Finset.induction_on with
  | empty => simp
  | @insert b s hbs ih =>
      filter_upwards [hvalue b, ih] with w hwb hws
      simp [hwb, hws]

/-- The full reconstructed packet has pole order exactly `3(H+1)` at `ρ` when its largest
nonzero intrinsic coefficient lies over `a = 0`. -/
theorem InteriorPolePacket.meromorphicOrderAt_evalJ_zero_ρ
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (ha : a.1 = 0) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0)
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0) :
    meromorphicOrderAt (u.evalJ ∘ ofComplex) (ρ : ℂ) =
      -(3 * (H.1 + 1) : ℤ) := by
  apply u.meromorphicOrderAt_evalJ_eq_of_inverseJSubPow a ρ
    (by rw [j_ρ, ha]) H hmax hH
  · exact meromorphicAt_inverseJSubPow a.1 (H.1 + 1) ρ
  · simpa [ha] using meromorphicOrderAt_inverseJSubPow_zero_ρ (H.1 + 1)
  · exact WithTop.coe_ne_top

/-- The full reconstructed packet has pole order exactly `2(H+1)` at `i` when its largest
nonzero intrinsic coefficient lies over `a = 1728`. -/
theorem InteriorPolePacket.meromorphicOrderAt_evalJ_1728_I
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (ha : a.1 = 1728) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0)
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0) :
    meromorphicOrderAt (u.evalJ ∘ ofComplex) Complex.I =
      -(2 * (H.1 + 1) : ℤ) := by
  apply u.meromorphicOrderAt_evalJ_eq_of_inverseJSubPow a I
    (by rw [j_I, ha]) H hmax hH
  · exact meromorphicAt_inverseJSubPow a.1 (H.1 + 1) I
  · simpa [ha, coe_I] using meromorphicOrderAt_inverseJSubPow_1728_I (H.1 + 1)
  · exact WithTop.coe_ne_top

/-- At a supplied unramified point, the full reconstructed packet has pole order exactly
`H+1`; the regular tail cannot cancel its largest intrinsic coefficient. -/
theorem InteriorPolePacket.meromorphicOrderAt_evalJ_value_of_deriv_ne_zero
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support) (z : ℍ)
    (ha : a.1 = j z) (H : Fin (A.multiplicity a))
    (hmax : ∀ h : Fin (A.multiplicity a), H < h → u.principalCoeff ⟨a, h⟩ = 0)
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0)
    (hderiv : deriv ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) ≠ 0) :
    meromorphicOrderAt (u.evalJ ∘ ofComplex) (z : ℂ) = -(H.1 + 1 : ℤ) := by
  apply u.meromorphicOrderAt_evalJ_eq_of_inverseJSubPow a z ha.symm H hmax hH
  · exact meromorphicAt_inverseJSubPow a.1 (H.1 + 1) z
  · simpa [ha] using
      meromorphicOrderAt_inverseJSubPow_value_of_deriv_ne_zero z (H.1 + 1) hderiv
  · simp

/-- At `ρ`, a genuinely largest intrinsic `a = 0` coefficient gives exact pole order
`3(H+1)` for the full leading expression, including its analytic coordinate unit. -/
theorem InteriorPolePacket.meromorphicOrderAt_leadingPrincipalAtJ_zero_ρ
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (ha : a.1 = 0) (H : Fin (A.multiplicity a))
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0) :
    meromorphicOrderAt (u.leadingPrincipalAtJ a H ∘ ofComplex) (ρ : ℂ) =
      -(3 * (H.1 + 1) : ℤ) := by
  let U := u.localPrincipalUnitPolynomial a H
  let g : ℍ → ℂ := fun z ↦ U.eval (j z - a.1)
  have hg : AnalyticAt ℂ (g ∘ ofComplex) (ρ : ℂ) := by
    have hp := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (Polynomial.mdifferentiable_aeval_j (R := ℂ) (U.comp (X - C a.1))) ρ.im_pos
    convert hp using 1
    funext w
    simp [g, U, eval_comp]
  have hgz : (g ∘ ofComplex) (ρ : ℂ) ≠ 0 := by
    rw [show (g ∘ ofComplex) (ρ : ℂ) =
      (u.localPrincipalUnitPolynomial a H).eval (j ρ - a.1) by
        simp [g, U, ofComplex_apply],
      u.localPrincipalUnit_evalJ_zero_ρ a ha H]
    exact hH
  rw [show u.leadingPrincipalAtJ a H ∘ ofComplex =
      (g ∘ ofComplex) * (inverseJSubPow 0 (H.1 + 1) ∘ ofComplex) by
    funext w
    simp [leadingPrincipalAtJ, g, U, ha]]
  have hmul : meromorphicOrderAt
      ((g ∘ ofComplex) * (inverseJSubPow 0 (H.1 + 1) ∘ ofComplex)) (ρ : ℂ) =
      meromorphicOrderAt (inverseJSubPow 0 (H.1 + 1) ∘ ofComplex) (ρ : ℂ) := by
    exact meromorphicOrderAt_mul_of_ne_zero hg hgz
  rw [hmul, meromorphicOrderAt_inverseJSubPow_zero_ρ]
  norm_cast

/-- At `i`, a genuinely largest intrinsic `a = 1728` coefficient gives exact pole order
`2(H+1)` for the full leading expression, including its analytic coordinate unit. -/
theorem InteriorPolePacket.meromorphicOrderAt_leadingPrincipalAtJ_1728_I
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support)
    (ha : a.1 = 1728) (H : Fin (A.multiplicity a))
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0) :
    meromorphicOrderAt (u.leadingPrincipalAtJ a H ∘ ofComplex) Complex.I =
      -(2 * (H.1 + 1) : ℤ) := by
  let U := u.localPrincipalUnitPolynomial a H
  let g : ℍ → ℂ := fun z ↦ U.eval (j z - a.1)
  have hg : AnalyticAt ℂ (g ∘ ofComplex) Complex.I := by
    rw [← coe_I]
    have hp := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (Polynomial.mdifferentiable_aeval_j (R := ℂ) (U.comp (X - C a.1))) I.im_pos
    convert hp using 1
    funext w
    simp [g, U, eval_comp]
  have hgz : (g ∘ ofComplex) Complex.I ≠ 0 := by
    have hOf : ofComplex Complex.I = I := by
      rw [← coe_I]
      exact ofComplex_apply I
    rw [show (g ∘ ofComplex) Complex.I =
      (u.localPrincipalUnitPolynomial a H).eval (j I - a.1) by
        simp [g, U, hOf],
      u.localPrincipalUnit_evalJ_1728_I a ha H]
    exact hH
  rw [show u.leadingPrincipalAtJ a H ∘ ofComplex =
      (g ∘ ofComplex) * (inverseJSubPow 1728 (H.1 + 1) ∘ ofComplex) by
    funext w
    simp [leadingPrincipalAtJ, g, U, ha]]
  have hmul : meromorphicOrderAt
      ((g ∘ ofComplex) * (inverseJSubPow 1728 (H.1 + 1) ∘ ofComplex)) Complex.I =
      meromorphicOrderAt (inverseJSubPow 1728 (H.1 + 1) ∘ ofComplex) Complex.I := by
    exact meromorphicOrderAt_mul_of_ne_zero hg hgz
  rw [hmul, meromorphicOrderAt_inverseJSubPow_1728_I]
  norm_cast

/-- At a supplied unramified point, a genuinely largest intrinsic coefficient gives exact
pole order `H+1` for the full leading expression. -/
theorem InteriorPolePacket.meromorphicOrderAt_leadingPrincipalAtJ_value_of_deriv_ne_zero
    {A : InteriorPoleData} (u : InteriorPolePacket A) (a : ↑A.support) (z : ℍ)
    (ha : a.1 = j z) (H : Fin (A.multiplicity a))
    (hH : u.principalCoeff ⟨a, H⟩ ≠ 0)
    (hderiv : deriv ((j - fun _ ↦ j z) ∘ ofComplex) (z : ℂ) ≠ 0) :
    meromorphicOrderAt (u.leadingPrincipalAtJ a H ∘ ofComplex) (z : ℂ) =
      -(H.1 + 1 : ℤ) := by
  let U := u.localPrincipalUnitPolynomial a H
  let g : ℍ → ℂ := fun w ↦ U.eval (j w - a.1)
  have hg : AnalyticAt ℂ (g ∘ ofComplex) (z : ℂ) := by
    have hp := TauCeti.UpperHalfPlane.analyticAt_comp_ofComplex
      (Polynomial.mdifferentiable_aeval_j (R := ℂ) (U.comp (X - C a.1))) z.im_pos
    convert hp using 1
    funext w
    simp [g, U, eval_comp]
  have hgz : (g ∘ ofComplex) (z : ℂ) ≠ 0 := by
    rw [show (g ∘ ofComplex) (z : ℂ) =
      (u.localPrincipalUnitPolynomial a H).eval (j z - a.1) by
        simp [g, U, ofComplex_apply],
      u.localPrincipalUnit_evalJ_value a z ha H]
    exact hH
  rw [show u.leadingPrincipalAtJ a H ∘ ofComplex =
      (g ∘ ofComplex) * (inverseJSubPow (j z) (H.1 + 1) ∘ ofComplex) by
    funext w
    simp [leadingPrincipalAtJ, g, U, ha]]
  have hmul : meromorphicOrderAt
      ((g ∘ ofComplex) * (inverseJSubPow (j z) (H.1 + 1) ∘ ofComplex)) (z : ℂ) =
      meromorphicOrderAt
        (inverseJSubPow (j z) (H.1 + 1) ∘ ofComplex) (z : ℂ) := by
    exact meromorphicOrderAt_mul_of_ne_zero hg hgz
  rw [hmul,
    meromorphicOrderAt_inverseJSubPow_value_of_deriv_ne_zero z (H.1 + 1) hderiv]
  norm_cast

/-- The Laurent dictionary above converges to the actual rational tail sufficiently high in the
upper half-plane.  Thus later coefficient formulae are not merely formal identities. -/
theorem hasSum_laurentQExpansion_inverseJSubPow (a : ℂ) (h : ℕ) :
    ∀ᶠ z : ℍ in atImInfty,
      HasSum (fun n : ℤ ↦
        (UpperHalfPlane.laurentQExpansion 1 (inverseJSubPow a h)).coeff n *
          Function.Periodic.qParam 1 z ^ n) (inverseJSubPow a h z) := by
  apply UpperHalfPlane.hasSum_laurentQExpansion one_pos
  · intro z
    exact congrArg (fun x ↦ 1 / (x - a) ^ h) (periodic_j_comp_ofComplex z)
  · exact meromorphicAt_cuspFunction_inverseJSubPow a h

/-- Every genuine rational tail tends to zero at the cusp.  This is the analytic input behind
the fact that the tails have strictly positive `q`-order and hence do not alter the finite
coefficient packet at exponents `-N, ..., 0`. -/
theorem tendsto_inverseJSubPow_atImInfty (a : ℂ) {h : ℕ} (hh : 0 < h) :
    Tendsto (inverseJSubPow a h) atImInfty (nhds 0) := by
  have hq := qParam_tendsto_atImInfty one_pos
  have hden :
      Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 z * (j z - a)) atImInfty (nhds 1) := by
    convert tendsto_qParam_mul_j_atImInfty.sub (hq.const_mul a) using 1
    · funext z
      ring
    · ring
  have hquot := (hq.pow h).div (hden.pow h) (by simp)
  convert hquot using 1
  · funext z
    have hq0 : Function.Periodic.qParam 1 z ≠ 0 := Function.Periodic.qParam_ne_zero _
    simp only [inverseJSubPow]
    by_cases hx : j z - a = 0
    · simp [hx, Nat.ne_of_gt hh]
    · apply (div_eq_div_iff (pow_ne_zero _ hx)
          (pow_ne_zero _ (mul_ne_zero hq0 hx))).2
      simp [mul_pow]
  · simp [Nat.ne_of_gt hh]

/-- Eventual equality high in the upper half-plane becomes equality of punctured cusp germs. -/
theorem cuspFunction_eventuallyEq_of_eventuallyEq_atImInfty {f g : ℍ → ℂ}
    (hfg : f =ᶠ[atImInfty] g) :
    cuspFunction 1 f =ᶠ[nhdsWithin 0 {0}ᶜ] cuspFunction 1 g := by
  filter_upwards [self_mem_nhdsWithin,
    (tendsto_comap_im_ofComplex.comp (Function.Periodic.invQParam_tendsto one_pos)).eventually
      hfg] with q hq hq'
  rw [TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq,
    TauCeti.UpperHalfPlane.cuspFunction_of_ne_zero hq]
  exact hq'

/-- Meromorphy of a cusp germ transfers across eventual equality at `i∞`. -/
theorem meromorphicAt_cuspFunction_of_eventuallyEq_atImInfty {f g : ℍ → ℂ}
    (hfg : f =ᶠ[atImInfty] g) (hg : MeromorphicAt (cuspFunction 1 g) 0) :
    MeromorphicAt (cuspFunction 1 f) 0 :=
  hg.congr (cuspFunction_eventuallyEq_of_eventuallyEq_atImInfty hfg).symm

private theorem eventually_j_ne (a : ℂ) : ∀ᶠ z : ℍ in atImInfty, j z ≠ a := by
  have hq := qParam_tendsto_atImInfty one_pos
  have hden :
      Tendsto (fun z : ℍ ↦ Function.Periodic.qParam 1 z * (j z - a)) atImInfty (nhds 1) := by
    convert tendsto_qParam_mul_j_atImInfty.sub (hq.const_mul a) using 1
    · funext z
      ring
    · ring
  filter_upwards [hden.eventually (Metric.ball_mem_nhds 1 one_pos)] with z hz
  intro hja
  rw [hja, sub_self, mul_zero] at hz
  simp at hz

/-- Sufficiently high at the cusp, `j` avoids any prescribed finite set of complex values. -/
theorem eventually_j_not_mem_finset (s : Finset ℂ) :
    ∀ᶠ z : ℍ in atImInfty, j z ∉ s := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      filter_upwards [eventually_j_ne a, ih] with z hza hzs
      simp [hza, hzs]


end
end ModularForm
end TauCeti

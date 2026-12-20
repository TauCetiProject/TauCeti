/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.TimeTransport
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Bitorsor
public import TauCeti.FieldTheory.RatFunc.Matrix

/-!
# Framing uniqueness and automorphism bitorsors for rational q-difference systems

This file establishes three complementary ingredients for uniqueness of horizontal maps and
time transport of matrix difference systems `σ(Y) = A Y`. The bitorsor description requires a
horizontal isomorphism. The framing point must be nonzero, the horizontal maps regular there,
and `A⁻¹` and `B` regular on its forward orbit. For infinite-order `q`, such a framing
determines the horizontal map, and hence determines a transport cocycle given such data
for each generator.
-/

public section

noncomputable section

open CategoryTheory Matrix Matrix.GeneralLinearGroup
open TauCeti.AutomorphicBundles TauCeti.RationalSpecialization

universe u

namespace TauCeti.MatrixDifferenceSystem

/-! ### Orbit propagation and framing uniqueness -/

section FramingUniqueness

variable {K : Type*} [Field K] {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]

private theorem map_rescale_eq_mul_inv_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H) :
    H.map (TauCeti.RatFunc.rescale q) = B * H * (A⁻¹ : GL n (RatFunc K)).val := by
  rw [← hH, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]

/-- One forward propagation step for regularity: if `H(q z) A(z) = B(z) H(z)` and `A⁻¹`, `B`,
and `H` are regular at `t`, then `H` is regular at `q * t`. -/
theorem isRegularMatrixAt_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val)
    (hB : IsRegularMatrixAt t B) (hreg : IsRegularMatrixAt t H) :
    IsRegularMatrixAt ((q : K) * t) H := by
  rw [← isRegularMatrixAt_map_rescale_iff q t H, map_rescale_eq_mul_inv_of_horizontal hH]
  exact (hB.mul hreg).mul hAinv

/-- One forward propagation step for evaluation: if `H(q z) A(z) = B(z) H(z)` and `A⁻¹`, `B`,
and `H` are regular at `t`, then `H(q * t) = B(t) * H(t) * (A⁻¹)(t)`. -/
theorem map_eval_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : IsRegularMatrixAt t (A⁻¹ : GL n (RatFunc K)).val)
    (hB : IsRegularMatrixAt t B) (hreg : IsRegularMatrixAt t H) :
    H.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) * t)) =
      B.map (_root_.RatFunc.eval (RingHom.id K) t) *
        H.map (_root_.RatFunc.eval (RingHom.id K) t) *
          (A⁻¹ : GL n (RatFunc K)).val.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  rw [← map_eval_map_rescale q t H, map_rescale_eq_mul_inv_of_horizontal hH,
    map_eval_mul_of_isRegularMatrixAt (hB.mul hreg) hAinv,
    map_eval_mul_of_isRegularMatrixAt hB hreg]

/-- Forward orbit propagation of regularity along `q^ℕ * z₀`. -/
theorem isRegularMatrixAt_pow_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {z₀ : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) B)
    (hreg : IsRegularMatrixAt z₀ H) (k : ℕ) :
    IsRegularMatrixAt ((q : K) ^ k * z₀) H := by
  induction k with
  | zero => simpa using hreg
  | succ k ih =>
    have hstep : (q : K) ^ (k + 1) * z₀ = (q : K) * ((q : K) ^ k * z₀) := by
      rw [pow_succ', mul_assoc]
    rw [hstep]
    exact isRegularMatrixAt_mul_of_horizontal hH (hAinv k) (hB k) ih

/-- Forward orbit propagation of vanishing along `q^ℕ * z₀`. -/
theorem map_eval_pow_mul_eq_zero_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {z₀ : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * z₀) B)
    (hreg : IsRegularMatrixAt z₀ H)
    (hval : H.map (_root_.RatFunc.eval (RingHom.id K) z₀) = 0) (k : ℕ) :
    H.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) ^ k * z₀)) = 0 := by
  induction k with
  | zero => simpa using hval
  | succ k ih =>
    have hstep : (q : K) ^ (k + 1) * z₀ = (q : K) * ((q : K) ^ k * z₀) := by
      rw [pow_succ', mul_assoc]
    rw [hstep, map_eval_mul_of_horizontal hH (hAinv k) (hB k)
      (isRegularMatrixAt_pow_mul_of_horizontal hH hAinv hB hreg k), ih]
    simp

/-- If `H(q z) A(z) = B(z) H(z)`, regularity of `A` and `B⁻¹` at `t` and of `H`
at `q * t` implies regularity of `H` at `t`. -/
theorem isRegularMatrixAt_of_horizontal_mul [DecidableEq m] {q : Kˣ}
    {A : GL n (RatFunc K)} {B : GL m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (hA : IsRegularMatrixAt t A.val) (hBinv : IsRegularMatrixAt t (B⁻¹ : GL m (RatFunc K)).val)
    (hreg : IsRegularMatrixAt ((q : K) * t) H) : IsRegularMatrixAt t H := by
  have hback : H = (B⁻¹ : GL m (RatFunc K)).val * H.map (TauCeti.RatFunc.rescale q) * A.val := by
    rw [Matrix.mul_assoc, hH, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [hback]
  exact (hBinv.mul ((isRegularMatrixAt_map_rescale_iff q t H).mpr hreg)).mul hA

/-- Full `q^ℤ`-orbit propagation of regularity when the orbit avoids `singularSupport A` and
`singularSupport B`. -/
theorem isRegularMatrixAt_zpow_mul_of_horizontal [DecidableEq m] {q z₀ : Kˣ}
    {A : GL n (RatFunc K)} {B : GL m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (horbit : ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ singularSupport A ∪ singularSupport B)
    (hreg : IsRegularMatrixAt (z₀ : K) H) (k : ℤ) :
    IsRegularMatrixAt ((q ^ k * z₀ : Kˣ) : K) H := by
  have hmem (j : ℤ) := horbit j
  induction k using Int.induction_on with
  | zero => simpa using hreg
  | succ k ih =>
    have hk := (notMem_singularSupport_iff.mp (fun h ↦ hmem k (Or.inl h))).2
    have hB := (notMem_singularSupport_iff.mp (fun h ↦ hmem k (Or.inr h))).1
    have hstep : ((q ^ ((k : ℤ) + 1) * z₀ : Kˣ) : K) = (q : K) * ((q ^ (k : ℤ) * z₀ : Kˣ) : K) := by
      rw [zpow_add_one, mul_comm (q ^ (k : ℤ)) q]; simp [mul_assoc]
    rw [hstep]
    exact isRegularMatrixAt_mul_of_horizontal hH hk hB ih
  | pred k ih =>
    let t := ((q ^ (-(k : ℤ) - 1) * z₀ : Kˣ) : K)
    have hqt : (q : K) * t = ((q ^ (-(k : ℤ)) * z₀ : Kˣ) : K) := by
      have : q * (q ^ (-(k : ℤ) - 1) * z₀) = q ^ (-(k : ℤ)) * z₀ := by
        rw [← mul_assoc, ← zpow_one_add, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
      exact congrArg Units.val this
    have hA : IsRegularMatrixAt t A.val :=
      (notMem_singularSupport_iff.mp (fun h ↦ hmem (-(k : ℤ) - 1) (Or.inl h))).1
    have hBinv : IsRegularMatrixAt t (B⁻¹ : GL m (RatFunc K)).val :=
      (notMem_singularSupport_iff.mp (fun h ↦ hmem (-(k : ℤ) - 1) (Or.inr h))).2
    exact isRegularMatrixAt_of_horizontal_mul hH hA hBinv (by rwa [hqt])

/-- **Vanishing from a single framing point.** If `q` has infinite multiplicative order and a
rational horizontal matrix `H` satisfying `H(q z) A(z) = B(z) H(z)` is regular at `z₀` and
vanishes there, with `A⁻¹` and `B` regular on the forward orbit `q^ℕ * z₀`, then `H = 0`. -/
theorem eq_zero_of_horizontal_eval_eq_zero {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : GL n (RatFunc K)} {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B)
    (hreg : IsRegularMatrixAt (z₀ : K) H)
    (hval : H.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) = 0) : H = 0 := by
  let S : Set K := Set.range fun k : ℕ ↦ (q : K) ^ k * (z₀ : K)
  have hS : S.Infinite :=
    Set.infinite_range_of_injective (Units.injective_pow_mul_of_not_isOfFinOrder hq)
  ext i j
  refine _root_.RatFunc.eq_zero_of_infinite_eval_eq_zero hS ?_
  · rintro _ ⟨k, rfl⟩
    have h0 := congr_fun₂ (map_eval_pow_mul_eq_zero_of_horizontal hH hAinv hB hreg hval k) i j
    simpa only [Matrix.map_apply, Matrix.zero_apply] using h0

/-- **Framing uniqueness for rational horizontal maps.** If `q` has infinite multiplicative
order, two horizontal matrices `H₁, H₂` regular at `z₀` with the same value at `z₀` coincide,
provided `A⁻¹` and `B` are regular along the forward orbit `q^ℕ * z₀`. -/
theorem eq_of_horizontal_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : GL n (RatFunc K)} {B : Matrix m m (RatFunc K)} {H₁ H₂ : Matrix m n (RatFunc K)}
    (hH₁ : H₁.map (TauCeti.RatFunc.rescale q) * A.val = B * H₁)
    (hH₂ : H₂.map (TauCeti.RatFunc.rescale q) * A.val = B * H₂)
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B)
    (hreg₁ : IsRegularMatrixAt (z₀ : K) H₁) (hreg₂ : IsRegularMatrixAt (z₀ : K) H₂)
    (hval : H₁.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      H₂.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : H₁ = H₂ := by
  refine sub_eq_zero.mp (eq_zero_of_horizontal_eval_eq_zero hq ?_ hAinv hB (hreg₁.sub hreg₂) ?_)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.mul_sub, hH₁, hH₂]
  · rw [map_eval_sub_of_isRegularMatrixAt hreg₁ hreg₂, hval, sub_self]

/-- Categorical form of framing uniqueness for morphisms in
`MatrixDifferenceSystem (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom`. -/
theorem hom_eq_of_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A B : MatrixDifferenceSystem (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom}
    {f₁ f₂ : A ⟶ B}
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
      (A.matrix⁻¹ : GL (Fin A.size) (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B.matrix.val)
    (hreg₁ : IsRegularMatrixAt (z₀ : K) f₁.val) (hreg₂ : IsRegularMatrixAt (z₀ : K) f₂.val)
    (hval : f₁.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      f₂.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : f₁ = f₂ :=
  hom_ext (eq_of_horizontal_eval_eq hq f₁.property f₂.property hAinv hB hreg₁ hreg₂ hval)

/-- Framing uniqueness for horizontal isomorphisms in `horizontalIsos`. -/
theorem eq_of_mem_horizontalIsos_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A B G₁ G₂ : GL n (RatFunc K)}
    (hAinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
      (A⁻¹ : GL n (RatFunc K)).val)
    (hB : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) B.val)
    (h₁ : G₁ ∈ horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B)
    (h₂ : G₂ ∈ horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B)
    (hreg₁ : IsRegularMatrixAt (z₀ : K) G₁.val) (hreg₂ : IsRegularMatrixAt (z₀ : K) G₂.val)
    (hval : G₁.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      G₂.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : G₁ = G₂ :=
  Units.ext (eq_of_horizontal_eval_eq hq
    (mem_horizontalIsos.mp h₁) (mem_horizontalIsos.mp h₂) hAinv hB hreg₁ hreg₂ hval)

/-- For an infinite-order shift, a horizontal map is regular at the initial point if the
source matrix and the inverse target matrix are regular on the forward orbit. -/
theorem isRegularMatrixAt_of_horizontal [DecidableEq m] {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : GL n (RatFunc K)} {B : GL m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (hA : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) A.val)
    (hBinv : ∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
      (B⁻¹ : GL m (RatFunc K)).val) :
    IsRegularMatrixAt (z₀ : K) H := by
  let z (k : ℕ) := (q : K) ^ k * (z₀ : K)
  have hinf : (Set.range z).Infinite :=
    Set.infinite_range_of_injective (Units.injective_pow_mul_of_not_isOfFinOrder hq)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
    hinf.exists_notMem_finite (finite_setOf_not_isRegularMatrixAt H)
  have hreg : IsRegularMatrixAt (z k) H := not_not.mp hk
  clear hk
  induction k with
  | zero => simpa [z] using hreg
  | succ k ih =>
    apply ih
    exact isRegularMatrixAt_of_horizontal_mul hH (hA k) (hBinv k) (by
      simpa only [z, pow_succ', mul_assoc] using hreg)

/-- For an infinite-order shift, forward avoidance of both singular supports forces a
horizontal map to be regular at the initial point. -/
theorem isRegularMatrixAt_of_horizontal_of_notMem_singularSupport [DecidableEq m]
    {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q) {A : GL n (RatFunc K)} {B : GL m (RatFunc K)}
    {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (horbit : ∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉ singularSupport A ∪ singularSupport B) :
    IsRegularMatrixAt (z₀ : K) H :=
  isRegularMatrixAt_of_horizontal hq hH
    (fun k ↦ (notMem_singularSupport_iff.mp (fun h ↦ horbit k (Or.inl h))).1)
    (fun k ↦ (notMem_singularSupport_iff.mp (fun h ↦ horbit k (Or.inr h))).2)

/-- Evaluation at a framing point `z₀` whose forward orbit avoids the poles of `A` and `A⁻¹` is
injective on all horizontal automorphisms of `A` when `q` has infinite order. -/
theorem injOn_eval_horizontalAut {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q) (A : GL n (RatFunc K))
    (horbit : ∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉ singularSupport A) :
    Set.InjOn (fun U : GL n (RatFunc K) ↦ U.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)))
      (horizontalAut (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A : Set (GL n _)) := by
  intro U₁ hU₁ U₂ hU₂ hval
  replace hU₁ := mem_horizontalAut.mp hU₁
  replace hU₂ := mem_horizontalAut.mp hU₂
  have hA := fun k ↦ (notMem_singularSupport_iff.mp (horbit k)).1
  have hAinv := fun k ↦ (notMem_singularSupport_iff.mp (horbit k)).2
  exact Units.ext (eq_of_horizontal_eval_eq hq hU₁ hU₂ hAinv hA
    (isRegularMatrixAt_of_horizontal hq hU₁ hA hAinv)
    (isRegularMatrixAt_of_horizontal hq hU₂ hA hAinv) hval)

end FramingUniqueness

/-! ### Uniqueness of framed time transport -/

section FramedTimeTransport

variable {K : Type*} [Field K] {G τ : Type*} {r : ℕ}

/-- For infinite-order `q`, two time-transport cocycles coincide if, for every arrow
`(g, t)`, there is a framing point `z₀` whose forward orbit avoids poles of `(A t)⁻¹` and
`A (g • t)` and at which both transport matrices are regular and have the same value. -/
theorem IsTimeTransport.eq_of_eval_eq [Monoid G] [MulAction G τ] {q : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : τ → GL (Fin r) (RatFunc K)}
    {B₁ B₂ : AutomorphyFactor G τ (GL (Fin r) (RatFunc K))}
    (hB₁ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₁)
    (hB₂ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₂)
    (hframe : ∀ g t, ∃ z₀ : Kˣ,
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
        ((A t)⁻¹ : GL (Fin r) (RatFunc K)).val) ∧
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K)) (A (g • t)).val) ∧
      IsRegularMatrixAt (z₀ : K) (B₁ g t).val ∧
      IsRegularMatrixAt (z₀ : K) (B₂ g t).val ∧
      (B₁ g t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
        (B₂ g t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) :
    B₁ = B₂ := by
  ext g t
  obtain ⟨z₀, hAinv, hB, hreg₁, hreg₂, hval⟩ := hframe g t
  exact congr_fun₂ (eq_of_horizontal_eval_eq hq (hB₁.horizontal g t) (hB₂.horizontal g t)
    hAinv hB hreg₁ hreg₂ hval) _ _

/-- For infinite-order `q` and a surjection `π : FreeGroup ι →* G`, equality on generators
suffices. For each generator and parameter the two transports must agree and be regular at
a nonzero framing point whose forward orbit avoids poles of the source inverse and target. -/
theorem IsTimeTransport.eq_of_eval_eq_generators [Group G] [MulAction G τ] {ι : Type*} {q : Kˣ}
    (hq : ¬ IsOfFinOrder q)
    (π : FreeGroup ι →* G) (hπ : Function.Surjective π)
    {A : τ → GL (Fin r) (RatFunc K)}
    {B₁ B₂ : AutomorphyFactor G τ (GL (Fin r) (RatFunc K))}
    (hB₁ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₁)
    (hB₂ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₂)
    (hframe : ∀ i t, ∃ z₀ : Kˣ,
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
        ((A t)⁻¹ : GL (Fin r) (RatFunc K)).val) ∧
      (∀ k : ℕ, IsRegularMatrixAt ((q : K) ^ k * (z₀ : K))
        (A (π (FreeGroup.of i) • t)).val) ∧
      IsRegularMatrixAt (z₀ : K) (B₁ (π (FreeGroup.of i)) t).val ∧
      IsRegularMatrixAt (z₀ : K) (B₂ (π (FreeGroup.of i)) t).val ∧
      (B₁ (π (FreeGroup.of i)) t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
        (B₂ (π (FreeGroup.of i)) t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) :
    B₁ = B₂ := by
  refine AutomorphyFactor.ext_of_surjective π hπ
    (B := fun i t ↦ B₂ (π (FreeGroup.of i)) t) (fun i t ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨z₀, hAinv, hB, hreg₁, hreg₂, hval⟩ := hframe i t
  exact Units.ext (eq_of_horizontal_eval_eq hq
    (hB₁.horizontal (π (FreeGroup.of i)) t) (hB₂.horizontal (π (FreeGroup.of i)) t)
    hAinv hB hreg₁ hreg₂ hval)

end FramedTimeTransport

end TauCeti.MatrixDifferenceSystem

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.TimeTransport
public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.Bitorsor
public import TauCeti.FieldTheory.RatFunc.Matrix
import TauCeti.LinearAlgebra.Matrix.SubalgebraEntries

/-!
# Framing uniqueness for rational q-difference systems

The horizontal equation propagates regularity and vanishing along rescaling orbits. For a shift
of infinite order, evaluation at one nonzero framing point determines a regular horizontal map
when the inverse source matrix and target matrix are regular on the forward orbit.

`mem_matrix_regularSubring_of_horizontal` gives regularity at the framing point when the source
matrix and inverse target matrix are regular along its forward orbit. Together these results give
injectivity of evaluation on horizontal isomorphisms when the orbit avoids the singular
supports of both systems. Framing values also determine time-transport cocycles, and equality
on generators suffices for a group given by generators.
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
theorem mem_matrix_regularSubring_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring t : Set _).matrix)
    (hB : B ∈ (regularSubring t : Set _).matrix) (hreg : H ∈ (regularSubring t : Set _).matrix) :
    H ∈ (regularSubring ((q : K) * t) : Set _).matrix := by
  rw [← map_rescale_mem_matrix_regularSubring_iff q t H, map_rescale_eq_mul_inv_of_horizontal hH]
  exact Matrix.mul_apply_mem (Matrix.mul_apply_mem hB hreg) hAinv

/-- One forward propagation step for evaluation: if `H(q z) A(z) = B(z) H(z)` and `A⁻¹`, `B`,
and `H` are regular at `t`, then `H(q * t) = B(t) * H(t) * (A⁻¹)(t)`. -/
theorem map_eval_mul_eq_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring t : Set _).matrix)
    (hB : B ∈ (regularSubring t : Set _).matrix) (hreg : H ∈ (regularSubring t : Set _).matrix) :
    H.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) * t)) =
      B.map (_root_.RatFunc.eval (RingHom.id K) t) *
        H.map (_root_.RatFunc.eval (RingHom.id K) t) *
          (A⁻¹ : GL n (RatFunc K)).val.map (_root_.RatFunc.eval (RingHom.id K) t) := by
  rw [← map_eval_map_rescale q t H, map_rescale_eq_mul_inv_of_horizontal hH,
    map_eval_mul_of_mem_matrix_regularSubring (Matrix.mul_apply_mem hB hreg) hAinv,
    map_eval_mul_of_mem_matrix_regularSubring hB hreg]

/-- Forward orbit propagation of regularity along `q^ℕ * z₀`. -/
theorem mem_matrix_regularSubring_pow_mul_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {z₀ : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ,
      (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hB : ∀ k : ℕ, B ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hreg : H ∈ (regularSubring z₀ : Set _).matrix) (k : ℕ) :
    H ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix := by
  induction k with
  | zero => simpa using hreg
  | succ k ih =>
    have hstep : (q : K) ^ (k + 1) * z₀ = (q : K) * ((q : K) ^ k * z₀) := by
      rw [pow_succ', mul_assoc]
    rw [hstep]
    exact mem_matrix_regularSubring_mul_of_horizontal hH (hAinv k) (hB k) ih

/-- Forward orbit propagation of vanishing along `q^ℕ * z₀`. -/
theorem map_eval_pow_mul_eq_zero_of_horizontal {q : Kˣ} {A : GL n (RatFunc K)}
    {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)} {z₀ : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ,
      (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hB : ∀ k : ℕ, B ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hreg : H ∈ (regularSubring z₀ : Set _).matrix)
    (hval : H.map (_root_.RatFunc.eval (RingHom.id K) z₀) = 0) (k : ℕ) :
    H.map (_root_.RatFunc.eval (RingHom.id K) ((q : K) ^ k * z₀)) = 0 := by
  induction k with
  | zero => simpa using hval
  | succ k ih =>
    have hstep : (q : K) ^ (k + 1) * z₀ = (q : K) * ((q : K) ^ k * z₀) := by
      rw [pow_succ', mul_assoc]
    rw [hstep, map_eval_mul_eq_of_horizontal hH (hAinv k) (hB k)
      (mem_matrix_regularSubring_pow_mul_of_horizontal hH hAinv hB hreg k), ih]
    simp

/-- If `H(q z) A(z) = B(z) H(z)`, regularity of `A` and `B⁻¹` at `t` and of `H`
at `q * t` implies regularity of `H` at `t`. -/
theorem mem_matrix_regularSubring_of_horizontal_of_mem_mul [DecidableEq m] {q : Kˣ}
    {A : GL n (RatFunc K)} {B : GL m (RatFunc K)} {H : Matrix m n (RatFunc K)} {t : K}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (hA : A.val ∈ (regularSubring t : Set _).matrix)
    (hBinv : (B⁻¹ : GL m (RatFunc K)).val ∈ (regularSubring t : Set _).matrix)
    (hreg : H ∈ (regularSubring ((q : K) * t) : Set _).matrix) :
    H ∈ (regularSubring t : Set _).matrix := by
  have hback : H = (B⁻¹ : GL m (RatFunc K)).val * H.map (TauCeti.RatFunc.rescale q) * A.val := by
    rw [Matrix.mul_assoc, hH, ← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]
  rw [hback]
  exact Matrix.mul_apply_mem
    (Matrix.mul_apply_mem hBinv ((map_rescale_mem_matrix_regularSubring_iff q t H).mpr hreg)) hA

/-- Full `q^ℤ`-orbit propagation of regularity when the orbit avoids `singularSupport A` and
`singularSupport B`. -/
theorem mem_matrix_regularSubring_zpow_mul_of_horizontal [DecidableEq m] {q z₀ : Kˣ}
    {A : GL n (RatFunc K)} {B : GL m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (horbit : ∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ singularSupport A ∪ singularSupport B)
    (hreg : H ∈ (regularSubring (z₀ : K) : Set _).matrix) (k : ℤ) :
    H ∈ (regularSubring ((q ^ k * z₀ : Kˣ) : K) : Set _).matrix := by
  induction k using Int.induction_on with
  | zero => simpa using hreg
  | succ k ih =>
    have hk := (notMem_singularSupport_iff.mp (fun h ↦ horbit k (Or.inl h))).2
    have hB := (notMem_singularSupport_iff.mp (fun h ↦ horbit k (Or.inr h))).1
    have hstep : ((q ^ ((k : ℤ) + 1) * z₀ : Kˣ) : K) = (q : K) * ((q ^ (k : ℤ) * z₀ : Kˣ) : K) := by
      rw [zpow_add_one, mul_comm (q ^ (k : ℤ)) q]; simp [mul_assoc]
    rw [hstep]
    exact mem_matrix_regularSubring_mul_of_horizontal hH hk hB ih
  | pred k ih =>
    let t := ((q ^ (-(k : ℤ) - 1) * z₀ : Kˣ) : K)
    have hqt : (q : K) * t = ((q ^ (-(k : ℤ)) * z₀ : Kˣ) : K) := by
      have : q * (q ^ (-(k : ℤ) - 1) * z₀) = q ^ (-(k : ℤ)) * z₀ := by
        rw [← mul_assoc, ← zpow_one_add, show (1 : ℤ) + (-(k : ℤ) - 1) = -(k : ℤ) by omega]
      simpa only [t, Units.val_mul] using congrArg Units.val this
    have hA : A.val ∈ (regularSubring t : Set _).matrix :=
      (notMem_singularSupport_iff.mp (fun h ↦ horbit (-(k : ℤ) - 1) (Or.inl h))).1
    have hBinv : (B⁻¹ : GL m (RatFunc K)).val ∈ (regularSubring t : Set _).matrix :=
      (notMem_singularSupport_iff.mp (fun h ↦ horbit (-(k : ℤ) - 1) (Or.inr h))).2
    exact mem_matrix_regularSubring_of_horizontal_of_mem_mul hH hA hBinv (by rwa [hqt])

/-- **Vanishing from a single framing point.** If `q` has infinite multiplicative order and a
rational horizontal matrix `H` satisfying `H(q z) A(z) = B(z) H(z)` is regular at `z₀` and
vanishes there, with `A⁻¹` and `B` regular on the forward orbit `q^ℕ * z₀`, then `H = 0`. -/
theorem eq_zero_of_horizontal_eval_eq_zero {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : GL n (RatFunc K)} {B : Matrix m m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B * H)
    (hAinv : ∀ k : ℕ,
      (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hB : ∀ k : ℕ, B ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hreg : H ∈ (regularSubring (z₀ : K) : Set _).matrix)
    (hval : H.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) = 0) : H = 0 := by
  let S : Set K := Set.range fun k : ℕ ↦ (q : K) ^ k * (z₀ : K)
  have hS : S.Infinite :=
    Set.infinite_range_of_injective (q.injective_pow_mul_of_not_isOfFinOrder hq)
  ext i j
  refine (H i j).eq_zero_of_infinite_eval_eq_zero hS ?_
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
    (hAinv : ∀ k : ℕ,
      (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hB : ∀ k : ℕ, B ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hreg₁ : H₁ ∈ (regularSubring (z₀ : K) : Set _).matrix)
    (hreg₂ : H₂ ∈ (regularSubring (z₀ : K) : Set _).matrix)
    (hval : H₁.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      H₂.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : H₁ = H₂ := by
  refine sub_eq_zero.mp (eq_zero_of_horizontal_eval_eq_zero hq ?_ hAinv hB
    ((regularSubring (z₀ : K)).toAddSubgroup.matrix.sub_mem hreg₁ hreg₂) ?_)
  · rw [Matrix.map_sub _ (map_sub _), Matrix.sub_mul, Matrix.mul_sub, hH₁, hH₂]
  · rw [map_eval_sub_of_mem_matrix_regularSubring hreg₁ hreg₂, hval, sub_self]

/-- Framing uniqueness for horizontal isomorphisms in `horizontalIsos`. -/
theorem eq_of_mem_horizontalIsos_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A B G₁ G₂ : GL n (RatFunc K)}
    (hAinv : ∀ k : ℕ,
      (A⁻¹ : GL n (RatFunc K)).val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hB : ∀ k : ℕ, B.val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (h₁ : G₁ ∈ horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B)
    (h₂ : G₂ ∈ horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B)
    (hreg₁ : G₁.val ∈ (regularSubring (z₀ : K) : Set _).matrix)
    (hreg₂ : G₂.val ∈ (regularSubring (z₀ : K) : Set _).matrix)
    (hval : G₁.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      G₂.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : G₁ = G₂ :=
  Units.ext (eq_of_horizontal_eval_eq hq
    (mem_horizontalIsos.mp h₁) (mem_horizontalIsos.mp h₂) hAinv hB hreg₁ hreg₂ hval)

/-- For an infinite-order shift, a horizontal map is regular at the initial point if the
source matrix and the inverse target matrix are regular on the forward orbit. -/
theorem mem_matrix_regularSubring_of_horizontal [DecidableEq m] {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : GL n (RatFunc K)} {B : GL m (RatFunc K)} {H : Matrix m n (RatFunc K)}
    (hH : H.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H)
    (hA : ∀ k : ℕ, A.val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix)
    (hBinv : ∀ k : ℕ,
      (B⁻¹ : GL m (RatFunc K)).val ∈ (regularSubring ((q : K) ^ k * z₀) : Set _).matrix) :
    H ∈ (regularSubring (z₀ : K) : Set _).matrix := by
  let z (k : ℕ) := (q : K) ^ k * (z₀ : K)
  have hinf : (Set.range z).Infinite :=
    Set.infinite_range_of_injective (q.injective_pow_mul_of_not_isOfFinOrder hq)
  obtain ⟨_, ⟨k, rfl⟩, hk⟩ :=
    hinf.exists_notMem_finite (finite_setOf_notMem_matrix_regularSubring H)
  have hreg : H ∈ (regularSubring (z k) : Set _).matrix := not_not.mp hk
  clear hk
  induction k with
  | zero => simpa [z] using hreg
  | succ k ih =>
    apply ih
    exact mem_matrix_regularSubring_of_horizontal_of_mem_mul hH (hA k) (hBinv k) (by
      simpa only [z, pow_succ', mul_assoc] using hreg)

/-- For `q` of infinite order, rectangular horizontal matrices agree if their evaluations
agree at a point whose forward orbit avoids the singular supports of both systems. -/
theorem eq_of_horizontal_eval_eq_of_forall_notMem_singularSupport [DecidableEq m] {q z₀ : Kˣ}
    (hq : ¬ IsOfFinOrder q) {A : GL n (RatFunc K)} {B : GL m (RatFunc K)}
    {H₁ H₂ : Matrix m n (RatFunc K)}
    (hH₁ : H₁.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H₁)
    (hH₂ : H₂.map (TauCeti.RatFunc.rescale q) * A.val = B.val * H₂)
    (horbit : ∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉ singularSupport A ∪ singularSupport B)
    (hval : H₁.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      H₂.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : H₁ = H₂ := by
  have hA k := notMem_singularSupport_iff.mp (fun h ↦ horbit k (Or.inl h))
  have hB k := notMem_singularSupport_iff.mp (fun h ↦ horbit k (Or.inr h))
  exact eq_of_horizontal_eval_eq hq hH₁ hH₂ (fun k ↦ (hA k).2) (fun k ↦ (hB k).1)
    (mem_matrix_regularSubring_of_horizontal hq hH₁ (fun k ↦ (hA k).1) (fun k ↦ (hB k).2))
    (mem_matrix_regularSubring_of_horizontal hq hH₂ (fun k ↦ (hA k).1) (fun k ↦ (hB k).2)) hval

/-- For `q` of infinite order, two horizontal morphisms agree if they have the same value at
a framing point whose forward orbit avoids the singular supports of the source and target. -/
theorem hom_eq_of_eval_eq {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A B : MatrixDifferenceSystem (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom}
    {f₁ f₂ : A ⟶ B}
    (horbit : ∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉
      singularSupport A.matrix ∪ singularSupport B.matrix)
    (hval : f₁.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
      f₂.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) : f₁ = f₂ :=
  hom_ext (eq_of_horizontal_eval_eq_of_forall_notMem_singularSupport hq
    f₁.property f₂.property horbit hval)

/-- Evaluation at a framing point whose forward orbit avoids both singular supports is
injective on horizontal isomorphisms when `q` has infinite order. -/
theorem injOn_eval_horizontalIsos {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q) (A B : GL n (RatFunc K))
    (horbit : ∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉ singularSupport A ∪ singularSupport B) :
    Set.InjOn (fun G : GL n (RatFunc K) ↦ G.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)))
      (horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B) := by
  intro G₁ h₁ G₂ h₂ hval
  exact Units.ext (eq_of_horizontal_eval_eq_of_forall_notMem_singularSupport hq
    (mem_horizontalIsos.mp h₁) (mem_horizontalIsos.mp h₂) horbit hval)

/-- If the quotient by powers of `q` is infinite, an infinite-order `q` admits a framing point
whose full orbit avoids both singular supports and whose evaluation distinguishes horizontal
isomorphisms. -/
theorem exists_injOn_eval_horizontalIsos {q : Kˣ} [Infinite (Kˣ ⧸ Subgroup.zpowers q)]
    (hq : ¬ IsOfFinOrder q) (A B : GL n (RatFunc K)) :
    ∃ z₀ : Kˣ, (∀ k : ℤ, ((q ^ k * z₀ : Kˣ) : K) ∉ singularSupport A ∪ singularSupport B) ∧
      Set.InjOn (fun G : GL n (RatFunc K) ↦ G.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)))
        (horizontalIsos (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B) := by
  obtain ⟨z₀, horbit⟩ := exists_forall_zpow_mul_notMem_union_singularSupport q A B
  exact ⟨z₀, horbit,
    injOn_eval_horizontalIsos hq A B (q.forall_pow_mul_notMem_of_forall_zpow_mul_notMem horbit)⟩

/-- Evaluation at a framing point `z₀` whose forward orbit avoids the poles of `A` and `A⁻¹` is
injective on all horizontal automorphisms of `A` when `q` has infinite order. -/
theorem injOn_eval_horizontalAut {q z₀ : Kˣ} (hq : ¬ IsOfFinOrder q) (A : GL n (RatFunc K))
    (horbit : ∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉ singularSupport A) :
    Set.InjOn (fun U : GL n (RatFunc K) ↦ U.val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)))
      (horizontalAut (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A : Set (GL n _)) := by
  rw [coe_horizontalAut]
  exact injOn_eval_horizontalIsos hq A A (by simpa only [Set.union_self] using horbit)

end FramingUniqueness

/-! ### Uniqueness of framed time transport -/

section FramedTimeTransport

variable {K : Type*} [Field K] {G τ : Type*} {r : ℕ}

/-- For infinite-order `q`, two time-transport cocycles coincide if, for every arrow
`(g, t)`, there is a framing point `z₀` whose forward orbit avoids the singular supports of
`A t` and `A (g • t)` and at which the transport matrices have the same value. -/
theorem IsTimeTransport.eq_of_eval_eq [Monoid G] [MulAction G τ] {q : Kˣ} (hq : ¬ IsOfFinOrder q)
    {A : τ → GL (Fin r) (RatFunc K)}
    {B₁ B₂ : AutomorphyFactor G τ (GL (Fin r) (RatFunc K))}
    (hB₁ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₁)
    (hB₂ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₂)
    (hframe : ∀ g t, ∃ z₀ : Kˣ,
      (∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉ singularSupport (A t) ∪ singularSupport (A (g • t))) ∧
      (B₁ g t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
        (B₂ g t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) :
    B₁ = B₂ := by
  ext g t
  obtain ⟨z₀, horbit, hval⟩ := hframe g t
  exact congr_fun₂ (eq_of_horizontal_eval_eq_of_forall_notMem_singularSupport hq
    (hB₁.horizontal g t) (hB₂.horizontal g t) horbit hval) _ _

/-- For infinite-order `q` and a surjection `π : FreeGroup ι →* G`, equality on generators
suffices. For each generator and parameter the two transports must agree at a framing point
whose forward orbit avoids the singular supports of the source and target. -/
theorem IsTimeTransport.eq_of_eval_eq_of_surjective [Group G] [MulAction G τ] {ι : Type*} {q : Kˣ}
    (hq : ¬ IsOfFinOrder q)
    (π : FreeGroup ι →* G) (hπ : Function.Surjective π)
    {A : τ → GL (Fin r) (RatFunc K)}
    {B₁ B₂ : AutomorphyFactor G τ (GL (Fin r) (RatFunc K))}
    (hB₁ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₁)
    (hB₂ : IsTimeTransport (TauCeti.RatFunc.rescale q).toRingEquiv.toRingHom A B₂)
    (hframe : ∀ i t, ∃ z₀ : Kˣ,
      (∀ k : ℕ, ((q : K) ^ k * (z₀ : K)) ∉
        singularSupport (A t) ∪ singularSupport (A (π (FreeGroup.of i) • t))) ∧
      (B₁ (π (FreeGroup.of i)) t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K)) =
        (B₂ (π (FreeGroup.of i)) t).val.map (_root_.RatFunc.eval (RingHom.id K) (z₀ : K))) :
    B₁ = B₂ := by
  refine AutomorphyFactor.ext_of_surjective π hπ
    (B := fun i t ↦ B₂ (π (FreeGroup.of i)) t) (fun i t ↦ ?_) (fun _ _ ↦ rfl)
  obtain ⟨z₀, horbit, hval⟩ := hframe i t
  exact Units.ext (eq_of_horizontal_eval_eq_of_forall_notMem_singularSupport hq
    (hB₁.horizontal (π (FreeGroup.of i)) t) (hB₂.horizontal (π (FreeGroup.of i)) t) horbit hval)

end FramedTimeTransport

end TauCeti.MatrixDifferenceSystem

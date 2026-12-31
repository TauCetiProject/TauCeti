/-
Copyright (c) 2023 Fedor K. Popov. All rights reserved.
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fedor K. Popov, Leonardo Rastelli, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Vertex.Zhu.Higher.Basic
public import TauCeti.Algebra.Vertex.Zhu.Higher.Combinatorics
import TauCeti.Algebra.BigOperators.Finprod

/-!
# The two-sided ideal laws for higher Zhu products

This file proves the remaining Dong--Li--Mason Lemma 2.2 circle-generator laws and packages the
full two-sided stability of `Oₙ(V)`.  The first reduction below removes any nonnegativity
assumption on the weight of the outer state: negative weights are raised one step at a time using
the already proved `(L(-1) + L(0))` generator law.
-/

public section

noncomputable section

open scoped VertexOperator
open Finset VertexOperator

namespace TauCeti.VertexOperatorAlgebraAxioms

variable {K V : Type*} [Field K] [CharZero K] [AddCommGroup V] [Module K V]
  (A : VertexOperatorAlgebraAxioms K V)

/-! ### Mode expansions -/

/-- Reindex a binomial mode sum from natural offsets to all integer modes.  The terms below the
offset vanish because `chooseIntLower` has a negative lower index. -/
private theorem finsum_choose_mode_eq_finsum_chooseIntLower
    (x : K) (shift : ℤ) (Y : VertexOperator K V) (w : V) :
    (∑ᶠ i : ℕ, _root_.Ring.choose x i • (Y[[(i : ℤ) + shift]]) w) =
      ∑ᶠ μ : ℤ, TauCeti.Ring.chooseIntLower x (μ - shift) • (Y[[μ]]) w := by
  let F : ℤ → V := fun μ ↦
    TauCeti.Ring.chooseIntLower x (μ - shift) • (Y[[μ]]) w
  calc
    (∑ᶠ i : ℕ, _root_.Ring.choose x i • (Y[[(i : ℤ) + shift]]) w) =
        ∑ᶠ i : ℕ, F ((i : ℤ) + shift) := by
          apply finsum_congr
          intro i
          simp only [F, add_sub_cancel_right, TauCeti.Ring.chooseIntLower_natCast]
    _ = ∑ᶠ μ : ℤ, F μ := by
      apply TauCeti.finsum_comp_eq_of_injective
      · exact fun _ _ h ↦ by omega
      · intro μ hμ
        have hlt : μ - shift < 0 := by
          by_contra h
          have hnonneg : 0 ≤ μ - shift := le_of_not_gt h
          obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le hnonneg
          apply hμ
          use i
          omega
        simp only [F, TauCeti.Ring.chooseIntLower_of_neg x hlt, zero_smul]
    _ = ∑ᶠ μ : ℤ,
        TauCeti.Ring.chooseIntLower x (μ - shift) • (Y[[μ]]) w := rfl

/-- Reindex a binomial mode sum after multiplying every coefficient by a constant. -/
private theorem finsum_const_mul_choose_mode_eq_finsum_chooseIntLower
    (c x : K) (shift : ℤ) (Y : VertexOperator K V) (w : V) :
    (∑ᶠ i : ℕ, (c * _root_.Ring.choose x i) • (Y[[(i : ℤ) + shift]]) w) =
      ∑ᶠ μ : ℤ, (c * TauCeti.Ring.chooseIntLower x (μ - shift)) • (Y[[μ]]) w := by
  let F : ℤ → V := fun μ ↦
    (c * TauCeti.Ring.chooseIntLower x (μ - shift)) • (Y[[μ]]) w
  calc
    (∑ᶠ i : ℕ, (c * _root_.Ring.choose x i) • (Y[[(i : ℤ) + shift]]) w) =
        ∑ᶠ i : ℕ, F ((i : ℤ) + shift) := by
          apply finsum_congr
          intro i
          simp only [F, add_sub_cancel_right, TauCeti.Ring.chooseIntLower_natCast]
    _ = ∑ᶠ μ : ℤ, F μ := by
      apply TauCeti.finsum_comp_eq_of_injective
      · exact fun _ _ h ↦ by omega
      · intro μ hμ
        have hlt : μ - shift < 0 := by
          by_contra h
          obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
          apply hμ
          use i
          omega
        simp only [F, TauCeti.Ring.chooseIntLower_of_neg x hlt, mul_zero, zero_smul]
    _ = ∑ᶠ μ : ℤ,
        (c * TauCeti.Ring.chooseIntLower x (μ - shift)) • (Y[[μ]]) w := rfl

/-- Zhu residues as sums over integer mode numbers. -/
private theorem zhuResidue_eq_finsum_mode (q : ℤ) (k : ℕ)
    (Y : VertexOperator K V) (w : V) :
    zhuResidue q k Y w =
      ∑ᶠ μ : ℤ, TauCeti.Ring.chooseIntLower (q : K) (μ + k) • (Y[[μ]]) w := by
  rw [zhuResidue_apply]
  simp_rw [← Int.cast_smul_eq_zsmul K]
  simp_rw [← TauCeti.Ring.choose_intCast]
  simp_rw [sub_eq_add_neg]
  rw [finsum_choose_mode_eq_finsum_chooseIntLower (K := K) (V := V)
    (q : K) (-(k : ℤ)) Y w]
  apply finsum_congr
  intro μ
  congr 2
  omega

/-- The integer-mode expansion of a residue has genuinely finite support: generalized binomial
coefficients cut it off below and lower truncation cuts it off above. -/
private theorem hasFiniteSupport_chooseIntLower_mode
    (x : K) (shift : ℤ) (Y : VertexOperator K V) (w : V) :
    (fun μ : ℤ ↦ TauCeti.Ring.chooseIntLower x (μ - shift) • (Y[[μ]]) w).HasFiniteSupport := by
  obtain ⟨N, hN⟩ := Y.exists_forall_ncoeff_apply_eq_zero w
  refine Set.Finite.subset (Set.finite_Icc shift ((N : ℤ) - 1)) ?_
  intro μ hμ
  rw [Function.mem_support] at hμ
  constructor
  · by_contra h
    apply hμ
    rw [TauCeti.Ring.chooseIntLower_of_neg x (by omega), zero_smul]
  · by_contra h
    apply hμ
    rw [hN μ (by omega), smul_zero]

/-- Multiplying the coefficient of an integer-mode residue expansion preserves finite support. -/
private theorem hasFiniteSupport_const_mul_chooseIntLower_mode
    (c x : K) (shift : ℤ) (Y : VertexOperator K V) (w : V) :
    (fun μ : ℤ ↦ (c * TauCeti.Ring.chooseIntLower x (μ - shift)) • (Y[[μ]]) w).HasFiniteSupport :=
  (hasFiniteSupport_chooseIntLower_mode (K := K) (V := V) x shift Y w).subset
    (fun μ hμ hzero ↦ hμ (by
      change TauCeti.Ring.chooseIntLower x (μ - shift) • (Y[[μ]]) w = 0 at hzero
      change (c * TauCeti.Ring.chooseIntLower x (μ - shift)) • (Y[[μ]]) w = 0
      rw [← smul_smul, hzero, smul_zero]))

private theorem hasFiniteSupport_const_mul_choose_mode_nat
    (c x : K) (shift : ℤ) (Y : VertexOperator K V) (w : V) :
    (fun i : ℕ ↦ (c * _root_.Ring.choose x i) • (Y[[(i : ℤ) + shift]]) w).HasFiniteSupport := by
  have hz := hasFiniteSupport_const_mul_chooseIntLower_mode
    (K := K) (V := V) c x shift Y w
  change (Function.support fun μ : ℤ ↦
    (c * TauCeti.Ring.chooseIntLower x (μ - shift)) • (Y[[μ]]) w).Finite at hz
  have hinj : Function.Injective (fun i : ℕ ↦ (i : ℤ) + shift) := by
    intro i j h
    have hc : (i : ℤ) = (j : ℤ) := add_right_cancel h
    exact_mod_cast hc
  have hpre : ((fun i : ℕ ↦ (i : ℤ) + shift) ⁻¹'
      Function.support (fun μ : ℤ ↦
        (c * TauCeti.Ring.chooseIntLower x (μ - shift)) • (Y[[μ]]) w)).Finite :=
    Set.Finite.preimage hinj.injOn hz
  refine hpre.subset ?_
  intro i hi
  rw [Function.mem_support] at hi
  change (c * TauCeti.Ring.chooseIntLower x (((i : ℤ) + shift) - shift)) •
    (Y[[(i : ℤ) + shift]]) w ≠ 0
  simpa only [add_sub_cancel_right, TauCeti.Ring.chooseIntLower_natCast] using hi

private theorem hasFiniteSupport_const_mul_chooseIntLower_mode_add
    (c x : K) (pole : ℕ) (Y : VertexOperator K V) (w : V) :
    (fun μ : ℤ ↦ (c * TauCeti.Ring.chooseIntLower x (μ + pole)) • (Y[[μ]]) w).HasFiniteSupport := by
  simpa [sub_eq_add_neg] using
    hasFiniteSupport_const_mul_chooseIntLower_mode (K := K) (V := V)
      c x (-(pole : ℤ)) Y w

/-! ### The fixed commutator slice -/

/-- One fixed Borcherds-commutator slice is a finite linear combination of the higher-pole
residues from DLM Lemma 2.1(i).  The second homogeneous weight is an arbitrary integer. -/
private theorem higherZhuCommutatorSlice_mem_higherZhuIdeal
    (n D s : ℕ) {E : ℤ} {u v : V} (hu : u ∈ A.grading (D : ℤ))
    (hv : v ∈ A.grading E) (w : V) :
    (∑ᶠ μ : ℤ,
      (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          ∑ p ∈ range (D + n + 1),
            (Nat.choose (D + n) p : K) *
              TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
                (μ - p + 3 * n + 3 + j + s) *
                _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) •
        ((A.field (((A.field u)[[(s : ℤ)]]) v))[[μ]]) w) ∈ A.higherZhuIdeal n := by
  let x : V := ((A.field u)[[(s : ℤ)]]) v
  have hx : x ∈ A.grading ((D : ℤ) + E - s - 1) := by
    have hx' := (A.hasWeight_field hu).map_mem (s : ℤ) hv
    convert hx' using 1
    ring
  let c : ℕ → ℕ → K := fun t e ↦
    ((-1 : K) ^ t * (Nat.choose (D + n) (s - t) : K)) *
      TauCeti.Ring.higherZhuNu n t e
  let q : ℕ → ℕ → ℤ := fun t e ↦
    ((D : ℤ) + E - s - 1) + n + (n + 1 + t + e : ℕ)
  let k : ℕ → ℕ → ℕ := fun t e ↦ n + 1 + t + e
  have hcoeff (μ : ℤ) :
      (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          ∑ p ∈ range (D + n + 1),
            (Nat.choose (D + n) p : K) *
              TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
                (μ - p + 3 * n + 3 + j + s) *
                _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) =
        ∑ t ∈ range (s + 1), ∑ e ∈ range (n + 1),
          c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
            (μ + (2 * n + 2 + k t e : ℕ)) := by
    rw [TauCeti.Ring.higherZhuCommutatorCoefficient (D + n) n s
      ((E + n : ℤ) : K) μ]
    exact sum_congr rfl fun t ht ↦ by
      have hts : t ≤ s := by simp only [mem_range] at ht; omega
      rw [mul_sum]
      exact sum_congr rfl fun e _ ↦ by
        rw [show ((D + n : ℕ) : K) + (((E + n : ℤ) : K)) - (s - t : ℕ) + e =
            ((q t e : ℤ) : K) by
              simp only [q]
              rw [Nat.cast_sub hts]
              push_cast
              ring,
          show μ + 3 * (n : ℤ) + 3 + (t : ℤ) + (e : ℤ) =
            μ + (2 * n + 2 + k t e : ℕ) by simp only [k]; push_cast; ring]
        simp only [c]
        ring
  rw [show (∑ᶠ μ : ℤ,
      (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          ∑ p ∈ range (D + n + 1),
            (Nat.choose (D + n) p : K) *
              TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
                (μ - p + 3 * n + 3 + j + s) *
                _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) •
        ((A.field (((A.field u)[[(s : ℤ)]]) v))[[μ]]) w) =
      ∑ᶠ μ : ℤ, (∑ t ∈ range (s + 1), ∑ e ∈ range (n + 1),
        c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
          (μ + (2 * n + 2 + k t e : ℕ))) • ((A.field x)[[μ]]) w by
        apply finsum_congr
        intro μ
        rw [hcoeff μ]
        ]
  have hcombo :
      (∑ t ∈ range (s + 1), ∑ e ∈ range (n + 1),
        c t e • zhuResidue (q t e) (2 * n + 2 + k t e) (A.field x) w) =
      ∑ᶠ μ : ℤ, (∑ t ∈ range (s + 1), ∑ e ∈ range (n + 1),
        c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
          (μ + (2 * n + 2 + k t e : ℕ))) • ((A.field x)[[μ]]) w := by
    rw [show (∑ t ∈ range (s + 1), ∑ e ∈ range (n + 1),
          c t e • zhuResidue (q t e) (2 * n + 2 + k t e) (A.field x) w) =
        ∑ t ∈ range (s + 1), ∑ e ∈ range (n + 1), ∑ᶠ μ : ℤ,
          (c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
            (μ + (2 * n + 2 + k t e : ℕ))) • ((A.field x)[[μ]]) w by
      exact sum_congr rfl fun t _ ↦ sum_congr rfl fun e _ ↦ by
        rw [zhuResidue_eq_finsum_mode (K := K) (V := V)]
        have hfin := hasFiniteSupport_const_mul_chooseIntLower_mode_add
          (K := K) (V := V) (1 : K) ((q t e : ℤ) : K)
            (2 * n + 2 + k t e) (A.field x) w
        have hfin' : (fun μ : ℤ ↦ TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
            (μ + (2 * n + 2 + k t e : ℕ)) • ((A.field x)[[μ]]) w).HasFiniteSupport := by
          simpa using hfin
        rw [smul_finsum' (c t e) hfin']
        exact finsum_congr fun μ ↦ by rw [smul_smul]
      ]
    rw [show (∑ t ∈ range (s + 1), ∑ e ∈ range (n + 1), ∑ᶠ μ : ℤ,
          (c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
            (μ + (2 * n + 2 + k t e : ℕ))) • ((A.field x)[[μ]]) w) =
        ∑ t ∈ range (s + 1), ∑ᶠ μ : ℤ, ∑ e ∈ range (n + 1),
          (c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
            (μ + (2 * n + 2 + k t e : ℕ))) • ((A.field x)[[μ]]) w by
      exact sum_congr rfl fun t _ ↦
        (finsum_sum_comm (range (n + 1))
          (fun μ e ↦ (c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
            (μ + (2 * n + 2 + k t e : ℕ))) • ((A.field x)[[μ]]) w)
          (fun e _ ↦ hasFiniteSupport_const_mul_chooseIntLower_mode_add
            (K := K) (V := V) (c t e) ((q t e : ℤ) : K)
              (2 * n + 2 + k t e) (A.field x) w)).symm]
    rw [← finsum_sum_comm (range (s + 1))
      (fun μ t ↦ ∑ e ∈ range (n + 1),
        (c t e * TauCeti.Ring.chooseIntLower ((q t e : ℤ) : K)
          (μ + (2 * n + 2 + k t e : ℕ))) • ((A.field x)[[μ]]) w)
      (fun t _ ↦ by
        refine (range (n + 1)).finite_toSet.biUnion
          (fun e _ ↦ hasFiniteSupport_const_mul_chooseIntLower_mode_add
            (K := K) (V := V) (c t e) ((q t e : ℤ) : K)
              (2 * n + 2 + k t e) (A.field x) w) |>.subset ?_
        intro μ hμ
        rw [Function.mem_support] at hμ
        simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
        by_contra h
        push Not at h
        apply hμ
        exact sum_eq_zero fun e he ↦ by
          have hz := h e he
          rwa [Function.mem_support, not_not] at hz)]
    apply finsum_congr
    intro μ
    rw [sum_smul]
    exact sum_congr rfl fun t _ ↦ by rw [sum_smul]
  rw [← hcombo]
  exact Submodule.sum_mem _ fun t _ ↦ Submodule.sum_mem _ fun e _ ↦
    (A.higherZhuIdeal n).smul_mem (c t e) <| by
      have hmem := A.higherZhuResidueProduct_mem_higherZhuIdeal n
        (k := k t e) (m := k t e) (by omega) x w
      rw [A.zhuResidueProduct_apply_of_mem (n + k t e)
        (2 * n + 2 + k t e) hx] at hmem
      simpa [q, k, x, Nat.cast_add, add_assoc] using hmem

/-- The raw natural-offset mode sum for a fixed commutator index is the integer-mode coefficient
sum used by `higherZhuCommutatorSlice_mem_higherZhuIdeal`. -/
private theorem higherZhuCommutatorSlice_eq_finsum
    (n D s : ℕ) (E : ℤ) (u v w : V) :
    (∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
      (((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
        (Nat.choose (D + n) p : K) *
          _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s *
            _root_.Ring.choose ((E + n : ℤ) : K) i) •
        ((A.field (((A.field u)[[(s : ℤ)]]) v))
          [[(p : ℤ) + i - 3 * n - 3 - j - s]]) w) =
      ∑ᶠ μ : ℤ,
        (∑ j ∈ range (n + 1),
          ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
            ∑ p ∈ range (D + n + 1),
              (Nat.choose (D + n) p : K) *
                TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
                  (μ - p + 3 * n + 3 + j + s) *
                  _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s) •
          ((A.field (((A.field u)[[(s : ℤ)]]) v))[[μ]]) w := by
  let Y := A.field (((A.field u)[[(s : ℤ)]]) v)
  let a : ℕ → K := fun j ↦ (-1 : K) ^ j * (Nat.choose (j + n) n : K)
  let b : ℕ → ℕ → K := fun j p ↦
    a j * (Nat.choose (D + n) p : K) *
      _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s
  rw [show (∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
        (((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          (Nat.choose (D + n) p : K) *
            _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s *
              _root_.Ring.choose ((E + n : ℤ) : K) i) •
          ((A.field (((A.field u)[[(s : ℤ)]]) v))
            [[(p : ℤ) + i - 3 * n - 3 - j - s]]) w) =
      ∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ μ : ℤ,
        (b j p * TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
          (μ - p + 3 * n + 3 + j + s)) • (Y[[μ]]) w by
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ by
      rw [show (∑ᶠ i : ℕ,
          (((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
            (Nat.choose (D + n) p : K) *
              _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s *
                _root_.Ring.choose ((E + n : ℤ) : K) i) •
            ((A.field (((A.field u)[[(s : ℤ)]]) v))
              [[(p : ℤ) + i - 3 * n - 3 - j - s]]) w) =
          ∑ᶠ i : ℕ, (b j p * _root_.Ring.choose ((E + n : ℤ) : K) i) •
            (Y[[(i : ℤ) + ((p : ℤ) - 3 * n - 3 - j - s)]]) w by
        apply finsum_congr
        intro i
        simp only [a, b, Y]
        congr 2
        ring]
      rw [finsum_const_mul_choose_mode_eq_finsum_chooseIntLower
        (K := K) (V := V) (b j p) (((E + n : ℤ) : K))
          ((p : ℤ) - 3 * n - 3 - j - s) Y w]
      apply finsum_congr
      intro μ
      congr 2
      ring]
  rw [show (∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ μ : ℤ,
        (b j p * TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
          (μ - p + 3 * n + 3 + j + s)) • (Y[[μ]]) w) =
      ∑ j ∈ range (n + 1), ∑ᶠ μ : ℤ, ∑ p ∈ range (D + n + 1),
        (b j p * TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
          (μ - p + 3 * n + 3 + j + s)) • (Y[[μ]]) w by
    exact sum_congr rfl fun j _ ↦
      (finsum_sum_comm (range (D + n + 1))
        (fun μ p ↦ (b j p * TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
          (μ - p + 3 * n + 3 + j + s)) • (Y[[μ]]) w)
        (fun p _ ↦ by
          have hshift (μ : ℤ) :
              μ - ((p : ℤ) - 3 * n - 3 - j - s) =
                μ - p + 3 * n + 3 + j + s := by ring
          simpa only [hshift] using
            hasFiniteSupport_const_mul_chooseIntLower_mode
              (K := K) (V := V) (b j p) (((E + n : ℤ) : K))
                ((p : ℤ) - 3 * n - 3 - j - s) Y w)).symm]
  rw [← finsum_sum_comm (range (n + 1))
    (fun μ j ↦ ∑ p ∈ range (D + n + 1),
      (b j p * TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
        (μ - p + 3 * n + 3 + j + s)) • (Y[[μ]]) w)
    (fun j _ ↦ by
      refine (range (D + n + 1)).finite_toSet.biUnion
        (fun p _ ↦ by
          have hshift (μ : ℤ) :
              μ - ((p : ℤ) - 3 * n - 3 - j - s) =
                μ - p + 3 * n + 3 + j + s := by ring
          have hfin := hasFiniteSupport_const_mul_chooseIntLower_mode
            (K := K) (V := V) (b j p) (((E + n : ℤ) : K))
              ((p : ℤ) - 3 * n - 3 - j - s) Y w
          change (Function.support fun μ : ℤ ↦
            (b j p * TauCeti.Ring.chooseIntLower ((E + n : ℤ) : K)
              (μ - ((p : ℤ) - 3 * n - 3 - j - s))) • (Y[[μ]]) w).Finite at hfin
          simpa only [hshift] using hfin) |>.subset ?_
      intro μ hμ
      rw [Function.mem_support] at hμ
      simp only [Set.mem_iUnion, Finset.mem_coe, exists_prop]
      by_contra h
      push Not at h
      apply hμ
      exact sum_eq_zero fun p hp ↦ by
        have hz := h p hp
        rwa [Function.mem_support, not_not] at hz)]
  apply finsum_congr
  intro μ
  rw [sum_smul]
  exact sum_congr rfl fun j _ ↦ by
    rw [← sum_smul]
    simp only [a, b, Y]
    rw [mul_sum]
    congr 1
    exact sum_congr rfl fun p _ ↦ by ring

/-- The whole mode-commutator family in the right-slot circle calculation lies in `Oₙ(V)`. -/
private theorem higherZhuCommutatorFamily_mem_higherZhuIdeal
    (n D : ℕ) {E : ℤ} {u v : V} (hu : u ∈ A.grading (D : ℤ))
    (hv : v ∈ A.grading E) (w : V) :
    (∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
      (((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
        (Nat.choose (D + n) p : K) * _root_.Ring.choose ((E + n : ℤ) : K) i) •
        (⁅(A.field u)[[(p : ℤ) - n - j - 1]],
          (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w)) ∈ A.higherZhuIdeal n := by
  let : Module ℚ V := Module.compHom V (algebraMap ℚ K)
  let : HasUniqueDiv V := HasUniqueDiv.of_module_rat V
  obtain ⟨N, hN⟩ := (A.field u).exists_forall_ncoeff_apply_eq_zero v
  have hcomm (j p i : ℕ) :
      ⁅(A.field u)[[(p : ℤ) - n - j - 1]],
        (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w =
      ∑ s ∈ range N,
        _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s •
          ((A.field (((A.field u)[[(s : ℤ)]]) v))
            [[(p : ℤ) + i - 3 * n - 3 - j - s]]) w := by
    have h := LinearMap.congr_fun
      (A.lie_ncoeff_field_eq_sum u v ((p : ℤ) - n - j - 1)
        ((i : ℤ) - 2 * n - 2) (N := N)
          (fun r hr ↦ hN r (by exact_mod_cast hr))) w
    simp only [LinearMap.sum_apply, LinearMap.smul_apply,
      ← Int.cast_smul_eq_zsmul K, ← TauCeti.Ring.choose_intCast] at h
    rw [show (p : K) - (n + j + 1 : ℕ) =
      ((((p : ℤ) - n - j - 1) : ℤ) : K) by push_cast; ring]
    convert h using 1
    exact sum_congr rfl fun s _ ↦ by
      congr 2
      ring
  let C : ℕ → ℕ → ℕ → ℕ → K := fun j p s i ↦
    ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
      (Nat.choose (D + n) p : K) *
        _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s *
          _root_.Ring.choose ((E + n : ℤ) : K) i
  let X : ℕ → ℕ → ℕ → ℕ → V := fun j p s i ↦
    ((A.field (((A.field u)[[(s : ℤ)]]) v))
      [[(p : ℤ) + i - 3 * n - 3 - j - s]]) w
  have hexpand :
      (∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
        (((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
          (Nat.choose (D + n) p : K) * _root_.Ring.choose ((E + n : ℤ) : K) i) •
          (⁅(A.field u)[[(p : ℤ) - n - j - 1]],
            (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w)) =
      ∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
        ∑ s ∈ range N, C j p s i • X j p s i := by
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦ by
      apply finsum_congr
      intro i
      rw [hcomm j p i, smul_sum]
      exact sum_congr rfl fun s _ ↦ by
        simp only [C, X]
        rw [smul_smul]
        ring
  rw [hexpand]
  rw [show (∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
        ∑ s ∈ range N, C j p s i • X j p s i) =
      ∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ s ∈ range N,
        ∑ᶠ i : ℕ, C j p s i • X j p s i by
    exact sum_congr rfl fun j _ ↦ sum_congr rfl fun p _ ↦
      finsum_sum_comm (range N) (fun i s ↦ C j p s i • X j p s i)
        (fun s _ ↦ by
          have hmode (i : ℕ) :
              (i : ℤ) + ((p : ℤ) - 3 * n - 3 - j - s) =
                (p : ℤ) + i - 3 * n - 3 - j - s := by ring
          simpa only [C, X, mul_assoc, hmode] using
            hasFiniteSupport_const_mul_choose_mode_nat
            (K := K) (V := V)
            (((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
              (Nat.choose (D + n) p : K) *
                _root_.Ring.choose ((p : K) - (n + j + 1 : ℕ)) s)
            (((E + n : ℤ) : K)) ((p : ℤ) - 3 * n - 3 - j - s)
            (A.field (((A.field u)[[(s : ℤ)]]) v)) w)]
  rw [sum_congr rfl fun j _ ↦ sum_comm]
  rw [sum_comm]
  refine Submodule.sum_mem _ fun s _ ↦ ?_
  simp only [C, X]
  rw [higherZhuCommutatorSlice_eq_finsum A n D s E u v w]
  exact A.higherZhuCommutatorSlice_mem_higherZhuIdeal n D s hu hv w

/-- The finite mode expansion of the higher Zhu product when the first state has natural weight. -/
private theorem higherZhuStar_apply_of_mem_nat
    (n D : ℕ) {u : V} (hu : u ∈ A.grading (D : ℤ)) (z : V) :
    A.higherZhuStar n u z =
      ∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) •
          ∑ p ∈ range (D + n + 1), (Nat.choose (D + n) p : K) •
            ((A.field u)[[(p : ℤ) - n - j - 1]]) z := by
  simp only [higherZhuStar, LinearMap.sum_apply, LinearMap.smul_apply]
  exact sum_congr rfl fun j _ ↦ by
    congr 1
    rw [A.zhuResidueProduct_apply_of_mem n (n + j + 1) hu]
    rw [show (D : ℤ) + n = (D + n : ℕ) by push_cast; ring, zhuResidue_natCast]
    exact sum_congr rfl fun p _ ↦ by
      rw [← Nat.cast_smul_eq_nsmul K]
      congr 2
      push_cast
      ring

/-- The integer-weight circle product as a naturally indexed finite-support mode sum over `K`. -/
private theorem higherZhuCircle_eq_finsum_mode {E : ℤ} {v : V}
    (hv : v ∈ A.grading E) (n : ℕ) (z : V) :
    A.higherZhuCircle n v z =
      ∑ᶠ i : ℕ, _root_.Ring.choose ((E + n : ℤ) : K) i •
        ((A.field v)[[(i : ℤ) - 2 * n - 2]]) z := by
  rw [A.higherZhuCircle_apply_of_mem n hv, zhuResidue_apply]
  simp_rw [← Int.cast_smul_eq_zsmul K, ← TauCeti.Ring.choose_intCast]
  apply finsum_congr
  intro i
  congr 2
  push_cast
  ring

/-- A mode acting on a circle product splits into another circle generator plus the corresponding
mode-commutator family. -/
private theorem ncoeff_higherZhuCircle_eq_add_finsum_commutator
    (n : ℕ) {E : ℤ} {v : V} (hv : v ∈ A.grading E) (u w : V) (a : ℤ) :
    ((A.field u)[[a]]) (A.higherZhuCircle n v w) =
      A.higherZhuCircle n v (((A.field u)[[a]]) w) +
        ∑ᶠ i : ℕ, _root_.Ring.choose ((E + n : ℤ) : K) i •
          (⁅(A.field u)[[a]], (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w) := by
  have hbase (z : V) :
      (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
        ((A.field v)[[(i : ℤ) - 2 * n - 2]]) z).HasFiniteSupport := by
    have hmode (i : ℕ) :
        (i : ℤ) + (-(2 * n + 2 : ℕ) : ℤ) = (i : ℤ) - 2 * n - 2 := by
      push_cast
      ring
    simpa only [one_mul, hmode] using hasFiniteSupport_const_mul_choose_mode_nat
      (K := K) (V := V) (1 : K) (((E + n : ℤ) : K))
        (-(2 * n + 2 : ℕ) : ℤ) (A.field v) z
  have hleft : (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
      ((A.field u)[[a]]) (((A.field v)[[(i : ℤ) - 2 * n - 2]]) w)).HasFiniteSupport :=
    (hbase w).subset fun i hi hzero ↦ hi <| by
      change _root_.Ring.choose ((E + n : ℤ) : K) i •
        ((A.field v)[[(i : ℤ) - 2 * n - 2]]) w = 0 at hzero
      change _root_.Ring.choose ((E + n : ℤ) : K) i •
        ((A.field u)[[a]]) (((A.field v)[[(i : ℤ) - 2 * n - 2]]) w) = 0
      rw [← map_smul, hzero, map_zero]
  have hright : (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
      ((A.field v)[[(i : ℤ) - 2 * n - 2]]) (((A.field u)[[a]]) w)).HasFiniteSupport :=
    hbase (((A.field u)[[a]]) w)
  have hcommValue (i : ℕ) :
      _root_.Ring.choose ((E + n : ℤ) : K) i •
          (⁅(A.field u)[[a]], (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w) =
        _root_.Ring.choose ((E + n : ℤ) : K) i •
            ((A.field u)[[a]]) (((A.field v)[[(i : ℤ) - 2 * n - 2]]) w) -
          _root_.Ring.choose ((E + n : ℤ) : K) i •
            ((A.field v)[[(i : ℤ) - 2 * n - 2]]) (((A.field u)[[a]]) w) := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, smul_sub]
  have hcomm : (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
      (⁅(A.field u)[[a]], (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w)).HasFiniteSupport :=
    (hleft.union hright).subset fun i hi ↦ by
      rw [Set.mem_union]
      by_contra h
      push Not at h
      have hl := h.1
      have hr := h.2
      rw [Function.mem_support, not_not] at hl hr
      rw [Function.mem_support] at hi
      apply hi
      rw [hcommValue i, hl, hr, sub_self]
  rw [higherZhuCircle_eq_finsum_mode A hv n w,
    higherZhuCircle_eq_finsum_mode A hv n (((A.field u)[[a]]) w)]
  have hmap :
      ((A.field u)[[a]])
          (∑ᶠ i : ℕ, _root_.Ring.choose ((E + n : ℤ) : K) i •
            ((A.field v)[[(i : ℤ) - 2 * n - 2]]) w) =
        ∑ᶠ i : ℕ, ((A.field u)[[a]])
          (_root_.Ring.choose ((E + n : ℤ) : K) i •
            ((A.field v)[[(i : ℤ) - 2 * n - 2]]) w) := by
    exact ((A.field u)[[a]]).toAddMonoidHom.map_finsum (hbase w)
  rw [hmap]
  simp_rw [map_smul]
  rw [← finsum_add_distrib hright hcomm]
  apply finsum_congr
  intro i
  rw [hcommValue i]
  module

/-- The weighted mode-commutator sequence in the circle calculation has finite support. -/
private theorem hasFiniteSupport_choose_commutator
    (n : ℕ) (E : ℤ) (u v w : V) (a : ℤ) :
    (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
      (⁅(A.field u)[[a]], (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w)).HasFiniteSupport := by
  have hbase (z : V) :
      (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
        ((A.field v)[[(i : ℤ) - 2 * n - 2]]) z).HasFiniteSupport := by
    have hmode (i : ℕ) :
        (i : ℤ) + (-(2 * n + 2 : ℕ) : ℤ) = (i : ℤ) - 2 * n - 2 := by
      push_cast
      ring
    simpa only [one_mul, hmode] using hasFiniteSupport_const_mul_choose_mode_nat
      (K := K) (V := V) (1 : K) (((E + n : ℤ) : K))
        (-(2 * n + 2 : ℕ) : ℤ) (A.field v) z
  have hleft : (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
      ((A.field u)[[a]]) (((A.field v)[[(i : ℤ) - 2 * n - 2]]) w)).HasFiniteSupport :=
    (hbase w).subset fun i hi hzero ↦ hi <| by
      change _root_.Ring.choose ((E + n : ℤ) : K) i •
        ((A.field v)[[(i : ℤ) - 2 * n - 2]]) w = 0 at hzero
      change _root_.Ring.choose ((E + n : ℤ) : K) i •
        ((A.field u)[[a]]) (((A.field v)[[(i : ℤ) - 2 * n - 2]]) w) = 0
      rw [← map_smul, hzero, map_zero]
  have hright : (fun i : ℕ ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
      ((A.field v)[[(i : ℤ) - 2 * n - 2]]) (((A.field u)[[a]]) w)).HasFiniteSupport :=
    hbase (((A.field u)[[a]]) w)
  refine (hleft.union hright).subset fun i hi ↦ ?_
  rw [Set.mem_union]
  by_contra h
  push Not at h
  have hl := h.1
  have hr := h.2
  rw [Function.mem_support, not_not] at hl hr
  rw [Function.mem_support] at hi
  apply hi
  have hvalue :
      _root_.Ring.choose ((E + n : ℤ) : K) i •
          (⁅(A.field u)[[a]], (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w) =
        _root_.Ring.choose ((E + n : ℤ) : K) i •
            ((A.field u)[[a]]) (((A.field v)[[(i : ℤ) - 2 * n - 2]]) w) -
          _root_.Ring.choose ((E + n : ℤ) : K) i •
            ((A.field v)[[(i : ℤ) - 2 * n - 2]]) (((A.field u)[[a]]) w) := by
    simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp, smul_sub]
  rw [hvalue, hl, hr, sub_self]

/-- **DLM Lemma 2.2, right circle-generator law, homogeneous case.** -/
private theorem higherZhuStar_higherZhuCircle_mem_of_mem_nat
    (n D : ℕ) {E : ℤ} {u v : V} (hu : u ∈ A.grading (D : ℤ))
    (hv : v ∈ A.grading E) (w : V) :
    A.higherZhuStar n u (A.higherZhuCircle n v w) ∈ A.higherZhuIdeal n := by
  rw [higherZhuStar_apply_of_mem_nat A n D hu]
  let first : V := ∑ j ∈ range (n + 1),
    ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) •
      ∑ p ∈ range (D + n + 1), (Nat.choose (D + n) p : K) •
        A.higherZhuCircle n v (((A.field u)[[(p : ℤ) - n - j - 1]]) w)
  let comm : V := ∑ j ∈ range (n + 1), ∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
    (((-1 : K) ^ j * (Nat.choose (j + n) n : K)) *
      (Nat.choose (D + n) p : K) * _root_.Ring.choose ((E + n : ℤ) : K) i) •
      (⁅(A.field u)[[(p : ℤ) - n - j - 1]],
        (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w)
  rw [show (∑ j ∈ range (n + 1),
        ((-1 : K) ^ j * (Nat.choose (j + n) n : K)) •
          ∑ p ∈ range (D + n + 1), (Nat.choose (D + n) p : K) •
            ((A.field u)[[(p : ℤ) - n - j - 1]]) (A.higherZhuCircle n v w)) =
      first + comm by
    simp only [first, comm]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ ↦ by
      let Cj : K := (-1 : K) ^ j * (Nat.choose (j + n) n : K)
      have hfactor :
          (∑ p ∈ range (D + n + 1), ∑ᶠ i : ℕ,
            (Cj * (Nat.choose (D + n) p : K) *
              _root_.Ring.choose ((E + n : ℤ) : K) i) •
              (⁅(A.field u)[[(p : ℤ) - n - j - 1]],
                (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w)) =
            Cj • ∑ p ∈ range (D + n + 1), (Nat.choose (D + n) p : K) •
              ∑ᶠ i : ℕ, _root_.Ring.choose ((E + n : ℤ) : K) i •
                (⁅(A.field u)[[(p : ℤ) - n - j - 1]],
                  (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w) := by
        rw [smul_sum]
        exact sum_congr rfl fun p _ ↦ by
          let a : ℤ := (p : ℤ) - n - j - 1
          let F : ℕ → V := fun i ↦ _root_.Ring.choose ((E + n : ℤ) : K) i •
            (⁅(A.field u)[[a]], (A.field v)[[(i : ℤ) - 2 * n - 2]]⁆ w)
          have hF : F.HasFiniteSupport :=
            hasFiniteSupport_choose_commutator A n E u v w a
          rw [smul_smul, smul_finsum'
            (Cj * (Nat.choose (D + n) p : K)) hF]
          exact finsum_congr fun i ↦ by simp only [F, a, smul_smul]
      rw [hfactor, ← smul_add]
      congr 1
      rw [← sum_add_distrib]
      exact sum_congr rfl fun p _ ↦ by
        let a : ℤ := (p : ℤ) - n - j - 1
        rw [ncoeff_higherZhuCircle_eq_add_finsum_commutator A n hv u w a,
          smul_add]
        ]
  exact (A.higherZhuIdeal n).add_mem
    (Submodule.sum_mem _ fun j _ ↦ (A.higherZhuIdeal n).smul_mem _ <|
      Submodule.sum_mem _ fun p _ ↦ (A.higherZhuIdeal n).smul_mem _ <|
        A.higherZhuCircle_mem_higherZhuIdeal n v _)
    (A.higherZhuCommutatorFamily_mem_higherZhuIdeal n D hu hv w)

/-- To prove that left multiplication preserves every circle generator, it is enough to treat
homogeneous outer states of nonnegative weight.  This is a reduction only, not a positivity
hypothesis: for weight `-(k+1)`, the relation `(L(-1)+L(0))u ∈ Oₙ(V)` and the already proved
stability of that generator express the desired product through the weight `-k` case. -/
theorem higherZhuStar_higherZhuCircle_mem_of_nonnegative_first
    (n : ℕ) (v w : V)
    (h : ∀ {d : ℤ} {u : V}, u ∈ A.grading d → 0 ≤ d →
      A.higherZhuStar n u (A.higherZhuCircle n v w) ∈ A.higherZhuIdeal n) (u : V) :
    A.higherZhuStar n u (A.higherZhuCircle n v w) ∈ A.higherZhuIdeal n := by
  have aux : ∀ (k : ℕ) {u : V}, u ∈ A.grading (-(k : ℤ)) →
      A.higherZhuStar n u (A.higherZhuCircle n v w) ∈ A.higherZhuIdeal n := by
    intro k
    induction k with
    | zero =>
        intro u hu
        exact h hu (by omega)
    | succ k ih =>
        intro u hu
        have huT : A.translation u ∈ A.grading (-(k : ℤ)) := by
          convert A.translation_apply_mem_grading hu using 1
          push_cast
          ring
        have hraised := ih huT
        have hgenerator := A.higherZhuStar_L_neg_one_add_L_zero_apply_mem_higherZhuIdeal
          n u (A.higherZhuCircle n v w)
        rw [LinearMap.add_apply, A.L_neg_one_eq_translation, A.L_zero_apply hu, map_add,
          map_smul, LinearMap.add_apply, LinearMap.smul_apply] at hgenerator
        have hscaled : ((-((k + 1 : ℕ) : ℤ) : ℤ) : K) •
            A.higherZhuStar n u (A.higherZhuCircle n v w) ∈ A.higherZhuIdeal n := by
          convert (A.higherZhuIdeal n).sub_mem hgenerator hraised using 1
          module
        exact ((A.higherZhuIdeal n).smul_mem_iff
          (Int.cast_ne_zero.mpr (by omega : -((k + 1 : ℕ) : ℤ) ≠ 0))).mp hscaled
  refine A.apply_mem_of_forall_mem_grading
    ((A.higherZhuStar n).flip (A.higherZhuCircle n v w)) (fun d u hu ↦ ?_) u
  rw [LinearMap.flip_apply]
  by_cases hd : 0 ≤ d
  · exact h hu hd
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, d = -((k + 1 : ℕ) : ℤ) := by
      use (-d - 1).toNat
      omega
    exact aux (k + 1) hu

/-- **DLM Lemma 2.2, right circle-generator law.**  The statement is valid for the full internal
integer grading; the nonnegative outer-weight calculation is extended using the derivative
generator relation. -/
theorem higherZhuStar_higherZhuCircle_mem_higherZhuIdeal
    (n : ℕ) (u v w : V) :
    A.higherZhuStar n u (A.higherZhuCircle n v w) ∈ A.higherZhuIdeal n := by
  apply A.higherZhuStar_higherZhuCircle_mem_of_nonnegative_first n v w
  intro d x hx hd
  obtain ⟨D, rfl⟩ := Int.eq_ofNat_of_zero_le hd
  refine A.apply_mem_of_forall_mem_grading
    ((A.higherZhuStar n x).comp ((A.higherZhuCircle n).flip w)) (fun E y hy ↦ ?_) v
  rw [LinearMap.comp_apply, LinearMap.flip_apply]
  exact A.higherZhuStar_higherZhuCircle_mem_of_mem_nat n D hx hy w

/-- **DLM Lemma 2.2, left circle-generator law.** -/
theorem higherZhuCircle_higherZhuStar_mem_higherZhuIdeal
    (n : ℕ) (u v w : V) :
    A.higherZhuStar n (A.higherZhuCircle n v w) u ∈ A.higherZhuIdeal n := by
  have hright := A.higherZhuStar_higherZhuCircle_mem_higherZhuIdeal n u v w
  have hresidue :=
    A.zhuResidueProduct_neg_one_zero_higherZhuCircle_mem_higherZhuIdeal n u v w
  have hcomm := A.higherZhuStar_sub_higherZhuStar_sub_zhuResidueProduct_mem_higherZhuIdeal
    n u (A.higherZhuCircle n v w)
  convert (A.higherZhuIdeal n).sub_mem ((A.higherZhuIdeal n).sub_mem hright hresidue) hcomm using 1
  abel

/-- Right multiplication by an arbitrary state sends all of `Oₙ(V)` into `Oₙ(V)`. -/
theorem higherZhuStar_mem_higherZhuIdeal_of_left_mem
    (n : ℕ) {x : V} (hx : x ∈ A.higherZhuIdeal n) (u : V) :
    A.higherZhuStar n x u ∈ A.higherZhuIdeal n := by
  have hle : A.higherZhuIdeal n ≤
      Submodule.comap ((A.higherZhuStar n).flip u) (A.higherZhuIdeal n) := by
    rw [A.higherZhuIdeal_le_iff]
    constructor
    · intro v w
      exact A.higherZhuCircle_higherZhuStar_mem_higherZhuIdeal n u v w
    · intro v
      exact A.higherZhuStar_L_neg_one_add_L_zero_apply_mem_higherZhuIdeal n v u
  exact hle hx

/-- Left multiplication by an arbitrary state sends all of `Oₙ(V)` into `Oₙ(V)`. -/
theorem higherZhuStar_mem_higherZhuIdeal_of_right_mem
    (n : ℕ) (u : V) {x : V} (hx : x ∈ A.higherZhuIdeal n) :
    A.higherZhuStar n u x ∈ A.higherZhuIdeal n := by
  have hle : A.higherZhuIdeal n ≤
      Submodule.comap (A.higherZhuStar n u) (A.higherZhuIdeal n) := by
    rw [A.higherZhuIdeal_le_iff]
    constructor
    · intro v w
      exact A.higherZhuStar_higherZhuCircle_mem_higherZhuIdeal n u v w
    · intro v
      exact A.higherZhuStar_L_neg_one_add_L_zero_apply_right_mem_higherZhuIdeal n u v
  exact hle hx

end TauCeti.VertexOperatorAlgebraAxioms

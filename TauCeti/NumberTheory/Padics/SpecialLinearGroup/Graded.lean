/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Classical
public import TauCeti.NumberTheory.Padics.SpecialLinearGroup.FirstCongruence
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Group
import TauCeti.Algebra.Lie.GeneralLinear.Finrank
import TauCeti.LinearAlgebra.Matrix.Determinant.OneAddSmul
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift

/-!
# Successive congruence quotients of the p-adic special linear group

For a prime `p` and `k ≥ 1`, reduction of `(g - 1) / p^k` modulo `p` identifies
the successive congruence quotient `G_k / G_(k+1)` of `SL_n(ℤ_p)` with the additive
group of trace-zero matrices over `𝔽_p`. The group commutator induces the matrix Lie
bracket on these quotients. At odd primes the first quotient computes the dimension
of the uniform group `G₁` used in Fu's computation of the Lie lattice for `SL₂`.

The first-order determinant formula `Matrix.exists_det_one_add_smul_eq` gives the
trace condition. Conversely, a trace-zero residue matrix produces a determinant-one
matrix modulo the next level, which lifts by
`Matrix.SpecialLinearGroup.exists_map_eq_of_map_eq`.

## References

* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2)
  200 (2024), 123–152, Lemma 5.6.
-/

public section

open Matrix PadicInt
open LieAlgebra.SpecialLinear (sl)
open scoped commutatorElement

namespace TauCeti

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]

/-- The unique coefficient of `p^(k+1)` in a congruence matrix minus the identity. -/
private noncomputable def congruenceCoefficient (k : ℕ)
    (g : congruenceSubgroup n p (k + 1)) : Matrix n n ℤ_[p] :=
  (mem_congruenceSubgroup_iff_exists.mp g.property).choose

private theorem coe_eq_one_add_smul_congruenceCoefficient (k : ℕ)
    (g : congruenceSubgroup n p (k + 1)) :
    ((g : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      1 + (p : ℤ_[p]) ^ (k + 1) • congruenceCoefficient k g :=
  (mem_congruenceSubgroup_iff_exists.mp g.property).choose_spec

private theorem congruenceCoefficient_eq (k : ℕ) (g : congruenceSubgroup n p (k + 1))
    (A : Matrix n n ℤ_[p]) (hA : ((g : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      1 + (p : ℤ_[p]) ^ (k + 1) • A) :
    congruenceCoefficient k g = A := by
  have hp : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  apply smul_right_injective _ (pow_ne_zero (k + 1) hp)
  exact add_left_cancel ((coe_eq_one_add_smul_congruenceCoefficient k g).symm.trans hA)

/-- The leading coefficient of a matrix at congruence level `p^(k+1)`, reduced modulo `p`.
The target uses multiplicative notation for addition of trace-zero matrices. -/
noncomputable def congruenceSymbol (k : ℕ) :
    congruenceSubgroup n p (k + 1) →* Multiplicative (sl n (ZMod p)) where
  toFun g := Multiplicative.ofAdd ⟨(congruenceCoefficient k g).map toZMod, by
    have hdet : (1 + (p : ℤ_[p]) ^ (k + 1) • congruenceCoefficient k g).det = 1 :=
      coe_eq_one_add_smul_congruenceCoefficient k g ▸ (g : SpecialLinearGroup n ℤ_[p]).prop
    have hdvd := dvd_trace_of_det_one_add_smul_eq_one
      (mem_nonZeroDivisors_of_ne_zero (pow_ne_zero _
        (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))) hdet
    exact (AddMonoidHom.map_trace toZMod _).symm.trans
      ((toZMod_eq_zero_iff_dvd _).2 ((dvd_pow_self _ (Nat.succ_ne_zero k)).trans hdvd))⟩
  map_one' := by
    have h := congruenceCoefficient_eq k (1 : congruenceSubgroup n p (k + 1)) 0 (by simp)
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    simp [h]
  map_mul' g h := by
    let A := congruenceCoefficient k g
    let B := congruenceCoefficient k h
    have hmul : ((↑(g * h) : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
        1 + (p : ℤ_[p]) ^ (k + 1) • (A + B + (p : ℤ_[p]) ^ (k + 1) • (A * B)) := by
      rw [Subgroup.coe_mul, SpecialLinearGroup.coe_mul,
        coe_eq_one_add_smul_congruenceCoefficient k g,
        coe_eq_one_add_smul_congruenceCoefficient k h]
      simp only [add_mul, mul_add, one_mul, mul_one, smul_mul_smul_comm, smul_add, smul_smul]
      abel
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    calc
      (congruenceCoefficient k (g * h)).map toZMod =
          (A + B + (p : ℤ_[p]) ^ (k + 1) • (A * B)).map toZMod :=
        congrArg (fun C : Matrix n n ℤ_[p] ↦ C.map toZMod)
          (congruenceCoefficient_eq k (g * h) _ hmul)
      _ = A.map toZMod + B.map toZMod := by
        ext i j
        simp [pow_succ]

/-- On a matrix `1 + p^(k+1) A`, the congruence symbol is the entrywise reduction of `A`. -/
theorem coe_congruenceSymbol_apply_of_eq_one_add_smul (k : ℕ)
    (g : congruenceSubgroup n p (k + 1)) {A : Matrix n n ℤ_[p]}
    (hA : ((g : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      1 + (p : ℤ_[p]) ^ (k + 1) • A) :
    ((congruenceSymbol k g).toAdd : Matrix n n (ZMod p)) = A.map toZMod :=
  congrArg (fun B : Matrix n n ℤ_[p] ↦ B.map toZMod) (congruenceCoefficient_eq k g A hA)

/-- The kernel of the congruence symbol is the next congruence subgroup. -/
@[simp]
theorem ker_congruenceSymbol (k : ℕ) :
    (congruenceSymbol (n := n) (p := p) k).ker =
      (congruenceSubgroup n p (k + 2)).subgroupOf (congruenceSubgroup n p (k + 1)) := by
  ext g
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf]
  let A := congruenceCoefficient k g
  have hg : ((g : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      1 + (p : ℤ_[p]) ^ (k + 1) • A := coe_eq_one_add_smul_congruenceCoefficient k g
  have hA := coe_congruenceSymbol_apply_of_eq_one_add_smul k g hg
  constructor
  · intro h
    have hzero : A.map toZMod = 0 := hA.symm.trans (congrArg
      (fun x : Multiplicative (sl n (ZMod p)) ↦ (x.toAdd : Matrix n n (ZMod p))) h)
    have hdvd (i j : n) : (p : ℤ_[p]) ∣ A i j :=
      (toZMod_eq_zero_iff_dvd _).mp (congr_fun₂ hzero i j)
    choose B hB using hdvd
    have hAB : A = (p : ℤ_[p]) • Matrix.of B := Matrix.ext hB
    exact mem_congruenceSubgroup_iff_exists.mpr ⟨Matrix.of B, hg.trans (by
      rw [hAB, smul_smul, ← pow_succ])⟩
  · intro h
    obtain ⟨B, hB⟩ := mem_congruenceSubgroup_iff_exists.mp h
    rw [pow_succ, ← smul_smul] at hB
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    rw [coe_congruenceSymbol_apply_of_eq_one_add_smul k g hB]
    ext i j
    simp

/-- Every trace-zero matrix over the residue field is a congruence symbol. -/
theorem congruenceSymbol_surjective (k : ℕ) :
    Function.Surjective (congruenceSymbol (n := n) (p := p) k) := by
  intro X
  let φ : ℤ_[p] →+* ZMod (p ^ (k + 2)) := toZModPow (k + 2)
  have hX : (X.toAdd : Matrix n n (ZMod p)).trace = 0 := X.toAdd.property
  choose a ha using fun i j ↦ ZMod.ringHom_surjective toZMod (X.toAdd.val i j)
  let A : Matrix n n ℤ_[p] := Matrix.of a
  have hA : A.map toZMod = X.toAdd.val := Matrix.ext ha
  have htr : (p : ℤ_[p]) ∣ A.trace := (toZMod_eq_zero_iff_dvd _).mp (by
    rw [AddMonoidHom.map_trace, hA, hX])
  let M : Matrix n n ℤ_[p] := 1 + (p : ℤ_[p]) ^ (k + 1) • A
  have hdet : φ M.det = 1 := by
    obtain ⟨Q, hQ⟩ := exists_det_one_add_smul_eq ((p : ℤ_[p]) ^ (k + 1)) A
    obtain ⟨t, ht⟩ := htr
    rw [← map_one φ, toZModPow_eq_iff_dvd_sub (k + 2), hQ, ht]
    exact ⟨-(t + (p : ℤ_[p]) ^ k * Q), by ring⟩
  obtain ⟨g, hg, -⟩ := SpecialLinearGroup.exists_map_eq_of_map_eq φ
    ⟨M.map φ, by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet]⟩ M rfl
  have hdvd (i j : n) : (p : ℤ_[p]) ^ (k + 2) ∣
      (g : Matrix n n ℤ_[p]) i j - M i j := by
    exact (toZModPow_eq_iff_dvd_sub (k + 2)).mp (congr_fun₂ (congrArg Subtype.val hg) i j).symm
  choose b hb using hdvd
  have hg' : (g : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (k + 1) •
      (A + (p : ℤ_[p]) • Matrix.of b) := by
    rw [smul_add, smul_smul, ← pow_succ, ← add_assoc, ← sub_eq_iff_eq_add']
    exact Matrix.ext hb
  refine ⟨⟨g, mem_congruenceSubgroup_iff_exists.mpr ⟨_, hg'⟩⟩, ?_⟩
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  rw [coe_congruenceSymbol_apply_of_eq_one_add_smul k _ hg', ← hA]
  ext i j
  simp

private theorem coe_commutatorElement_eq (k l : ℕ)
    (x : congruenceSubgroup n p (k + 1)) (y : congruenceSubgroup n p (l + 1)) :
    (↑(⁅(x : SpecialLinearGroup n ℤ_[p]), (y : SpecialLinearGroup n ℤ_[p])⁆ :
      SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (k + l + 2) •
        ((congruenceCoefficient k x * congruenceCoefficient l y -
          congruenceCoefficient l y * congruenceCoefficient k x) *
          ((((y : SpecialLinearGroup n ℤ_[p]) * x)⁻¹ : SpecialLinearGroup n ℤ_[p]) :
            Matrix n n ℤ_[p])) := by
  let a : SpecialLinearGroup n ℤ_[p] := x
  let b : SpecialLinearGroup n ℤ_[p] := y
  let A := congruenceCoefficient k x
  let B := congruenceCoefficient l y
  have hxy : ((a * b : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      ((b * a : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) +
        (p : ℤ_[p]) ^ (k + l + 2) • (A * B - B * A) := by
    have hA : (a : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (k + 1) • A :=
      coe_eq_one_add_smul_congruenceCoefficient k x
    have hB : (b : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (l + 1) • B :=
      coe_eq_one_add_smul_congruenceCoefficient l y
    rw [show k + l + 2 = (k + 1) + (l + 1) by omega, pow_add]
    simp only [SpecialLinearGroup.coe_mul, hA, hB, add_mul, mul_add, one_mul, mul_one,
      smul_mul_smul_comm, smul_sub, mul_comm ((p : ℤ_[p]) ^ (l + 1))]
    abel
  have hcomm : ⁅a, b⁆ = (a * b) * (b * a)⁻¹ := by group
  calc
    ((⁅a, b⁆ : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
        ((a * b * (b * a)⁻¹ : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) :=
      congrArg Subtype.val hcomm
    _ = _ := by
      rw [SpecialLinearGroup.coe_mul, hxy, add_mul, ← SpecialLinearGroup.coe_mul, mul_inv_cancel,
        SpecialLinearGroup.coe_one, smul_mul_assoc]

/-- The commutator of matrices of positive levels has level at least the sum of their levels. -/
theorem commutatorElement_mem_congruenceSubgroup (k l : ℕ)
    (x : congruenceSubgroup n p (k + 1)) (y : congruenceSubgroup n p (l + 1)) :
    ⁅(x : SpecialLinearGroup n ℤ_[p]), (y : SpecialLinearGroup n ℤ_[p])⁆ ∈
      congruenceSubgroup n p (k + l + 2) :=
  mem_congruenceSubgroup_iff_exists.mpr ⟨_, coe_commutatorElement_eq k l x y⟩

/-- On successive congruence quotients, the group commutator induces the matrix Lie bracket. -/
theorem congruenceSymbol_commutatorElement (k l : ℕ)
    (x : congruenceSubgroup n p (k + 1)) (y : congruenceSubgroup n p (l + 1)) :
    (congruenceSymbol (k + l + 1)
      ⟨_, commutatorElement_mem_congruenceSubgroup k l x y⟩).toAdd =
      ⁅(congruenceSymbol k x).toAdd, (congruenceSymbol l y).toAdd⁆ := by
  have hone {j : ℕ} (z : congruenceSubgroup n p (j + 1)) :
      SpecialLinearGroup.map toZMod (z : SpecialLinearGroup n ℤ_[p]) = 1 :=
    mem_firstCongruenceSubgroup_iff_map_eq_one.mp ((congruenceSubgroup_one n p).le
      (congruenceSubgroup_antitone n p (Nat.le_add_left 1 j) z.property))
  let u : SpecialLinearGroup n ℤ_[p] := ((y : SpecialLinearGroup n ℤ_[p]) * x)⁻¹
  let ρ := RingHom.mapMatrix (m := n) (toZMod (p := p))
  have hred : SpecialLinearGroup.map toZMod u = 1 := by simp [u, hone x, hone y]
  have hinv : ρ (u : Matrix n n ℤ_[p]) = 1 :=
    ((SpecialLinearGroup.map_apply_coe toZMod u).symm.trans
      (congrArg Subtype.val hred)).trans SpecialLinearGroup.coe_one
  apply Subtype.ext
  rw [LieAlgebra.SpecialLinear.sl_bracket,
    coe_congruenceSymbol_apply_of_eq_one_add_smul _ _ (coe_commutatorElement_eq k l x y),
    coe_congruenceSymbol_apply_of_eq_one_add_smul k x
      (coe_eq_one_add_smul_congruenceCoefficient k x),
    coe_congruenceSymbol_apply_of_eq_one_add_smul l y
      (coe_eq_one_add_smul_congruenceCoefficient l y)]
  let A := congruenceCoefficient k x
  let B := congruenceCoefficient l y
  calc
    ρ ((A * B - B * A) * (u : Matrix n n ℤ_[p])) = ρ (A * B - B * A) := by
      rw [map_mul, hinv, mul_one]
    _ = ρ A * ρ B - ρ B * ρ A := by rw [map_sub, map_mul, map_mul]

/-- The quotient of two successive positive congruence levels is the additive group of
trace-zero matrices over the residue field. -/
noncomputable def congruenceQuotientEquiv (k : ℕ) :
    (congruenceSubgroup n p (k + 1) ⧸
      (congruenceSubgroup n p (k + 2)).subgroupOf (congruenceSubgroup n p (k + 1))) ≃*
      Multiplicative (sl n (ZMod p)) :=
  (QuotientGroup.quotientMulEquivOfEq (ker_congruenceSymbol k).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (congruenceSymbol_surjective k))

/-- On a representative, the successive congruence quotient equivalence is the congruence
symbol. -/
@[simp]
theorem congruenceQuotientEquiv_mk (k : ℕ) (g : congruenceSubgroup n p (k + 1)) :
    congruenceQuotientEquiv k (QuotientGroup.mk g) = congruenceSymbol k g := by
  rw [congruenceQuotientEquiv, MulEquiv.trans_apply, QuotientGroup.quotientMulEquivOfEq_mk]
  rfl

/-- The index of each positive congruence level in the preceding one, starting at level one. -/
theorem relIndex_congruenceSubgroup_succ (k : ℕ) :
    (congruenceSubgroup n p (k + 2)).relIndex (congruenceSubgroup n p (k + 1)) =
      p ^ (Fintype.card n ^ 2 - 1) := by
  classical
  rw [Subgroup.relIndex, Subgroup.index_eq_card,
    Nat.card_congr (congruenceQuotientEquiv (n := n) (p := p) k).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, finrank_sl]

end TauCeti

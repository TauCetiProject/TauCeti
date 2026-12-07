/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.SpecialLinearGroup.FirstCongruence
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Module
import Mathlib.Topology.MetricSpace.Ultra.TotallySeparated
import TauCeti.Algebra.Ring.GeomSum
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Lift
import TauCeti.Topology.Algebra.Group.Profinite.ProP.FiniteGeneration

/-!
# The first congruence subgroup of `SL_n(ℤ_p)` is uniform

Let `G₁ = ker(SL_n(ℤ_p) → SL_n(𝔽_p))` be the first congruence subgroup
(`TauCeti.firstCongruenceSubgroup`). This file proves that `G₁` is a uniform pro-`p` group for
every odd prime `p`: it is pro-`p`, topologically finitely generated, torsion-free and powerful.
Uniform groups are the groups to which Lazard's theory attaches an integral Lie algebra, and `G₁`
for `n = 2` is the group whose Iwasawa algebra is microlocalised by Ardakov and Wadsley and whose
Lie lattice is `p · sl₂(ℤ_p)`.

Everything comes from the congruence filtration `G_k = ker(SL_n(ℤ_p) → SL_n(ℤ/p^k))`, `k ≥ 1`,
whose members are the determinant-one matrices `1 + p^k A`. The binomial theorem gives, for
`k ≥ 1` and `p` odd (`TauCeti.exists_one_add_prime_pow_succ_nsmul_pow_eq`),

  `(1 + p^k A)^p ≡ 1 + p^(k+1) A  (mod p^(k+2))`.

Hence the `p`-th power map sends `G_k` into `G_(k+1)`, which makes `G₁` pro-`p`; it is injective
on the graded pieces, which makes `G₁` torsion-free; and it is onto `G_(k+1)` modulo `G_(k+2)`,
once a matrix `1 + p^k A` with `A ≡ B (mod p)` has been corrected to determinant one
(`Matrix.SpecialLinearGroup.exists_map_eq_of_map_eq`), using that `p` divides the trace of `B`.
Successive approximation then puts `G₂` inside the closed power subgroup `G₁ᵖ`, while the
commutator `(1 + pA, 1 + pB)` lies in `G₂`, so `G₁` is powerful; and `G₁ᵖ` being open makes `G₁`
topologically finitely generated. At `p = 2` the congruence above holds only from `k = 2` on,
which still gives finite generation; but `G₁ ≤ SL₂(ℤ₂)` contains `-1`, so it is neither
torsion-free nor uniform.

## Main results

* `TauCeti.isProP_firstCongruenceSubgroup`: `G₁` is pro-`p`.
* `TauCeti.isTopologicallyFinitelyGenerated_firstCongruenceSubgroup`: `G₁` is topologically
  finitely generated.
* `TauCeti.isMulTorsionFree_firstCongruenceSubgroup`: for `p` odd, `G₁` is torsion-free.
* `TauCeti.isPowerful_firstCongruenceSubgroup`: for `p` odd, `G₁` is powerful.
* `TauCeti.isUniform_firstCongruenceSubgroup`: for `p` odd, `G₁` is uniform.
* `TauCeti.not_isUniform_firstCongruenceSubgroup_fin_two_two`: the first congruence subgroup of
  `SL₂(ℤ₂)` is not uniform.

## References

* J. D. Dixon, M. P. F. du Sautoy, A. Mann and D. Segal, *Analytic pro-`p` groups*, second
  edition, Cambridge Stud. Adv. Math. 61 (1999), Theorem 5.2 (the congruence subgroups of
  `GL_d(ℤ_p)` are uniform).
* W. Fu, *Sharp bounds for multiplicities of Bianchi modular forms*, Ann. of Math. (2) 200
  (2024), 123–152, Lemma 5.6.
-/

public section

open Matrix PadicInt Topology
open scoped commutatorElement

namespace TauCeti

/-! ### The congruence filtration -/

variable {n : Type*} [Fintype n] [DecidableEq n] {p : ℕ} [Fact p.Prime]

variable (n p) in
/-- The congruence subgroup `G_k = ker(SL_n(ℤ_p) → SL_n(ℤ/p^k))` of level `p ^ k`. -/
private noncomputable def level (k : ℕ) : Subgroup (SpecialLinearGroup n ℤ_[p]) :=
  (SpecialLinearGroup.map (toZModPow (p := p) k)).ker

private theorem mem_level_iff_dvd {k : ℕ} {g : SpecialLinearGroup n ℤ_[p]} :
    g ∈ level n p k ↔ ∀ i j, (p : ℤ_[p]) ^ k ∣ ((g : Matrix n n ℤ_[p]) - 1) i j := by
  rw [level, MonoidHom.mem_ker, SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j ↦ ?_
  rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, Matrix.sub_apply, map_sub,
    sub_eq_zero, SpecialLinearGroup.map_apply_coe, Matrix.map_apply, SpecialLinearGroup.coe_one]
  rcases eq_or_ne i j with rfl | hij <;> simp [*]

private theorem mem_level_iff {k : ℕ} {g : SpecialLinearGroup n ℤ_[p]} :
    g ∈ level n p k ↔ ∃ A : Matrix n n ℤ_[p], (g : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ k • A := by
  rw [mem_level_iff_dvd]
  refine ⟨fun h ↦ ?_, fun ⟨A, hA⟩ i j ↦ ⟨A i j, by simp [hA]⟩⟩
  choose A hA using h
  exact ⟨Matrix.of A, by ext i j; simp [← hA]⟩

private theorem level_one : level n p 1 = firstCongruenceSubgroup n p := by
  ext g
  rw [mem_level_iff_dvd, mem_firstCongruenceSubgroup_iff, pow_one]

private theorem level_anti {k l : ℕ} (hkl : k ≤ l) : level n p l ≤ level n p k := fun g hg ↦ by
  obtain ⟨A, hA⟩ := mem_level_iff.mp hg
  exact mem_level_iff.mpr ⟨(p : ℤ_[p]) ^ (l - k) • A, by
    rw [hA, smul_smul, ← pow_add, Nat.add_sub_cancel' hkl]⟩

private theorem isOpen_level (k : ℕ) : IsOpen (level n p k : Set (SpecialLinearGroup n ℤ_[p])) := by
  rw [level, MonoidHom.coe_ker]
  exact (isOpen_discrete {1}).preimage (continuous_toZModPow k).specialLinearGroup_map

/-- A matrix congruent to `1` modulo every power of `p` is `1`. -/
private theorem eq_one_of_forall_mem_level {g : SpecialLinearGroup n ℤ_[p]}
    (hg : ∀ k, g ∈ level n p k) : g = 1 := by
  by_contra hne
  obtain ⟨m, hm⟩ := exists_setOf_pow_dvd_sub_one_subset
    (isOpen_compl_singleton.mem_nhds (Ne.symm hne))
  exact hm (mem_level_iff_dvd.mp (hg m)) rfl

/-- The congruence subgroups form a basis of neighbourhoods of `1` in `G₁`. -/
private theorem exists_level_subset {W : Set (firstCongruenceSubgroup n p)}
    (hW : W ∈ 𝓝 (1 : firstCongruenceSubgroup n p)) :
    ∃ m, ∀ z : firstCongruenceSubgroup n p, (z : SpecialLinearGroup n ℤ_[p]) ∈ level n p m →
      z ∈ W := by
  have hW' := (isOpen_firstCongruenceSubgroup n p).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hW
  obtain ⟨m, hm⟩ := exists_setOf_pow_dvd_sub_one_subset hW'
  refine ⟨m, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hwz⟩ := hm (mem_level_iff_dvd.mp hz)
  exact Subtype.ext hwz ▸ hw

/-- Modulo `p ^ (k + 2)`, the `m`-th power of `1 + p ^ (k + 1) A` is `1 + p ^ (k + 1) m A`. -/
private theorem exists_one_add_smul_pow (k m : ℕ) (A : Matrix n n ℤ_[p]) :
    ∃ B : Matrix n n ℤ_[p], (1 + (p : ℤ_[p]) ^ (k + 1) • A) ^ m =
      1 + (p : ℤ_[p]) ^ (k + 1) • ((m : ℤ_[p]) • A + (p : ℤ_[p]) • B) := by
  obtain ⟨v, -, hv, -⟩ := exists_one_add_pow_eq_and_geom_sum_eq ((p : ℤ_[p]) ^ (k + 1) • A) m
  refine ⟨(p : ℤ_[p]) ^ k • (A ^ 2 * v), ?_⟩
  rw [hv, ← nsmul_eq_mul, ← Nat.cast_smul_eq_nsmul ℤ_[p], smul_pow, smul_mul_assoc]
  module

/-- The `p`-th power of an element of `G_(k+1)` lies in `G_(k+2)`. -/
private theorem pow_mem_level_succ {k : ℕ} {g : SpecialLinearGroup n ℤ_[p]}
    (hg : g ∈ level n p (k + 1)) : g ^ p ∈ level n p (k + 2) := by
  obtain ⟨A, hA⟩ := mem_level_iff.mp hg
  obtain ⟨B, hB⟩ := exists_one_add_smul_pow k p A
  refine mem_level_iff.mpr ⟨A + B, ?_⟩
  rw [SpecialLinearGroup.coe_pow, hA, hB, ← smul_add, smul_smul, ← pow_succ]

/-- For `p` odd or `k ≥ 1`, `(1 + p ^ (k + 1) A) ^ p ≡ 1 + p ^ (k + 2) A` modulo `p ^ (k + 3)`. -/
private theorem exists_one_add_smul_pow_prime {k : ℕ} (hpk : p ≠ 2 ∨ k ≠ 0)
    (A : Matrix n n ℤ_[p]) : ∃ B : Matrix n n ℤ_[p], (1 + (p : ℤ_[p]) ^ (k + 1) • A) ^ p =
      1 + (p : ℤ_[p]) ^ (k + 2) • (A + (p : ℤ_[p]) • B) := by
  obtain ⟨w, hw⟩ := exists_one_add_prime_pow_succ_nsmul_pow_eq (Fact.out : p.Prime) hpk A
  refine ⟨w, ?_⟩
  simpa only [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] using hw

private theorem pow_pow_mem_level {g : SpecialLinearGroup n ℤ_[p]}
    (hg : g ∈ firstCongruenceSubgroup n p) (e : ℕ) : g ^ p ^ e ∈ level n p (e + 1) := by
  induction e with
  | zero => rwa [pow_zero, pow_one, level_one]
  | succ e ih => rw [pow_succ, pow_mul]; exact pow_mem_level_succ ih

/-! ### Torsion -/

/-- For `p` odd, the `p`-th power of `1 + p ^ (k + 1) A` with `A ≢ 0 (mod p)` is
`1 + p ^ (k + 2) A'` with `A' ≢ 0 (mod p)`. -/
private theorem exists_pow_prime_of_not_dvd (hp : p ≠ 2) {k : ℕ}
    {g : SpecialLinearGroup n ℤ_[p]} {A : Matrix n n ℤ_[p]}
    (hg : (g : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (k + 1) • A)
    (hA : ¬∃ B, A = (p : ℤ_[p]) • B) :
    ∃ A' : Matrix n n ℤ_[p], ((g ^ p : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      1 + (p : ℤ_[p]) ^ (k + 2) • A' ∧ ¬∃ B, A' = (p : ℤ_[p]) • B := by
  obtain ⟨b, hb⟩ := exists_one_add_smul_pow_prime (Or.inl hp) A
  refine ⟨A + (p : ℤ_[p]) • b, by rw [SpecialLinearGroup.coe_pow, hg, hb],
    fun ⟨B, hB⟩ ↦ hA ⟨B - b, ?_⟩⟩
  rw [smul_sub, ← hB, add_sub_cancel_right]

/-- For `m` prime to `p`, the `m`-th power of `1 + p ^ (k + 1) A` with `A ≢ 0 (mod p)` is
`1 + p ^ (k + 1) A'` with `A' ≢ 0 (mod p)`. -/
private theorem exists_pow_coprime_of_not_dvd {k m : ℕ} (hm : ¬p ∣ m)
    {g : SpecialLinearGroup n ℤ_[p]} {A : Matrix n n ℤ_[p]}
    (hg : (g : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (k + 1) • A)
    (hA : ¬∃ B, A = (p : ℤ_[p]) • B) :
    ∃ A' : Matrix n n ℤ_[p], ((g ^ m : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      1 + (p : ℤ_[p]) ^ (k + 1) • A' ∧ ¬∃ B, A' = (p : ℤ_[p]) • B := by
  obtain ⟨b, hb⟩ := exists_one_add_smul_pow k m A
  obtain ⟨u, hu⟩ : IsUnit (m : ℤ_[p]) := isUnit_iff.mpr <| norm_natCast_eq_one_iff.mpr <|
    ((Fact.out : p.Prime).coprime_iff_not_dvd).mpr hm
  refine ⟨(m : ℤ_[p]) • A + (p : ℤ_[p]) • b, by rw [SpecialLinearGroup.coe_pow, hg, hb],
    fun ⟨B, hB⟩ ↦ hA ⟨(↑u⁻¹ : ℤ_[p]) • (B - b), ?_⟩⟩
  rw [smul_comm, smul_sub, ← hB, add_sub_cancel_right, ← hu, smul_smul, Units.inv_mul, one_smul]

/-- For `p` odd, an element of `G₁` of finite order is `1`. -/
private theorem eq_one_of_pow_eq_one (hp : p ≠ 2) {g : SpecialLinearGroup n ℤ_[p]}
    (hg : g ∈ firstCongruenceSubgroup n p) {m : ℕ} (hm : m ≠ 0) (hgm : g ^ m = 1) : g = 1 := by
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p (Fact.out : p.Prime).ne_one
  refine eq_one_of_forall_mem_level fun j ↦ level_anti (Nat.le_succ j) ?_
  -- Show `g ∈ G_(j+1)` by induction on `j`; the step fails only if `g = 1 + p^(j+1) A` with
  -- `A ≢ 0 (mod p)`, and then `g ^ (p ^ e * b) = 1 + p^(j+1+e) A'` with `A' ≢ 0 (mod p)`.
  induction j with
  | zero => rwa [level_one]
  | succ j ih =>
    obtain ⟨A, hA⟩ := mem_level_iff.mp ih
    by_contra hnot
    have hA' : ¬∃ B, A = (p : ℤ_[p]) • B := fun ⟨B, hB⟩ ↦ hnot <| mem_level_iff.mpr
      ⟨B, by rw [hA, hB, smul_smul, ← pow_succ]⟩
    have key : ∀ e, ∃ A' : Matrix n n ℤ_[p],
        ((g ^ p ^ e : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
          1 + (p : ℤ_[p]) ^ (j + e + 1) • A' ∧ ¬∃ B, A' = (p : ℤ_[p]) • B := by
      intro e
      induction e with
      | zero => exact ⟨A, by rw [pow_zero, pow_one, hA, add_zero], hA'⟩
      | succ e ihe =>
        obtain ⟨A', hA', hndvd⟩ := ihe
        rw [pow_succ, pow_mul, show j + (e + 1) + 1 = j + e + 2 by omega]
        exact exists_pow_prime_of_not_dvd hp hA' hndvd
    obtain ⟨A₁, hA₁, hndvd₁⟩ := key e
    obtain ⟨A₂, hA₂, hndvd₂⟩ := exists_pow_coprime_of_not_dvd hb hA₁ hndvd₁
    rw [← pow_mul, hgm, SpecialLinearGroup.coe_one, left_eq_add, smul_eq_zero] at hA₂
    obtain h | h := hA₂
    · exact absurd h (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    · exact hndvd₂ ⟨0, by rw [h, smul_zero]⟩

/-! ### Powers and commutators -/

/-- **Lifting a `p`-th root modulo the next level.** For `p` odd or `j ≥ 1`, every
`y ∈ G_(j+2)` agrees with the `p`-th power of some `x ∈ G_(j+1)` modulo `G_(j+3)`. -/
private theorem exists_pow_inv_mul_mem_level {j : ℕ} (hpj : p ≠ 2 ∨ j ≠ 0)
    {y : SpecialLinearGroup n ℤ_[p]} (hy : y ∈ level n p (j + 2)) :
    ∃ x ∈ level n p (j + 1), (x ^ p)⁻¹ * y ∈ level n p (j + 3) := by
  set c : ℤ_[p] := (p : ℤ_[p]) with hc
  have hc0 : c ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  obtain ⟨B, hB⟩ := mem_level_iff.mp hy
  -- `det (1 + c ^ (j + 2) • B) = 1` forces `c ∣ trace B`.
  obtain ⟨t, ht⟩ : c ∣ B.trace := by
    have hdet := y.prop
    rw [hB, ← hc, det_one_add_smul, add_assoc, add_eq_left,
      pow_two, ← mul_assoc, ← add_mul, mul_eq_zero, or_iff_left (pow_ne_zero _ hc0),
      add_eq_zero_iff_eq_neg] at hdet
    rw [hdet, dvd_neg]
    exact (dvd_pow_self c (Nat.succ_ne_zero _)).mul_left _
  -- Hence `x₀ = 1 + c ^ (j + 1) • B` has determinant `≡ 1 (mod c ^ (j + 2))` and corrects to an
  -- element `x` of `SL_n(ℤ_p)` with `x ≡ x₀ (mod c ^ (j + 2))`.
  set x₀ : Matrix n n ℤ_[p] := 1 + c ^ (j + 1) • B
  have hdet₀ : toZModPow (j + 2) x₀.det = 1 := by
    rw [det_one_add_smul, ht, map_add, map_add, map_one, add_assoc, add_eq_left, ← map_add,
      ← RingHom.mem_ker, ker_toZModPow, Ideal.mem_span_singleton, ← hc]
    exact dvd_add ⟨t, by ring⟩ (dvd_mul_of_dvd_right ⟨c ^ j, by ring⟩ _)
  set φ : ℤ_[p] →+* ZMod (p ^ (j + 2)) := toZModPow (j + 2)
  obtain ⟨x, hx, -⟩ := SpecialLinearGroup.exists_map_eq_of_map_eq φ
    ⟨x₀.map φ, by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet₀]⟩ x₀ rfl
  have hdvd : ∀ i k, c ^ (j + 2) ∣ ((x : Matrix n n ℤ_[p]) - x₀) i k := fun i k ↦ by
    rw [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, Matrix.sub_apply, map_sub,
      sub_eq_zero]
    exact congr_fun₂ (congrArg Subtype.val hx) i k
  choose D hD using hdvd
  have hxD : (x : Matrix n n ℤ_[p]) = 1 + c ^ (j + 1) • (B + c • Matrix.of D) := by
    rw [smul_add, smul_smul, ← pow_succ, ← add_assoc, ← sub_eq_iff_eq_add']
    ext i k
    simp [← hD, x₀]
  refine ⟨x, mem_level_iff.mpr ⟨_, hxD⟩, ?_⟩
  -- `x ^ p ≡ 1 + c ^ (j + 2) • B = y (mod c ^ (j + 3))`.
  obtain ⟨b, hb⟩ := exists_one_add_smul_pow_prime hpj (B + c • Matrix.of D)
  have hy' : (y : Matrix n n ℤ_[p]) = ((x ^ p : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) -
      c ^ (j + 3) • (Matrix.of D + b) := by
    rw [SpecialLinearGroup.coe_pow, hxD, hb, hB, smul_add, smul_add, smul_add, smul_smul,
      smul_smul, ← pow_succ]
    abel
  refine mem_level_iff.mpr ⟨-(((x ^ p)⁻¹ : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) *
    (Matrix.of D + b), ?_⟩
  rw [SpecialLinearGroup.coe_mul, hy', mul_sub, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, mul_smul_comm, neg_mul, smul_neg, sub_eq_add_neg]

/-- The commutator of two elements of `G₁` lies in `G₂`. -/
private theorem commutatorElement_mem_level_two {x y : SpecialLinearGroup n ℤ_[p]}
    (hx : x ∈ firstCongruenceSubgroup n p) (hy : y ∈ firstCongruenceSubgroup n p) :
    ⁅x, y⁆ ∈ level n p 2 := by
  rw [← level_one] at hx hy
  obtain ⟨A, hA⟩ := mem_level_iff.mp hx
  obtain ⟨B, hB⟩ := mem_level_iff.mp hy
  have hxy : ((x * y : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      ((y * x : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) +
        (p : ℤ_[p]) ^ 2 • (A * B - B * A) := by
    simp only [SpecialLinearGroup.coe_mul, hA, hB, pow_one, add_mul, mul_add, one_mul, mul_one,
      smul_mul_smul_comm, ← pow_two, smul_sub]
    abel
  have hcomm : ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by group
  refine mem_level_iff.mpr ⟨(A * B - B * A) * (((y * x)⁻¹ : SpecialLinearGroup n ℤ_[p]) :
    Matrix n n ℤ_[p]), ?_⟩
  rw [hcomm, SpecialLinearGroup.coe_mul, hxy, add_mul, ← SpecialLinearGroup.coe_mul,
    mul_inv_cancel, SpecialLinearGroup.coe_one, smul_mul_assoc]

/-! ### The closed power subgroup of `G₁` -/

/-- For `p` odd or `J ≥ 1`, the congruence subgroup `G_(J+2)` lies in the closed power subgroup
`G₁ᵖ`: successive approximation by products of `p`-th powers. -/
private theorem level_le_closedPowerSubgroup {J : ℕ} (hpJ : p ≠ 2 ∨ J ≠ 0) :
    (level n p (J + 2)).comap (firstCongruenceSubgroup n p).subtype ≤
      closedPowerSubgroup p (firstCongruenceSubgroup n p) := by
  set Γ := firstCongruenceSubgroup n p
  set S : Subgroup Γ := Subgroup.closure (Set.range fun g : Γ ↦ g ^ p)
  -- After `m` steps, `y` agrees with an element of `S` modulo `G_(J+m+2)`.
  have approx : ∀ m, ∀ y : Γ, (y : SpecialLinearGroup n ℤ_[p]) ∈ level n p (J + 2) →
      ∃ s ∈ S, ((s⁻¹ * y : Γ) : SpecialLinearGroup n ℤ_[p]) ∈ level n p (J + m + 2) := by
    intro m y hy
    induction m with
    | zero => exact ⟨1, S.one_mem, by rwa [inv_one, one_mul, add_zero]⟩
    | succ m ih =>
      obtain ⟨s, hs, hsy⟩ := ih
      obtain ⟨x, hx, hxy⟩ := exists_pow_inv_mul_mem_level (j := J + m)
        (hpJ.imp_right fun _ ↦ by omega) hsy
      have hxΓ : x ∈ Γ := (level_one (n := n) (p := p)).le (level_anti (by omega) hx)
      refine ⟨s * ⟨x, hxΓ⟩ ^ p, S.mul_mem hs (Subgroup.subset_closure ⟨_, rfl⟩), ?_⟩
      rw [show J + (m + 1) + 2 = J + m + 3 by omega, _root_.mul_inv_rev, mul_assoc,
        Subgroup.coe_mul, Subgroup.coe_inv, Subgroup.coe_pow]
      exact hxy
  intro y hy
  rw [closedPowerSubgroup_eq_topologicalClosure, ← SetLike.mem_coe,
    Subgroup.topologicalClosure_coe, mem_closure_iff_nhds]
  intro V hV
  have hW : (fun z ↦ y * z) ⁻¹' V ∈ 𝓝 (1 : Γ) :=
    ((continuous_const.mul continuous_id).tendsto' 1 y (mul_one y)) hV
  obtain ⟨m, hm⟩ := exists_level_subset hW
  obtain ⟨s, hs, hsy⟩ := approx m y hy
  refine ⟨s, ?_, hs⟩
  have := hm (s⁻¹ * y)⁻¹ (by
    rw [Subgroup.coe_inv]
    exact inv_mem (level_anti (by omega) hsy))
  simpa using this

/-! ### Uniformity -/

variable (n p)

/-- **The first congruence subgroup is pro-`p`**: every quotient of `G₁` by an open normal
subgroup is a `p`-group. -/
theorem isProP_firstCongruenceSubgroup : IsProP p (firstCongruenceSubgroup n p) := by
  refine isProP_iff.mpr fun U g ↦ ?_
  induction g using QuotientGroup.induction_on with | H z => ?_
  obtain ⟨m, hm⟩ := exists_level_subset (U.isOpen.mem_nhds U.one_mem)
  refine ⟨m, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine hm _ ?_
  rw [Subgroup.coe_pow]
  exact level_anti (Nat.le_succ m) (pow_pow_mem_level z.property m)

/-- **The first congruence subgroup is topologically finitely generated**: its Frattini subgroup
contains the open congruence subgroup `G₃`. -/
theorem isTopologicallyFinitelyGenerated_firstCongruenceSubgroup :
    IsTopologicallyFinitelyGenerated (firstCongruenceSubgroup n p) := by
  have hopen : IsOpen (((level n p 3).comap (firstCongruenceSubgroup n p).subtype :
      Subgroup (firstCongruenceSubgroup n p)) : Set (firstCongruenceSubgroup n p)) := by
    rw [Subgroup.coe_comap, Subgroup.coe_subtype]
    exact (isOpen_level 3).preimage continuous_subtypeVal
  refine (isProP_firstCongruenceSubgroup n p
    ).isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini.mpr (Subgroup.isOpen_mono ?_ hopen)
  refine (level_le_closedPowerSubgroup (J := 1) (Or.inr one_ne_zero)).trans ?_
  exact (closedPowerSubgroup_le_iff isClosed_proPFrattini).mpr fun g ↦ pow_mem_proPFrattini g

variable {n p}

/-- **The first congruence subgroup is torsion-free** for an odd prime `p`. For `p = 2` this fails
already for `SL₂` (`TauCeti.not_isMulTorsionFree_firstCongruenceSubgroup_fin_two_two`). -/
theorem isMulTorsionFree_firstCongruenceSubgroup (hp : p ≠ 2) :
    IsMulTorsionFree (firstCongruenceSubgroup n p) := by
  refine isMulTorsionFree_iff_not_isOfFinOrder.mpr fun g hg hfin ↦ hg ?_
  obtain ⟨m, hm, hgm⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  exact Subtype.ext <| eq_one_of_pow_eq_one hp g.property hm.ne' (by
    rw [← Subgroup.coe_pow, hgm, Subgroup.coe_one])

/-- **The first congruence subgroup is powerful** for an odd prime `p`: its commutators lie in
`G₂`, which lies in the closed power subgroup `G₁ᵖ`. -/
theorem isPowerful_firstCongruenceSubgroup (hp : p ≠ 2) :
    IsPowerful p (firstCongruenceSubgroup n p) := by
  rw [isPowerful_iff_of_ne_two hp, commutator_def, Subgroup.commutator_le]
  refine fun x _ y _ ↦ level_le_closedPowerSubgroup (J := 0) (Or.inl hp) ?_
  rw [Subgroup.mem_comap, Subgroup.coe_subtype, commutatorElement_def]
  push_cast
  rw [← commutatorElement_def]
  exact commutatorElement_mem_level_two x.property y.property

/-- **The first congruence subgroup of `SL_n(ℤ_p)` is uniform** for an odd prime `p`. For `n = 2`
this is the uniform group `G₁` of Ardakov–Wadsley and Fu; for `p = 2` and `n = 2` it fails
(`TauCeti.not_isUniform_firstCongruenceSubgroup_fin_two_two`). -/
theorem isUniform_firstCongruenceSubgroup (hp : p ≠ 2) :
    IsUniform p (firstCongruenceSubgroup n p) where
  isProP := isProP_firstCongruenceSubgroup n p
  isTopologicallyFinitelyGenerated := isTopologicallyFinitelyGenerated_firstCongruenceSubgroup n p
  isMulTorsionFree := isMulTorsionFree_firstCongruenceSubgroup hp
  isPowerful := isPowerful_firstCongruenceSubgroup hp

/-- The first congruence subgroup of `SL₂(ℤ₂)` is not torsion-free: it contains `-1`
(`TauCeti.neg_one_mem_firstCongruenceSubgroup_iff`), which has order two. -/
theorem not_isMulTorsionFree_firstCongruenceSubgroup_fin_two_two :
    ¬IsMulTorsionFree (firstCongruenceSubgroup (Fin 2) 2) := by
  rw [not_isMulTorsionFree_iff_isOfFinOrder]
  refine ⟨⟨-1, neg_one_mem_firstCongruenceSubgroup_iff.mpr rfl⟩, fun h ↦ ?_,
    isOfFinOrder_iff_pow_eq_one.mpr ⟨2, two_pos, Subtype.ext (by simp)⟩⟩
  have h00 := congrArg (fun g : firstCongruenceSubgroup (Fin 2) 2 ↦
    ((g : SpecialLinearGroup (Fin 2) ℤ_[2]) : Matrix (Fin 2) (Fin 2) ℤ_[2]) 0 0) h
  norm_num at h00

/-- The first congruence subgroup of `SL₂(ℤ₂)` is not uniform, as it has torsion; so the
hypothesis `p ≠ 2` of `TauCeti.isUniform_firstCongruenceSubgroup` cannot be dropped. -/
theorem not_isUniform_firstCongruenceSubgroup_fin_two_two :
    ¬IsUniform 2 (firstCongruenceSubgroup (Fin 2) 2) :=
  fun h ↦ not_isMulTorsionFree_firstCongruenceSubgroup_fin_two_two h.isMulTorsionFree

end TauCeti

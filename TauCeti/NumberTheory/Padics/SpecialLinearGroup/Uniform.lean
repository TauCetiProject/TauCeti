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

Everything comes from the congruence filtration `G_k = ker(SL_n(ℤ_p) → SL_n(ℤ/p^k))`, `k ≥ 1`
(`TauCeti.congruenceSubgroup`), whose members are the determinant-one matrices `1 + p^k A`. The
binomial theorem gives, for `k ≥ 1` and `p` odd
(`TauCeti.exists_one_add_prime_pow_succ_nsmul_pow_eq`),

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
* `TauCeti.closedPowerSubgroup_firstCongruenceSubgroup`: for `p` odd, the closed power subgroup
  `G₁ᵖ` is the second congruence subgroup `G₂` (`TauCeti.congruenceSubgroup`).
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

/-- The congruence subgroups form a basis of neighbourhoods of `1` in `G₁`. -/
private theorem exists_congruenceSubgroup_subset {W : Set (firstCongruenceSubgroup n p)}
    (hW : W ∈ 𝓝 (1 : firstCongruenceSubgroup n p)) :
    ∃ m, ∀ z : firstCongruenceSubgroup n p,
      (z : SpecialLinearGroup n ℤ_[p]) ∈ congruenceSubgroup n p m → z ∈ W := by
  have hW' := (isOpen_firstCongruenceSubgroup n p).isOpenEmbedding_subtypeVal.image_mem_nhds.mpr hW
  obtain ⟨m, -, hm⟩ := (hasBasis_nhds_one_congruenceSubgroup n p).mem_iff.mp hW'
  refine ⟨m, fun z hz ↦ ?_⟩
  obtain ⟨w, hw, hwz⟩ := hm hz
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
private theorem pow_mem_congruenceSubgroup_succ {k : ℕ} {g : SpecialLinearGroup n ℤ_[p]}
    (hg : g ∈ congruenceSubgroup n p (k + 1)) : g ^ p ∈ congruenceSubgroup n p (k + 2) := by
  obtain ⟨A, hA⟩ := mem_congruenceSubgroup_iff_exists.mp hg
  obtain ⟨B, hB⟩ := exists_one_add_smul_pow k p A
  refine mem_congruenceSubgroup_iff_exists.mpr ⟨A + B, ?_⟩
  rw [SpecialLinearGroup.coe_pow, hA, hB, ← smul_add, smul_smul, ← pow_succ]

/-- For `p` odd or `k ≥ 1`, `(1 + p ^ (k + 1) A) ^ p ≡ 1 + p ^ (k + 2) A` modulo `p ^ (k + 3)`. -/
private theorem exists_one_add_smul_pow_prime {k : ℕ} (hpk : p ≠ 2 ∨ k ≠ 0)
    (A : Matrix n n ℤ_[p]) : ∃ B : Matrix n n ℤ_[p], (1 + (p : ℤ_[p]) ^ (k + 1) • A) ^ p =
      1 + (p : ℤ_[p]) ^ (k + 2) • (A + (p : ℤ_[p]) • B) := by
  obtain ⟨w, hw⟩ := exists_one_add_prime_pow_succ_nsmul_pow_eq (Fact.out : p.Prime) hpk A
  refine ⟨w, ?_⟩
  simpa only [← Nat.cast_smul_eq_nsmul ℤ_[p], Nat.cast_pow] using hw

private theorem pow_pow_mem_congruenceSubgroup {g : SpecialLinearGroup n ℤ_[p]}
    (hg : g ∈ firstCongruenceSubgroup n p) (e : ℕ) :
    g ^ p ^ e ∈ congruenceSubgroup n p (e + 1) := by
  induction e with
  | zero => rwa [pow_zero, pow_one, congruenceSubgroup_one n p]
  | succ e ih => rw [pow_succ, pow_mul]; exact pow_mem_congruenceSubgroup_succ ih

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
  simp [smul_comm (p : ℤ_[p]), smul_sub, ← hB, ← hu, smul_smul]

/-- For `p` odd, the `p ^ e`-th power of `1 + p ^ (k + 1) A` with `A ≢ 0 (mod p)` is
`1 + p ^ (k + e + 1) A'` with `A' ≢ 0 (mod p)`. -/
private theorem exists_pow_prime_pow_of_not_dvd (hp : p ≠ 2) {k : ℕ}
    {g : SpecialLinearGroup n ℤ_[p]} {A : Matrix n n ℤ_[p]}
    (hg : (g : Matrix n n ℤ_[p]) = 1 + (p : ℤ_[p]) ^ (k + 1) • A)
    (hA : ¬∃ B, A = (p : ℤ_[p]) • B) (e : ℕ) :
    ∃ A' : Matrix n n ℤ_[p], ((g ^ p ^ e : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      1 + (p : ℤ_[p]) ^ (k + e + 1) • A' ∧ ¬∃ B, A' = (p : ℤ_[p]) • B := by
  induction e with
  | zero => exact ⟨A, by rw [pow_zero, pow_one, hg, add_zero], hA⟩
  | succ e ih =>
    obtain ⟨A', hA', hndvd⟩ := ih
    rw [pow_succ, pow_mul, show k + (e + 1) + 1 = k + e + 2 by omega]
    exact exists_pow_prime_of_not_dvd hp hA' hndvd

/-- For `p` odd, an element of `G₁` of finite order is `1`. -/
private theorem eq_one_of_pow_eq_one (hp : p ≠ 2) {g : SpecialLinearGroup n ℤ_[p]}
    (hg : g ∈ firstCongruenceSubgroup n p) {m : ℕ} (hm : m ≠ 0) (hgm : g ^ m = 1) : g = 1 := by
  obtain ⟨e, b, hb, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm p (Fact.out : p.Prime).ne_one
  rw [← Subgroup.mem_bot, ← iInf_congruenceSubgroup n p, Subgroup.mem_iInf]
  refine fun j ↦ congruenceSubgroup_antitone n p (Nat.le_succ j) ?_
  -- Show `g ∈ G_(j+1)` by induction on `j`; the step fails only if `g = 1 + p^(j+1) A` with
  -- `A ≢ 0 (mod p)`, and then `g ^ (p ^ e * b) = 1 + p^(j+1+e) A'` with `A' ≢ 0 (mod p)`.
  induction j with
  | zero => rwa [congruenceSubgroup_one n p]
  | succ j ih =>
    obtain ⟨A, hA⟩ := mem_congruenceSubgroup_iff_exists.mp ih
    by_contra hnot
    have hA' : ¬∃ B, A = (p : ℤ_[p]) • B := fun ⟨B, hB⟩ ↦
      hnot <| mem_congruenceSubgroup_iff_exists.mpr ⟨B, by rw [hA, hB, smul_smul, ← pow_succ]⟩
    obtain ⟨A₁, hA₁, hndvd₁⟩ := exists_pow_prime_pow_of_not_dvd hp hA hA' e
    obtain ⟨A₂, hA₂, hndvd₂⟩ := exists_pow_coprime_of_not_dvd hb hA₁ hndvd₁
    rw [← pow_mul, hgm, SpecialLinearGroup.coe_one, left_eq_add, smul_eq_zero] at hA₂
    obtain h | h := hA₂
    · exact absurd h (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
    · exact hndvd₂ ⟨0, by rw [h, smul_zero]⟩

/-! ### Powers and commutators -/

/-- Expansion of the determinant to first order: `det (1 + r • B) = 1 + r (trace B + r Q)` for
some `Q`. -/
private theorem exists_det_one_add_smul_eq {R : Type*} [CommRing R] (r : R) (B : Matrix n n R) :
    ∃ Q, (1 + r • B).det = 1 + r * (B.trace + r * Q) := by
  obtain ⟨Q, hQ⟩ : ∃ Q, (1 + r • B).det = 1 + B.trace * r + Q * r ^ 2 := ⟨_, det_one_add_smul r B⟩
  exact ⟨Q, by rw [hQ]; ring⟩

/-- If `1 + p ^ (k + 1) • B` has determinant one, then `p` divides the trace of `B`. -/
private theorem dvd_trace_of_det_one_add_pow_smul_eq_one {k : ℕ} {B : Matrix n n ℤ_[p]}
    (h : (1 + (p : ℤ_[p]) ^ (k + 1) • B).det = 1) : (p : ℤ_[p]) ∣ B.trace := by
  obtain ⟨Q, hQ⟩ := exists_det_one_add_smul_eq ((p : ℤ_[p]) ^ (k + 1)) B
  have hp : (p : ℤ_[p]) ^ (k + 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)
  have h0 : (p : ℤ_[p]) ^ (k + 1) * (B.trace + (p : ℤ_[p]) ^ (k + 1) * Q) = 0 := by
    linear_combination h - hQ
  exact ⟨-((p : ℤ_[p]) ^ k * Q), by linear_combination (mul_eq_zero.mp h0).resolve_left hp⟩

/-- **Lifting a `p`-th root modulo the next level.** For `p` odd or `j ≥ 1`, every
`y ∈ G_(j+2)` agrees with the `p`-th power of some `x ∈ G_(j+1)` modulo `G_(j+3)`. -/
private theorem exists_pow_inv_mul_mem_congruenceSubgroup {j : ℕ} (hpj : p ≠ 2 ∨ j ≠ 0)
    {y : SpecialLinearGroup n ℤ_[p]} (hy : y ∈ congruenceSubgroup n p (j + 2)) :
    ∃ x ∈ congruenceSubgroup n p (j + 1), (x ^ p)⁻¹ * y ∈ congruenceSubgroup n p (j + 3) := by
  set c : ℤ_[p] := (p : ℤ_[p]) with hc
  obtain ⟨B, hB⟩ := mem_congruenceSubgroup_iff_exists.mp hy
  -- `det (1 + c ^ (j + 2) • B) = 1` forces `c ∣ trace B`.
  obtain ⟨t, ht⟩ : c ∣ B.trace := dvd_trace_of_det_one_add_pow_smul_eq_one (k := j + 1)
    (hB ▸ y.prop : (1 + c ^ (j + 2) • B).det = 1)
  -- Hence `x₀ = 1 + c ^ (j + 1) • B` has determinant `≡ 1 (mod c ^ (j + 2))` and corrects to an
  -- element `x` of `SL_n(ℤ_p)` with `x ≡ x₀ (mod c ^ (j + 2))`.
  set x₀ : Matrix n n ℤ_[p] := 1 + c ^ (j + 1) • B
  have hdet₀ : toZModPow (j + 2) x₀.det = 1 := by
    obtain ⟨Q, hQ⟩ : ∃ Q, x₀.det = 1 + c ^ (j + 1) * (B.trace + c ^ (j + 1) * Q) :=
      exists_det_one_add_smul_eq _ B
    rw [← map_one (toZModPow (j + 2)), toZModPow_eq_iff_dvd_sub, ← hc, hQ, ht]
    exact ⟨-(t + c ^ j * Q), by ring⟩
  set φ : ℤ_[p] →+* ZMod (p ^ (j + 2)) := toZModPow (j + 2)
  obtain ⟨x, hx, -⟩ := SpecialLinearGroup.exists_map_eq_of_map_eq φ
    ⟨x₀.map φ, by rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, hdet₀]⟩ x₀ rfl
  have hdvd : ∀ i k, c ^ (j + 2) ∣ (x : Matrix n n ℤ_[p]) i k - x₀ i k := fun i k ↦
    (toZModPow_eq_iff_dvd_sub _).mp (congr_fun₂ (congrArg Subtype.val hx) i k).symm
  choose D hD using hdvd
  have hxD : (x : Matrix n n ℤ_[p]) = 1 + c ^ (j + 1) • (B + c • Matrix.of D) := by
    rw [smul_add, smul_smul, ← pow_succ, ← add_assoc, ← sub_eq_iff_eq_add']
    ext i k
    simp [← hD, x₀]
  refine ⟨x, mem_congruenceSubgroup_iff_exists.mpr ⟨_, hxD⟩, ?_⟩
  -- `x ^ p ≡ 1 + c ^ (j + 2) • B = y (mod c ^ (j + 3))`.
  obtain ⟨b, hb⟩ := exists_one_add_smul_pow_prime hpj (B + c • Matrix.of D)
  have hy' : (y : Matrix n n ℤ_[p]) = ((x ^ p : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) -
      c ^ (j + 3) • (Matrix.of D + b) := by
    rw [SpecialLinearGroup.coe_pow, hxD, hb, hB]
    module
  refine mem_congruenceSubgroup_iff_exists.mpr
    ⟨-((((x ^ p)⁻¹ : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) * (Matrix.of D + b)), ?_⟩
  rw [SpecialLinearGroup.coe_mul, hy', mul_sub, ← SpecialLinearGroup.coe_mul, inv_mul_cancel,
    SpecialLinearGroup.coe_one, mul_smul_comm]
  module

/-- The commutator of two elements of `G₁` lies in `G₂`. -/
private theorem commutatorElement_mem_congruenceSubgroup_two {x y : SpecialLinearGroup n ℤ_[p]}
    (hx : x ∈ firstCongruenceSubgroup n p) (hy : y ∈ firstCongruenceSubgroup n p) :
    ⁅x, y⁆ ∈ congruenceSubgroup n p 2 := by
  rw [← congruenceSubgroup_one n p] at hx hy
  obtain ⟨A, hA⟩ := mem_congruenceSubgroup_iff_exists.mp hx
  obtain ⟨B, hB⟩ := mem_congruenceSubgroup_iff_exists.mp hy
  have hxy : ((x * y : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) =
      ((y * x : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]) +
        (p : ℤ_[p]) ^ 2 • (A * B - B * A) := by
    simp only [SpecialLinearGroup.coe_mul, hA, hB, pow_one, add_mul, mul_add, one_mul, mul_one,
      smul_mul_smul_comm, ← pow_two, smul_sub]
    abel
  have hcomm : ⁅x, y⁆ = (x * y) * (y * x)⁻¹ := by group
  refine mem_congruenceSubgroup_iff_exists.mpr
    ⟨(A * B - B * A) * (((y * x)⁻¹ : SpecialLinearGroup n ℤ_[p]) : Matrix n n ℤ_[p]), ?_⟩
  rw [hcomm, SpecialLinearGroup.coe_mul, hxy, add_mul, ← SpecialLinearGroup.coe_mul]
  simp

/-! ### The closed power subgroup of `G₁` -/

/-- For `p` odd or `J ≥ 1`, the congruence subgroup `G_(J+2)` lies in the closed power subgroup
`G₁ᵖ`: successive approximation by products of `p`-th powers. -/
private theorem congruenceSubgroup_le_closedPowerSubgroup {J : ℕ} (hpJ : p ≠ 2 ∨ J ≠ 0) :
    (congruenceSubgroup n p (J + 2)).comap (firstCongruenceSubgroup n p).subtype ≤
      closedPowerSubgroup p (firstCongruenceSubgroup n p) := by
  set Γ := firstCongruenceSubgroup n p
  set S : Subgroup Γ := Subgroup.closure (Set.range fun g : Γ ↦ g ^ p)
  -- After `m` steps, `y` agrees with an element of `S` modulo `G_(J+m+2)`.
  have approx : ∀ m, ∀ y : Γ, (y : SpecialLinearGroup n ℤ_[p]) ∈ congruenceSubgroup n p (J + 2) →
      ∃ s ∈ S,
        ((s⁻¹ * y : Γ) : SpecialLinearGroup n ℤ_[p]) ∈ congruenceSubgroup n p (J + m + 2) := by
    intro m y hy
    induction m with
    | zero => exact ⟨1, S.one_mem, by rwa [inv_one, one_mul, add_zero]⟩
    | succ m ih =>
      obtain ⟨s, hs, hsy⟩ := ih
      obtain ⟨x, hx, hxy⟩ := exists_pow_inv_mul_mem_congruenceSubgroup (j := J + m)
        (hpJ.imp_right fun _ ↦ by omega) hsy
      have hxΓ : x ∈ Γ :=
        (congruenceSubgroup_one n p).le (congruenceSubgroup_antitone n p (by omega) hx)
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
  obtain ⟨m, hm⟩ := exists_congruenceSubgroup_subset hW
  obtain ⟨s, hs, hsy⟩ := approx m y hy
  refine ⟨s, ?_, hs⟩
  have := hm (s⁻¹ * y)⁻¹ (by
    rw [Subgroup.coe_inv]
    exact inv_mem (congruenceSubgroup_antitone n p (by omega) hsy))
  simpa using this

/-- For `p` odd, the closed power subgroup `G₁ᵖ` of the first congruence subgroup is the second
congruence subgroup `G₂`, viewed inside `G₁`. -/
theorem closedPowerSubgroup_firstCongruenceSubgroup (hp : p ≠ 2) :
    closedPowerSubgroup p (firstCongruenceSubgroup n p) =
      (congruenceSubgroup n p 2).comap (firstCongruenceSubgroup n p).subtype := by
  refine le_antisymm ((closedPowerSubgroup_le_iff ?_).mpr fun g ↦ ?_)
    (congruenceSubgroup_le_closedPowerSubgroup (J := 0) (Or.inl hp))
  · rw [Subgroup.coe_comap, Subgroup.coe_subtype]
    exact (isClosed_congruenceSubgroup n p 2).preimage continuous_subtypeVal
  · rw [Subgroup.mem_comap, map_pow]
    exact pow_mem_congruenceSubgroup_succ (k := 0) ((congruenceSubgroup_one n p).ge g.property)

/-! ### Uniformity -/

variable (n p)

/-- **The first congruence subgroup is pro-`p`**: every quotient of `G₁` by an open normal
subgroup is a `p`-group. -/
theorem isProP_firstCongruenceSubgroup : IsProP p (firstCongruenceSubgroup n p) := by
  refine isProP_iff.mpr fun U g ↦ ?_
  induction g using QuotientGroup.induction_on with | H z => ?_
  obtain ⟨m, hm⟩ := exists_congruenceSubgroup_subset (U.isOpen.mem_nhds U.one_mem)
  refine ⟨m, ?_⟩
  rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  refine hm _ ?_
  rw [Subgroup.coe_pow]
  exact congruenceSubgroup_antitone n p (Nat.le_succ m)
    (pow_pow_mem_congruenceSubgroup z.property m)

/-- **The first congruence subgroup is topologically finitely generated**: its Frattini subgroup
contains the open congruence subgroup `G₃`. -/
theorem isTopologicallyFinitelyGenerated_firstCongruenceSubgroup :
    IsTopologicallyFinitelyGenerated (firstCongruenceSubgroup n p) := by
  have hopen : IsOpen (((congruenceSubgroup n p 3).comap (firstCongruenceSubgroup n p).subtype :
      Subgroup (firstCongruenceSubgroup n p)) : Set (firstCongruenceSubgroup n p)) := by
    rw [Subgroup.coe_comap, Subgroup.coe_subtype]
    exact (isOpen_congruenceSubgroup n p 3).preimage continuous_subtypeVal
  refine (isProP_firstCongruenceSubgroup n p
    ).isTopologicallyFinitelyGenerated_iff_isOpen_proPFrattini.mpr (Subgroup.isOpen_mono ?_ hopen)
  refine (congruenceSubgroup_le_closedPowerSubgroup (J := 1) (Or.inr one_ne_zero)).trans ?_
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
`G₂`, which is the closed power subgroup `G₁ᵖ`. -/
theorem isPowerful_firstCongruenceSubgroup (hp : p ≠ 2) :
    IsPowerful p (firstCongruenceSubgroup n p) := by
  rw [isPowerful_iff_of_ne_two hp, commutator_def, Subgroup.commutator_le,
    closedPowerSubgroup_firstCongruenceSubgroup hp]
  refine fun x _ y _ ↦ ?_
  rw [Subgroup.mem_comap, map_commutatorElement]
  exact commutatorElement_mem_congruenceSubgroup_two x.property y.property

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

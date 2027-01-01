/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Algebra
public import Mathlib.Algebra.FreeAlgebra
public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Basic
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Algebra.Bilinear
import TauCeti.Algebra.BigOperators.Group.List
import TauCeti.Algebra.Ring.Parity
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.Data.Nat.Choose.Cast
import TauCeti.RingTheory.GradedAlgebra.DirectSum

/-!
# Quantum Serre combinations

Let `D` be a symmetrizable Cartan datum and `q` an element of a field `K`. For a family `x` of
elements of a `K`-algebra and simple roots `i`, `j`, the quantum Serre combination is
`serreSum D q x i j = ∑_{r + s = n} (-1)^r xᵢ^(r) xⱼ xᵢ^(s)`, in `qᵢ`-divided powers, where
`qᵢ = q^(dᵢ)` and `n = D.serreLength i j`, which is `1 - aᵢⱼ` for `i ≠ j` and `0` for `i = j`.
This file proves its formal properties, in any algebra: naturality, scaling,
reversal, homogeneity, and additivity on `q`-commuting families, which is the `q`-binomial
computation behind the coproduct of the quantum Serre relations.

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra.serreSumWithCoefficients`: the Serre polynomial with
  arbitrary power coefficients in a commutative ring.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSum`: the quantum Serre combination.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSumWithCoefficients_mul`: the Serre polynomial
  of products `Lₗ Rₗ`, where the `Rₗ` commute with each other and commute with the
  `Lₗ` up to signs.
* `TauCeti.QuantizedEnvelopingAlgebra.serreElements D q`: the quantum Serre elements
  `serreSum D q (FreeAlgebra.ι K) i j`, `i ≠ j`, of the free algebra.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumFactorial_smul_serreSum`: if `[n]_(qᵢ)! ≠ 0`, then
  `[n]_(qᵢ)!` times the quantum Serre combination has the signed quantum binomials
  `(-1)^r [n choose r]_(qᵢ)` as coefficients.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSum_eq_zero_iff_of_cartan_eq_neg_one`: the quantum Serre
  relation for `aᵢⱼ = -1`, if `[2]_(qᵢ)! ≠ 0`.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSum_add`: additivity on `q`-commuting families.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSumWithCoefficients_mem_graded`, `serreSum_mem_graded`:
  homogeneity.
* `TauCeti.QuantizedEnvelopingAlgebra.qCommString_serreLength`: the twisted commutator string of
  length `D.serreLength i j` (that is, `1 - aᵢⱼ` for `i ≠ j`) is the quantum Serre combination up
  to sign.
* `TauCeti.QuantizedEnvelopingAlgebra.exists_pow_serreLength_mul_eq_of_serreSum_eq_zero`: if the
  quantum Serre combination vanishes and `[n]_(qᵢ)! ≠ 0` for its length `n`, then `xᵢ^n xⱼ` is a
  left multiple of `xᵢ`.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSumWithCoefficients_eq_smul_mulLeft_sub_smul_pow_apply`:
  for `u² = 1`, the Serre polynomial with the coefficients `u^(r(r - 1)/2) / r!` is a multiple of an
  iterated braided commutator. These coefficients are the values at `u` of the Laurent polynomial
  coefficients `1 / [r]!`. They are not `serreCoefficients` at a parameter `qᵢ = u`: there
  `qᵢ - qᵢ⁻¹ = 0`, so the coefficients with `r ≥ 1` are `0`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §1.4.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996, Ch. 4.
* S. Lentner, *A Frobenius homomorphism for Lusztig's quantum groups for arbitrary roots of unity*,
  Commun. Contemp. Math. 18 (2016), 1550040 (arXiv:1406.0865), Section 6, for the braided
  commutators at signs.
-/

public section

open Finset

namespace TauCeti.QuantizedEnvelopingAlgebra

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]

/-- The alternating Serre polynomial with each power of exponent `n` scaled by `c n`.
Taking `c n` to be the reciprocal quantum factorial at the first root's parameter
recovers the divided-power Serre polynomial. -/
def serreSumWithCoefficients {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (D : CartanDatum ι X Y) (c : ℕ → R) (x : ι → A) (i j : ι) : A :=
  ∑ r ∈ range (D.serreLength i j + 1), (-1 : R) ^ r •
    ((c r • x i ^ r) * x j * (c (D.serreLength i j - r) • x i ^ (D.serreLength i j - r)))

/-- The coefficient form of the Serre polynomial as a finite sum. -/
theorem serreSumWithCoefficients_def {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (D : CartanDatum ι X Y) (c : ℕ → R) (x : ι → A) (i j : ι) :
    serreSumWithCoefficients D c x i j =
      ∑ r ∈ range (D.serreLength i j + 1), (-1 : R) ^ r •
        ((c r • x i ^ r) * x j * (c (D.serreLength i j - r) • x i ^ (D.serreLength i j - r))) :=
  (rfl)

/-- An algebra map preserves the Serre polynomial with fixed power coefficients. -/
@[simp]
theorem map_serreSumWithCoefficients {R A B F : Type*} [CommRing R]
    [Semiring A] [Algebra R A] [Semiring B] [Algebra R B] [FunLike F A B] [AlgHomClass F R A B]
    (φ : F) (D : CartanDatum ι X Y) (c : ℕ → R) (x : ι → A) (i j : ι) :
    φ (serreSumWithCoefficients D c x i j) =
      serreSumWithCoefficients D c (fun l => φ (x l)) i j := by
  simp [serreSumWithCoefficients_def]

/-- Extending scalars in the Serre polynomial maps its power coefficients by the algebra map. -/
theorem serreSumWithCoefficients_algebraMap {R A : Type*} [CommRing R] (S : Type*) [CommRing S]
    [Algebra R S] [Semiring A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]
    (D : CartanDatum ι X Y) (c : ℕ → R) (x : ι → A) (i j : ι) :
    serreSumWithCoefficients D c x i j =
      serreSumWithCoefficients D (fun n => algebraMap R S (c n)) x i j := by
  simp only [serreSumWithCoefficients_def, fun (r : R) (a : A) => (algebraMap_smul S r a).symm,
    map_pow, map_neg, map_one]

/-- Scaling the generators by `t` scales the Serre polynomial with any power coefficients by
`tᵢ ^ n * tⱼ`, where `n = D.serreLength i j`. -/
theorem serreSumWithCoefficients_smul {R A : Type*} [CommRing R] [Semiring A] [Algebra R A]
    (D : CartanDatum ι X Y) (c : ℕ → R) (t : ι → R) (x : ι → A) (i j : ι) :
    serreSumWithCoefficients D c (fun l => t l • x l) i j =
      (t i ^ D.serreLength i j * t j) • serreSumWithCoefficients D c x i j := by
  rw [serreSumWithCoefficients_def, serreSumWithCoefficients_def, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 (mem_range.1 hr))
  simp only [smul_pow, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [hm, Nat.add_sub_cancel_left, pow_add]
  ring

/-- Let `u² = b² = 1` and `a * b = u ^ (n - 1)`. Then the products `a ^ r * b ^ (n - r)` are, up to
a factor which does not depend on `r`, the powers of `u` with exponent
`r.choose 2 + (n - r).choose 2`. -/
theorem pow_mul_pow_sub_eq_of_mul_eq_pow {M : Type*} [CommMonoid M] {u a b : M} {n r : ℕ}
    (hr : r ≤ n) (hu : u ^ 2 = 1) (hb : b ^ 2 = 1) (hab : a * b = u ^ (n - 1)) :
    a ^ r * b ^ (n - r) = b ^ n * u ^ n.choose 2 * (u ^ r.choose 2 * u ^ (n - r).choose 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hr
  rw [Nat.add_sub_cancel_left]
  have h1 : a ^ r * b ^ m = b ^ (r + m) * u ^ ((r + m - 1) * r) := by
    have hb' : (b ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hb, one_pow]
    calc a ^ r * b ^ m = a ^ r * b ^ m * (b ^ r) ^ 2 := by rw [hb', mul_one]
      _ = b ^ (r + m) * (a * b) ^ r := by rw [mul_pow, pow_add, pow_two]; ac_rfl
      _ = _ := by rw [hab, ← pow_mul]
  have h2 : (r + m - 1) * r + 2 * m.choose 2 =
      (r + m).choose 2 + (r.choose 2 + m.choose 2) := by
    have h3 := Nat.add_choose_two_add_choose_two m r
    rw [Nat.add_comm m r] at h3
    omega
  have h5 : u ^ ((r + m - 1) * r) = u ^ ((r + m - 1) * r + 2 * m.choose 2) := by
    rw [pow_add, pow_mul u 2, hu, one_pow, mul_one]
  rw [h1, h5, h2, pow_add u, pow_add u, mul_assoc]

/-- Let `Rᵢ` commute with each other and let `Rᵢ Lⱼ = σᵢⱼ Lⱼ Rᵢ`. If `v² = σⱼᵢ² = σᵢᵢ = 1`,
`σᵢⱼ σⱼᵢ = v^(-aᵢⱼ)` and `c(n) = v^(n(n - 1)/2) c₁(n)`, then the Serre polynomial at `i`, `j` with
coefficients `c₁` of the products `Lₗ Rₗ` is a multiple of the one with coefficients `c` of the
`Lₗ`. For `i = j` the exponent `-aᵢᵢ = -2` is read as `0`. -/
theorem serreSumWithCoefficients_mul {k A : Type*} [CommRing k] [Semiring A] [Algebra k A]
    (D : CartanDatum ι X Y) {L R : ι → A} {σ : ι → ι → k} (hRR : ∀ i j, Commute (R i) (R j))
    (hRL : ∀ i j, R i * L j = σ i j • (L j * R i)) {v : k} (hv : v ^ 2 = 1) {b b₁ : ℕ → k}
    (hb : ∀ n, b n = v ^ n.choose 2 * b₁ n) {i j : ι} (hσ1 : σ i i = 1)
    (hσ2 : σ j i ^ 2 = 1) (hσ : σ i j * σ j i = v ^ (-D.cartan i j).toNat) :
    serreSumWithCoefficients D b₁ (fun l => L l * R l) i j =
      (σ j i ^ D.serreLength i j * v ^ (D.serreLength i j).choose 2) •
        (serreSumWithCoefficients D b L i j * (R j * R i ^ D.serreLength i j)) := by
  obtain rfl | hij := eq_or_ne i j
  · simp [serreSumWithCoefficients_def, hb]
  -- The factor of the word `iʳ j iˢ`.
  have hpair (r s : ℕ) : (List.replicate r i ++ j :: List.replicate s i).pairProd σ =
      σ i j ^ r * σ j i ^ s := by
    have h (s : ℕ) : (List.replicate s i).pairProd σ = 1 := by
      induction s with
      | zero => simp
      | succ s ih => simp [List.replicate_succ, ih, hσ1]
    induction r with
    | zero => simp [h]
    | succ r ih => simp [List.replicate_succ, ih, hσ1, pow_succ', mul_assoc]
  rw [serreSumWithCoefficients_def, serreSumWithCoefficients_def, sum_mul, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hr : r ≤ D.serreLength i j := Nat.lt_succ_iff.1 (mem_range.1 hr)
  have h1 := pow_mul_pow_sub_eq_of_mul_eq_pow (a := σ i j) hr hv hσ2 (by
    rw [hσ, D.serreLength_eq_toNat_add_one hij, Nat.add_sub_cancel])
  generalize D.serreLength i j = n at hr h1 ⊢
  have hR : R i ^ r * (R j * R i ^ (n - r)) = R j * R i ^ n := by
    rw [← mul_assoc, ((hRR i j).pow_left r).eq, mul_assoc, pow_mul_pow_sub _ hr]
  have h2 : (L i * R i) ^ r * (L j * R j) * (L i * R i) ^ (n - r) =
      (σ i j ^ r * σ j i ^ (n - r)) • (L i ^ r * L j * L i ^ (n - r) * (R j * R i ^ n)) := by
    have h := (List.replicate r i ++ j :: List.replicate (n - r) i).prod_map_mul_of_mul_eq_smul_mul
      (List.pairwise_of_forall hRL)
    simp only [List.map_append, List.map_cons, List.map_replicate, List.prod_append,
      List.prod_cons, List.prod_replicate, hpair, hR] at h
    rw [mul_assoc, h, mul_assoc (L i ^ r) (L j)]
  simp only [smul_mul_assoc, mul_smul_comm, h2, h1, hb, smul_smul]
  congr 1
  ring

/-- The power coefficients of the quantum Serre relation whose first simple root is `i`. -/
noncomputable abbrev serreCoefficients (D : CartanDatum ι X Y) (q : K) (i : ι) (n : ℕ) : K :=
  (quantumFactorial (q ^ D.symmetrizer i) n)⁻¹

/-- Given `x : ι → A` in a `K`-algebra `A`, the quantum Serre combination
`∑_{r = 0}^{n} (-1)^r xᵢ^(r) xⱼ xᵢ^(n - r)` formed with `qᵢ`-divided powers, where
`n = D.serreLength i j` (equal to `1 - aᵢⱼ` when `i ≠ j`). -/
noncomputable def serreSum {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (x : ι → A) (i j : ι) : A :=
  ∑ r ∈ range (D.serreLength i j + 1), (-1 : K) ^ r •
    (quantumDividedPower (q ^ D.symmetrizer i) (x i) r * x j *
      quantumDividedPower (q ^ D.symmetrizer i) (x i) (D.serreLength i j - r))

theorem serreSum_def {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (x : ι → A) (i j : ι) :
    serreSum D q x i j = ∑ r ∈ range (D.serreLength i j + 1), (-1 : K) ^ r •
      (quantumDividedPower (q ^ D.symmetrizer i) (x i) r * x j *
        quantumDividedPower (q ^ D.symmetrizer i) (x i) (D.serreLength i j - r)) := (rfl)

/-- The field-valued Serre sum uses the reciprocal quantum factorials as power coefficients. -/
theorem serreSum_eq_serreSumWithCoefficients {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (x : ι → A) (i j : ι) :
    serreSum D q x i j = serreSumWithCoefficients D (serreCoefficients D q i) x i j := by
  simp only [serreSum_def, serreSumWithCoefficients_def, quantumDividedPower_def]

/-- The quantum Serre combination `serreSum D q x i j` depends only on `x i` and `x j`. -/
theorem serreSum_congr {A : Type*} [Semiring A] [Algebra K A] (D : CartanDatum ι X Y) (q : K)
    {x y : ι → A} {i j : ι} (hi : x i = y i) (hj : x j = y j) :
    serreSum D q x i j = serreSum D q y i j := by
  simp [serreSum_def, hi, hj]

@[simp] theorem map_serreSum {A B F : Type*} [Semiring A] [Algebra K A] [Semiring B] [Algebra K B]
    [FunLike F A B] [AlgHomClass F K A B] (φ : F)
    (D : CartanDatum ι X Y) (q : K) (x : ι → A) (i j : ι) :
    φ (serreSum D q x i j) = serreSum D q (fun l => φ (x l)) i j := by
  simp only [serreSum_eq_serreSumWithCoefficients, map_serreSumWithCoefficients]

/-- The quantum Serre combination of a family `x` is the image of the free-algebra Serre element
under `FreeAlgebra.lift`. -/
theorem lift_serreSum_ι {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (x : ι → A) (i j : ι) :
    FreeAlgebra.lift K x (serreSum D q (FreeAlgebra.ι K) i j) = serreSum D q x i j := by
  simp [map_serreSum]

/-- A subalgebra containing `xᵢ` and `xⱼ` contains the Serre combination `serreSum D q x i j`. -/
theorem _root_.Subalgebra.serreSum_mem {A : Type*} [Semiring A] [Algebra K A] (S : Subalgebra K A)
    (D : CartanDatum ι X Y) (q : K) {x : ι → A} {i j : ι} (hi : x i ∈ S) (hj : x j ∈ S) :
    serreSum D q x i j ∈ S := by
  rw [serreSum_def]
  exact S.sum_mem fun r _ => S.smul_mem (S.mul_mem (S.mul_mem
    (S.quantumDividedPower_mem hi _ _) hj) (S.quantumDividedPower_mem hi _ _)) _

/-- Scaling the family `x` by `c` scales `serreSum D q x i j` by `cᵢ^n * cⱼ`, where
`n = D.serreLength i j` (equal to `1 - aᵢⱼ` when `i ≠ j`). -/
theorem serreSum_smul {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (c : ι → K) (x : ι → A) (i j : ι) :
    serreSum D q (fun l => c l • x l) i j =
      (c i ^ D.serreLength i j * c j) • serreSum D q x i j := by
  simp only [serreSum_eq_serreSumWithCoefficients, serreSumWithCoefficients_smul]

/-- Let `m = D.serreLength i j`, which is `1 - aᵢⱼ` for `i ≠ j` and `0` for `i = j`. If the quantum
factorial `[m]_(qᵢ)!` is nonzero, then `[m]_(qᵢ)!` times the quantum Serre combination is
`∑_(r ≤ m) (-1)^r [m choose r]_(qᵢ) xᵢ^r xⱼ xᵢ^(m-r)`. -/
theorem quantumFactorial_smul_serreSum {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (x : ι → A) {i j : ι}
    (h : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0) :
    quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) • serreSum D q x i j =
      ∑ r ∈ range (D.serreLength i j + 1),
        ((-1) ^ r * quantumBinomial (q ^ D.symmetrizer i) (D.serreLength i j) r) •
          (x i ^ r * x j * x i ^ (D.serreLength i j - r)) := by
  rw [serreSum_def, smul_sum]
  refine sum_congr rfl fun r hr ↦ ?_
  rw [quantumBinomial_eq_div h (Nat.lt_succ_iff.1 (mem_range.1 hr))]
  simp only [quantumDividedPower_def, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [div_eq_mul_inv, mul_inv]
  ring

private theorem serreSum_add_left_term {A : Type*} [Ring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) {x y : ι → A} {i j : ι} (hij : i ≠ j)
    (hqᵢ : q ^ D.symmetrizer i ≠ 0)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (hyx : y i * x i = (q ^ D.symmetrizer i) ^ 2 • (x i * y i)) {z : A}
    (hyz : y i * z = (q ^ D.symmetrizer i) ^ D.cartan i j • (z * y i))
    {b a₁ b₁ : ℕ} (hbm : b ≤ D.serreLength i j) (ha₁ : a₁ ≤ D.serreLength i j - b)
    (hb₁ : b₁ ≤ b) :
    (-1 : K) ^ (a₁ + b₁) • (((q ^ D.symmetrizer i) ^ (a₁ * b₁) •
      (quantumDividedPower (q ^ D.symmetrizer i) (x i) a₁ *
        quantumDividedPower (q ^ D.symmetrizer i) (y i) b₁)) * z *
      ((q ^ D.symmetrizer i) ^ ((D.serreLength i j - b - a₁) * (b - b₁)) •
        (quantumDividedPower (q ^ D.symmetrizer i) (x i) (D.serreLength i j - b - a₁) *
          quantumDividedPower (q ^ D.symmetrizer i) (y i) (b - b₁)))) =
    ((-1 : K) ^ a₁ * (q ^ D.symmetrizer i) ^ ((D.serreLength i j - b - a₁) * b) *
      ((-1 : K) ^ b₁ * (q ^ D.symmetrizer i) ^ ((b₁ : ℤ) * (1 - (b : ℤ))) *
        quantumBinomial (q ^ D.symmetrizer i) b b₁)) •
      (quantumDividedPower (q ^ D.symmetrizer i) (x i) a₁ * z *
        quantumDividedPower (q ^ D.symmetrizer i) (x i) (D.serreLength i j - b - a₁) *
        quantumDividedPower (q ^ D.symmetrizer i) (y i) b) := by
  set m := D.serreLength i j; set qᵢ := q ^ D.symmetrizer i; set a₂ := m - b - a₁
  have hfac_b : quantumFactorial qᵢ (b₁ + (b - b₁)) ≠ 0 := by
    rw [Nat.add_sub_of_le hb₁]; exact quantumFactorial_ne_zero_of_le hbm hfac
  -- Commute `yᵢ^(b₁)` past `z` and `xᵢ^(a₂)` and combine divided powers of `yᵢ`.
  have hyx_dp : quantumDividedPower qᵢ (y i) b₁ * quantumDividedPower qᵢ (x i) a₂ =
      (qᵢ ^ (2 * a₂)) ^ b₁ •
        (quantumDividedPower qᵢ (x i) a₂ * quantumDividedPower qᵢ (y i) b₁) := by
    have h1 : y i * quantumDividedPower qᵢ (x i) a₂ =
        qᵢ ^ (2 * a₂) • (quantumDividedPower qᵢ (x i) a₂ * y i) := by
      rw [mul_quantumDividedPower_of_mul_eq_smul_mul qᵢ hyx a₂, pow_mul]
    exact quantumDividedPower_mul_of_mul_eq_smul_mul qᵢ h1 b₁
  have hyz_dp := quantumDividedPower_mul_of_mul_eq_smul_mul qᵢ hyz b₁
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [← mul_assoc (quantumDividedPower qᵢ (y i) b₁) z, hyz_dp]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc]
  rw [← mul_assoc (quantumDividedPower qᵢ (y i) b₁), hyx_dp]
  simp only [smul_mul_assoc, mul_smul_comm, mul_assoc,
    quantumDividedPower_mul_quantumDividedPower _ hfac_b, Nat.add_sub_of_le hb₁, smul_smul]
  simp only [← mul_assoc]; congr 1
  have hcart : D.cartan i j = 1 - (m : ℤ) := by have := D.natCast_serreLength hij; omega
  have hm_eq : (m : ℤ) = (a₁ : ℤ) + (a₂ : ℤ) + (b : ℤ) := by omega
  have hb_eq : ((b - b₁ : ℕ) : ℤ) = (b : ℤ) - (b₁ : ℤ) := by omega
  have hq_exp : qᵢ ^ (a₁ * b₁) * qᵢ ^ (a₂ * (b - b₁)) * (qᵢ ^ D.cartan i j) ^ b₁ *
      (qᵢ ^ (2 * a₂)) ^ b₁ = qᵢ ^ (a₂ * b) * qᵢ ^ ((b₁ : ℤ) * (1 - (b : ℤ))) := by
    simp only [← zpow_natCast, ← zpow_mul, ← zpow_add₀ hqᵢ]
    congr 1; push_cast; rw [hcart, hm_eq, hb_eq]; ring
  rw [pow_add (-1 : K)]
  linear_combination (-1 : K) ^ a₁ * (-1 : K) ^ b₁ * quantumBinomial qᵢ b b₁ * hq_exp

private theorem serreSum_add_left {A : Type*} [Ring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) {x y : ι → A} {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (hyx : y i * x i = (q ^ D.symmetrizer i) ^ 2 • (x i * y i)) {z : A}
    (hyz : y i * z = (q ^ D.symmetrizer i) ^ D.cartan i j • (z * y i)) :
    ∑ r ∈ range (D.serreLength i j + 1), (-1 : K) ^ r •
      (quantumDividedPower (q ^ D.symmetrizer i) (x i + y i) r * z *
        quantumDividedPower (q ^ D.symmetrizer i) (x i + y i) (D.serreLength i j - r)) =
    ∑ r ∈ range (D.serreLength i j + 1), (-1 : K) ^ r •
      (quantumDividedPower (q ^ D.symmetrizer i) (x i) r * z *
        quantumDividedPower (q ^ D.symmetrizer i) (x i) (D.serreLength i j - r)) := by
  set m := D.serreLength i j; set qᵢ := q ^ D.symmetrizer i
  have hqᵢ : qᵢ ≠ 0 := ne_zero_of_sub_inv_ne_zero
    (sub_inv_ne_zero_of_quantumFactorial_ne_zero (D.serreLength_ne_zero hij) hfac)
  let F (r a₁ a₂ : ℕ) : A := (-1 : K) ^ r • ((qᵢ ^ (a₁ * (r - a₁)) •
    (quantumDividedPower qᵢ (x i) a₁ * quantumDividedPower qᵢ (y i) (r - a₁))) * z *
    (qᵢ ^ (a₂ * (m - r - a₂)) •
      (quantumDividedPower qᵢ (x i) a₂ * quantumDividedPower qᵢ (y i) (m - r - a₂))))
  have hexp : ∑ r ∈ range (m + 1), (-1 : K) ^ r •
      (quantumDividedPower qᵢ (x i + y i) r * z * quantumDividedPower qᵢ (x i + y i) (m - r)) =
      ∑ b ∈ range (m + 1), ∑ a₁ ∈ range (m - b + 1), ∑ b₁ ∈ range (b + 1),
        F (a₁ + b₁) a₁ (m - b - a₁) := by
    calc _ = ∑ r ∈ range (m + 1), ∑ a₁ ∈ range (r + 1), ∑ a₂ ∈ range (m - r + 1), F r a₁ a₂ :=
          sum_congr rfl fun r hr => by
            have hrm : r ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hr)
            rw [quantumDividedPower_add hyx (quantumFactorial_ne_zero_of_le hrm hfac),
              quantumDividedPower_add hyx (quantumFactorial_ne_zero_of_le (Nat.sub_le m r) hfac),
              sum_mul, sum_mul, smul_sum]
            exact sum_congr rfl fun _ _ => by rw [mul_sum, smul_sum]
      _ = _ := by
        simp only [sum_sigma']
        refine Finset.sum_nbij' (fun ⟨r, a₁, a₂⟩ => ⟨(r - a₁) + (m - r - a₂), a₁, r - a₁⟩)
          (fun ⟨b, a₁, b₁⟩ => ⟨a₁ + b₁, a₁, m - b - a₁⟩) ?_ ?_ ?_ ?_ ?_ <;>
          rintro ⟨_, _, _⟩ h <;> simp only [mem_sigma, mem_range] at h ⊢
        · omega
        · omega
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq <| Sigma.ext rfl (by dsimp; congr 1; omega))
        · exact Sigma.ext (by dsimp; omega) (heq_of_eq <| Sigma.ext rfl (by dsimp; congr 1; omega))
        · congr 1 <;> omega
  rw [hexp]
  refine (sum_eq_single 0 ?_ (by simp)).trans (by simp [F])
  intro b hb hb₀
  have hbm : b ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hb)
  refine sum_eq_zero fun a₁ ha₁ => ?_
  have ha₁m : a₁ ≤ m - b := Nat.lt_succ_iff.mp (mem_range.mp ha₁)
  have hsum : ∑ b₁ ∈ range (b + 1), F (a₁ + b₁) a₁ (m - b - a₁) =
      ∑ b₁ ∈ range (b + 1), ((-1 : K) ^ a₁ * qᵢ ^ ((m - b - a₁) * b) *
        ((-1 : K) ^ b₁ * qᵢ ^ ((b₁ : ℤ) * (1 - (b : ℤ))) * quantumBinomial qᵢ b b₁)) •
        (quantumDividedPower qᵢ (x i) a₁ * z *
          quantumDividedPower qᵢ (x i) (m - b - a₁) * quantumDividedPower qᵢ (y i) b) :=
    sum_congr rfl fun b₁ hb₁ => by
      have hb₁b : b₁ ≤ b := Nat.lt_succ_iff.mp (mem_range.mp hb₁)
      have hsub : m - (a₁ + b₁) - (m - b - a₁) = b - b₁ := by omega
      simpa only [F, Nat.add_sub_cancel_left, hsub] using
        serreSum_add_left_term D q hij hqᵢ hfac hyx hyz hbm ha₁m hb₁b
  rw [hsum, ← sum_smul, ← mul_sum,
    sum_neg_one_pow_mul_zpow_one_sub_mul_quantumBinomial hqᵢ hb₀, mul_zero, zero_smul]

/-- Evaluating `MulOpposite.unop` on the opposite-algebra quantum Serre combination reverses the
sum and multiplies by the sign factor `(-1)^(D.serreLength i j)` (equal to `(-1)^(1 - aᵢⱼ)` for
`i ≠ j`). -/
theorem unop_serreSum {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (u : ι → A) (i j : ι) :
    MulOpposite.unop (serreSum D q (fun l => MulOpposite.op (u l)) i j) =
      (-1 : K) ^ D.serreLength i j • serreSum D q u i j :=
  unop_sum_neg_one_pow_smul_quantumDividedPower_mul_mul _ _ (u i) (u j)

/-- Quantum Serre combinations are additive on families with the indicated Cartan
cross-commutation scalars, provided the Serre-length quantum factorial is nonzero. -/
theorem serreSum_add {A : Type*} [Ring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) {x y : ι → A} {i j : ι} (hij : i ≠ j)
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (hyx : y i * x i = (q ^ D.symmetrizer i) ^ 2 • (x i * y i))
    (hyxj : y i * x j = (q ^ D.symmetrizer i) ^ D.cartan i j • (x j * y i))
    (hyjx : y j * x i = (q ^ D.symmetrizer i) ^ D.cartan i j • (x i * y j)) :
    serreSum D q (fun l => x l + y l) i j = serreSum D q x i j + serreSum D q y i j := by
  have hleft := serreSum_add_left D q hij hfac hyx (z := x j) hyxj
  -- Deduce the `yⱼ` summand by applying `serreSum_add_left` in `Aᵐᵒᵖ`.
  have hop_yx : MulOpposite.op (x i) * MulOpposite.op (y i) =
      (q ^ D.symmetrizer i) ^ 2 • (MulOpposite.op (y i) * MulOpposite.op (x i)) := by
    simpa only [← MulOpposite.op_mul, MulOpposite.op_smul] using congrArg MulOpposite.op hyx
  have hop_yz : MulOpposite.op (x i) * MulOpposite.op (y j) =
      (q ^ D.symmetrizer i) ^ D.cartan i j • (MulOpposite.op (y j) * MulOpposite.op (x i)) := by
    simpa only [← MulOpposite.op_mul, MulOpposite.op_smul] using congrArg MulOpposite.op hyjx
  have hop_right := congrArg MulOpposite.unop <| serreSum_add_left D q
    (x := fun l => MulOpposite.op (y l)) (y := fun l => MulOpposite.op (x l))
    hij hfac hop_yx hop_yz
  simp only [← MulOpposite.op_add, add_comm (y i) (x i),
    unop_sum_neg_one_pow_smul_quantumDividedPower_mul_mul] at hop_right
  have hright := (smul_right_injective A (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))) hop_right
  simp only [serreSum_def]
  simp_rw [mul_add, add_mul, smul_add, sum_add_distrib]
  rw [hleft, hright]

/-- For `aᵢⱼ = 0`, the quantum Serre combination is the reversed commutator scaled by
`[1]ᵢ⁻¹`. This formula holds for every parameter, including those for which `[1]ᵢ = 0`. -/
theorem serreSum_of_cartan_eq_zero {A : Type*} [Ring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) {x : ι → A} {i j : ι}
    (hcartan : D.cartan i j = 0) :
    serreSum D q x i j =
      (quantumInteger (q ^ D.symmetrizer i) 1)⁻¹ • (x j * x i - x i * x j) := by
  rw [serreSum_def, D.serreLength_of_cartan_eq_zero hcartan, sum_range_succ, sum_range_one]
  simp only [pow_zero, pow_one, one_smul, neg_one_smul, Nat.sub_zero, Nat.sub_self,
    quantumDividedPower_def, quantumFactorial_zero, quantumFactorial_one, inv_one, one_mul,
    mul_one, smul_mul_assoc, mul_smul_comm, smul_add, smul_neg, sub_eq_add_neg]

/-- If `aᵢⱼ = -1` and `[2]_(qᵢ)! ≠ 0`, then the quantum Serre relation for `xᵢ` and `xⱼ` is
`xᵢ² xⱼ - (qᵢ + qᵢ⁻¹) xᵢ xⱼ xᵢ + xⱼ xᵢ² = 0`. -/
theorem serreSum_eq_zero_iff_of_cartan_eq_neg_one {A : Type*} [Ring A]
    [Algebra K A] {D : CartanDatum ι X Y} {q : K} {x : ι → A} {i j : ι}
    (hij : D.cartan i j = -1) (hfac : quantumFactorial (q ^ D.symmetrizer i) 2 ≠ 0) :
    serreSum D q x i j = 0 ↔
      x i ^ 2 * x j - (q ^ D.symmetrizer i + (q ^ D.symmetrizer i)⁻¹) • (x i * x j * x i) +
        x j * x i ^ 2 = 0 := by
  have hu := sub_inv_ne_zero_of_quantumFactorial_ne_zero two_ne_zero hfac
  have hl : D.serreLength i j = 2 := by rw [D.serreLength_def, hij]; rfl
  have h := quantumFactorial_smul_serreSum D q x (i := i) (j := j) (by rwa [hl])
  replace h : quantumFactorial (q ^ D.symmetrizer i) 2 • serreSum D q x i j =
      x i ^ 2 * x j - (q ^ D.symmetrizer i + (q ^ D.symmetrizer i)⁻¹) • (x i * x j * x i) +
        x j * x i ^ 2 := by
    rw [hl, sum_range_succ, sum_range_succ, sum_range_one] at h
    simp only [quantumBinomial_zero_right, quantumBinomial_one_right hu, quantumBinomial_self,
      Nat.cast_ofNat, quantumInteger_two hu, pow_zero, pow_one, neg_one_sq, one_mul, mul_one,
      one_smul, neg_one_mul, neg_smul, Nat.sub_zero, Nat.sub_self, Nat.reduceSub] at h
    rw [h]
    abel
  rw [← h, smul_eq_zero_iff_right hfac]

/-- The Serre elements in the free algebra with prescribed power coefficients. -/
def serreElementsWithCoefficients {R : Type*} [CommRing R]
    (D : CartanDatum ι X Y) (c : ι → ℕ → R) : Set (FreeAlgebra R ι) :=
  {x | ∃ i j, i ≠ j ∧ serreSumWithCoefficients D (c i) (FreeAlgebra.ι R) i j = x}

/-- Membership in the defining Serre family with prescribed power coefficients. -/
theorem mem_serreElementsWithCoefficients {R : Type*} [CommRing R]
    {D : CartanDatum ι X Y} {c : ι → ℕ → R} {x : FreeAlgebra R ι} :
    x ∈ serreElementsWithCoefficients D c ↔
      ∃ i j, i ≠ j ∧ serreSumWithCoefficients D (c i) (FreeAlgebra.ι R) i j = x := (Iff.rfl)

/-- The quantum Serre elements in the free algebra on the simple roots. -/
noncomputable abbrev serreElements (D : CartanDatum ι X Y) (q : K) : Set (FreeAlgebra K ι) :=
  serreElementsWithCoefficients D (serreCoefficients D q)

/-- An element is in the Serre family precisely when it is a Serre sum for distinct roots. -/
theorem mem_serreElements {D : CartanDatum ι X Y} {q : K} {x : FreeAlgebra K ι} :
    x ∈ serreElements D q ↔ ∃ i j, i ≠ j ∧ serreSum D q (FreeAlgebra.ι K) i j = x := by
  simp only [mem_serreElementsWithCoefficients, serreSum_eq_serreSumWithCoefficients]

/-- The Serre sum for distinct simple roots belongs to the defining Serre family. -/
theorem serreSum_mem_serreElements (D : CartanDatum ι X Y) (q : K) {i j : ι} (hij : i ≠ j) :
    serreSum D q (FreeAlgebra.ι K) i j ∈ serreElements D q :=
  mem_serreElements.2 ⟨i, j, hij, rfl⟩

/-- The `q`-commutator string of length `serreLength i j` is `(-1)^(serreLength i j)` times the
quantum Serre combination. For `i ≠ j` the length is `1 - aᵢⱼ`, at which the twist exponent
`aᵢⱼ + r - 1` vanishes and the sum is the Serre sum reversed; for `i = j` the length is `0` and both
sides are `xᵢ`. -/
theorem qCommString_serreLength {A : Type*} [Ring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (x : ι → A) (i j : ι) :
    qCommString (q ^ D.symmetrizer i) (D.cartan i j) (x i) (x j) (D.serreLength i j) =
      (-1 : K) ^ D.serreLength i j • serreSum D q x i j := by
  rcases eq_or_ne i j with rfl | hij
  · simp [serreSum_def]
  have hsl := D.natCast_serreLength hij
  rw [qCommString_def, serreSum_def, smul_sum, ← sum_range_reflect]
  refine sum_congr rfl fun t ht => ?_
  have ht : t ≤ D.serreLength i j := Nat.lt_succ_iff.mp (mem_range.mp ht)
  -- For `i ≠ j` the length is `1 - aᵢⱼ`, so the twist exponent vanishes.
  have htwist : D.cartan i j + (D.serreLength i j : ℤ) - 1 = 0 := by omega
  rw [Nat.add_sub_cancel, Nat.sub_sub_self ht, smul_smul, htwist, mul_zero, zpow_zero, mul_one]
  congr 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  rw [hd, Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : K) ^ t), mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  simp

/-- Let `n = D.serreLength i j`. If the quantum Serre combination of `xᵢ` and `xⱼ` vanishes and
`[n]_(qᵢ)! ≠ 0`, then `xᵢ^n xⱼ` is a left multiple of `xᵢ`: every other term of the combination ends
in a positive power of `xᵢ`. -/
theorem exists_pow_serreLength_mul_eq_of_serreSum_eq_zero {A : Type*} [Semiring A]
    [Algebra K A] {D : CartanDatum ι X Y} {q : K} {x : ι → A} {i j : ι}
    (hfac : quantumFactorial (q ^ D.symmetrizer i) (D.serreLength i j) ≠ 0)
    (h : serreSum D q x i j = 0) : ∃ y, x i ^ D.serreLength i j * x j = y * x i := by
  -- The proof subtracts the terms with `r < n`; an algebra over a field has negatives.
  let : Ring A := Algebra.semiringToRing K
  rw [serreSum_def, sum_range_succ] at h
  set n := D.serreLength i j
  set p := q ^ D.symmetrizer i
  -- The terms with `r < n`, with one factor `xᵢ` on the right taken out.
  let S : A := ∑ r ∈ range n, (-1 : K) ^ r •
    (quantumDividedPower p (x i) r * x j * ((quantumFactorial p (n - r))⁻¹ • x i ^ (n - r - 1)))
  have hS : ∑ r ∈ range n, (-1 : K) ^ r •
      (quantumDividedPower p (x i) r * x j * quantumDividedPower p (x i) (n - r)) = S * x i := by
    rw [sum_mul]
    refine sum_congr rfl fun r hr => ?_
    have hr : n - r - 1 + 1 = n - r := Nat.sub_add_cancel (Nat.sub_pos_of_lt (mem_range.mp hr))
    rw [smul_mul_assoc, mul_assoc _ _ (x i), smul_mul_assoc, ← pow_succ, hr,
      ← quantumDividedPower_def]
  -- The term with `r = n` is a multiple of `xᵢ^n xⱼ`.
  have htop : (-1 : K) ^ n • (quantumDividedPower p (x i) n * x j *
      quantumDividedPower p (x i) (n - n)) =
        ((-1 : K) ^ n * (quantumFactorial p n)⁻¹) • (x i ^ n * x j) := by
    rw [Nat.sub_self, quantumDividedPower_zero, mul_one, quantumDividedPower_def, smul_mul_assoc,
      smul_smul]
  rw [hS, htop] at h
  have hc : (-1 : K) ^ n * (quantumFactorial p n)⁻¹ ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (inv_ne_zero hfac)
  refine ⟨((-1 : K) ^ n * (quantumFactorial p n)⁻¹)⁻¹ • -S, ?_⟩
  rw [smul_mul_assoc, neg_mul, ← eq_neg_of_add_eq_zero_right h, inv_smul_smul₀ hc]

/-! ### Coefficients at signs -/

private theorem neg_pow_pow_sub_eq {R : Type*} [CommRing R] {u : R} {n r : ℕ} (hr : r ≤ n)
    (hu : u ^ 2 = 1) : (-u ^ (n - 1)) ^ (n - r) =
      (-1) ^ n * u ^ n.choose 2 * ((-1) ^ r * (u ^ r.choose 2 * u ^ (n - r).choose 2)) := by
  have hb : (-u ^ (n - 1)) ^ 2 = 1 := by rw [neg_sq, ← pow_mul, mul_comm, pow_mul, hu, one_pow]
  have hn : (u ^ (n - 1)) ^ n = 1 := by
    obtain ⟨t, ht⟩ := Nat.even_mul_pred_self n
    rw [← pow_mul, mul_comm, ht, ← two_mul, pow_mul, hu, one_pow]
  have h := pow_mul_pow_sub_eq_of_mul_eq_pow (a := -1) hr hu hb (neg_one_mul _ |>.trans (neg_neg _))
  rw [neg_pow (u ^ (n - 1)) n, hn, mul_one] at h
  have hs := neg_one_pow_mul_neg_one_pow (α := R) r
  linear_combination (-1) ^ r * h - (-u ^ (n - 1)) ^ (n - r) * hs

/-- **The iterated braided commutator.** If `u² = 1`, the value at `z` of the `n`-th power of the
braided commutator `y ↦ x y - u^(n - 1) y x` is, up to the factor `(-1)^n u^(n(n - 1)/2)`, the sum
of `(-1)^r u^(r(r - 1)/2 + s(s - 1)/2) (n.choose r) x^r z x^s` over `r + s = n`. -/
theorem mulLeft_sub_pow_smul_mulRight_pow_apply {R A : Type*} [CommRing R] [Ring A] [Algebra R A]
    {u : R} (hu : u ^ 2 = 1) (x z : A) (n : ℕ) :
    ((LinearMap.mulLeft R x - u ^ (n - 1) • LinearMap.mulRight R x) ^ n) z =
      ((-1) ^ n * u ^ n.choose 2) • ∑ r ∈ range (n + 1),
        ((-1) ^ r * (u ^ r.choose 2 * u ^ (n - r).choose 2) * n.choose r) •
          (x ^ r * z * x ^ (n - r)) := by
  rw [LinearMap.mulLeft_sub_smul_mulRight_pow_apply, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  rw [neg_pow_pow_sub_eq (Nat.lt_succ_iff.1 (mem_range.1 hr)) hu, smul_smul]
  congr 1
  ring

/-- **The Serre polynomial at a sign as a braided commutator.** Let `u² = 1` in a field of
characteristic zero and `n = D.serreLength i j`, which is `1 - aᵢⱼ` for `i ≠ j` and `0` for `i = j`.
The Serre polynomial with the coefficients `u^(r(r - 1)/2) / r!` is a nonzero multiple of the value
at `xⱼ` of the `n`-th power of the braided commutator `y ↦ xᵢ y - u^(n - 1) y xᵢ`. -/
theorem serreSumWithCoefficients_eq_smul_mulLeft_sub_smul_pow_apply [CharZero K] {A : Type*}
    [Ring A] [Algebra K A] (D : CartanDatum ι X Y) {u : K} (hu : u ^ 2 = 1) (x : ι → A) (i j : ι) :
    serreSumWithCoefficients D (fun n => u ^ n.choose 2 * (n.factorial : K)⁻¹) x i j =
      ((-1) ^ D.serreLength i j * u ^ (D.serreLength i j).choose 2 *
          ((D.serreLength i j).factorial : K)⁻¹) •
        ((LinearMap.mulLeft K (x i) - u ^ (D.serreLength i j - 1) • LinearMap.mulRight K (x i)) ^
          D.serreLength i j) (x j) := by
  rw [serreSumWithCoefficients_def, mulLeft_sub_pow_smul_mulRight_pow_apply hu, smul_smul, smul_sum]
  generalize D.serreLength i j = n
  refine sum_congr rfl fun r hr => ?_
  have h1 := Nat.inv_factorial_mul_choose (K := K) n r (n - r)
    (Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 hr)))
  have h2 : u ^ n.choose 2 * u ^ n.choose 2 = 1 := by rw [← mul_pow, ← pow_two, hu, one_pow]
  have h3 := neg_one_pow_mul_neg_one_pow (α := K) n
  simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  linear_combination
    (-1) ^ r * u ^ r.choose 2 * u ^ (n - r).choose 2 * (-h1 -
      (n.factorial : K)⁻¹ * n.choose r * ((-1) ^ n * (-1) ^ n * h2 + h3))

/-! ### Homogeneity -/

/-- The Serre polynomial with arbitrary power coefficients is homogeneous when its two
inputs are homogeneous. -/
theorem serreSumWithCoefficients_mem_graded {R A Γ S : Type*} [CommRing R] [Semiring A]
    [Algebra R A] [AddCommMonoid Γ] [SetLike S A] [AddSubmonoidClass S A] [SMulMemClass S R A]
    {𝒜 : Γ → S} [SetLike.GradedMonoid 𝒜] (D : CartanDatum ι X Y) (c : ℕ → R)
    {x : ι → A} {i j : ι} {cx cy : Γ} (hxi : x i ∈ 𝒜 cx) (hxj : x j ∈ 𝒜 cy) :
    serreSumWithCoefficients D c x i j ∈ 𝒜 (D.serreLength i j • cx + cy) := by
  rw [serreSumWithCoefficients_def]
  refine sum_mem fun r hr => SMulMemClass.smul_mem _ ?_
  have hrm : r ≤ D.serreLength i j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hdeg : r • cx + cy + (D.serreLength i j - r) • cx = D.serreLength i j • cx + cy := by
    rw [add_right_comm, ← add_nsmul, Nat.add_sub_of_le hrm]
  exact hdeg ▸ SetLike.mul_mem_graded
    (SetLike.mul_mem_graded (SMulMemClass.smul_mem _ (SetLike.pow_mem_graded r hxi)) hxj)
    (SMulMemClass.smul_mem _ (SetLike.pow_mem_graded _ hxi))

/-- The quantum Serre combination of homogeneous elements of degrees `cx` and `cy` is homogeneous
of degree `D.serreLength i j • cx + cy`. -/
theorem serreSum_mem_graded {A Γ S : Type*} [Semiring A] [Algebra K A] [AddCommMonoid Γ]
    [SetLike S A] [AddSubmonoidClass S A] [SMulMemClass S K A] {𝒜 : Γ → S}
    [SetLike.GradedMonoid 𝒜] (D : CartanDatum ι X Y) (q : K) {x : ι → A} {i j : ι} {cx cy : Γ}
    (hxi : x i ∈ 𝒜 cx) (hxj : x j ∈ 𝒜 cy) :
    serreSum D q x i j ∈ 𝒜 (D.serreLength i j • cx + cy) := by
  rw [serreSum_eq_serreSumWithCoefficients]
  exact serreSumWithCoefficients_mem_graded D _ hxi hxj

/-- The Serre polynomial in homogeneous direct-sum injections is the injection of the
underlying polynomial into its multidegree. -/
theorem serreSumWithCoefficients_of {R A Γ : Type*} [CommRing R] [Semiring A] [Algebra R A]
    [AddCommMonoid Γ] [DecidableEq Γ] {𝒜 : Γ → Submodule R A} [SetLike.GradedMonoid 𝒜]
    (D : CartanDatum ι X Y) (a : ℕ → R) (i j : ι) {c : ι → Γ} (x : ∀ l, 𝒜 (c l)) :
    serreSumWithCoefficients D a (fun l => DirectSum.of (fun c' => 𝒜 c') (c l) (x l)) i j =
      DirectSum.of (fun c' => 𝒜 c') (D.serreLength i j • c i + c j)
        ⟨serreSumWithCoefficients D a (fun l => (x l : A)) i j,
          serreSumWithCoefficients_mem_graded D a (x i).property (x j).property⟩ :=
  DirectSum.eq_of_mem_summand_of_coeAlgHom_eq 𝒜
    (serreSumWithCoefficients_mem_graded (𝒜 := DirectSum.summand R fun c' => 𝒜 c') D a
      (DirectSum.of_mem_summand (R := R) _ _) (DirectSum.of_mem_summand (R := R) _ _))
    (by simp only [map_serreSumWithCoefficients, DirectSum.coeAlgHom_of])

end TauCeti.QuantizedEnvelopingAlgebra

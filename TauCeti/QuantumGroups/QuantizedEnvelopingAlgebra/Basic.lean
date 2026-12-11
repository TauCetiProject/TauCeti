/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Cartan.Datum.Hom
public import TauCeti.QuantumGroups.QuantizedEnvelopingAlgebra.Presentation
public import TauCeti.QuantumGroups.QuantumInteger.CommutatorString

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The Drinfeld–Jimbo quantized enveloping algebra of a Cartan datum

Given a symmetrizable Cartan datum `D : CartanDatum ι X Y` (`TauCeti.CartanDatum`) and `q` in a
field `K`, this file defines `TauCeti.QuantizedEnvelopingAlgebra D q` by generators `Eᵢ`, `Fᵢ`
(`i : ι`) and `K_y` (`y : Y`) subject to:
* `K_0 = 1` and `K_y K_z = K_(y + z)`;
* `K_y Eᵢ K_(-y) = q^⟨αᵢ, y⟩ Eᵢ` and `K_y Fᵢ K_(-y) = q^(-⟨αᵢ, y⟩) Fᵢ`;
* `Eᵢ Fⱼ - Fⱼ Eᵢ = δᵢⱼ (Kᵢ - Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)` with `qᵢ = q^(dᵢ)` and `Kᵢ = K_(dᵢ hᵢ)`;
* for `i ≠ j`, `∑_{r + s = 1 - aᵢⱼ} (-1)^r Eᵢ^(r) Eⱼ Eᵢ^(s) = 0` and similarly for `F`, in
  `qᵢ`-divided powers.

Including `K_y` for every `y ∈ Y` retains central directions (`⟨αᵢ, c⟩ = 0` for all `i`) and
intermediate lattices, without finiteness, decidability, or freeness assumptions on `ι`, `X`, `Y`.
The quotient is defined for every `q : K` (forcing `Eᵢ = Fᵢ = 0` at `q = 0`).

## Main definitions and results

* `TauCeti.QuantizedEnvelopingAlgebra`: the Serre presentation, on the generator
  alphabet `TauCeti.QuantizedEnvelopingAlgebra.Generator`.
* `TauCeti.QuantizedEnvelopingAlgebra.e`, `f`, `k`, `simpleK`, `simpleKInv`, `normalizedE`,
  `normalizedF`, `kUnitsHom`: generators, normalized root operators, and toral units.
* `TauCeti.QuantizedEnvelopingAlgebra.quantumDividedPower_e_succ_mul_f_sub`: the rank-one
  commutator `[Eᵢ^(m+1), Fᵢ] = Eᵢ^(m) (qᵢ^m Kᵢ - qᵢ^(-m) Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`.
* `TauCeti.QuantizedEnvelopingAlgebra.serreSum`, `serreSum_add`: quantum Serre combinations and
  additivity on `q`-commuting families.
* `TauCeti.QuantizedEnvelopingAlgebra.GeneratorTuple`, `lift`, `liftEquiv`, `hom_ext`, `induction`:
  universal property and generator induction; `GeneratorTuple` extends the tuples of the algebra
  without Serre relations by the two Serre relations.
* `TauCeti.QuantizedEnvelopingAlgebra.ofWithoutSerre`: the quotient map from the algebra without
  Serre relations, `TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre`, through which the torus and
  mixed relations and the toral commutation rules are transported.
* `TauCeti.QuantizedEnvelopingAlgebra.rescale`, `chevalleyInvolution`, `map`: diagonal rescaling,
  Chevalley involution, and functoriality along `CartanDatum.Hom`.

## References

* G. Lusztig, *Introduction to Quantum Groups*, Progress in Mathematics 110, Birkhäuser, 1993, §3.1.
* J. C. Jantzen, *Lectures on Quantum Groups*, Graduate Studies in Mathematics 6, AMS, 1996, Ch. 4.
* S. Lentner, *Quantum groups and Nichols algebras acting on conformal field theories*, Adv. Math.
  268 (2015), 247--316, Definition 3.2.
-/

public section

open Finset

namespace TauCeti

namespace QuantizedEnvelopingAlgebra

section SerreSum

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
  have hs (r : R) (a : A) : r • a = (algebraMap R S r) • a := by
    rw [Algebra.algebraMap_eq_smul_one, smul_assoc, one_smul]
  simp only [serreSumWithCoefficients_def, hs, map_pow, map_neg, map_one]

/-- The power coefficients of the quantum Serre relation whose first simple root is `i`. -/
noncomputable abbrev serreCoefficients (D : CartanDatum ι X Y) (q : K) (i : ι) (n : ℕ) : K :=
  (quantumFactorial (q ^ D.symmetrizer i) n)⁻¹

/-- Given `x : ι → A` in a `K`-algebra `A`, the quantum Serre combination
`∑_{r = 0}^{1 - aᵢⱼ} (-1)^r xᵢ^(r) xⱼ xᵢ^(1 - aᵢⱼ - r)` formed with `qᵢ`-divided powers. -/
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

/-- Scaling the family `x` by `c` scales `serreSum D q x i j` by `cᵢ^(1 - aᵢⱼ) * cⱼ`. -/
theorem serreSum_smul {A : Type*} [Semiring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) (c : ι → K) (x : ι → A) (i j : ι) :
    serreSum D q (fun l => c l • x l) i j =
      (c i ^ D.serreLength i j * c j) • serreSum D q x i j := by
  rw [serreSum_def, serreSum_def, smul_sum]
  refine sum_congr rfl fun r hr => ?_
  have hrm : r ≤ D.serreLength i j := Nat.lt_succ_iff.mp (mem_range.mp hr)
  simp only [quantumDividedPower_smul, smul_mul_assoc, mul_smul_comm, smul_smul]
  congr 1
  rw [mul_comm (c j), ← mul_assoc (c i ^ _), ← pow_add, Nat.sub_add_cancel hrm]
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

/-- When `aᵢⱼ = 0` and `qᵢ - qᵢ⁻¹ ≠ 0`, vanishing of the quantum Serre combination
`serreSum D q x i j` implies that `x i` and `x j` commute. -/
theorem commute_of_serreSum_eq_zero {A : Type*} [Ring A] [Algebra K A]
    (D : CartanDatum ι X Y) (q : K) {x : ι → A} {i j : ι} (hcartan : D.cartan i j = 0)
    (hq : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) (h : serreSum D q x i j = 0) :
    Commute (x i) (x j) := by
  rw [serreSum_of_cartan_eq_zero D q hcartan, quantumInteger_one hq, inv_one, one_smul] at h
  exact (sub_eq_zero.mp h).symm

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
  rw [Nat.add_sub_cancel, Nat.sub_sub_self ht, smul_smul,
    show (D.cartan i j + (D.serreLength i j : ℤ) - 1) = 0 by omega, mul_zero, zpow_zero, mul_one]
  congr 1
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le ht
  rw [hd, Nat.add_sub_cancel_left, pow_add, mul_comm ((-1 : K) ^ t), mul_assoc, ← pow_add,
    ← two_mul, pow_mul]
  simp

end SerreSum

end QuantizedEnvelopingAlgebra

/-- The Drinfeld–Jimbo quantized enveloping algebra `U_q(D)` associated to a symmetrizable Cartan
datum `D : CartanDatum ι X Y` and parameter `q : K`, defined as `RingQuot` of the free algebra by
`PresentationRelation D q (serreElements D q)`. -/
def QuantizedEnvelopingAlgebra {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
    (D : CartanDatum ι X Y) (q : K) : Type _ :=
  RingQuot (QuantizedEnvelopingAlgebra.PresentationRelation D q
    (QuantizedEnvelopingAlgebra.serreElements D q))

namespace QuantizedEnvelopingAlgebra

section Presentation

variable {ι X Y K : Type*} [AddCommGroup X] [AddCommGroup Y] [Field K]
  (D : CartanDatum ι X Y) (q : K)

noncomputable instance : Ring (QuantizedEnvelopingAlgebra D q) :=
  inferInstanceAs (Ring (RingQuot (PresentationRelation D q (serreElements D q))))
/-- `QuantizedEnvelopingAlgebra D q` is an algebra over every commutative semiring `R` acting on
`K`, for instance over `ℤ[v, v⁻¹]` when `K` is a field of fractions of it; for `R = K` this is the
`K`-algebra structure of the quotient. -/
noncomputable instance {R : Type*} [CommSemiring R] [Algebra R K] :
    Algebra R (QuantizedEnvelopingAlgebra D q) :=
  inferInstanceAs (Algebra R (RingQuot (PresentationRelation D q (serreElements D q))))
instance {R : Type*} [CommSemiring R] [Algebra R K] :
    IsScalarTower R K (QuantizedEnvelopingAlgebra D q) :=
  inferInstanceAs (IsScalarTower R K (RingQuot (PresentationRelation D q (serreElements D q))))
noncomputable instance : Inhabited (QuantizedEnvelopingAlgebra D q) := ⟨0⟩

/-- The quotient algebra map from the free algebra onto `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def mkAlgHom : FreeAlgebra K (Generator ι Y) →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  RingQuot.mkAlgHom K (PresentationRelation D q (serreElements D q))
theorem mkAlgHom_surjective : Function.Surjective (mkAlgHom D q) :=
  RingQuot.mkAlgHom_surjective K (PresentationRelation D q (serreElements D q))

/-- The image in `QuantizedEnvelopingAlgebra D q` of a generator in `Generator ι Y`. -/
noncomputable def generator (g : Generator ι Y) : QuantizedEnvelopingAlgebra D q :=
  mkAlgHom D q (FreeAlgebra.ι K g)
@[simp] theorem mkAlgHom_ι (g : Generator ι Y) :
    mkAlgHom D q (FreeAlgebra.ι K g) = generator D q g := (rfl)

/-- The raising generator `Eᵢ` of `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def e (i : ι) : QuantizedEnvelopingAlgebra D q := generator D q (.e i)
/-- The lowering generator `Fᵢ` of `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def f (i : ι) : QuantizedEnvelopingAlgebra D q := generator D q (.f i)
/-- The toral generator `K_y` (`y ∈ Y`) of `QuantizedEnvelopingAlgebra D q`. -/
noncomputable def k (y : Y) : QuantizedEnvelopingAlgebra D q := generator D q (.k y)
/-- The simple toral generator `Kᵢ = K_(dᵢ hᵢ)`. -/
noncomputable def simpleK (i : ι) : QuantizedEnvelopingAlgebra D q := k D q (D.simpleTorus i)
/-- The inverse simple toral generator `Kᵢ⁻¹ = K_(-dᵢ hᵢ)`. -/
noncomputable def simpleKInv (i : ι) : QuantizedEnvelopingAlgebra D q := k D q (-D.simpleTorus i)
/-- The normalized raising operator `eᵢ = Kᵢ⁻¹ Eᵢ`. -/
noncomputable def normalizedE (i : ι) : QuantizedEnvelopingAlgebra D q :=
  simpleKInv D q i * e D q i
/-- The normalized lowering operator `fᵢ = Fᵢ Kᵢ`. -/
noncomputable def normalizedF (i : ι) : QuantizedEnvelopingAlgebra D q :=
  f D q i * simpleK D q i

theorem e_def (i : ι) : e D q i = generator D q (.e i) := (rfl)
theorem f_def (i : ι) : f D q i = generator D q (.f i) := (rfl)
theorem k_def (y : Y) : k D q y = generator D q (.k y) := (rfl)
theorem simpleK_def (i : ι) : simpleK D q i = k D q (D.simpleTorus i) := (rfl)
theorem simpleKInv_def (i : ι) : simpleKInv D q i = k D q (-D.simpleTorus i) := (rfl)
theorem normalizedE_def (i : ι) : normalizedE D q i = simpleKInv D q i * e D q i := (rfl)
theorem normalizedF_def (i : ι) : normalizedF D q i = f D q i * simpleK D q i := (rfl)
@[simp] theorem generator_e (i : ι) : generator D q (.e i) = e D q i := (rfl)
@[simp] theorem generator_f (i : ι) : generator D q (.f i) = f D q i := (rfl)
@[simp] theorem generator_k (y : Y) : generator D q (.k y) = k D q y := (rfl)

/-! ### The quotient map from the algebra without Serre relations -/

/-- The quotient map `U' → U` from the algebra without Serre relations
(`TauCeti.QuantizedEnvelopingAlgebra.WithoutSerre`), imposing the quantum Serre relations. -/
noncomputable def ofWithoutSerre : WithoutSerre D q →ₐ[K] QuantizedEnvelopingAlgebra D q :=
  PresentationRelation.quotientMap D q (serreElements D q)

theorem ofWithoutSerre_comp_mkAlgHom :
    (ofWithoutSerre D q).comp (WithoutSerre.mkAlgHom D q) = mkAlgHom D q :=
  AlgHom.ext fun x => PresentationRelation.quotientMap_mkAlgHom D q (serreElements D q) x

@[simp] theorem ofWithoutSerre_e (i : ι) : ofWithoutSerre D q (WithoutSerre.e D q i) = e D q i := by
  simpa only [AlgHom.comp_apply, WithoutSerre.mkAlgHom_ι_e, mkAlgHom_ι, generator_e] using
    DFunLike.congr_fun (ofWithoutSerre_comp_mkAlgHom D q) (FreeAlgebra.ι K (.e i))
@[simp] theorem ofWithoutSerre_f (i : ι) : ofWithoutSerre D q (WithoutSerre.f D q i) = f D q i := by
  simpa only [AlgHom.comp_apply, WithoutSerre.mkAlgHom_ι_f, mkAlgHom_ι, generator_f] using
    DFunLike.congr_fun (ofWithoutSerre_comp_mkAlgHom D q) (FreeAlgebra.ι K (.f i))
@[simp] theorem ofWithoutSerre_k (y : Y) : ofWithoutSerre D q (WithoutSerre.k D q y) = k D q y := by
  simpa only [AlgHom.comp_apply, WithoutSerre.mkAlgHom_ι_k, mkAlgHom_ι, generator_k] using
    DFunLike.congr_fun (ofWithoutSerre_comp_mkAlgHom D q) (FreeAlgebra.ι K (.k y))

theorem ofWithoutSerre_surjective : Function.Surjective (ofWithoutSerre D q) :=
  PresentationRelation.quotientMap_surjective D q (serreElements D q)

/-- The kernel of the quotient map from the algebra with only the torus and mixed relations
is generated by both images of the quantum Serre elements. -/
theorem ker_ofWithoutSerre :
    TwoSidedIdeal.ker (ofWithoutSerre D q) =
      PresentationRelation.relationsIdeal D q (serreElements D q) :=
  PresentationRelation.ker_quotientMap D q (serreElements D q)

/-! ### Toral group structure -/

@[simp] theorem k_zero : k D q 0 = 1 := by
  simpa only [map_one, ofWithoutSerre_k] using
    congrArg (ofWithoutSerre D q) (WithoutSerre.k_zero D q)
@[simp] theorem k_mul_k (y z : Y) : k D q y * k D q z = k D q (y + z) := by
  simpa only [map_mul, ofWithoutSerre_k] using
    congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_k D q y z)
@[simp] theorem k_mul_k_assoc (y z : Y) (x : QuantizedEnvelopingAlgebra D q) :
    k D q y * (k D q z * x) = k D q (y + z) * x := by rw [← mul_assoc, k_mul_k]
theorem k_add (y z : Y) : k D q (y + z) = k D q y * k D q z := (k_mul_k D q y z).symm
theorem k_mul_k_neg (y : Y) : k D q y * k D q (-y) = 1 := by simp
theorem k_neg_mul_k (y : Y) : k D q (-y) * k D q y = 1 := by simp

/-- Any two toral generators commute. -/
theorem commute_k_k (y z : Y) : Commute (k D q y) (k D q z) := by
  rw [Commute, SemiconjBy, k_mul_k, k_mul_k, add_comm]

@[simp] theorem simpleK_mul_simpleKInv (i : ι) : simpleK D q i * simpleKInv D q i = 1 := by
  simp [simpleK_def, simpleKInv_def]
@[simp] theorem simpleKInv_mul_simpleK (i : ι) : simpleKInv D q i * simpleK D q i = 1 := by
  simp [simpleK_def, simpleKInv_def]
@[simp] theorem simpleK_mul_simpleKInv_assoc (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    simpleK D q i * (simpleKInv D q i * x) = x := by
  rw [← mul_assoc, simpleK_mul_simpleKInv, one_mul]
@[simp] theorem simpleKInv_mul_simpleK_assoc (i : ι) (x : QuantizedEnvelopingAlgebra D q) :
    simpleKInv D q i * (simpleK D q i * x) = x := by
  rw [← mul_assoc, simpleKInv_mul_simpleK, one_mul]

/-- The group homomorphism `Multiplicative Y →* (QuantizedEnvelopingAlgebra D q)ˣ` sending
`ofAdd y` to the unit `K_y` with inverse `K_(-y)`. -/
noncomputable def kUnitsHom : Multiplicative Y →* (QuantizedEnvelopingAlgebra D q)ˣ :=
  (Units.map (ofWithoutSerre D q).toMonoidHom).comp (WithoutSerre.kUnitsHom D q)

@[simp] theorem val_kUnitsHom (y : Y) :
    ((kUnitsHom D q (.ofAdd y) : (QuantizedEnvelopingAlgebra D q)ˣ) :
      QuantizedEnvelopingAlgebra D q) = k D q y := by
  simp [kUnitsHom]
@[simp] theorem val_inv_kUnitsHom (y : Y) :
    (((kUnitsHom D q (.ofAdd y))⁻¹ : (QuantizedEnvelopingAlgebra D q)ˣ) :
      QuantizedEnvelopingAlgebra D q) = k D q (-y) := by
  simp [kUnitsHom]
theorem isUnit_k (y : Y) : IsUnit (k D q y) := ⟨kUnitsHom D q (.ofAdd y), val_kUnitsHom D q y⟩
@[simp] theorem k_pow (y : Y) (n : ℕ) : k D q y ^ n = k D q (n • y) := by
  have h := congrArg Units.val ((kUnitsHom D q).map_pow (.ofAdd y) n)
  simpa only [Units.val_pow_eq_pow_val, val_kUnitsHom, ← ofAdd_nsmul] using h.symm
theorem kUnitsHom_zpow (y : Y) (n : ℤ) :
    kUnitsHom D q (.ofAdd y) ^ n = kUnitsHom D q (.ofAdd (n • y)) := by
  rw [← map_zpow, ofAdd_zsmul]
theorem simpleK_pow (i : ι) (n : ℕ) : simpleK D q i ^ n = k D q (n • D.simpleTorus i) := by
  rw [simpleK_def, k_pow]
theorem simpleKInv_pow (i : ι) (n : ℕ) :
    simpleKInv D q i ^ n = k D q (-(n • D.simpleTorus i)) := by rw [simpleKInv_def, k_pow, smul_neg]

/-! ### Toral conjugation and commutation -/

theorem k_mul_e_mul_k_neg (y : Y) (i : ι) :
    k D q y * e D q i * k D q (-y) = q ^ D.pairing (D.root i) y • e D q i := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_e_mul_k_neg D q y i)
theorem k_mul_f_mul_k_neg (y : Y) (i : ι) :
    k D q y * f D q i * k D q (-y) = q ^ (-D.pairing (D.root i) y) • f D q i := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_f_mul_k_neg D q y i)

/-- At `q = 0`, every raising generator `Eᵢ` and lowering generator `Fᵢ` vanishes. -/
@[simp] theorem e_zero (i : ι) : e D (0 : K) i = 0 := by
  have h := congrArg (fun x => k D (0 : K) (-D.coroot i) * x * k D (0 : K) (D.coroot i))
    (k_mul_e_mul_k_neg D (0 : K) (D.coroot i) i)
  simpa [D.pairing_root_coroot_self, mul_assoc, ← mul_assoc (k D (0 : K) (-D.coroot i))] using h
@[simp] theorem f_zero (i : ι) : f D (0 : K) i = 0 := by
  have h := congrArg (fun x => k D (0 : K) (D.coroot i) * x * k D (0 : K) (-D.coroot i))
    (k_mul_f_mul_k_neg D (0 : K) (-D.coroot i) i)
  simpa [D.pairing_root_coroot_self, mul_assoc, ← mul_assoc (k D (0 : K) (D.coroot i))] using h

theorem k_mul_e (y : Y) (i : ι) :
    k D q y * e D q i = q ^ D.pairing (D.root i) y • (e D q i * k D q y) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_e D q y i)
theorem k_mul_f (y : Y) (i : ι) :
    k D q y * f D q i = q ^ (-D.pairing (D.root i) y) • (f D q i * k D q y) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.k_mul_f D q y i)
theorem e_mul_k (y : Y) (i : ι) :
    e D q i * k D q y = q ^ (-D.pairing (D.root i) y) • (k D q y * e D q i) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.e_mul_k D q y i)
theorem f_mul_k (y : Y) (i : ι) :
    f D q i * k D q y = q ^ D.pairing (D.root i) y • (k D q y * f D q i) := by
  simpa using congrArg (ofWithoutSerre D q) (WithoutSerre.f_mul_k D q y i)

private theorem zpow_neg_pairing_simpleTorus (i j : ι) :
    q ^ (-D.pairing (D.root j) (D.simpleTorus i)) = (q ^ D.symmetrizer i) ^ (-D.cartan i j) := by
  rw [zpow_neg, zpow_pairing_simpleTorus, ← zpow_neg]

theorem simpleK_mul_e (i j : ι) : simpleK D q i * e D q j =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (e D q j * simpleK D q i) := by
  rw [simpleK_def, k_mul_e, zpow_pairing_simpleTorus]
theorem simpleKInv_mul_e (i j : ι) : simpleKInv D q i * e D q j =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (e D q j * simpleKInv D q i) := by
  rw [simpleKInv_def, k_mul_e, map_neg, zpow_neg_pairing_simpleTorus]
theorem e_mul_simpleK (i j : ι) : e D q j * simpleK D q i =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (simpleK D q i * e D q j) := by
  rw [simpleK_def, e_mul_k, zpow_neg_pairing_simpleTorus]
theorem e_mul_simpleKInv (i j : ι) : e D q j * simpleKInv D q i =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (simpleKInv D q i * e D q j) := by
  rw [simpleKInv_def, e_mul_k, map_neg, neg_neg, zpow_pairing_simpleTorus]
theorem simpleK_mul_f (i j : ι) : simpleK D q i * f D q j =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (f D q j * simpleK D q i) := by
  rw [simpleK_def, k_mul_f, zpow_neg_pairing_simpleTorus]
theorem simpleKInv_mul_f (i j : ι) : simpleKInv D q i * f D q j =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (f D q j * simpleKInv D q i) := by
  rw [simpleKInv_def, k_mul_f, map_neg, neg_neg, zpow_pairing_simpleTorus]
theorem f_mul_simpleK (i j : ι) : f D q j * simpleK D q i =
    (q ^ D.symmetrizer i) ^ D.cartan i j • (simpleK D q i * f D q j) := by
  rw [simpleK_def, f_mul_k, zpow_pairing_simpleTorus]
theorem f_mul_simpleKInv (i j : ι) : f D q j * simpleKInv D q i =
    (q ^ D.symmetrizer i) ^ (-D.cartan i j) • (simpleKInv D q i * f D q j) := by
  rw [simpleKInv_def, f_mul_k, map_neg, zpow_neg_pairing_simpleTorus]

theorem k_mul_quantumDividedPower_e (q' : K) (y : Y) (i : ι) (n : ℕ) :
    k D q y * quantumDividedPower q' (e D q i) n =
      (q ^ D.pairing (D.root i) y) ^ n • (quantumDividedPower q' (e D q i) n * k D q y) :=
  mul_quantumDividedPower_of_mul_eq_smul_mul q' (k_mul_e D q y i) n
theorem k_mul_quantumDividedPower_f (q' : K) (y : Y) (i : ι) (n : ℕ) :
    k D q y * quantumDividedPower q' (f D q i) n =
      (q ^ (-D.pairing (D.root i) y)) ^ n • (quantumDividedPower q' (f D q i) n * k D q y) :=
  mul_quantumDividedPower_of_mul_eq_smul_mul q' (k_mul_f D q y i) n

theorem commute_simpleK_simpleK (i j : ι) : Commute (simpleK D q i) (simpleK D q j) :=
  commute_k_k D q (D.simpleTorus i) (D.simpleTorus j)
theorem commute_simpleK_simpleKInv (i j : ι) : Commute (simpleK D q i) (simpleKInv D q j) :=
  commute_k_k D q (D.simpleTorus i) (-D.simpleTorus j)
theorem commute_simpleKInv_simpleKInv (i j : ι) :
    Commute (simpleKInv D q i) (simpleKInv D q j) :=
  commute_k_k D q (-D.simpleTorus i) (-D.simpleTorus j)

/-! ### Commutator and quantum Serre relations -/

/-- The diagonal commutator relation `Eᵢ Fᵢ - Fᵢ Eᵢ = (Kᵢ - Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`. -/
theorem e_mul_f_sub_f_mul_e_self (i : ι) :
    e D q i * f D q i - f D q i * e D q i =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (simpleK D q i - simpleKInv D q i) := by
  classical
  simpa [simpleK_def, simpleKInv_def] using
    congrArg (ofWithoutSerre D q) (WithoutSerre.e_mul_f_sub_f_mul_e D q i i)

/-- The off-diagonal commutator relation `Eᵢ Fⱼ - Fⱼ Eᵢ = 0` for `i ≠ j`. -/
theorem e_mul_f_sub_f_mul_e_of_ne {i j : ι} (hij : i ≠ j) :
    e D q i * f D q j - f D q j * e D q i = 0 := by
  classical
  simpa [hij] using congrArg (ofWithoutSerre D q) (WithoutSerre.e_mul_f_sub_f_mul_e D q i j)

theorem commute_e_f {i j : ι} (hij : i ≠ j) : Commute (e D q i) (f D q j) :=
  sub_eq_zero.mp (e_mul_f_sub_f_mul_e_of_ne D q hij)

/-- Combined `Eᵢ`--`Fⱼ` commutator formula under `DecidableEq ι`. -/
theorem e_mul_f_sub_f_mul_e [DecidableEq ι] (i j : ι) :
    e D q i * f D q j - f D q j * e D q i =
      if i = j then
        (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
          (simpleK D q i - simpleKInv D q i)
      else 0 := by
  split_ifs with hij
  · exact hij ▸ e_mul_f_sub_f_mul_e_self D q i
  · exact e_mul_f_sub_f_mul_e_of_ne D q hij

section RankOne

variable {D q}

/-- Moving `K_y` left past a divided power of `Eᵢ`:
`Eᵢ^(n) K_y = (q^(-⟨αᵢ, y⟩))^n K_y Eᵢ^(n)`. -/
theorem quantumDividedPower_e_mul_k (q' : K) (y : Y) (i : ι) (n : ℕ) :
    quantumDividedPower q' (e D q i) n * k D q y =
      (q ^ (-D.pairing (D.root i) y)) ^ n • (k D q y * quantumDividedPower q' (e D q i) n) :=
  quantumDividedPower_mul_of_mul_eq_smul_mul q' (e_mul_k D q y i) n

/-- `Kᵢ Eᵢ^(n) = qᵢ^(2n) Eᵢ^(n) Kᵢ`. -/
theorem simpleK_mul_quantumDividedPower_e (q' : K) (i : ι) (n : ℕ) :
    simpleK D q i * quantumDividedPower q' (e D q i) n =
      ((q ^ D.symmetrizer i) ^ (2 : ℤ)) ^ n •
        (quantumDividedPower q' (e D q i) n * simpleK D q i) := by
  rw [simpleK_def, k_mul_quantumDividedPower_e, zpow_pairing_simpleTorus, D.cartan_apply_self]

/-- `Kᵢ⁻¹ Eᵢ^(n) = qᵢ^(-2n) Eᵢ^(n) Kᵢ⁻¹`. -/
theorem simpleKInv_mul_quantumDividedPower_e (q' : K) (i : ι) (n : ℕ) :
    simpleKInv D q i * quantumDividedPower q' (e D q i) n =
      ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ n •
        (quantumDividedPower q' (e D q i) n * simpleKInv D q i) := by
  rw [simpleKInv_def, k_mul_quantumDividedPower_e, map_neg, zpow_neg, zpow_pairing_simpleTorus,
    D.cartan_apply_self, ← zpow_neg]

/-- `Eᵢ^(n) Kᵢ = qᵢ^(-2n) Kᵢ Eᵢ^(n)`. -/
theorem quantumDividedPower_e_mul_simpleK (q' : K) (i : ι) (n : ℕ) :
    quantumDividedPower q' (e D q i) n * simpleK D q i =
      ((q ^ D.symmetrizer i) ^ (-2 : ℤ)) ^ n •
        (simpleK D q i * quantumDividedPower q' (e D q i) n) := by
  rw [simpleK_def, quantumDividedPower_e_mul_k, zpow_neg, zpow_pairing_simpleTorus,
    D.cartan_apply_self, ← zpow_neg]

/-- `Eᵢ^(n) Kᵢ⁻¹ = qᵢ^(2n) Kᵢ⁻¹ Eᵢ^(n)`. -/
theorem quantumDividedPower_e_mul_simpleKInv (q' : K) (i : ι) (n : ℕ) :
    quantumDividedPower q' (e D q i) n * simpleKInv D q i =
      ((q ^ D.symmetrizer i) ^ (2 : ℤ)) ^ n •
        (simpleKInv D q i * quantumDividedPower q' (e D q i) n) := by
  rw [simpleKInv_def, quantumDividedPower_e_mul_k, map_neg, neg_neg, zpow_pairing_simpleTorus,
    D.cartan_apply_self]

/-- The rank-one commutator
`Eᵢ^(m+1) Fᵢ - Fᵢ Eᵢ^(m+1) = Eᵢ^(m) (qᵢ^m Kᵢ - qᵢ^(-m) Kᵢ⁻¹) / (qᵢ - qᵢ⁻¹)`. -/
theorem quantumDividedPower_e_succ_mul_f_sub (i : ι) (m : ℕ)
    (hm : quantumFactorial (q ^ D.symmetrizer i) (m + 1) ≠ 0) :
    quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m + 1) * f D q i -
        f D q i * quantumDividedPower (q ^ D.symmetrizer i) (e D q i) (m + 1) =
      (q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹)⁻¹ •
        (quantumDividedPower (q ^ D.symmetrizer i) (e D q i) m *
          ((q ^ D.symmetrizer i) ^ (m : ℤ) • simpleK D q i -
            (q ^ D.symmetrizer i) ^ (-(m : ℤ)) • simpleKInv D q i)) := by
  set qi := q ^ D.symmetrizer i
  induction m with
  | zero =>
    have hq : qi - qi⁻¹ ≠ 0 := sub_inv_ne_zero_of_quantumFactorial_ne_zero one_ne_zero hm
    simp [quantumDividedPower_one hq, e_mul_f_sub_f_mul_e_self, simpleK_def, simpleKInv_def, qi]
  | succ m ih =>
    have h2 : quantumInteger qi ((m + 1 : ℕ) + 1) ≠ 0 := by
      exact quantumInteger_succ_ne_zero_of_quantumFactorial_ne_zero hm
    have hE := mul_quantumDividedPower_self (e D q i) hm
    have hE' := mul_quantumDividedPower_self (q := qi) (e D q i)
      (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hm)
    have hK := simpleK_mul_quantumDividedPower_e (D := D) (q := q) qi i (m + 1)
    have hK' := simpleKInv_mul_quantumDividedPower_e (D := D) (q := q) qi i (m + 1)
    have hq1 := sub_inv_ne_zero_of_quantumFactorial_ne_zero (Nat.succ_ne_zero _) hm
    have hc1 := quantumInteger_succ_mul_zpow hq1 m
    have hc2 := quantumInteger_succ_mul_zpow_neg hq1 m
    have hcomm : ∀ x y z : QuantizedEnvelopingAlgebra D q,
        (x * y) * z - z * (x * y) = x * (y * z - z * y) + (x * z - z * x) * y := fun x y z => by
      simp only [mul_sub, sub_mul, mul_assoc]; abel
    refine smul_right_injective _ h2 ?_
    simp only
    rw [smul_sub, ← smul_mul_assoc, ← mul_smul_comm, ← hE, hcomm, ih
      (quantumFactorial_ne_zero_of_le (Nat.le_succ _) hm), e_mul_f_sub_f_mul_e_self, mul_smul_comm,
      ← mul_assoc, hE']
    simp only [smul_mul_assoc, sub_mul, mul_sub, mul_smul_comm, hK, hK',
      show q ^ D.symmetrizer i = qi from rfl]
    linear_combination (norm := module)
      -hc1 • ((qi - qi⁻¹)⁻¹ • (quantumDividedPower qi (e D q i) (m + 1) * simpleK D q i)) +
      hc2 • ((qi - qi⁻¹)⁻¹ • (quantumDividedPower qi (e D q i) (m + 1) * simpleKInv D q i))

end RankOne

/-- The positive quantum Serre relation in `QuantizedEnvelopingAlgebra D q` for `i ≠ j`. -/
theorem serreE_eq_zero {i j : ι} (hij : i ≠ j) : serreSum D q (e D q) i j = 0 := by
  have h : ofWithoutSerre D q
      (WithoutSerre.positiveAlgHom D q (serreSum D q (FreeAlgebra.ι K) i j)) = 0 :=
    PresentationRelation.quotientMap_positiveAlgHom_eq_zero
      (serreSum_mem_serreElements D q hij)
  simpa only [map_serreSum, WithoutSerre.positiveAlgHom_ι, ofWithoutSerre_e] using h

/-- The negative quantum Serre relation in `QuantizedEnvelopingAlgebra D q` for `i ≠ j`. -/
theorem serreF_eq_zero {i j : ι} (hij : i ≠ j) : serreSum D q (f D q) i j = 0 := by
  have h : ofWithoutSerre D q
      (WithoutSerre.negativeAlgHom D q (serreSum D q (FreeAlgebra.ι K) i j)) = 0 :=
    PresentationRelation.quotientMap_negativeAlgHom_eq_zero
      (serreSum_mem_serreElements D q hij)
  simpa only [map_serreSum, WithoutSerre.negativeAlgHom_ι, ofWithoutSerre_f] using h

/-- When `aᵢⱼ = 0` and `qᵢ - qᵢ⁻¹ ≠ 0`, `Eᵢ` and `Eⱼ` commute. -/
theorem commute_e_e_of_cartan_eq_zero {i j : ι} (hcartan : D.cartan i j = 0)
    (hq : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Commute (e D q i) (e D q j) :=
  commute_of_serreSum_eq_zero D q hcartan hq
    (serreE_eq_zero D q (by rintro rfl; simp at hcartan))

/-- When `aᵢⱼ = 0` and `qᵢ - qᵢ⁻¹ ≠ 0`, `Fᵢ` and `Fⱼ` commute. -/
theorem commute_f_f_of_cartan_eq_zero {i j : ι} (hcartan : D.cartan i j = 0)
    (hq : q ^ D.symmetrizer i - (q ^ D.symmetrizer i)⁻¹ ≠ 0) :
    Commute (f D q i) (f D q j) :=
  commute_of_serreSum_eq_zero D q hcartan hq
    (serreF_eq_zero D q (by rintro rfl; simp at hcartan))

/-! ### Universal property and generator induction -/

/-- A tuple of elements `(e, f, k)` in a `K`-algebra `A` satisfying the defining relations of
`QuantizedEnvelopingAlgebra D q`. Extensional on `(e, f, k)`. -/
@[ext]
structure GeneratorTuple (A : Type*) [Ring A] [Algebra K A]
    extends WithoutSerre.GeneratorTuple D q A where
  /-- Positive quantum Serre relation for `i ≠ j`. -/
  serre_e : ∀ {i j : ι}, i ≠ j → serreSum D q e i j = 0
  /-- Negative quantum Serre relation for `i ≠ j`. -/
  serre_f : ∀ {i j : ι}, i ≠ j → serreSum D q f i j = 0

section Lift

variable {D q} {A : Type*} [Ring A] [Algebra K A]

/-- **Universal property of `QuantizedEnvelopingAlgebra`**: a `GeneratorTuple` in a `K`-algebra `A`
extends uniquely to a `K`-algebra homomorphism `QuantizedEnvelopingAlgebra D q →ₐ[K] A`. -/
noncomputable def lift (T : GeneratorTuple D q A) : QuantizedEnvelopingAlgebra D q →ₐ[K] A :=
  PresentationRelation.lift (WithoutSerre.lift T.toGeneratorTuple)
    (fun _ hx => by
      obtain ⟨i, j, hij, rfl⟩ := mem_serreElements.1 hx
      simpa only [map_serreSum, WithoutSerre.positiveAlgHom_ι, WithoutSerre.lift_e]
        using T.serre_e hij)
    (fun _ hx => by
      obtain ⟨i, j, hij, rfl⟩ := mem_serreElements.1 hx
      simpa only [map_serreSum, WithoutSerre.negativeAlgHom_ι, WithoutSerre.lift_f]
        using T.serre_f hij)

/-- `lift T` restricts along the quotient map to the lift of the underlying tuple of `U'`. -/
@[simp] theorem lift_comp_ofWithoutSerre (T : GeneratorTuple D q A) :
    (lift T).comp (ofWithoutSerre D q) = WithoutSerre.lift T.toGeneratorTuple :=
  AlgHom.ext fun u => PresentationRelation.lift_quotientMap _ _ _ u

@[simp] theorem lift_generator (T : GeneratorTuple D q A) (g : Generator ι Y) :
    lift T (generator D q g) = T.toFun g := by
  rw [← mkAlgHom_ι, ← ofWithoutSerre_comp_mkAlgHom, AlgHom.comp_apply]
  simpa only [AlgHom.comp_apply, WithoutSerre.lift_mkAlgHom, FreeAlgebra.lift_ι_apply] using
    DFunLike.congr_fun (lift_comp_ofWithoutSerre T)
      (WithoutSerre.mkAlgHom D q (FreeAlgebra.ι K g))

@[simp] theorem lift_e (T : GeneratorTuple D q A) (i : ι) : lift T (e D q i) = T.e i :=
  (lift_generator T (.e i)).trans (WithoutSerre.GeneratorTuple.toFun_e _ i)
@[simp] theorem lift_f (T : GeneratorTuple D q A) (i : ι) : lift T (f D q i) = T.f i :=
  (lift_generator T (.f i)).trans (WithoutSerre.GeneratorTuple.toFun_f _ i)
@[simp] theorem lift_k (T : GeneratorTuple D q A) (y : Y) : lift T (k D q y) = T.k y :=
  (lift_generator T (.k y)).trans (WithoutSerre.GeneratorTuple.toFun_k _ y)
@[simp] theorem lift_simpleK (T : GeneratorTuple D q A) (i : ι) :
    lift T (simpleK D q i) = T.k (D.simpleTorus i) := lift_k T (D.simpleTorus i)
@[simp] theorem lift_simpleKInv (T : GeneratorTuple D q A) (i : ι) :
    lift T (simpleKInv D q i) = T.k (-D.simpleTorus i) := lift_k T (-D.simpleTorus i)

/-- Two `K`-algebra homomorphisms out of `QuantizedEnvelopingAlgebra D q` agreeing on `e`, `f`, and
`k` are equal. -/
@[ext high]
theorem hom_ext {φ ψ : QuantizedEnvelopingAlgebra D q →ₐ[K] A}
    (he : ∀ i, φ (e D q i) = ψ (e D q i)) (hf : ∀ i, φ (f D q i) = ψ (f D q i))
    (hk : ∀ y, φ (k D q y) = ψ (k D q y)) : φ = ψ :=
  PresentationRelation.hom_ext
    (fun i => (ofWithoutSerre_e D q i).symm ▸ he i)
    (fun i => (ofWithoutSerre_f D q i).symm ▸ hf i)
    (fun y => (ofWithoutSerre_k D q y).symm ▸ hk y)

/-- Equivalence between `K`-algebra maps `QuantizedEnvelopingAlgebra D q →ₐ[K] A` and
`GeneratorTuple D q A`. -/
noncomputable def liftEquiv :
    (QuantizedEnvelopingAlgebra D q →ₐ[K] A) ≃ GeneratorTuple D q A where
  toFun φ :=
    { e := fun i => φ (e D q i), f := fun i => φ (f D q i), k := fun y => φ (k D q y)
      k_zero := by rw [← map_one φ, ← k_zero D q]
      k_mul_k := fun y z => by rw [← map_mul, k_mul_k]
      conjugate_e := fun y i => by simpa using congrArg φ (k_mul_e_mul_k_neg D q y i)
      conjugate_f := fun y i => by simpa using congrArg φ (k_mul_f_mul_k_neg D q y i)
      commutator_self := fun i => by
        simpa [simpleK_def, simpleKInv_def] using congrArg φ (e_mul_f_sub_f_mul_e_self D q i)
      commutator_ne := fun hij => by simpa using congrArg φ (e_mul_f_sub_f_mul_e_of_ne D q hij)
      serre_e := fun hij => by simpa using congrArg φ (serreE_eq_zero D q hij)
      serre_f := fun hij => by simpa using congrArg φ (serreF_eq_zero D q hij) }
  invFun := lift
  left_inv φ := hom_ext (fun _ => lift_e _ _) (fun _ => lift_f _ _) (fun _ => lift_k _ _)
  right_inv T := by ext <;> simp

@[simp] theorem liftEquiv_apply_e (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (i : ι) :
    (liftEquiv φ).e i = φ (e D q i) := (rfl)
@[simp] theorem liftEquiv_apply_f (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (i : ι) :
    (liftEquiv φ).f i = φ (f D q i) := (rfl)
@[simp] theorem liftEquiv_apply_k (φ : QuantizedEnvelopingAlgebra D q →ₐ[K] A) (y : Y) :
    (liftEquiv φ).k y = φ (k D q y) := (rfl)
@[simp] theorem liftEquiv_symm_apply (T : GeneratorTuple D q A) : liftEquiv.symm T = lift T := (rfl)

end Lift

/-- The generators `Generator ι Y` generate `QuantizedEnvelopingAlgebra D q` as a `K`-algebra. -/
theorem adjoin_range_generator :
    Algebra.adjoin K (Set.range (generator D q)) = ⊤ := by
  rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift]
  have h : FreeAlgebra.lift K (generator D q) = mkAlgHom D q :=
    FreeAlgebra.hom_ext (funext fun g => by simp)
  rw [h, AlgHom.range_eq_top]
  exact mkAlgHom_surjective D q

/-- Induction principle on `QuantizedEnvelopingAlgebra D q`: a predicate holding on scalars and on
all generators `e i`, `f i`, `k y`, and closed under addition and multiplication, holds everywhere.
-/
@[elab_as_elim]
theorem induction {P : QuantizedEnvelopingAlgebra D q → Prop}
    (algebraMap' : ∀ c : K, P (algebraMap K (QuantizedEnvelopingAlgebra D q) c))
    (e : ∀ i : ι, P (QuantizedEnvelopingAlgebra.e D q i))
    (f : ∀ i : ι, P (QuantizedEnvelopingAlgebra.f D q i))
    (k : ∀ y : Y, P (QuantizedEnvelopingAlgebra.k D q y))
    (add : ∀ a b, P a → P b → P (a + b)) (mul : ∀ a b, P a → P b → P (a * b))
    (u : QuantizedEnvelopingAlgebra D q) : P u := by
  have hu : u ∈ Algebra.adjoin K (Set.range (generator D q)) := by
    rw [adjoin_range_generator]; exact Algebra.mem_top
  induction hu using Algebra.adjoin_induction with
  | mem _ hx => rcases hx with ⟨i | i | y, rfl⟩; exacts [e i, f i, k y]
  | algebraMap c => exact algebraMap' c
  | add a b _ _ ha hb => exact add a b ha hb
  | mul a b _ _ ha hb => exact mul a b ha hb

/-- An element commuting with all generators `e i`, `f i`, and `k y` commutes with every element of
`QuantizedEnvelopingAlgebra D q`. -/
theorem commute_of_commute_generators {z : QuantizedEnvelopingAlgebra D q}
    (he : ∀ i, Commute (e D q i) z) (hf : ∀ i, Commute (f D q i) z)
    (hk : ∀ y, Commute (k D q y) z) (u : QuantizedEnvelopingAlgebra D q) : Commute u z := by
  refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (R := K)
    (s := Set.range (generator D q)) ?_ ?_).symm
  · rw [adjoin_range_generator]; exact Algebra.mem_top
  · rintro _ ⟨i | i | y, rfl⟩; exacts [(he i).symm, (hf i).symm, (hk y).symm]

/-- For a root-annihilating coweight `c ∈ Y` (`⟨αᵢ, c⟩ = 0` for all `i`), `K_c` commutes with every
element of `QuantizedEnvelopingAlgebra D q`. -/
theorem commute_k_of_pairing_root_eq_zero {c : Y}
    (hc : ∀ i, D.pairing (D.root i) c = 0) (u : QuantizedEnvelopingAlgebra D q) :
    Commute u (k D q c) := by
  refine commute_of_commute_generators D q (fun i => ?_) (fun i => ?_)
    (fun y => commute_k_k D q y c) u
  · rw [Commute, SemiconjBy, e_mul_k, hc i, neg_zero, zpow_zero, one_smul]
  · rw [Commute, SemiconjBy, f_mul_k, hc i, zpow_zero, one_smul]

/-- For a root-annihilating coweight `c ∈ Y` (`⟨αᵢ, c⟩ = 0` for all `i`), `K_c` belongs to the
center of `QuantizedEnvelopingAlgebra D q`. -/
theorem k_mem_center_of_pairing_root_eq_zero {c : Y} (hc : ∀ i, D.pairing (D.root i) c = 0) :
    k D q c ∈ Subalgebra.center K (QuantizedEnvelopingAlgebra D q) :=
  Subalgebra.mem_center_iff.mpr (commute_k_of_pairing_root_eq_zero D q hc)

/-! ### Diagonal rescaling, Chevalley involution, and datum functoriality -/

private noncomputable def rescaleTuple (c : ι → Kˣ) :
    GeneratorTuple D q (QuantizedEnvelopingAlgebra D q) where
  e i := (c i : K) • e D q i
  f i := (c i : K)⁻¹ • f D q i
  k y := k D q y
  k_zero := k_zero D q
  k_mul_k := k_mul_k D q
  conjugate_e y i := by rw [mul_smul_comm, smul_mul_assoc, k_mul_e_mul_k_neg, smul_comm]
  conjugate_f y i := by rw [mul_smul_comm, smul_mul_assoc, k_mul_f_mul_k_neg, smul_comm]
  commutator_self i := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_inv_cancel₀ (c i).ne_zero,
      inv_mul_cancel₀ (c i).ne_zero, one_smul, one_smul, e_mul_f_sub_f_mul_e_self,
      simpleK_def, simpleKInv_def]
  commutator_ne {i j} hij := by
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm ((c j : K)⁻¹) (c i : K), ← smul_sub,
      e_mul_f_sub_f_mul_e_of_ne D q hij, smul_zero]
  serre_e hij := by rw [serreSum_smul, serreE_eq_zero D q hij, smul_zero]
  serre_f hij := by rw [serreSum_smul, serreF_eq_zero D q hij, smul_zero]

/-- Diagonal rescaling automorphism of `QuantizedEnvelopingAlgebra D q`: for units `c : ι → Kˣ`,
sends `Eᵢ ↦ cᵢ • Eᵢ`, `Fᵢ ↦ cᵢ⁻¹ • Fᵢ`, and `K_y ↦ K_y`. -/
noncomputable def rescale (c : ι → Kˣ) :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  AlgEquiv.ofAlgHom (lift (rescaleTuple D q c)) (lift (rescaleTuple D q fun i => (c i)⁻¹))
    (by ext i <;> simp [rescaleTuple, smul_smul, Units.ne_zero])
    (by ext i <;> simp [rescaleTuple, smul_smul, Units.ne_zero])

@[simp] theorem rescale_e (c : ι → Kˣ) (i : ι) :
    rescale D q c (e D q i) = (c i : K) • e D q i := lift_e (rescaleTuple D q c) i
@[simp] theorem rescale_f (c : ι → Kˣ) (i : ι) :
    rescale D q c (f D q i) = (c i : K)⁻¹ • f D q i := lift_f (rescaleTuple D q c) i
@[simp] theorem rescale_k (c : ι → Kˣ) (y : Y) :
    rescale D q c (k D q y) = k D q y := lift_k (rescaleTuple D q c) y
@[simp] theorem rescale_symm (c : ι → Kˣ) :
    (rescale D q c).symm = rescale D q (fun i => (c i)⁻¹) := by ext; rfl

private noncomputable def chevalleyTuple :
    GeneratorTuple D q (QuantizedEnvelopingAlgebra D q) where
  e := f D q
  f := e D q
  k y := k D q (-y)
  k_zero := by simp
  k_mul_k y z := by rw [k_mul_k, neg_add_rev, add_comm]
  conjugate_e y i := by simpa only [map_neg, neg_neg] using k_mul_f_mul_k_neg D q (-y) i
  conjugate_f y i := by simpa only [map_neg] using k_mul_e_mul_k_neg D q (-y) i
  commutator_self i := by
    simpa only [neg_sub, ← smul_neg, simpleK_def, simpleKInv_def, neg_neg] using
      congrArg Neg.neg (e_mul_f_sub_f_mul_e_self D q i)
  commutator_ne hij := by
    simpa only [neg_sub, neg_zero] using congrArg Neg.neg (e_mul_f_sub_f_mul_e_of_ne D q hij.symm)
  serre_e := serreF_eq_zero D q
  serre_f := serreE_eq_zero D q

/-- The Chevalley `K`-algebra involution `ω` of `QuantizedEnvelopingAlgebra D q`, swapping
`Eᵢ ↔ Fᵢ` and sending `K_y ↦ K_(-y)`. -/
noncomputable def chevalleyInvolution :
    QuantizedEnvelopingAlgebra D q ≃ₐ[K] QuantizedEnvelopingAlgebra D q :=
  AlgEquiv.ofAlgHom (lift (chevalleyTuple D q)) (lift (chevalleyTuple D q))
    (by ext <;> simp [chevalleyTuple]) (by ext <;> simp [chevalleyTuple])

@[simp] theorem chevalleyInvolution_e (i : ι) :
    chevalleyInvolution D q (e D q i) = f D q i := lift_e (chevalleyTuple D q) i
@[simp] theorem chevalleyInvolution_f (i : ι) :
    chevalleyInvolution D q (f D q i) = e D q i := lift_f (chevalleyTuple D q) i
@[simp] theorem chevalleyInvolution_k (y : Y) :
    chevalleyInvolution D q (k D q y) = k D q (-y) := lift_k (chevalleyTuple D q) y
@[simp] theorem chevalleyInvolution_symm :
    (chevalleyInvolution D q).symm = chevalleyInvolution D q := by ext; rfl
@[simp] theorem chevalleyInvolution_chevalleyInvolution (u : QuantizedEnvelopingAlgebra D q) :
    chevalleyInvolution D q (chevalleyInvolution D q u) = u :=
  (chevalleyInvolution D q).symm_apply_apply u

end Presentation

section Functoriality

variable {ι X Y X' Y' X'' Y'' K : Type*}
  [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X'] [AddCommGroup Y']
  [AddCommGroup X''] [AddCommGroup Y''] [Field K]
  {D : CartanDatum ι X Y} {D' : CartanDatum ι X' Y'} {D'' : CartanDatum ι X'' Y''}

/-- A morphism of Cartan data `φ : CartanDatum.Hom D D'` induces a `K`-algebra homomorphism
`QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D' q` sending `Eᵢ ↦ Eᵢ`,
`Fᵢ ↦ Fᵢ`, and `K_y ↦ K_(φ y)`. -/
noncomputable def map (φ : CartanDatum.Hom D D') (q : K) :
    QuantizedEnvelopingAlgebra D q →ₐ[K] QuantizedEnvelopingAlgebra D' q :=
  lift
    { e := e D' q, f := f D' q, k := fun y => k D' q (φ.toLinearMap y)
      k_zero := by simp
      k_mul_k := fun y z => by rw [k_mul_k, map_add]
      conjugate_e := fun y i => by rw [map_neg, k_mul_e_mul_k_neg, φ.pairing_root_map]
      conjugate_f := fun y i => by rw [map_neg, k_mul_f_mul_k_neg, φ.pairing_root_map]
      commutator_self := fun i => by
        rw [e_mul_f_sub_f_mul_e_self, φ.symmetrizer_eq, map_neg, φ.map_simpleTorus,
          simpleK_def, simpleKInv_def]
      commutator_ne := e_mul_f_sub_f_mul_e_of_ne D' q
      serre_e := fun {i j} hij => by
        simpa only [serreSum_def, φ.serreLength_eq i j, φ.symmetrizer_eq] using
          serreE_eq_zero D' q hij
      serre_f := fun {i j} hij => by
        simpa only [serreSum_def, φ.serreLength_eq i j, φ.symmetrizer_eq] using
          serreF_eq_zero D' q hij }

@[simp] theorem map_e (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (e D q i) = e D' q i := lift_e _ i
@[simp] theorem map_f (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (f D q i) = f D' q i := lift_f _ i
@[simp] theorem map_k (φ : CartanDatum.Hom D D') (q : K) (y : Y) :
    map φ q (k D q y) = k D' q (φ.toLinearMap y) := lift_k _ y
@[simp] theorem map_simpleK (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (simpleK D q i) = simpleK D' q i := by
  rw [simpleK_def, map_k, φ.map_simpleTorus, ← simpleK_def]
@[simp] theorem map_simpleKInv (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (simpleKInv D q i) = simpleKInv D' q i := by
  rw [simpleKInv_def, map_k, map_neg, φ.map_simpleTorus, ← simpleKInv_def]
@[simp] theorem map_normalizedE (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (normalizedE D q i) = normalizedE D' q i := by
  rw [normalizedE_def, map_mul, map_simpleKInv, map_e, ← normalizedE_def]
@[simp] theorem map_normalizedF (φ : CartanDatum.Hom D D') (q : K) (i : ι) :
    map φ q (normalizedF D q i) = normalizedF D' q i := by
  rw [normalizedF_def, map_mul, map_f, map_simpleK, ← normalizedF_def]
@[simp] theorem map_id (D : CartanDatum ι X Y) (q : K) :
    map (CartanDatum.Hom.id D) q = AlgHom.id K (QuantizedEnvelopingAlgebra D q) := by ext <;> simp
theorem map_comp (ψ : CartanDatum.Hom D' D'') (φ : CartanDatum.Hom D D') (q : K) :
    map (ψ.comp φ) q = (map ψ q).comp (map φ q) := by ext <;> simp

end Functoriality

end QuantizedEnvelopingAlgebra


end TauCeti

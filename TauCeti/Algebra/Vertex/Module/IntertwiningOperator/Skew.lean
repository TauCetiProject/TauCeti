/-
Copyright (c) 2026 Jincheng Guu. All rights reserved.
Copyright (c) 2026 Fedor K. Popov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jincheng Guu, Fedor K. Popov
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import TauCeti.Algebra.Vertex.Module.IntertwiningOperator
public import TauCeti.Algebra.Vertex.Module.Ordinary.Virasoro
import TauCeti.Algebra.BigOperators.Finprod
import TauCeti.Data.Int.PascalRecurrence
import TauCeti.RingTheory.Binomial.PascalSum

/-!
# Branch-sensitive skew of ordinary intertwining operators

The branch parameter specifies the substitution by `exp ((2r + 1)πi)` at every complex
exponent. The coefficient formula uses the divided powers of the output translation
operator. Each finite bound is taken for the actual pair of inputs and exponent coset.

## References

* Y.-Z. Huang, J. Lepowsky, L. Zhang, *Logarithmic tensor category theory II*,
  Proposition 3.44 and Remark 3.45.
-/

public section

namespace TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator

open scoped VertexOperator

variable {V M N P : Type*}
  [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

/-- The logarithm chosen for the odd half-turn on branch `r`. -/
noncomputable def skewBranch (r : ℤ) : ℂ :=
  (2 * (r : ℂ) + 1) * (Real.pi : ℂ) * Complex.I

/-- The branch multiplier at the mode indexed by `n`, with exponent `-n-1`. -/
noncomputable def skewPhase (r : ℤ) (n : ℂ) : ℂ :=
  Complex.exp (-(n + 1) * skewBranch r)

private theorem exp_skewBranch (r : ℤ) : Complex.exp (skewBranch r) = -1 := by
  rw [show skewBranch r = (r : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) +
    (Real.pi : ℂ) * Complex.I by unfold skewBranch; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, Complex.exp_pi_mul_I, one_mul]

/-- A unit increase in the mode index changes the sign of the branch multiplier. -/
theorem skewPhase_add_one (r : ℤ) (n : ℂ) : skewPhase r (n + 1) = -skewPhase r n := by
  rw [skewPhase, skewPhase,
    show -(n + 1 + 1) * skewBranch r = -(n + 1) * skewBranch r - skewBranch r by ring,
    sub_eq_add_neg, Complex.exp_add, Complex.exp_neg, exp_skewBranch]
  simp

/-- Natural translates have the original branch multiplier times the alternating sign. -/
theorem skewPhase_add_natCast (r : ℤ) (n : ℂ) (j : ℕ) :
    skewPhase r (n + j) = (-1) ^ j * skewPhase r n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.cast_succ, ← add_assoc, skewPhase_add_one, ih, pow_succ]
    ring

/-- The reciprocal branch negates the chosen logarithm. -/
theorem skewBranch_reciprocal (r : ℤ) : skewBranch (-r - 1) = -skewBranch r := by
  unfold skewBranch
  push_cast
  ring

/-- Combining two branch multipliers retains the full complex-mode phase. -/
theorem skewPhase_mul (r s : ℤ) (n : ℂ) :
    skewPhase r n * skewPhase s n =
      Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) + s + 1) * (n + 1) * Complex.I) := by
  rw [skewPhase, skewPhase, ← Complex.exp_add]
  congr 1
  unfold skewBranch
  push_cast
  ring

private abbrev ModeTruncated (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) : Prop :=
  ∀ (x : M) (y : N) (n : ℂ), ∃ d : ℕ, ∀ j : ℕ, d ≤ j → Y (n + j) x y = 0

variable (D)

private noncomputable def skewSummand (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (r : ℤ) (n : ℂ) (y : N) (x : M) (j : ℕ) : P :=
  ((j.factorial : ℂ)⁻¹ * skewPhase r (n + j)) •
    ((D.L (-1)) ^ j) (Y (n + j) x y)

/-- The skew coefficient for fixed inputs and an arbitrary complex mode index. -/
private noncomputable def skewCoefficient (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (r : ℤ) (n : ℂ) (y : N) (x : M) : P :=
  ∑ᶠ j : ℕ, skewSummand D Y r n y x j

/-- Any valid pair-and-coset cutoff computes the same skew coefficient. -/
private theorem skewCoefficient_eq_sum_range (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (r : ℤ) (n : ℂ) (y : N) (x : M) {d : ℕ}
    (hd : ∀ j : ℕ, d ≤ j → Y (n + j) x y = 0) :
    skewCoefficient D Y r n y x =
      ∑ j ∈ Finset.range d, ((j.factorial : ℂ)⁻¹ * skewPhase r (n + j)) •
        ((D.L (-1)) ^ j) (Y (n + j) x y) := by
  exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero
    (fun j hj => by simp [skewSummand, hd j hj])

/-- The skew coefficients truncate along every complex coset, with a bound for the fixed inputs. -/
private theorem skewCoefficient_truncates (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) (y : N) (x : M) :
    ∃ d : ℕ, ∀ i : ℕ, d ≤ i → skewCoefficient D Y r (n + i) y x = 0 := by
  obtain ⟨d, hd⟩ := hY x y n
  refine ⟨d, fun i hi => ?_⟩
  have hz (j : ℕ) : Y ((n + i) + j) x y = 0 := by
    rw [add_assoc, ← Nat.cast_add]
    exact hd (i + j) (hi.trans (Nat.le_add_right i j))
  rw [skewCoefficient_eq_sum_range D Y r (n + i) y x (d := 0) (fun j _ => hz j)]
  simp

private theorem finite_skewSummand (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) (y : N) (x : M) :
    Function.HasFiniteSupport (skewSummand D Y r n y x) := by
  obtain ⟨d, hd⟩ := hY x y n
  exact TauCeti.hasFiniteSupport_of_forall_eq_zero d
    (fun j hj => by simp [skewSummand, hd j hj])

private theorem skewCoefficient_add_first (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) (y z : N) (x : M) :
    skewCoefficient D Y r n (y + z) x =
      skewCoefficient D Y r n y x + skewCoefficient D Y r n z x := by
  unfold skewCoefficient
  rw [← finsum_add_distrib (finite_skewSummand D Y hY r n y x) (finite_skewSummand D Y hY r n z x)]
  apply finsum_congr
  intro j
  simp [skewSummand, smul_add]

private theorem skewCoefficient_add_second (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) (y : N) (x z : M) :
    skewCoefficient D Y r n y (x + z) =
      skewCoefficient D Y r n y x + skewCoefficient D Y r n y z := by
  unfold skewCoefficient
  rw [← finsum_add_distrib (finite_skewSummand D Y hY r n y x) (finite_skewSummand D Y hY r n y z)]
  apply finsum_congr
  intro j
  simp [skewSummand, smul_add]

private theorem skewCoefficient_smul_first (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) (a : ℂ) (y : N) (x : M) :
    skewCoefficient D Y r n (a • y) x = a • skewCoefficient D Y r n y x := by
  unfold skewCoefficient
  change _ = (a • (LinearMap.id : P →ₗ[ℂ] P)) _
  rw [map_finsum _ (finite_skewSummand D Y hY r n y x)]
  apply finsum_congr
  intro j
  simp only [skewSummand, map_smul, LinearMap.smul_apply, LinearMap.id_apply]

private theorem skewCoefficient_smul_second (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) (a : ℂ) (y : N) (x : M) :
    skewCoefficient D Y r n y (a • x) = a • skewCoefficient D Y r n y x := by
  unfold skewCoefficient
  change _ = (a • (LinearMap.id : P →ₗ[ℂ] P)) _
  rw [map_finsum _ (finite_skewSummand D Y hY r n y x)]
  apply finsum_congr
  intro j
  simp only [skewSummand, map_smul, LinearMap.smul_apply, LinearMap.id_apply]

/-- The branch-sensitive coefficient, as a bilinear mode on the exchanged inputs. -/
private noncomputable def skewMode (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) : N →ₗ[ℂ] M →ₗ[ℂ] P :=
  LinearMap.mk₂ ℂ (skewCoefficient D Y r n)
    (skewCoefficient_add_first D Y hY r n) (skewCoefficient_smul_first D Y hY r n)
    (skewCoefficient_add_second D Y hY r n) (skewCoefficient_smul_second D Y hY r n)

@[simp]
private theorem skewMode_apply (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) (n : ℂ) (y : N) (x : M) :
    skewMode D Y hY r n y x = skewCoefficient D Y r n y x := by
  rfl

private theorem skewMode_truncated (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r : ℤ) : ModeTruncated (skewMode D Y hY r) :=
  fun y x n => by simpa only [skewMode_apply] using skewCoefficient_truncates D Y hY r n y x

private noncomputable def signedInvFactorial (j : ℕ) : ℂ :=
  (j.factorial : ℂ)⁻¹ * (-1) ^ j

private theorem signedInvFactorial_succ_mul (j : ℕ) :
    signedInvFactorial (j + 1) * (j + 1 : ℂ) = -signedInvFactorial j := by
  have hj : (j + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  simp only [signedInvFactorial, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ,
    mul_inv_rev]
  field_simp [hj]

private theorem skewCoefficient_eq_phase_smul_sum (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (r : ℤ) (n : ℂ) (y : N) (x : M) {d : ℕ}
    (hd : ∀ j : ℕ, d ≤ j → Y (n + j) x y = 0) :
    skewCoefficient D Y r n y x = skewPhase r n •
      ∑ j ∈ Finset.range d, signedInvFactorial j • ((D.L (-1)) ^ j) (Y (n + j) x y) := by
  rw [skewCoefficient_eq_sum_range D Y r n y x hd, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [skewPhase_add_natCast, smul_smul]
  congr 1
  unfold signedInvFactorial
  ring

-- The two end corrections vanish by truncation and the zero factor at the initial index.
private theorem signedInvFactorial_telescopes (L : Module.End ℂ P) (v : ℕ → P)
    (K : ℕ) (hv : v (K + 1) = 0) (n : ℂ) :
    (∑ j ∈ Finset.range (K + 1), signedInvFactorial j •
      (L ^ j) (L (v (j + 1)) + (n + j) • v j)) =
      n • ∑ j ∈ Finset.range (K + 1), signedInvFactorial j • (L ^ j) (v j) := by
  have hshift :
      (∑ j ∈ Finset.range (K + 1), signedInvFactorial j • (L ^ j) (L (v (j + 1)))) =
        ∑ j ∈ Finset.range K, signedInvFactorial j • (L ^ (j + 1)) (v (j + 1)) := by
    rw [Finset.sum_range_succ, hv, map_zero, map_zero, smul_zero, add_zero]
    exact Finset.sum_congr rfl fun j _ => by rw [pow_succ, mul_apply_eq_comp]
  have hcancel :
      (∑ j ∈ Finset.range (K + 1), (signedInvFactorial j * (j : ℂ)) • (L ^ j) (v j)) =
        -∑ j ∈ Finset.range K, signedInvFactorial j • (L ^ (j + 1)) (v (j + 1)) := by
    rw [Finset.sum_range_succ', ← Finset.sum_neg_distrib]
    simp only [Nat.cast_zero, mul_zero, zero_smul, add_zero]
    exact Finset.sum_congr rfl fun j _ => by
      rw [Nat.cast_succ, signedInvFactorial_succ_mul, neg_smul]
  have hsplit (j : ℕ) :
      signedInvFactorial j • ((n + (j : ℂ)) • (L ^ j) (v j)) =
        n • (signedInvFactorial j • (L ^ j) (v j)) +
          (signedInvFactorial j * (j : ℂ)) • (L ^ j) (v j) := by
    rw [smul_smul, smul_smul, ← add_smul]
    congr 1
    ring
  simp only [map_add, map_smul, smul_add, hsplit]
  rw [Finset.sum_add_distrib, hshift, Finset.sum_add_distrib, ← Finset.smul_sum, hcancel]
  abel

private theorem skewCoefficient_L_neg_one (I : IntertwiningOperator B C D)
    (r : ℤ) (n : ℂ) (y : N) (x : M) :
    skewCoefficient D I.mode r n (C.L (-1) y) x =
      (-n) • skewCoefficient D I.mode r (n - 1) y x := by
  obtain ⟨K, hK⟩ := I.exists_forall_mode_add_eq_zero x y (n - 1)
  let v (j : ℕ) := I.mode (n - 1 + j) x y
  have hv (j : ℕ) (hj : K ≤ j) : v j = 0 := hK j hj
  have hnext (j : ℕ) : I.mode (n + j) x y = v (j + 1) := by
    unfold v
    rw [show n - 1 + ((j + 1 : ℕ) : ℂ) = n + (j : ℂ) by push_cast; ring]
  have hcombine (j : ℕ) :
      I.mode (n + j) x (C.L (-1) y) = D.L (-1) (v (j + 1)) + (n + j) • v j := by
    rw [← hnext, ← sub_eq_iff_eq_add]
    change I.mode (n + j) x (C.L (-1) y) - (n + j) • I.mode (n - 1 + j) x y = _
    rw [show n - 1 + (j : ℂ) = n + (j : ℂ) - 1 by ring]
    exact (I.L_neg_one_mode (n + j) x y).symm
  have hz (j : ℕ) (hj : K + 1 ≤ j) : I.mode (n + j) x (C.L (-1) y) = 0 := by
    rw [hcombine, hv j (by omega), hv (j + 1) (by omega), map_zero, smul_zero, add_zero]
  have hp : skewPhase r (n - 1) = -skewPhase r n := by
    have h := skewPhase_add_one r (n - 1)
    rw [sub_add_cancel] at h
    linear_combination h
  rw [skewCoefficient_eq_phase_smul_sum D I.mode r n (C.L (-1) y) x hz,
    skewCoefficient_eq_phase_smul_sum D I.mode r (n - 1) y x (d := K + 1)
      (fun j hj => hK j (by omega)), hp]
  simp only [hcombine]
  rw [signedInvFactorial_telescopes _ v K (hv (K + 1) (by omega)), neg_smul,
    neg_smul, smul_neg, neg_neg, smul_comm]

-- Bound the field modes first, then take the supremum of the cutoffs for the surviving inputs.
private theorem modeTruncated_finite_family (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (x : M) (v : ℕ → N) (q : ℕ → ℂ) {e : ℕ}
    (hv : ∀ i, e ≤ i → v i = 0) :
    ∃ d : ℕ, ∀ i j : ℕ, d ≤ j → Y (q i + j) x (v i) = 0 := by
  choose bound hbound using fun i => hY x (v i) (q i)
  refine ⟨(Finset.range e).sup bound, fun i j hj => ?_⟩
  by_cases hi : i < e
  · exact hbound i j (le_trans (Finset.le_sup (f := bound) (Finset.mem_range.mpr hi)) hj)
  · rw [hv i (Nat.le_of_not_gt hi), map_zero]

private theorem skewPhase_reciprocal_mul (r : ℤ) (n : ℂ) :
    skewPhase r n * skewPhase (-r - 1) n = 1 := by
  rw [skewPhase, skewPhase, skewBranch_reciprocal, ← Complex.exp_add]
  rw [show -(n + 1) * skewBranch r + -(n + 1) * -skewBranch r = 0 by ring,
    Complex.exp_zero]

/-! ### Composition of the underlying modes -/

private theorem sum_signedInvFactorial (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), signedInvFactorial j * (((k - j).factorial : ℂ)⁻¹) =
      if k = 0 then 1 else 0 := by
  have hterm (j : ℕ) (hj : j ∈ Finset.range (k + 1)) :
      signedInvFactorial j * (((k - j).factorial : ℂ)⁻¹) =
        (k.factorial : ℂ)⁻¹ * (((-1 : ℤ) ^ j * (k.choose j : ℤ) : ℤ) : ℂ) := by
    have hle : j ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hk : (k.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero k
    have hj₀ : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
    have hsub : ((k - j).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (k - j)
    have hc : (k.choose j : ℂ) * (j.factorial : ℂ) * ((k - j).factorial : ℂ) =
        (k.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
    unfold signedInvFactorial
    push_cast
    field_simp [hk, hj₀, hsub]
    linear_combination -hc
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Int.cast_sum,
    Int.alternating_sum_range_choose]
  split_ifs with h
  · subst k
    simp
  · simp

private theorem sum_skew_triangle (w : ℕ) (T : ℕ → P) :
    ∑ j ∈ Finset.range (w + 1), ∑ i ∈ Finset.range (w - j + 1),
      (signedInvFactorial j * (i.factorial : ℂ)⁻¹) • T (i + j) = T 0 := by
  have hshift (j : ℕ) (hj : j ∈ Finset.range (w + 1)) :
      (∑ i ∈ Finset.range (w - j + 1),
        (signedInvFactorial j * (i.factorial : ℂ)⁻¹) • T (i + j)) =
      ∑ k ∈ Finset.Ico j (w + 1),
        (signedInvFactorial j * ((k - j).factorial : ℂ)⁻¹) • T k := by
    rw [Finset.mem_range] at hj
    rw [Finset.sum_Ico_eq_sum_range, show w + 1 - j = w - j + 1 by omega]
    exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left, add_comm i j]
  rw [Finset.sum_congr rfl hshift]
  rw [Finset.sum_comm' (t' := Finset.range (w + 1)) (s' := fun k => Finset.range (k + 1))
    (fun j k => by simp only [Finset.mem_range, Finset.mem_Ico]; omega)]
  have htotal (k : ℕ) (_ : k ∈ Finset.range (w + 1)) :
      (∑ j ∈ Finset.range (k + 1), (signedInvFactorial j * ((k - j).factorial : ℂ)⁻¹) • T k) =
        (if k = 0 then (1 : ℂ) else 0) • T k := by
    rw [← Finset.sum_smul, sum_signedInvFactorial]
  rw [Finset.sum_congr rfl htotal, Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    simp [hk]
  · simp
private theorem skewMode_skewMode_apply (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P) (hY : ModeTruncated Y)
    (r s : ℤ) (n : ℂ) (x : M) (y : N) :
    skewMode D (skewMode D Y hY r) (skewMode_truncated D Y hY r) s n x y =
      (skewPhase s n * skewPhase r n) • Y n x y := by
  obtain ⟨K, hK⟩ := hY x y n
  let L := D.L (-1)
  let T (j : ℕ) := (L ^ j) (Y (n + j) x y)
  have hshift (i j : ℕ) : n + (i : ℂ) + (j : ℂ) = n + ((i + j : ℕ) : ℂ) := by
    rw [Nat.cast_add, add_assoc]
  have htail (i j : ℕ) (hij : K ≤ i + j) : Y (n + i + j) x y = 0 := by
    exact (hshift i j) ▸ hK (i + j) hij
  have hout (i : ℕ) (hi : K + 1 ≤ i) : skewMode D Y hY r (n + i) y x = 0 := by
    rw [skewMode_apply, skewCoefficient_eq_sum_range D Y r (n + i) y x (d := 0)
      (fun j _ => htail i j (by omega))]
    simp
  rw [skewMode_apply, skewCoefficient_eq_phase_smul_sum D (skewMode D Y hY r) s n x y hout]
  change skewPhase s n • (∑ i ∈ Finset.range (K + 1),
    signedInvFactorial i • (L ^ i) (skewMode D Y hY r (n + i) y x)) = _
  have hinner (i : ℕ) (j : ℕ) :
      signedInvFactorial i • (L ^ i) (skewPhase r (n + i) •
        (signedInvFactorial j • (L ^ j) (Y (n + i + j) x y))) =
      skewPhase r n • ((signedInvFactorial j * (i.factorial : ℂ)⁻¹) • T (i + j)) := by
    rw [skewPhase_add_natCast, map_smul, map_smul, smul_smul, smul_smul, smul_smul,
      ← mul_apply_eq_comp, ← pow_add, hshift]
    congr 1
    unfold signedInvFactorial
    have hs : (-1 : ℂ) ^ i * (-1) ^ i = 1 := by
      rw [← mul_pow]
      norm_num
    linear_combination ((i.factorial : ℂ)⁻¹ * (j.factorial : ℂ)⁻¹ * (-1) ^ j *
      skewPhase r n) * hs
  have hrow (i : ℕ) (_ : i ∈ Finset.range (K + 1)) :
      signedInvFactorial i • (L ^ i) (skewMode D Y hY r (n + i) y x) =
      skewPhase r n • ∑ j ∈ Finset.range (K + 1),
        (signedInvFactorial j * (i.factorial : ℂ)⁻¹) • T (i + j) := by
    rw [skewMode_apply, skewCoefficient_eq_phase_smul_sum D Y r (n + i) y x (d := K + 1)
      (fun j hj => htail i j (by omega)), Finset.smul_sum, map_sum, Finset.smul_sum,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ => hinner i j
  have htriangle (j : ℕ) (hj : j ∈ Finset.range (K + 1)) :
      (∑ i ∈ Finset.range (K + 1), (signedInvFactorial j * (i.factorial : ℂ)⁻¹) • T (i + j)) =
        ∑ i ∈ Finset.range (K - j + 1),
          (signedInvFactorial j * (i.factorial : ℂ)⁻¹) • T (i + j) := by
    rw [Finset.mem_range] at hj
    refine (Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun i _ hi => ?_).symm
    rw [Finset.mem_range] at hi
    change _ • (L ^ (i + j)) (Y (n + ((i + j : ℕ) : ℂ)) x y) = 0
    rw [hK (i + j) (by omega), map_zero, smul_zero]
  rw [Finset.sum_congr rfl hrow, ← Finset.smul_sum, Finset.sum_comm,
    Finset.sum_congr rfl htriangle, sum_skew_triangle, smul_smul]
  simp [T]

private theorem skewMode_reciprocal (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (r : ℤ) :
    skewMode D (skewMode D Y hY r) (skewMode_truncated D Y hY r) (-r - 1) = Y := by
  funext n
  ext x y
  rw [skewMode_skewMode_apply, mul_comm, skewPhase_reciprocal_mul, one_smul]

/-! ### Transforming the commutator and iterate boundaries -/

private theorem skewPhase_add_intCast (r : ℤ) (n : ℂ) (j : ℤ) :
    skewPhase r (n + j) = ((-1 : ℂ) ^ j) * skewPhase r n := by
  rw [skewPhase, skewPhase,
    show -(n + (j : ℂ) + 1) * skewBranch r =
      (j : ℂ) * (-skewBranch r) + -(n + 1) * skewBranch r by ring,
    Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_neg, exp_skewBranch]
  simp

private theorem field_apply_L_neg_one (a : V) (m : ℤ) (z : P) :
    ((D.field a)[[m]]) (D.L (-1) z) =
      D.L (-1) (((D.field a)[[m]]) z) + m • ((D.field a)[[m - 1]]) z := by
  have h := LinearMap.congr_fun (D.lie_L_neg_one_ncoeff_field a m) z
  simp only [Ring.lie_def, LinearMap.sub_apply, mul_apply_eq_comp] at h
  rw [← Int.cast_smul_eq_zsmul ℂ, LinearMap.smul_apply, Int.cast_smul_eq_zsmul, neg_smul] at h
  linear_combination (norm := abel) -h

private def translationCoefficient (m : ℤ) (k j : ℕ) : ℤ :=
  (k.choose j : ℤ) * (j.factorial : ℤ) * Ring.choose m j

private theorem translationCoefficient_succ_succ (m : ℤ) (k j : ℕ) :
    translationCoefficient m (k + 1) (j + 1) =
      translationCoefficient m k (j + 1) + m * translationCoefficient (m - 1) k j := by
  have h := TauCeti.Ring.add_one_mul_choose_add_one m j
  unfold translationCoefficient
  rw [Nat.choose_succ_succ, Nat.factorial_succ]
  push_cast
  linear_combination ((k.choose j : ℤ) * (j.factorial : ℤ)) * h

private theorem field_apply_L_neg_one_pow (a : V) (m : ℤ) (z : P) (k : ℕ) :
    ((D.field a)[[m]]) (((D.L (-1)) ^ k) z) =
      ∑ j ∈ Finset.range (k + 1), translationCoefficient m k j •
        ((D.L (-1)) ^ (k - j)) (((D.field a)[[m - j]]) z) := by
  let L := D.L (-1)
  induction k generalizing m with
  | zero => simp [translationCoefficient]
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, field_apply_L_neg_one D, ih m, ih (m - 1)]
    let F (j : ℕ) := (L ^ (k + 1 - j)) (((D.field a)[[m - j]]) z)
    have hleft :
        L (∑ j ∈ Finset.range (k + 1), translationCoefficient m k j •
          (L ^ (k - j)) (((D.field a)[[m - j]]) z)) =
          ∑ j ∈ Finset.range (k + 2), translationCoefficient m k j • F j := by
      have hz : translationCoefficient m k (k + 1) = 0 := by
        simp [translationCoefficient]
      rw [map_sum, Finset.sum_range_succ _ (k + 1), hz, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hle := Finset.mem_range.mp hj
      rw [map_zsmul]
      unfold F
      rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ', mul_apply_eq_comp]
    have hright :
        m • (∑ j ∈ Finset.range (k + 1), translationCoefficient (m - 1) k j •
          (L ^ (k - j)) (((D.field a)[[m - 1 - j]]) z)) =
          ∑ j ∈ Finset.range (k + 2),
            (if j = 0 then (0 : ℤ) else m * translationCoefficient (m - 1) k (j - 1)) •
              F j := by
      rw [Finset.smul_sum, Finset.sum_range_succ' (fun j =>
        (if j = 0 then (0 : ℤ) else m * translationCoefficient (m - 1) k (j - 1)) • F j)
        (k + 1), ite_eq_left rfl, zero_smul, add_zero]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel, smul_smul, F]
      rw [show k + 1 - (j + 1) = k - j by omega,
        show m - 1 - (j : ℤ) = m - ((j + 1 : ℕ) : ℤ) by push_cast; ring]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← add_smul]
    rcases j with _ | j
    · simp [translationCoefficient, F, L]
    · rw [ite_eq_right (Nat.succ_ne_zero _), Nat.add_sub_cancel, translationCoefficient_succ_succ]

private theorem signedInvFactorial_mul_translationCoefficient (m : ℤ) (i j : ℕ) :
    signedInvFactorial (i + j) * (translationCoefficient m (i + j) j : ℂ) =
      signedInvFactorial i * (((-1 : ℤ) ^ j * Ring.choose m j : ℤ) : ℂ) := by
  have hfac : ((i + j).choose j : ℂ) * (i.factorial : ℂ) * (j.factorial : ℂ) =
      ((i + j).factorial : ℂ) := by exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial i j
  have hi : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
  have hj : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hchoose : ((i + j).choose j : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left j i)).ne'
  unfold signedInvFactorial translationCoefficient
  push_cast
  rw [← hfac, pow_add]
  field_simp [hi, hj, hchoose]

private theorem sum_range_shift_zero {G : Type*} [AddCommMonoid G] (g : ℕ → G) (K j : ℕ)
    (hlo : ∀ i, i < j → g i = 0) (hhi : ∀ i, K ≤ i → g i = 0) :
    (∑ i ∈ Finset.range K, g i) = ∑ i ∈ Finset.range K, g (i + j) := by
  have h₁ := Finset.sum_range_add g j K
  have h₂ := Finset.sum_range_add g K j
  rw [Finset.sum_eq_zero (fun i hi => hlo i (Finset.mem_range.mp hi)), zero_add] at h₁
  rw [Finset.sum_eq_zero (s := Finset.range j) (f := fun i => g (K + i))
    (fun i _ => hhi _ (Nat.le_add_right K i)), add_zero] at h₂
  rw [← h₂, add_comm, h₁]
  exact Finset.sum_congr rfl fun i _ => by rw [add_comm]

private theorem field_apply_signedTranslation_sum (a : V) (m : ℤ)
    (v : ℕ → P) (K : ℕ) (hv : ∀ i, K ≤ i → v i = 0) :
    ((D.field a)[[m]]) (∑ i ∈ Finset.range K,
      signedInvFactorial i • ((D.L (-1)) ^ i) (v i)) =
      ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        (signedInvFactorial i * (((-1 : ℤ) ^ j * Ring.choose m j : ℤ) : ℂ)) •
          ((D.L (-1)) ^ i) (((D.field a)[[m - j]]) (v (i + j))) := by
  let L := D.L (-1)
  let g (j i : ℕ) := (signedInvFactorial i * (translationCoefficient m i j : ℂ)) •
    (L ^ (i - j)) (((D.field a)[[m - j]]) (v i))
  have hz (i j : ℕ) (hij : i < j) : g j i = 0 := by
    simp [g, translationCoefficient, Nat.choose_eq_zero_of_lt hij]
  have hrow (i : ℕ) (hi : i ∈ Finset.range K) :
      ((D.field a)[[m]]) (signedInvFactorial i • (L ^ i) (v i)) =
        ∑ j ∈ Finset.range K, g j i := by
    have hi' : i + 1 ≤ K := Finset.mem_range.mp hi
    rw [map_smul, field_apply_L_neg_one_pow D, Finset.smul_sum,
      ← Finset.sum_subset (Finset.range_subset_range.mpr hi')
        (fun j _ hj => hz i j (by simpa using hj))]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  rw [map_sum, Finset.sum_congr rfl hrow, Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [sum_range_shift_zero (g j) K j (fun i hi => hz i j hi)
    (fun i hi => by simp [g, hv i hi])]
  refine Finset.sum_congr rfl fun i _ => ?_
  dsimp only [g]
  rw [signedInvFactorial_mul_translationCoefficient, Nat.add_sub_cancel]

-- A triangular system with eventual vanishing is determined by its degree-zero coefficient.
private theorem eq_zero_of_signedTranslation_finsum (L : Module.End ℂ P)
    (v : ℕ → P) (K : ℕ) (hv : ∀ i, K ≤ i → v i = 0)
    (h : ∀ i, (∑ᶠ j : ℕ, signedInvFactorial j • (L ^ j) (v (i + j))) = 0) :
    v 0 = 0 := by
  have key (d : ℕ) : ∀ i, K ≤ i + d → v i = 0 := by
    induction d with
    | zero => simpa using hv
    | succ d ih =>
      intro i hi
      have he := h i
      rw [finsum_eq_single _ 0 (fun j hj => by
        rw [ih (i + j) (by omega), map_zero, smul_zero])] at he
      simpa [signedInvFactorial] using he
  exact key K 0 (by omega)

variable (B C)

private noncomputable def commutatorDefect (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) : P :=
  ((D.field a)[[m]]) (Y q x y) - Y q x (((C.field a)[[m]]) y) -
    ∑ᶠ i : ℕ, Ring.choose m i • Y (m + q - i) (((B.field a)[[(i : ℤ)]]) x) y

private noncomputable def iterateDefect (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) : P :=
  (∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose m i) •
    (((D.field a)[[m - i]]) (Y (q + i) x y) -
      (m.negOnePow : ℤ) • Y (m + q - i) x (((C.field a)[[(i : ℤ)]]) y))) -
    Y q (((B.field a)[[m]]) x) y

private theorem iterateDefect_eventually_zero (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) :
    ∃ K : ℕ, ∀ j : ℕ, K ≤ j → iterateDefect B C D Y a x y m (q + j) = 0 := by
  obtain ⟨d, hd⟩ := hY x y q
  obtain ⟨e, he⟩ := hY (((B.field a)[[m]]) x) y q
  obtain ⟨b, hb⟩ := (C.field a).exists_forall_ncoeff_add_apply_eq_zero y 0
  obtain ⟨f, hf⟩ := modeTruncated_finite_family Y hY x
    (fun i => ((C.field a)[[(i : ℤ)]]) y) (fun i => (m : ℂ) + q - i)
    (fun i hi => by simpa only [zero_add] using hb i hi)
  refine ⟨max d (max e f), fun j hj => ?_⟩
  rw [iterateDefect, he j (by omega), sub_zero]
  apply finsum_eq_zero_of_forall_eq_zero
  intro i
  have hleft : Y (q + j + i) x y = 0 := by
    rw [add_assoc, ← Nat.cast_add]
    exact hd (j + i) (by omega)
  have hright : Y (m + (q + j) - i) x (((C.field a)[[(i : ℤ)]]) y) = 0 := by
    rw [show (m : ℂ) + (q + j) - i = (m : ℂ) + q - i + j by ring]
    exact hf i j (by omega)
  rw [hleft, hright, map_zero, smul_zero, sub_zero, smul_zero]

private theorem commutatorDefect_eq_zero (I : IntertwiningOperator B C D)
    (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) :
    commutatorDefect B C D I.mode a x y m q = 0 :=
  sub_eq_zero.mpr (I.ncoeff_field_mode_sub_eq_finsum a x y m q)

private theorem iterateDefect_eq_zero (I : IntertwiningOperator B C D)
    (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) :
    iterateDefect B C D I.mode a x y m q = 0 :=
  sub_eq_zero.mpr (I.mode_ncoeff_field_eq_finsum a x y m q).symm

private theorem skewPhase_int_add_sub_nat (r m : ℤ) (q : ℂ) (i : ℕ) :
    skewPhase r (m + q - i) = ((m.negOnePow : ℤ) : ℂ) * (-1) ^ i * skewPhase r q := by
  rw [show (m : ℂ) + q - i = q + ((m - (i : ℤ) : ℤ) : ℂ) by push_cast; ring,
    skewPhase_add_intCast, ← Int.cast_negOnePow, Int.negOnePow_sub, Units.val_mul,
    Int.cast_mul, Int.cast_negOnePow_natCast]

private theorem iterateDefect_eq_sum_range (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) (K : ℕ)
    (hY : ∀ i, K ≤ i → Y (q + i) x y = 0)
    (hC : ∀ i : ℕ, K ≤ i → ((C.field a)[[(i : ℤ)]]) y = 0) :
    iterateDefect B C D Y a x y m q =
      (∑ i ∈ Finset.range K, ((-1 : ℤ) ^ i * Ring.choose m i) •
        (((D.field a)[[m - i]]) (Y (q + i) x y) -
          (m.negOnePow : ℤ) • Y (m + q - i) x (((C.field a)[[(i : ℤ)]]) y))) -
      Y q (((B.field a)[[m]]) x) y := by
  unfold iterateDefect
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi => by
    simp [hY i hi, hC i hi] ]

private theorem commutatorDefect_eq_sum_range (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) (K : ℕ)
    (hB : ∀ i : ℕ, K ≤ i → ((B.field a)[[(i : ℤ)]]) x = 0) :
    commutatorDefect B C D Y a x y m q =
      ((D.field a)[[m]]) (Y q x y) - Y q x (((C.field a)[[m]]) y) -
        ∑ i ∈ Finset.range K, Ring.choose m i • Y (m + q - i) (((B.field a)[[(i : ℤ)]]) x) y := by
  unfold commutatorDefect
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) fun i hi => by simp [hB i hi] ]

private theorem choose_smul_skewPhase (r m : ℤ) (q : ℂ) (j : ℕ) (z : P) :
    Ring.choose m j • (skewPhase r (m + q - j) • z) =
      skewPhase r q • (((-1 : ℤ) ^ j * Ring.choose m j) • (m.negOnePow : ℤ) • z) := by
  simp only [← Int.cast_smul_eq_zsmul ℂ, skewPhase_int_add_sub_nat, Int.cast_mul,
    Int.cast_pow, Int.cast_neg, Int.cast_one, smul_smul]
  congr 1
  ring

private noncomputable def signedTranslation (i : ℕ) : Module.End ℂ P :=
  signedInvFactorial i • (D.L (-1)) ^ i

private theorem field_apply_skewMode_eq_sum (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (r : ℤ) (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) (K : ℕ)
    (hK : ∀ i, K ≤ i → Y (q + i) x y = 0) :
    ((D.field a)[[m]]) (skewMode D Y hY r q y x) =
      skewPhase r q • (∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        ((-1 : ℤ) ^ j * Ring.choose m j) • signedTranslation D i
          (((D.field a)[[m - j]]) (Y (q + ((i + j : ℕ) : ℂ)) x y))) := by
  rw [skewMode_apply, skewCoefficient_eq_phase_smul_sum D Y r q y x hK, map_smul,
    field_apply_signedTranslation_sum D a m _ K hK]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  simp only [signedTranslation, LinearMap.smul_apply, ← Int.cast_smul_eq_zsmul ℂ, smul_smul]
  rw [mul_comm]

private theorem sum_skewMode_field_input (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (r : ℤ) (x : M) (v : ℕ → N) (m : ℤ) (q : ℂ) (K : ℕ)
    (hK : ∀ j i : ℕ, K ≤ i → Y (m + q - j + i) x (v j) = 0) :
    (∑ j ∈ Finset.range K, Ring.choose m j • skewMode D Y hY r (m + q - j) (v j) x) =
      skewPhase r q • ∑ i ∈ Finset.range K, ∑ j ∈ Finset.range K,
        ((-1 : ℤ) ^ j * Ring.choose m j) • (m.negOnePow : ℤ) • signedTranslation D i
          (Y (m + q - j + i) x (v j)) := by
  rw [Finset.sum_comm, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [skewMode_apply, skewCoefficient_eq_phase_smul_sum D Y r (m + q - j) _ x (hK j),
    choose_smul_skewPhase r m q j, Finset.smul_sum]
  congr 1
  simp only [Finset.smul_sum, signedTranslation, LinearMap.smul_apply]

private theorem commutatorDefect_skewMode (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (r : ℤ) (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) :
    commutatorDefect C B D (skewMode D Y hY r) a y x m q =
      skewPhase r q • ∑ᶠ i : ℕ, signedTranslation D i (iterateDefect B C D Y a x y m (q + i)) := by
  obtain ⟨d, hd⟩ := hY x y q
  obtain ⟨e, he⟩ := hY (((B.field a)[[m]]) x) y q
  obtain ⟨b, hb⟩ := (C.field a).exists_forall_ncoeff_add_apply_eq_zero y 0
  obtain ⟨f, hf⟩ := modeTruncated_finite_family Y hY x (fun j => ((C.field a)[[(j : ℤ)]]) y)
    (fun j => (m : ℂ) + q - j) (fun j hj => by simpa only [zero_add] using hb j hj)
  obtain ⟨g, hg⟩ := iterateDefect_eventually_zero B C D Y hY a x y m q
  let K := max d (max e (max b (max f g)))
  have hv (i : ℕ) (hi : K ≤ i) : Y (q + i) x y = 0 := hd i (by dsimp [K] at hi; omega)
  have hw (i : ℕ) (hi : K ≤ i) : Y (q + i) (((B.field a)[[m]]) x) y = 0 :=
    he i (by dsimp [K] at hi; omega)
  have hu (j i : ℕ) (hi : K ≤ i) : Y (m + q - j + i) x (((C.field a)[[(j : ℤ)]]) y) = 0 :=
    hf j i (by dsimp [K] at hi; omega)
  have hc (j : ℕ) (hj : K ≤ j) : ((C.field a)[[(j : ℤ)]]) y = 0 := by
    simpa only [zero_add] using hb j (by dsimp [K] at hj; omega)
  have ht (i : ℕ) (hi : K ≤ i) : iterateDefect B C D Y a x y m (q + i) = 0 :=
    hg i (by dsimp [K] at hi; omega)
  let χ (j : ℕ) := (-1 : ℤ) ^ j * Ring.choose m j
  let ε : ℤ := m.negOnePow
  let v (i j : ℕ) := ((D.field a)[[m - j]]) (Y (q + ((i + j : ℕ) : ℂ)) x y)
  let u (i j : ℕ) := Y (m + q - j + i) x (((C.field a)[[(j : ℤ)]]) y)
  let w (i : ℕ) := Y (q + i) (((B.field a)[[m]]) x) y
  have hfinite (i : ℕ) : iterateDefect B C D Y a x y m (q + i) =
      (∑ j ∈ Finset.range K, χ j • (v i j - ε • u i j)) - w i := by
    rw [iterateDefect_eq_sum_range B C D Y a x y m (q + i) K
      (fun j hj => by rw [add_assoc, ← Nat.cast_add]; exact hv (i + j) (by omega)) hc]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [v, u, χ, ε]
    rw [Nat.cast_add, show q + ((i : ℂ) + (j : ℂ)) = q + i + j by ring,
      show (m : ℂ) + (q + i) - j = m + q - j + i by ring]
  have htrans (i : ℕ) (_ : i ∈ Finset.range K) :
      signedTranslation D i (iterateDefect B C D Y a x y m (q + i)) =
        (∑ j ∈ Finset.range K, χ j • signedTranslation D i (v i j)) -
          (∑ j ∈ Finset.range K, χ j • ε • signedTranslation D i (u i j)) -
          signedTranslation D i (w i) := by
    simp only [hfinite, map_sub, map_sum, map_zsmul, smul_sub, Finset.sum_sub_distrib]
  rw [commutatorDefect_eq_sum_range C B D _ a y x m q K hc,
    TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) (fun i hi => by rw [ht i hi, map_zero]),
    Finset.sum_congr rfl htrans, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hsecond : skewMode D Y hY r q y (((B.field a)[[m]]) x) =
      skewPhase r q • ∑ i ∈ Finset.range K, signedTranslation D i (w i) := by
    rw [skewMode_apply, skewCoefficient_eq_phase_smul_sum D Y r q y _ hw]
    rfl
  rw [field_apply_skewMode_eq_sum D Y hY r a x y m q K hv, hsecond,
    sum_skewMode_field_input D Y hY r x (fun j => ((C.field a)[[(j : ℤ)]]) y) m q K hu]
  dsimp only [χ, ε, v, u]
  simp only [smul_sub]
  abel

private theorem commutatorDefect_skewMode_eq_zero (I : IntertwiningOperator B C D)
    (r : ℤ) (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) :
    commutatorDefect C B D (skewMode D I.mode I.exists_forall_mode_add_eq_zero r) a y x m q =
      0 := by
  rw [commutatorDefect_skewMode B C D]
  rw [finsum_eq_zero_of_forall_eq_zero (fun i => by
    rw [iterateDefect_eq_zero B C D I, map_zero]), smul_zero]

private theorem iterateDefect_eq_zero_of_skew_commutator (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (r : ℤ) (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ)
    (h : ∀ p, commutatorDefect C B D (skewMode D Y hY r) a y x m p = 0) :
    iterateDefect B C D Y a x y m q = 0 := by
  obtain ⟨K, hK⟩ := iterateDefect_eventually_zero B C D Y hY a x y m q
  let v (i : ℕ) := iterateDefect B C D Y a x y m (q + i)
  have htail (i : ℕ) :
      (∑ᶠ j : ℕ, signedInvFactorial j • ((D.L (-1)) ^ j) (v (i + j))) = 0 := by
    have hz := h (q + i)
    rw [commutatorDefect_skewMode B C D] at hz
    have hphase : skewPhase r (q + i) ≠ 0 := Complex.exp_ne_zero _
    have hz' := (smul_eq_zero.mp hz).resolve_left hphase
    simpa only [signedTranslation, LinearMap.smul_apply, v, Nat.cast_add, add_assoc] using hz'
  simpa only [v, Nat.cast_zero, add_zero] using
    eq_zero_of_signedTranslation_finsum (D.L (-1)) v K hK htail

private theorem iterateDefect_skewMode_eq_zero (I : IntertwiningOperator B C D)
    (r : ℤ) (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) :
    iterateDefect C B D (skewMode D I.mode I.exists_forall_mode_add_eq_zero r) a y x m q =
      0 := by
  apply iterateDefect_eq_zero_of_skew_commutator C B D _
    (skewMode_truncated D I.mode I.exists_forall_mode_add_eq_zero r) (-r - 1)
  intro p
  rw [skewMode_reciprocal]
  exact commutatorDefect_eq_zero B C D I a x y m p

/-! ### Recovering Jacobi on each integral translate of a complex index -/

private noncomputable def jacobiModeSum {G : Type*} [AddCommGroup G] (s n : ℤ) (v : ℕ → G) : G :=
  ∑ᶠ i : ℕ, (s ^ i * Ring.choose n i) • v i

private theorem jacobiModeSum_neg_add_one {G : Type*} [AddCommGroup G]
    (n : ℤ) (v : ℕ → G) (K : ℕ) (hK : ∀ i, K ≤ i → v i = 0) :
    jacobiModeSum (-1) (n + 1) v =
      jacobiModeSum (-1) n v - jacobiModeSum (-1) n (fun i => v (i + 1)) := by
  have hv := TauCeti.hasFiniteSupport_of_forall_eq_zero K hK
  have h := hv.finsum_neg_one_pow_mul_ringChoose_smul n
  unfold jacobiModeSum
  linear_combination (norm := abel) -h

private theorem jacobiModeSum_pos_add_one {G : Type*} [AddCommGroup G]
    (m : ℤ) (v : ℕ → G) (K : ℕ) (hK : ∀ i, K ≤ i → v i = 0) :
    jacobiModeSum 1 (m + 1) v =
      jacobiModeSum 1 m v + jacobiModeSum 1 m (fun i => v (i + 1)) := by
  simpa only [jacobiModeSum, one_pow, one_mul] using
    (TauCeti.hasFiniteSupport_of_forall_eq_zero K hK).finsum_ringChoose_add_one_smul m

private noncomputable def jacobiOrderedFirst (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) : P :=
  jacobiModeSum (-1) n (fun i => ((D.field a)[[m + n - i]]) (Y (q + i) x y))

private noncomputable def jacobiOrderedSecond (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) : P :=
  jacobiModeSum (-1) n (fun i => Y (n + q - i) x (((C.field a)[[m + i]]) y))

private noncomputable def jacobiProduct (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) : P :=
  jacobiModeSum 1 m (fun i => Y (m + q - i) (((B.field a)[[n + i]]) x) y)

private theorem jacobiOrderedFirst_rec (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) :
    jacobiOrderedFirst D Y a x y m (n + 1) q =
      jacobiOrderedFirst D Y a x y (m + 1) n q - jacobiOrderedFirst D Y a x y m n (q + 1) := by
  obtain ⟨K, hK⟩ := hY x y q
  unfold jacobiOrderedFirst
  rw [jacobiModeSum_neg_add_one n _ K (fun i hi => by rw [hK i hi, map_zero])]
  congr 2
  · funext i
    rw [show m + (n + 1) - (i : ℤ) = m + 1 + n - i by ring]
  · funext i
    rw [show m + (n + 1) - ((i + 1 : ℕ) : ℤ) = m + n - i by push_cast; ring,
      show q + ((i + 1 : ℕ) : ℂ) = q + 1 + i by push_cast; ring]

private theorem jacobiOrderedSecond_rec (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) :
    jacobiOrderedSecond C Y a x y m (n + 1) q =
      jacobiOrderedSecond C Y a x y m n (q + 1) - jacobiOrderedSecond C Y a x y (m + 1) n q := by
  obtain ⟨K, hK⟩ := (C.field a).exists_forall_ncoeff_add_apply_eq_zero y m
  unfold jacobiOrderedSecond
  rw [jacobiModeSum_neg_add_one n _ K (fun i hi => by rw [hK i hi, map_zero])]
  congr 2
  · funext i
    rw [show ((n + 1 : ℤ) : ℂ) + q - i = n + (q + 1) - i by push_cast; ring]
  · funext i
    rw [show ((n + 1 : ℤ) : ℂ) + q - ((i + 1 : ℕ) : ℂ) = n + q - i by push_cast; ring,
      show m + ((i + 1 : ℕ) : ℤ) = m + 1 + i by push_cast; ring]

private theorem jacobiProduct_rec (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) :
    jacobiProduct B Y a x y (m + 1) n q =
      jacobiProduct B Y a x y m n (q + 1) + jacobiProduct B Y a x y m (n + 1) q := by
  obtain ⟨K, hK⟩ := (B.field a).exists_forall_ncoeff_add_apply_eq_zero x n
  unfold jacobiProduct
  rw [jacobiModeSum_pos_add_one m _ K (fun i hi => by rw [hK i hi, map_zero, LinearMap.zero_apply])]
  congr 2
  · funext i
    rw [show ((m + 1 : ℤ) : ℂ) + q - i = m + (q + 1) - i by push_cast; ring]
  · funext i
    rw [show ((m + 1 : ℤ) : ℂ) + q - ((i + 1 : ℕ) : ℂ) = m + q - i by push_cast; ring,
      show n + ((i + 1 : ℕ) : ℤ) = n + 1 + i by push_cast; ring]

private noncomputable def jacobiDefect (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) : P :=
  jacobiOrderedFirst D Y a x y m n q -
    (n.negOnePow : ℤ) • jacobiOrderedSecond C Y a x y m n q -
    jacobiProduct B Y a x y m n q

private theorem jacobiDefect_eq_native (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) :
    jacobiDefect B C D Y a x y m n q =
      (∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field a)[[m + n - i]]) (Y (q + i) x y) -
          (n.negOnePow : ℤ) • Y (n + q - i) x (((C.field a)[[m + i]]) y))) -
      ∑ᶠ i : ℕ, Ring.choose m i • Y (m + q - i) (((B.field a)[[n + i]]) x) y := by
  obtain ⟨d, hd⟩ := hY x y q
  obtain ⟨e, he⟩ := (C.field a).exists_forall_ncoeff_add_apply_eq_zero y m
  let w (i : ℕ) := (-1 : ℤ) ^ i * Ring.choose n i
  let u (i : ℕ) := w i • ((D.field a)[[m + n - i]]) (Y (q + i) x y)
  let v (i : ℕ) := w i • Y (n + q - i) x (((C.field a)[[m + i]]) y)
  let s : ℤ := n.negOnePow
  have hu : Function.HasFiniteSupport u :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero d fun i hi => by simp [u, hd i hi]
  have hv : Function.HasFiniteSupport v :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero e fun i hi => by simp [v, he i hi]
  have hs : Function.HasFiniteSupport (fun i => s • v i) :=
    TauCeti.hasFiniteSupport_of_forall_eq_zero e fun i hi => by simp [v, he i hi]
  simp only [jacobiDefect, jacobiOrderedFirst, jacobiOrderedSecond, jacobiProduct, jacobiModeSum,
    one_pow, one_mul]
  change ((∑ᶠ i, u i) - s • ∑ᶠ i, v i) - _ = _
  rw [smul_finsum' _ hv, ← finsum_sub_distrib hu hs]
  congr 1
  refine finsum_congr fun i => ?_
  dsimp only [u, v, w, s]
  rw [smul_sub, smul_comm (n.negOnePow : ℤ)]

private theorem jacobiDefect_rec (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) :
    jacobiDefect B C D Y a x y (m + 1) n q =
      jacobiDefect B C D Y a x y m n (q + 1) + jacobiDefect B C D Y a x y m (n + 1) q := by
  simp only [jacobiDefect, jacobiOrderedFirst_rec D Y hY, jacobiOrderedSecond_rec C Y,
    jacobiProduct_rec B Y, Int.negOnePow_succ, Units.val_neg, neg_smul, smul_sub]
  abel

private theorem jacobiDefect_zero_first (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (a : V) (x : M) (y : N) (n : ℤ) (q : ℂ) :
    jacobiDefect B C D Y a x y 0 n q = iterateDefect B C D Y a x y n q := by
  rw [jacobiDefect_eq_native B C D Y hY, TauCeti.Ring.finsum_choose_zero_smul]
  simp [iterateDefect]

private theorem jacobiDefect_zero_second (Y : ℂ → M →ₗ[ℂ] N →ₗ[ℂ] P)
    (hY : ModeTruncated Y) (a : V) (x : M) (y : N) (m : ℤ) (q : ℂ) :
    jacobiDefect B C D Y a x y m 0 q = commutatorDefect B C D Y a x y m q := by
  rw [jacobiDefect_eq_native B C D Y hY, TauCeti.Ring.finsum_choose_zero_mul_smul]
  simp [commutatorDefect]

private theorem skewMode_jacobiDefect_eq_zero (I : IntertwiningOperator B C D)
    (r : ℤ) (a : V) (x : M) (y : N) (m n : ℤ) (q : ℂ) :
    jacobiDefect C B D (skewMode D I.mode I.exists_forall_mode_add_eq_zero r) a y x m n q = 0 := by
  let Y := skewMode D I.mode I.exists_forall_mode_add_eq_zero r
  have hY : ModeTruncated Y := skewMode_truncated D I.mode I.exists_forall_mode_add_eq_zero r
  let S (p k : ℤ) (j : ℤ) := jacobiDefect C B D Y a y x p k (q + j)
  have hzero := TauCeti.eq_zero_of_pascal_recurrence S
    (fun p k j => by
      dsimp only [S]
      rw [jacobiDefect_rec C B D Y hY,
        show q + ((j + 1 : ℤ) : ℂ) = q + (j : ℂ) + 1 by push_cast; ring])
    (fun k j => by
      dsimp only [S]
      rw [jacobiDefect_zero_first C B D Y hY]
      exact iterateDefect_skewMode_eq_zero B C D I r a x y k (q + j))
    (fun p j => by
      dsimp only [S]
      rw [jacobiDefect_zero_second C B D Y hY]
      exact commutatorDefect_skewMode_eq_zero B C D I r a x y p (q + j))
    m n 0
  simpa only [S, Int.cast_zero, add_zero] using hzero

variable {B C D}

/-! ### The branch-sensitive linear equivalence -/

/-- Exchange the two inputs using branch r of the half-turn and output translation. -/
noncomputable def skew (I : IntertwiningOperator B C D) (r : ℤ) : IntertwiningOperator C B D where
  mode := skewMode D I.mode I.exists_forall_mode_add_eq_zero r
  exists_forall_mode_add_eq_zero := skewMode_truncated D I.mode I.exists_forall_mode_add_eq_zero r
  mode_L_neg_one q y x := by
    simp only [skewMode_apply, skewCoefficient_L_neg_one]
  jacobi a y x m n q := by
    have hY := skewMode_truncated D I.mode I.exists_forall_mode_add_eq_zero r
    have h := skewMode_jacobiDefect_eq_zero B C D I r a x y m n q
    rw [jacobiDefect_eq_native C B D _ hY] at h
    exact (sub_eq_zero.mp h).symm

/-- The modes of skew are the translated divided powers with the full complex branch phase. -/
theorem skew_mode_apply (I : IntertwiningOperator B C D) (r : ℤ) (q : ℂ) (y : N) (x : M) :
    (I.skew r).mode q y x =
      ∑ᶠ j : ℕ, ((j.factorial : ℂ)⁻¹ * skewPhase r (q + j)) •
        ((D.L (-1)) ^ j) (I.mode (q + j) x y) := by
  rfl

/-- The same skew coefficient is obtained with every valid cutoff for the fixed inputs. -/
theorem skew_mode_eq_sum_range (I : IntertwiningOperator B C D) (r : ℤ) (q : ℂ)
    (y : N) (x : M) {K : ℕ} (hK : ∀ j, K ≤ j → I.mode (q + j) x y = 0) :
    (I.skew r).mode q y x = ∑ j ∈ Finset.range K,
      ((j.factorial : ℂ)⁻¹ * skewPhase r (q + j)) • ((D.L (-1)) ^ j) (I.mode (q + j) x y) :=
  skewCoefficient_eq_sum_range D I.mode r q y x hK

/-- The phase for two successive exchanges retains the dependence on the complex mode index. -/
theorem skew_skew_mode_apply (I : IntertwiningOperator B C D) (r s : ℤ)
    (q : ℂ) (x : M) (y : N) :
    ((I.skew r).skew s).mode q x y =
      Complex.exp (-((2 * Real.pi : ℝ) : ℂ) * ((r : ℂ) + s + 1) * (q + 1) * Complex.I) •
        I.mode q x y := by
  change skewMode D (skewMode D I.mode I.exists_forall_mode_add_eq_zero r)
    (skewMode_truncated D I.mode I.exists_forall_mode_add_eq_zero r) s q x y = _
  rw [skewMode_skewMode_apply, mul_comm, skewPhase_mul]

/-- Exchange on the reciprocal branch undoes the original exchange. -/
@[simp]
theorem skew_skew_reciprocal (I : IntertwiningOperator B C D) (r : ℤ) :
    (I.skew r).skew (-r - 1) = I := by
  apply mode_injective
  change skewMode D (skewMode D I.mode I.exists_forall_mode_add_eq_zero r)
    (skewMode_truncated D I.mode I.exists_forall_mode_add_eq_zero r) (-r - 1) = I.mode
  exact skewMode_reciprocal D I.mode I.exists_forall_mode_add_eq_zero r

private theorem skew_add (I J : IntertwiningOperator B C D) (r : ℤ) :
    (I + J).skew r = I.skew r + J.skew r := by
  apply mode_injective
  refine funext fun q => LinearMap.ext fun y => LinearMap.ext fun x => ?_
  simp only [mode_add, Pi.add_apply, LinearMap.add_apply]
  change (∑ᶠ j : ℕ, skewSummand D (I + J).mode r q y x j) =
    (∑ᶠ j : ℕ, skewSummand D I.mode r q y x j) + ∑ᶠ j : ℕ, skewSummand D J.mode r q y x j
  rw [← finsum_add_distrib
    (finite_skewSummand D I.mode I.exists_forall_mode_add_eq_zero r q y x)
    (finite_skewSummand D J.mode J.exists_forall_mode_add_eq_zero r q y x)]
  exact finsum_congr fun j => by
    simp only [skewSummand, mode_add, Pi.add_apply, LinearMap.add_apply, map_add, smul_add]

private theorem skew_smul (c : ℂ) (I : IntertwiningOperator B C D) (r : ℤ) :
    (c • I).skew r = c • I.skew r := by
  apply mode_injective
  refine funext fun q => LinearMap.ext fun y => LinearMap.ext fun x => ?_
  simp only [mode_smul, Pi.smul_apply, LinearMap.smul_apply]
  change (∑ᶠ j : ℕ, skewSummand D (c • I).mode r q y x j) =
    c • ∑ᶠ j : ℕ, skewSummand D I.mode r q y x j
  rw [smul_finsum' _ (finite_skewSummand D I.mode I.exists_forall_mode_add_eq_zero r q y x)]
  exact finsum_congr fun j => by
    simp only [skewSummand, mode_smul, Pi.smul_apply, LinearMap.smul_apply, map_smul]
    exact smul_comm _ _ _

variable (B C D) in
/-- Branch-sensitive skew is a linear equivalence with inverse on the reciprocal branch. -/
noncomputable def skewLinearEquiv (r : ℤ) :
    IntertwiningOperator B C D ≃ₗ[ℂ] IntertwiningOperator C B D where
  toFun I := I.skew r
  invFun I := I.skew (-r - 1)
  left_inv I := I.skew_skew_reciprocal r
  right_inv I := by
    simpa only [show -(-r - 1) - 1 = r by omega] using I.skew_skew_reciprocal (-r - 1)
  map_add' I J := skew_add I J r
  map_smul' c I := skew_smul c I r

/-- The linear equivalence applies the coefficient-wise skew construction. -/
@[simp]
theorem skewLinearEquiv_apply (r : ℤ) (I : IntertwiningOperator B C D) :
    skewLinearEquiv B C D r I = I.skew r := by rfl

/-- The inverse linear equivalence uses the reciprocal branch. -/
@[simp]
theorem skewLinearEquiv_symm_apply (r : ℤ) (I : IntertwiningOperator C B D) :
    (skewLinearEquiv B C D r).symm I = I.skew (-r - 1) := by rfl

section Naturality

variable {M' N' P' : Type*} [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup N'] [Module ℂ N'] [AddCommGroup P'] [Module ℂ P']
  {B' : A.WeakModule M'} {C' : A.WeakModule N'} {D' : A.WeakModule P'}

private theorem map_translation_pow (h : Hom D D') (j : ℕ) (z : P) :
    h (((D.L (-1)) ^ j) z) = ((D'.L (-1)) ^ j) (h z) := by
  induction j with
  | zero => simp
  | succ j ih => rw [pow_succ', mul_apply_eq_comp, h.map_L_apply, ih,
      pow_succ', mul_apply_eq_comp]

/-- Skew commutes with transport along both input morphisms and the output morphism. -/
theorem skew_map (I : IntertwiningOperator B C D) (f : Hom B' B) (g : Hom C' C)
    (h : Hom D D') (r : ℤ) : (I.map f g h).skew r = (I.skew r).map g f h := by
  apply mode_injective
  refine funext fun q => LinearMap.ext fun y => LinearMap.ext fun x => ?_
  rw [mode_map_apply]
  change skewCoefficient D' (I.map f g h).mode r q y x =
    h.toLinearMap (skewCoefficient D I.mode r q (g y) (f x))
  unfold skewCoefficient
  rw [map_finsum h.toLinearMap
    (finite_skewSummand D I.mode I.exists_forall_mode_add_eq_zero r q (g y) (f x))]
  refine finsum_congr fun j => ?_
  simp only [skewSummand, mode_map_apply, map_smul]
  congr 1
  exact (map_translation_pow h j (I.mode (q + j) (f x) (g y))).symm

end Naturality

/-- Skew modes have the same weight shift, with the weights of the input vectors exchanged. -/
theorem skew_mode_mem_weightSpace (I : IntertwiningOperator B C D) (r : ℤ) (q : ℂ)
    {α β : ℂ} {x : M} {y : N} (hx : x ∈ B.weightSpace α) (hy : y ∈ C.weightSpace β) :
    (I.skew r).mode q y x ∈ D.weightSpace (α + β - q - 1) := by
  simpa only [add_comm β α] using (I.skew r).mode_mem_weightSpace hy hx q

section Vacuum

variable [HasUniqueDiv V]

/-- Skew of the module state-field operator evaluated on the vacuum gives divided translations. -/
theorem skew_toIntertwiningOperator_mode_vacuum (r : ℤ) (j : ℕ) (x : M) :
    (B.toIntertwiningOperator.skew r).mode (-1 - (j : ℂ)) x A.vacuum =
      (j.factorial : ℂ)⁻¹ • ((B.L (-1)) ^ j) x := by
  rw [skew_mode_apply, finsum_eq_single _ j]
  · rw [show (-1 : ℂ) - j + j = -1 by ring, B.toIntertwiningOperator_mode_neg_one_vacuum]
    simp [skewPhase]
  · intro i hi
    have hmode : (-1 : ℂ) - (j : ℂ) + (i : ℂ) ≠ -1 := by
      intro h
      apply hi
      have hcast : (i : ℂ) = (j : ℂ) := by linear_combination h
      exact_mod_cast hcast
    rw [B.toIntertwiningOperator.mode_vacuum_eq_zero_of_ne hmode,
      LinearMap.zero_apply, map_zero, smul_zero]

/-- The skewed state-field vacuum coefficient vanishes at every other complex mode. -/
theorem skew_toIntertwiningOperator_mode_vacuum_eq_zero (r : ℤ) (q : ℂ) (x : M)
    (hq : ∀ j : ℕ, q + j ≠ -1) :
    (B.toIntertwiningOperator.skew r).mode q x A.vacuum = 0 := by
  rw [skew_mode_apply]
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  rw [B.toIntertwiningOperator.mode_vacuum_eq_zero_of_ne (hq j),
    LinearMap.zero_apply, map_zero, smul_zero]

end Vacuum

end TauCeti.FormalVertexAxioms.WeakModule.IntertwiningOperator

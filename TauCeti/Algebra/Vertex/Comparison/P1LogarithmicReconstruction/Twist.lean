/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.NegOnePow
import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.LocalizedAction
import TauCeti.Algebra.Vertex.Module.Identities
import TauCeti.Algebra.Vertex.SkewSymmetry
import TauCeti.RingTheory.Binomial

/-!
# P(1) compatible logarithmic reconstruction: Twist

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- The double opposite-coordinate action on the full tensor dual, following Fedor K. Popov's
PzTensorTauHat in the Apache-2.0 Popov–Rastelli Lean_VOA. -/

public section

noncomputable section

open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- The nested opposite-coordinate action uses the two actual bounded-below state towers. -/
theorem oppositeModeAt_comp_apply (p q : ℤ) {u v : V} (hu : u ∈ A.grading p)
    (hv : v ∈ A.grading q) (k₁ k₂ : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    oppositeModeAt B C p u k₁ (oppositeModeAt B C q v k₂ f) =
      (-1 : ℂ) ^ (p + q) •
        ∑ b ∈ Finset.range ((q - A.grading_bounded_below.choose + 1).toNat),
        ∑ a ∈ Finset.range ((p - A.grading_bounded_below.choose + 1).toNat),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) •
            coproductDual B C ((A.L 1 ^ a) u) (2 * p - k₁ - 2 - a)
              (coproductDual B C ((A.L 1 ^ b) v) (2 * q - k₂ - 2 - b) f) := by
  rw [oppositeModeAt_bounded B C p hu, oppositeModeAt_bounded B C q hv]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  rw [zpow_add₀ (show (-1 : ℂ) ≠ 0 by norm_num)]
  congr 1
  ring


private theorem raw_reversed_summand_finite (u v : V) (l r s : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hu : RhoTruncated B C u f)
    (hv : RhoTruncated B C v f) :
    (fun i : ℤ ↦ localizationSigned l i •
      (coproductDual B C u (r + i) (coproductDual B C v (l + s - i) f) -
       (-1 : ℂ) ^ l • coproductDual B C v (s + i)
         (coproductDual B C u (l + r - i) f))).HasFiniteSupport := by
  obtain ⟨J, hJ⟩ := hu
  obtain ⟨K, hK⟩ := hv
  let L := max (l + r - J) (l + s - K)
  apply (Finset.Icc 0 L).finite_toSet.subset
  intro i hi
  apply Finset.mem_Icc.mpr
  constructor
  · by_contra! hn
    exact hi (by simp [localizationSigned, localizationChoose, show ¬0 ≤ i by omega])
  · by_contra! hn
    have hj : l + r - i ≤ J := by dsimp [L] at hn; omega
    have hk : l + s - i ≤ K := by dsimp [L] at hn; omega
    exact hi (by simp [hJ _ hj, hK _ hk])

private theorem smul_finite_support {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (c : ℂ) {F : ℤ → X} (hF : F.HasFiniteSupport) :
    (fun i ↦ c • F i).HasFiniteSupport :=
  hF.subset fun _ hi hz ↦ hi (by simp [hz])

private theorem smul_finsum_eq {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (c : ℂ) (F : ℤ → X) (R : X) (hF : F.HasFiniteSupport)
    (h : (∑ᶠ i, F i) = R) : (∑ᶠ i, c • F i) = c • R := by
  rw [← smul_finsum' c hF, h]

private theorem finset_sum_finite_support {ι κ X : Type*} [AddCommMonoid X]
    (S : Finset κ) (F : κ → ι → X)
    (hF : ∀ k ∈ S, (F k).HasFiniteSupport) :
    (fun i ↦ ∑ k ∈ S, F k i).HasFiniteSupport := by
  apply (S.finite_toSet.biUnion fun k hk ↦ hF k hk).subset
  intro i hi
  by_contra hn
  apply hi
  change (∑ k ∈ S, F k i) = 0
  apply Finset.sum_eq_zero
  intro k hk
  by_contra hki
  exact hn (Set.mem_iUnion₂.mpr ⟨k, hk, hki⟩)

/-- The sum of opposite-coordinate products equals a finite weighted sum of untransformed
iterates. The state towers use the true integer grading bound, including negative weights. -/
theorem opposite_products_eq_raw_iterates (p q : ℤ) {u v : V} (hu : u ∈ A.grading p)
    (hv : v ∈ A.grading q) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (hf : FullRhoCompatibility B C f) (ht : ∀ z : V, RhoTruncated B C z f) :
    (∑ᶠ i : ℤ, localizationSigned l i •
      (oppositeModeAt B C p u (l + m - i) (oppositeModeAt B C q v (n + i) f) -
       (-1 : ℂ) ^ l • oppositeModeAt B C q v (l + n - i) (oppositeModeAt B C p u (m + i) f))) =
      (-1 : ℂ) ^ (p + q) •
        ∑ b ∈ Finset.range ((q - A.grading_bounded_below.choose + 1).toNat),
        ∑ a ∈ Finset.range ((p - A.grading_bounded_below.choose + 1).toNat),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) •
            ∑ᶠ i : ℤ, localizationChoose (2 * q - l - n - 2 - b) i •
              coproductDual B C (((A.field ((A.L 1 ^ b) v))[[l + i]]) ((A.L 1 ^ a) u))
                ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - i) f := by
  let P := Finset.range ((p - A.grading_bounded_below.choose + 1).toNat)
  let Q := Finset.range ((q - A.grading_bounded_below.choose + 1).toNat)
  let U (a : ℕ) := (A.L 1 ^ a) u
  let V' (b : ℕ) := (A.L 1 ^ b) v
  let r (a : ℕ) : ℤ := 2 * p - l - m - 2 - a
  let s (b : ℕ) : ℤ := 2 * q - l - n - 2 - b
  let c (a b : ℕ) : ℂ := (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹
  let F (b a : ℕ) (i : ℤ) := localizationSigned l i •
    (coproductDual B C (U a) (r a + i) (coproductDual B C (V' b) (l + s b - i) f) -
     (-1 : ℂ) ^ l • coproductDual B C (V' b) (s b + i) (coproductDual B C (U a) (l + r a - i) f))
  have hexpand (i : ℤ) : localizationSigned l i •
      (oppositeModeAt B C p u (l + m - i) (oppositeModeAt B C q v (n + i) f) -
       (-1 : ℂ) ^ l • oppositeModeAt B C q v (l + n - i) (oppositeModeAt B C p u (m + i) f)) =
      ∑ b ∈ Q, ∑ a ∈ P, (((-1 : ℂ) ^ (p + q)) * c a b) • F b a i := by
    rw [oppositeModeAt_comp_apply B C p q hu hv, oppositeModeAt_comp_apply B C q p hv hu,
      show q + p = p + q by omega]
    rw [Finset.sum_comm (s := P) (t := Q)]
    simp only [smul_sub, Finset.smul_sum, smul_smul]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have e1 : 2 * p - (l + m - i) - 2 - a = r a + i := by dsimp [r]; ring
    have e2 : 2 * q - (n + i) - 2 - b = l + s b - i := by dsimp [s]; ring
    have e3 : 2 * q - (l + n - i) - 2 - b = s b + i := by dsimp [s]; ring
    have e4 : 2 * p - (m + i) - 2 - a = l + r a - i := by dsimp [r]; ring
    rw [e1, e2, e3, e4]
    simp only [F, U, V', c, smul_sub, smul_smul]
    module
  rw [finsum_congr hexpand]
  have hfin (b a : ℕ) : (F b a).HasFiniteSupport := by
    simpa only [F] using
      raw_reversed_summand_finite B C (U a) (V' b) l (r a) (s b) f (ht _) (ht _)
  have hweighted (b a : ℕ) :
      (fun i ↦ ((-1 : ℂ) ^ (p + q) * c a b) • F b a i).HasFiniteSupport :=
    smul_finite_support _ (hfin b a)
  rw [← sum_finsum_comm Q _ (fun b _ ↦
    finset_sum_finite_support P _ (fun a _ ↦ hweighted b a))]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← sum_finsum_comm P _ (fun a _ ↦ hweighted b a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  apply smul_finsum_eq _ _ _ (hfin b a)
  simpa only [F] using
    raw_reversed_jacobi B C (V' b) (U a) l (s b) (r a) f hf (ht _) (ht _)

end TauCeti.VertexOperator.P1

/- Translation covariance of the actual P(1) transposed coproduct,
following PzTensorRho of the maintained Popov–Rastelli Lean_VOA. -/

public section

noncomputable section

open scoped VertexOperator TensorProduct

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.FormalVertexAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

open TauCeti.FormalVertexAxioms.WeakModule

/-- The translated first leg satisfies the native derivative mode identity at every integer. -/
theorem translatedMode_translation (u : V) (p : ℤ) :
    translatedMode B (A.translation u) p = (-p) • translatedMode B u (p - 1) := by
  apply LinearMap.ext
  intro x
  obtain ⟨K, hK⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero x 0
  have hu (j : ℕ) (hj : K ≤ j) : ((B.field u)[[(j : ℤ)]]) x = 0 := by
    simpa only [zero_add] using hK j hj
  have ht (j : ℕ) (hj : K + 1 ≤ j) : ((B.field (A.translation u))[[(j : ℤ)]]) x = 0 := by
    obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [B.ncoeff_field_translation, LinearMap.smul_apply, Nat.cast_succ, add_sub_cancel_right,
      hu i (by omega), smul_zero]
  rw [translatedMode_apply_eq_sum B _ p x (K + 1) ht,
    LinearMap.smul_apply, translatedMode_apply_eq_sum B u (p - 1) x K hu,
    Finset.sum_range_succ', Finset.smul_sum]
  simp only [Nat.cast_zero, B.ncoeff_field_translation, neg_zero, zero_smul, LinearMap.zero_apply,
    smul_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.smul_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right, smul_smul, smul_smul]
  apply congrArg (fun a : ℤ ↦ a • ((B.field u)[[(j : ℤ)]]) x)
  exact calc
    Ring.choose p (j + 1) * -((j : ℤ) + 1) =
        -(((j : ℤ) + 1) * Ring.choose p (j + 1)) := by
      rw [mul_neg, mul_comm (Ring.choose p (j + 1))]
    _ = -(p * Ring.choose (p - 1) j) :=
      congrArg Neg.neg (TauCeti.Ring.add_one_mul_choose_add_one p j)
    _ = -p * Ring.choose (p - 1) j := (neg_mul _ _).symm

/-- Translation covariance on the full algebraic tensor dual. -/
theorem coproductDual_translation (u : V) (p : ℤ) :
    coproductDual B C (A.translation u) p = (-p) • coproductDual B C u (p - 1) := by
  apply LinearMap.ext
  intro f
  apply TensorProduct.ext'
  intro x y
  simp only [coproductDual_apply_tmul, translatedMode_translation, C.ncoeff_field_translation,
    LinearMap.smul_apply]
  simp only [← Int.cast_smul_eq_zsmul ℂ, TensorProduct.tmul_smul, ← TensorProduct.smul_tmul',
    map_smul, smul_add]

end TauCeti.VertexOperator.P1

/- Iterated mode translation for the P(1) coproduct, following Fedor K. Popov's
PzTensorTwist in the Apache-2.0 Popov–Rastelli Lean_VOA. -/

public section

noncomputable section

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.FormalVertexAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- A state translated (j) times shifts the raw mode by (j) with a signed falling product. -/
theorem coproductDual_translation_pow (u : V) (j : ℕ) (s : ℤ) :
    coproductDual B C ((A.translation ^ j) u) s =
      (∏ i ∈ Finset.range j, -(s - (i : ℤ))) • coproductDual B C u (s - j) := by
  induction j generalizing s with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, coproductDual_translation, ih, smul_smul,
      Finset.prod_range_succ', mul_comm (-s)]
    simp only [Nat.cast_zero, sub_zero, Nat.cast_succ]
    congr 1
    · apply congrArg (fun a : ℤ ↦ a * -s)
      apply Finset.prod_congr rfl
      intro i _
      congr 1
      ring
    · congr 1
      ring

end TauCeti.VertexOperator.P1

/- Skew symmetry for the actual P(1) tensor coproduct, following Fedor K. Popov's
PzTensorTwist in the Apache-2.0 Popov–Rastelli Lean_VOA. -/

public section

noncomputable section

open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.FormalVertexAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- The raw dual mode varies linearly with the original state. -/
@[expose] def coproductStateAt (k : ℤ) : V →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ (M ⊗[ℂ] N)) where
  toFun u := coproductDual B C u k
  map_add' u v := coproductDual_add_state B C u v k
  map_smul' s u := coproductDual_smul_state B C s u k

@[simp]
theorem coproductStateAt_apply (k : ℤ) (u : V) :
    coproductStateAt B C k u = coproductDual B C u k := rfl

private theorem coproductDual_zsmul_state (s : ℤ) (u : V) (k : ℤ) :
    coproductDual B C (s • u) k = s • coproductDual B C u k :=
  map_zsmul (coproductStateAt B C k) s u

/-- The raw coproduct of a divided creation mode is the signed binomial times the shifted
raw coproduct. The formula is integral in the integer mode and valid for every original state. -/
theorem coproductDual_creation (u : V) (j : ℕ) (k : ℤ) :
    coproductDual B C (((A.field u)[[-(j : ℤ) - 1]]) A.vacuum) k =
      (((-1 : ℤ) ^ j) * Ring.choose k j) • coproductDual B C u (k - j) := by
  induction j generalizing k with
  | zero => simp
  | succ j ih =>
    have hT : A.translation (((A.field u)[[-(j : ℤ) - 1]]) A.vacuum) =
        ((j : ℤ) + 1) • ((A.field u)[[-((j + 1 : ℕ) : ℤ) - 1]]) A.vacuum := by
      rw [A.translation_ncoeff_apply_vacuum]
      rw [show -(-(j : ℤ) - 1) = (j : ℤ) + 1 by omega,
        show -(j : ℤ) - 1 - 1 = -((j + 1 : ℕ) : ℤ) - 1 by omega]
    have h := congrArg (fun w ↦ coproductDual B C w k) hT
    rw [coproductDual_translation, coproductDual_zsmul_state, ih, smul_smul] at h
    have hcoeff : (-k) * ((-1 : ℤ) ^ j * Ring.choose (k - 1) j) =
        ((j : ℤ) + 1) * ((-1 : ℤ) ^ (j + 1) * Ring.choose k (j + 1)) := by
      calc
        _ = -((-1 : ℤ) ^ j) * (k * Ring.choose (k - 1) j) := by ring
        _ = _ := by rw [← TauCeti.Ring.add_one_mul_choose_add_one, pow_succ]; ring
    rw [hcoeff, ← smul_smul, show (k - 1 : ℤ) - j = k - ((j + 1 : ℕ) : ℤ) by omega] at h
    let : Module ℚ (Module.End ℂ (Module.Dual ℂ (M ⊗[ℂ] N))) := Module.restrictScalars ℚ ℂ _
    let : HasUniqueDiv (Module.End ℂ (Module.Dual ℂ (M ⊗[ℂ] N))) := .of_module_rat _
    apply (nsmul_right_injective (Nat.succ_ne_zero j))
    simpa only [← natCast_zsmul, Nat.cast_succ] using h.symm

/-- Skew symmetry for the actual tensor coproduct in native signed-mode convention. The same
state-product cutoff works for every output mode and every dual functional. -/
theorem coproductDual_skew (u v : V) (s k : ℤ) (K : ℕ)
    (hK : ∀ i : ℤ, s + K ≤ i → ((A.field u)[[i]]) v = 0) :
    coproductDual B C (((A.field v)[[s]]) u) k =
      ∑ j ∈ Finset.range K, ((s + 1).negOnePow.val * Ring.choose k j) •
        coproductDual B C (((A.field u)[[s + j]]) v) (k - j) := by
  let : Module ℚ V := Module.restrictScalars ℚ ℂ V
  let : HasUniqueDiv V := .of_module_rat V
  rw [A.ncoeff_field_apply_eq_sum_ncoeff_field_apply_vacuum v u s K hK]
  rw [← coproductStateAt_apply B C k, map_sum]
  simp only [Units.smul_def, map_zsmul,
    coproductStateAt_apply, coproductDual_creation, smul_smul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsign : (s + (j : ℤ) + 1).negOnePow.val * (-1 : ℤ) ^ j = (s + 1).negOnePow.val := by
    rw [← Int.coe_negOnePow_natCast, ← Units.val_mul, ← Int.negOnePow_add, Units.val_inj,
      Int.negOnePow_eq_iff]
    exact ⟨(j : ℤ), by omega⟩
  rw [← mul_assoc, hsign]

end TauCeti.VertexOperator.P1

/- The signed binomial collapse in the skewed iterate block of Popov's PzTensorTwist. -/

public section

open Finset
open scoped TensorProduct VertexOperator

noncomputable section

namespace TauCeti.VertexOperator.P1

private theorem skew_choose_upper_negation (k : ℤ) (j : ℕ) :
    (Int.negOnePow j).val * Ring.choose k j = Ring.choose ((j : ℤ) - 1 - k) j := by
  rw [show (j : ℤ) - 1 - k = -(k - j + 1) by ring, Ring.choose_neg, Units.smul_def,
    show k - (j : ℤ) + 1 + j - 1 = k by ring, zsmul_eq_mul]
  rfl

/-- At each antidiagonal of the skewed iterate, the signed integer coefficients collapse
to the binomial with the complementary upper argument. -/
theorem skew_block_binomial (l s d : ℤ) (r : ℕ) :
    (∑ j ∈ range (r + 1), (l + ((r - j : ℕ) : ℤ) + 1).negOnePow.val *
      Ring.choose s (r - j) * Ring.choose (d - ((r - j : ℕ) : ℤ)) j) =
      (l + 1).negOnePow.val * Ring.choose (d - s) r := by
  have ht (j : ℕ) (hj : j ∈ range (r + 1)) :
      (l + ((r - j : ℕ) : ℤ) + 1).negOnePow.val *
        Ring.choose s (r - j) * Ring.choose (d - ((r - j : ℕ) : ℤ)) j =
      (l + (r : ℤ) + 1).negOnePow.val *
        (Ring.choose ((r : ℤ) - d - 1) j * Ring.choose s (r - j)) := by
    have hj' : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    have hsign : (l + ((r - j : ℕ) : ℤ) + 1).negOnePow.val =
        (l + (r : ℤ) + 1).negOnePow.val * (Int.negOnePow j).val := by
      rw [← Units.val_mul, ← Int.negOnePow_add, Units.val_inj, Int.negOnePow_eq_iff,
        Int.natCast_sub hj']
      exact ⟨-(j : ℤ), by omega⟩
    rw [hsign, show (l + (r : ℤ) + 1).negOnePow.val * (Int.negOnePow j).val *
        Ring.choose s (r - j) * Ring.choose (d - ((r - j : ℕ) : ℤ)) j =
        (l + (r : ℤ) + 1).negOnePow.val *
        (((Int.negOnePow j).val * Ring.choose (d - ((r - j : ℕ) : ℤ)) j) *
        Ring.choose s (r - j)) by ring, skew_choose_upper_negation, Int.natCast_sub hj',
      show (j : ℤ) - 1 - (d - ((r : ℤ) - j)) = r - d - 1 by ring]
  rw [sum_congr rfl ht, ← mul_sum, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun j i ↦ Ring.choose ((r : ℤ) - d - 1) j * Ring.choose s i) r,
    ← Ring.add_choose_eq r (Commute.all ((r : ℤ) - d - 1) s),
    show (r : ℤ) - d - 1 + s = r - 1 - (d - s) by ring, ← skew_choose_upper_negation,
    ← mul_assoc, ← Units.val_mul, ← Int.negOnePow_add]
  congr 1
  rw [Units.val_inj, Int.negOnePow_eq_iff]
  exact ⟨(r : ℤ), by omega⟩

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.FormalVertexAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

private theorem skew_G_finite {X : Type*} [Zero X] (K : ℕ) (G : ℤ → ℕ → X)
    (hneg : ∀ (i : ℤ) (j : ℕ), i < 0 → G i j = 0)
    (hlarge : ∀ (i : ℤ) (j : ℕ), (K : ℤ) ≤ i + j → G i j = 0) :
    (fun ij : ℤ × ℕ ↦ G ij.1 ij.2).HasFiniteSupport := by
  apply ((Icc 0 (K : ℤ)).product (range (K + 1))).finite_toSet.subset
  intro ⟨i, j⟩ hij
  have hi : 0 ≤ i := by by_contra! h; exact hij (hneg i j h)
  have hsum : i + j < K := by by_contra! h; exact hij (hlarge i j h)
  exact Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨hi, by omega⟩, mem_range.mpr (by omega)⟩

private theorem skew_H_finite {X : Type*} [Zero X] (K : ℕ) (H : ℤ → ℕ → X)
    (hneg : ∀ (r : ℤ) (j : ℕ), (j : ℤ) > r → H r j = 0)
    (hlarge : ∀ (r : ℤ) (j : ℕ), (K : ℤ) ≤ r → H r j = 0) :
    (fun rj : ℤ × ℕ ↦ H rj.1 rj.2).HasFiniteSupport := by
  apply ((Icc 0 (K : ℤ)).product (range (K + 1))).finite_toSet.subset
  intro ⟨r, j⟩ hrj
  have hj : (j : ℤ) ≤ r := by by_contra! h; exact hrj (hneg r j h)
  have hr : r < K := by by_contra! h; exact hrj (hlarge r j h)
  exact Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_range.mpr (by omega)⟩

private theorem coproductDual_skew_expand (u v : V) (l s d : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (K : ℕ)
    (hK : ∀ i : ℕ, K ≤ i → ((A.field u)[[l + i]]) v = 0) (i : ℤ) :
    localizationChoose s i • coproductDual B C (((A.field v)[[l + i]]) u) (d - i) f =
      ∑ᶠ j : ℕ, (localizationChoose s i *
        (((l + i + 1).negOnePow.val * Ring.choose (d - i) j : ℤ) : ℂ)) •
        coproductDual B C (((A.field u)[[l + (i + j)]]) v) (d - (i + j)) f := by
  by_cases hi : 0 ≤ i
  · have hcut (a : ℤ) (ha : l + i + K ≤ a) : ((A.field u)[[a]]) v = 0 := by
      have e : a = l + ((a - l).toNat : ℤ) := by omega
      rw [e]
      exact hK _ (by omega)
    rw [coproductDual_skew B C u v (l + i) (d - i) K hcut, LinearMap.sum_apply,
      Finset.smul_sum,
      TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) (fun j hj ↦ by
        have hz : ((A.field u)[[l + (i + j)]]) v = 0 := by
          rw [show l + (i + (j : ℤ)) = l + (((i.toNat + j : ℕ) : ℤ)) by omega]
          exact hK _ (by omega)
        simp [hz])]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [← Int.cast_smul_eq_zsmul ℂ, LinearMap.smul_apply, smul_smul]
    rw [show l + i + (j : ℤ) = l + (i + j) by ring,
      show d - i - (j : ℤ) = d - (i + j) by ring]
  · simp [localizationChoose, hi]

/-- The reversed state iterate equals the ordinary state iterate after finite skew
reindexing. The output mode is unchanged after each antidiagonal is collected. -/
theorem coproductDual_skew_iterate (u v : V) (l s d : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    (∑ᶠ i : ℤ, localizationChoose s i •
      coproductDual B C (((A.field v)[[l + i]]) u) (d - i) f) =
    ∑ᶠ r : ℤ, (((l + 1).negOnePow.val : ℤ) : ℂ) • localizationChoose (d - s) r •
      coproductDual B C (((A.field u)[[l + r]]) v) (d - r) f := by
  obtain ⟨K, hK⟩ := (A.field u).exists_forall_ncoeff_add_apply_eq_zero v l
  let F r := coproductDual B C (((A.field u)[[l + r]]) v) (d - r) f
  let g (i : ℤ) (j : ℕ) : ℂ := localizationChoose s i *
    (((l + i + 1).negOnePow.val * Ring.choose (d - i) j : ℤ) : ℂ)
  let G (i : ℤ) (j : ℕ) := g i j • F (i + j)
  let H (r : ℤ) (j : ℕ) := g (r - j) j • F r
  have hF (r : ℤ) (hr : (K : ℤ) ≤ r) : F r = 0 := by
    have e : ((A.field u)[[l + r]]) v = 0 := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ r by omega)]
      exact hK _ (by omega)
    simp [F, e]
  have hGneg (i : ℤ) (j : ℕ) (hi : i < 0) : G i j = 0 := by
    simp [G, g, localizationChoose, show ¬ 0 ≤ i by omega]
  have hGlarge (i : ℤ) (j : ℕ) (hij : (K : ℤ) ≤ i + j) : G i j = 0 := by
    simp [G, hF _ hij]
  have hHshift (r : ℤ) (j : ℕ) : H r j = G (r - j) j := by simp [H, G]
  have hGfin := skew_G_finite K G hGneg hGlarge
  have hHfin := skew_H_finite K H
    (fun r j h ↦ by rw [hHshift, hGneg _ _ (by omega)])
    (fun r j h ↦ by simp [H, hF _ h])
  have hexpand (i : ℤ) : localizationChoose s i •
      coproductDual B C (((A.field v)[[l + i]]) u) (d - i) f = ∑ᶠ j : ℕ, G i j := by
    simpa only [G, g, F] using coproductDual_skew_expand B C u v l s d f K hK i
  rw [finsum_congr hexpand, TauCeti.finsum_comm hGfin]
  have hshift (j : ℕ) : (∑ᶠ i : ℤ, G i j) = ∑ᶠ r : ℤ, H r j := by
    rw [← finsum_comp_equiv (Equiv.subRight (j : ℤ)) (f := fun i ↦ G i j)]
    exact finsum_congr fun r ↦ (hHshift r j).symm
  rw [finsum_congr hshift, ← TauCeti.finsum_comm hHfin]
  refine finsum_congr fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := r + 1) (fun j hj ↦ by
      rw [hHshift, hGneg _ _ (by omega)])]
    change (∑ j ∈ range (r + 1), g ((r : ℤ) - j) j • F r) = _
    rw [← Finset.sum_smul]
    have hcoeff (j : ℕ) (hj : j ∈ range (r + 1)) : g ((r : ℤ) - j) j =
        (((l + ((r - j : ℕ) : ℤ) + 1).negOnePow.val *
          Ring.choose s (r - j) * Ring.choose (d - ((r - j : ℕ) : ℤ)) j : ℤ) : ℂ) := by
      have hj' : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
      dsimp only [g]
      rw [← Int.natCast_sub hj']
      simp only [localizationChoose, Int.natCast_nonneg, ite_true, Int.toNat_natCast, Int.cast_mul]
      ring
    rw [Finset.sum_congr rfl hcoeff, ← Int.cast_sum, skew_block_binomial]
    simp only [Int.cast_mul, mul_smul, localizationChoose, Int.natCast_nonneg, ite_true,
      Int.toNat_natCast, F]
  · have hz (j : ℕ) : H r j = 0 := by rw [hHshift, hGneg _ _ (by omega)]
    simp [finsum_eq_zero_of_forall_eq_zero hz, localizationChoose, hr]

end TauCeti.VertexOperator.P1

/- The ordered iterate normal form for the P(1) opposite-coordinate Jacobi calculation
of Fedor K. Popov in the Apache-2.0 Popov–Rastelli Lean_VOA. -/

public section

noncomputable section

open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- The opposite-coordinate product side reduces to the ordinary ordered state iterates
at the same two finite grading towers used by the transformed-iterate calculation. -/
theorem opposite_products_eq_ordered_iterates (p q : ℤ) {u v : V}
    (hu : u ∈ A.grading p) (hv : v ∈ A.grading q) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) :
    (∑ᶠ i : ℤ, localizationSigned l i •
      (oppositeModeAt B C p u (l + m - i) (oppositeModeAt B C q v (n + i) f) -
       (-1 : ℂ) ^ l • oppositeModeAt B C q v (l + n - i) (oppositeModeAt B C p u (m + i) f))) =
      (-1 : ℂ) ^ (p + q) •
        ∑ b ∈ Finset.range ((q - A.grading_bounded_below.choose + 1).toNat),
        ∑ a ∈ Finset.range ((p - A.grading_bounded_below.choose + 1).toNat),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) •
            ∑ᶠ r : ℤ, (((l + 1).negOnePow.val : ℤ) : ℂ) •
              localizationChoose (2 * p - l - m - 2 - a) r •
              coproductDual B C (((A.field ((A.L 1 ^ a) u))[[l + r]]) ((A.L 1 ^ b) v))
                ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - r) f := by
  rw [opposite_products_eq_raw_iterates B C p q hu hv l m n f hf ht]
  congr 1
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  congr 1
  let s : ℤ := 2 * q - l - n - 2 - b
  let t : ℤ := 2 * p - l - m - 2 - a
  have h := coproductDual_skew_iterate B C ((A.L 1 ^ a) u) ((A.L 1 ^ b) v) l s (s + t) f
  rw [add_sub_cancel_left] at h
  exact h

end TauCeti.VertexOperator.P1

/- The conformal-state product step used by the kept P(1) iterate twist. -/

public section

open scoped VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}

/-- One application of the conformal lowering operator to the actual ordered state product. -/
theorem L_one_apply_state_product {p : ℤ} {u : V} (hu : u ∈ A.grading p) (v : V) (s : ℤ) :
    A.L 1 (((A.field u)[[s]]) v) =
      ((A.field (A.L 1 u))[[s]]) v + ((A.field u)[[s]]) (A.L 1 v) +
        ((2 * p - s - 2 : ℤ) : ℂ) • ((A.field u)[[s + 1]]) v := by
  let : Module ℚ V := Module.restrictScalars ℚ ℂ V
  let : HasUniqueDiv V := .of_module_rat V
  have h := A.toFormalVertexAxioms.adjointWeakModule.ncoeff_field_comp_apply_sub_eq_finsum
    A.conformalVector u v 2 s
  simp only [TauCeti.FormalVertexAxioms.adjointWeakModule_field] at h
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := 3) (fun j hj ↦ by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_smul])] at h
  have h0 : ((A.field A.conformalVector)[[0]]) u = A.translation u := by
    simpa only [A.L_def, neg_add_cancel] using LinearMap.congr_fun A.L_neg_one_eq_translation u
  have h1 : ((A.field A.conformalVector)[[1]]) u = (p : ℂ) • u :=
    A.ncoeff_one_field_conformalVector_apply hu
  have h2 : ((A.field A.conformalVector)[[2]]) = A.L 1 := (A.L_def 1).symm
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at h
  norm_num [Ring.choose_natCast] at h
  rw [h0, h1, h2, A.ncoeff_field_translation, map_smul, map_smul,
    LinearMap.smul_apply, Pi.smul_apply, LinearMap.smul_apply,
    show 2 + s - 1 = s + 1 by ring,
    show Ring.choose (2 : ℤ) 2 = 1 from by
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, Ring.choose_natCast, Nat.choose_self, Nat.cast_one],
    one_smul] at h
  rw [sub_eq_iff_eq_add] at h
  rw [h]
  simp only [← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg, Int.cast_add, Int.cast_sub,
    Int.cast_ofNat]
  module

end TauCeti.VertexOperator.P1

/- Closed coefficients for the finite conformal lowering tower of an ordered state product,
based on Popov's ContragredientFHLComul and ContragredientClose. -/

public section

noncomputable section

open Finset
open scoped VertexOperator

namespace TauCeti.VertexOperator.P1

/-- The u-slot coefficient of a mode after iterating the commutator with L(1). -/
@[expose] def loweringCoeff (D : ℤ) (t a : ℕ) : ℂ :=
  (t.factorial : ℂ) * (a.factorial : ℂ)⁻¹ * (Ring.choose (D - (a : ℤ)) (t - a) : ℤ)

private theorem loweringCoeff_diag (D : ℤ) (t : ℕ) : loweringCoeff D t t = 1 := by
  simp [loweringCoeff, Nat.factorial_ne_zero]

private theorem loweringCoeff_succ_zero (D : ℤ) (t : ℕ) :
    loweringCoeff D (t + 1) 0 = (D : ℂ) * loweringCoeff (D - 1) t 0 := by
  have h := congrArg (fun z : ℤ ↦ (z : ℂ)) (TauCeti.Ring.add_one_mul_choose_add_one D t)
  push_cast at h
  simp only [loweringCoeff, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, Nat.factorial_zero,
    Nat.cast_zero, sub_zero, Nat.sub_zero]
  calc
    _ = (t.factorial : ℂ) * (((t : ℂ) + 1) * (Ring.choose D (t + 1) : ℤ)) := by ring
    _ = _ := by rw [h]; ring

private theorem loweringCoeff_succ_succ (D : ℤ) (t a : ℕ) (ha : a < t) :
    loweringCoeff D (t + 1) (a + 1) =
      loweringCoeff (D - 2) t a + (D : ℂ) * loweringCoeff (D - 1) t (a + 1) := by
  let j := t - (a + 1)
  let H := D - ((a : ℤ) + 1)
  have h := congrArg (fun z : ℤ ↦ (z : ℂ))
    (TauCeti.Ring.mul_weighted_choose_add_mul_choose H ((a : ℤ) + 1) j)
  simp only [nsmul_eq_mul] at h
  push_cast at h
  have hD : H + ((a : ℤ) + 1) = D := by dsimp [H]; ring
  have hshift : D - 2 - (a : ℤ) = H - 1 := by dsimp [H]; ring
  have hshift' : D - 1 - ((a : ℤ) + 1) = H - 1 := by dsimp [H]; ring
  have hj : j + 1 = t - a := by dsimp [j]; omega
  have ht : t + 1 - (a + 1) = j + 1 := by dsimp [j]; omega
  have hc : (t : ℂ) + 1 = (a : ℂ) + 1 + ((j : ℂ) + 1) := by
    exact_mod_cast (show t + 1 = a + 1 + (j + 1) by dsimp [j]; omega)
  have ha0 : (a.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have ha1 : ((a : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero a)
  have hD' : (H : ℂ) + ((a : ℂ) + 1) = (D : ℂ) := by exact_mod_cast hD
  rw [hD'] at h
  simp only [loweringCoeff, Nat.cast_succ, ht, ← hj, hshift, hshift']
  change ((t + 1).factorial : ℂ) * ((a + 1).factorial : ℂ)⁻¹ *
      (Ring.choose H (j + 1) : ℤ) =
    (t.factorial : ℂ) * (a.factorial : ℂ)⁻¹ * (Ring.choose (H - 1) (j + 1) : ℤ) +
      (D : ℂ) * ((t.factorial : ℂ) * ((a + 1).factorial : ℂ)⁻¹ *
        (Ring.choose (H - 1) j : ℤ))
  rw [Nat.factorial_succ t, Nat.factorial_succ a]
  simp only [Nat.cast_mul, Nat.cast_succ]
  rw [hc]
  field_simp [ha0, ha1]
  linear_combination -h


variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}

/-- The lowering operator changes a homogeneous weight by minus one. -/
theorem lowering_mem_grading {p : ℤ} {u : V} (hu : u ∈ A.grading p) :
    A.L 1 u ∈ A.grading (p - 1) := by
  have h := (A.hasWeight_field A.conformalVector_mem_grading_two).map_mem 2 hu
  simpa only [A.L_def, Int.reduceAdd, show p + 2 - 2 - 1 = p - 1 by omega] using h

/-- The commutator with the Virasoro lowering operator, as an endomorphism of state modes. -/
@[expose] def loweringCommutator (A : TauCeti.VertexOperatorAlgebraAxioms ℂ V) :
    Module.End ℂ (Module.End ℂ V) :=
  LinearMap.mulLeft ℂ (A.L 1) - LinearMap.mulRight ℂ (A.L 1)

private theorem loweringCommutator_mode {p : ℤ} {u : V} (hu : u ∈ A.grading p) (s : ℤ) :
    loweringCommutator A ((A.field u)[[s]]) =
      (A.field (A.L 1 u))[[s]] + ((2 * p - s - 2 : ℤ) : ℂ) • (A.field u)[[s + 1]] := by
  ext v
  change A.L 1 (((A.field u)[[s]]) v) - ((A.field u)[[s]]) (A.L 1 v) = _
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  rw [L_one_apply_state_product hu]
  abel

/-- The iterated state-mode commutator has the exact closed binomial coefficients, at every
signed original mode and homogeneous integral weight. -/
theorem loweringCommutator_pow_mode {p : ℤ} {u : V} (hu : u ∈ A.grading p) (s : ℤ) (t : ℕ) :
    (loweringCommutator A ^ t) ((A.field u)[[s]]) =
      ∑ a ∈ range (t + 1), loweringCoeff (2 * p - s - 2) t a •
        (A.field ((A.L 1 ^ a) u))[[s + ((t - a : ℕ) : ℤ)]] := by
  induction t generalizing p u s with
  | zero => simp [loweringCoeff]
  | succ t ih =>
    let D := 2 * p - s - 2
    rw [pow_succ, mul_apply_eq_comp, loweringCommutator_mode hu, map_add, map_smul,
      ih (lowering_mem_grading hu), ih hu (s + 1),
      show 2 * (p - 1) - s - 2 = D - 2 by dsimp [D]; ring,
      show 2 * p - (s + 1) - 2 = D - 1 by dsimp [D]; ring, Finset.smul_sum]
    let F (a : ℕ) := (A.field ((A.L 1 ^ a) u))[[s + ((t + 1 - a : ℕ) : ℤ)]]
    have hleft : (∑ a ∈ range (t + 1), loweringCoeff (D - 2) t a •
        (A.field ((A.L 1 ^ a) (A.L 1 u)))[[s + ((t - a : ℕ) : ℤ)]]) =
        ∑ a ∈ range (t + 1), loweringCoeff (D - 2) t a • F (a + 1) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      simp only [F, Nat.add_sub_add_right, pow_succ, mul_apply_eq_comp]
    have hright : (∑ a ∈ range (t + 1), (D : ℂ) • loweringCoeff (D - 1) t a •
        (A.field ((A.L 1 ^ a) u))[[s + 1 + ((t - a : ℕ) : ℤ)]]) =
        ∑ a ∈ range (t + 1), ((D : ℂ) * loweringCoeff (D - 1) t a) • F a := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      have h : t + 1 - a = (t - a) + 1 := by have := mem_range.mp ha; omega
      simp only [F, h, Nat.cast_add, Nat.cast_one, smul_smul]
      rw [show s + 1 + ((t - a : ℕ) : ℤ) = s + ((t - a : ℕ) : ℤ) + 1 by ring,
        add_assoc s]
    rw [hleft, hright]
    change _ = ∑ a ∈ range (t + 1 + 1), loweringCoeff D (t + 1) a • F a
    rw [Finset.sum_range_succ' (fun a ↦ loweringCoeff D (t + 1) a • F a),
      Finset.sum_range_succ (fun a ↦ loweringCoeff D (t + 1) (a + 1) • F (a + 1)),
      Finset.sum_range_succ (fun a ↦ loweringCoeff (D - 2) t a • F (a + 1)),
      Finset.sum_range_succ' (fun a ↦ ((D : ℂ) * loweringCoeff (D - 1) t a) • F a),
      loweringCoeff_succ_zero, loweringCoeff_diag, loweringCoeff_diag, one_smul]
    have hsum : (∑ a ∈ range t, loweringCoeff D (t + 1) (a + 1) • F (a + 1)) =
        (∑ a ∈ range t, loweringCoeff (D - 2) t a • F (a + 1)) +
        ∑ a ∈ range t, ((D : ℂ) * loweringCoeff (D - 1) t (a + 1)) • F (a + 1) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [loweringCoeff_succ_succ _ _ _ (mem_range.mp ha), add_smul]
    rw [hsum]
    abel


/-- Arbitrary powers of L(1) on an actual ordered state product. The outer index counts
the commutators with the state mode and the remaining powers act on the second state. -/
theorem L_one_pow_state_product {p : ℤ} {u : V} (hu : u ∈ A.grading p)
    (v : V) (s : ℤ) (t : ℕ) :
    (A.L 1 ^ t) (((A.field u)[[s]]) v) =
      ∑ b ∈ range (t + 1), ∑ a ∈ range (b + 1),
        ((t.choose b : ℂ) * loweringCoeff (2 * p - s - 2) b a) •
          ((A.field ((A.L 1 ^ a) u))[[s + ((b - a : ℕ) : ℤ)]]) ((A.L 1 ^ (t - b)) v) := by
  let L := A.L 1
  let P : Module.End ℂ (Module.End ℂ V) := LinearMap.mulLeft ℂ L
  let Q : Module.End ℂ (Module.End ℂ V) := LinearMap.mulRight ℂ L
  let D := loweringCommutator A
  have hs : D + Q = P := sub_add_cancel P Q
  have hcomm : Commute D Q := by
    change D * Q = Q * D
    apply LinearMap.ext
    intro f
    change L * (f * L) - (f * L) * L = (L * f - f * L) * L
    rw [sub_mul, mul_assoc L f L]
  have hp (n : ℕ) (f : Module.End ℂ V) : (P ^ n) f = L ^ n * f := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ']
      change L * (L ^ n * f) = (L * L ^ n) * f
      exact (mul_assoc _ _ _).symm
  have hq (n : ℕ) (f : Module.End ℂ V) : (Q ^ n) f = f * L ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', mul_apply_eq_comp, ih, pow_succ]
      change (f * L ^ n) * L = f * (L ^ n * L)
      exact mul_assoc _ _ _
  have he : P ^ t = ∑ b ∈ range (t + 1), t.choose b • (Q ^ (t - b) * D ^ b) := by
    rw [← hs, hcomm.add_pow', Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun b c ↦ t.choose b • (D ^ b * Q ^ c)) t]
    exact Finset.sum_congr rfl fun b _ ↦ by rw [((hcomm.pow_left b).pow_right (t - b)).eq]
  have h := LinearMap.congr_fun (LinearMap.congr_fun he ((A.field u)[[s]])) v
  simp only [hp, LinearMap.sum_apply, ← Nat.cast_smul_eq_nsmul ℂ, LinearMap.smul_apply,
    mul_apply_eq_comp, hq, D] at h
  rw [h]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [loweringCommutator_pow_mode hu, LinearMap.sum_apply, Finset.smul_sum]
  simp only [LinearMap.smul_apply, smul_smul, L]


/-- The divided conformal power is a sum over the two actual lowering towers.
The coefficient uses the remaining number of mode shifts after fixing their powers. -/
theorem divided_L_one_pow_state_product {p : ℤ} {u : V} (hu : u ∈ A.grading p)
    (v : V) (s : ℤ) (t : ℕ) :
    (t.factorial : ℂ)⁻¹ • (A.L 1 ^ t) (((A.field u)[[s]]) v) =
      ∑ b ∈ range (t + 1), ∑ a ∈ range (t - b + 1),
        (((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
          (Ring.choose (2 * p - s - 2 - (a : ℤ)) (t - b - a) : ℤ)) •
          ((A.field ((A.L 1 ^ a) u))[[s + ((t - b - a : ℕ) : ℤ)]]) ((A.L 1 ^ b) v) := by
  rw [L_one_pow_state_product hu, Finset.smul_sum]
  rw [← Finset.sum_range_reflect (fun b ↦ ∑ a ∈ range (t - b + 1),
    (((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
      (Ring.choose (2 * p - s - 2 - (a : ℤ)) (t - b - a) : ℤ)) •
      ((A.field ((A.L 1 ^ a) u))[[s + ((t - b - a : ℕ) : ℤ)]]) ((A.L 1 ^ b) v)) (t + 1)]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  have hb' : b ≤ t := Nat.le_of_lt_succ (mem_range.mp hb)
  rw [show t + 1 - 1 - b = t - b by omega, Nat.sub_sub_self hb', Finset.smul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_smul]
  congr 1
  have hfac : (t.choose b : ℂ) * (b.factorial : ℂ) * ((t - b).factorial : ℂ) =
      (t.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hb'
  have hn (n : ℕ) : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hc : (t.factorial : ℂ)⁻¹ * ((t.choose b : ℂ) * (b.factorial : ℂ)) =
      ((t - b).factorial : ℂ)⁻¹ := by
    field_simp [hn t, hn (t - b)]
    exact hfac
  unfold loweringCoeff
  rw [show (t.factorial : ℂ)⁻¹ * ((t.choose b : ℂ) * ((b.factorial : ℂ) *
      (a.factorial : ℂ)⁻¹ * (Ring.choose (2 * p - s - 2 - (a : ℤ)) (b - a) : ℤ))) =
        ((t.factorial : ℂ)⁻¹ * ((t.choose b : ℂ) * (b.factorial : ℂ))) *
          ((a.factorial : ℂ)⁻¹ * (Ring.choose (2 * p - s - 2 - (a : ℤ)) (b - a) : ℤ)) by ring,
    hc]
  ring

end TauCeti.VertexOperator.P1

/- The per-tower block of the opposite-coordinate iterate in Popov's PzTensorTwist. -/

public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- The divided state power at the output mode dictated by the opposite-coordinate
iterate, in terms of the ordinary ordered modes of the two actual state towers. -/
theorem opposite_iterate_tower_term {p : ℤ} {u : V} (hu : u ∈ A.grading p)
    (v : V) (q l m n i : ℤ) (t : ℕ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    (t.factorial : ℂ)⁻¹ •
      coproductDual B C ((A.L 1 ^ t) (((A.field u)[[l + i]]) v))
        (2 * (p + q - (l + i) - 1) - (m + n - i) - 2 - t) f =
      ∑ b ∈ range (t + 1), ∑ a ∈ range (t - b + 1),
        (((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
          (Ring.choose (2 * p - l - i - 2 - (a : ℤ)) (t - b - a) : ℤ)) •
          coproductDual B C (((A.field ((A.L 1 ^ a) u))[[l + (i + ((t - b - a : ℕ) : ℤ))]])
              ((A.L 1 ^ b) v))
            (2 * p + 2 * q - 2 * l - m - n - 4 - b - a - (i + ((t - b - a : ℕ) : ℤ))) f := by
  let k : ℤ := 2 * (p + q - (l + i) - 1) - (m + n - i) - 2 - t
  let D := Module.Dual ℂ (M ⊗[ℂ] N)
  let E : Module.End ℂ D →ₗ[ℂ] D :=
    { toFun := fun g ↦ g f
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let F := E.comp (coproductStateAt B C k)
  change (t.factorial : ℂ)⁻¹ • F ((A.L 1 ^ t) (((A.field u)[[l + i]]) v)) = _
  rw [← map_smul, divided_L_one_pow_state_product hu, map_sum]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [map_smul]
  have hb' : b ≤ t := Nat.le_of_lt_succ (mem_range.mp hb)
  have ha' : a ≤ t - b := Nat.le_of_lt_succ (mem_range.mp ha)
  have hk : k = 2 * p + 2 * q - 2 * l - m - n - 4 - b - a - (i + ((t - b - a : ℕ) : ℤ)) := by
    dsimp [k]
    rw [Int.natCast_sub ha', Int.natCast_sub hb']
    ring
  simp only [F, E, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, hk,
    show (l + i) + ((t - b - a : ℕ) : ℤ) = l + (i + ((t - b - a : ℕ) : ℤ)) by ring,
    show 2 * p - (l + i) - 2 - (a : ℤ) = 2 * p - l - i - 2 - a by ring]
  rw [coproductStateAt_apply]

/-- The transformed iterate's coefficient after collecting the terms at total shift r. -/
theorem opposite_iterate_block_binomial (p q l m d : ℤ) (r : ℕ) :
    (∑ j ∈ range (r + 1), (p + q - (l + ((r - j : ℕ) : ℤ)) - 1).negOnePow.val *
      Ring.choose m (r - j) * Ring.choose (d - ((r - j : ℕ) : ℤ)) j) =
      (p + q).negOnePow.val * (l + 1).negOnePow.val * Ring.choose (d - m) r := by
  have hsign (j : ℕ) :
      (p + q - (l + ((r - j : ℕ) : ℤ)) - 1).negOnePow.val =
        (p + q - l + ((r - j : ℕ) : ℤ) + 1).negOnePow.val := by
    rw [Units.val_inj, Int.negOnePow_eq_iff]
    exact ⟨-((r - j : ℕ) : ℤ) - 1, by omega⟩
  simp only [hsign]
  rw [skew_block_binomial]
  congr 1
  rw [← Units.val_mul, ← Int.negOnePow_add, Units.val_inj, Int.negOnePow_eq_iff]
  exact ⟨-l, by omega⟩

/-- The actual homogeneous state tower vanishes at any level above the integer grading bound. -/
theorem lowering_pow_zero_at_bound {p : ℤ} {u : V} (hu : u ∈ A.grading p) (a : ℕ)
    (ha : (p - A.grading_bounded_below.choose + 1).toNat ≤ a) : (A.L 1 ^ a) u = 0 := by
  have hmem (j : ℕ) : (A.L 1 ^ j) u ∈ A.grading (p - j) := by
    induction j with
    | zero => simpa using hu
    | succ j ih =>
      simpa only [pow_succ', mul_apply_eq_comp, Nat.cast_succ,
        show p - ((j : ℤ) + 1) = p - j - 1 by omega] using lowering_mem_grading ih
  have hm := hmem a
  rw [A.grading_bounded_below.choose_spec _ (by omega), Submodule.mem_bot] at hm
  exact hm

omit [Module ℂ V] [AddCommGroup V] in
/-- A finite triangular sum can be evaluated on a fixed rectangle when its summand has
separate row and column cutoffs. -/
theorem sum_triangle_eq_box {X : Type*} [AddCommMonoid X] (F : ℕ → ℕ → X) (t P Q : ℕ)
    (hP : ∀ a b : ℕ, P ≤ a → F b a = 0) (hQ : ∀ a b : ℕ, Q ≤ b → F b a = 0) :
    (∑ b ∈ range (t + 1), ∑ a ∈ range (t - b + 1), F b a) =
      ∑ b ∈ range Q, ∑ a ∈ range P, if a + b ≤ t then F b a else 0 := by
  let G (b a : ℕ) := if a + b ≤ t then F b a else 0
  let R (b : ℕ) := ∑ a ∈ range P, G b a
  have hrow (b : ℕ) (hb : b ∈ range (t + 1)) :
      (∑ a ∈ range (t - b + 1), F b a) = R b := by
    have hb' := mem_range.mp hb
    rw [show (∑ a ∈ range (t - b + 1), F b a) =
        ∑ a ∈ range (t - b + 1), G b a from by
      exact Finset.sum_congr rfl fun a ha ↦ by
        have := mem_range.mp ha
        simp [G, show a + b ≤ t by omega] ]
    rw [← TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := t - b + 1)
      (fun a ha ↦ by simp [G, show ¬ a + b ≤ t by omega])]
    exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero
      (fun a ha ↦ by simp [G, hP a b ha])
  rw [Finset.sum_congr rfl hrow,
    ← TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := t + 1)
      (fun b hb ↦ by simp [G, show ∀ a : ℕ, ¬ a + b ≤ t by omega])]
  exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero
    (fun b hb ↦ by simp [G, show ∀ a, F b a = 0 from fun a ↦ hQ a b hb])


/-- One fixed tower summand of the divided opposite-coordinate iterate. -/
@[expose] def oppositeIterateTowerSummand (u v : V) (p q l m n i : ℤ) (a b j : ℕ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) : Module.Dual ℂ (M ⊗[ℂ] N) :=
  (((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
    (Ring.choose (2 * p - l - i - 2 - (a : ℤ)) j : ℤ)) •
    coproductDual B C (((A.field ((A.L 1 ^ a) u))[[l + (i + j)]]) ((A.L 1 ^ b) v))
      (2 * p + 2 * q - 2 * l - m - n - 4 - b - a - (i + j)) f

/-- At every input index and divided-power depth, the actual iterate can be evaluated over
a fixed box of lowered states, with bounds coming from the actual integer grading. -/
theorem opposite_iterate_tower_box {p q : ℤ} {u v : V} (hu : u ∈ A.grading p)
    (hv : v ∈ A.grading q) (l m n i : ℤ) (t : ℕ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    (t.factorial : ℂ)⁻¹ •
      coproductDual B C ((A.L 1 ^ t) (((A.field u)[[l + i]]) v))
        (2 * (p + q - (l + i) - 1) - (m + n - i) - 2 - t) f =
      ∑ b ∈ range ((q - A.grading_bounded_below.choose + 1).toNat),
      ∑ a ∈ range ((p - A.grading_bounded_below.choose + 1).toNat),
        if a + b ≤ t then oppositeIterateTowerSummand B C u v p q l m n i a b (t - b - a) f else 0 := by
  rw [opposite_iterate_tower_term B C hu v q l m n i t f]
  let F b a := oppositeIterateTowerSummand B C u v p q l m n i a b (t - b - a) f
  change (∑ b ∈ range (t + 1), ∑ a ∈ range (t - b + 1), F b a) = _
  apply sum_triangle_eq_box F
  · intro a b ha
    simp [F, oppositeIterateTowerSummand, lowering_pow_zero_at_bound hu a ha]
  · intro a b hb
    simp [F, oppositeIterateTowerSummand, lowering_pow_zero_at_bound hv b hb]

end TauCeti.VertexOperator.P1

/- Finite-support reindexing of the P(1) opposite iterate, based on Popov's PzTensorTwist. -/

public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

/-- Reindex a capped wedge of integer and natural indices by its antidiagonal. -/
theorem finsum_shift_to_antidiagonal {X : Type*} [AddCommMonoid X]
    (G : ℤ → ℕ → X) (K : ℤ) (hGneg : ∀ (i : ℤ) (j : ℕ), i < 0 → G i j = 0)
    (hGlarge : ∀ (i : ℤ) (j : ℕ), K ≤ i + (j : ℤ) → G i j = 0) :
    (∑ᶠ i : ℤ, ∑ᶠ j : ℕ, G i j) = ∑ᶠ r : ℤ, ∑ᶠ j : ℕ, G (r - j) j := by
  have hLeft : (fun ij : ℤ × ℕ ↦ G ij.1 ij.2).HasFiniteSupport := by
    apply ((Icc 0 K).product (range (K.toNat + 1))).finite_toSet.subset
    intro ⟨i, j⟩ hij
    have hi : 0 ≤ i := by by_contra! h; exact hij (hGneg i j h)
    have hsum : i + j < K := by by_contra! h; exact hij (hGlarge i j h)
    exact Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨hi, by omega⟩, mem_range.mpr (by omega)⟩
  have hRight : (fun rj : ℤ × ℕ ↦ G (rj.1 - rj.2) rj.2).HasFiniteSupport := by
    apply ((Icc 0 K).product (range (K.toNat + 1))).finite_toSet.subset
    intro ⟨r, j⟩ hrj
    have hj : (j : ℤ) ≤ r := by
      by_contra! h
      exact hrj (hGneg _ _ (by omega))
    have hr : r < K := by
      by_contra! h
      exact hrj (hGlarge (r - j) j (by omega))
    exact Finset.mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩, mem_range.mpr (by omega)⟩
  conv_lhs => rw [TauCeti.finsum_comm hLeft]
  conv_rhs => rw [TauCeti.finsum_comm hRight]
  refine finsum_congr fun j ↦ ?_
  exact (finsum_comp_equiv (Equiv.subRight (j : ℤ)) (f := fun i ↦ G i j)).symm

/-- The complementary signed binomial formula collapses the entire rectangular tower
block with a single common upper truncation on the total shift. -/
theorem opposite_iterate_finsum_block {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (F : ℤ → X) (K p q l m d : ℤ) (hF : ∀ r, K ≤ r → F r = 0) :
    (∑ᶠ i : ℤ, ∑ᶠ j : ℕ,
      (localizationChoose m i * (((p + q - (l + i) - 1).negOnePow.val *
        Ring.choose (d - i) j : ℤ) : ℂ)) • F (i + j)) =
      ∑ᶠ r : ℤ, ((((p + q).negOnePow.val : ℤ) : ℂ) * (((l + 1).negOnePow.val : ℤ) : ℂ) *
        localizationChoose (d - m) r) • F r := by
  let g (i : ℤ) (j : ℕ) : ℂ := localizationChoose m i *
    (((p + q - (l + i) - 1).negOnePow.val * Ring.choose (d - i) j : ℤ) : ℂ)
  let G (i : ℤ) (j : ℕ) := g i j • F (i + j)
  have hneg (i : ℤ) (j : ℕ) (hi : i < 0) : G i j = 0 := by
    simp [G, g, localizationChoose, show ¬ 0 ≤ i by omega]
  have hbig (i : ℤ) (j : ℕ) (hij : K ≤ i + j) : G i j = 0 := by
    simp [G, hF _ hij]
  change (∑ᶠ i : ℤ, ∑ᶠ j : ℕ, G i j) = _
  rw [finsum_shift_to_antidiagonal G K hneg hbig]
  refine finsum_congr fun r ↦ ?_
  by_cases hr : 0 ≤ r
  · lift r to ℕ using hr
    rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := r + 1)
      (fun j hj ↦ hneg _ _ (by omega))]
    have hsum : (∑ j ∈ range (r + 1), G ((r : ℤ) - j) j) =
        ∑ j ∈ range (r + 1), g ((r : ℤ) - j) j • F r := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [G]
    rw [hsum, ← Finset.sum_smul]
    have hcoeff (j : ℕ) (hj : j ∈ range (r + 1)) : g ((r : ℤ) - j) j =
        (((p + q - (l + ((r - j : ℕ) : ℤ)) - 1).negOnePow.val *
          Ring.choose m (r - j) * Ring.choose (d - ((r - j : ℕ) : ℤ)) j : ℤ) : ℂ) := by
      have hj' : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
      dsimp only [g]
      rw [← Int.natCast_sub hj']
      simp only [localizationChoose, Int.natCast_nonneg, ite_true, Int.toNat_natCast, Int.cast_mul]
      ring
    rw [Finset.sum_congr rfl hcoeff, ← Int.cast_sum, opposite_iterate_block_binomial]
    simp only [localizationChoose, Int.natCast_nonneg, ite_true, Int.toNat_natCast, Int.cast_mul]
  · have hz (j : ℕ) : G (r - j) j = 0 := hneg _ _ (by omega)
    simp [finsum_eq_zero_of_forall_eq_zero hz, localizationChoose, hr]

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

/-- Inserting a finite initial string of zeros does not change a natural-indexed finsum. -/
theorem finsum_shift_nat_of_zero {X : Type*} [AddCommMonoid X]
    (H : ℕ → X) (c : ℕ) (hH : ∀ t < c, H t = 0) :
    (∑ᶠ t : ℕ, H t) = ∑ᶠ j : ℕ, H (c + j) := by
  have hsub : Function.support H ⊆ Set.range (fun j : ℕ ↦ c + j) := by
    intro t ht
    have htc : c ≤ t := by by_contra! h; exact ht (hH t h)
    exact ⟨t - c, Nat.add_sub_of_le htc⟩
  rw [← finsum_mem_range (add_right_injective c) (f := H),
    ← finsum_mem_inter_support H (Set.range (fun j : ℕ ↦ c + j)),
    ← finsum_mem_univ (f := H), ← finsum_mem_inter_support H Set.univ, Set.univ_inter,
    Set.inter_eq_right.mpr hsub]

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- An actual opposite mode of an iterate is a fixed sum of the two lowered-state
towers, with one remaining shift in the inner product state. -/
theorem oppositeModeAt_iterate_eq_tower_finsum
    {p q : ℤ} {u v : V} (hu : u ∈ A.grading p) (hv : v ∈ A.grading q)
    (l m n i : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    oppositeModeAt B C (p + q - (l + i) - 1) (((A.field u)[[l + i]]) v) (m + n - i) f =
    (-1 : ℂ) ^ (p + q - (l + i) - 1) •
      ∑ b ∈ range ((q - A.grading_bounded_below.choose + 1).toNat),
      ∑ a ∈ range ((p - A.grading_bounded_below.choose + 1).toNat),
      ∑ᶠ j : ℕ, oppositeIterateTowerSummand B C u v p q l m n i a b j f := by
  classical
  let P := p + q - (l + i) - 1
  let s := ((A.field u)[[l + i]]) v
  let T := (P - A.grading_bounded_below.choose + 1).toNat
  let I := range ((q - A.grading_bounded_below.choose + 1).toNat)
  let J := range ((p - A.grading_bounded_below.choose + 1).toNat)
  let G b a t := if a + b ≤ t then
    oppositeIterateTowerSummand B C u v p q l m n i a b (t - b - a) f else 0
  have hs : s ∈ A.grading P := by
    simpa [s, P, add_comm p q] using (A.hasWeight_field hu).map_mem (l + i) hv
  have hG (b a : ℕ) : (G b a).HasFiniteSupport := by
    obtain ⟨K, hK⟩ := ((A.field ((A.L 1 ^ a) u)).exists_forall_ncoeff_add_apply_eq_zero
      ((A.L 1 ^ b) v) (l + i))
    apply (range (a + b + K + 1)).finite_toSet.subset
    intro t ht
    by_contra hn
    have ht' : a + b + K + 1 ≤ t := Nat.le_of_not_gt (hn ∘ mem_range.mpr)
    exact ht (by
      have hlt : K ≤ t - b - a := by omega
      simp [G, oppositeIterateTowerSummand, show a + b ≤ t by omega,
        ← add_assoc, hK _ hlt, coproductDual_zero_state])
  rw [oppositeModeAt_bounded B C P hs]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  congr 1
  change (∑ t ∈ range T, (t.factorial : ℂ)⁻¹ •
    coproductDual B C ((A.L 1 ^ t) s) (2 * P - (m + n - i) - 2 - t) f) = _
  rw [← TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := T) (fun t ht ↦ by
    simp [lowering_pow_zero_at_bound hs t ht, coproductDual_zero_state])]
  calc
    _ = ∑ᶠ t : ℕ, ∑ b ∈ I, ∑ a ∈ J, G b a t :=
      finsum_congr fun t ↦ opposite_iterate_tower_box B C hu hv l m n i t f
    _ = ∑ b ∈ I, ∑ a ∈ J, ∑ᶠ j : ℕ,
        oppositeIterateTowerSummand B C u v p q l m n i a b j f := by
      rw [← sum_finsum_comm I _ (fun b _ ↦ by
        apply (J.finite_toSet.biUnion (fun a _ ↦ hG b a)).subset
        intro t ht
        by_contra hn
        apply ht
        exact Finset.sum_eq_zero fun a ha ↦
          not_not.mp fun hzero ↦ hn (Set.mem_iUnion₂.mpr ⟨a, ha, hzero⟩))]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [← sum_finsum_comm _ _ (fun a _ ↦ hG b a)]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [finsum_shift_nat_of_zero (G b a) (a + b) (fun t ht ↦
        ite_eq_right (Nat.not_le_of_lt ht))]
      refine finsum_congr fun j ↦ ?_
      have he : a + b + j - b - a = j := by omega
      simp [G, he]

private theorem opposite_iterate_truncate (u v : V) (l d : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    ∃ K : ℤ, ∀ r, K ≤ r →
      coproductDual B C (((A.field u)[[l + r]]) v) (d - r) f = 0 := by
  obtain ⟨K, hK⟩ := (A.field u).exists_forall_ncoeff_add_apply_eq_zero v l
  refine ⟨K, fun r hr ↦ ?_⟩
  have hz : ((A.field u)[[l + r]]) v = 0 := by
    rw [← Int.toNat_of_nonneg (show 0 ≤ r by omega)]
    exact hK _ (by omega)
  simp [hz]

private theorem shifted_nat_finite {X : Type*} [Zero X] (K i : ℤ) (G : ℕ → X)
    (hG : ∀ j : ℕ, K ≤ i + j → G j = 0) : G.HasFiniteSupport := by
  apply (range ((K - i).toNat + 1)).finite_toSet.subset
  intro j hj
  by_contra hn
  have hlarge := Nat.le_of_not_gt (hn ∘ mem_range.mpr)
  exact hj (hG j (by omega))

private theorem finsum_rows_finite {X : Type*} [AddCommMonoid X] (K : ℤ)
    (G : ℤ → ℕ → X) (hneg : ∀ (i : ℤ) (j : ℕ), i < 0 → G i j = 0)
    (hlarge : ∀ (i : ℤ) (j : ℕ), K ≤ i + j → G i j = 0) :
    (fun i ↦ ∑ᶠ j : ℕ, G i j).HasFiniteSupport := by
  apply (Icc 0 K).finite_toSet.subset
  intro i hi
  apply mem_Icc.mpr
  constructor
  · by_contra! hn
    exact hi (finsum_eq_zero_of_forall_eq_zero fun j ↦ hneg i j hn)
  · by_contra! hn
    exact hi (finsum_eq_zero_of_forall_eq_zero fun j ↦ hlarge i j (by omega))

private theorem localization_weighted_finite {X : Type*} [AddCommMonoid X] [Module ℂ X]
    (s K : ℤ) (c : ℂ) (F : ℤ → X) (hF : ∀ r, K ≤ r → F r = 0) :
    (fun r ↦ c • localizationChoose s r • F r).HasFiniteSupport := by
  apply (Icc 0 K).finite_toSet.subset
  intro r hr
  apply mem_Icc.mpr
  constructor
  · by_contra! hn
    exact hr (by simp [localizationChoose, show ¬0 ≤ r by omega])
  · by_contra! hn
    apply hr
    change c • localizationChoose s r • F r = 0
    rw [hF r (by omega)]
    simp

private theorem opposite_iterate_point_expand
    {p q : ℤ} {u v : V} (hu : u ∈ A.grading p) (hv : v ∈ A.grading q)
    (l m n i : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    localizationChoose m i •
      oppositeModeAt B C (p + q - (l + i) - 1) (((A.field u)[[l + i]]) v) (m + n - i) f =
    ∑ b ∈ range ((q - A.grading_bounded_below.choose + 1).toNat),
      ∑ a ∈ range ((p - A.grading_bounded_below.choose + 1).toNat),
        ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) • ∑ᶠ j : ℕ,
          (localizationChoose m i * (((p + q - (l + i) - 1).negOnePow.val *
            Ring.choose (2 * p - l - 2 - a - i) j : ℤ) : ℂ)) •
          coproductDual B C
            (((A.field ((A.L 1 ^ a) u))[[l + (i + j)]]) ((A.L 1 ^ b) v))
            ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - (i + j)) f := by
  rw [oppositeModeAt_iterate_eq_tower_finsum B C hu hv]
  simp only [Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  obtain ⟨K, hK⟩ := opposite_iterate_truncate B C ((A.L 1 ^ a) u) ((A.L 1 ^ b) v)
    l ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a)) f
  have hG : (fun j : ℕ ↦
      (localizationChoose m i * (((p + q - (l + i) - 1).negOnePow.val *
        Ring.choose (2 * p - l - 2 - a - i) j : ℤ) : ℂ)) •
      coproductDual B C (((A.field ((A.L 1 ^ a) u))[[l + (i + j)]]) ((A.L 1 ^ b) v))
        ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - (i + j)) f).HasFiniteSupport :=
    shifted_nat_finite K i _ fun j hj ↦ by simp [hK _ hj]
  rw [smul_finsum' _ hG]
  have hs : (fun j : ℕ ↦ oppositeIterateTowerSummand B C u v p q l m n i a b j f).HasFiniteSupport :=
    shifted_nat_finite K i _ fun j hj ↦ by
      have hz := hK _ hj
      simp [oppositeIterateTowerSummand,
        show 2 * p + 2 * q - 2 * l - m - n - 4 - b - a - (i + j) =
          (2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - (i + j) by ring,
        hz]
  rw [smul_finsum' _ hs]
  refine finsum_congr fun j ↦ ?_
  simp only [oppositeIterateTowerSummand, Int.cast_mul, Int.cast_negOnePow, smul_smul]
  rw [show 2 * p - l - 2 - a - i = 2 * p - l - i - 2 - a by ring,
    show 2 * p + 2 * q - 2 * l - m - n - 4 - b - a - (i + j) =
      (2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - (i + j) by ring]
  congr 1
  ring

/-- The iterated opposite mode has the same ordered finite towers as the product side. -/
theorem opposite_iterates_eq_ordered_iterates
    {p q : ℤ} {u v : V} (hu : u ∈ A.grading p) (hv : v ∈ A.grading q)
    (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    (∑ᶠ i : ℤ, localizationChoose m i •
      oppositeModeAt B C (p + q - (l + i) - 1) (((A.field u)[[l + i]]) v) (m + n - i) f) =
      (-1 : ℂ) ^ (p + q) •
        ∑ b ∈ range ((q - A.grading_bounded_below.choose + 1).toNat),
        ∑ a ∈ range ((p - A.grading_bounded_below.choose + 1).toNat),
          ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) •
            ∑ᶠ r : ℤ, (((l + 1).negOnePow.val : ℤ) : ℂ) •
              localizationChoose (2 * p - l - m - 2 - a) r •
              coproductDual B C (((A.field ((A.L 1 ^ a) u))[[l + r]]) ((A.L 1 ^ b) v))
                ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - r) f := by
  classical
  let I := range ((q - A.grading_bounded_below.choose + 1).toNat)
  let J := range ((p - A.grading_bounded_below.choose + 1).toNat)
  let c (a b : ℕ) := (a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹
  let d (a : ℕ) : ℤ := 2 * p - l - 2 - a
  let F (b a : ℕ) (r : ℤ) :=
    coproductDual B C (((A.field ((A.L 1 ^ a) u))[[l + r]]) ((A.L 1 ^ b) v))
      ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a) - r) f
  let G (b a : ℕ) (i : ℤ) (j : ℕ) :=
    (localizationChoose m i * (((p + q - (l + i) - 1).negOnePow.val *
      Ring.choose (d a - i) j : ℤ) : ℂ)) • F b a (i + j)
  have htruncate (b a : ℕ) : ∃ K : ℤ, ∀ r, K ≤ r → F b a r = 0 := by
    simpa only [F] using opposite_iterate_truncate B C ((A.L 1 ^ a) u) ((A.L 1 ^ b) v)
      l ((2 * q - l - n - 2 - b) + (2 * p - l - m - 2 - a)) f
  have hrow' (b a : ℕ) : (fun i ↦ ∑ᶠ j : ℕ, G b a i j).HasFiniteSupport := by
    obtain ⟨K, hK⟩ := htruncate b a
    exact finsum_rows_finite K (G b a)
      (fun i j hi ↦ by simp [G, localizationChoose, show ¬0 ≤ i by omega])
      (fun i j hij ↦ by simp [G, hK _ hij])
  have hrow (b a : ℕ) :
      (fun i ↦ c a b • ∑ᶠ j : ℕ, G b a i j).HasFiniteSupport :=
    smul_finite_support _ (hrow' b a)
  have hpoint (i : ℤ) := opposite_iterate_point_expand B C hu hv l m n i f
  rw [finsum_congr hpoint]
  rw [← sum_finsum_comm I _ (fun b _ ↦
    finset_sum_finite_support J _ (fun a _ ↦ hrow b a))]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← sum_finsum_comm J _ (fun a _ ↦ hrow b a)]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← smul_finsum' _ (hrow' b a)]
  obtain ⟨K, hK⟩ := htruncate b a
  have h := opposite_iterate_finsum_block (F b a) K p q l m (d a) hK
  change (∑ᶠ i : ℤ, ∑ᶠ j : ℕ, G b a i j) = _ at h
  rw [h, smul_comm ((-1 : ℂ) ^ (p + q)) (c a b)]
  congr 1
  have hf : (fun r ↦ (((l + 1).negOnePow.val : ℤ) : ℂ) •
      localizationChoose (2 * p - l - m - 2 - a) r • F b a r).HasFiniteSupport :=
    localization_weighted_finite _ K _ (F b a) hK
  rw [smul_finsum' _ hf]
  refine finsum_congr fun r ↦ ?_
  simp only [Int.cast_negOnePow, smul_smul, d, mul_assoc]
  rw [show 2 * p - l - 2 - a - m = 2 * p - l - m - 2 - a by ring]

/-- At homogeneous inputs the actual opposite action satisfies the Borcherds coefficient identity. -/
theorem opposite_borcherds_homogeneous
    {p q : ℤ} {u v : V} (hu : u ∈ A.grading p) (hv : v ∈ A.grading q)
    (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) :
    (∑ᶠ i : ℤ, localizationSigned l i •
      (oppositeModeAt B C p u (l + m - i) (oppositeModeAt B C q v (n + i) f) -
       (-1 : ℂ) ^ l • oppositeModeAt B C q v (l + n - i) (oppositeModeAt B C p u (m + i) f))) =
    ∑ᶠ i : ℤ, localizationChoose m i •
      oppositeModeAt B C (p + q - (l + i) - 1) (((A.field u)[[l + i]]) v) (m + n - i) f := by
  rw [opposite_products_eq_ordered_iterates B C p q hu hv l m n f hf ht,
    opposite_iterates_eq_ordered_iterates B C hu hv l m n f]

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- The product-side Borcherds summand of the full state-linear opposite action. -/
def allStateOppositeProduct (u v : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (i : ℤ) : Module.Dual ℂ (M ⊗[ℂ] N) :=
  localizationSigned l i •
    (oppositeModes B C (l + m - i) u (oppositeModes B C (n + i) v f) -
     (-1 : ℂ) ^ l • oppositeModes B C (l + n - i) v (oppositeModes B C (m + i) u f))

/-- The iterate-side Borcherds summand of the full state-linear opposite action. -/
def allStateOppositeIterate (u v : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (i : ℤ) : Module.Dual ℂ (M ⊗[ℂ] N) :=
  localizationChoose m i • oppositeModes B C (m + n - i) (((A.field u)[[l + i]]) v) f

/-- Both nested opposite products have a common finite support from lower truncation of
the two inner fields on the same functional. -/
theorem allStateOppositeProduct_finite (u v : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (ht : ∀ z : V, RhoTruncated B C z f) :
    (allStateOppositeProduct B C u v l m n f).HasFiniteSupport := by
  obtain ⟨P, hP⟩ := oppositeModes_truncated B C u f ht
  obtain ⟨Q, hQ⟩ := oppositeModes_truncated B C v f ht
  let K := max (P - m) (Q - n)
  apply (Icc 0 K).finite_toSet.subset
  intro i hi
  apply mem_Icc.mpr
  constructor
  · by_contra! hn
    exact hi (by simp [allStateOppositeProduct, localizationSigned, localizationChoose,
      show ¬0 ≤ i by omega])
  · by_contra! hn
    have hp : P ≤ m + i := by dsimp [K] at hn; omega
    have hq : Q ≤ n + i := by dsimp [K] at hn; omega
    exact hi (by simp [allStateOppositeProduct, hP _ hp, hQ _ hq])

/-- Ordinary state-product truncation supplies finite support for the full opposite iterate. -/
theorem allStateOppositeIterate_finite (u v : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    (allStateOppositeIterate B C u v l m n f).HasFiniteSupport := by
  obtain ⟨K, hK⟩ := (A.field u).exists_forall_ncoeff_add_apply_eq_zero v l
  apply (Icc 0 (K : ℤ)).finite_toSet.subset
  intro i hi
  apply mem_Icc.mpr
  constructor
  · by_contra! hn
    exact hi (by simp [allStateOppositeIterate, localizationChoose, show ¬0 ≤ i by omega])
  · by_contra! hn
    have hz : ((A.field u)[[l + i]]) v = 0 := by
      rw [← Int.toNat_of_nonneg (show 0 ≤ i by omega)]
      exact hK _ (by omega)
    exact hi (by simp [allStateOppositeIterate, hz])

/-- The all-state coefficient identity follows from finite support and the actual
internal grading, preserving the same raw compatibility and truncation assumptions. -/
theorem opposite_borcherds_all_states (u v : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ht : ∀ z : V, RhoTruncated B C z f) :
    (∑ᶠ i : ℤ, allStateOppositeProduct B C u v l m n f i) =
    ∑ᶠ i : ℤ, allStateOppositeIterate B C u v l m n f i := by
  let P u v := allStateOppositeProduct B C u v l m n f
  let R u v := allStateOppositeIterate B C u v l m n f
  let E u v := (∑ᶠ i : ℤ, P u v i) = ∑ᶠ i : ℤ, R u v i
  have hP u v := allStateOppositeProduct_finite B C u v l m n f ht
  have hR u v := allStateOppositeIterate_finite B C u v l m n f
  have hadd_left (a b c : V) (ha : E a c) (hb : E b c) : E (a + b) c := by
    have h₁ (i : ℤ) : P (a + b) c i = P a c i + P b c i := by
      simp only [P, allStateOppositeProduct, map_add, LinearMap.add_apply, smul_add,
        sub_eq_add_neg, neg_add_rev]
      abel
    have h₂ (i : ℤ) : R (a + b) c i = R a c i + R b c i := by
      simp [R, allStateOppositeIterate, smul_add]
    dsimp only [E] at *
    rw [finsum_congr h₁, finsum_congr h₂, finsum_add_distrib (hP a c) (hP b c),
      finsum_add_distrib (hR a c) (hR b c), ha, hb]
  have hadd_right (a b c : V) (hb : E a b) (hc : E a c) : E a (b + c) := by
    have h₁ (i : ℤ) : P a (b + c) i = P a b i + P a c i := by
      simp only [P, allStateOppositeProduct, map_add, LinearMap.add_apply, smul_add,
        sub_eq_add_neg, neg_add_rev]
      abel
    have h₂ (i : ℤ) : R a (b + c) i = R a b i + R a c i := by
      simp [R, allStateOppositeIterate, smul_add]
    dsimp only [E] at *
    rw [finsum_congr h₁, finsum_congr h₂, finsum_add_distrib (hP a b) (hP a c),
      finsum_add_distrib (hR a b) (hR a c), hb, hc]
  have hmem (z : V) : z ∈ ⨆ d, A.grading d := by
    rw [A.isInternal_grading.submodule_iSup_eq_top]
    trivial
  change E u v
  induction hmem u using Submodule.iSup_induction' with
  | zero => simp [E, P, R, allStateOppositeProduct, allStateOppositeIterate]
  | add a b _ _ ha hb => exact hadd_left a b v ha hb
  | mem p u hu =>
    induction hmem v using Submodule.iSup_induction' with
    | zero => simp [E, P, R, allStateOppositeProduct, allStateOppositeIterate]
    | add a b _ _ ha hb => exact hadd_right u a b ha hb
    | mem q v hv =>
      dsimp only [E, P, R, allStateOppositeProduct, allStateOppositeIterate]
      have hweight (i : ℤ) : ((A.field u)[[l + i]]) v ∈ A.grading (p + q - (l + i) - 1) := by
        simpa [add_comm p q] using (A.hasWeight_field hu).map_mem (l + i) hv
      simp only [oppositeModes_homogeneous B C _ hu, oppositeModes_homogeneous B C _ hv,
        oppositeModes_homogeneous B C _ (hweight _)]
      exact opposite_borcherds_homogeneous B C hu hv l m n f hf ht

end TauCeti.VertexOperator.P1

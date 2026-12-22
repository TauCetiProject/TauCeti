/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.ModularForms.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Finset.Interval
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
public import TauCeti.Analysis.ODE.Complex.LinearSystem
public import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap
public import Mathlib.LinearAlgebra.Matrix.BilinearForm
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Weighted adjoints of Serre differential operators

This file defines the formal adjoint of a changing-weight Serre operator and its bilinear
concomitant.  The changing weights are part of the definitions: an operator of order `s` starting
in weight `k` has adjoint starting in weight `2 - k - 2s`.
-/

public section

open Complex UpperHalfPlane Derivative
open scoped Manifold Matrix MatrixGroups

namespace ModularForm

open scoped UpperHalfPlane

noncomputable section

local notation:max "𝒟" => (fun (k : ℂ) (r : ℕ) (f : ℍ → ℂ) =>
  Nat.rec (motive := fun _ => ℍ → ℂ) f
    (fun n g => serreDerivative (k + 2 * (n : ℂ)) g) r)

/-- The source weight of the weighted adjoint of an order-`s` operator starting in weight `k`. -/
def weightedAdjointWeight (s : ℕ) (k : ℂ) : ℂ := 2 - k - 2 * s

@[simp]
theorem weightedAdjointWeight_eq (s : ℕ) (k : ℂ) :
    weightedAdjointWeight s k = 2 - k - 2 * s := by
  rw [weightedAdjointWeight]

/-- The weighted formal adjoint of a changing-weight Serre operator. -/
def ChangingSerreOperator.weightedAdjoint {s : ℕ} (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ)
    (z : ℍ → ℂ) : ℍ → ℂ :=
  ∑ l : Fin (s + 1), (-1 : ℂ) ^ (l : ℕ) •
    𝒟 (2 - k - 2 * (l : ℕ)) l (L l * z)

/-- The sign-normalized weighted adjoint.  Its leading Serre coefficient is one when `L` is
monic. -/
@[expose]
def ChangingSerreOperator.normalizedWeightedAdjoint {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ) : ℍ → ℂ :=
  (-1 : ℂ) ^ s • ChangingSerreOperator.weightedAdjoint L k z

/-- The sign normalization is a nonzero scalar multiple of the raw weighted adjoint. -/
theorem ChangingSerreOperator.normalizedWeightedAdjoint_eq_sign_smul {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ) :
    ChangingSerreOperator.normalizedWeightedAdjoint L k z =
      (-1 : ℂ) ^ s • ChangingSerreOperator.weightedAdjoint L k z :=
  rfl

/-- Split the weighted adjoint into its lower-order terms and its explicit top term. -/
theorem ChangingSerreOperator.weightedAdjoint_eq_lower_add_top {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ) :
    ChangingSerreOperator.weightedAdjoint L k z =
      (∑ l : Fin s, (-1 : ℂ) ^ (l : ℕ) •
        𝒟 (2 - k - 2 * (l : ℕ)) l (L l.castSucc * z)) +
      (-1 : ℂ) ^ s • 𝒟 (2 - k - 2 * s) s
        (L ⟨s, Nat.lt_add_one s⟩ * z) := by
  rw [ChangingSerreOperator.weightedAdjoint, Fin.sum_univ_castSucc]
  rfl

/-- For a monic operator, sign normalization makes the top weighted-adjoint term monic. -/
theorem ChangingSerreOperator.normalizedWeightedAdjoint_eq_monicExpansion {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ) (hL : L ⟨s, Nat.lt_add_one s⟩ = 1) :
    ChangingSerreOperator.normalizedWeightedAdjoint L k z =
      𝒟 (weightedAdjointWeight s k) s z +
        (-1 : ℂ) ^ s • (∑ l : Fin s, (-1 : ℂ) ^ (l : ℕ) •
          𝒟 (2 - k - 2 * (l : ℕ)) l (L l.castSucc * z)) := by
  rw [ChangingSerreOperator.normalizedWeightedAdjoint,
    ChangingSerreOperator.weightedAdjoint_eq_lower_add_top L k z,
    hL]
  have hsign : (-1 : ℂ) ^ s * (-1 : ℂ) ^ s = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]
    norm_num
  ext x
  simp only [Pi.smul_apply, Pi.add_apply, smul_eq_mul, one_mul]
  rw [mul_add, ← mul_assoc, hsign, one_mul, add_comm]
  rfl

private theorem serreJet_succ_first (a : ℂ) (r : ℕ) (f : ℍ → ℂ) :
    𝒟 a (r + 1) f =
      𝒟 (a + 2) r (serreDerivative a f) := by
  induction r with
  | zero => simp
  | succ r ih =>
      calc
        𝒟 a ((r + 1) + 1) f =
            serreDerivative (a + 2 * ((r + 1 : ℕ) : ℂ))
              (𝒟 a (r + 1) f) :=
          rfl
        _ = serreDerivative (a + 2 * ((r + 1 : ℕ) : ℂ))
            (𝒟 (a + 2) r (serreDerivative a f)) := by rw [ih]
        _ = serreDerivative ((a + 2) + 2 * r)
            (𝒟 (a + 2) r (serreDerivative a f)) := by
          congr 1
          push_cast
          ring
        _ = 𝒟 (a + 2) (r + 1) (serreDerivative a f) := rfl

private theorem serreJet_succ_last (a : ℂ) (r : ℕ) (f : ℍ → ℂ) :
    𝒟 a (r + 1) f = serreDerivative (a + 2 * r) (𝒟 a r f) := by
  rfl

private theorem serreJet_slash_equivariant {k : ℤ} {F : ℍ → ℂ}
    (hF : MDiff F) {γ : SL(2, ℤ)} (r : ℕ) :
    𝒟 (k : ℂ) r F ∣[k + 2 * r] γ =
      𝒟 (k : ℂ) r (F ∣[k] γ) := by
  induction r with
  | zero => simp
  | succ r ih =>
      have hIter : MDiff (𝒟 (k : ℂ) r F) := by
        clear ih
        induction r with
        | zero => exact hF
        | succ r hr => exact serreDerivative_mdifferentiable _ hr
      have hstep := serreDerivative_slash_equivariant
        (k := k + 2 * (r : ℤ))
        (F := 𝒟 (k : ℂ) r F)
        hIter (γ := γ)
      rw [ih] at hstep
      have hparameter : ((k + 2 * (r : ℤ) : ℤ) : ℂ) = (k : ℂ) + 2 * (r : ℂ) := by
        push_cast
        ring
      have hslash : k + 2 * (r : ℤ) + 2 = k + 2 * ((r + 1 : ℕ) : ℤ) := by
        push_cast
        ring
      rw [hparameter, hslash] at hstep
      exact hstep

private theorem serreJet_slash_invariant {k : ℤ} {F : ℍ → ℂ}
    (hF : MDiff F) {γ : SL(2, ℤ)} (h : F ∣[k] γ = F) (r : ℕ) :
    𝒟 (k : ℂ) r F ∣[k + 2 * r] γ =
      𝒟 (k : ℂ) r F := by
  rw [serreJet_slash_equivariant hF r, h]

/-- The one-coefficient Green concomitant, defined recursively by integration by parts. -/
def serreLagrangeConcomitant (k : ℂ) : (r : ℕ) → (ℍ → ℂ) → (ℍ → ℂ) → (ℍ → ℂ)
  | 0, _, _ => 0
  | r + 1, g, y =>
      g * 𝒟 k r y -
        serreLagrangeConcomitant k r (serreDerivative (2 - k - 2 * (r + 1)) g) y

/-- The one-coefficient concomitant is holomorphic when both entries are holomorphic. -/
theorem serreLagrangeConcomitant_mdifferentiable (k : ℂ) (r : ℕ) {g y : ℍ → ℂ}
    (hg : MDiff g) (hy : MDiff y) : MDiff (serreLagrangeConcomitant k r g y) := by
  induction r generalizing g with
  | zero =>
      change MDiff (fun _ : ℍ ↦ (0 : ℂ))
      exact mdifferentiable_const
  | succ r ih =>
      have hJet : MDiff (𝒟 k r y) := by
        clear ih
        induction r with
        | zero => exact hy
        | succ r hr => exact serreDerivative_mdifferentiable _ hr
      exact (hg.mul hJet).sub
        (ih (serreDerivative_mdifferentiable _ hg))

/-- Slash covariance of the one-coefficient concomitant.  The complementary input weights make
every term on the left have weight zero. -/
theorem serreLagrangeConcomitant_slash_equivariant {k : ℤ} (r : ℕ) {g y : ℍ → ℂ}
    (hg : MDiff g) (hy : MDiff y) {γ : SL(2, ℤ)} :
    serreLagrangeConcomitant (k : ℂ) r g y ∣[(0 : ℤ)] γ =
      serreLagrangeConcomitant (k : ℂ) r
        (g ∣[2 - k - 2 * r] γ) (y ∣[k] γ) := by
  induction r generalizing g with
  | zero => simp [serreLagrangeConcomitant]
  | succ r ih =>
      have hweight : (2 - k - 2 * ((r + 1 : ℕ) : ℤ)) + (k + 2 * (r : ℤ)) = 0 := by
        push_cast
        ring
      have hprod :
          (g * 𝒟 (k : ℂ) r y) ∣[(0 : ℤ)] γ =
            (g ∣[2 - k - 2 * ((r + 1 : ℕ) : ℤ)] γ) *
              𝒟 (k : ℂ) r (y ∣[k] γ) := by
        rw [← hweight, ModularForm.mul_slash_SL2,
          serreJet_slash_equivariant hy r]
      have hparameter :
          ((2 - k - 2 * ((r + 1 : ℕ) : ℤ) : ℤ) : ℂ) =
            2 - (k : ℂ) - 2 * ((r : ℂ) + 1) := by
        push_cast
        ring
      have hderivWeight :
          2 - k - 2 * ((r + 1 : ℕ) : ℤ) + 2 = 2 - k - 2 * (r : ℤ) := by
        push_cast
        ring
      have hdg := serreDerivative_slash_equivariant
        (k := 2 - k - 2 * ((r + 1 : ℕ) : ℤ)) (F := g) hg (γ := γ)
      rw [hderivWeight, hparameter] at hdg
      have hrec := ih
        (g := serreDerivative (2 - (k : ℂ) - 2 * ((r : ℂ) + 1)) g)
        (serreDerivative_mdifferentiable _ hg)
      rw [serreLagrangeConcomitant, SlashAction.sub_slash, hprod, hrec]
      rw [hdg]
      rw [serreLagrangeConcomitant]

/-- The one-coefficient concomitant has weight zero when its two entries have the complementary
weights dictated by Green's identity. -/
theorem serreLagrangeConcomitant_slash_invariant {k : ℤ} (r : ℕ) {g y : ℍ → ℂ}
    (hg : MDiff g) (hy : MDiff y) {γ : SL(2, ℤ)}
    (hgInv : g ∣[2 - k - 2 * r] γ = g) (hyInv : y ∣[k] γ = y) :
    serreLagrangeConcomitant (k : ℂ) r g y ∣[(0 : ℤ)] γ =
      serreLagrangeConcomitant (k : ℂ) r g y := by
  rw [serreLagrangeConcomitant_slash_equivariant r hg hy, hgInv, hyInv]

/-- The recursive Green concomitant is the expected alternating double-sum kernel. -/
theorem serreLagrangeConcomitant_eq_sum (k : ℂ) (r : ℕ) (g y : ℍ → ℂ) :
    serreLagrangeConcomitant k r g y =
      ∑ j : Fin r, (-1 : ℂ) ^ (j : ℕ) •
        (𝒟 (2 - k - 2 * r) j g *
          𝒟 k (r - 1 - (j : ℕ)) y) := by
  induction r generalizing g with
  | zero => simp [serreLagrangeConcomitant]
  | succ r ih =>
      rw [serreLagrangeConcomitant, ih, Fin.sum_univ_succ]
      simp only [Fin.val_zero, pow_zero, one_smul,
        Nat.add_sub_cancel, Nat.sub_zero]
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      apply congrArg₂ (· + ·)
      · rfl
      · apply Finset.sum_congr rfl
        intro j _
        have hfirst :
            𝒟 (2 - k - 2 * r) j
                (serreDerivative (2 - k - 2 * (r + 1)) g) =
              𝒟 (2 - k - 2 * (r + 1)) ((j : ℕ) + 1) g := by
          rw [serreJet_succ_first]
          congr 2
          ring_nf
        ext x
        simp only [Pi.neg_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
        let B := 𝒟 k (r - 1 - (j : ℕ)) y x
        calc
          _ = -((-1 : ℂ) ^ (j : ℕ) *
              (𝒟 (2 - k - 2 * (r + 1)) ((j : ℕ) + 1) g x * B)) :=
            congrArg (fun q ↦ -((-1 : ℂ) ^ (j : ℕ) * (q * B)))
              (congrFun hfirst x)
          _ = _ := by
            dsimp [B]
            have hindex : r - 1 - (j : ℕ) = r - ((j : ℕ) + 1) := by omega
            rw [hindex]
            simp only [pow_succ]
            push_cast
            let C := 𝒟 (2 - k - 2 * (r + 1)) ((j : ℕ) + 1) g x
            let Y := 𝒟 k (r - ((j : ℕ) + 1)) y x
            change -((-1 : ℂ) ^ (j : ℕ) * (C * Y)) =
              ((-1 : ℂ) ^ (j : ℕ) * -1) * (C * Y)
            ring

/-- Green's identity for one coefficient and an arbitrary changing-weight iterate. -/
theorem serreDerivative_serreLagrangeConcomitant (k : ℂ) (r : ℕ) {g y : ℍ → ℂ}
    (hg : MDiff g) (hy : MDiff y) :
    serreDerivative 0 (serreLagrangeConcomitant k r g y) =
      g * 𝒟 k r y -
        (-1 : ℂ) ^ r • (𝒟 (2 - k - 2 * r) r g * y) := by
  induction r generalizing g with
  | zero =>
      have hzero : serreDerivative 0 (0 : ℍ → ℂ) = 0 := by
        rw [show (0 : ℍ → ℂ) = fun _ ↦ (0 : ℂ) by rfl, serreDerivative_eq,
          normalizedDerivOfComplex_const]
        ext z
        simp
      rw [serreLagrangeConcomitant, hzero]
      simp
  | succ r ih =>
      have hyJet : MDiff (𝒟 k r y) := by
        clear ih
        induction r with
        | zero => exact hy
        | succ r hr => exact serreDerivative_mdifferentiable _ hr
      rw [serreLagrangeConcomitant]
      rw [serreDerivative_sub 0
        (hg.mul hyJet)
        (serreLagrangeConcomitant_mdifferentiable k r
          (serreDerivative_mdifferentiable _ hg) hy)]
      have hprod := serreDerivative_mul (2 - k - 2 * (r + 1)) (k + 2 * r)
        (F := g) (G := 𝒟 k r y) hg hyJet
      have hweight : (2 - k - 2 * (r + 1) : ℂ) + (k + 2 * r) = 0 := by ring
      rw [hweight] at hprod
      rw [hprod, ih (serreDerivative_mdifferentiable _ hg)]
      have hshift :
          𝒟 (2 - k - 2 * r) r
              (serreDerivative (2 - k - 2 * (r + 1)) g) =
            𝒟 (2 - k - 2 * (r + 1)) (r + 1) g := by
        rw [serreJet_succ_first]
        congr 2
        ring_nf
      rw [hshift]
      have hyshift :
          serreDerivative (k + 2 * r) (𝒟 k r y) =
            𝒟 k (r + 1) y :=
        rfl
      rw [hyshift]
      have hbase : (2 - k - 2 * ((r + 1 : ℕ) : ℂ)) = -k - 2 * (r : ℂ) := by
        push_cast
        ring
      rw [hbase]
      ext x
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul, pow_succ]
      ring_nf

/-- The Serre derivative commutes with finite sums of holomorphic functions. -/
theorem serreDerivative_finsetSum {ι : Type*} (t : Finset ι) (a : ℂ)
    (f : ι → ℍ → ℂ) (hf : ∀ i ∈ t, MDiff (f i)) :
    serreDerivative a (∑ i ∈ t, f i) = ∑ i ∈ t, serreDerivative a (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty =>
      rw [Finset.sum_empty]
      rw [show (0 : ℍ → ℂ) = fun _ ↦ (0 : ℂ) by rfl, serreDerivative_eq,
        normalizedDerivOfComplex_const]
      ext z
      simp
  | @insert i t hi ih =>
      rw [Finset.sum_insert hi, serreDerivative_add a (hf i (by simp))]
      · rw [Finset.sum_insert hi, ih]
        intro j hj
        exact hf j (by simp [hj])
      · exact MDifferentiable.sum fun j hj ↦ hf j (by simp [hj])

/-- Natural scalar multiplication preserves holomorphy. -/
theorem mdifferentiable_nsmul (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) : MDiff (n • f) := by
  rw [show n • f = (n : ℂ) • f by ext; simp]
  exact MDifferentiable.const_smul (n : ℂ) hf

/-- The Serre derivative commutes with natural scalar multiplication. -/
theorem serreDerivative_nsmul (a : ℂ) (n : ℕ) {f : ℍ → ℂ} (hf : MDiff f) :
    serreDerivative a (n • f) = n • serreDerivative a f := by
  rw [show n • f = (n : ℂ) • f by ext; simp, serreDerivative_smul a (n : ℂ) hf]
  ext
  simp

private theorem serreJet_mul (a b : ℂ) (r : ℕ) {f g : ℍ → ℂ}
    (hf : MDiff f) (hg : MDiff g) :
    𝒟 (a + b) r (f * g) =
      ∑ j ∈ Finset.range (r + 1), r.choose j •
        (𝒟 a (r - j) f * 𝒟 b j g) := by
  have hjetF : ∀ q, MDiff (𝒟 a q f) := by
    intro q
    induction q with
    | zero => exact hf
    | succ q hq => exact serreDerivative_mdifferentiable _ hq
  have hjetG : ∀ q, MDiff (𝒟 b q g) := by
    intro q
    induction q with
    | zero => exact hg
    | succ q hq => exact serreDerivative_mdifferentiable _ hq
  induction r with
  | zero => simp
  | succ r ih =>
      change serreDerivative (a + b + 2 * (r : ℂ)) (𝒟 (a + b) r (f * g)) = _
      rw [ih]
      rw [serreDerivative_finsetSum (Finset.range (r + 1))]
      · calc
          _ =
              (∑ j ∈ Finset.range (r + 1), r.choose j •
                (𝒟 a (r + 1 - j) f *
                  𝒟 b j g)) +
              ∑ j ∈ Finset.range (r + 1), r.choose j •
                (𝒟 a (r - j) f *
                  𝒟 b (j + 1) g) := by
            rw [← Finset.sum_add_distrib]
            apply Finset.sum_congr rfl
            intro j hj
            have hjle : j ≤ r := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
            have hleft := hjetF (r - j)
            have hright := hjetG j
            have hweight :
                (a + 2 * ((r - j : ℕ) : ℂ)) + (b + 2 * (j : ℂ)) =
                  a + b + 2 * (r : ℂ) := by
              push_cast [Nat.cast_sub hjle]
              ring
            rw [serreDerivative_nsmul _ _ (hleft.mul hright)]
            rw [← hweight, serreDerivative_mul _ _ hleft hright]
            rw [show serreDerivative (a + 2 * ((r - j : ℕ) : ℂ))
                (𝒟 a (r - j) f) = 𝒟 a (r - j + 1) f by rfl]
            rw [show serreDerivative (b + 2 * (j : ℂ)) (𝒟 b j g) =
                𝒟 b (j + 1) g by rfl]
            rw [nsmul_add]
            have hindex : r - j + 1 = r + 1 - j := by omega
            rw [hindex]
          _ = ∑ j ∈ Finset.range (r + 2), (r + 1).choose j •
              (𝒟 a (r + 1 - j) f *
                𝒟 b j g) := by
            symm
            simpa only [Nat.add_sub_cancel] using
              (Finset.sum_choose_succ_nsmul
                (fun j q ↦ 𝒟 a q f * 𝒟 b j g) r)
      · intro j _
        exact mdifferentiable_nsmul _
          ((hjetF (r - j)).mul (hjetG j))

/-- A weighted-adjoint summand expanded in derivatives of its coefficient and argument. -/
theorem ChangingSerreOperator.weightedAdjointTerm_eq_sum {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (l : Fin (s + 1)) {z : ℍ → ℂ}
    (hL : MDiff (L l)) (hz : MDiff z) :
    𝒟 (2 - k - 2 * (l : ℕ)) l (L l * z) =
      ∑ j ∈ Finset.range ((l : ℕ) + 1), (l : ℕ).choose j •
        (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) *
          𝒟 (weightedAdjointWeight s k) j z) := by
  have hls : (l : ℕ) ≤ s := Nat.le_of_lt_succ l.isLt
  have hweight :
      2 * ((s - (l : ℕ) : ℕ) : ℂ) + weightedAdjointWeight s k =
        2 - k - 2 * (l : ℕ) := by
    rw [weightedAdjointWeight]
    push_cast [Nat.cast_sub hls]
    ring
  rw [← hweight]
  exact serreJet_mul _ _ (l : ℕ) hL hz

/-- Reindex a triangular sum over natural numbers as a square sum over finite indices, provided
the summand vanishes above the triangle. -/
theorem sum_fin_triangle {M : Type*} [AddCommMonoid M] (s : ℕ)
    (f : Fin (s + 1) → ℕ → M)
    (hf : ∀ (l : Fin (s + 1)) (j : ℕ), (l : ℕ) < j → f l j = 0) :
    ∑ l : Fin (s + 1), ∑ j ∈ Finset.range ((l : ℕ) + 1), f l j =
      ∑ j : Fin (s + 1), ∑ l : Fin (s + 1), f l j := by
  calc
    _ = ∑ l : Fin (s + 1), ∑ j : Fin (s + 1), f l j := by
      apply Finset.sum_congr rfl
      intro l _
      rw [Fin.sum_univ_eq_sum_range]
      apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_of_lt l.isLt))
      intro j _ hjl
      apply hf
      exact Nat.lt_of_not_ge (fun hjle ↦ hjl (Finset.mem_range.mpr (Nat.lt_succ_of_le hjle)))
    _ = _ := Finset.sum_comm

/-- The coefficient of derivative order `j` in the sign-normalized weighted adjoint. -/
def ChangingSerreOperator.normalizedWeightedAdjointCoefficient {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (j : Fin (s + 1)) : ℍ → ℂ :=
  ∑ l : Fin (s + 1), (-1 : ℂ) ^ (s + (l : ℕ)) •
    ((l : ℕ).choose (j : ℕ) •
      𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - (j : ℕ)) (L l))

/-- Explicit normalized weighted-adjoint coefficients are holomorphic when the original
coefficients are. -/
theorem ChangingSerreOperator.normalizedWeightedAdjointCoefficient_mdifferentiable {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hL : ∀ l, MDiff (L l)) (j : Fin (s + 1)) :
    MDiff (ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j) := by
  rw [ChangingSerreOperator.normalizedWeightedAdjointCoefficient]
  apply MDifferentiable.sum
  intro l _
  have hJet : MDiff (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ))
      ((l : ℕ) - (j : ℕ)) (L l)) := by
    induction (l : ℕ) - (j : ℕ) with
    | zero => exact hL l
    | succ q hq => exact serreDerivative_mdifferentiable _ hq
  exact MDifferentiable.const_smul _ (mdifferentiable_nsmul _ hJet)

/-- A finite sum of functions with meromorphic cusp functions again has a meromorphic cusp
function. -/
theorem meromorphicAt_cuspFunction_finsetSum {ι : Type*}
    {S : Finset ι} {F : ι → ℍ → ℂ}
    (hF : ∀ i ∈ S, MeromorphicAt (cuspFunction h (F i)) 0) :
    MeromorphicAt (cuspFunction h (∑ i ∈ S, F i)) 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
      exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_const (h := h) (c := 0)
  | @insert i S hi ih =>
      rw [Finset.sum_insert hi]
      exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_add
        (hF i (Finset.mem_insert_self i S))
        (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- If the differentiated original coefficients have supplied finite cusp principal parts, then
every explicit coefficient of the normalized weighted adjoint has one as well.  No condition is
placed on arbitrary analytic solutions. -/
theorem ChangingSerreOperator.normalizedWeightedAdjointCoefficient_finitePrincipalPart {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (h : ℝ) (j : Fin (s + 1))
    (hterms : ∀ l : Fin (s + 1),
      MeromorphicAt
        (cuspFunction h
          ((-1 : ℂ) ^ (s + (l : ℕ)) •
            ((l : ℕ).choose (j : ℕ) •
              𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ))
                ((l : ℕ) - (j : ℕ)) (L l)))) 0) :
    MeromorphicAt
      (cuspFunction h (ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j)) 0 := by
  rw [ChangingSerreOperator.normalizedWeightedAdjointCoefficient]
  apply meromorphicAt_cuspFunction_finsetSum
  intro l _
  exact hterms l

/-- The coefficient of derivative order `j` in the normalized adjoint has weight `2(s-j)`. -/
theorem ChangingSerreOperator.normalizedWeightedAdjointCoefficient_slash_invariant {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hL : ∀ l, MDiff (L l)) (j : Fin (s + 1))
    {γ : SL(2, ℤ)}
    (hInv : ∀ l : Fin (s + 1), L l ∣[(2 * (s - (l : ℕ) : ℕ) : ℤ)] γ = L l) :
    ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j
        ∣[(2 * (s - (j : ℕ) : ℕ) : ℤ)] γ =
      ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j := by
  classical
  rw [ChangingSerreOperator.normalizedWeightedAdjointCoefficient, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hjl : (j : ℕ) ≤ (l : ℕ)
  · have hls : (l : ℕ) ≤ s := Nat.le_of_lt_succ l.isLt
    have hjs : (j : ℕ) ≤ s := hjl.trans hls
    have hiter := serreJet_slash_invariant
      (k := (2 * (s - (l : ℕ) : ℕ) : ℤ)) (hL l) (hInv l) ((l : ℕ) - (j : ℕ))
    have hparameter :
        ((2 * (s - (l : ℕ) : ℕ) : ℤ) : ℂ) =
          2 * ((s - (l : ℕ) : ℕ) : ℂ) := by
      push_cast
      ring
    have hweight :
        (2 * (s - (l : ℕ) : ℕ) : ℤ) +
            2 * (((l : ℕ) - (j : ℕ) : ℕ) : ℤ) =
          (2 * (s - (j : ℕ) : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub hls, Nat.cast_sub hjl, Nat.cast_sub hjs]
      ring
    rw [hparameter, hweight] at hiter
    rw [show (-1 : ℂ) ^ (s + (l : ℕ)) •
          ((l : ℕ).choose (j : ℕ) •
            𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ))
              ((l : ℕ) - (j : ℕ)) (L l)) =
        (((-1 : ℂ) ^ (s + (l : ℕ))) * (l : ℕ).choose (j : ℕ)) •
          𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ))
            ((l : ℕ) - (j : ℕ)) (L l) by ext; simp [mul_assoc]]
    rw [ModularForm.SL_smul_slash, hiter]
  · have hlt : (l : ℕ) < (j : ℕ) := Nat.lt_of_not_ge hjl
    simp [Nat.choose_eq_zero_of_lt hlt]

/-- Sign normalization makes the top explicit adjoint coefficient equal to one for a monic
operator. -/
theorem ChangingSerreOperator.normalizedWeightedAdjointCoefficient_top {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hL : L ⟨s, Nat.lt_add_one s⟩ = 1) :
    ChangingSerreOperator.normalizedWeightedAdjointCoefficient L ⟨s, Nat.lt_add_one s⟩ = 1 := by
  classical
  rw [ChangingSerreOperator.normalizedWeightedAdjointCoefficient]
  rw [Finset.sum_eq_single ⟨s, Nat.lt_add_one s⟩]
  · rw [hL]
    ext x
    simp
  · intro l _ hl
    have hlt : (l : ℕ) < s := by
      have hle : (l : ℕ) ≤ s := Nat.le_of_lt_succ l.isLt
      exact lt_of_le_of_ne hle (fun h ↦ hl (Fin.ext h))
    simp [Nat.choose_eq_zero_of_lt hlt]
  · simp

/-- The normalized weighted adjoint is the changing-weight operator with the explicit triangular
coefficients above. -/
theorem ChangingSerreOperator.normalizedWeightedAdjoint_eq_apply_coefficients {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hz : MDiff z) :
    ChangingSerreOperator.normalizedWeightedAdjoint L k z =
      ∑ j : Fin (s + 1), ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j *
        𝒟 (weightedAdjointWeight s k) j z := by
  classical
  rw [ChangingSerreOperator.normalizedWeightedAdjoint,
    ChangingSerreOperator.weightedAdjoint]
  simp_rw [ChangingSerreOperator.weightedAdjointTerm_eq_sum L k _ (hL _) hz]
  unfold ChangingSerreOperator.normalizedWeightedAdjointCoefficient
  ext x
  simp only [Pi.smul_apply, Pi.mul_apply, Finset.sum_apply, smul_eq_mul]
  have hsum := sum_fin_triangle s
    (fun l j ↦ (-1 : ℂ) ^ s * ((-1 : ℂ) ^ (l : ℕ) *
      (((l : ℕ).choose j : ℂ) *
        (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) x *
          𝒟 (weightedAdjointWeight s k) j z x))))
    (by
      intro l j hlj
      simp [Nat.choose_eq_zero_of_lt hlj])
  convert hsum using 1
  · conv_lhs => rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro l _
    calc
      _ = (-1 : ℂ) ^ s *
          (∑ j ∈ Finset.range ((l : ℕ) + 1), (-1 : ℂ) ^ (l : ℕ) *
            ((l : ℕ).choose j •
              (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) x *
                𝒟 (weightedAdjointWeight s k) j z x))) := by
        apply congrArg (fun q ↦ (-1 : ℂ) ^ s * q)
        simpa only using (Finset.mul_sum (s := Finset.range ((l : ℕ) + 1))
          (f := fun j ↦ (l : ℕ).choose j •
            (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) x *
              𝒟 (weightedAdjointWeight s k) j z x)) ((-1 : ℂ) ^ (l : ℕ)))
      _ = ∑ j ∈ Finset.range ((l : ℕ) + 1), (-1 : ℂ) ^ s *
          ((-1 : ℂ) ^ (l : ℕ) * ((l : ℕ).choose j •
            (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) x *
              𝒟 (weightedAdjointWeight s k) j z x))) := by
        simpa only using (Finset.mul_sum (s := Finset.range ((l : ℕ) + 1))
          (f := fun j ↦ (-1 : ℂ) ^ (l : ℕ) * ((l : ℕ).choose j •
            (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) x *
              𝒟 (weightedAdjointWeight s k) j z x))) ((-1 : ℂ) ^ s))
      _ = _ := by
        apply Finset.sum_congr rfl
        intro j _
        ring
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- The bilinear concomitant associated to a changing-weight Serre operator. -/
def ChangingSerreOperator.concomitant {s : ℕ} (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ)
    (y z : ℍ → ℂ) : ℍ → ℂ :=
  ∑ l : Fin s, serreLagrangeConcomitant k ((l : ℕ) + 1) (L (Fin.succ l) * z) y

/-- If the coefficient of derivative order `l` has weight `2(s-l)`, the full concomitant is
slash-covariant in a weight-`k` entry and a weight-`2-k-2s` partner. -/
theorem ChangingSerreOperator.concomitant_slash_equivariant {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℤ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) {γ : SL(2, ℤ)}
    (hLInv : ∀ l : Fin (s + 1),
      L l ∣[((2 * (s - (l : ℕ)) : ℕ) : ℤ)] γ = L l) :
    ChangingSerreOperator.concomitant L (k : ℂ) y z ∣[(0 : ℤ)] γ =
      ChangingSerreOperator.concomitant L (k : ℂ) (y ∣[k] γ) (z ∣[2 - k - 2 * s] γ) := by
  rw [ChangingSerreOperator.concomitant, SlashAction.sum_slash]
  apply Finset.sum_congr rfl
  intro l _
  have hl : (l : ℕ) + 1 ≤ s := l.isLt
  have hweight :
      (((2 * (s - ((l : ℕ) + 1)) : ℕ) : ℤ) + (2 - k - 2 * (s : ℤ))) =
        2 - k - 2 * (((l : ℕ) + 1 : ℕ) : ℤ) := by
    omega
  have hprod :
      (L (Fin.succ l) * z) ∣[2 - k - 2 * (((l : ℕ) + 1 : ℕ) : ℤ)] γ =
        L (Fin.succ l) * (z ∣[2 - k - 2 * s] γ) := by
    have hcoeffInv :
        L (Fin.succ l) ∣[((2 * (s - ((l : ℕ) + 1)) : ℕ) : ℤ)] γ =
          L (Fin.succ l) := by
      simpa only [Fin.val_succ] using hLInv (Fin.succ l)
    rw [← hweight, ModularForm.mul_slash_SL2, hcoeffInv]
  rw [serreLagrangeConcomitant_slash_equivariant ((l : ℕ) + 1)
    ((hL (Fin.succ l)).mul hz) hy, hprod]

/-- In particular, invariant solutions have a weight-zero invariant concomitant. -/
theorem ChangingSerreOperator.concomitant_slash_invariant {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℤ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) {γ : SL(2, ℤ)}
    (hLInv : ∀ l : Fin (s + 1),
      L l ∣[((2 * (s - (l : ℕ)) : ℕ) : ℤ)] γ = L l)
    (hyInv : y ∣[k] γ = y) (hzInv : z ∣[2 - k - 2 * s] γ = z) :
    ChangingSerreOperator.concomitant L (k : ℂ) y z ∣[(0 : ℤ)] γ =
      ChangingSerreOperator.concomitant L (k : ℂ) y z := by
  rw [ChangingSerreOperator.concomitant_slash_equivariant L k hL hy hz hLInv, hyInv, hzInv]

/-- The concomitant in the explicit double-sum form of the Lagrange identity. -/
theorem ChangingSerreOperator.concomitant_eq_doubleSum {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (y z : ℍ → ℂ) :
    ChangingSerreOperator.concomitant L k y z =
      ∑ l : Fin s, ∑ j : Fin ((l : ℕ) + 1), (-1 : ℂ) ^ (j : ℕ) •
        (𝒟 (2 - k - 2 * (((l : ℕ) + 1 : ℕ) : ℂ)) j
            (L (Fin.succ l) * z) *
          𝒟 k (((l : ℕ) + 1) - 1 - (j : ℕ)) y) := by
  rw [ChangingSerreOperator.concomitant]
  apply Finset.sum_congr rfl
  intro l _
  exact serreLagrangeConcomitant_eq_sum k ((l : ℕ) + 1) (L (Fin.succ l) * z) y

/-- The value of the concomitant written entirely in the two order-`s` Serre jets.  The inner
Leibniz sum makes the antidiagonal leading part and all lower-total-order terms explicit. -/
def ChangingSerreOperator.concomitantJetPairing {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (_k : ℂ) (x : ℍ)
    (u v : Fin s → ℂ) : ℂ :=
  ∑ l : Fin s, ∑ j : Fin ((l : ℕ) + 1), (-1 : ℂ) ^ (j : ℕ) *
    ((∑ m : Fin ((j : ℕ) + 1), ((j : ℕ).choose (m : ℕ) : ℂ) *
      𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ))
        ((j : ℕ) - (m : ℕ)) (L (Fin.succ l)) x *
          v (Fin.castLE
            ((Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)).trans
              (Nat.succ_le_of_lt l.isLt)) m)) *
      u ⟨(l : ℕ) - (j : ℕ), by omega⟩)

/-- The explicit finite initial-jet expression, packaged as a bilinear form. -/
@[expose]
def ChangingSerreOperator.concomitantJetPairingBilinForm {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) :
    LinearMap.BilinForm ℂ (Fin s → ℂ) :=
  LinearMap.mk₂ ℂ (ChangingSerreOperator.concomitantJetPairing L k x)
    (by
      intro u₁ u₂ v
      simp only [ChangingSerreOperator.concomitantJetPairing, Pi.add_apply]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring_nf)
    (by
      intro c u v
      simp [ChangingSerreOperator.concomitantJetPairing, Finset.mul_sum,
        mul_assoc, mul_left_comm])
    (by
      intro u v₁ v₂
      simp only [ChangingSerreOperator.concomitantJetPairing, Pi.add_apply, mul_add,
        Finset.sum_add_distrib]
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro l _
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring_nf)
    (by
      intro c u v
      simp only [ChangingSerreOperator.concomitantJetPairing, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro l _
      apply Finset.sum_congr rfl
      intro j _
      have hinner :
          (∑ m : Fin ((j : ℕ) + 1), ((j : ℕ).choose (m : ℕ) : ℂ) *
            𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ))
              ((j : ℕ) - (m : ℕ)) (L (Fin.succ l)) x *
                (c * v (Fin.castLE
                  ((Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)).trans
                    (Nat.succ_le_of_lt l.isLt)) m))) =
            c * ∑ m : Fin ((j : ℕ) + 1), ((j : ℕ).choose (m : ℕ) : ℂ) *
              𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ))
                ((j : ℕ) - (m : ℕ)) (L (Fin.succ l)) x *
                  v (Fin.castLE
                    ((Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)).trans
                      (Nat.succ_le_of_lt l.isLt)) m) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro m _
        ring_nf
      rw [hinner]
      ring_nf)

/-- The analytic concomitant at a point is exactly its explicit finite initial-jet form. -/
theorem ChangingSerreOperator.concomitant_apply_eq_jetPairing {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hz : MDiff z) (x : ℍ) :
    ChangingSerreOperator.concomitant L k y z x = ChangingSerreOperator.concomitantJetPairing L k x
      (fun i ↦ 𝒟 k i y x)
      (fun i ↦ 𝒟 (weightedAdjointWeight s k) i z x) := by
  rw [ChangingSerreOperator.concomitant_eq_doubleSum L k y z,
    ChangingSerreOperator.concomitantJetPairing]
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  have hl : (l : ℕ) + 1 ≤ s := l.isLt
  have hweight :
      2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ) + weightedAdjointWeight s k =
        2 - k - 2 * (((l : ℕ) + 1 : ℕ) : ℂ) := by
    rw [weightedAdjointWeight]
    push_cast [Nat.cast_sub hl]
    ring
  rw [← hweight]
  calc
    _ = (-1 : ℂ) ^ (j : ℕ) *
        ((∑ m ∈ Finset.range ((j : ℕ) + 1), (j : ℕ).choose m •
          (𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ)) ((j : ℕ) - m)
              (L (Fin.succ l)) *
            𝒟 (weightedAdjointWeight s k) m z)) x *
          𝒟 k (((l : ℕ) + 1) - 1 - (j : ℕ)) y x) := by
      exact congrArg
        (fun q ↦ (-1 : ℂ) ^ (j : ℕ) *
          (q * 𝒟 k (((l : ℕ) + 1) - 1 - (j : ℕ)) y x))
        (congrFun (serreJet_mul _ _ (j : ℕ) (hL (Fin.succ l)) hz) x)
    _ = _ := by
      simp only [Finset.sum_apply, Pi.mul_apply, nsmul_eq_mul]
      rw [← Fin.sum_univ_eq_sum_range]
      congr 2
      · apply Finset.sum_congr rfl
        intro m _
        rw [show (Fin.castLE
          ((Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)).trans
            (Nat.succ_le_of_lt l.isLt)) m : ℕ) = (m : ℕ) from rfl]
        simp only [Pi.natCast_apply]
        ring_nf

/-- The initial-jet matrix, with the adjoint jet coordinates put in reverse order. -/
@[expose]
def ChangingSerreOperator.concomitantJetMatrix {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦ ChangingSerreOperator.concomitantJetPairing L k x (Pi.single i 1) (Pi.single j.rev 1)

/-- Reversing the adjoint jet coordinates makes the initial concomitant matrix upper
triangular. -/
theorem ChangingSerreOperator.concomitantJetMatrix_eq_zero_of_lt {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) {i j : Fin s} (hji : j < i) :
    ChangingSerreOperator.concomitantJetMatrix L k x i j = 0 := by
  classical
  rw [ChangingSerreOperator.concomitantJetMatrix,
    ChangingSerreOperator.concomitantJetPairing]
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro q _
  by_cases hy : (⟨(l : ℕ) - (q : ℕ), by omega⟩ : Fin s) = i
  · apply mul_eq_zero_of_right
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro m _
    let hm : Fin s := Fin.castLE
      ((Nat.succ_le_succ (Nat.le_of_lt_succ q.isLt)).trans
        (Nat.succ_le_of_lt l.isLt)) m
    by_cases hv : hm = j.rev
    · have hmy : (m : ℕ) = (j.rev : ℕ) := by simpa [hm] using congrArg Fin.val hv
      have hiy : (i : ℕ) = (l : ℕ) - (q : ℕ) := by
        simpa using congrArg Fin.val hy.symm
      have hjrev : (j.rev : ℕ) = s - ((j : ℕ) + 1) := by simp
      exfalso
      omega
    · simp [hm, hv]
  · simp [Pi.single_apply, hy]

private def diagonalConcomitantTerm {s : ℕ} (L : Fin (s + 1) → ℍ → ℂ) (x : ℍ)
    (i l : Fin s) (q : Fin ((l : ℕ) + 1)) : ℂ :=
  (-1 : ℂ) ^ (q : ℕ) *
    ((∑ m : Fin ((q : ℕ) + 1), ((q : ℕ).choose (m : ℕ) : ℂ) *
      𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ)) ((q : ℕ) - (m : ℕ))
        (L (Fin.succ l)) x *
          (Pi.single i.rev (1 : ℂ) : Fin s → ℂ) (Fin.castLE
            ((Nat.succ_le_succ (Nat.le_of_lt_succ q.isLt)).trans
              (Nat.succ_le_of_lt l.isLt)) m)) *
      (Pi.single i (1 : ℂ) : Fin s → ℂ) ⟨(l : ℕ) - (q : ℕ), by omega⟩)

private theorem diagonalConcomitantTerm_selected {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (x : ℍ) (i l₀ : Fin s) (hl₀ : (l₀ : ℕ) = s - 1) :
    let q₀ : Fin ((l₀ : ℕ) + 1) := ⟨i.rev, by simp [hl₀]; omega⟩
    diagonalConcomitantTerm L x i l₀ q₀ = (-1 : ℂ) ^ (i.rev : ℕ) := by
  classical
  dsimp only
  let q₀ : Fin ((l₀ : ℕ) + 1) := ⟨i.rev, by simp [hl₀]; omega⟩
  have hq₀ : (q₀ : ℕ) = (i.rev : ℕ) := rfl
  let m₀ : Fin ((q₀ : ℕ) + 1) := ⟨i.rev, by simp [hq₀]⟩
  rw [diagonalConcomitantTerm, Finset.sum_eq_single m₀]
  · have hsucc : Fin.succ l₀ = ⟨s, Nat.lt_add_one s⟩ := by
      apply Fin.ext
      simp [hl₀]
      omega
    have hy₀ : (⟨(l₀ : ℕ) - (q₀ : ℕ), by omega⟩ : Fin s) = i := by
      apply Fin.ext
      simp [hl₀, hq₀]
      omega
    have hv₀ : Fin.castLE
        ((Nat.succ_le_succ (Nat.le_of_lt_succ q₀.isLt)).trans
          (Nat.succ_le_of_lt l₀.isLt)) m₀ = i.rev := Fin.ext rfl
    rw [show (Pi.single i (1 : ℂ) : Fin s → ℂ)
        ⟨(l₀ : ℕ) - (q₀ : ℕ), by omega⟩ = 1 by simp [hy₀],
      show (Pi.single i.rev (1 : ℂ) : Fin s → ℂ) (Fin.castLE
        ((Nat.succ_le_succ (Nat.le_of_lt_succ q₀.isLt)).trans
          (Nat.succ_le_of_lt l₀.isLt)) m₀) = 1 by simp [hv₀]]
    simp [show (m₀ : ℕ) = (i.rev : ℕ) from rfl, hsucc, hLmonic]
  · intro m _ hm
    have hmval : (m : ℕ) ≠ (i.rev : ℕ) := fun h ↦ hm (Fin.ext h)
    have hcast : Fin.castLE
        ((Nat.succ_le_succ (Nat.le_of_lt_succ q₀.isLt)).trans
          (Nat.succ_le_of_lt l₀.isLt)) m ≠ i.rev := by
      intro h
      exact hmval (by simpa using congrArg Fin.val h)
    simp [hcast]
  · simp

private theorem diagonalConcomitantTerm_other_q {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (x : ℍ) (i : Fin s)
    (l₀ : Fin s) (hl₀ : (l₀ : ℕ) = s - 1) (q : Fin ((l₀ : ℕ) + 1))
    (hq : q ≠ ⟨i.rev, by simp [hl₀]; omega⟩) :
    diagonalConcomitantTerm L x i l₀ q = 0 := by
  classical
  rw [diagonalConcomitantTerm]
  by_cases hy : (⟨(l₀ : ℕ) - (q : ℕ), by omega⟩ : Fin s) = i
  · apply mul_eq_zero_of_right
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro m _
    let hm : Fin s := Fin.castLE
      ((Nat.succ_le_succ (Nat.le_of_lt_succ q.isLt)).trans
        (Nat.succ_le_of_lt l₀.isLt)) m
    by_cases hv : hm = i.rev
    · have hmy : (m : ℕ) = (i.rev : ℕ) := by simpa [hm] using congrArg Fin.val hv
      have hiy : (i : ℕ) = (l₀ : ℕ) - (q : ℕ) := by
        simpa using congrArg Fin.val hy.symm
      have hirev : (i.rev : ℕ) = s - ((i : ℕ) + 1) := by simp
      exfalso
      apply hq
      apply Fin.ext
      simp only
      omega
    · simp [hm, hv]
  · simp [Pi.single_apply, hy]

private theorem diagonalConcomitantTerm_other_l {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (x : ℍ) (i l₀ : Fin s)
    (hl₀ : (l₀ : ℕ) = s - 1) (l : Fin s) (hl : l ≠ l₀) :
    ∑ q, diagonalConcomitantTerm L x i l q = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro q _
  rw [diagonalConcomitantTerm]
  by_cases hy : (⟨(l : ℕ) - (q : ℕ), by omega⟩ : Fin s) = i
  · apply mul_eq_zero_of_right
    apply mul_eq_zero_of_left
    apply Finset.sum_eq_zero
    intro m _
    let hm : Fin s := Fin.castLE
      ((Nat.succ_le_succ (Nat.le_of_lt_succ q.isLt)).trans
        (Nat.succ_le_of_lt l.isLt)) m
    by_cases hv : hm = i.rev
    · have hmy : (m : ℕ) = (i.rev : ℕ) := by simpa [hm] using congrArg Fin.val hv
      have hiy : (i : ℕ) = (l : ℕ) - (q : ℕ) := by
        simpa using congrArg Fin.val hy.symm
      have hirev : (i.rev : ℕ) = s - ((i : ℕ) + 1) := by simp
      exfalso
      apply hl
      apply Fin.ext
      rw [hl₀]
      omega
    · simp [hm, hv]
  · simp [Pi.single_apply, hy]

/-- For a monic operator, every diagonal entry of the reversed jet matrix is the expected
nonzero antidiagonal sign. -/
theorem ChangingSerreOperator.concomitantJetMatrix_apply_self {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) (i : Fin s) :
    ChangingSerreOperator.concomitantJetMatrix L k x i i = (-1 : ℂ) ^ (i.rev : ℕ) := by
  classical
  rw [ChangingSerreOperator.concomitantJetMatrix,
    ChangingSerreOperator.concomitantJetPairing]
  change (∑ l : Fin s, ∑ q, diagonalConcomitantTerm L x i l q) = _
  have hs : 0 < s := Nat.zero_lt_of_lt i.isLt
  let l₀ : Fin s := ⟨s - 1, by omega⟩
  have hl₀ : (l₀ : ℕ) = s - 1 := rfl
  let q₀ : Fin ((l₀ : ℕ) + 1) := ⟨i.rev, by simp [hl₀]; omega⟩
  rw [Finset.sum_eq_single l₀, Finset.sum_eq_single q₀]
  · exact diagonalConcomitantTerm_selected L hLmonic x i l₀ hl₀
  · intro q _ hq
    exact diagonalConcomitantTerm_other_q L x i l₀ hl₀ q hq
  · simp
  · intro l _ hl
    exact diagonalConcomitantTerm_other_l L x i l₀ hl₀ l hl
  · simp

/-- The reversed initial-jet matrix is nonsingular; equivalently, the antidiagonal leading
coefficients of the concomitant are all nonzero. -/
theorem ChangingSerreOperator.concomitantJetMatrix_det_ne_zero {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1) (k : ℂ) (x : ℍ) :
    (ChangingSerreOperator.concomitantJetMatrix L k x).det ≠ 0 := by
  have htri : (ChangingSerreOperator.concomitantJetMatrix L k x).IsUpperTriangular :=
    fun _ _ hji ↦ ChangingSerreOperator.concomitantJetMatrix_eq_zero_of_lt L k x hji
  rw [htri.det_ne_zero_iff]
  intro i
  rw [Matrix.diag, ChangingSerreOperator.concomitantJetMatrix_apply_self L hLmonic k x i]
  exact pow_ne_zero _ (by norm_num)

/-- Continuation of two indexed families by matrices `A` and `B`, together with invariance of a
bilinear pairing, gives the exact matrix identity `Aᵀ P B = P`. -/
theorem _root_.LinearMap.BilinForm.transpose_mul_basisPairingMatrix_mul_eq {s : ℕ}
    (β : LinearMap.BilinForm ℂ (Fin s → ℂ))
    (u v : Fin s → (Fin s → ℂ)) (A B : Matrix (Fin s) (Fin s) ℂ)
    (hInv : ∀ i j,
      β (∑ a, A a i • u a) (∑ b, B b j • v b) = β (u i) (v j)) :
    Aᵀ * LinearMap.toMatrix₂Aux ℂ u v β * B = LinearMap.toMatrix₂Aux ℂ u v β := by
  rw [Matrix.mul_assoc]
  ext i j
  have h := hInv i j
  simp only [map_sum, LinearMap.map_smulₛₗ, RingHom.id_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h
  simp_rw [Finset.mul_sum] at h
  rw [Finset.sum_comm] at h
  simpa only [Matrix.mul_apply, Matrix.transpose_apply,
    LinearMap.toMatrix₂Aux_apply, Finset.mul_sum, mul_assoc,
    mul_left_comm, mul_comm] using h

/-- An invariant nonsingular constant pairing matrix identifies the partner continuation matrix
with the precise contragredient of the original continuation matrix, conjugated by the pairing.
This is the basis-dependent matrix form of the contragredient representation. -/
theorem contragredientMatrix_eq_of_pairing_invariant {s : ℕ}
    (A B P : Matrix (Fin s) (Fin s) ℂ)
    (hA : A.det ≠ 0) (hP : P.det ≠ 0)
    (hInv : Aᵀ * P * B = P) :
    B = P⁻¹ * (A⁻¹)ᵀ * P := by
  have hAunit : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have hATunit : IsUnit Aᵀ.det := by
    simpa using hAunit
  have hPunit : IsUnit P.det := isUnit_iff_ne_zero.mpr hP
  calc
    B = P⁻¹ * (P * B) := by
      symm
      exact P.nonsing_inv_mul_cancel_left B hPunit
    _ = P⁻¹ * (Aᵀ⁻¹ * (Aᵀ * (P * B))) := by
      rw [Aᵀ.nonsing_inv_mul_cancel_left (P * B) hATunit]
    _ = P⁻¹ * (Aᵀ⁻¹ * P) := by
      rw [show Aᵀ * (P * B) = P by rw [← Matrix.mul_assoc, hInv]]
    _ = P⁻¹ * (A⁻¹)ᵀ * P := by
      rw [← Matrix.transpose_nonsing_inv]
      simp only [Matrix.mul_assoc]

/-- The operator concomitant is holomorphic when the coefficients and both entries are. -/
theorem ChangingSerreOperator.concomitant_mdifferentiable {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    MDiff (ChangingSerreOperator.concomitant L k y z) := by
  rw [ChangingSerreOperator.concomitant]
  exact MDifferentiable.sum fun l _ ↦
    serreLagrangeConcomitant_mdifferentiable k ((l : ℕ) + 1) ((hL (Fin.succ l)).mul hz) hy

/-- Termwise Green identity for the complete operator concomitant. -/
theorem ChangingSerreOperator.serreDerivative_concomitant_eq_sum {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    serreDerivative 0 (ChangingSerreOperator.concomitant L k y z) =
      ∑ l : Fin s, (
        (L (Fin.succ l) * z) * 𝒟 k ((l : ℕ) + 1) y -
          (-1 : ℂ) ^ ((l : ℕ) + 1) •
            (𝒟 (2 - k - 2 * (((l : ℕ) + 1 : ℕ) : ℂ)) ((l : ℕ) + 1)
              (L (Fin.succ l) * z) * y)) := by
  rw [ChangingSerreOperator.concomitant, serreDerivative_finsetSum Finset.univ]
  · apply Finset.sum_congr rfl
    intro l _
    exact serreDerivative_serreLagrangeConcomitant k ((l : ℕ) + 1)
      ((hL (Fin.succ l)).mul hz) hy
  · intro l _
    exact serreLagrangeConcomitant_mdifferentiable k ((l : ℕ) + 1)
      ((hL (Fin.succ l)).mul hz) hy

/-- Exact weighted Lagrange identity for a changing-weight Serre operator. -/
theorem ChangingSerreOperator.serreDerivative_concomitant {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    serreDerivative 0 (ChangingSerreOperator.concomitant L k y z) =
      z * (∑ l : Fin (s + 1), L l * 𝒟 k l y) -
        y * ChangingSerreOperator.weightedAdjoint L k z := by
  rw [ChangingSerreOperator.serreDerivative_concomitant_eq_sum L k hL hy hz]
  rw [ChangingSerreOperator.weightedAdjoint]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Finset.sum_sub_distrib]
  push_cast
  calc
    _ = (∑ l : Fin s, (L (Fin.succ l) * z) * 𝒟 k ((l : ℕ) + 1) y) -
        ∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
          (𝒟 (2 - k - 2 * ((l : ℕ) + 1)) ((l : ℕ) + 1)
            (L (Fin.succ l) * z) * y) := rfl
    _ = z * (∑ l : Fin s, L (Fin.succ l) * 𝒟 k ((l : ℕ) + 1) y) -
        y * (∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
          𝒟 (2 - k - 2 * ((l : ℕ) + 1)) ((l : ℕ) + 1)
            (L (Fin.succ l) * z)) := by
      congr 1
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ext x
        simp only [Pi.mul_apply]
        ring
      · rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro l _
        ext x
        simp only [Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
        ring
    _ = _ := by
      simp only [Nat.rec_zero, Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero,
        pow_zero, one_smul]
      let AL := ∑ l : Fin s, L (Fin.succ l) *
        serreDerivative (k + 2 * (l : ℕ)) (𝒟 k l y)
      let AR := ∑ l : Fin s, L (Fin.succ l) * 𝒟 k ((l : ℕ) + 1) y
      let BL := ∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
        serreDerivative (2 - k - 2 * ((l : ℕ) + 1) + 2 * (l : ℕ))
          (𝒟 (2 - k - 2 * ((l : ℕ) + 1)) l (L (Fin.succ l) * z))
      let BR := ∑ l : Fin s, (-1 : ℂ) ^ ((l : ℕ) + 1) •
        𝒟 (2 - k - 2 * ((l : ℕ) + 1)) ((l : ℕ) + 1) (L (Fin.succ l) * z)
      have hA : AL = AR := rfl
      have hB : BL = BR := rfl
      simp only [Fin.val_succ]
      push_cast
      change z * AL - y * BL = z * (L 0 * y + AR) - y * (L 0 * z + BR)
      rw [hA, hB]
      ring

/-- The Lagrange identity written with the normalized derivative `D`. -/
theorem ChangingSerreOperator.normalizedDeriv_concomitant {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z) :
    D (ChangingSerreOperator.concomitant L k y z) =
      z * (∑ l : Fin (s + 1), L l * 𝒟 k l y) -
        y * ChangingSerreOperator.weightedAdjoint L k z := by
  rw [← ChangingSerreOperator.serreDerivative_concomitant L k hL hy hz]
  rw [serreDerivative_eq]
  ext x
  simp

/-- A solution and an adjoint solution have a concomitant with zero normalized derivative. -/
theorem ChangingSerreOperator.normalizedDeriv_concomitant_eq_zero {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z)
    (hySol : (∑ l : Fin (s + 1), L l * 𝒟 k l y) = 0)
    (hzSol : ChangingSerreOperator.weightedAdjoint L k z = 0) :
    D (ChangingSerreOperator.concomitant L k y z) = 0 := by
  rw [ChangingSerreOperator.normalizedDeriv_concomitant L k hL hy hz, hySol, hzSol]
  simp

/-- On a connected regular domain, a solution and an adjoint solution have constant
concomitant. -/
theorem ChangingSerreOperator.concomitant_eq_on_connected {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ} {V : Set ℂ}
    (hVopen : IsOpen V) (hVconn : IsPreconnected V)
    (hVsub : V ⊆ upperHalfPlaneSet)
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z)
    (hySol : (∑ l : Fin (s + 1), L l * 𝒟 k l y) = 0)
    (hzSol : ChangingSerreOperator.weightedAdjoint L k z = 0)
    {x w : ℂ} (hx : x ∈ V) (hw : w ∈ V) :
    (ChangingSerreOperator.concomitant L k y z ∘ ofComplex) x =
      (ChangingSerreOperator.concomitant L k y z ∘ ofComplex) w := by
  apply hVopen.is_const_of_deriv_eq_zero hVconn
      ((UpperHalfPlane.mdifferentiable_iff.mp
        (ChangingSerreOperator.concomitant_mdifferentiable L k hL hy hz)).mono hVsub)
  · intro u hu
    have hupos : 0 < u.im := hVsub hu
    have hD := congrFun
      (ChangingSerreOperator.normalizedDeriv_concomitant_eq_zero L k hL hy hz hySol hzSol)
        ⟨u, hupos⟩
    rw [normalizedDerivOfComplex] at hD
    exact (mul_eq_zero.mp hD).resolve_left (inv_ne_zero Complex.two_pi_I_ne_zero)
  · exact hx
  · exact hw

/-- For actual scalar solutions, covariance and constancy derive preservation of the
concomitant under simultaneous `Γ` continuation.  In particular, pairing preservation is a
consequence of the differential equation and the slash laws, rather than an extra hypothesis. -/
theorem ChangingSerreOperator.concomitant_slash_eq_of_solutions {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℤ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hy : MDiff y) (hz : MDiff z)
    (hySol : (∑ l : Fin (s + 1), L l * 𝒟 k l y) = 0)
    (hzSol : ChangingSerreOperator.weightedAdjoint L k z = 0)
    {γ : SL(2, ℤ)}
    (hLInv : ∀ l : Fin (s + 1),
      L l ∣[((2 * (s - (l : ℕ)) : ℕ) : ℤ)] γ = L l) (x : ℍ) :
    ChangingSerreOperator.concomitant L (k : ℂ) (y ∣[k] γ) (z ∣[2 - k - 2 * s] γ) x =
      ChangingSerreOperator.concomitant L (k : ℂ) y z x := by
  have hcov := congrFun (ChangingSerreOperator.concomitant_slash_equivariant L k hL hy hz hLInv) x
  rw [_root_.ModularForm.SL_slash_apply] at hcov
  simp only [neg_zero, zpow_zero, mul_one] at hcov
  have hconst := ChangingSerreOperator.concomitant_eq_on_connected L (k : ℂ)
    isOpen_upperHalfPlaneSet (convex_halfSpace_im_gt 0).isPreconnected subset_rfl
    hL hy hz hySol hzSol
    (x := ((γ • x : ℍ) : ℂ)) (w := (x : ℂ)) (γ • x).im_pos x.im_pos
  simp only [Function.comp_apply, ofComplex_apply] at hconst
  exact hcov.symm.trans hconst

@[simp]
theorem ChangingSerreOperator.concomitant_zero (L : (Fin (0 + 1) → ℍ → ℂ)) (k : ℂ)
    (y z : ℍ → ℂ) : ChangingSerreOperator.concomitant L k y z = 0 := by
  simp [ChangingSerreOperator.concomitant]

@[simp]
theorem ChangingSerreOperator.concomitant_one (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ)
    (y z : ℍ → ℂ) : ChangingSerreOperator.concomitant L k y z = L 1 * z * y := by
  simp [ChangingSerreOperator.concomitant, serreLagrangeConcomitant]

/-- For a first-order operator with top coefficient one, the concomitant is `z y`. -/
theorem ChangingSerreOperator.concomitant_one_of_top_eq_one
    (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ) (y z : ℍ → ℂ) (hL : L 1 = 1) :
    ChangingSerreOperator.concomitant L k y z = z * y := by
  rw [ChangingSerreOperator.concomitant_one]
  rw [hL]
  ext x
  simp [mul_comm]

@[simp]
theorem ChangingSerreOperator.weightedAdjoint_zero (L : (Fin (0 + 1) → ℍ → ℂ)) (k : ℂ)
    (z : ℍ → ℂ) : ChangingSerreOperator.weightedAdjoint L k z = L 0 * z := by
  simp [ChangingSerreOperator.weightedAdjoint]

/-- The first-order weighted adjoint has the expected minus sign and partner weight `-k`. -/
theorem ChangingSerreOperator.weightedAdjoint_one (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ)
    (z : ℍ → ℂ) :
    ChangingSerreOperator.weightedAdjoint L k z = L 0 * z - serreDerivative (-k) (L 1 * z) := by
  simp [ChangingSerreOperator.weightedAdjoint, Fin.sum_univ_succ]
  ring

/-- For a monic first-order operator, the adjoint is `L₀ z - ∂₋ₖ z`. -/
theorem ChangingSerreOperator.weightedAdjoint_one_of_monic
    (L : (Fin (1 + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ)
    (hL : L ⟨1, Nat.lt_add_one 1⟩ = 1) :
    ChangingSerreOperator.weightedAdjoint L k z = L 0 * z - serreDerivative (-k) z := by
  rw [ChangingSerreOperator.weightedAdjoint_one L k z]
  have htop : L 1 = 1 := by
    simpa using hL
  rw [htop]
  simp

/-- The second-order weighted adjoint, retaining the nonconstant middle coefficient inside the
Serre derivative. -/
theorem ChangingSerreOperator.weightedAdjoint_two (L : (Fin (2 + 1) → ℍ → ℂ)) (k : ℂ)
    (z : ℍ → ℂ) :
    ChangingSerreOperator.weightedAdjoint L k z =
      L 0 * z - serreDerivative (-k) (L 1 * z) +
        𝒟 (-2 - k) 2 (L 2 * z) := by
  rw [ChangingSerreOperator.weightedAdjoint_eq_lower_add_top L k z, Fin.sum_univ_two]
  simp only [Fin.val_zero, Nat.cast_zero, mul_zero, sub_zero, pow_zero, one_smul,
    Fin.val_one, Nat.cast_one, mul_one, pow_one, neg_one_smul]
  norm_num [Nat.rec]
  rw [show (2 : ℂ) - k - 4 = -2 - k by ring]
  ring

/-- The monic second-order weighted adjoint has top term `∂₋₂₋ₖ² z`. -/
theorem ChangingSerreOperator.weightedAdjoint_two_of_monic
    (L : (Fin (2 + 1) → ℍ → ℂ)) (k : ℂ) (z : ℍ → ℂ)
    (hL : L ⟨2, Nat.lt_add_one 2⟩ = 1) :
    ChangingSerreOperator.weightedAdjoint L k z =
      L 0 * z - serreDerivative (-k) (L 1 * z) +
        𝒟 (-2 - k) 2 z := by
  rw [ChangingSerreOperator.weightedAdjoint_two L k z]
  have htop : L 2 = 1 := by
    simpa using hL
  rw [htop]
  simp

end

end ModularForm

end

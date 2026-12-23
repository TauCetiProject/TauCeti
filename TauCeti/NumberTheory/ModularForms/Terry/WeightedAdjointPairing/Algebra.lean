/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ModularForms.Terry.WeightedAdjointPairing.LocalCalculus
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

local notation "𝒟" => serreJet

/-- The source weight of the weighted adjoint of an order-`s` operator starting in weight `k`. -/
@[expose]
def weightedAdjointWeight (s : ℕ) (k : ℂ) : ℂ := 2 - k - 2 * s

@[simp]
theorem weightedAdjointWeight_eq (s : ℕ) (k : ℂ) :
    weightedAdjointWeight s k = 2 - k - 2 * s := by
  rw [weightedAdjointWeight]

/-- The weighted formal adjoint of a changing-weight Serre operator. -/
@[expose]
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
  | zero => simp [serreJet_succ]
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

private theorem serreJet_slash_invariant {k : ℤ} {F : ℍ → ℂ}
    (hF : MDiff F) {γ : SL(2, ℤ)} (h : F ∣[k] γ = F) (r : ℕ) :
    𝒟 (k : ℂ) r F ∣[k + 2 * r] γ =
      𝒟 (k : ℂ) r F := by
  rw [serreJet_intCast, TauCeti.serreIter_slash hF, h]

/-- The one-coefficient Green concomitant, defined recursively by integration by parts. -/
@[expose]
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
      exact (hg.mul (serreJet_mdifferentiable k r hy)).sub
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
        rw [← hweight, ModularForm.mul_slash_SL2]
        simp only [serreJet_intCast, TauCeti.serreIter_slash hy]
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
      rw [serreLagrangeConcomitant, TauCeti.serreDerivative_zero_fun]
      simp
  | succ r ih =>
      have hyJet := serreJet_mdifferentiable k r hy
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

/-- Local Leibniz expansion of one term in the weighted adjoint. -/
theorem ChangingSerreOperator.weightedAdjointTerm_eq_sum_local {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (l : Fin (s + 1)) {z : ℍ → ℂ}
    {x : ℍ} (hL : MDiff (L l)) (hz : AnalyticAt ℂ (z ∘ ofComplex) (x : ℂ)) :
    𝒟 (2 - k - 2 * (l : ℕ)) l (L l * z) x =
      (∑ j ∈ Finset.range ((l : ℕ) + 1), (l : ℕ).choose j •
        (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) *
          𝒟 (weightedAdjointWeight s k) j z)) x := by
  have hls : (l : ℕ) ≤ s := Nat.le_of_lt_succ l.isLt
  have hweight :
      2 * ((s - (l : ℕ) : ℕ) : ℂ) + weightedAdjointWeight s k =
        2 - k - 2 * (l : ℕ) := by
    rw [weightedAdjointWeight]
    push_cast [Nat.cast_sub hls]
    ring
  rw [← hweight]
  exact serreJet_mul_local _ _ (l : ℕ) ((UpperHalfPlane.mdifferentiable_iff.mp hL).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds x.im_pos)) hz

/-- A weighted-adjoint summand expanded in derivatives of its coefficient and argument. -/
theorem ChangingSerreOperator.weightedAdjointTerm_eq_sum {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (l : Fin (s + 1)) {z : ℍ → ℂ}
    (hL : MDiff (L l)) (hz : MDiff z) :
    𝒟 (2 - k - 2 * (l : ℕ)) l (L l * z) =
      ∑ j ∈ Finset.range ((l : ℕ) + 1), (l : ℕ).choose j •
        (𝒟 (2 * ((s - (l : ℕ) : ℕ) : ℂ)) ((l : ℕ) - j) (L l) *
          𝒟 (weightedAdjointWeight s k) j z) := by
  ext x
  exact ChangingSerreOperator.weightedAdjointTerm_eq_sum_local L k l hL
    ((UpperHalfPlane.mdifferentiable_iff.mp hz).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds x.im_pos))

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
@[expose]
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
  have hJet := serreJet_mdifferentiable (2 * ((s - (l : ℕ) : ℕ) : ℂ))
    ((l : ℕ) - (j : ℕ)) (hL l)
  rw [← Nat.cast_smul_eq_nsmul ℂ]
  exact (hJet.const_smul _).const_smul _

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

/-- Local expansion of the normalized adjoint using its explicit coefficients. -/
theorem ChangingSerreOperator.normalizedWeightedAdjoint_eq_apply_coefficients_local {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {z : ℍ → ℂ}
    {x : ℍ} (hL : ∀ l, MDiff (L l)) (hz : AnalyticAt ℂ (z ∘ ofComplex) (x : ℂ)) :
    ChangingSerreOperator.normalizedWeightedAdjoint L k z x =
      (∑ j : Fin (s + 1), ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j *
        𝒟 (weightedAdjointWeight s k) j z) x := by
  classical
  rw [ChangingSerreOperator.normalizedWeightedAdjoint,
    ChangingSerreOperator.weightedAdjoint]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [ChangingSerreOperator.weightedAdjointTerm_eq_sum_local L k _ (hL _) hz]
  unfold ChangingSerreOperator.normalizedWeightedAdjointCoefficient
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
  · simp only [Finset.mul_sum, nsmul_eq_mul]
  · apply Finset.sum_congr rfl
    intro j _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    ring

/-- The normalized weighted adjoint is the changing-weight operator with the explicit triangular
coefficients above. -/
theorem ChangingSerreOperator.normalizedWeightedAdjoint_eq_apply_coefficients {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hz : MDiff z) :
    ChangingSerreOperator.normalizedWeightedAdjoint L k z =
      ∑ j : Fin (s + 1), ChangingSerreOperator.normalizedWeightedAdjointCoefficient L j *
        𝒟 (weightedAdjointWeight s k) j z := by
  ext x
  exact ChangingSerreOperator.normalizedWeightedAdjoint_eq_apply_coefficients_local L k hL
    ((UpperHalfPlane.mdifferentiable_iff.mp hz).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds x.im_pos))

/-- The bilinear concomitant associated to a changing-weight Serre operator. -/
@[expose]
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

/-- The explicit finite initial-jet expression, packaged as a bilinear form. -/
def ChangingSerreOperator.concomitantJetPairingBilinForm {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (_k : ℂ) (x : ℍ) : LinearMap.BilinForm ℂ (Fin s → ℂ) :=
  ∑ l : Fin s, ∑ j : Fin ((l : ℕ) + 1), (-1 : ℂ) ^ (j : ℕ) •
    LinearMap.BilinForm.linMulLin (LinearMap.proj ⟨(l : ℕ) - (j : ℕ), by omega⟩)
      (∑ m : Fin ((j : ℕ) + 1), (((j : ℕ).choose (m : ℕ) : ℂ) *
        𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ)) ((j : ℕ) - (m : ℕ)) (L (Fin.succ l)) x) •
        LinearMap.proj (Fin.castLE
          ((Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)).trans (Nat.succ_le_of_lt l.isLt)) m))

/-- Evaluating the initial-jet form gives the explicit concomitant sum. -/
theorem ChangingSerreOperator.concomitantJetPairingBilinForm_apply {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (k : ℂ) (x : ℍ) (u v : Fin s → ℂ) :
    ChangingSerreOperator.concomitantJetPairingBilinForm L k x u v =
      ∑ l : Fin s, ∑ j : Fin ((l : ℕ) + 1), (-1 : ℂ) ^ (j : ℕ) *
        ((∑ m : Fin ((j : ℕ) + 1), ((j : ℕ).choose (m : ℕ) : ℂ) *
          𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ))
            ((j : ℕ) - (m : ℕ)) (L (Fin.succ l)) x *
              v (Fin.castLE
                ((Nat.succ_le_succ (Nat.le_of_lt_succ j.isLt)).trans
                  (Nat.succ_le_of_lt l.isLt)) m)) *
          u ⟨(l : ℕ) - (j : ℕ), by omega⟩) := by
  simp only [ChangingSerreOperator.concomitantJetPairingBilinForm,
    LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.BilinForm.linMulLin_apply, LinearMap.proj_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- The concomitant in initial-jet coordinates for a locally analytic adjoint representative. -/
theorem ChangingSerreOperator.concomitant_apply_eq_jetPairing_local {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (x : ℍ) (hz : AnalyticAt ℂ (z ∘ ofComplex) (x : ℂ)) :
    ChangingSerreOperator.concomitant L k y z x =
      ChangingSerreOperator.concomitantJetPairingBilinForm L k x
      (fun i ↦ 𝒟 k i y x)
      (fun i ↦ 𝒟 (weightedAdjointWeight s k) i z x) := by
  rw [ChangingSerreOperator.concomitant_eq_doubleSum L k y z,
    ChangingSerreOperator.concomitantJetPairingBilinForm_apply]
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
        (serreJet_mul_local _ _ (j : ℕ)
          ((UpperHalfPlane.mdifferentiable_iff.mp (hL (Fin.succ l))).analyticAt
            (isOpen_upperHalfPlaneSet.mem_nhds x.im_pos)) hz)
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

/-- The analytic concomitant at a point is exactly its explicit finite initial-jet form. -/
theorem ChangingSerreOperator.concomitant_apply_eq_jetPairing {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) {y z : ℍ → ℂ}
    (hL : ∀ l, MDiff (L l)) (hz : MDiff z) (x : ℍ) :
    ChangingSerreOperator.concomitant L k y z x =
      ChangingSerreOperator.concomitantJetPairingBilinForm L k x
      (fun i ↦ 𝒟 k i y x)
      (fun i ↦ 𝒟 (weightedAdjointWeight s k) i z x) := by
  exact ChangingSerreOperator.concomitant_apply_eq_jetPairing_local L k hL x
    ((UpperHalfPlane.mdifferentiable_iff.mp hz).analyticAt
      (isOpen_upperHalfPlaneSet.mem_nhds x.im_pos))

/-- The initial-jet matrix, with the adjoint jet coordinates put in reverse order. -/
@[expose]
def ChangingSerreOperator.concomitantJetMatrix {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (k : ℂ) (x : ℍ) : Matrix (Fin s) (Fin s) ℂ :=
  fun i j ↦
    ChangingSerreOperator.concomitantJetPairingBilinForm L k x (Pi.single i 1) (Pi.single j.rev 1)

private def concomitantMatrixSummand {s : ℕ} (L : Fin (s + 1) → ℍ → ℂ) (x : ℍ)
    (i j l : Fin s) (q : Fin ((l : ℕ) + 1)) : ℂ :=
  (-1 : ℂ) ^ (q : ℕ) *
    ((∑ m : Fin ((q : ℕ) + 1), ((q : ℕ).choose (m : ℕ) : ℂ) *
      𝒟 (2 * ((s - ((l : ℕ) + 1) : ℕ) : ℂ)) ((q : ℕ) - (m : ℕ))
        (L (Fin.succ l)) x *
          (Pi.single j.rev (1 : ℂ) : Fin s → ℂ) (Fin.castLE
            ((Nat.succ_le_succ (Nat.le_of_lt_succ q.isLt)).trans
              (Nat.succ_le_of_lt l.isLt)) m)) *
      (Pi.single i (1 : ℂ) : Fin s → ℂ) ⟨(l : ℕ) - (q : ℕ), by omega⟩)

private theorem concomitantMatrixSummand_support {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (x : ℍ) (i j l : Fin s) (q : Fin ((l : ℕ) + 1))
    (hne : concomitantMatrixSummand L x i j l q ≠ 0) :
    (l : ℕ) - (q : ℕ) = (i : ℕ) ∧ (j.rev : ℕ) ≤ (q : ℕ) := by
  have hrow : (⟨(l : ℕ) - (q : ℕ), by omega⟩ : Fin s) = i := by
    by_contra h
    exact hne (by simp [concomitantMatrixSummand, Pi.single_apply, h])
  refine ⟨congrArg Fin.val hrow, ?_⟩
  by_contra! hlt
  apply hne
  rw [concomitantMatrixSummand]
  apply mul_eq_zero_of_right
  apply mul_eq_zero_of_left
  apply Finset.sum_eq_zero
  intro m _
  have hm : Fin.castLE
      ((Nat.succ_le_succ (Nat.le_of_lt_succ q.isLt)).trans
        (Nat.succ_le_of_lt l.isLt)) m ≠ j.rev := by
    intro h
    have hval : (m : ℕ) = (j.rev : ℕ) := congrArg Fin.val h
    omega
  simp [hm]

/-- Reversing the adjoint jet coordinates makes the initial concomitant matrix upper
triangular. -/
theorem ChangingSerreOperator.concomitantJetMatrix_eq_zero_of_lt {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (k : ℂ) (x : ℍ) {i j : Fin s} (hji : j < i) :
    ChangingSerreOperator.concomitantJetMatrix L k x i j = 0 := by
  rw [ChangingSerreOperator.concomitantJetMatrix,
    ChangingSerreOperator.concomitantJetPairingBilinForm_apply]
  change (∑ l : Fin s, ∑ q, concomitantMatrixSummand L x i j l q) = 0
  apply Finset.sum_eq_zero
  intro l _
  apply Finset.sum_eq_zero
  intro q _
  by_contra hne
  obtain ⟨hrow, hcol⟩ := concomitantMatrixSummand_support L x i j l q hne
  have hjrev : (j.rev : ℕ) = s - ((j : ℕ) + 1) := by simp
  omega

private theorem concomitantMatrixSummand_selected {s : ℕ}
    (L : Fin (s + 1) → ℍ → ℂ) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (x : ℍ) (i l₀ : Fin s) (hl₀ : (l₀ : ℕ) = s - 1) :
    let q₀ : Fin ((l₀ : ℕ) + 1) := ⟨i.rev, by simp [hl₀]; omega⟩
    concomitantMatrixSummand L x i i l₀ q₀ = (-1 : ℂ) ^ (i.rev : ℕ) := by
  classical
  dsimp only
  let q₀ : Fin ((l₀ : ℕ) + 1) := ⟨i.rev, by simp [hl₀]; omega⟩
  have hq₀ : (q₀ : ℕ) = (i.rev : ℕ) := rfl
  let m₀ : Fin ((q₀ : ℕ) + 1) := ⟨i.rev, by simp [hq₀]⟩
  rw [concomitantMatrixSummand, Finset.sum_eq_single m₀]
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

/-- For a monic operator, every diagonal entry of the reversed jet matrix is the expected
nonzero antidiagonal sign. -/
theorem ChangingSerreOperator.concomitantJetMatrix_apply_self {s : ℕ}
    (L : (Fin (s + 1) → ℍ → ℂ)) (hLmonic : L ⟨s, Nat.lt_add_one s⟩ = 1)
    (k : ℂ) (x : ℍ) (i : Fin s) :
    ChangingSerreOperator.concomitantJetMatrix L k x i i = (-1 : ℂ) ^ (i.rev : ℕ) := by
  classical
  rw [ChangingSerreOperator.concomitantJetMatrix,
    ChangingSerreOperator.concomitantJetPairingBilinForm_apply]
  change (∑ l : Fin s, ∑ q, concomitantMatrixSummand L x i i l q) = _
  have hs : 0 < s := Nat.zero_lt_of_lt i.isLt
  let l₀ : Fin s := ⟨s - 1, by omega⟩
  have hl₀ : (l₀ : ℕ) = s - 1 := rfl
  let q₀ : Fin ((l₀ : ℕ) + 1) := ⟨i.rev, by simp [hl₀]; omega⟩
  rw [Finset.sum_eq_single l₀, Finset.sum_eq_single q₀]
  · exact concomitantMatrixSummand_selected L hLmonic x i l₀ hl₀
  · intro q _ hq
    by_contra hne
    obtain ⟨hrow, _⟩ := concomitantMatrixSummand_support L x i i l₀ q hne
    have hirev : (i.rev : ℕ) = s - ((i : ℕ) + 1) := by simp
    apply hq
    apply Fin.ext
    change (q : ℕ) = (i.rev : ℕ)
    omega
  · simp
  · intro l _ hl
    apply Finset.sum_eq_zero
    intro q _
    by_contra hne
    obtain ⟨hrow, hcol⟩ := concomitantMatrixSummand_support L x i i l q hne
    have hirev : (i.rev : ℕ) = s - ((i : ℕ) + 1) := by simp
    apply hl
    apply Fin.ext
    rw [hl₀]
    omega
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

end

end ModularForm

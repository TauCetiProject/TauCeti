/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.BranchRecovery
import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# P(1) compatible logarithmic reconstruction: Jacobi

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- The three weightwise transports of the nilpotent defect in the P(z)
Jacobi residual. The argument uses the actual restricted native field modes. -/

public section

noncomputable section

open TauCeti.FormalVertexAxioms.WeakModule
open scoped BigOperators VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

private theorem weightDefect_apply (a b c : ℂ)
    (F : Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c) (x : Weight B a) (y : Weight C b) :
    weightDefect a b c F x y =
      nilpotentPart D c (F x y) - F (nilpotentPart B a x) y - F x (nilpotentPart C b y) := by
  exact bilinearDefect_apply _ _ _ F x y

variable {d : ℤ} {u : V} (hu : u ∈ A.grading d) (n : ℤ)

local notation "Δ" => (((d - n - 1 : ℤ) : ℂ))

/-- The outside branch commutes with the defect when its incoming output
weight is shifted by the actual output mode. -/
theorem weightDefect_postMode (a b c : ℂ)
    (F : Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c) :
    weightDefect a b (c + Δ) (F.compr₂ (weightMode D hu n c)) =
      (weightDefect a b c F).compr₂ (weightMode D hu n c) := by
  ext x y
  simp only [weightDefect_apply, LinearMap.compr₂_apply, nilpotentPart_weightMode, map_sub]

/-- The iterate branch commutes with the defect when its first input
is precomposed with the actual incoming mode. -/
theorem weightDefect_firstMode (a b c : ℂ)
    (F : Weight B (a + Δ) →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c) :
    weightDefect a b c (F.comp (weightMode B hu n a)) =
      (weightDefect (a + Δ) b c F).comp (weightMode B hu n a) := by
  ext x y
  simp only [weightDefect_apply, LinearMap.comp_apply, nilpotentPart_weightMode]

/-- The right branch commutes with the defect when its second input
is precomposed with the actual incoming mode. -/
theorem weightDefect_secondMode (a b c : ℂ)
    (F : Weight B a →ₗ[ℂ] Weight C (b + Δ) →ₗ[ℂ] Weight D c) :
    weightDefect a b c (F.compl₂ (weightMode C hu n b)) =
      (weightDefect a (b + Δ) c F).compl₂ (weightMode C hu n b) := by
  ext x y
  simp only [weightDefect_apply, LinearMap.compl₂_apply, nilpotentPart_weightMode]

/-- The output branch can use a specified output weight after the shift. -/
theorem weightDefect_postModeAt (a b c e : ℂ) (he : e = c + Δ)
    (F : Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c) :
    weightDefect a b e (F.compr₂ (weightModeAt D hu n c e he)) =
      (weightDefect a b c F).compr₂ (weightModeAt D hu n c e he) := by
  ext x y
  simp only [weightDefect_apply, LinearMap.compr₂_apply, nilpotentPart_weightModeAt, map_sub]

section Residual

local notation "Block" => fun a b c ↦ Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c

variable (F : Blocks B C D) (a b c : ℂ) (m : ℤ)

private def outside (i k : ℕ) : Block a b c :=
  let p : ℤ := m + n - i
  let t : ℂ := (d - p - 1 : ℤ)
  (F a b (c - t) k).compr₂ (weightModeAt D hu p (c - t) c (by ring))

private def iterate (i k : ℕ) : Block a b c :=
  let p : ℤ := n + i
  (F (a + ((d - p - 1 : ℤ) : ℂ)) b c k).comp (weightMode B hu p a)

private def rightProduct (i k : ℕ) : Block a b c :=
  let p : ℤ := m + i
  (F a (b + ((d - p - 1 : ℤ) : ℂ)) c k).compl₂ (weightMode C hu p b)

/-- The finite coefficient residual after removing the common nonzero
branch factor from the three terms of HLZ III (4.4). -/
def jacobiResidual (K k : ℕ) : Block a b c :=
  ∑ i ∈ Finset.range K,
    (((-1 : ℂ) ^ i * Ring.choose n i) • outside hu n F a b c m i k -
    (Ring.choose m i : ℂ) • iterate hu n F a b c i k -
    ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) • rightProduct hu F a b c m i k)

private theorem outside_recurrence (hF : HasWeightRecurrence F) (i k : ℕ) :
    ((k : ℂ) + 1) • outside hu n F a b c m i (k + 1) =
      weightDefect a b c (outside hu n F a b c m i k) := by
  unfold outside
  dsimp only
  rw [weightDefect_postModeAt, ← hF]
  ext x y
  simp

private theorem iterate_recurrence (hF : HasWeightRecurrence F) (i k : ℕ) :
    ((k : ℂ) + 1) • iterate hu n F a b c i (k + 1) =
      weightDefect a b c (iterate hu n F a b c i k) := by
  unfold iterate
  dsimp only
  rw [weightDefect_firstMode, ← hF]
  ext x y
  rfl

private theorem rightProduct_recurrence (hF : HasWeightRecurrence F) (i k : ℕ) :
    ((k : ℂ) + 1) • rightProduct hu F a b c m i (k + 1) =
      weightDefect a b c (rightProduct hu F a b c m i k) := by
  unfold rightProduct
  dsimp only
  rw [weightDefect_secondMode, ← hF]
  ext x y
  rfl

private theorem block_smul_sub (s : ℂ) (X Y : Block a b c) :
    s • (X - Y) = s • X - s • Y := by
  ext x y
  exact smul_sub _ _ _

private theorem weightDefect_sub (X Y : Block a b c) :
    weightDefect a b c (X - Y) = weightDefect a b c X - weightDefect a b c Y := by
  ext x y
  simp only [weightDefect_apply, LinearMap.sub_apply, map_sub]
  abel

/-- Each derivative coefficient of the finite residual is the shifted
three-slot nilpotent action on the preceding coefficient. -/
theorem jacobiResidual_recurrence (hF : HasWeightRecurrence F) (K k : ℕ) :
    ((k : ℂ) + 1) • jacobiResidual hu n F a b c m K (k + 1) =
      weightDefect a b c (jacobiResidual hu n F a b c m K k) := by
  unfold jacobiResidual
  rw [Finset.smul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  let wO : ℂ := (-1 : ℂ) ^ i * Ring.choose n i
  let wI : ℂ := Ring.choose m i
  let wR : ℂ := (-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i
  change ((k : ℂ) + 1) • (wO • outside hu n F a b c m i (k + 1) -
      wI • iterate hu n F a b c i (k + 1) - wR • rightProduct hu F a b c m i (k + 1)) =
    weightDefect a b c (wO • outside hu n F a b c m i k -
      wI • iterate hu n F a b c i k - wR • rightProduct hu F a b c m i k)
  have hsmul (w : ℂ) (X : Block a b c) : weightDefect a b c (w • X) =
      w • weightDefect a b c X := map_smul _ _ _
  have hcomm (w : ℂ) (X : Block a b c) :
      ((k : ℂ) + 1) • (w • X) = w • (((k : ℂ) + 1) • X) := smul_comm _ _ _
  simp only [block_smul_sub, weightDefect_sub, hsmul, hcomm,
    outside_recurrence hu n F a b c m hF, iterate_recurrence hu n F a b c hF,
    rightProduct_recurrence hu F a b c m hF]

/-- A pointwise bound uniform in log degree on finite-dimensional inputs
can be chosen uniformly for the entire bilinear weight block. -/
theorem exists_uniform_bilinear_cutoff {X Y Z : Type*}
    [AddCommGroup X] [Module ℂ X] [FiniteDimensional ℂ X]
    [AddCommGroup Y] [Module ℂ Y] [FiniteDimensional ℂ Y]
    [AddCommGroup Z] [Module ℂ Z]
    (G : ℕ → ℕ → X →ₗ[ℂ] Y →ₗ[ℂ] Z)
    (h : ∀ x y, ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, G i k x y = 0) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, G i k = 0 := by
  classical
  let x := Module.finBasis ℂ X
  let y := Module.finBasis ℂ Y
  choose T hT using h
  let K := Finset.univ.sup fun ij : Fin (Module.finrank ℂ X) × Fin (Module.finrank ℂ Y) ↦
    T (x ij.1) (y ij.2)
  refine ⟨K, fun i hi k ↦ x.ext fun p ↦ y.ext fun q ↦ ?_⟩
  have hpq : T (x p) (y q) ≤ K := Finset.le_sup
    (f := fun ij : Fin (Module.finrank ℂ X) × Fin (Module.finrank ℂ Y) ↦
      T (x ij.1) (y ij.2)) (Finset.mem_univ (p, q))
  simpa only [LinearMap.zero_apply] using hT (x p) (y q) i (hpq.trans hi) k

private theorem exists_jacobiWeight_cutoff
    [FiniteDimensional ℂ (Weight B a)] [FiniteDimensional ℂ (Weight C b)]
    (htr : ∀ (x : Weight B a) (y : Weight C b) (g : ℂ),
      ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0) :
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k,
      outside hu n F a b c m i k = 0 ∧ iterate hu n F a b c i k = 0 ∧
        rightProduct hu F a b c m i k = 0 := by
  obtain ⟨O, hO⟩ := exists_uniform_bilinear_cutoff (outside hu n F a b c m) (fun x y ↦ by
    obtain ⟨T, hT⟩ := htr x y (c - ((d - (m + n) - 1 : ℤ) : ℂ))
    refine ⟨T, fun i hi k ↦ ?_⟩
    unfold outside
    dsimp only
    have hweight : c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ) =
        c - ((d - (m + n) - 1 : ℤ) : ℂ) - (i : ℂ) := by
      push_cast
      ring
    have hz : F a b (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ)) k x y = 0 := by
      rw [hweight, hT i hi k]
    rw [LinearMap.compr₂_apply, hz, map_zero])
  obtain ⟨I, hI⟩ := exists_uniform_bilinear_cutoff (iterate hu n F a b c) (fun x y ↦ by
    obtain ⟨T, hT⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero (x : M) n
    refine ⟨T, fun i hi k ↦ ?_⟩
    have hz : weightMode B hu (n + (i : ℤ)) a x = 0 :=
      Subtype.ext (by simpa using hT i hi)
    simp [iterate, hz])
  obtain ⟨J, hJ⟩ := exists_uniform_bilinear_cutoff (rightProduct hu F a b c m) (fun x y ↦ by
    obtain ⟨T, hT⟩ := (C.field u).exists_forall_ncoeff_add_apply_eq_zero (y : N) m
    refine ⟨T, fun i hi k ↦ ?_⟩
    have hz : weightMode C hu (m + (i : ℤ)) b y = 0 :=
      Subtype.ext (by simpa using hT i hi)
    simp [rightProduct, hz])
  exact ⟨max O (max I J), fun i hi k ↦ ⟨hO i (by omega) k, hI i (by omega) k, hJ i (by omega) k⟩⟩

/-- The normalized chosen-branch residual vanishes precisely when every
logarithmic coefficient vanishes. The nilpotent exponent bounds the finite
sum over log degrees. Neither direction assumes a Jacobi identity. -/
theorem jacobiResidual_branch_eq_zero_iff (hF : HasWeightRecurrence F) (K L : ℕ)
    (hL : weightDefect (B := B) (C := C) (D := D) a b c ^ L = 0) (l : ℂ) :
    Complex.exp (-(l * (TauCeti.VertexOperator.Pz.jacobiIndex d m n a b c + 1))) •
        (∑ k ∈ Finset.range L, l ^ k • jacobiResidual hu n F a b c m K k) = 0 ↔
      ∀ k, jacobiResidual hu n F a b c m K k = 0 := by
  let E : Module.End ℂ (Block a b c) := weightDefect (B := B) (C := C) (D := D) a b c
  let R : ℕ → Block a b c := jacobiResidual hu n F a b c m K
  have hrec := jacobiResidual_recurrence hu n F a b c m hF K
  have hpow := coefficient_eq_defect_pow E R hrec
  have hzero (k : ℕ) (hk : k ∉ Finset.range L) : R k = 0 := by
    rw [hpow, pow_eq_zero_of_le (by simpa using hk : L ≤ k) hL, LinearMap.zero_apply, smul_zero]
  let P : ℕ →₀ Block a b c := Finsupp.onFinset (Finset.range L) R (fun k hk ↦ by
    by_contra hn
    exact hk (hzero k hn))
  have hP (k : ℕ) : P k = R k := rfl
  have hs : P.support ⊆ Finset.range L := fun k hk ↦ by
    by_contra hn
    exact Finsupp.mem_support_iff.mp hk ((hP k).trans (hzero k hn))
  have hp : ∀ k : ℕ, ((k : ℂ) + 1) • P (k + 1) = E (P k) := by
    intro k
    simpa only [hP] using hrec k
  have he : IsNilpotent E := ⟨L, hL⟩
  have hval : (∑ k ∈ Finset.range L, l ^ k • R k) = defectExp E l (R 0) := by
    have heval := polynomial_eq_defect_exp (X := Block a b c) E he P hp l
    rw [Finsupp.sum_of_support_subset _ hs _ (by simp)] at heval
    simpa only [hP, defectExp] using heval
  constructor
  · intro h k
    change _ • (∑ j ∈ Finset.range L, l ^ j • R j) = 0 at h
    rw [hval] at h
    have hE : defectExp E l (R 0) = 0 :=
      (smul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
    have h0 : R 0 = 0 := by rw [← defectExp_neg E he l (R 0), hE, map_zero]
    change R k = 0
    rw [hpow, h0, map_zero, smul_zero]
  · intro h
    simp [h]

section Completed

open TauCeti.VertexOperator.Pz
open scoped DirectSum

variable [DecidableEq ℂ]
variable (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
variable (x : Weight B a) (y : Weight C b) (l z : ℂ)

private def completedOutside (i : ℕ) : Weight D c :=
  let p : ℤ := m + n - i
  let t : ℂ := (d - p - 1 : ℤ)
  weightModeAt D hu p (c - t) c (by ring)
    (evaluateCompleted hB hC F l (x : M) (y : N) (c - t))

private def completedIterate (i : ℕ) : Weight D c :=
  evaluateCompleted hB hC F l (weightMode B hu (n + (i : ℤ)) a x : M) (y : N) c

private def completedRight (i : ℕ) : Weight D c :=
  evaluateCompleted hB hC F l (x : M) (weightMode C hu (m + (i : ℤ)) b y : N) c

private def completedTerm (i : ℕ) : Weight D c :=
  (((-1 : ℂ) ^ i * Ring.choose n i) * z ^ (i : ℤ)) •
      completedOutside hu n F a b c m hB hC x y l i -
  (((-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i) * z ^ (m - (i : ℤ))) •
      completedIterate hu n F a b c hB hC x y l i -
  (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) * z ^ (n - (i : ℤ))) •
      completedRight hu F a b c m hB hC x y l i

/-- The projected coefficient of HLZ III (4.4), using the three binomial
expansions at Laurent exponents −n−1 and −m−1 on the actual completion. -/
def completedJacobiCoeff : Weight D c :=
  ∑ᶠ i, completedTerm hu n F a b c m hB hC x y l z i

omit [DecidableEq ℂ] in
private theorem scale_branch_term {X Y : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (T : X →ₗ[ℂ] Y) (w : ℂ) (s : ℤ) (L : ℕ) (G : ℕ → X) (r : ℂ)
    (hz : Complex.exp l = z) :
    (w * z ^ s) • T (Complex.exp (-(l * (r + (s : ℂ) + 1))) •
        ∑ k ∈ Finset.range L, l ^ k • G k) =
      Complex.exp (-(l * (r + 1))) • ∑ k ∈ Finset.range L, l ^ k • (w • T (G k)) := by
  rw [map_smul, smul_smul, mul_assoc, ← hz, delta_zpow_mul_branch, mul_comm w, ← smul_smul]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_comm w (l ^ _)]

omit [DecidableEq ℂ] in
private theorem finsupp_eq_zero_of_sup_lt {X : Type*} [Zero X] (f : ℕ →₀ X) {k : ℕ}
    (hf : f.support.sup id + 1 ≤ k) : f k = 0 := by
  apply Finsupp.notMem_support_iff.mp
  intro hm
  have hh : k ≤ f.support.sup id := Finset.le_sup (f := id) hm
  omega

omit [DecidableEq ℂ] in
private theorem exists_completed_log_cutoff (K : ℕ) :
    ∃ L : ℕ, ∀ i ∈ Finset.range K, ∀ k : ℕ, L ≤ k →
      F a b (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ)) k = 0 ∧
      F (a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)) b c k = 0 ∧
      F a (b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)) c k = 0 := by
  classical
  let bound (i : ℕ) :=
    max ((F a b (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ))).support.sup id + 1)
      (max ((F (a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)) b c).support.sup id + 1)
        ((F a (b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)) c).support.sup id + 1))
  refine ⟨(Finset.range K).sup bound, fun i hi k hk ↦ ?_⟩
  have h : bound i ≤ k := (Finset.le_sup hi).trans hk
  dsimp only [bound] at h
  have h₁ : (F a b (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ))).support.sup id + 1 ≤ k := by
    omega
  have h₂ : (F (a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)) b c).support.sup id + 1 ≤ k := by
    omega
  have h₃ : (F a (b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)) c).support.sup id + 1 ≤ k := by
    omega
  exact ⟨finsupp_eq_zero_of_sup_lt _ h₁, finsupp_eq_zero_of_sup_lt _ h₂,
    finsupp_eq_zero_of_sup_lt _ h₃⟩

private theorem completedOutside_eq (hz : Complex.exp l = z) (i L : ℕ)
    (hO : ∀ k, L ≤ k → F a b (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ)) k = 0) :
    (((-1 : ℂ) ^ i * Ring.choose n i) * z ^ (i : ℤ)) •
        completedOutside hu n F a b c m hB hC x y l i =
      Complex.exp (-(l * (jacobiIndex d m n a b c + 1))) •
        ∑ k ∈ Finset.range L, l ^ k •
          (((-1 : ℂ) ^ i * Ring.choose n i) • outside hu n F a b c m i k x y) := by
  let r := jacobiIndex d m n a b c
  let wO : ℂ := (-1 : ℂ) ^ i * Ring.choose n i
  let p : ℤ := m + n - i
  let t : ℂ := (d - p - 1 : ℤ)
  have phaseO : c - t - a - b = -(r + ((i : ℤ) : ℂ) + 1) := by
    dsimp [t, p, r, jacobiIndex]
    push_cast
    ring
  let T : Block a b (c - t) →ₗ[ℂ] Weight D c :=
    (weightModeAt D hu p (c - t) c (by ring)).comp
      ((LinearMap.applyₗ y).comp (LinearMap.applyₗ x))
  unfold completedOutside
  dsimp only
  rw [evaluateCompleted_weight]
  change (wO * z ^ (i : ℤ)) • T (evaluateWeightBlock F l a b (c - t)) = _
  rw [evaluateWeightBlock_eq_sum F l a b (c - t) L hO, phaseO, mul_neg]
  simpa only [T, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, outside, LinearMap.compr₂_apply]
    using scale_branch_term l z T wO i L (F a b (c - t)) r hz

private theorem completedIterate_eq (hz : Complex.exp l = z) (i L : ℕ)
    (hI : ∀ k, L ≤ k → F (a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)) b c k = 0) :
    ((Ring.choose (R := ℤ) m i : ℂ) * z ^ (m - (i : ℤ))) •
        completedIterate hu n F a b c hB hC x y l i =
      Complex.exp (-(l * (jacobiIndex d m n a b c + 1))) •
        ∑ k ∈ Finset.range L, l ^ k •
          ((Ring.choose (R := ℤ) m i : ℂ) • iterate hu n F a b c i k x y) := by
  let r := jacobiIndex d m n a b c
  let wI : ℂ := (Ring.choose (R := ℤ) m i : ℂ)
  let a' : ℂ := a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)
  have phaseI : c - a' - b = -(r + ((m - (i : ℤ) : ℤ) : ℂ) + 1) := by
    dsimp [a', r, jacobiIndex]
    push_cast
    ring
  let T : Block a' b c →ₗ[ℂ] Weight D c :=
    (LinearMap.applyₗ y).comp (LinearMap.applyₗ (weightMode B hu (n + (i : ℤ)) a x))
  rw [completedIterate, evaluateCompleted_weight]
  change (wI * z ^ (m - (i : ℤ))) • T (evaluateWeightBlock F l a' b c) = _
  rw [evaluateWeightBlock_eq_sum F l a' b c L hI, phaseI, mul_neg]
  simpa only [T, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, iterate]
    using scale_branch_term l z T wI (m - (i : ℤ)) L (F a' b c) r hz

private theorem completedRight_eq (hz : Complex.exp l = z) (i L : ℕ)
    (hR : ∀ k, L ≤ k → F a (b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)) c k = 0) :
    (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) * z ^ (n - (i : ℤ))) •
        completedRight hu F a b c m hB hC x y l i =
      Complex.exp (-(l * (jacobiIndex d m n a b c + 1))) •
        ∑ k ∈ Finset.range L, l ^ k •
          (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) •
            rightProduct hu F a b c m i k x y) := by
  let r := jacobiIndex d m n a b c
  let wR : ℂ := (-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i
  let b' : ℂ := b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)
  have phaseR : c - a - b' = -(r + ((n - (i : ℤ) : ℤ) : ℂ) + 1) := by
    dsimp [b', r, jacobiIndex]
    push_cast
    ring
  let T : Block a b' c →ₗ[ℂ] Weight D c :=
    (LinearMap.applyₗ (weightMode C hu (m + (i : ℤ)) b y)).comp (LinearMap.applyₗ x)
  rw [completedRight, evaluateCompleted_weight]
  change (wR * z ^ (n - (i : ℤ))) • T (evaluateWeightBlock F l a b' c) = _
  rw [evaluateWeightBlock_eq_sum F l a b' c L hR, phaseR, mul_neg]
  simpa only [T, LinearMap.comp_apply, LinearMap.applyₗ_apply_apply, rightProduct,
    LinearMap.compl₂_apply] using
      scale_branch_term l z T wR (n - (i : ℤ)) L (F a b' c) r hz

private theorem completedTerm_eq (hz : Complex.exp l = z) (i L : ℕ)
    (hO : ∀ k, L ≤ k → F a b (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ)) k = 0)
    (hI : ∀ k, L ≤ k → F (a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)) b c k = 0)
    (hR : ∀ k, L ≤ k → F a (b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)) c k = 0) :
    completedTerm hu n F a b c m hB hC x y l z i =
      Complex.exp (-(l * (jacobiIndex d m n a b c + 1))) •
        ∑ k ∈ Finset.range L, (l ^ k) •
          (((-1 : ℂ) ^ i * Ring.choose n i) • outside hu n F a b c m i k x y -
          (Ring.choose m i : ℂ) • iterate hu n F a b c i k x y -
          ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) • rightProduct hu F a b c m i k x y) := by
  unfold completedTerm
  rw [iterate_signed_choose, TauCeti.Ring.choose_intCast]
  rw [completedOutside_eq hu n F a b c m hB hC x y l z hz i L hO,
    completedIterate_eq hu n F a b c m hB hC x y l z hz i L hI,
    completedRight_eq hu n F a b c m hB hC x y l z hz i L hR]
  apply Subtype.ext
  simp only [Submodule.coe_sub, Submodule.coe_sum, Submodule.coe_smul, smul_sub,
    Finset.sum_sub_distrib]

private theorem completedTerm_eq_zero_of_tail (hz : Complex.exp l = z) (i : ℕ)
    (hK : ∀ k, outside hu n F a b c m i k = 0 ∧
      iterate hu n F a b c i k = 0 ∧ rightProduct hu F a b c m i k = 0) :
    completedTerm hu n F a b c m hB hC x y l z i = 0 := by
  obtain ⟨J, hJ⟩ := exists_completed_log_cutoff n F a b c m (i + 1)
  have hj k hk := hJ i (Finset.mem_range.mpr (Nat.lt_succ_self i)) k hk
  rw [completedTerm_eq hu n F a b c m hB hC x y l z hz i J
    (fun k hk ↦ (hj k hk).1) (fun k hk ↦ (hj k hk).2.1) (fun k hk ↦ (hj k hk).2.2)]
  simp only [(hK _).1, (hK _).2.1, (hK _).2.2, LinearMap.zero_apply, smul_zero,
    sub_zero, Finset.sum_const_zero]

private theorem completedCoeff_eq_residual_sum (hz : Complex.exp l = z) (K L : ℕ)
    (hK : ∀ i : ℕ, K ≤ i → ∀ k, outside hu n F a b c m i k = 0 ∧
      iterate hu n F a b c i k = 0 ∧ rightProduct hu F a b c m i k = 0)
    (hL : ∀ i ∈ Finset.range K, ∀ k : ℕ, L ≤ k →
      F a b (c - ((d - (m + n - (i : ℤ)) - 1 : ℤ) : ℂ)) k = 0 ∧
      F (a + ((d - (n + (i : ℤ)) - 1 : ℤ) : ℂ)) b c k = 0 ∧
      F a (b + ((d - (m + (i : ℤ)) - 1 : ℤ) : ℂ)) c k = 0) :
    completedJacobiCoeff hu n F a b c m hB hC x y l z =
      Complex.exp (-(l * (jacobiIndex d m n a b c + 1))) •
        ∑ k ∈ Finset.range L, l ^ k • jacobiResidual hu n F a b c m K k x y := by
  have hzK (i : ℕ) (hi : K ≤ i) :=
    completedTerm_eq_zero_of_tail hu n F a b c m hB hC x y l z hz i (hK i hi)
  have hs : Function.support (completedTerm hu n F a b c m hB hC x y l z) ⊆
      (Finset.range K : Set ℕ) := by
    intro i hi
    exact Finset.mem_range.mpr (lt_of_not_ge (fun h ↦ hi (hzK i h)))
  rw [completedJacobiCoeff, finsum_eq_sum_of_support_subset _ hs]
  calc
    _ = ∑ i ∈ Finset.range K, Complex.exp (-(l * (jacobiIndex d m n a b c + 1))) •
        ∑ k ∈ Finset.range L, l ^ k •
          (((-1 : ℂ) ^ i * Ring.choose n i) • outside hu n F a b c m i k x y -
          (Ring.choose m i : ℂ) • iterate hu n F a b c i k x y -
          ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) • rightProduct hu F a b c m i k x y) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      exact completedTerm_eq hu n F a b c m hB hC x y l z hz i L
        (fun k hk ↦ (hL i hi k hk).1) (fun k hk ↦ (hL i hi k hk).2.1)
        (fun k hk ↦ (hL i hi k hk).2.2)
    _ = _ := by
      unfold jacobiResidual
      simp only [LinearMap.sum_apply, LinearMap.sub_apply, LinearMap.smul_apply]
      rw [Finset.smul_sum]
      simp only [Finset.smul_sum, ← smul_assoc]
      exact Finset.sum_comm

omit [DecidableEq ℂ] in
/-- The full, unbounded log coefficient residual for a fixed weight triple. -/
def logJacobiCoeff (k : ℕ) : Block a b c :=
  ∑ᶠ i, (((-1 : ℂ) ^ i * Ring.choose n i) • outside hu n F a b c m i k -
    (Ring.choose m i : ℂ) • iterate hu n F a b c i k -
    ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) • rightProduct hu F a b c m i k)

omit [DecidableEq ℂ] in
private theorem logJacobiCoeff_eq_residual (K : ℕ)
    (hK : ∀ i : ℕ, K ≤ i → ∀ k, outside hu n F a b c m i k = 0 ∧
      iterate hu n F a b c i k = 0 ∧ rightProduct hu F a b c m i k = 0) (k : ℕ) :
    logJacobiCoeff hu n F a b c m k = jacobiResidual hu n F a b c m K k := by
  unfold logJacobiCoeff jacobiResidual
  apply finsum_eq_sum_of_support_subset
  intro i hi
  exact Finset.mem_range.mpr (lt_of_not_ge (fun h ↦ hi (by
    simp only [(hK i h k).1, (hK i h k).2.1, (hK i h k).2.2, smul_zero]
    ext x y
    simp [LinearMap.sub_apply])))

omit [DecidableEq ℂ] in
/-- The logarithmic residual has its actual mode-by-mode expression in the ambient output. -/
theorem coe_logJacobiCoeff_apply [FiniteDimensional ℂ (Weight B a)]
    [FiniteDimensional ℂ (Weight C b)]
    (htr : ∀ (x : Weight B a) (y : Weight C b) (g : ℂ),
      ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0) (k : ℕ) :
    (↑(logJacobiCoeff hu n F a b c m k x y) : P) =
      ∑ᶠ i : ℕ,
        let p : ℤ := m + n - i
        let q : ℤ := n + i
        let s : ℤ := m + i
        ((-1 : ℂ) ^ i * Ring.choose n i) •
          (((D.field u)[[p]]) (F a b (c - ((d - p - 1 : ℤ) : ℂ)) k x y : P)) -
        (Ring.choose m i : ℂ) • (F (a + ((d - q - 1 : ℤ) : ℂ)) b c k (weightMode B hu q a x) y : P) -
        ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) •
          (F a (b + ((d - s - 1 : ℤ) : ℂ)) c k x (weightMode C hu s b y) : P) := by
  obtain ⟨K, hK⟩ := exists_jacobiWeight_cutoff hu n F a b c m htr
  let G (i : ℕ) : Block a b c :=
    ((-1 : ℂ) ^ i * Ring.choose n i) • outside hu n F a b c m i k -
    (Ring.choose m i : ℂ) • iterate hu n F a b c i k -
    ((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) • rightProduct hu F a b c m i k
  have hG : Function.HasFiniteSupport G := TauCeti.hasFiniteSupport_of_forall_eq_zero K fun i hi ↦ by
    simp only [G, (hK i hi k).1, (hK i hi k).2.1, (hK i hi k).2.2, smul_zero]
    ext v w
    simp [LinearMap.sub_apply]
  let E : Block a b c →+ P :=
    { toFun := fun f ↦ ↑(f x y)
      map_zero' := by simp
      map_add' := fun f g ↦ by simp }
  change E (∑ᶠ i, G i) = _
  rw [E.map_finsum hG]
  apply finsum_congr
  intro i
  change (↑(G i x y) : P) = _
  simp only [G, outside, iterate, rightProduct, LinearMap.sub_apply, LinearMap.smul_apply,
    LinearMap.compr₂_apply, LinearMap.comp_apply, LinearMap.compl₂_apply, Submodule.coe_sub,
    Submodule.coe_smul, coe_weightModeAt_apply]

variable [∀ a, FiniteDimensional ℂ (Weight B a)]
  [∀ b, FiniteDimensional ℂ (Weight C b)] [∀ c, FiniteDimensional ℂ (Weight D c)]

/-- The actual completed coefficient is represented by a bilinear block.
Its vanishing is equivalent to vanishing of all logarithmic coefficients. -/
theorem exists_completedJacobiCoeff_map (hF : HasWeightRecurrence F) (hz : Complex.exp l = z)
    (htr : ∀ (x : Weight B a) (y : Weight C b) (g : ℂ),
      ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0) :
    ∃ R : Block a b c,
      (∀ (x : Weight B a) (y : Weight C b),
        completedJacobiCoeff hu n F a b c m hB hC x y l z = R x y) ∧
      (R = 0 ↔ ∀ k, logJacobiCoeff hu n F a b c m k = 0) := by
  obtain ⟨K, hK⟩ := exists_jacobiWeight_cutoff hu n F a b c m htr
  obtain ⟨J, hJ⟩ := exists_completed_log_cutoff n F a b c m K
  let E := weightDefect (B := B) (C := C) (D := D) a b c
  obtain ⟨Q, hQ⟩ := isNilpotent_weightDefect (B := B) (C := C) (D := D) a b c
  let L := max J Q
  have hL : E ^ L = 0 := pow_eq_zero_of_le (le_max_right J Q) hQ
  let R : Block a b c := Complex.exp (-(l * (jacobiIndex d m n a b c + 1))) •
    ∑ k ∈ Finset.range L, l ^ k • jacobiResidual hu n F a b c m K k
  have hval (x : Weight B a) (y : Weight C b) :
      completedJacobiCoeff hu n F a b c m hB hC x y l z = R x y := by
    simpa only [R, LinearMap.smul_apply, LinearMap.sum_apply] using
      completedCoeff_eq_residual_sum hu n F a b c m hB hC x y l z hz K L hK
        (fun i hi k hk ↦ hJ i hi k ((le_max_left J Q).trans hk))
  refine ⟨R, hval, ?_⟩
  simp only [logJacobiCoeff_eq_residual hu n F a b c m K hK]
  exact jacobiResidual_branch_eq_zero_iff hu n F a b c m hF K L hL l

/-- At arbitrary integral Laurent exponents and arbitrary generalized weights,
the actual projected P(z) coefficient vanishes for all homogeneous inputs
exactly when every logarithmic Jacobi coefficient vanishes. -/
theorem completedJacobiCoeff_eq_zero_iff (hF : HasWeightRecurrence F) (hz : Complex.exp l = z)
    (htr : ∀ (x : Weight B a) (y : Weight C b) (g : ℂ),
      ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0) :
    (∀ x : Weight B a, ∀ y : Weight C b,
      completedJacobiCoeff hu n F a b c m hB hC x y l z = 0) ↔
      ∀ k, logJacobiCoeff hu n F a b c m k = 0 := by
  obtain ⟨R, hval, hR⟩ := exists_completedJacobiCoeff_map hu n F a b c m hB hC l z hF hz htr
  have hpoint : (∀ x : Weight B a, ∀ y : Weight C b,
      completedJacobiCoeff hu n F a b c m hB hC x y l z = 0) ↔ R = 0 := by
    simp only [hval]
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      apply LinearMap.ext
      intro y
      simpa only [LinearMap.zero_apply] using h x y
    · intro h x y
      rw [h, LinearMap.zero_apply, LinearMap.zero_apply]
  exact hpoint.trans hR

omit [∀ c, FiniteDimensional ℂ (Weight D c)] in
/-- At the unit point with zero logarithm, the actual projected coefficient
equals the zeroth logarithmic coefficient, pointwise on both weight spaces. -/
theorem completedJacobiCoeff_zero
    (htr : ∀ (x : Weight B a) (y : Weight C b) (g : ℂ),
      ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0) :
    completedJacobiCoeff hu n F a b c m hB hC x y 0 1 =
      logJacobiCoeff hu n F a b c m 0 x y := by
  obtain ⟨K, hK⟩ := exists_jacobiWeight_cutoff hu n F a b c m htr
  obtain ⟨J, hJ⟩ := exists_completed_log_cutoff n F a b c m K
  rw [completedCoeff_eq_residual_sum hu n F a b c m hB hC x y 0 1 Complex.exp_zero K (max 1 J) hK
    (fun i hi k hk ↦ hJ i hi k ((le_max_right 1 J).trans hk)),
    logJacobiCoeff_eq_residual hu n F a b c m K hK]
  simp only [zero_mul, neg_zero, Complex.exp_zero, one_smul]
  rw [Finset.sum_eq_single 0]
  · simp
  · intro k _ hk
    rw [zero_pow hk, zero_smul]
  · intro h
    exact False.elim (h (Finset.mem_range.mpr (by omega)))

section NativeInputs

/-- The projected delta products on arbitrary vectors and a fixed homogeneous state. -/
def nativeJacobiTerm (i : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  let p : ℤ := m + n - i
  let t : ℂ := (d - p - 1 : ℤ)
  let I := evaluateCompleted hB hC F l
  let O := I.compr₂ (weightModeAt D hu p (c - t) c (by ring) ∘ₗ projection D (c - t))
  let W := (I.comp ((B.field u)[[n + (i : ℤ)]])).compr₂ (projection D c)
  let T := (I.compl₂ ((C.field u)[[m + (i : ℤ)]])).compr₂ (projection D c)
  (((-1 : ℂ) ^ i * Ring.choose n i) * z ^ (i : ℤ)) • O -
  (((-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i) * z ^ (m - (i : ℤ))) • W -
  (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) * z ^ (n - (i : ℤ))) • T

omit [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)] in
/-- Each term uses the original native module modes and the genuine completed evaluation. -/
theorem coe_nativeJacobiTerm_apply (i : ℕ) (x : M) (y : N) :
    let p : ℤ := m + n - i
    let t : ℂ := (d - p - 1 : ℤ)
    let I := evaluateCompleted hB hC F l
    (↑(nativeJacobiTerm hu n F c m hB hC l z i x y) : P) =
      (((-1 : ℂ) ^ i * Ring.choose n i) * z ^ (i : ℤ)) •
        (((D.field u)[[p]]) (I x y (c - t) : P)) -
      (((-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i) * z ^ (m - (i : ℤ))) •
        (I (((B.field u)[[n + (i : ℤ)]]) x) y c : P) -
      (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) * z ^ (n - (i : ℤ))) •
        (I x (((C.field u)[[m + (i : ℤ)]]) y) c : P) := by
  simp only [nativeJacobiTerm, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.compr₂_apply,
    LinearMap.comp_apply, LinearMap.compl₂_apply, projection, LinearMap.proj_apply,
    Submodule.coe_sub, Submodule.coe_smul, coe_weightModeAt_apply]

omit [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)] in
private theorem nativeJacobiTerm_weight (i : ℕ) :
    nativeJacobiTerm hu n F c m hB hC l z i (x : M) (y : N) =
      completedTerm hu n F a b c m hB hC x y l z i := by
  simp only [nativeJacobiTerm, completedTerm, completedOutside, completedIterate, completedRight,
    LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.compr₂_apply, LinearMap.comp_apply,
    LinearMap.compl₂_apply, projection, LinearMap.proj_apply, coe_weightMode_apply]

omit [DecidableEq ℂ] [∀ a, FiniteDimensional ℂ (Weight B a)]
  [∀ b, FiniteDimensional ℂ (Weight C b)] in
theorem nativeSeries_eq_of_weight {X : Type*} [AddCommGroup X] [Module ℂ X]
    (hB : (⨆ a, Weight B a) = ⊤) (hC : (⨆ b, Weight C b) = ⊤)
    (S : ℕ → M →ₗ[ℂ] N →ₗ[ℂ] X) (R : M →ₗ[ℂ] N →ₗ[ℂ] X)
    (h : ∀ a b (x : Weight B a) (y : Weight C b),
      ∃ K : ℕ, (∀ i : ℕ, K ≤ i → S i x y = 0) ∧ (∑ᶠ i, S i x y) = R x y)
    (x : M) (y : N) :
    ∃ K : ℕ, (∀ i : ℕ, K ≤ i → S i x y = 0) ∧ (∑ᶠ i, S i x y) = R x y := by
  have hx : x ∈ ⨆ a, Weight B a := by rw [hB]; trivial
  have hy : y ∈ ⨆ b, Weight C b := by rw [hC]; trivial
  induction hx using Submodule.iSup_induction' with
  | mem a x hx =>
    induction hy using Submodule.iSup_induction' with
    | mem b y hy => exact h a b ⟨x, hx⟩ ⟨y, hy⟩
    | zero => exact ⟨0, by simp, by simp⟩
    | add y y' _ _ hy hy' =>
      obtain ⟨K, hK, h₁⟩ := hy
      obtain ⟨L, hL, h₂⟩ := hy'
      refine ⟨max K L, fun i hi ↦ by simp [hK i (by omega), hL i (by omega)], ?_⟩
      simp only [map_add]
      rw [finsum_add_distrib (TauCeti.hasFiniteSupport_of_forall_eq_zero K hK)
        (TauCeti.hasFiniteSupport_of_forall_eq_zero L hL), h₁, h₂]
  | zero => exact ⟨0, by simp, by simp⟩
  | add x x' _ _ hx hx' =>
    obtain ⟨K, hK, h₁⟩ := hx
    obtain ⟨L, hL, h₂⟩ := hx'
    refine ⟨max K L, fun i hi ↦ by simp [hK i (by omega), hL i (by omega)], ?_⟩
    simp only [map_add, LinearMap.add_apply]
    rw [finsum_add_distrib (TauCeti.hasFiniteSupport_of_forall_eq_zero K hK)
      (TauCeti.hasFiniteSupport_of_forall_eq_zero L hL), h₁, h₂]

variable (hF : HasWeightRecurrence F) (hz : Complex.exp l = z)
variable (htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
  ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0)

private def nativeJacobiBlock (a b : ℂ) : Block a b c :=
  Classical.choose (exists_completedJacobiCoeff_map hu n F a b c m hB hC l z hF hz (htr a b))

/-- The genuine native coefficient, extended bilinearly on both full modules. -/
def nativeJacobiCoeff : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  fromWeightBlocks hB hC (nativeJacobiBlock hu n F c m hB hC l z hF hz htr)

/-- For arbitrary original inputs the native coefficient is the actual
finite sum of the three completed delta products. -/
theorem nativeJacobiCoeff_eq_finsum (x : M) (y : N) :
    ∃ K : ℕ, (∀ i : ℕ, K ≤ i → nativeJacobiTerm hu n F c m hB hC l z i x y = 0) ∧
      (∑ᶠ i, nativeJacobiTerm hu n F c m hB hC l z i x y) =
        nativeJacobiCoeff hu n F c m hB hC l z hF hz htr x y := by
  refine nativeSeries_eq_of_weight hB.submodule_iSup_eq_top hC.submodule_iSup_eq_top (nativeJacobiTerm hu n F c m hB hC l z)
    (nativeJacobiCoeff hu n F c m hB hC l z hF hz htr) ?_ x y
  intro a b x y
  obtain ⟨K, hK⟩ := exists_jacobiWeight_cutoff hu n F a b c m (htr a b)
  simp only [nativeJacobiTerm_weight]
  refine ⟨K, fun i hi ↦ completedTerm_eq_zero_of_tail hu n F a b c m hB hC x y l z hz i (hK i hi), ?_⟩
  change completedJacobiCoeff hu n F a b c m hB hC x y l z = _
  rw [nativeJacobiCoeff, fromWeightBlocks_weight]
  exact (Classical.choose_spec
    (exists_completedJacobiCoeff_map hu n F a b c m hB hC l z hF hz (htr a b))).1 x y

/-- Vanishing on the full two input modules is equivalent to vanishing
of the log residual on every homogeneous input block. -/
theorem nativeJacobiCoeff_eq_zero_iff :
    nativeJacobiCoeff hu n F c m hB hC l z hF hz htr = 0 ↔
      ∀ a b k, logJacobiCoeff hu n F a b c m k = 0 := by
  constructor
  · intro h a b
    apply (Classical.choose_spec
      (exists_completedJacobiCoeff_map hu n F a b c m hB hC l z hF hz (htr a b))).2.mp
    change nativeJacobiBlock hu n F c m hB hC l z hF hz htr a b = 0
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    have hp := LinearMap.congr_fun (LinearMap.congr_fun h (x : M)) (y : N)
    rw [nativeJacobiCoeff, fromWeightBlocks_weight] at hp
    simpa only [LinearMap.zero_apply] using hp
  · intro h
    apply Submodule.hom_ext_of_iSup_eq_top hB.submodule_iSup_eq_top
    intro a x hx
    apply Submodule.hom_ext_of_iSup_eq_top hC.submodule_iSup_eq_top
    intro b y hy
    let x' : Weight B a := ⟨x, hx⟩
    let y' : Weight C b := ⟨y, hy⟩
    change nativeJacobiCoeff hu n F c m hB hC l z hF hz htr (x' : M) (y' : N) = _
    rw [nativeJacobiCoeff, fromWeightBlocks_weight]
    have hz' : nativeJacobiBlock hu n F c m hB hC l z hF hz htr a b = 0 :=
      (Classical.choose_spec
        (exists_completedJacobiCoeff_map hu n F a b c m hB hC l z hF hz (htr a b))).2.mpr (h a b)
    simp only [hz', LinearMap.zero_apply]

/-- Logarithmic coefficient on both modules at a specified complex mode.
Each input weight pair selects its actual output generalized eigenspace. -/
def nativeLogJacobiCoeff (d : ℤ) (u : V) (hu : u ∈ A.grading d)
    (F : Blocks B C D) (n m : ℤ) (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (r : ℂ) (k : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] P :=
  fromWeightBlocks hB hC fun a b ↦
    let c : ℂ := d + a + b - m - n - r - 2
    (logJacobiCoeff hu n F a b c m k).compr₂ (Weight D c).subtype

omit [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)] in
theorem nativeLogJacobiCoeff_weight (d : ℤ) (u : V) (hu : u ∈ A.grading d)
    (F : Blocks B C D) (n m : ℤ) (hB : DirectSum.IsInternal (Weight B))
    (hC : DirectSum.IsInternal (Weight C)) (r : ℂ) (k : ℕ)
    (a b : ℂ) (x : Weight B a) (y : Weight C b) :
    nativeLogJacobiCoeff d u hu F n m hB hC r k (x : M) (y : N) =
      (logJacobiCoeff hu n F a b (d + a + b - m - n - r - 2) m k x y : P) := by
  rw [nativeLogJacobiCoeff, fromWeightBlocks_weight]
  rfl

private theorem nativeLogJacobiCoeff_eq_zero_of_native
    (h : ∀ c : ℂ, nativeJacobiCoeff hu n F c m hB hC l z hF hz htr = 0)
    (r : ℂ) (k : ℕ) : nativeLogJacobiCoeff d u hu F n m hB hC r k = 0 := by
  apply Submodule.hom_ext_of_iSup_eq_top hB.submodule_iSup_eq_top
  intro a x hx
  apply Submodule.hom_ext_of_iSup_eq_top hC.submodule_iSup_eq_top
  intro b y hy
  let x' : Weight B a := ⟨x, hx⟩
  let y' : Weight C b := ⟨y, hy⟩
  let c : ℂ := d + a + b - m - n - r - 2
  have hl := (nativeJacobiCoeff_eq_zero_iff hu n F c m hB hC l z hF hz htr).mp (h c) a b k
  change nativeLogJacobiCoeff d u hu F n m hB hC r k (x' : M) (y' : N) = _
  rw [nativeLogJacobiCoeff, fromWeightBlocks_weight]
  change (↑(logJacobiCoeff hu n F a b c m k x' y') : P) = _
  simp only [hl, LinearMap.zero_apply, Submodule.coe_zero]

private theorem nativeJacobiCoeff_eq_zero_of_log
    (h : ∀ (r : ℂ) (k : ℕ), nativeLogJacobiCoeff d u hu F n m hB hC r k = 0)
    (c : ℂ) : nativeJacobiCoeff hu n F c m hB hC l z hF hz htr = 0 := by
  apply (nativeJacobiCoeff_eq_zero_iff hu n F c m hB hC l z hF hz htr).mpr
  intro a b k
  let r : ℂ := d + a + b - m - n - c - 2
  have he : (d + a + b - m - n - r - 2 : ℂ) = c := by dsimp [r]; ring
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  have hl := LinearMap.congr_fun (LinearMap.congr_fun (h r k) (x : M)) (y : N)
  rw [nativeLogJacobiCoeff, fromWeightBlocks_weight] at hl
  change (↑(logJacobiCoeff hu n F a b _ m k x y) : P) = 0 at hl
  have hcast (e : ℂ) (hec : e = c)
      (hh : (↑(logJacobiCoeff hu n F a b e m k x y) : P) = 0) :
      (↑(logJacobiCoeff hu n F a b c m k x y) : P) = 0 := by
    subst e
    exact hh
  apply Subtype.ext
  exact hcast _ he hl

/-- At fixed homogeneous state and Laurent exponents, all actual completed
projections vanish exactly when all complex modes and log degrees vanish. -/
theorem nativeJacobi_allWeights_eq_zero_iff :
    (∀ c : ℂ, nativeJacobiCoeff hu n F c m hB hC l z hF hz htr = 0) ↔
      ∀ (r : ℂ) (k : ℕ), nativeLogJacobiCoeff d u hu F n m hB hC r k = 0 := by
  constructor
  · exact nativeLogJacobiCoeff_eq_zero_of_native hu n F m hB hC l z hF hz htr
  · exact nativeJacobiCoeff_eq_zero_of_log hu n F m hB hC l z hF hz htr

end NativeInputs

end Completed

end Residual

end TauCeti.VertexOperator.WeightCompletion

/- # Jacobi coefficients for all states of the native grading -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable (A) in
/-- The actual finite homogeneous decomposition of a state. -/
def stateComponents (u : V) : ⨁ d : ℤ, A.grading d :=
  letI := A.isInternal_grading.chooseDecomposition
  DirectSum.decompose A.grading u

variable (A) in
/-- The finitely many nonzero components of the native state. -/
def stateSupport (u : V) : Finset ℤ := by
  classical
  exact (stateComponents A u).support

theorem sum_stateComponents (u : V) :
    ∑ d ∈ stateSupport A u, (stateComponents A u d : V) = u := by
  classical
  let _ := A.isInternal_grading.chooseDecomposition
  exact DirectSum.sum_support_decompose A.grading u

@[expose] def stateSum {E : Type*} [AddCommMonoid E] (u : V)
    (f : ∀ d, A.grading d → E) : E :=
  ∑ d ∈ stateSupport A u, f d (stateComponents A u d)

private theorem stateSum_of_mem {E : Type*} [AddCommMonoid E] {d : ℤ} {u : V}
    (hu : u ∈ A.grading d) (f : ∀ d, A.grading d → E) (hf : ∀ e, f e 0 = 0) :
    stateSum u f = f d ⟨u, hu⟩ := by
  classical
  let _ := A.isInternal_grading.chooseDecomposition
  unfold stateSum stateSupport stateComponents
  rw [DirectSum.decompose_of_mem A.grading hu]
  change (DFinsupp.single d (⟨u, hu⟩ : A.grading d)).sum f = _
  exact DFinsupp.sum_single_index (hf d)

variable [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D) (n m : ℤ) (l z : ℂ) (c : ℂ)

private theorem nativeJacobiTerm_zero_state (d : ℤ) (i : ℕ) :
    nativeJacobiTerm (A.grading d).zero_mem n F c m hB hC l z i = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  rw [coe_nativeJacobiTerm_apply]
  simp

/-- The actual delta-product summand for an arbitrary state, computed by finite
decomposition of the output action into its homogeneous modes. -/
def stateJacobiTerm (u : V) (i : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  stateSum u fun _ v ↦ nativeJacobiTerm v.property n F c m hB hC l z i

theorem stateJacobiTerm_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) (i : ℕ) :
    stateJacobiTerm hB hC F n m l z c u i = nativeJacobiTerm hu n F c m hB hC l z i :=
  stateSum_of_mem hu _ fun d ↦ nativeJacobiTerm_zero_state hB hC F n m l z c d i

omit [DecidableEq ℂ] in
private theorem sum_stateMode {W : Type*} [AddCommGroup W] [Module ℂ W]
    (Q : A.WeakModule W) (u : V) (p : ℤ) (w : W) :
    ∑ d ∈ stateSupport A u, ((Q.field (stateComponents A u d : V))[[p]]) w =
      ((Q.field u)[[p]]) w := by
  conv_rhs => rw [← sum_stateComponents (A := A) u]
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]

/-- For an arbitrary state the first and second input terms are the original
native fields. The completion term uses the sum of their output weight shifts. -/
theorem coe_stateJacobiTerm_apply (u : V) (i : ℕ) (x : M) (y : N) :
    let p : ℤ := m + n - i
    let I := evaluateCompleted hB hC F l
    (↑(stateJacobiTerm hB hC F n m l z c u i x y) : P) =
      (((-1 : ℂ) ^ i * Ring.choose n i) * z ^ (i : ℤ)) •
        (∑ d ∈ stateSupport A u, ((D.field (stateComponents A u d : V))[[p]])
          (I x y (c - ((d - p - 1 : ℤ) : ℂ)) : P)) -
      (((-1 : ℂ) ^ i * Ring.choose ((i : ℤ) - m - 1 : ℤ) i) * z ^ (m - (i : ℤ))) •
        (I (((B.field u)[[n + (i : ℤ)]]) x) y c : P) -
      (((-1 : ℂ) ^ (n + (i : ℤ)) * Ring.choose n i) * z ^ (n - (i : ℤ))) •
        (I x (((C.field u)[[m + (i : ℤ)]]) y) c : P) := by
  let I := evaluateCompleted hB hC F l
  let J := I.compr₂ ((Weight D c).subtype ∘ₗ projection D c)
  have h₁ : (∑ d ∈ stateSupport A u,
      (I (((B.field (stateComponents A u d : V))[[n + (i : ℤ)]]) x) y c : P)) =
      (I (((B.field u)[[n + (i : ℤ)]]) x) y c : P) := by
    change (∑ d ∈ stateSupport A u,
      J (((B.field (stateComponents A u d : V))[[n + (i : ℤ)]]) x) y) =
      J (((B.field u)[[n + (i : ℤ)]]) x) y
    rw [← sum_stateMode B u _ x, map_sum, LinearMap.sum_apply]
  have h₂ : (∑ d ∈ stateSupport A u,
      (I x (((C.field (stateComponents A u d : V))[[m + (i : ℤ)]]) y) c : P)) =
      (I x (((C.field u)[[m + (i : ℤ)]]) y) c : P) := by
    change (∑ d ∈ stateSupport A u,
      J x (((C.field (stateComponents A u d : V))[[m + (i : ℤ)]]) y)) =
      J x (((C.field u)[[m + (i : ℤ)]]) y)
    rw [← sum_stateMode C u _ y, map_sum]
  simp only [stateJacobiTerm, stateSum, LinearMap.sum_apply, Submodule.coe_sum,
    coe_nativeJacobiTerm_apply, Finset.sum_sub_distrib, ← Finset.smul_sum]
  rw [h₁, h₂]

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ e, FiniteDimensional ℂ (Weight D e)]
  (hF : HasWeightRecurrence F) (hz : Complex.exp l = z)
  (htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0)

/-- The completed coefficient on all states and both full input modules. -/
def stateJacobiCoeff (u : V) : M →ₗ[ℂ] N →ₗ[ℂ] Weight D c :=
  stateSum u fun _ v ↦ nativeJacobiCoeff v.property n F c m hB hC l z hF hz htr

/-- A projected identity holding on each homogeneous state holds on the whole state space. -/
theorem stateJacobiCoeff_eq_zero_of_homogeneous
    (h : ∀ (d : ℤ) (u : V) (hu : u ∈ A.grading d),
      nativeJacobiCoeff hu n F c m hB hC l z hF hz htr = 0) (u : V) :
    stateJacobiCoeff hB hC F n m l z c hF hz htr u = 0 := by
  exact Finset.sum_eq_zero fun d _ ↦ h d (stateComponents A u d) (stateComponents A u d).property

omit [∀ e, FiniteDimensional ℂ (Weight D e)] in
/-- All-state logarithmic residual at one specified complex mode and log degree. -/
@[expose] def stateLogJacobiCoeff (u : V) (r : ℂ) (k : ℕ) : M →ₗ[ℂ] N →ₗ[ℂ] P :=
  stateSum (A := A) u fun d (v : A.grading d) ↦
    nativeLogJacobiCoeff (D := D) d (v : V) v.property F n m hB hC r k

omit [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ e, FiniteDimensional ℂ (Weight D e)] in
theorem stateLogJacobiCoeff_eq_sum (u : V) (r : ℂ) (k : ℕ) :
    stateLogJacobiCoeff hB hC F n m u r k =
      ∑ d ∈ stateSupport A u,
        nativeLogJacobiCoeff (D := D) d (stateComponents A u d : V)
          (stateComponents A u d).property F n m hB hC r k := rfl

/-- The arbitrary-state coefficient is the finite sum of actual delta-product terms. -/
theorem stateJacobiCoeff_eq_finsum (u : V) (x : M) (y : N) :
    ∃ K : ℕ, (∀ i : ℕ, K ≤ i → stateJacobiTerm hB hC F n m l z c u i x y = 0) ∧
      (∑ᶠ i, stateJacobiTerm hB hC F n m l z c u i x y) =
        stateJacobiCoeff hB hC F n m l z c hF hz htr u x y := by
  classical
  let v := stateComponents A u
  choose K hK he using fun d : ℤ ↦
    nativeJacobiCoeff_eq_finsum (v d).property n F c m hB hC l z hF hz htr x y
  refine ⟨(stateSupport A u).sup K, ?_, ?_⟩
  · intro i hi
    simp only [stateJacobiTerm, stateSum, LinearMap.sum_apply]
    apply Finset.sum_eq_zero
    intro d hd
    exact hK d i ((Finset.le_sup hd).trans hi)
  · simp only [stateJacobiTerm, stateJacobiCoeff, stateSum, LinearMap.sum_apply]
    rw [← sum_finsum_comm]
    · exact Finset.sum_congr rfl fun d _ ↦ he d
    · intro d _
      exact TauCeti.hasFiniteSupport_of_forall_eq_zero (K d) (hK d)

private theorem nativeJacobiCoeff_zero_state (d : ℤ) :
    nativeJacobiCoeff (A.grading d).zero_mem n F c m hB hC l z hF hz htr = 0 := by
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  obtain ⟨_, _, he⟩ := nativeJacobiCoeff_eq_finsum (A.grading d).zero_mem n F c m hB hC l z
    hF hz htr x y
  simpa only [nativeJacobiTerm_zero_state, LinearMap.zero_apply, finsum_zero] using he.symm

theorem stateJacobiCoeff_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d) :
    stateJacobiCoeff hB hC F n m l z c hF hz htr u =
      nativeJacobiCoeff hu n F c m hB hC l z hF hz htr :=
  stateSum_of_mem hu _ fun d ↦ nativeJacobiCoeff_zero_state hB hC F n m l z c hF hz htr d

include hF hz htr in
theorem stateLogJacobiCoeff_of_mem {d : ℤ} {u : V} (hu : u ∈ A.grading d)
    (r : ℂ) (k : ℕ) :
    stateLogJacobiCoeff hB hC F n m u r k = nativeLogJacobiCoeff d u hu F n m hB hC r k := by
  refine stateSum_of_mem hu _ fun e ↦ ?_
  exact (nativeJacobi_allWeights_eq_zero_iff (A.grading e).zero_mem n F m hB hC l z hF hz htr).mp
    (fun c ↦ nativeJacobiCoeff_zero_state hB hC F n m l z c hF hz htr e) r k

/-- The all-state completed Jacobi condition is equivalent to the all-state
logarithmic Jacobi condition, retaining every complex mode and log degree. -/
theorem stateJacobi_eq_zero_iff :
    (∀ u : V, ∀ c : ℂ, stateJacobiCoeff hB hC F n m l z c hF hz htr u = 0) ↔
      ∀ (u : V) (r : ℂ) (k : ℕ), stateLogJacobiCoeff hB hC F n m u r k = 0 := by
  constructor
  · intro h u r k
    apply Finset.sum_eq_zero
    intro d _
    let v := stateComponents A u d
    apply (nativeJacobi_allWeights_eq_zero_iff v.property n F m hB hC l z hF hz htr).mp ?_ r k
    intro c
    rw [← stateJacobiCoeff_of_mem hB hC F n m l z c hF hz htr v.property]
    exact h v c
  · intro h u c
    apply Finset.sum_eq_zero
    intro d _
    let v := stateComponents A u d
    apply (nativeJacobi_allWeights_eq_zero_iff v.property n F m hB hC l z hF hz htr).mpr ?_ c
    intro r k
    rw [← stateLogJacobiCoeff_of_mem hB hC F n m l z hF hz htr v.property]
    exact h v r k

end TauCeti.VertexOperator.WeightCompletion

/- # The conformal brackets of the actual completed evaluation -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator
open TauCeti.FormalVertexAxioms.WeakModule

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D) (l z : ℂ) (c : ℂ)

private theorem conformalTerm (p i : ℕ) (x : M) (y : N) :
    let I := evaluateCompleted hB hC F l
    (↑(nativeJacobiTerm A.conformalVector_mem_grading_two 0 F c p hB hC l z i x y) : P) =
      (if i = 0 then D.L ((p : ℤ) - 1) (I x y (c + ((p : ℤ) - 1 : ℤ)) : P) else 0) -
      ((p.choose i : ℂ) * z ^ ((p : ℤ) - i)) • (I (B.L ((i : ℤ) - 1) x) y c : P) -
      (if i = 0 then (I x (C.L ((p : ℤ) - 1) y) c : P) else 0) := by
  rw [coe_nativeJacobiTerm_apply]
  dsimp only
  rw [TauCeti.VertexOperator.Pz.iterate_signed_choose, Ring.choose_natCast]
  have hmode (k : ℤ) : k - 1 + 1 = k := by omega
  by_cases hi : i = 0
  · subst i
    have hidx : (c - ((2 - ((p : ℤ) + 0 - (0 : ℕ)) - 1 : ℤ) : ℂ)) =
        c + ((p : ℤ) - 1 : ℤ) := by push_cast; ring
    rw [hidx]
    simp [L_def, hmode]
  · have hz : Ring.choose (0 : ℤ) i = 0 := by
      rw [show (0 : ℤ) = ((0 : ℕ) : ℤ) by rfl, Ring.choose_natCast,
        Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hi), Nat.cast_zero]
    simp [hi, hz, L_def, hmode]

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ e, FiniteDimensional ℂ (Weight D e)]
  (hF : HasWeightRecurrence F) (hz : Complex.exp l = z)
  (htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0)

omit [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ e, FiniteDimensional ℂ (Weight D e)] in
private theorem conformalTerm_support (p : ℕ) (x : M) (y : N) :
    Function.support (fun i ↦
      nativeJacobiTerm A.conformalVector_mem_grading_two 0 F c p hB hC l z i x y) ⊆
      Finset.range (p + 1) := by
  intro i hi
  by_contra hn
  have hpi : p < i := by
    have hb : i ∉ Finset.range (p + 1) := hn
    rw [Finset.mem_range] at hb
    omega
  apply hi
  apply Subtype.ext
  simp only [Submodule.coe_zero, conformalTerm, Nat.choose_eq_zero_of_lt hpi,
    Nat.cast_zero, zero_mul, zero_smul, ite_eq_right (by omega : i ≠ 0), sub_zero]

omit [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ e, FiniteDimensional ℂ (Weight D e)] in
private theorem conformal_reflected_sum (p : ℕ) (x : M) (y : N) :
    (∑ i ∈ Finset.range (p + 1),
        ((p.choose i : ℂ) * z ^ ((p : ℤ) - i)) •
          (evaluateCompleted hB hC F l (B.L ((i : ℤ) - 1) x) y c : P)) =
    ∑ t ∈ Finset.range (p + 1),
        ((p.choose t : ℂ) * z ^ t) •
          (evaluateCompleted hB hC F l (B.L ((p : ℤ) - 1 - t) x) y c : P) := by
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro t ht
  have htp : t ≤ p := Nat.le_of_lt_succ (Finset.mem_range.mp ht)
  rw [Nat.add_sub_cancel, Nat.choose_symm htp, Nat.cast_sub htp]
  have h₁ : (p : ℤ) - ((p : ℤ) - t) = t := by omega
  have h₂ : (p : ℤ) - t - 1 = (p : ℤ) - 1 - t := by omega
  rw [h₁, h₂, zpow_natCast]

/-- Taking the two indicated Laurent coefficients of the conformal-vector Jacobi equation
gives the bracket with the actual native conformal modes at each completed projection. -/
theorem completed_conformalBracket (p : ℕ) (x : M) (y : N)
    (h : stateJacobiCoeff hB hC F 0 p l z c hF hz htr A.conformalVector = 0) :
    let I := evaluateCompleted hB hC F l
    D.L ((p : ℤ) - 1) (I x y (c + ((p : ℤ) - 1 : ℤ)) : P) =
      (I x (C.L ((p : ℤ) - 1) y) c : P) +
      ∑ t ∈ Finset.range (p + 1),
        ((p.choose t : ℂ) * z ^ t) • (I (B.L ((p : ℤ) - 1 - t) x) y c : P) := by
  dsimp only
  let w (i : ℕ) := nativeJacobiTerm A.conformalVector_mem_grading_two 0 F c p hB hC l z i x y
  obtain ⟨_, _, he⟩ := nativeJacobiCoeff_eq_finsum A.conformalVector_mem_grading_two 0 F c p
    hB hC l z hF hz htr x y
  rw [stateJacobiCoeff_of_mem hB hC F 0 p l z c hF hz htr A.conformalVector_mem_grading_two] at h
  change (∑ᶠ i, w i) = _ at he
  have htail : Function.support w ⊆ Finset.range (p + 1) :=
    conformalTerm_support hB hC F l z c p x y
  rw [finsum_eq_sum_of_support_subset _ htail, h, LinearMap.zero_apply, LinearMap.zero_apply] at he
  have hP := congrArg (fun v : Weight D c ↦ (v : P)) he
  simp only [Submodule.coe_sum, w, conformalTerm, Submodule.coe_zero, Finset.sum_sub_distrib] at hP
  simp only [Finset.sum_ite_eq', Finset.mem_range, Nat.zero_lt_succ, ite_true] at hP
  rw [conformal_reflected_sum hB hC F l z c p x y] at hP
  rw [sub_eq_zero, sub_eq_iff_eq_add] at hP
  simpa only [add_comm] using hP

end TauCeti.VertexOperator.WeightCompletion

/- # The coupled derivative of the logarithmic coefficient family -/

public section

noncomputable section

open TauCeti.FormalVertexAxioms.WeakModule
open scoped BigOperators DirectSum VertexOperator

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

variable [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D) (hF : HasWeightRecurrence F)
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)]
  (htr : ∀ a b (x : Weight B a) (y : Weight C b) (g : ℂ),
    ∃ T : ℕ, ∀ i : ℕ, T ≤ i → ∀ k, F a b (g - (i : ℂ)) k x y = 0)

private theorem baseDerivative_of_bracket (a b c : ℂ)
    (hj : stateJacobiCoeff hB hC F 0 1 0 1 c hF Complex.exp_zero htr A.conformalVector = 0) :
    let T := weightMode B A.conformalVector_mem_grading_two 0 a
    (F (a + ((2 - 0 - 1 : ℤ) : ℂ)) b c 0).comp T =
      (-(a + b - c)) • F a b c 0 + weightDefect a b c (F a b c 0) := by
  dsimp only
  apply LinearMap.ext
  intro x
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  let T := weightMode B A.conformalVector_mem_grading_two 0 a
  let x0 : Weight B a := ⟨B.L 0 x, zeroMode_mapsTo_weight B a x.property⟩
  let y0 : Weight C b := ⟨C.L 0 y, zeroMode_mapsTo_weight C b y.property⟩
  let I := evaluateCompleted hB hC F 0
  have hT : (T x : M) = B.L (-1) x := by
    exact (coe_weightMode_apply B A.conformalVector_mem_grading_two 0 a x).trans
      (by rw [L_def, neg_add_cancel])
  have hh : D.L 0 (I x y c : P) =
      (I x y0 c : P) + ((I (T x) y c : P) + (I x0 y c : P)) := by
    have h := completed_conformalBracket hB hC F 0 1 c hF Complex.exp_zero htr 1 (x : M) (y : N) hj
    dsimp only at h
    have hc : c + ((((1 : ℕ) : ℤ) - 1 : ℤ) : ℂ) = c := by norm_num
    rw [hc] at h
    rw [hT]
    norm_num [I, x0, y0, Finset.sum_range_succ] at h ⊢
    rw [add_comm (evaluateCompleted hB hC F 0 (B.L 0 x) y c : P)
      (evaluateCompleted hB hC F 0 (B.L (-1) x) y c : P)] at h
    exact h
  change D.L 0 (evaluateCompleted hB hC F 0 (x : M) (y : N) c : P) = _ at hh
  simp only [I, evaluateCompleted_weight, evaluateWeightBlock_zero] at hh
  have hx0 : nilpotentPart B a x = x0 - a • x := by
    apply Subtype.ext
    simp only [coe_nilpotentPart_apply, Submodule.coe_sub, Submodule.coe_smul, x0]
  have hy0 : nilpotentPart C b y = y0 - b • y := by
    apply Subtype.ext
    simp only [coe_nilpotentPart_apply, Submodule.coe_sub, Submodule.coe_smul, y0]
  have hX : (↑(F a b c 0 (nilpotentPart B a x) y) : P) =
      (↑(F a b c 0 x0 y) : P) - a • (↑(F a b c 0 x y) : P) := by
    rw [hx0]
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
      Submodule.coe_smul, Submodule.coe_sub]
  have hY : (↑(F a b c 0 x (nilpotentPart C b y)) : P) =
      (↑(F a b c 0 x y0) : P) - b • (↑(F a b c 0 x y) : P) := by
    rw [hy0]
    simp only [map_sub, map_smul, Submodule.coe_smul, Submodule.coe_sub]
  simp only [LinearMap.comp_apply, LinearMap.add_apply, LinearMap.smul_apply, Submodule.coe_add,
    Submodule.coe_smul, weightDefect, bilinearDefect_apply, Submodule.coe_sub,
    coe_nilpotentPart_apply, hX, hY]
  linear_combination (norm := module) -hh

include hF htr in
/-- The actual L(−1) insertion shifts the mode index by one and forces the coupled log derivative. -/
theorem logarithmicDerivative_of_jacobi (a b c : ℂ) (k : ℕ)
    (hj : ∀ (u : V) (r : ℂ) (j : ℕ), stateLogJacobiCoeff hB hC F 0 1 u r j = 0) :
    let T := weightMode B A.conformalVector_mem_grading_two 0 a
    (F (a + ((2 - 0 - 1 : ℤ) : ℂ)) b c k).comp T =
      (-(a + b - c)) • F a b c k + ((k : ℂ) + 1) • F a b c (k + 1) := by
  dsimp only
  rw [hF]
  let a' : ℂ := a + ((2 - 0 - 1 : ℤ) : ℂ)
  let T := weightMode B A.conformalVector_mem_grading_two 0 a
  let E := weightDefect (B := B) (C := C) (D := D) a b c
  let q : ℂ := -(a + b - c)
  change (F a' b c k).comp T = q • F a b c k + E (F a b c k)
  induction k with
  | zero =>
    apply baseDerivative_of_bracket hB hC F hF htr
    exact (stateJacobi_eq_zero_iff hB hC F 0 1 0 1 hF Complex.exp_zero htr).mpr hj A.conformalVector c
  | succ k ih =>
    let s : ℂ := (k : ℂ) + 1
    have hs : s ≠ 0 := by dsimp [s]; exact_mod_cast Nat.succ_ne_zero k
    have hc :
        s • ((F a' b c (k + 1)).comp T) =
          s • (q • F a b c (k + 1) + E (F a b c (k + 1))) := by
      calc
        _ = (s • F a' b c (k + 1)).comp T := rfl
        _ = E ((F a' b c k).comp T) := by
          rw [show s • F a' b c (k + 1) = weightDefect a' b c (F a' b c k) from hF a' b c k]
          exact (weightDefect_firstMode A.conformalVector_mem_grading_two 0 a b c (F a' b c k)).symm
        _ = s • (q • F a b c (k + 1) + E (F a b c (k + 1))) := by
          have he : E (F a b c k) = s • F a b c (k + 1) := (hF a b c k).symm
          rw [ih, map_add, map_smul, he, map_smul, smul_add, smul_comm q s]
    have hinv := congrArg (s⁻¹ • ·) hc
    simpa only [smul_smul, inv_mul_cancel₀ hs, one_smul] using hinv

end TauCeti.VertexOperator.WeightCompletion

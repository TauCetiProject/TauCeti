/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.RingTheory.Finiteness.Nilpotent
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.NativeField
public import TauCeti.LinearAlgebra.Submodule.EqOn

/-!
# P(1) compatible logarithmic reconstruction: NativeEquivalence

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- Complete logarithmic Jacobi on the actual modules and its finite coefficient presentation. -/

public section

noncomputable section

open scoped BigOperators DirectSum VertexOperator
open TauCeti.VertexOperator.LogCoefficientBridge

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
  (F : Blocks B C D)

omit [DecidableEq ℂ] in
private theorem nativeStateMode_sum {X : Type*} [AddCommGroup X] [Module ℂ X]
    (Q : A.WeakModule X) (u : V) (p : ℤ) (x : X) :
    (∑ d ∈ stateSupport A u, ((Q.field (stateComponents A u d : V))[[p]]) x) =
      ((Q.field u)[[p]]) x := by
  conv_rhs => rw [← sum_stateComponents (A := A) u]
  simp only [map_sum, Finset.sum_apply, LinearMap.sum_apply]

private theorem nativeJacobiTerm_sum (u : V) (n m : ℤ) (r : ℂ) (k i : ℕ)
    (x : M) (y : N) :
    (∑ d ∈ stateSupport A u, nativeReconstructedJacobiTerm hB hC F (stateComponents A u d : V)
      n m r k i x y) = nativeReconstructedJacobiTerm hB hC F u n m r k i x y := by
  let I := nativeReconstructedCoefficient hB hC F (m + r - i) k
  let J := nativeReconstructedCoefficient hB hC F (n + r - i) k
  have he : (∑ d ∈ stateSupport A u, I (((B.field (stateComponents A u d : V))[[n + i]]) x) y) =
      I (((B.field u)[[n + i]]) x) y := by
    rw [← nativeStateMode_sum B u _ x, map_sum, LinearMap.sum_apply]
  have hf : (∑ d ∈ stateSupport A u, J x (((C.field (stateComponents A u d : V))[[m + i]]) y)) =
      J x (((C.field u)[[m + i]]) y) := by
    rw [← nativeStateMode_sum C u _ y, map_sum]
  simp only [nativeReconstructedJacobiTerm_apply, Finset.sum_sub_distrib, ← Finset.smul_sum,
    nativeStateMode_sum D u]
  rw [show _ = _ from he, show _ = _ from hf]

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

/-- The whole native Jacobi residual is the sum of the original module-field terms. -/
theorem nativeReconstructedJacobi_eq (hD : WeightCosetsLowerTruncated D)
    (u : V) (n m : ℤ) (r : ℂ) (k : ℕ) (x : M) (y : N) :
    (∑ᶠ i, nativeReconstructedJacobiTerm hB hC F u n m r k i x y) =
      stateLogJacobiCoeff hB hC F n m u r k x y := by
  have hhom (d : ℤ) (v : V) (hv : v ∈ A.grading d) :
      (∑ᶠ i, nativeReconstructedJacobiTerm hB hC F v n m r k i x y) =
        nativeLogJacobiCoeff d v hv F n m hB hC r k x y := by
    refine (nativeSeries_eq_of_weight hB.submodule_iSup_eq_top hC.submodule_iSup_eq_top
      (nativeReconstructedJacobiTerm hB hC F v n m r k)
      (nativeLogJacobiCoeff d v hv F n m hB hC r k) (fun a b X Y ↦ ?_) x y).choose_spec.2
    obtain ⟨K, hK⟩ := nativeReconstructedJacobiTerm_eventually_zero hB hC F hD v n m r X Y
    exact ⟨K, fun i hi ↦ hK i hi k, nativeJacobi_homogeneousPair hB hC F hD hv n m r k a b X Y⟩
  simp only [stateLogJacobiCoeff_eq_sum, LinearMap.sum_apply]
  simp_rw [← hhom]
  rw [sum_finsum_comm]
  · exact finsum_congr fun i ↦ (nativeJacobiTerm_sum hB hC F u n m r k i x y).symm
  · intro d _
    obtain ⟨K, hK⟩ := nativeReconstructedJacobiTerm_eventually_zero hB hC F hD
      (stateComponents A u d : V) n m r x y
    exact TauCeti.hasFiniteSupport_of_forall_eq_zero K fun i hi ↦ hK i hi k


/-- Native coefficient Jacobi holds exactly when the corresponding block residual vanishes. -/
theorem nativeCoefficientJacobi_iff_residual (hD : WeightCosetsLowerTruncated D)
    (u : V) (n m : ℤ) (r : ℂ) (k : ℕ) (x : M) (y : N) :
    let Y s := (nativeReconstructedFiniteCoefficients hB hC F).val s k
    ((∑ᶠ i : ℕ, Ring.choose m i • Y (m + r - i) (((B.field u)[[n + i]]) x) y) =
      ∑ᶠ i : ℕ, ((-1 : ℤ) ^ i * Ring.choose n i) •
        (((D.field u)[[m + n - i]]) (Y (r + i) x y) -
          (n.negOnePow : ℤ) • Y (n + r - i) x (((C.field u)[[m + i]]) y))) ↔
      stateLogJacobiCoeff hB hC F n m u r k x y = 0 := by
  dsimp only
  simp only [nativeReconstructedFiniteCoefficients_apply]
  let Y s := nativeReconstructedCoefficient hB hC F s k
  let L (i : ℕ) := Ring.choose m i • Y (m + r - i) (((B.field u)[[n + i]]) x) y
  let R (i : ℕ) := ((-1 : ℤ) ^ i * Ring.choose n i) •
    (((D.field u)[[m + n - i]]) (Y (r + i) x y) -
      (n.negOnePow : ℤ) • Y (n + r - i) x (((C.field u)[[m + i]]) y))
  change ((∑ᶠ i, L i) = ∑ᶠ i, R i) ↔ _
  have hL := (B.field u).hasFiniteSupport_intertwining_jacobi_lhs Y x y m n r
  obtain ⟨K, hK⟩ := nativeReconstructedCoefficient_truncated hB hC hD F r x y
  have hR := (C.field u).hasFiniteSupport_intertwining_jacobi_rhs (D.field u)
    Y x y m n r ⟨K, fun i hi ↦ hK i hi k⟩
  have he : (∑ᶠ i, R i) - (∑ᶠ i, L i) = stateLogJacobiCoeff hB hC F n m u r k x y := by
    rw [← finsum_sub_distrib hR hL, ← nativeReconstructedJacobi_eq hB hC F hD u n m r k x y]
    apply finsum_congr
    intro i
    rw [nativeReconstructedJacobiTerm_apply]
    have hs : (-1 : ℂ) ^ i * (-1 : ℂ) ^ n = (-1 : ℂ) ^ (n + (i : ℤ)) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, mul_comm]
    simp only [Y, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_mul, Int.cast_pow, Int.cast_neg,
      Int.cast_one, Int.cast_negOnePow, TauCeti.Ring.choose_intCast, smul_sub, smul_smul]
    rw [mul_right_comm _ _ ((-1 : ℂ) ^ n), hs]
    abel
  rw [← he, sub_eq_zero, eq_comm]

variable [∀ c, FiniteDimensional ℂ (Weight D c)]

/-- The full logarithmic coefficient presentation satisfies the actual Jacobi and translation laws. -/
theorem nativeReconstructedCoefficientLaws (hD : WeightCosetsLowerTruncated D)
    (hF : P1LogBlockLaws hB hC F) :
    CoefficientLaws B C D (nativeReconstructedFiniteCoefficients hB hC F) := by
  constructor
  · simpa only [nativeReconstructedFiniteCoefficients_apply] using
      fun x y r ↦ nativeReconstructedCoefficient_truncated hB hC hD F r x y
  · intro u x y m n r k
    apply (nativeCoefficientJacobi_iff_residual hB hC F hD u n m r k x y).mpr
    rw [hF.jacobi n m u r k, LinearMap.zero_apply, LinearMap.zero_apply]
  · simpa only [nativeReconstructedFiniteCoefficients_apply] using
      fun x y r k ↦ nativeReconstructedCoefficient_derivative hB hC hD F hF r k x y

/-- The native polynomial-valued field has all of the full logarithmic intertwiner laws. -/
theorem nativeReconstructedFieldLaws (hD : WeightCosetsLowerTruncated D)
    (hF : P1LogBlockLaws hB hC F) : FieldLaws B C D (nativeReconstructedField hB hC F) := by
  apply (fieldLaws_iff_coefficientLaws B C D _).mpr
  rw [coefficientEquiv_nativeReconstructedField]
  exact nativeReconstructedCoefficientLaws hB hC F hD hF

end TauCeti.VertexOperator.WeightCompletion

/- Generalized weights and local log-degree bounds, following HLZ II Proposition 3.20
and the maintained Popov–Rastelli Lean_VOA LogTensorStructure (Apache-2.0). -/

public section

noncomputable section

namespace TauCeti.VertexOperator.LogCoefficientBridge

variable {M N P : Type*} [AddCommGroup M] [Module ℂ M]
  [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

private theorem shifted_power_vanish
    (Z : ℕ → M →ₗ[ℂ] N →ₗ[ℂ] P) (S : Module.End ℂ M) (T : Module.End ℂ N)
    (U : Module.End ℂ P) (h : ∀ k x y, U (Z k x y) =
      Z k (S x) y + Z k x (T y) + ((k : ℂ) + 1) • Z (k + 1) x y) (R : ℕ) :
    ∀ (s p q k : ℕ) (x : M) (y : N),
      (∀ i < p, ∀ j < q, ∀ l : ℕ, R ≤ l → Z l ((S ^ i) x) ((T ^ j) y) = 0) →
      (S ^ p) x = 0 → (T ^ q) y = 0 → p + q + R ≤ s + k →
      (U ^ s) (Z k x y) = 0 := by
  intro s
  induction s with
  | zero =>
    intro p q k x y hR hp hq hle
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · rw [pow_zero, one_apply_eq_self] at hp
      simp [hp]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [pow_zero, one_apply_eq_self] at hq
      simp [hq]
    simpa using hR 0 hp0 0 hq0 k (by omega)
  | succ s ih =>
    intro p q k x y hR hp hq hle
    cases p with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hp
      simp [hp]
    | succ p =>
      cases q with
      | zero =>
        rw [pow_zero, one_apply_eq_self] at hq
        simp [hq]
      | succ q =>
        rw [pow_succ, mul_apply_eq_comp, h, map_add, map_add, map_smul]
        have hx : (U ^ s) (Z k (S x) y) = 0 := by
          refine ih p (q + 1) k _ y (fun i hi j hj l hl ↦ ?_) ?_ hq (by omega)
          · rw [← mul_apply_eq_comp, ← pow_succ]
            exact hR (i + 1) (by omega) j hj l hl
          · rwa [← mul_apply_eq_comp, ← pow_succ]
        have hy : (U ^ s) (Z k x (T y)) = 0 := by
          refine ih (p + 1) q k x _ (fun i hi j hj l hl ↦ ?_) hp ?_ (by omega)
          · rw [← mul_apply_eq_comp, ← pow_succ]
            exact hR i hi (j + 1) (by omega) l hl
          · rwa [← mul_apply_eq_comp, ← pow_succ]
        have hk : (U ^ s) (Z (k + 1) x y) = 0 :=
          ih (p + 1) (q + 1) (k + 1) x y hR hp hq (by omega)
        rw [hx, hy, hk, smul_zero, add_zero, add_zero]

private theorem log_vanish_aux
    (Z : ℕ → M →ₗ[ℂ] N →ₗ[ℂ] P) (S : Module.End ℂ M) (T : Module.End ℂ N)
    (U : Module.End ℂ P) (h : ∀ k x y, U (Z k x y) =
      Z k (S x) y + Z k x (T y) + ((k : ℂ) + 1) • Z (k + 1) x y)
    (r : ℕ) (hzero : ∀ p q x y, (S ^ p) x = 0 → (T ^ q) y = 0 →
      (U ^ r) (Z 0 x y) = 0) :
    ∀ (k t p q : ℕ) (x : M) (y : N),
      (S ^ p) x = 0 → (T ^ q) y = 0 → r + p + q ≤ t + k + 2 →
      (U ^ t) (Z k x y) = 0 := by
  intro k
  induction k with
  | zero =>
    intro t p q x y hp hq hle
    rcases Nat.eq_zero_or_pos p with rfl | hp0
    · rw [pow_zero, one_apply_eq_self] at hp
      simp [hp]
    rcases Nat.eq_zero_or_pos q with rfl | hq0
    · rw [pow_zero, one_apply_eq_self] at hq
      simp [hq]
    rw [show t = (t - r) + r by omega, pow_add, mul_apply_eq_comp, hzero p q x y hp hq, map_zero]
  | succ k ih =>
    intro t p q x y hp hq hle
    cases p with
    | zero =>
      rw [pow_zero, one_apply_eq_self] at hp
      simp [hp]
    | succ p =>
      cases q with
      | zero =>
        rw [pow_zero, one_apply_eq_self] at hq
        simp [hq]
      | succ q =>
        have hstep : ((k : ℂ) + 1) • Z (k + 1) x y =
            U (Z k x y) - Z k (S x) y - Z k x (T y) := by
          rw [h]
          abel
        have e0 : (U ^ t) (U (Z k x y)) = 0 := by
          rw [← mul_apply_eq_comp, ← pow_succ]
          exact ih (t + 1) (p + 1) (q + 1) x y hp hq (by omega)
        have e1 : (U ^ t) (Z k (S x) y) = 0 :=
          ih t p (q + 1) _ y (by rwa [← mul_apply_eq_comp, ← pow_succ]) hq (by omega)
        have e2 : (U ^ t) (Z k x (T y)) = 0 :=
          ih t (p + 1) q x _ hp (by rwa [← mul_apply_eq_comp, ← pow_succ]) (by omega)
        have hnonzero : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        have hz : ((k : ℂ) + 1) • (U ^ t) (Z (k + 1) x y) = 0 := by
          rw [← map_smul, hstep, map_sub, map_sub, e0, e1, e2, sub_zero, sub_zero]
        exact (smul_eq_zero.mp hz).resolve_left hnonzero

/-- The endomorphism after subtracting the scalar weight. -/
def shifted {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Module.End ℂ E) (α : ℂ) : Module.End ℂ E := S - α • 1

/-- Subtracting the weight sends the weight eigenspace to zero. -/
theorem shifted_apply_eq_zero_iff {E : Type*} [AddCommGroup E] [Module ℂ E]
    (S : Module.End ℂ E) (a : ℂ) (x : E) :
    shifted S a x = 0 ↔ S x = a • x := by
  simp [shifted, LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_zero]

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}

private abbrev coefficient (Y : Fields M N P) (n : ℂ) (k : ℕ) :=
  (coefficientEquiv Y).val n k

variable (Y : Fields M N P)
  (htr : ∀ x y n, ∃ d : ℕ, ∀ i : ℕ, d ≤ i → Y x y (n + i) = 0)
  (hJ : ∀ x y n, (∑ᶠ i, iterateTerm (B.field A.conformalVector) Y x y 1 0 n i) =
    (∑ᶠ i, composeTerm (C.field A.conformalVector) (D.field A.conformalVector) Y x y 1 0 n i))
  (hd : ∀ x y n, Y (B.L (-1) x) y n = derivativeAt Y x y n)

include htr hJ hd

private theorem shifted_recurrence (a b n : ℂ) (k : ℕ) (x : M) (y : N) :
    shifted (D.L 0) (a + b - n - 1) (coefficient Y n k x y) =
      coefficient Y n k (shifted (B.L 0) a x) y +
      coefficient Y n k x (shifted (C.L 0) b y) +
      ((k : ℂ) + 1) • coefficient Y n (k + 1) x y := by
  have h := L_zero_logCoefficient Y x y n k (htr x y n) (hJ x y n) hd
  simp only [shifted, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self,
    map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, coefficient,
    coefficientEquiv_apply]
  rw [h]
  module

/-- Every log coefficient has its genuine maximal generalized output weight. -/
theorem coefficient_mem_maxGenEigenspace {a b : ℂ} {x : M} {y : N}
    (hx : x ∈ (B.L 0).maxGenEigenspace a) (hy : y ∈ (C.L 0).maxGenEigenspace b)
    (n : ℂ) (k : ℕ) : Y x y n k ∈ (D.L 0).maxGenEigenspace (a + b - n - 1) := by
  classical
  obtain ⟨p, hp⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hx
  obtain ⟨q, hq⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hy
  let S := shifted (B.L 0) a
  let T := shifted (C.L 0) b
  have hK : ∀ ij : ℕ × ℕ, ∃ K : ℕ, ∀ l : ℕ, K ≤ l →
      coefficient Y n l ((S ^ ij.1) x) ((T ^ ij.2) y) = 0 := by
    intro ij
    let f := Y ((S ^ ij.1) x) ((T ^ ij.2) y) n
    exact ⟨f.support.sup id + 1, fun l hl ↦ by
      simp only [coefficient, coefficientEquiv_apply]
      apply Finsupp.notMem_support_iff.mp
      intro hm
      have hh : l ≤ f.support.sup id := Finset.le_sup (f := id) hm
      omega⟩
  choose K hK using hK
  let R := (Finset.range p ×ˢ Finset.range q).sup K
  have hR : ∀ i < p, ∀ j < q, ∀ l : ℕ, R ≤ l →
      coefficient Y n l ((S ^ i) x) ((T ^ j) y) = 0 := by
    intro i hi j hj l hl
    have hh : K (i, j) ≤ R :=
      Finset.le_sup (f := K) (Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr hi, Finset.mem_range.mpr hj⟩)
    exact hK (i, j) l (hh.trans hl)
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨p + q + R, ?_⟩
  simpa only [coefficient, coefficientEquiv_apply, shifted] using
    (shifted_power_vanish (coefficient Y n) S T
      (shifted (D.L 0) (a + b - n - 1)) (shifted_recurrence Y htr hJ hd a b n) R
      (p + q + R) p q k x y hR hp hq (by omega))

/-- A bound using the shifted nilpotence exponents on the two inputs and the actual output block. -/
theorem coefficient_eq_zero_of_local_depth {a b n : ℂ} {x : M} {y : N}
    {p q r k : ℕ} (hp : (shifted (B.L 0) a ^ p) x = 0)
    (hq : (shifted (C.L 0) b ^ q) y = 0)
    (hr : ∀ z ∈ (D.L 0).maxGenEigenspace (a + b - n - 1),
      (shifted (D.L 0) (a + b - n - 1) ^ r) z = 0) (hbound : p + q + r ≤ k + 2) :
    Y x y n k = 0 := by
  have h := log_vanish_aux (coefficient Y n) (shifted (B.L 0) a) (shifted (C.L 0) b)
    (shifted (D.L 0) (a + b - n - 1)) (shifted_recurrence Y htr hJ hd a b n) r
    (by
      intro p q x y hp hq
      have hm := coefficient_mem_maxGenEigenspace Y htr hJ hd
        ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨p, hp⟩)
        ((Module.End.mem_maxGenEigenspace _ _ _).mpr ⟨q, hq⟩) n 0
      exact hr _ (by simpa only [coefficient, coefficientEquiv_apply] using hm))
    k 0 p q x y hp hq (by omega)
  simpa [coefficient] using h

omit htr hJ hd in
private theorem exists_shifted_depth (S : Module.End ℂ P) (μ : ℂ)
    [FiniteDimensional ℂ (S.maxGenEigenspace μ)] :
    ∃ r : ℕ, ∀ z ∈ S.maxGenEigenspace μ, (shifted S μ ^ r) z = 0 := by
  let E := S.maxGenEigenspace μ
  have hE : Set.MapsTo S (E : Set P) E :=
    Module.End.mapsTo_maxGenEigenspace_of_comm (Commute.refl S) μ
  let T := S.restrict hE
  have hn : IsNilpotent (T - μ • 1) :=
    Module.End.isNilpotent_iff_of_finite.2 fun v ↦ Module.End.mem_genEigenspace_top.1
      ((S.genEigenspace_restrict E ⊤ μ hE).ge v.property)
  obtain ⟨r, hr⟩ := hn
  have hstep (v : E) : (↑((T - μ • 1) v) : P) = shifted S μ (v : P) := by
    simp [T, shifted, LinearMap.sub_apply, LinearMap.smul_apply]
    rfl
  have hpower (s : ℕ) (v : E) :
      (↑(((T - μ • 1) ^ s) v) : P) = (shifted S μ ^ s) (v : P) := by
    induction s with
    | zero => simp
    | succ s ih => rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, hstep, ih]
  refine ⟨r, fun z hz ↦ ?_⟩
  change (shifted S μ ^ r) (↑(⟨z, hz⟩ : E) : P) = 0
  rw [← hpower, hr]
  rfl

/-- Finite dimensionality of a single target weight block supplies a uniform log-degree bound. -/
theorem exists_local_output_depth (a b n : ℂ)
    [FiniteDimensional ℂ ((D.L 0).maxGenEigenspace (a + b - n - 1))] :
    ∃ r : ℕ, ∀ (p q k : ℕ) (x : M) (y : N),
      (shifted (B.L 0) a ^ p) x = 0 → (shifted (C.L 0) b ^ q) y = 0 →
      p + q + r ≤ k + 2 → Y x y n k = 0 := by
  obtain ⟨r, hr⟩ := exists_shifted_depth (D.L 0) (a + b - n - 1)
  exact ⟨r, fun _ _ _ _ _ hp hq hb ↦ coefficient_eq_zero_of_local_depth Y htr hJ hd hp hq hr hb⟩

/-- One cutoff works on the entire triple of finite-dimensional generalized weight spaces. -/
theorem exists_log_cutoff_for_weight_triple (a b n : ℂ)
    [FiniteDimensional ℂ ((B.L 0).maxGenEigenspace a)]
    [FiniteDimensional ℂ ((C.L 0).maxGenEigenspace b)]
    [FiniteDimensional ℂ ((D.L 0).maxGenEigenspace (a + b - n - 1))] :
    ∃ K : ℕ, ∀ x ∈ (B.L 0).maxGenEigenspace a, ∀ y ∈ (C.L 0).maxGenEigenspace b,
      ∀ k : ℕ, K ≤ k → Y x y n k = 0 := by
  obtain ⟨p, hp⟩ := exists_shifted_depth (B.L 0) a
  obtain ⟨q, hq⟩ := exists_shifted_depth (C.L 0) b
  obtain ⟨r, hr⟩ := exists_local_output_depth Y htr hJ hd a b n
  exact ⟨p + q + r - 2, fun x hx y hy k hk ↦ hr p q k x y (hp x hx) (hq y hy) (by omega)⟩

/-- For eigenvector inputs and a semisimple output block, all positive log modes vanish. -/
theorem coefficient_eq_zero_of_eigenvectors {a b n : ℂ} {x : M} {y : N} {k : ℕ}
    (hx : shifted (B.L 0) a x = 0) (hy : shifted (C.L 0) b y = 0)
    (hZ : ∀ z ∈ (D.L 0).maxGenEigenspace (a + b - n - 1),
      shifted (D.L 0) (a + b - n - 1) z = 0) (hk : 0 < k) :
    Y x y n k = 0 := by
  have hp : (shifted (B.L 0) a ^ 1) x = 0 := by simpa only [pow_one] using hx
  have hq : (shifted (C.L 0) b ^ 1) y = 0 := by simpa only [pow_one] using hy
  exact coefficient_eq_zero_of_local_depth Y htr hJ hd hp hq
    (r := 1) (by simpa only [pow_one] using hZ) (by omega)

end TauCeti.VertexOperator.LogCoefficientBridge

/- Restriction of native logarithmic fields to the actual generalized weight spaces.
The output weight and uniform local degree bounds are those of HLZ II Proposition 3.20. -/

public section

noncomputable section

open TauCeti.VertexOperator.LogCoefficientBridge

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  {Y : Fields M N P} (hY : FieldLaws B C D Y)

include hY in
private theorem restriction_output_weight (a b c : ℂ) (k : ℕ)
    (x : Weight B a) (y : Weight C b) : Y x y (a + b - c - 1) k ∈ Weight D c := by
  have hc : a + b - (a + b - c - 1) - 1 = c := by ring
  have h := coefficient_mem_maxGenEigenspace (B := B) (C := C) (D := D) Y hY.truncation
    (fun x y r ↦ hY.jacobi A.conformalVector x y 1 0 r) hY.derivative
    x.property y.property (a + b - c - 1) k
  rwa [hc] at h

/-- Restriction of one genuine coefficient has its prescribed output weight. -/
def nativeRestrictedCoefficient (a b c : ℂ) (k : ℕ) :
    Weight B a →ₗ[ℂ] Weight C b →ₗ[ℂ] Weight D c :=
  { toFun := fun x ↦ (((coefficientEquiv Y).val (a + b - c - 1) k x).comp
      (Weight C b).subtype).codRestrict _ fun y ↦
    by simpa only [LinearMap.comp_apply, Submodule.subtype_apply, coefficientEquiv_apply]
        using restriction_output_weight hY a b c k x y
    map_add' := by
      intro x x'
      ext y
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.add_apply,
        Submodule.coe_add, map_add]
    map_smul' := by
      intro s x
      ext y
      simp only [LinearMap.codRestrict_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        Submodule.coe_smul, map_smul, RingHom.id_apply] }

@[simp] theorem coe_nativeRestrictedCoefficient (a b c : ℂ) (k : ℕ)
    (x : Weight B a) (y : Weight C b) :
    (nativeRestrictedCoefficient hY a b c k x y : P) = Y x y (a + b - c - 1) k :=
  coefficientEquiv_apply Y _ _ _ _

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)]

private theorem nativeRestrictedCoefficient_eventually_zero (a b c : ℂ) :
    ∃ K : ℕ, ∀ k, K ≤ k → nativeRestrictedCoefficient hY a b c k = 0 := by
  have hc : a + b - (a + b - c - 1) - 1 = c := by ring
  let : FiniteDimensional ℂ ((D.L 0).maxGenEigenspace (a + b - (a + b - c - 1) - 1)) := by
    rw [hc]
    exact inferInstanceAs (FiniteDimensional ℂ (Weight D c))
  obtain ⟨K, hK⟩ := exists_log_cutoff_for_weight_triple (B := B) (C := C) (D := D) Y hY.truncation
    (fun x y r ↦ hY.jacobi A.conformalVector x y 1 0 r) hY.derivative a b (a + b - c - 1)
  refine ⟨K, fun k hk ↦ ?_⟩
  ext x y
  simpa only [coe_nativeRestrictedCoefficient, LinearMap.zero_apply, Submodule.coe_zero] using
    hK _ x.property _ y.property _ hk

/-- A complete logarithmic field restricts to a finite polynomial on each weight triple. -/
def nativeRestrictedBlocks : Blocks B C D := fun a b c ↦
  let hK := nativeRestrictedCoefficient_eventually_zero hY a b c
  Finsupp.onFinset (Finset.range hK.choose) (nativeRestrictedCoefficient hY a b c)
    (fun k hk ↦ Finset.mem_range.mpr (lt_of_not_ge fun h ↦ hk (hK.choose_spec k h)))

/-- No information is lost from the selected mode and log degree. -/
theorem coe_nativeRestrictedBlocks (a b c : ℂ) (k : ℕ) (x : Weight B a) (y : Weight C b) :
    (nativeRestrictedBlocks hY a b c k x y : P) = Y x y (a + b - c - 1) k := by
  rw [nativeRestrictedBlocks, Finsupp.onFinset_apply]
  exact coe_nativeRestrictedCoefficient hY a b c k x y

end TauCeti.VertexOperator.WeightCompletion

/- Recovery of the original polynomial-valued field from all actual weight triples. -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.VertexOperator.LogCoefficientBridge

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P} [DecidableEq ℂ]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)]
  (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

/-- Reconstruction and restriction are inverse on genuine fields and all original inputs. -/
theorem nativeReconstructedField_restrict {Y : Fields M N P} (hY : FieldLaws B C D Y) :
    nativeReconstructedField hB hC (nativeRestrictedBlocks hY) = Y := by
  refine Submodule.hom_ext_of_iSup_eq_top hB.submodule_iSup_eq_top fun a x hx ↦ ?_
  refine Submodule.hom_ext_of_iSup_eq_top hC.submodule_iSup_eq_top fun b y hy ↦ ?_
  funext r
  apply Finsupp.ext
  intro k
  let X : Weight B a := ⟨x, hx⟩
  let Y' : Weight C b := ⟨y, hy⟩
  change nativeReconstructedField hB hC (nativeRestrictedBlocks hY) (X : M) (Y' : N) r k =
    Y (X : M) (Y' : N) r k
  rw [nativeReconstructedField_apply, nativeReconstructedCoefficient_weight,
    coe_nativeRestrictedBlocks]
  have hr : a + b - (a + b - r - 1) - 1 = r := by ring
  rw [hr]

/-- Restriction recovers the original coefficients at every weight triple and degree. -/
theorem nativeRestrictedBlocks_reconstruct (F : Blocks B C D)
    (hY : FieldLaws B C D (nativeReconstructedField hB hC F)) :
    nativeRestrictedBlocks hY = F := by
  funext a b c
  apply Finsupp.ext
  intro k
  ext x y
  rw [coe_nativeRestrictedBlocks, nativeReconstructedField_apply,
    nativeReconstructedCoefficient_weight]
  have hc : a + b - (a + b - c - 1) - 1 = c := by ring
  rw [hc]

end TauCeti.VertexOperator.WeightCompletion

/- The reversible correspondence between full native logarithmic fields and recurrent blocks. -/

public section

noncomputable section

open scoped DirectSum
open TauCeti.VertexOperator.LogCoefficientBridge
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]
  [∀ c, FiniteDimensional ℂ (Weight D c)]

/-- The conformal bracket for the native field gives the full logarithmic recurrence. -/
theorem nativeRestrictedBlocks_recurrence {Y : Fields M N P} (hY : FieldLaws B C D Y) :
    HasWeightRecurrence (nativeRestrictedBlocks hY) := by
  intro a b c k
  ext x y
  let r := a + b - c - 1
  have hr : r + 1 = a + b - c := by dsimp [r]; ring
  have h := L_zero_logCoefficient Y (x : M) (y : N) r k
    (hY.truncation x y r) (hY.jacobi A.conformalVector x y 1 0 r) hY.derivative
  simp only [LinearMap.smul_apply, Submodule.coe_smul, weightDefect, bilinearDefect_apply,
    Submodule.coe_sub, coe_nilpotentPart_apply, coe_nativeRestrictedBlocks]
  change ((k : ℂ) + 1) • Y x y r (k + 1) =
    D.L 0 (Y x y r k) - c • Y x y r k -
      Y (B.L 0 x - a • (x : M)) y r k - Y x (C.L 0 y - b • (y : N)) r k
  rw [h, hr]
  let Ck := (coefficientEquiv Y).val r k
  have hleft : Y (B.L 0 x - a • (x : M)) y r k =
      Y (B.L 0 x) y r k - a • Y x y r k := by
    simpa only [Ck, coefficientEquiv_apply] using
      (show Ck (B.L 0 x - a • (x : M)) y = Ck (B.L 0 x) y - a • Ck x y by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply])
  have hright : Y x (C.L 0 y - b • (y : N)) r k =
      Y x (C.L 0 y) r k - b • Y x y r k := by
    simpa only [Ck, coefficientEquiv_apply] using
      (show Ck x (C.L 0 y - b • (y : N)) = Ck x (C.L 0 y) - b • Ck x y by
        simp only [map_sub, map_smul])
  rw [hleft, hright]
  module

variable [DecidableEq ℂ] (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))

/-- Restriction of the actual Jacobi identity gives every logarithmic block equation. -/
theorem nativeRestrictedBlockLaws (hD : WeightCosetsLowerTruncated D)
    {Y : Fields M N P} (hY : FieldLaws B C D Y) : P1LogBlockLaws hB hC (nativeRestrictedBlocks hY) := by
  refine ⟨nativeRestrictedBlocks_recurrence hY, fun n m u r k ↦ ?_⟩
  ext x y
  change stateLogJacobiCoeff hB hC (nativeRestrictedBlocks hY) n m u r k x y = 0
  apply (nativeCoefficientJacobi_iff_residual hB hC _ hD u n m r k x y).mp
  have hc := (fieldLaws_iff_coefficientLaws B C D Y).mp hY
  rw [← nativeReconstructedField_restrict hB hC hY,
    coefficientEquiv_nativeReconstructedField] at hc
  exact hc.jacobi u x y m n r k

/-- The actual field and the weight-block presentation carry equivalent full laws. -/
def logBlockNativeFieldEquiv (hD : WeightCosetsLowerTruncated D) :
    {F : Blocks B C D // P1LogBlockLaws hB hC F} ≃
      {Y : Fields M N P // FieldLaws B C D Y} where
  toFun F := ⟨nativeReconstructedField hB hC F.val,
    nativeReconstructedFieldLaws hB hC F.val hD F.property⟩
  invFun Y := ⟨nativeRestrictedBlocks Y.property, nativeRestrictedBlockLaws hB hC hD Y.property⟩
  left_inv F := Subtype.ext (nativeRestrictedBlocks_reconstruct hB hC F.val _)
  right_inv Y := Subtype.ext (nativeReconstructedField_restrict hB hC Y.property)

/-- At every chosen logarithm, the genuine logarithmic field and full point map are equivalent. -/
def nativeFieldCompletedPointEquiv (hD : WeightCosetsLowerTruncated D) {l z : ℂ}
    (hz : Complex.exp l = z) :
    {Y : Fields M N P // FieldLaws B C D Y} ≃
      {I : M →ₗ[ℂ] N →ₗ[ℂ] Completion D // CompletedPointJacobi (B := B) (C := C) z I} :=
  (logBlockNativeFieldEquiv hB hC hD).symm.trans (completedPointEquiv hB hC hD hz)

end TauCeti.VertexOperator.WeightCompletion

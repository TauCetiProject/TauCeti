/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

import Mathlib.Algebra.Field.NegOnePow
public import TauCeti.Algebra.Vertex.Comparison.Jacobi
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.PairedCompatibility
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.Stability
public import TauCeti.Algebra.Vertex.Comparison.P1LogarithmicReconstruction.Twist

/-!
# P(1) compatible logarithmic reconstruction: CompatibleCarrier

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

@[expose] public section

noncomputable section

open Finset
open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}

/-- The central term vanishes in the commutator of the two translation modes. -/
theorem lowering_translation_commutator {p : ℤ} {u : V} (hu : u ∈ A.grading p) :
    A.L 1 (A.translation u) = A.translation (A.L 1 u) + (2 * (p : ℂ)) • u := by
  have h := congrArg (fun F : Module.End ℂ V ↦ F u) (A.lie_L 1 (-1))
  norm_num [Ring.lie_def, mul_apply_eq_comp, A.L_zero_apply hu] at h
  apply sub_eq_iff_eq_add'.mp
  simpa [two_mul, add_smul, two_smul] using h

/-- Move translation past any positive depth of the genuine L(1) tower. -/
theorem lowering_pow_translation {p : ℤ} {u : V} (hu : u ∈ A.grading p) (j : ℕ) :
    (A.L 1 ^ (j + 1)) (A.translation u) =
      A.translation ((A.L 1 ^ (j + 1)) u) +
        ((j + 1 : ℂ) * (2 * (p : ℂ) - j)) • ((A.L 1 ^ j) u) := by
  induction j generalizing p u with
  | zero => simpa using lowering_translation_commutator hu
  | succ j ih =>
    rw [pow_succ, mul_apply_eq_comp,
      lowering_translation_commutator hu, map_add, map_smul, ih (lowering_mem_grading hu)]
    simp only [← mul_apply_eq_comp, ← pow_succ, Int.cast_sub, Int.cast_one, Nat.cast_succ]
    rw [add_assoc, ← add_smul]
    congr 1
    ring

variable (B : A.WeakModule M) (C : A.WeakModule N)

private theorem sum_succ_add_head {X : Type*} [AddCommMonoid X] (g : ℕ → X) (K : ℕ)
    (hK : g K = 0) : (∑ j ∈ range K, g (j + 1)) + g 0 = ∑ j ∈ range K, g j := by
  rw [← Finset.sum_range_succ', Finset.sum_range_succ, hK, add_zero]

private theorem translation_coeff_combined {X : Type*} [AddCommGroup X] [Module ℂ X]
    (p n : ℤ) (j : ℕ) (c : ℂ) (x : X) :
    (c * (-(2 * p - n - (j : ℤ)) : ℤ)) • x +
      (c * (2 * (p : ℂ) - j)) • x = ((n : ℂ) * c) • x := by
  simp only [← add_smul, Int.cast_neg, Int.cast_sub, Int.cast_mul, Int.cast_ofNat,
    Int.cast_natCast]
  congr 1
  ring

/-- The homogeneous opposite modes satisfy the translation derivative coefficient,
on the full algebraic tensor dual and at all signed indices. -/
theorem oppositeModeAt_translation {p : ℤ} {u : V} (hu : u ∈ A.grading p) (n : ℤ) :
    oppositeModeAt B C (p + 1) (A.translation u) n =
      (-n : ℤ) • oppositeModeAt B C p u (n - 1) := by
  let K := (p - A.grading_bounded_below.choose + 1).toNat
  let F (j : ℕ) := coproductDual B C ((A.L 1 ^ j) u) (2 * p - n - 1 - j)
  let c (j : ℕ) := (j.factorial : ℂ)⁻¹
  let g (j : ℕ) := (c j * (-(2 * p - n - (j : ℤ)) : ℤ)) • F j
  let h (j : ℕ) := (c j * (2 * (p : ℂ) - j)) • F j
  have hT (j : ℕ) (hj : K + 1 ≤ j) : (A.L 1 ^ j) (A.translation u) = 0 := by
    apply lowering_pow_zero_at_bound (A.translation_apply_mem_grading hu)
    dsimp [K] at hj
    omega
  have hhead : c 0 • coproductDual B C ((A.L 1 ^ 0) (A.translation u))
      (2 * (p + 1) - n - 2 - (0 : ℕ)) = g 0 := by
    simp [c, g, F, coproductDual_translation, ← Int.cast_smul_eq_zsmul ℂ,
      show 2 * (p + 1) - n - 2 = 2 * p - n by ring]
  have htail (j : ℕ) :
      c (j + 1) • coproductDual B C ((A.L 1 ^ (j + 1)) (A.translation u))
        (2 * (p + 1) - n - 2 - (↑(j + 1) : ℤ)) = g (j + 1) + h j := by
    have hfac : c (j + 1) * (j + 1 : ℂ) = c j := by
      simp only [c, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
      have hj : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero j)
      field_simp
    rw [lowering_pow_translation hu j, coproductDual_add_state, coproductDual_smul_state,
      coproductDual_translation, smul_add, ← Int.cast_smul_eq_zsmul ℂ, smul_smul,
      smul_smul, ← mul_assoc, hfac]
    congr 1
    · simp only [g, F]
      rw [show 2 * (p + 1) - n - 2 - (↑(j + 1) : ℤ) = 2 * p - n - ↑(j + 1) by ring,
        show 2 * p - n - ↑(j + 1) - 1 = 2 * p - n - 1 - ↑(j + 1) by ring]
    · simp only [h, F]
      rw [show 2 * (p + 1) - n - 2 - (↑(j + 1) : ℤ) = 2 * p - n - 1 - j by push_cast; ring]
  rw [oppositeModeAt_eq_sum B C (p + 1) (A.translation u) n (K + 1) hT,
    oppositeModeAt_eq_sum B C p u (n - 1) K (fun j hj ↦ lowering_pow_zero_at_bound hu j hj)]
  change (-1 : ℂ) ^ (p + 1) • (∑ j ∈ range (K + 1), c j • coproductDual B C
    ((A.L 1 ^ j) (A.translation u)) (2 * (p + 1) - n - 2 - j)) = _
  rw [Finset.sum_range_succ', hhead, Finset.sum_congr rfl (fun j _ ↦ htail j),
    Finset.sum_add_distrib]
  rw [add_right_comm,
    sum_succ_add_head g K (by simp [g, F, lowering_pow_zero_at_bound hu K le_rfl]),
    ← Finset.sum_add_distrib]
  rw [Finset.sum_congr rfl (fun j _ ↦ translation_coeff_combined p n j (c j) (F j))]
  simp only [show ∀ j : ℕ, 2 * p - (n - 1) - 2 - j = 2 * p - n - 1 - j by
    intro j; ring]
  change (-1 : ℂ) ^ (p + 1) • (∑ j ∈ range K, ((n : ℂ) * c j) • F j) =
    (-n : ℤ) • ((-1 : ℂ) ^ p • ∑ j ∈ range K, c j • F j)
  simp only [mul_smul, ← Finset.smul_sum]
  rw [← Int.cast_smul_eq_zsmul ℂ, Int.cast_neg, smul_smul, smul_smul,
    zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]
  congr 1
  ring

/-- Translation covariance extends by the actual grading to every state. -/
theorem oppositeModes_translation (u : V) (n : ℤ) :
    oppositeModes B C n (A.translation u) = (-n : ℤ) • oppositeModes B C (n - 1) u := by
  have hu : u ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
  induction hu using Submodule.iSup_induction' with
  | zero => simp
  | add u v _ _ hu hv => simp only [map_add, smul_add, hu, hv]
  | mem p u hu =>
    rw [oppositeModes_homogeneous B C n (A.translation_apply_mem_grading hu),
      oppositeModes_homogeneous B C (n - 1) hu]
    exact oppositeModeAt_translation B C hu n

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

open TauCeti.VertexCoefficientComparison

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N}
  {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
  (hs : OppositeStable B C S)
  (ht : ∀ f ∈ S, ∀ u : V, RhoTruncated B C u f)

include ht in
/-- The stable subspace inherits lower truncation from the raw action. -/
theorem oppositeTruncated_of_raw : OppositeTruncated B C S :=
  fun u f hf ↦ oppositeModes_truncated B C u f (ht f hf)

/-- The native coefficients of the restricted action satisfy full exponent Jacobi. -/
theorem restrictedFields_exponentJacobi
    (hc : ∀ f ∈ S, FullRhoCompatibility B C f) :
    HasExponentJacobi A.toFormalVertexAxioms
      (LinearMap.toVertexExponentCoefficients (restrictedFields hs (oppositeTruncated_of_raw ht))) := by
  apply (hasExponentJacobi_iff A.toFormalVertexAxioms _).mpr
  intro u v f l m n
  let P (i : ℤ) : S := localizationSigned l i •
    (restrictedMode hs u (l + m - i) (restrictedMode hs v (n + i) f) -
      (-1 : ℂ) ^ l • restrictedMode hs v (l + n - i) (restrictedMode hs u (m + i) f))
  let R (i : ℤ) : S := localizationChoose m i •
    restrictedMode hs (((A.field u)[[l + i]]) v) (m + n - i) f
  have hp (i : ℤ) : (P i : Module.Dual ℂ (M ⊗[ℂ] N)) =
      allStateOppositeProduct B C u v l m n f i := by
    simp only [P, allStateOppositeProduct, Submodule.coe_smul, Submodule.coe_sub, restrictedMode_coe]
  have hr (i : ℤ) : (R i : Module.Dual ℂ (M ⊗[ℂ] N)) =
      allStateOppositeIterate B C u v l m n f i := by
    simp only [R, allStateOppositeIterate, Submodule.coe_smul, restrictedMode_coe]
  have hpfin : P.HasFiniteSupport :=
    (allStateOppositeProduct_finite B C u v l m n f (ht f f.property)).subset fun i hi hz ↦
      hi (Subtype.ext (by rw [hp i, hz]; rfl))
  have hrfin : R.HasFiniteSupport :=
    (allStateOppositeIterate_finite B C u v l m n f).subset fun i hi hz ↦
      hi (Subtype.ext (by rw [hr i, hz]; rfl))
  have heq : (∑ᶠ i : ℤ, P i) = ∑ᶠ i : ℤ, R i := by
    apply S.subtype_injective
    rw [map_finsum S.subtype hpfin, map_finsum S.subtype hrfin]
    change (∑ᶠ i : ℤ, (P i : Module.Dual ℂ (M ⊗[ℂ] N))) =
      ∑ᶠ i : ℤ, (R i : Module.Dual ℂ (M ⊗[ℂ] N))
    rw [finsum_congr hp, finsum_congr hr]
    exact opposite_borcherds_all_states B C u v l m n f (hc f f.property) (ht f f.property)
  have hidx (k : ℤ) : -(-k - 1) - 1 = k := by omega
  simpa only [LinearMap.toVertexExponentCoefficients_apply, VertexOperator.coeff_eq_ncoeff,
    hidx, restrictedFields_ncoeff, P, R,
    localizationSigned, localizationChoose, Int.cast_negOnePow] using heq

/-- Any stable subspace of raw compatible truncated elements has the actual native module. -/
def restrictedWeakModule (hc : ∀ f ∈ S, FullRhoCompatibility B C f) : A.WeakModule S := by
  let Y := restrictedFields hs (oppositeTruncated_of_raw ht)
  let hR := Y.toVertexExponentCoefficients_isRegular
  exact toNativeWeakModule A.toFormalVertexAxioms Y.toVertexExponentCoefficients hR
    ((hasExponentVacuum_iff_toNativeFields_vacuum A.toFormalVertexAxioms _ hR).mpr (by
      rw [LinearMap.toNativeFields_toVertexExponentCoefficients]
      exact restrictedFields_vacuum hs (oppositeTruncated_of_raw ht)))
    (restrictedFields_exponentJacobi hs ht hc)

/-- The native module acts through the actual opposite modes under the inclusion. -/
theorem restrictedWeakModule_ncoeff_coe (hc : ∀ f ∈ S, FullRhoCompatibility B C f)
    (u : V) (n : ℤ) (f : S) :
    ((((restrictedWeakModule hs ht hc).field u)[[n]]) f : Module.Dual ℂ (M ⊗[ℂ] N)) =
      oppositeModes B C n u f := by
  rw [restrictedWeakModule, toNativeWeakModule_field, LinearMap.toNativeFields_toVertexExponentCoefficients]
  exact (congrArg (fun F : Module.End ℂ S ↦ (F f : Module.Dual ℂ (M ⊗[ℂ] N)))
    (restrictedFields_ncoeff hs (oppositeTruncated_of_raw ht) u n)).trans (restrictedMode_coe hs u n f)

end TauCeti.VertexOperator.P1

@[expose] public section

noncomputable section

open scoped TensorProduct VertexOperator

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- The full subspace defined by raw lower truncation and all integer coefficient
compatibility equalities on the algebraic tensor dual. -/
def compatibleCarrier : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N)) where
  carrier := {f | f ∈ rawTruncatedSubmodule B C ∧ FullRhoCompatibility B C f}
  zero_mem' := by
    refine ⟨Submodule.zero_mem _, fun u m l x y ↦ ?_⟩
    simp [outsideTerm, leftTerm, rightTerm]
  add_mem' {f g} hf hg := by
    refine ⟨Submodule.add_mem _ hf.1 hg.1, fun u m l x y ↦ ?_⟩
    simp only [outsideTerm, leftTerm, rightTerm, map_add, LinearMap.add_apply, mul_add]
    change (∑ᶠ j, (outsideTerm B C u m l f x y j + outsideTerm B C u m l g x y j)) =
      (∑ᶠ j, (leftTerm B u m l f x y j + leftTerm B u m l g x y j)) +
      (∑ᶠ j, (rightTerm C u m l f x y j + rightTerm C u m l g x y j))
    rw [finsum_add_distrib (outsideTerm_support B C _ _ _ _ (hf.1 u) _ _)
        (outsideTerm_support B C _ _ _ _ (hg.1 u) _ _),
      finsum_add_distrib (leftTerm_support B _ _ _ _ _ _) (leftTerm_support B _ _ _ _ _ _),
      finsum_add_distrib (rightTerm_support C _ _ _ _ _ _) (rightTerm_support C _ _ _ _ _ _),
      hf.2 u m l x y, hg.2 u m l x y]
    abel
  smul_mem' a f hf := by
    refine ⟨Submodule.smul_mem _ a hf.1, fun u m l x y ↦ ?_⟩
    have ho (j : ℕ) : outsideTerm B C u m l (a • f) x y j =
        a * outsideTerm B C u m l f x y j := by
      simp only [outsideTerm, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hl (j : ℕ) : leftTerm B u m l (a • f) x y j = a * leftTerm B u m l f x y j := by
      simp only [leftTerm, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hr (j : ℕ) : rightTerm C u m l (a • f) x y j = a * rightTerm C u m l f x y j := by
      simp only [rightTerm, LinearMap.smul_apply, smul_eq_mul]
      ring
    rw [finsum_congr ho, finsum_congr hl, finsum_congr hr, ← mul_finsum, ← mul_finsum, ← mul_finsum,
      hf.2 u m l x y, mul_add]

theorem mem_compatibleCarrier_iff (f : Module.Dual ℂ (M ⊗[ℂ] N)) :
    f ∈ compatibleCarrier B C ↔ (∀ u : V, RhoTruncated B C u f) ∧ FullRhoCompatibility B C f :=
  Iff.rfl

/-- Every actual raw mode preserves the full compatible carrier. -/
theorem compatibleCarrier_raw_stable (u : V) (n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (hf : f ∈ compatibleCarrier B C) :
    coproductDual B C u n f ∈ compatibleCarrier B C := by
  obtain ⟨ht, hc⟩ := (mem_compatibleCarrier_iff B C f).mp hf
  exact ⟨coproductDual_preserves_raw_truncation B C u n f hc ht,
    raw_mode_preserves_compatibility B C u n f hc ht⟩

/-- The genuinely bounded homogeneous tower and the internal direct sum give
stability under the actual opposite-coordinate modes for all states. -/
theorem compatibleCarrier_opposite_stable : OppositeStable B C (compatibleCarrier B C) := by
  intro u n f hf
  have hu : u ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
  induction hu using Submodule.iSup_induction' with
  | zero => simp
  | add a b _ _ ha hb =>
    rw [map_add, LinearMap.add_apply]
    exact (compatibleCarrier B C).add_mem ha hb
  | mem p u hu =>
    rw [oppositeModes_homogeneous B C n hu, oppositeModeAt_bounded B C p hu,
      LinearMap.smul_apply, LinearMap.sum_apply]
    apply Submodule.smul_mem
    apply Submodule.sum_mem
    intro j _
    rw [LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (compatibleCarrier_raw_stable B C _ _ f hf)

/-- The full raw coefficient-compatible and truncated subspace is a native weak module. -/
def compatibleCarrierWeakModule : A.WeakModule (compatibleCarrier B C) :=
  restrictedWeakModule (compatibleCarrier_opposite_stable B C)
    (fun f hf ↦ ((mem_compatibleCarrier_iff B C f).mp hf).1)
    (fun f hf ↦ ((mem_compatibleCarrier_iff B C f).mp hf).2)

/-- The inclusion of the native weak module realizes the actual opposite-coordinate modes. -/
theorem compatibleCarrierWeakModule_ncoeff_coe (u : V) (n : ℤ) (f : compatibleCarrier B C) :
    ((((compatibleCarrierWeakModule B C).field u)[[n]]) f : Module.Dual ℂ (M ⊗[ℂ] N)) =
      oppositeModes B C n u f :=
  restrictedWeakModule_ncoeff_coe (compatibleCarrier_opposite_stable B C)
    (fun g hg ↦ ((mem_compatibleCarrier_iff B C g).mp hg).1)
    (fun g hg ↦ ((mem_compatibleCarrier_iff B C g).mp hg).2) u n f

end TauCeti.VertexOperator.P1

/- Raw truncation and compatibility on the complete paired carriers. -/

public section

noncomputable section

open scoped DirectSum TensorProduct VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [DecidableEq ℂ]

/-- Raw truncation holds on every supported dual vector and every native state. -/
theorem paired_rawTruncated (hD : WeightCosetsLowerTruncated D)
    (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J) (f : RestrictedDual D) :
    ∀ u : V, RhoTruncated B C u (J f) := by
  change J f ∈ rawTruncatedSubmodule B C
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | of c f =>
    rw [← DirectSum.lof_eq_of ℂ]
    intro u
    have hu : u ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
    induction hu using Submodule.iSup_induction' with
    | zero => exact ⟨0, fun p _ ↦ by rw [coproductDual_zero_state, LinearMap.zero_apply]⟩
    | mem d u hu => exact paired_rawTruncated_lof hD J hJ hu c f
    | add u v _ _ hu hv =>
      obtain ⟨P, hP⟩ := hu
      obtain ⟨Q, hQ⟩ := hv
      exact ⟨min P Q, fun p hp ↦ by
        rw [coproductDual_add_state, LinearMap.add_apply, hP p (hp.trans (min_le_left _ _)),
          hQ p (hp.trans (min_le_right _ _)), add_zero]⟩

variable [∀ c, FiniteDimensional ℂ (Weight D c)]

/-- The target's coset bound gives the grading restriction on every paired map. -/
theorem pairedGradingRestricted_of_weightCosets (hD : WeightCosetsLowerTruncated D)
    (J : PairedMap (M := M) (N := N) D) : PairedGradingRestricted J := by
  apply (pairedGradingRestricted_iff J).mpr
  intro x y g
  obtain ⟨K, hK⟩ := hD g
  refine ⟨K, fun i hi ↦ Subtype.ext ?_⟩
  let z : P := fromTensorDual D J (x ⊗ₜ[ℂ] y) (g - (i : ℂ))
  have hz : z ∈ Weight D (g - (i : ℂ)) :=
    (fromTensorDual D J (x ⊗ₜ[ℂ] y) (g - (i : ℂ))).property
  have hb : z ∈ (⊥ : Submodule ℂ P) :=
    (congrArg (fun S : Submodule ℂ P ↦ z ∈ S) (hK i hi)).mp hz
  rwa [Submodule.mem_bot] at hb

omit [DecidableEq ℂ] in
private theorem fullRhoCompatibility_of_homogeneous
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (ht : ∀ u, RhoTruncated B C u f)
    (h : ∀ (d : ℤ) (u : V), u ∈ A.grading d → ∀ (m n : ℤ) (x : M) (y : N),
      (∑ᶠ i, outsideTerm B C u m n f x y i) = (∑ᶠ i, leftTerm B u m n f x y i) +
        (∑ᶠ i, rightTerm C u m n f x y i)) :
    FullRhoCompatibility B C f := by
  intro u m n x y
  have hu : u ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
  induction hu using Submodule.iSup_induction' with
  | zero => simp [outsideTerm, leftTerm, rightTerm]
  | mem d u hu => exact h d u hu m n x y
  | add u v _ _ hu hv =>
    have ho (i : ℕ) : outsideTerm B C (u + v) m n f x y i =
        outsideTerm B C u m n f x y i + outsideTerm B C v m n f x y i := by
      simp [outsideTerm, coproductDual_add_state, LinearMap.add_apply, mul_add]
    have hi (i : ℕ) : leftTerm B (u + v) m n f x y i =
        leftTerm B u m n f x y i + leftTerm B v m n f x y i := by
      simp [leftTerm, map_add, TensorProduct.add_tmul, mul_add]
    have hr (i : ℕ) : rightTerm C (u + v) m n f x y i =
        rightTerm C u m n f x y i + rightTerm C v m n f x y i := by
      simp [rightTerm, map_add, TensorProduct.tmul_add, mul_add]
    rw [finsum_congr ho, finsum_congr hi, finsum_congr hr,
      finsum_add_distrib (outsideTerm_support B C u m n f (ht u) x y)
        (outsideTerm_support B C v m n f (ht v) x y),
      finsum_add_distrib (leftTerm_support B u m n f x y) (leftTerm_support B v m n f x y),
      finsum_add_distrib (rightTerm_support C u m n f x y) (rightTerm_support C v m n f x y),
      hu, hv]
    abel

variable [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

/-- The full corrected reverse map lands in the actual compatible weak-module carrier. -/
theorem paired_mem_compatibleCarrier_of_completedJacobi
    (hD : WeightCosetsLowerTruncated D)
    (J : PairedMap (M := M) (N := N) D)
    (hgrade : PairedGradingRestricted J)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (hjac : ∀ n m u c, stateJacobiCoeff hB hC (pairedLogBlocks J) n m 0 1 c
      (pairedLogBlocks_recurrence J) Complex.exp_zero
      (pairedLogBlocks_pointwise_truncated J hgrade) u = 0)
    (f : RestrictedDual D) : J f ∈ compatibleCarrier B C := by
  have hJ := pairedCoproductIntertwines_of_completedJacobi J hgrade hB hC (hjac 0)
  induction f using DirectSum.induction_on with
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add f g hf hg => rw [map_add]; exact Submodule.add_mem _ hf hg
  | of c f =>
    rw [← DirectSum.lof_eq_of ℂ, mem_compatibleCarrier_iff]
    let f₀ := DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f
    have ht := paired_rawTruncated hD J hJ f₀
    refine ⟨ht, fullRhoCompatibility_of_homogeneous (J f₀) ht ?_⟩
    intro d u hu m n x y
    have hz := hjac n m u c
    rw [stateJacobiCoeff_of_mem hB hC (pairedLogBlocks J) n m 0 1 c
      (pairedLogBlocks_recurrence J) Complex.exp_zero (pairedLogBlocks_pointwise_truncated J hgrade) hu] at hz
    exact paired_rawCoeff_of_completed hu J hJ hgrade hB hC m n c f x y (ht u) hz

/-- The complete unit-point coefficient family is equivalent to raw
intertwining into the genuinely compatible carrier. -/
theorem paired_completedJacobi_iff
    (hD : WeightCosetsLowerTruncated D)
    (J : PairedMap (M := M) (N := N) D)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C)) :
    (∀ n m u c, stateJacobiCoeff hB hC (pairedLogBlocks J) n m 0 1 c
      (pairedLogBlocks_recurrence J) Complex.exp_zero
      (pairedLogBlocks_pointwise_truncated J (pairedGradingRestricted_of_weightCosets hD J)) u = 0) ↔
    PairedCoproductIntertwines (B := B) (C := C) J ∧
      ∀ f, J f ∈ compatibleCarrier B C := by
  let hg := pairedGradingRestricted_of_weightCosets hD J
  constructor
  · intro h
    exact ⟨pairedCoproductIntertwines_of_completedJacobi J hg hB hC (h 0),
      paired_mem_compatibleCarrier_of_completedJacobi hD J hg hB hC h⟩
  · rintro ⟨hr, hc⟩ n m u c
    exact paired_completedJacobi J hr hg
      (fun f ↦ ((mem_compatibleCarrier_iff B C (J f)).mp (hc f)).1)
      (fun f ↦ ((mem_compatibleCarrier_iff B C (J f)).mp (hc f)).2)
      hB hC m n u c

end TauCeti.VertexOperator.WeightCompletion

/- Comparing the native opposite-coordinate action with the weighted raw transpose. -/

public section

noncomputable section

open scoped BigOperators DirectSum TensorProduct VertexOperator
open TauCeti.VertexOperator.P1

namespace TauCeti.VertexOperator.WeightCompletion

variable {V M N P : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  [AddCommGroup P] [Module ℂ P] {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  {B : A.WeakModule M} {C : A.WeakModule N} {D : A.WeakModule P}
  [DecidableEq ℂ]

/-- The defining mode formula of the actual contragredient field on a pure weight. -/
def HasOppositeTransposeModes (D : A.WeakModule P)
    (D' : A.WeakModule (RestrictedDual D)) : Prop :=
  ∀ (d : ℤ) (u : V) (hu : u ∈ A.grading d) (n : ℤ) (c : ℂ)
    (f : Module.Dual ℂ (Weight D c)) (K : ℕ),
    (∀ j : ℕ, K ≤ j → (A.L 1 ^ j) u = 0) →
      ((D'.field u)[[n]]) (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f) =
        (-1 : ℂ) ^ d • ∑ j ∈ Finset.range K, (j.factorial : ℂ)⁻¹ •
          transposeWeightMode (L_one_pow_mem hu j) (2 * d - n - 2 - j) c f

/-- Intertwining the actual opposite field on the whole restricted dual. -/
def PairedOppositeIntertwines (D' : A.WeakModule (RestrictedDual D))
    (J : PairedMap (M := M) (N := N) D) : Prop :=
  ∀ (u : V) (n : ℤ) (f : RestrictedDual D),
    oppositeModes B C n u (J f) = J (((D'.field u)[[n]]) f)

/-- A raw intertwiner commutes with each full native opposite mode on all states and inputs. -/
theorem pairedOppositeIntertwines_of_raw (D' : A.WeakModule (RestrictedDual D))
    (hD' : HasOppositeTransposeModes D D') (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedCoproductIntertwines (B := B) (C := C) J) :
    PairedOppositeIntertwines (B := B) (C := C) D' J := by
  intro u n f
  induction f using DirectSum.induction_on with
  | zero => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | of c f =>
    rw [← DirectSum.lof_eq_of ℂ]
    have hu : u ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
    induction hu using Submodule.iSup_induction' with
    | zero => simp
    | add u v _ _ hu hv => simp only [map_add, Pi.add_apply, LinearMap.add_apply, hu, hv]
    | mem d u hu =>
      let K := (d - A.grading_bounded_below.choose + 1).toNat
      have hK (j : ℕ) (hj : K ≤ j) : (A.L 1 ^ j) u = 0 :=
        oppositeTower_zero A.grading_bounded_below.choose_spec hu j (by dsimp [K] at hj; omega)
      rw [oppositeModes_homogeneous B C n hu, oppositeModeAt_eq_sum B C d u n K hK,
        hD' d u hu n c f K hK]
      simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ congrArg ((j.factorial : ℂ)⁻¹ • ·)
        (hJ _ _ (L_one_pow_mem hu j) _ c f)

private theorem pairedCoproductIntertwines_zero_state
    (J : PairedMap (M := M) (N := N) D) (d : ℤ) (u : V) (hu : u ∈ A.grading d)
    (p : ℤ) (c : ℂ) (f : Module.Dual ℂ (Weight D c)) (hzero : u = 0) :
    coproductDual B C u p
        (J (DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f)) =
      J (transposeWeightMode hu p c f) := by
  subst u
  rw [coproductDual_zero_state, LinearMap.zero_apply]
  unfold transposeWeightMode
  dsimp only
  have hm : weightModeAt D hu p (c - ((d - p - 1 : ℤ) : ℂ)) c (by ring) = 0 := by
    ext x
    change (↑(weightModeAt D hu p (c - ((d - p - 1 : ℤ) : ℂ)) c (by ring) x) : P) = 0
    simp [coe_weightModeAt_apply]
  simp [hm]

/-- The finite lowering tower recovers every raw mode from the opposite-mode relation. -/
theorem pairedCoproductIntertwines_of_opposite
    (D' : A.WeakModule (RestrictedDual D)) (hD' : HasOppositeTransposeModes D D')
    (J : PairedMap (M := M) (N := N) D)
    (hJ : PairedOppositeIntertwines (B := B) (C := C) D' J) :
    PairedCoproductIntertwines (B := B) (C := C) J := by
  intro d u hu p c f
  let g := DirectSum.lof ℂ ℂ (fun w ↦ Module.Dual ℂ (Weight D w)) c f
  let K := (d - A.grading_bounded_below.choose + 1).toNat
  have hK (j : ℕ) (hj : K ≤ j) : (A.L 1 ^ j) u = 0 :=
    oppositeTower_zero A.grading_bounded_below.choose_spec hu j (by dsimp [K] at hj; omega)
  clear_value K
  induction K generalizing d u p with
  | zero =>
    have hzero : u = 0 := by simpa using hK 0 le_rfl
    exact pairedCoproductIntertwines_zero_state J d u hu p c f hzero
  | succ K ih =>
    let n := 2 * d - p - 2
    have h := hJ u n g
    change oppositeModes B C n u (J g) = J (((D'.field u)[[n]]) g) at h
    rw [oppositeModes_homogeneous B C n hu, oppositeModeAt_eq_sum B C d u n (K + 1) hK,
      hD' d u hu n c f (K + 1) hK] at h
    simp only [LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum] at h
    have he := (smul_right_injective _ (zpow_ne_zero d (by norm_num : (-1 : ℂ) ≠ 0))) h
    rw [Finset.sum_range_succ', Finset.sum_range_succ'] at he
    have ht :
        ∑ j ∈ Finset.range K, ((j + 1).factorial : ℂ)⁻¹ •
          coproductDual B C ((A.L 1 ^ (j + 1)) u) (2 * d - n - 2 - ((j + 1 : ℕ) : ℤ)) (J g) =
        ∑ j ∈ Finset.range K, ((j + 1).factorial : ℂ)⁻¹ •
          J (transposeWeightMode (L_one_pow_mem hu (j + 1))
            (2 * d - n - 2 - ((j + 1 : ℕ) : ℤ)) c f) := by
      apply Finset.sum_congr rfl
      intro j _
      congr 1
      apply ih _ _ (L_one_pow_mem hu (j + 1))
      intro a ha
      rw [← mul_apply_eq_comp, ← pow_add]
      exact hK _ (by omega)
    rw [ht] at he
    have hzeroIdx : 2 * d - n - 2 - ((0 : ℕ) : ℤ) = p := by dsimp [n]; omega
    simp only [Nat.factorial_zero, Nat.cast_one, inv_one, one_smul, pow_zero, one_apply_eq_self,
      hzeroIdx] at he
    have hlead (e : ℤ) (v : V) (hv : v ∈ A.grading e) (he : e = d) (hv' : v = u) :
        transposeWeightMode hv p c f = transposeWeightMode hu p c f := by
      subst e; subst v; rfl
    have htranspose := hlead _ _ (L_one_pow_mem hu 0) (by simp) (by simp)
    simp only [pow_zero, one_apply_eq_self] at htranspose
    rw [htranspose] at he
    simpa only [g] using add_left_cancel he

variable [∀ c, FiniteDimensional ℂ (Weight D c)]
  [∀ a, FiniteDimensional ℂ (Weight B a)] [∀ b, FiniteDimensional ℂ (Weight C b)]

/-- The paired map from the unit-point Jacobi coefficients is an actual
weak-module homomorphism into the full compatible carrier. -/
def pairedCompatibleHom (D' : A.WeakModule (RestrictedDual D))
    (hD' : HasOppositeTransposeModes D D') (hD : WeightCosetsLowerTruncated D)
    (J : PairedMap (M := M) (N := N) D)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (hjac : ∀ n m u c, stateJacobiCoeff hB hC (pairedLogBlocks J) n m 0 1 c
      (pairedLogBlocks_recurrence J) Complex.exp_zero
      (pairedLogBlocks_pointwise_truncated J (pairedGradingRestricted_of_weightCosets hD J)) u = 0) :
    D'.Hom (compatibleCarrierWeakModule B C) where
  toLinearMap := J.codRestrict _ ((paired_completedJacobi_iff hD J hB hC).mp hjac).2
  map_ncoeff_field_apply' u n f := by
    apply Subtype.ext
    change J (((D'.field u)[[n]]) f) =
      (↑((((compatibleCarrierWeakModule B C).field u)[[n]])
        (J.codRestrict _ ((paired_completedJacobi_iff hD J hB hC).mp hjac).2 f)) :
          Module.Dual ℂ (M ⊗[ℂ] N))
    rw [compatibleCarrierWeakModule_ncoeff_coe]
    exact (pairedOppositeIntertwines_of_raw D' hD' J
      ((paired_completedJacobi_iff hD J hB hC).mp hjac).1 u n f).symm

/-- The compatible-carrier morphism retains the original paired map. -/
theorem pairedCompatibleHom_coe (D' : A.WeakModule (RestrictedDual D))
    (hD' : HasOppositeTransposeModes D D') (hD : WeightCosetsLowerTruncated D)
    (J : PairedMap (M := M) (N := N) D)
    (hB : DirectSum.IsInternal (Weight B)) (hC : DirectSum.IsInternal (Weight C))
    (hjac : ∀ n m u c, stateJacobiCoeff hB hC (pairedLogBlocks J) n m 0 1 c
      (pairedLogBlocks_recurrence J) Complex.exp_zero
      (pairedLogBlocks_pointwise_truncated J (pairedGradingRestricted_of_weightCosets hD J)) u = 0)
    (f : RestrictedDual D) :
    ((pairedCompatibleHom D' hD' hD J hB hC hjac).toFun f :
      Module.Dual ℂ (M ⊗[ℂ] N)) = J f := by
  unfold pairedCompatibleHom
  rfl

end TauCeti.VertexOperator.WeightCompletion

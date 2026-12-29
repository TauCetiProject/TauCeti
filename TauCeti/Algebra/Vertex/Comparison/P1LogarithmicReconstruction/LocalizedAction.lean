/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under the Apache 2.0 license as described in the file LICENSE.
Authors: Leonardo Rastelli, Fedor K. Popov, Jin-Cheng Guu, The Tau Ceti contributors
-/
module

import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Field.NegOnePow
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
import TauCeti.Algebra.BigOperators.Finprod
public import TauCeti.Algebra.Vertex.Module.Basic
public import TauCeti.Algebra.Vertex.VertexOperatorAlgebra
import TauCeti.RingTheory.Binomial.Convolution

/-!
# P(1) compatible logarithmic reconstruction: LocalizedAction

This module is part of the natural reconstruction equivalence from full P(1)-compatible maps to
logarithmic intertwining fields. The construction follows Huang--Lepowsky--Zhang I--IV and retains
the Apache-2.0 Popov--Rastelli source-port attribution.
-/

/- The translated coproduct at P(1), on the actual algebraic tensor dual.
The coefficients are from HLZ IV (5.84)–(5.86) and the maintained Popov–Rastelli
Lean_VOA PzTensorRho, with no assumption on the state grading in this file. -/

public section

noncomputable section

open scoped VertexOperator TensorProduct

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.FormalVertexAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- For each original input vector the translated mode has finite support. -/
theorem translatedMode_support (u : V) (p : ℤ) (x : M) :
    Function.HasFiniteSupport (fun j : ℕ ↦ Ring.choose p j • ((B.field u)[[(j : ℤ)]]) x) := by
  obtain ⟨K, hK⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero x 0
  apply (Finset.range K).finite_toSet.subset
  intro j hj
  apply Finset.mem_range.mpr
  by_contra! hk
  have hz := hK j hk
  simp only [zero_add] at hz
  apply hj
  change Ring.choose p j • ((B.field u)[[(j : ℤ)]]) x = 0
  rw [hz, smul_zero]

/-- The actual finite translate of the first action, for both signs of the outer mode. -/
@[expose] def translatedMode (u : V) (p : ℤ) : Module.End ℂ M where
  toFun x := ∑ᶠ j : ℕ, Ring.choose p j • ((B.field u)[[(j : ℤ)]]) x
  map_add' x y := by
    rw [← finsum_add_distrib (translatedMode_support B u p x) (translatedMode_support B u p y)]
    exact finsum_congr fun j ↦ by rw [map_add, smul_add]
  map_smul' c x := by
    rw [RingHom.id_apply, smul_finsum' c (translatedMode_support B u p x)]
    exact finsum_congr fun j ↦ by rw [map_smul, smul_comm]

/-- The translated mode is its defining finitely supported mode expansion. -/
theorem translatedMode_apply_finsum (u : V) (p : ℤ) (x : M) :
    translatedMode B u p x =
      ∑ᶠ j : ℕ, Ring.choose p j • ((B.field u)[[(j : ℤ)]]) x := rfl

/-- With any cutoff from the original module, the translated mode is the literal finite sum. -/
theorem translatedMode_apply_eq_sum (u : V) (p : ℤ) (x : M) (K : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → ((B.field u)[[(j : ℤ)]]) x = 0) :
    translatedMode B u p x = ∑ j ∈ Finset.range K, Ring.choose p j • ((B.field u)[[(j : ℤ)]]) x := by
  unfold translatedMode
  exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun j hj ↦ by rw [hK j hj, smul_zero]

/-- The actual transposed coproduct on all algebraic linear functionals. -/
def coproductDual (u : V) (p : ℤ) :
    Module.End ℂ (Module.Dual ℂ (M ⊗[ℂ] N)) where
  toFun f := f.comp (TensorProduct.map (translatedMode B u p) LinearMap.id +
    TensorProduct.map LinearMap.id ((C.field u)[[p]]))
  map_add' f μ := by ext x; rfl
  map_smul' c f := by ext x; rfl

/-- The explicit pure-tensor coefficients retain both module modes. -/
theorem coproductDual_apply_tmul (u : V) (p : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) :
    coproductDual B C u p f (x ⊗ₜ[ℂ] y) =
      f (translatedMode B u p x ⊗ₜ[ℂ] y) + f (x ⊗ₜ[ℂ] ((C.field u)[[p]]) y) := by
  simp [coproductDual]

/-- A translated vacuum has only nonnegative starting indices and acts by zero. -/
theorem translatedMode_vacuum (p : ℤ) : translatedMode B A.vacuum p = 0 := by
  apply LinearMap.ext
  intro x
  unfold translatedMode
  change (∑ᶠ j : ℕ, Ring.choose p j • ((B.field A.vacuum)[[(j : ℤ)]]) x) = 0
  apply finsum_eq_zero_of_forall_eq_zero
  intro j
  have h : (j : ℤ) ≠ -1 := by omega
  simp [h]

/-- The transposed coproduct already has the correct vacuum coefficients on every pure tensor. -/
theorem coproductDual_vacuum_tmul (p : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) :
    coproductDual B C A.vacuum p f (x ⊗ₜ[ℂ] y) =
      if p = -1 then f (x ⊗ₜ[ℂ] y) else 0 := by
  rw [coproductDual_apply_tmul, translatedMode_vacuum, C.ncoeff_field_vacuum]
  split <;> simp

/-- The translated leg is additive in the original state. -/
theorem translatedMode_add_state (u v : V) (p : ℤ) :
    translatedMode B (u + v) p = translatedMode B u p + translatedMode B v p := by
  apply LinearMap.ext
  intro x
  unfold translatedMode
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
  rw [← finsum_add_distrib (translatedMode_support B u p x) (translatedMode_support B v p x)]
  exact finsum_congr fun j ↦ by simp [smul_add]

/-- The translated leg is complex linear in the original state. -/
theorem translatedMode_smul_state (s : ℂ) (u : V) (p : ℤ) :
    translatedMode B (s • u) p = s • translatedMode B u p := by
  apply LinearMap.ext
  intro x
  unfold translatedMode
  simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply]
  rw [smul_finsum' s (translatedMode_support B u p x)]
  apply finsum_congr
  intro j
  rw [map_smul (B.field), map_smul VertexOperator.ncoeff]
  change Ring.choose p j • (s • ((B.field u)[[(j : ℤ)]]) x) =
    s • (Ring.choose p j • ((B.field u)[[(j : ℤ)]]) x)
  exact smul_comm _ _ _

/-- The raw two-leg coproduct is additive in the original state. -/
theorem coproductDual_add_state (u v : V) (p : ℤ) :
    coproductDual B C (u + v) p = coproductDual B C u p + coproductDual B C v p := by
  apply LinearMap.ext
  intro f
  apply TensorProduct.ext'
  intro x y
  simp only [coproductDual_apply_tmul, LinearMap.add_apply, translatedMode_add_state, map_add,
    Pi.add_apply, TensorProduct.add_tmul, TensorProduct.tmul_add]
  abel

/-- The raw two-leg coproduct is homogeneous in the original state. -/
theorem coproductDual_smul_state (s : ℂ) (u : V) (p : ℤ) :
    coproductDual B C (s • u) p = s • coproductDual B C u p := by
  apply LinearMap.ext
  intro f
  apply TensorProduct.ext'
  intro x y
  simp only [coproductDual_apply_tmul, translatedMode_smul_state, map_smul,
    LinearMap.smul_apply, Pi.smul_apply]
  simp only [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', map_smul, smul_add]

@[simp] theorem coproductDual_zero_state (p : ℤ) :
    coproductDual B C 0 p = 0 := by
  simpa using coproductDual_smul_state B C 0 (0 : V) p

end TauCeti.VertexOperator.P1

/- The genuine P(1) opposite-coordinate action on the algebraic tensor dual,
following HLZ I (2.57)–(2.60), HLZ IV (5.84)–(5.87), and the maintained
Popov–Rastelli Lean_VOA LogTensorPzAction (Apache-2.0). -/

public section

noncomputable section

open scoped VertexOperator TensorProduct DirectSum

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

theorem L_one_mem {d : ℤ} {u : V} (h : u ∈ A.grading d) :
    A.L 1 u ∈ A.grading (d - 1) := by
  have hg := (A.hasWeight_field A.conformalVector_mem_grading_two).map_mem 2 h
  simpa only [A.L_def, Int.reduceAdd, show d + 2 - 2 - 1 = d - 1 by omega] using hg

theorem L_one_pow_mem {d : ℤ} {u : V} (h : u ∈ A.grading d) (j : ℕ) :
    (A.L 1 ^ j) u ∈ A.grading (d - (j : ℤ)) := by
  induction j with
  | zero => simpa only [pow_zero, one_apply_eq_self, Nat.cast_zero, sub_zero] using h
  | succ j ih =>
    simpa only [pow_succ', mul_apply_eq_comp, Nat.cast_succ,
      show d - ((j : ℤ) + 1) = d - (j : ℤ) - 1 by omega] using L_one_mem ih

/-- The opposite state tower terminates at the genuine grading lower bound. -/
theorem oppositeTower_zero {q d : ℤ} (hq : ∀ e : ℤ, e < q → A.grading e = ⊥)
    {u : V} (hu : u ∈ A.grading d) (j : ℕ) (hj : d - q < (j : ℤ)) :
    (A.L 1 ^ j) u = 0 := by
  have hm := L_one_pow_mem hu j
  rwa [hq _ (by omega), Submodule.mem_bot] at hm

/-- Each homogeneous opposite mode on the full dual is the finite transformed coproduct. -/
def oppositeModeAt (d : ℤ) (u : V) (n : ℤ) : Module.End ℂ (Module.Dual ℂ (M ⊗[ℂ] N)) :=
  (-1 : ℂ) ^ d • ∑ᶠ j : ℕ, (j.factorial : ℂ)⁻¹ •
    coproductDual B C ((A.L 1 ^ j) u) (2 * d - n - 2 - j)

/-- Any cutoff containing the actual state tower computes the same homogeneous mode. -/
theorem oppositeModeAt_eq_sum (d : ℤ) (u : V) (n : ℤ) (K : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → (A.L 1 ^ j) u = 0) :
    oppositeModeAt B C d u n = (-1 : ℂ) ^ d •
      ∑ j ∈ Finset.range K, (j.factorial : ℂ)⁻¹ •
        coproductDual B C ((A.L 1 ^ j) u) (2 * d - n - 2 - j) := by
  unfold oppositeModeAt
  congr 1
  exact TauCeti.finsum_eq_sum_range_of_forall_eq_zero fun j hj ↦ by
    rw [hK j hj, coproductDual_zero_state, smul_zero]

/-- The bounded-below state grading supplies a cutoff for every homogeneous state. -/
theorem oppositeModeAt_bounded (d : ℤ) {u : V} (hu : u ∈ A.grading d) (n : ℤ) :
    oppositeModeAt B C d u n = (-1 : ℂ) ^ d •
      ∑ j ∈ Finset.range ((d - A.grading_bounded_below.choose + 1).toNat),
        (j.factorial : ℂ)⁻¹ • coproductDual B C ((A.L 1 ^ j) u) (2 * d - n - 2 - j) := by
  apply oppositeModeAt_eq_sum
  intro j hj
  exact oppositeTower_zero A.grading_bounded_below.choose_spec hu j (by omega)

/-- A homogeneous opposite mode evaluates on actual pure tensors using both coproduct legs. -/
theorem oppositeModeAt_apply_tmul (d : ℤ) (u : V) (n : ℤ) (K : ℕ)
    (hK : ∀ j : ℕ, K ≤ j → (A.L 1 ^ j) u = 0)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    oppositeModeAt B C d u n f (x ⊗ₜ[ℂ] y) = (-1 : ℂ) ^ d •
      ∑ j ∈ Finset.range K, (j.factorial : ℂ)⁻¹ •
        (f (translatedMode B ((A.L 1 ^ j) u) (2 * d - n - 2 - j) x ⊗ₜ[ℂ] y) +
          f (x ⊗ₜ[ℂ] ((C.field ((A.L 1 ^ j) u))[[2 * d - n - 2 - j]]) y)) := by
  rw [oppositeModeAt_eq_sum B C d u n K hK]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, coproductDual_apply_tmul]

/-- The original nonnegative CFT cutoff follows on native CFT-type states. -/
theorem oppositeModeAt_cft
    (A₀ : TauCeti.CFTTypeVertexOperatorAlgebraAxioms ℂ V)
    (B₀ : A₀.toVertexOperatorAlgebraAxioms.WeakModule M)
    (C₀ : A₀.toVertexOperatorAlgebraAxioms.WeakModule N)
    (d : ℤ) {u : V} (hu : u ∈ A₀.grading d) (n : ℤ) :
    oppositeModeAt B₀ C₀ d u n = (-1 : ℂ) ^ d •
      ∑ j ∈ Finset.range (d.toNat + 1), (j.factorial : ℂ)⁻¹ •
        coproductDual B₀ C₀ ((A₀.toVertexOperatorAlgebraAxioms.L 1 ^ j) u) (2 * d - n - 2 - j) := by
  apply oppositeModeAt_eq_sum
  intro j hj
  exact oppositeTower_zero A₀.grading_eq_bot_of_neg hu j (by omega)

/-- The entire homogeneous mode is linear in the actual state of degree d. -/
def homogeneousOpposite (n d : ℤ) :
    A.grading d →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ (M ⊗[ℂ] N)) where
  toFun u := oppositeModeAt B C d u n
  map_add' u v := by
    rw [oppositeModeAt_bounded B C d (u + v).property,
      oppositeModeAt_bounded B C d u.property, oppositeModeAt_bounded B C d v.property]
    simp only [Submodule.coe_add, map_add, coproductDual_add_state, smul_add, Finset.sum_add_distrib]
  map_smul' s u := by
    rw [oppositeModeAt_bounded B C d (s • u).property, oppositeModeAt_bounded B C d u.property]
    simp only [Submodule.coe_smul, RingHom.id_apply, map_smul, coproductDual_smul_state, smul_comm s]
    congr 1
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ smul_comm _ _ _

/-- The state-linear raw P(1) modes defined on the entire actual algebraic tensor dual. -/
def oppositeModes (n : ℤ) :
    V →ₗ[ℂ] Module.End ℂ (Module.Dual ℂ (M ⊗[ℂ] N)) :=
  letI := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  (DFinsupp.lsum ℂ (homogeneousOpposite B C n)).comp
    (DirectSum.decomposeLinearEquiv A.grading).toLinearMap

theorem oppositeModes_homogeneous (n : ℤ) {d : ℤ} {u : V} (hu : u ∈ A.grading d) :
    oppositeModes B C n u = oppositeModeAt B C d u n := by
  let := DirectSum.IsInternal.chooseDecomposition A.grading A.isInternal_grading
  unfold oppositeModes
  change (DFinsupp.lsum ℂ (homogeneousOpposite B C n)) (DirectSum.decompose A.grading u) = _
  rw [DirectSum.decompose_of_mem A.grading hu]
  change (DFinsupp.lsum ℂ (homogeneousOpposite B C n))
    (DFinsupp.single d (⟨u, hu⟩ : A.grading d)) = _
  rw [DFinsupp.lsum_single]
  unfold homogeneousOpposite
  rfl

/-- Raw coproduct lower truncation is a uniform assertion over the entire functional. -/
@[expose] def RhoTruncated (u : V) (f : Module.Dual ℂ (M ⊗[ℂ] N)) : Prop :=
  ∃ P : ℤ, ∀ p : ℤ, p ≤ P → coproductDual B C u p f = 0

/-- For a homogeneous state, genuine opposite modes have a common high-mode bound. -/
theorem oppositeModeAt_truncated (d : ℤ) {u : V} (hu : u ∈ A.grading d)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : ∀ v : V, RhoTruncated B C v f) :
    ∃ P : ℤ, ∀ n : ℤ, P ≤ n → oppositeModeAt B C d u n f = 0 := by
  classical
  let K := (d - A.grading_bounded_below.choose + 1).toNat
  choose P hP using fun j : ℕ ↦ hf ((A.L 1 ^ j) u)
  let bound := ∑ j ∈ Finset.range K, |P j|
  refine ⟨2 * d + bound, fun n hn ↦ ?_⟩
  rw [oppositeModeAt_bounded B C d hu]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply]
  apply smul_eq_zero_of_right
  apply Finset.sum_eq_zero
  intro j hj
  have hbound : |P j| ≤ bound := Finset.single_le_sum (fun i _ ↦ abs_nonneg (P i)) hj
  rw [hP j _ (by have := neg_abs_le (P j); omega), smul_zero]

/-- Full state-linear truncation follows by the actual finite homogeneous decomposition. -/
theorem oppositeModes_truncated (u : V) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (hf : ∀ v : V, RhoTruncated B C v f) :
    ∃ P : ℤ, ∀ n : ℤ, P ≤ n → oppositeModes B C n u f = 0 := by
  have hu : u ∈ ⨆ d, A.grading d := by rw [A.isInternal_grading.submodule_iSup_eq_top]; trivial
  induction hu using Submodule.iSup_induction' with
  | mem d u hu =>
    obtain ⟨P, hP⟩ := oppositeModeAt_truncated B C d hu f hf
    exact ⟨P, fun n hn ↦ by rw [oppositeModes_homogeneous B C n hu, hP n hn]⟩
  | zero => exact ⟨0, fun n _ ↦ by simp⟩
  | add u v _ _ hu hv =>
    obtain ⟨P, hP⟩ := hu
    obtain ⟨Q, hQ⟩ := hv
    refine ⟨max P Q, fun n hn ↦ ?_⟩
    rw [map_add, LinearMap.add_apply, hP n (le_trans (le_max_left _ _) hn),
      hQ n (le_trans (le_max_right _ _) hn), add_zero]

/-- The full opposite action has the genuine vacuum coefficient. -/
theorem oppositeModes_vacuum (n : ℤ) :
    oppositeModes B C n A.vacuum = if n = -1 then 1 else 0 := by
  rw [oppositeModes_homogeneous B C n A.vacuum_mem_grading_zero,
    oppositeModeAt_eq_sum B C 0 A.vacuum n 1]
  · simp only [zpow_zero, one_smul, Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one,
      inv_one, pow_zero, one_apply_eq_self, Nat.cast_zero, sub_zero]
    apply LinearMap.ext
    intro f
    apply TensorProduct.ext'
    intro x y
    rw [coproductDual_vacuum_tmul]
    by_cases h : n = -1
    · subst n
      simp
    · rw [ite_eq_right h, ite_eq_right (by omega)]
      rfl
  · intro j hj
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    rw [pow_succ, mul_apply_eq_comp, A.L_def,
      A.ncoeff_field_apply_vacuum_of_nonneg A.conformalVector (1 + 1) (by norm_num), map_zero]

/-- Stability is an invariant subspace condition for the actual opposite modes. -/
@[expose] def OppositeStable (S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))) : Prop :=
  ∀ (u : V) (n : ℤ) (f), f ∈ S → oppositeModes B C n u f ∈ S

/-- Independently of stability, each vector has a uniform operator-valued high-mode cutoff. -/
@[expose] def OppositeTruncated (S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))) : Prop :=
  ∀ (u : V) (f), f ∈ S → ∃ P : ℤ, ∀ n : ℤ, P ≤ n → oppositeModes B C n u f = 0

variable {B C}

/-- Actual restricted state-mode endomorphisms with their inclusion formula. -/
def restrictedMode {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
    (hs : OppositeStable B C S) (u : V) (n : ℤ) : Module.End ℂ S :=
  (oppositeModes B C n u).restrict (fun f hf ↦ hs u n f hf)

theorem restrictedMode_coe {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
    (hs : OppositeStable B C S) (u : V) (n : ℤ) (f : S) :
    (restrictedMode hs u n f : Module.Dual ℂ (M ⊗[ℂ] N)) = oppositeModes B C n u f := by
  unfold restrictedMode
  rfl

/-- The native field on a stable truncated subspace, using the −n−1 mode convention. -/
def restrictedField {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
    (hs : OppositeStable B C S) (ht : OppositeTruncated B C S) (u : V) :
    VertexOperator ℂ S :=
  VertexOperator.of_coeff (fun e ↦ restrictedMode hs u (-e - 1)) fun f ↦ by
    obtain ⟨P, hp⟩ := ht u f f.property
    refine ⟨-P, fun e he ↦ ?_⟩
    change restrictedMode hs u (-e - 1) f ≠ 0 at he
    by_contra! h
    apply he
    apply Subtype.ext
    rw [restrictedMode_coe, hp _ (by omega)]
    rfl

theorem restrictedField_ncoeff {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
    (hs : OppositeStable B C S) (ht : OppositeTruncated B C S) (u : V) (n : ℤ) :
    (restrictedField hs ht u)[[n]] = restrictedMode hs u n := by
  rw [restrictedField, VertexOperator.ncoeff_of_coeff]
  congr 1
  omega

/-- The actual restricted fields assemble into a native state-linear field map. -/
def restrictedFields {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
    (hs : OppositeStable B C S) (ht : OppositeTruncated B C S) : V →ₗ[ℂ] VertexOperator ℂ S where
  toFun u := restrictedField hs ht u
  map_add' u v := by
    apply VertexOperator.ext_ncoeff
    intro n
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp only [map_add, Pi.add_apply, restrictedField_ncoeff, LinearMap.add_apply,
      Submodule.coe_add, restrictedMode_coe]
  map_smul' s u := by
    apply VertexOperator.ext_ncoeff
    intro n
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    simp only [map_smul, Pi.smul_apply, LinearMap.smul_apply, Submodule.coe_smul,
      RingHom.id_apply, restrictedField_ncoeff, restrictedMode_coe]

/-- The assembled restricted fields have exactly the prescribed mode coefficients. -/
theorem restrictedFields_ncoeff {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
    (hs : OppositeStable B C S) (ht : OppositeTruncated B C S) (u : V) (n : ℤ) :
    ((restrictedFields hs ht) u)[[n]] = restrictedMode hs u n :=
  restrictedField_ncoeff hs ht u n

theorem restrictedFields_vacuum {S : Submodule ℂ (Module.Dual ℂ (M ⊗[ℂ] N))}
    (hs : OppositeStable B C S) (ht : OppositeTruncated B C S) :
    restrictedFields hs ht A.vacuum = VertexOperator.idField := by
  apply VertexOperator.ext_ncoeff
  intro n
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  change (((restrictedField hs ht A.vacuum)[[n]]) f : Module.Dual ℂ (M ⊗[ℂ] N)) = _
  rw [restrictedField_ncoeff, restrictedMode_coe, oppositeModes_vacuum, VertexOperator.ncoeff_idField]
  split <;> rfl

end TauCeti.VertexOperator.P1

/- Coefficient slices of the P(1) delta identity after the opposite-coordinate change,
following HLZ IV (5.141) and PzTensorRho of the maintained Popov–Rastelli Lean_VOA. -/

public section

noncomputable section

open scoped VertexOperator TensorProduct

namespace TauCeti.VertexOperator.P1

variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

/-- Coefficient of the expansion of x^m(x−1)^L at infinity. -/
@[expose] def outsideTerm (u : V) (m L : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) (j : ℕ) : ℂ :=
  ((-1 : ℂ) ^ j * (Ring.choose L j : ℂ)) *
    coproductDual B C u (m + L - j) f (x ⊗ₜ[ℂ] y)

/-- Coefficient of the left expansion at 1. -/
@[expose] def leftTerm (u : V) (m L : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) (j : ℕ) : ℂ :=
  (Ring.choose m j : ℂ) * f ((((B.field u)[[L + j]]) x) ⊗ₜ[ℂ] y)

/-- Coefficient of the right expansion at 0. -/
@[expose] def rightTerm (u : V) (m L : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) (j : ℕ) : ℂ :=
  ((Ring.choose L j : ℂ) * (-1 : ℂ) ^ (L - (j : ℤ))) *
    f (x ⊗ₜ[ℂ] ((C.field u)[[m + j]]) y)

theorem outsideTerm_support (u : V) (m L : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (h : RhoTruncated B C u f) (x : M) (y : N) :
    (outsideTerm B C u m L f x y).HasFiniteSupport := by
  obtain ⟨P, hP⟩ := h
  apply (Finset.range (m + L - P).toNat).finite_toSet.subset
  intro j hj
  by_contra hn
  have hge : (m + L - P).toNat ≤ j := by
    exact Nat.le_of_not_gt fun hm ↦ hn (Finset.mem_range.2 hm)
  apply hj
  unfold outsideTerm
  rw [hP _ (by omega), LinearMap.zero_apply, mul_zero]

theorem leftTerm_support (u : V) (m L : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) : (leftTerm B u m L f x y).HasFiniteSupport := by
  obtain ⟨K, hK⟩ := (B.field u).exists_forall_ncoeff_add_apply_eq_zero x L
  apply (Finset.range K).finite_toSet.subset
  intro j hj
  by_contra hn
  have hge : K ≤ j := Nat.le_of_not_gt fun hm ↦ hn (Finset.mem_range.2 hm)
  apply hj
  unfold leftTerm
  rw [hK j hge, TensorProduct.zero_tmul, map_zero, mul_zero]

theorem rightTerm_support (u : V) (m L : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) : (rightTerm C u m L f x y).HasFiniteSupport := by
  obtain ⟨K, hK⟩ := (C.field u).exists_forall_ncoeff_add_apply_eq_zero y m
  apply (Finset.range K).finite_toSet.subset
  intro j hj
  by_contra hn
  have hge : K ≤ j := Nat.le_of_not_gt fun hm ↦ hn (Finset.mem_range.2 hm)
  apply hj
  unfold rightTerm
  rw [hK j hge, TensorProduct.tmul_zero, map_zero, mul_zero]

/-- Coefficient equality at every pair of integer indices and every pure tensor. -/
@[expose] def FullRhoCompatibility (f : Module.Dual ℂ (M ⊗[ℂ] N)) : Prop :=
  ∀ (u : V) (m L : ℤ) (x : M) (y : N),
    ∑ᶠ j, outsideTerm B C u m L f x y j =
      (∑ᶠ j, leftTerm B u m L f x y j) + (∑ᶠ j, rightTerm C u m L f x y j)

end TauCeti.VertexOperator.P1

/- Finite localization of the outside products in the reversed P(1) Jacobi identity.
The reindexing follows Fedor K. Popov's PzTensorRhoCoef and PzTensorRhoJacobi
in the Apache-2.0 Popov–Rastelli Lean_VOA. -/

public section

noncomputable section

open scoped VertexOperator TensorProduct
open Finset

namespace TauCeti.VertexOperator.P1

@[expose] def localizationChoose (m j : ℤ) : ℂ := if 0 ≤ j then (Ring.choose m j.toNat : ℤ) else 0

@[expose] def localizationSigned (m j : ℤ) : ℂ := (-1 : ℂ) ^ j * localizationChoose m j

private theorem b_neg {m j : ℤ} (h : j < 0) : localizationChoose m j = 0 :=
  ite_eq_right (not_le.mpr h)

private theorem b_nat (m : ℤ) (j : ℕ) : localizationChoose m j = (Ring.choose m j : ℤ) := by
  simp [localizationChoose]

private theorem b_vandermonde (m n s : ℤ) :
    (∑ᶠ t : ℤ, localizationChoose m t * localizationChoose n (s - t)) = localizationChoose (m + n) s := by
  by_cases hs : 0 ≤ s
  · lift s to ℕ using hs
    rw [← TauCeti.finsum_comp_eq_of_injective (g := fun t : ℕ ↦ (t : ℤ))
      (Nat.cast_injective (R := ℤ)) (fun t ↦ localizationChoose m t * localizationChoose n ((s : ℤ) - t)) (fun t ht ↦ by
        rw [b_neg (show t < 0 by
          by_contra! hh
          exact ht ⟨t.toNat, Int.toNat_of_nonneg hh⟩), zero_mul])]
    rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := s + 1) (fun t ht ↦ by
      rw [b_neg (show (s : ℤ) - t < 0 by omega), mul_zero]), b_nat]
    have h (t : ℕ) (ht : t ∈ range (s + 1)) :
        localizationChoose m t * localizationChoose n ((s : ℤ) - t) =
          (Ring.choose m t : ℤ) * (Ring.choose n (s - t) : ℤ) := by
      have hle : t ≤ s := by simpa [Nat.lt_succ_iff] using ht
      rw [← Int.natCast_sub hle, b_nat, b_nat]
    rw [sum_congr rfl h]
    exact_mod_cast (Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ Ring.choose m i * Ring.choose n j) s).symm.trans
        (Ring.add_choose_eq s (Commute.all m n)).symm
  · rw [b_neg (lt_of_not_ge hs)]
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    rcases lt_or_ge t 0 with ht | ht
    · rw [b_neg ht, zero_mul]
    · rw [b_neg (show s - t < 0 by omega), mul_zero]

private theorem b_trinomial (l i t : ℤ) (hi : 0 ≤ i) :
    localizationChoose l t * localizationChoose (l - t) (i - t) = localizationChoose l i * localizationChoose i t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [b_neg ht, b_neg ht, zero_mul, mul_zero]
  lift i to ℕ using hi
  lift t to ℕ using ht
  rw [b_nat, b_nat, b_nat]
  by_cases hti : t ≤ i
  · rw [← Int.natCast_sub hti, b_nat]
    have h := Ring.choose_smul_choose l (n := i) hti
    rw [nsmul_eq_mul] at h
    rw [Ring.choose_natCast]
    exact_mod_cast ((mul_comm _ _).trans h).symm
  · rw [b_neg (show (i : ℤ) - t < 0 by omega), Ring.choose_natCast,
      Nat.choose_eq_zero_of_lt (lt_of_not_ge hti)]
    simp

private theorem finsum_comm_box {α : Type*} [AddCommMonoid α] (f : ℤ → ℤ → α) (I J : ℤ)
    (hf : ∀ i j, (i < 0 ∨ I < i ∨ j < 0 ∨ J < j) → f i j = 0) :
    (∑ᶠ i, ∑ᶠ j, f i j) = ∑ᶠ j, ∑ᶠ i, f i j := by
  apply TauCeti.finsum_comm
  apply ((Icc 0 I).product (Icc 0 J)).finite_toSet.subset
  intro ⟨i,j⟩ hp
  have hb : (0 ≤ i ∧ i ≤ I) ∧ (0 ≤ j ∧ j ≤ J) := by
    by_contra! hb
    exact hp (hf i j (by omega))
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr hb.1, Finset.mem_Icc.mpr hb.2⟩

/-- The coefficient identity for replacing one outside P(1) slice by two local slices. -/
theorem outside_convolution (l n s : ℤ) (r : ℤ → ℂ) (I : ℤ)
    (hr : ∀ i, I < i → r i = 0) :
    (∑ᶠ i : ℤ, localizationSigned l i * localizationChoose (n + i) s * r i) =
      ∑ᶠ t : ℤ, localizationChoose n (s - t) * localizationSigned l t * ∑ᶠ k : ℤ, localizationSigned (l - t) k * r (t + k) := by
  have hshift (t : ℤ) : (∑ᶠ k : ℤ, localizationSigned (l - t) k * r (t + k)) =
      ∑ᶠ i : ℤ, localizationSigned (l - t) (i - t) * r i := by
    rw [← finsum_comp_equiv (Equiv.subRight t)
      (f := fun k : ℤ ↦ localizationSigned (l - t) k * r (t + k))]
    exact finsum_congr fun i ↦ by simp only [Equiv.subRight_apply, add_sub_cancel]
  simp only [hshift, mul_finsum]
  rw [finsum_comm_box _ (max I 0) (max I 0) (fun t i h ↦ by
    rcases lt_or_ge t 0 with ht | ht
    · simp [localizationSigned, b_neg ht]
    rcases lt_or_ge (i - t) 0 with hit | hit
    · simp [localizationSigned, b_neg hit]
    rw [hr i (by omega), mul_zero, mul_zero])]
  apply finsum_congr
  intro i
  rcases lt_or_ge i 0 with hi | hi
  · simp only [localizationSigned, b_neg hi, mul_zero, zero_mul]
    symm
    apply finsum_eq_zero_of_forall_eq_zero
    intro t
    rcases lt_or_ge t 0 with ht | ht
    · simp [b_neg ht]
    · simp [b_neg (show i - t < 0 by omega)]
  · have hterm (t : ℤ) :
        localizationChoose n (s - t) * localizationSigned l t * (localizationSigned (l - t) (i - t) * r i) =
          (localizationSigned l i * r i) * (localizationChoose i t * localizationChoose n (s - t)) := by
      have he : (-1 : ℂ) ^ t * (-1 : ℂ) ^ (i - t) = (-1 : ℂ) ^ i := by
        rw [← zpow_add₀ (by norm_num), add_sub_cancel]
      unfold localizationSigned
      calc
        _ = ((-1 : ℂ) ^ t * (-1 : ℂ) ^ (i - t)) *
            (localizationChoose l t * localizationChoose (l - t) (i - t)) * (localizationChoose n (s - t) * r i) := by ring
        _ = _ := by rw [he, b_trinomial l i t hi]; ring
    rw [finsum_congr hterm, ← mul_finsum, b_vandermonde, add_comm i n]
    ring


variable {V M N : Type*} [AddCommGroup V] [Module ℂ V]
  [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {A : TauCeti.VertexOperatorAlgebraAxioms ℂ V}
  (B : A.WeakModule M) (C : A.WeakModule N)

private theorem outside_slice_int (c : V) (m L : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f) (x : M) (y : N) :
    (∑ᶠ k : ℤ, localizationSigned L k *
      coproductDual B C c (m + L - k) f (x ⊗ₜ[ℂ] y)) =
      (∑ᶠ j, leftTerm B c m L f x y j) + (∑ᶠ j, rightTerm C c m L f x y j) := by
  rw [← TauCeti.finsum_comp_eq_of_injective (g := fun j : ℕ ↦ (j : ℤ))
    (Nat.cast_injective (R := ℤ)) (fun k ↦ localizationSigned L k *
      coproductDual B C c (m + L - k) f (x ⊗ₜ[ℂ] y)) (fun k hk ↦ by
    have hneg : k < 0 := by
      by_contra! hn
      exact hk ⟨k.toNat, Int.toNat_of_nonneg hn⟩
    simp [localizationSigned, b_neg hneg])]
  change (∑ᶠ j : ℕ, localizationSigned L (j : ℤ) *
    coproductDual B C c (m + L - (j : ℤ)) f (x ⊗ₜ[ℂ] y)) = _
  have hc (j : ℕ) : (Ring.choose (L : ℂ) j : ℂ) = (Ring.choose L j : ℤ) :=
    (Ring.map_choose (Int.castRingHom ℂ) L j).symm
  simpa only [outsideTerm, localizationSigned, b_nat, zpow_natCast, hc] using hf c m L x y

private theorem translated_first_sum (d : V) (q : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    f (translatedMode B d q x ⊗ₜ[ℂ] y) =
      ∑ᶠ s : ℤ, localizationChoose q s * f ((((B.field d)[[s]]) x) ⊗ₜ[ℂ] y) := by
  obtain ⟨K, hK⟩ := (B.field d).exists_forall_ncoeff_add_apply_eq_zero x 0
  have hz (s : ℕ) (hs : K ≤ s) : ((B.field d)[[(s : ℤ)]]) x = 0 := by
    simpa only [zero_add] using hK s hs
  rw [translatedMode_apply_eq_sum B d q x K hz,
    ← TauCeti.finsum_comp_eq_of_injective (g := fun s : ℕ ↦ (s : ℤ))
      (Nat.cast_injective (R := ℤ)) _ (fun s hs ↦ by
        have hneg : s < 0 := by
          by_contra! hn
          exact hs ⟨s.toNat, Int.toNat_of_nonneg hn⟩
        simp [b_neg hneg])]
  rw [TauCeti.finsum_eq_sum_range_of_forall_eq_zero (K := K) (fun s hs ↦ by
    simp [hz s hs]), TensorProduct.sum_tmul, map_sum]
  refine sum_congr rfl fun s _ ↦ ?_
  rw [← Int.cast_smul_eq_zsmul ℂ, ← TensorProduct.smul_tmul', map_smul, b_nat, smul_eq_mul]

/-- The genuine first-leg translated outside products localize to the two origin slices.
The hypothesis is the all-index compatibility of the original functional and raw truncation
for the outside state. No compatibility of the translated functional is required. -/
theorem localize_translated_first (c d : V) (p q l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (htr : RhoTruncated B C c f) (x : M) (y : N) :
    (∑ᶠ i : ℤ, localizationSigned l i * coproductDual B C c (l + p - i) f
      (translatedMode B d (q + i) x ⊗ₜ[ℂ] y)) =
    ∑ᶠ s : ℤ, ∑ᶠ t : ℤ, localizationChoose q (s - t) * localizationSigned l t *
      ((∑ᶠ j, leftTerm B c p (l - t) f (((B.field d)[[s]]) x) y j) +
       (∑ᶠ j, rightTerm C c p (l - t) f (((B.field d)[[s]]) x) y j)) := by
  obtain ⟨P, hP⟩ := htr
  obtain ⟨K, hK⟩ := (B.field d).exists_forall_ncoeff_add_apply_eq_zero x 0
  have hz (s : ℤ) (hs : (K : ℤ) ≤ s) : ((B.field d)[[s]]) x = 0 := by
    have h := hK s.toNat (by omega)
    rwa [zero_add, Int.toNat_of_nonneg (by omega)] at h
  let I := max (l + p - P) 0
  have hzero (i : ℤ) (hi : I < i) : coproductDual B C c (l + p - i) f = 0 :=
    hP _ (by dsimp [I] at hi; omega)
  have he (i : ℤ) := translated_first_sum B d (q + i) (coproductDual B C c (l + p - i) f) x y
  simp only [he, mul_finsum]
  rw [finsum_comm_box _ I K (fun i s h ↦ by
    rcases h with h | h | h | h
    · simp [localizationSigned, b_neg h]
    · simp [hzero i h]
    · simp [b_neg h]
    · simp [hz s (le_of_lt h)])]
  refine finsum_congr fun s ↦ ?_
  have hconv := outside_convolution l q s (fun i ↦ coproductDual B C c (l + p - i) f
    ((((B.field d)[[s]]) x) ⊗ₜ[ℂ] y)) I (fun i hi ↦ by simp [hzero i hi])
  simp only [← mul_assoc]
  rw [hconv]
  refine finsum_congr fun t ↦ ?_
  congr 1
  rw [← outside_slice_int B C c p (l - t) f hf]
  exact finsum_congr fun k ↦ by
    rw [show l + p - (t + k) = p + (l - t) - k by ring]

/-- The reversed product of the actual dual operators decomposes into the second-leg product
and the two local slices of the first-leg product. This is valid for all integer exponents. -/
theorem localize_reversed_product (c d : V) (p q l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (htr : RhoTruncated B C c f) (x : M) (y : N) :
    (∑ᶠ i : ℤ, localizationSigned l i * coproductDual B C d (q + i)
      (coproductDual B C c (l + p - i) f) (x ⊗ₜ[ℂ] y)) =
    (∑ᶠ s : ℤ, ∑ᶠ t : ℤ, localizationChoose q (s - t) * localizationSigned l t *
      ((∑ᶠ j, leftTerm B c p (l - t) f (((B.field d)[[s]]) x) y j) +
       (∑ᶠ j, rightTerm C c p (l - t) f (((B.field d)[[s]]) x) y j))) +
    (∑ᶠ i : ℤ, localizationSigned l i * coproductDual B C c (l + p - i) f
      (x ⊗ₜ[ℂ] ((C.field d)[[q + i]]) y)) := by
  obtain ⟨P, hP⟩ := htr
  have hfinite (terms : ℤ → M ⊗[ℂ] N) :
      (fun i : ℤ ↦ localizationSigned l i * coproductDual B C c (l + p - i) f
        (terms i)).HasFiniteSupport := by
    apply (Icc 0 (max (l + p - P) 0)).finite_toSet.subset
    intro i hi
    apply Finset.mem_Icc.mpr
    constructor
    · by_contra! hin
      exact hi (by simp [localizationSigned, b_neg hin])
    · by_contra! hig
      exact hi (by simp [hP (l + p - i) (by omega)])
  simp only [coproductDual_apply_tmul B C d, mul_add]
  rw [finsum_add_distrib (hfinite _) (hfinite _),
    localize_translated_first B C c d p q l f hf ⟨P, hP⟩]
  congr 1
  exact finsum_congr fun _ ↦ finsum_congr fun _ ↦ mul_add _ _ _


section Reindexing

local notation "bc" => localizationChoose
local notation "sc" => localizationSigned

private theorem choose_above {r i : ℤ} (hr : 0 ≤ r) (hri : r < i) : bc r i = 0 := by
  have hi : 0 ≤ i := by omega
  lift r to ℕ using hr
  lift i to ℕ using hi
  rw [b_nat, Ring.choose_natCast, Nat.choose_eq_zero_of_lt (by omega)]
  simp

private theorem choose_swap (l t j : ℤ) :
    bc l t * bc (l - t) j = bc l j * bc (l - j) t := by
  rcases lt_or_ge t 0 with ht | ht
  · rw [b_neg ht, b_neg ht, zero_mul, mul_zero]
  rcases lt_or_ge j 0 with hj | hj
  · rw [b_neg hj, b_neg hj, mul_zero, zero_mul]
  have hs : 0 ≤ t + j := by omega
  have h1 := b_trinomial l (t + j) t hs
  have h2 := b_trinomial l (t + j) j hs
  rw [show t + j - t = j by omega] at h1
  rw [show t + j - j = t by omega] at h2
  have hc : bc (t + j) t = bc (t + j) j := by
    lift t to ℕ using ht
    lift j to ℕ using hj
    rw [← Int.natCast_add, b_nat, b_nat, Ring.choose_natCast, Ring.choose_natCast,
      Nat.choose_symm_add]
  rw [h1, h2, hc]

private theorem signs_mixed (l t j : ℤ) :
    (-1 : ℂ) ^ l * (-1 : ℂ) ^ t * (-1 : ℂ) ^ (l - t - j) = (-1 : ℂ) ^ j := by
  have h : (-1 : ℂ) ≠ 0 := by norm_num
  rw [← zpow_add₀ h, ← zpow_add₀ h,
    show l + t + (l - t - j) = 2 * (l - j) + j by ring, zpow_add₀ h, zpow_mul]
  norm_num

private theorem rotate_finsums {α : Type*} [AddCommMonoid α]
    (f : ℤ → ℤ → ℤ → α) (A B C : ℤ)
    (hf : ∀ a b c, (a < 0 ∨ A < a ∨ b < 0 ∨ B < b ∨ c < 0 ∨ C < c) → f a b c = 0) :
    (∑ᶠ a, ∑ᶠ b, ∑ᶠ c, f a b c) = ∑ᶠ c, ∑ᶠ a, ∑ᶠ b, f a b c := by
  calc
    _ = ∑ᶠ a, ∑ᶠ c, ∑ᶠ b, f a b c := by
      exact finsum_congr fun a ↦ finsum_comm_box (f a) B C fun b c h ↦ hf a b c (by omega)
    _ = _ := by
      apply finsum_comm_box _ A C
      intro a c h
      exact finsum_eq_zero_of_forall_eq_zero fun b ↦ hf a b c (by omega)

/-- Collapse the mixed-leg coefficients in the raw reversed Jacobi calculation. -/
theorem mixed_convolution (l X : ℤ) (F : ℤ → ℤ → ℂ) (R J : ℤ)
    (hF : ∀ r j, (R ≤ r ∨ J ≤ j) → F r j = 0) :
    (-1 : ℂ) ^ l * (∑ᶠ r : ℤ, ∑ᶠ t : ℤ, bc X (r - t) * sc l t *
      ∑ᶠ j : ℤ, (bc (l - t) j * (-1 : ℂ) ^ (l - t - j)) * F r j) =
      ∑ᶠ j : ℤ, sc l j * ∑ᶠ r : ℤ, bc (l + X - j) r * F r j := by
  simp only [mul_finsum]
  rw [rotate_finsums _ R R J (fun r t j h ↦ by
    rcases lt_or_ge t 0 with ht | ht
    · simp [localizationSigned, b_neg ht]
    rcases lt_or_ge (r - t) 0 with hrt | hrt
    · simp [b_neg hrt]
    rcases lt_or_ge j 0 with hj | hj
    · simp [b_neg hj]
    rw [hF r j (by omega)]
    simp)]
  refine finsum_congr fun j ↦ finsum_congr fun r ↦ ?_
  have hterm (t : ℤ) : (-1 : ℂ) ^ l * (bc X (r - t) * sc l t *
      ((bc (l - t) j * (-1 : ℂ) ^ (l - t - j)) * F r j)) =
      (sc l j * F r j) * (bc (l - j) t * bc X (r - t)) := by
    unfold localizationSigned
    calc
      _ = ((-1 : ℂ) ^ l * (-1 : ℂ) ^ t * (-1 : ℂ) ^ (l - t - j)) *
          (bc l t * bc (l - t) j) * (bc X (r - t) * F r j) := by ring
      _ = _ := by rw [signs_mixed, choose_swap]; ring
  rw [finsum_congr hterm, ← mul_finsum, b_vandermonde, show l - j + X = l + X - j by ring]
  ring

private theorem iterate_convolution_inner (m n i s : ℤ) (g : ℤ → ℤ → ℂ) :
    (∑ᶠ r : ℤ, bc m r * bc n (s + (i - r)) * (bc r i * g i s)) =
      bc m i * (bc (m + n - i) s * g i s) := by
  by_cases hi : 0 ≤ i
  · have ht (r : ℤ) : bc m r * bc n (s + (i - r)) * (bc r i * g i s) =
        (bc m i * g i s) * (bc (m - i) (r - i) * bc n (s - (r - i))) := by
      rcases lt_or_ge r 0 with hr | hr
      · simp [b_neg hr, b_neg (show r - i < 0 by omega)]
      rw [show s + (i - r) = s - (r - i) by ring]
      calc
        _ = (bc m r * bc r i) * (bc n (s - (r - i)) * g i s) := by ring
        _ = _ := by rw [← b_trinomial m r i hr]; ring
    have hv : (∑ᶠ r : ℤ, bc (m - i) (r - i) * bc n (s - (r - i))) =
        bc (m + n - i) s := by
      change (∑ᶠ r : ℤ, bc (m - i) ((Equiv.subRight i) r) *
        bc n (s - (Equiv.subRight i) r)) = _
      rw [finsum_comp_equiv (Equiv.subRight i)
        (f := fun r : ℤ ↦ bc (m - i) r * bc n (s - r)), b_vandermonde]
      congr 1
      ring
    rw [finsum_congr ht, ← mul_finsum, hv]
    ring
  · simp only [b_neg (lt_of_not_ge hi), mul_zero, zero_mul]
    exact finsum_eq_zero_of_forall_eq_zero fun _ ↦ rfl

/-- Collapse the first-leg iterate coefficients with simultaneous mode cutoffs. -/
theorem iterate_convolution (m n : ℤ) (g : ℤ → ℤ → ℂ) (I S : ℤ)
    (hg : ∀ i s, 0 ≤ i → (I ≤ i ∨ S ≤ s) → g i s = 0) :
    (∑ᶠ r : ℤ, ∑ᶠ s : ℤ, bc m r * bc n s * ∑ᶠ i : ℤ, bc r i * g i (r + s - i)) =
      ∑ᶠ i : ℤ, bc m i * ∑ᶠ s : ℤ, bc (m + n - i) s * g i s := by
  let D := max I 0 + max S 0
  simp only [mul_finsum]
  rw [rotate_finsums _ D D I (fun r s i h ↦ by
    rcases lt_or_ge r 0 with hr | hr
    · simp [b_neg hr]
    rcases lt_or_ge s 0 with hs | hs
    · simp [b_neg hs]
    rcases lt_or_ge i 0 with hi | hi
    · simp [b_neg hi]
    rcases lt_or_ge r i with hri | hri
    · simp [choose_above hr hri]
    rw [hg i (r + s - i) hi (by dsimp [D] at h; omega)]
    simp)]
  refine finsum_congr fun i ↦ ?_
  have hs (r : ℤ) :
      (∑ᶠ s : ℤ, bc m r * bc n s * (bc r i * g i (r + s - i))) =
        ∑ᶠ s : ℤ, bc m r * bc n (s + (i - r)) * (bc r i * g i s) := by
    rw [← finsum_comp_equiv (Equiv.addRight (i - r))
      (f := fun s : ℤ ↦ bc m r * bc n s * (bc r i * g i (r + s - i)))]
    exact finsum_congr fun s ↦ by
      change bc m r * bc n (s + (i - r)) * (bc r i * g i (r + (s + (i - r)) - i)) = _
      rw [show r + (s + (i - r)) - i = s by ring]
  simp only [hs]
  rw [finsum_comm_box _ D S (fun r s h ↦ by
    rcases lt_or_ge r 0 with hr | hr
    · simp [b_neg hr]
    rcases lt_or_ge i 0 with hi | hi
    · simp [b_neg hi]
    rcases lt_or_ge r i with hri | hri
    · simp [choose_above hr hri]
    rcases lt_or_ge (s + (i - r)) 0 with hs | hs
    · simp [b_neg hs]
    rw [hg i s hi (by dsimp [D] at h; omega)]
    simp)]
  refine finsum_congr fun s ↦ ?_
  exact iterate_convolution_inner m n i s g


/-- The local mixed slice is exactly the crossed part of the reversed product. -/
theorem mixed_slice (a b : V) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    (-1 : ℂ) ^ l * (∑ᶠ r : ℤ, ∑ᶠ t : ℤ, bc m (r - t) * sc l t *
      ∑ᶠ j : ℕ, rightTerm C b n (l - t) f (((B.field a)[[r]]) x) y j) =
    ∑ᶠ j : ℤ, sc l j * f (translatedMode B a (l + m - j) x ⊗ₜ[ℂ] ((C.field b)[[n + j]]) y) := by
  obtain ⟨R, hR⟩ := (B.field a).exists_forall_ncoeff_apply_eq_zero x
  obtain ⟨J, hJ⟩ := (C.field b).exists_forall_ncoeff_apply_eq_zero y
  let F (r j : ℤ) := f ((((B.field a)[[r]]) x) ⊗ₜ[ℂ] ((C.field b)[[n + j]]) y)
  have hF (r j : ℤ) (h : R ≤ r ∨ J - n ≤ j) : F r j = 0 := by
    rcases h with hr | hj
    · simp [F, hR r hr]
    · simp [F, hJ (n + j) (by omega)]
  have hin (r t : ℤ) :
      (∑ᶠ j : ℕ, rightTerm C b n (l - t) f (((B.field a)[[r]]) x) y j) =
        ∑ᶠ j : ℤ, (bc (l - t) j * (-1 : ℂ) ^ (l - t - j)) * F r j := by
    rw [← TauCeti.finsum_comp_eq_of_injective (g := fun j : ℕ ↦ (j : ℤ))
      (Nat.cast_injective (R := ℤ)) _ (fun j hj ↦ by
        have hneg : j < 0 := by
          by_contra! hn
          exact hj ⟨j.toNat, Int.toNat_of_nonneg hn⟩
        simp [b_neg hneg])]
    apply finsum_congr
    intro j
    have hc : (Ring.choose ((l - t : ℤ) : ℂ) j : ℂ) = (Ring.choose (l - t) j : ℤ) :=
      (Ring.map_choose (Int.castRingHom ℂ) (l - t) j).symm
    simp only [rightTerm, b_nat, hc, F]
  simp only [hin]
  rw [mixed_convolution l m F R (J - n) hF]
  refine finsum_congr fun j ↦ ?_
  congr 1
  exact (translated_first_sum B a (l + m - j) f x (((C.field b)[[n + j]]) y)).symm

/-- The iterate reorganization for the genuine state products acting on the first module. -/
theorem iterate_slice (a b : V) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    let g (i s : ℤ) := f (((B.field (((A.field a)[[l + i]]) b))[[s]]) x ⊗ₜ[ℂ] y)
    (∑ᶠ r : ℤ, ∑ᶠ s : ℤ, bc m r * bc n s * ∑ᶠ i : ℤ, bc r i * g i (r + s - i)) =
      ∑ᶠ i : ℤ, bc m i * ∑ᶠ s : ℤ, bc (m + n - i) s * g i s := by
  dsimp only
  obtain ⟨T, hT⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  let I := max (T - l) 0
  choose K hK using fun i : ℤ ↦
    (B.field (((A.field a)[[l + i]]) b)).exists_forall_ncoeff_apply_eq_zero x
  let S := (Finset.Icc 0 I).sup K
  refine iterate_convolution m n (fun i s ↦ f (((B.field (((A.field a)[[l + i]]) b))[[s]]) x ⊗ₜ[ℂ] y)) I S ?_
  intro i s hi h
  by_cases hz : I ≤ i
  · simp [hT (l + i) (by dsimp [I] at hz; omega)]
  · have hs : (S : ℤ) ≤ s := h.resolve_left hz
    have hm : i ∈ Finset.Icc 0 I := Finset.mem_Icc.mpr ⟨hi, by omega⟩
    have hbound : K i ≤ S := Finset.le_sup (f := K) hm
    have hki : K i ≤ s := by omega
    simp [hK i s hki]


/-- The native module's Borcherds identity tested by a linear functional, with integer summation
as required for the reversed coproduct calculation. -/
theorem paired_module_jacobi (a b : V) (l r s : ℤ) (x : M) (φ : Module.Dual ℂ M) :
    (∑ᶠ t : ℤ, sc l t * (φ (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x)) -
      (-1 : ℂ) ^ l * φ (((B.field b)[[l + s - t]]) (((B.field a)[[r + t]]) x)))) =
    ∑ᶠ i : ℤ, bc r i * φ (((B.field (((A.field a)[[l + i]]) b))[[r + s - i]]) x) := by
  let G (i : ℕ) := Ring.choose r i • ((B.field (((A.field a)[[l + i]]) b))[[r + s - i]]) x
  let H (i : ℕ) := ((-1 : ℤ) ^ i * Ring.choose l i) •
    (((B.field a)[[r + l - i]]) (((B.field b)[[s + i]]) x) -
      (l.negOnePow : ℤ) • ((B.field b)[[l + s - i]]) (((B.field a)[[r + i]]) x))
  have hab := B.jacobi a b x r l s
  change (∑ᶠ i, G i) = ∑ᶠ i, H i at hab
  obtain ⟨I, hI⟩ := (A.field a).exists_forall_ncoeff_add_apply_eq_zero b l
  obtain ⟨R, hR⟩ := (B.field a).exists_forall_ncoeff_add_apply_eq_zero x r
  obtain ⟨S, hS⟩ := (B.field b).exists_forall_ncoeff_add_apply_eq_zero x s
  have hG : G.HasFiniteSupport := TauCeti.hasFiniteSupport_of_forall_eq_zero I fun i hi ↦ by
    simp [G, hI i hi]
  have hH : H.HasFiniteSupport := TauCeti.hasFiniteSupport_of_forall_eq_zero (max R S) fun i hi ↦ by
    simp [H, hR i (by omega), hS i (by omega)]
  have h := congrArg φ hab
  change φ.toAddMonoidHom (∑ᶠ i, G i) = φ.toAddMonoidHom (∑ᶠ i, H i) at h
  rw [φ.toAddMonoidHom.map_finsum hG, φ.toAddMonoidHom.map_finsum hH] at h
  rw [← TauCeti.finsum_comp_eq_of_injective (g := fun t : ℕ ↦ (t : ℤ))
    (Nat.cast_injective (R := ℤ)) _ (fun t ht ↦ by
      have ht' : t < 0 := by
        by_contra! hn
        exact ht ⟨t.toNat, Int.toNat_of_nonneg hn⟩
      simp [localizationSigned, b_neg ht']),
    ← TauCeti.finsum_comp_eq_of_injective (g := fun t : ℕ ↦ (t : ℤ))
    (Nat.cast_injective (R := ℤ)) (fun i ↦ bc r i *
      φ (((B.field (((A.field a)[[l + i]]) b))[[r + s - i]]) x)) (fun t ht ↦ by
      have ht' : t < 0 := by
        by_contra! hn
        exact ht ⟨t.toNat, Int.toNat_of_nonneg hn⟩
      simp [b_neg ht'])]
  simpa only [G, H, b_nat, localizationSigned, zpow_natCast, Int.cast_mul, Int.cast_pow,
    Int.cast_neg, Int.cast_one, ← Int.cast_smul_eq_zsmul ℂ, LinearMap.toAddMonoidHom_coe,
    map_smul, map_sub, smul_eq_mul, Int.cast_negOnePow, add_comm r l] using h.symm


private theorem finite_of_interval {X : Type*} [Zero X] {f : ℤ → X} (L : ℤ) (hf : ∀ i, (i < 0 ∨ L < i) → f i = 0) :
    f.HasFiniteSupport :=
  (Finset.Icc 0 L).finite_toSet.subset fun i hi ↦ Finset.mem_Icc.mpr ⟨
    le_of_not_gt fun hn ↦ hi (hf i (Or.inl hn)), le_of_not_gt fun hn ↦ hi (hf i (Or.inr hn))⟩

private theorem weighted_first_leg_box (a b : V) (l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    let P (r s t : ℤ) := localizationSigned l t *
      (f.comp ((TensorProduct.mk ℂ M N).flip y))
        (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x))
    ∃ L : ℤ, ∀ r s t : ℤ,
      0 ≤ r → 0 ≤ s → (L < r ∨ L < s ∨ L < t) → P r s t = 0 := by
  dsimp only
  obtain ⟨S, hS⟩ := (B.field b).exists_forall_ncoeff_apply_eq_zero x
  choose K hK using fun q : ℤ ↦
    (B.field a).exists_forall_ncoeff_apply_eq_zero (((B.field b)[[q]]) x)
  let I := (Finset.Icc (0 : ℤ) (S : ℤ)).sup K
  refine ⟨(I : ℤ) + S + |l|, fun r s t hr hs h ↦ ?_⟩
  rcases lt_or_ge t 0 with ht | ht
  · simp [localizationSigned, b_neg ht]
  by_cases hz : (S : ℤ) ≤ s + t
  · simp [hS _ hz]
  · have hKle : K (s + t) ≤ I :=
      Finset.le_sup (f := K) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hk : (K (s + t) : ℤ) ≤ l + r - t := by
      have hl := neg_abs_le l
      have hp := abs_nonneg l
      omega
    simp [hK (s + t) _ hk]

private theorem weighted_box_zero (m n L r s : ℤ) (P : ℤ → ℤ → ℤ → ℂ)
    (hP : ∀ r s t : ℤ, 0 ≤ r → 0 ≤ s → (L < r ∨ L < s ∨ L < t) → P r s t = 0)
    (h : r < 0 ∨ L < r ∨ s < 0 ∨ L < s) :
    bc m r * bc n s * (∑ᶠ t : ℤ, P r s t) = 0 := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [b_neg hr]
  rcases lt_or_ge s 0 with hs | hs
  · simp [b_neg hs]
  rw [finsum_eq_zero_of_forall_eq_zero fun t ↦ hP r s t hr hs (by omega), mul_zero]

private theorem weighted_first_leg_finite (a b : V) (l : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) (c : ℂ) (L r s : ℤ)
    (hL : ∀ r s t : ℤ, 0 ≤ r → 0 ≤ s → (L < r ∨ L < s ∨ L < t) →
      sc l t * (f.comp ((TensorProduct.mk ℂ M N).flip y))
        (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x)) = 0)
    (hr : 0 ≤ r) (hs : 0 ≤ s) :
    (fun t ↦ c * (sc l t * (f.comp ((TensorProduct.mk ℂ M N).flip y))
      (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x)))).HasFiniteSupport := by
  apply finite_of_interval L
  intro t ht
  rcases ht with ht | ht
  · simp [localizationSigned, b_neg ht]
  · rw [hL r s t hr hs (Or.inr (Or.inr ht)), mul_zero]

private theorem weighted_finsum_sub (a s : ℂ) (P Q R : ℤ → ℂ)
    (hP : P.HasFiniteSupport) (hQ : (fun t ↦ s * Q t).HasFiniteSupport)
    (h : (∑ᶠ t, (P t - s * Q t)) = ∑ᶠ i, R i) :
    a * (∑ᶠ t, P t) - s * (a * ∑ᶠ t, Q t) = a * ∑ᶠ i, R i := by
  calc
    _ = a * ((∑ᶠ t, P t) - ∑ᶠ t, s * Q t) := by rw [← mul_finsum]; ring
    _ = a * ∑ᶠ t, (P t - s * Q t) := by rw [finsum_sub_distrib hP hQ]
    _ = _ := by rw [h]

private theorem weighted_first_leg_jacobi (a b : V) (l r s : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    let φ : Module.Dual ℂ M := f.comp ((TensorProduct.mk ℂ M N).flip y)
    let P (a b : V) (r s t : ℤ) :=
      sc l t * φ (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x))
    (∑ᶠ t, (P a b r s t - (-1 : ℂ) ^ l * P b a s r t)) =
      ∑ᶠ i : ℤ, bc r i * φ (((B.field (((A.field a)[[l + i]]) b))[[r + s - i]]) x) := by
  dsimp only
  rw [← paired_module_jacobi B a b l r s x _]
  exact finsum_congr fun t ↦ by ring

/-- Weighted first-leg Borcherds over the actual modes, with simultaneous truncation for the
nested products. The iterate side is already in the translated mode indexing. -/
theorem weighted_first_leg (a b : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    let U (r s t : ℤ) := f (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x) ⊗ₜ[ℂ] y)
    let W (r s t : ℤ) := f (((B.field b)[[l + s - t]]) (((B.field a)[[r + t]]) x) ⊗ₜ[ℂ] y)
    (∑ᶠ r : ℤ, ∑ᶠ s : ℤ, bc m r * bc n s * ∑ᶠ t : ℤ, sc l t * U r s t) -
      (-1 : ℂ) ^ l * (∑ᶠ s : ℤ, ∑ᶠ r : ℤ, bc n s * bc m r * ∑ᶠ t : ℤ, sc l t * W r s t) =
    ∑ᶠ i : ℤ, bc m i * ∑ᶠ s : ℤ, bc (m + n - i) s *
      f (((B.field (((A.field a)[[l + i]]) b))[[s]]) x ⊗ₜ[ℂ] y) := by
  dsimp only
  let φ : Module.Dual ℂ M := f.comp ((TensorProduct.mk ℂ M N).flip y)
  let P (a b : V) (r s t : ℤ) :=
    sc l t * φ (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x))
  change (∑ᶠ r : ℤ, ∑ᶠ s : ℤ, bc m r * bc n s * ∑ᶠ t : ℤ, P a b r s t) -
      (-1 : ℂ) ^ l * (∑ᶠ s : ℤ, ∑ᶠ r : ℤ, bc n s * bc m r * ∑ᶠ t : ℤ, P b a s r t) = _
  obtain ⟨L, hL⟩ := weighted_first_leg_box B a b l f x y
  obtain ⟨K, hK⟩ := weighted_first_leg_box B b a l f x y
  have hU (r s : ℤ) (h : r < 0 ∨ L < r ∨ s < 0 ∨ L < s) :
      bc m r * bc n s * (∑ᶠ t : ℤ, P a b r s t) = 0 :=
    weighted_box_zero m n L r s (P a b) hL h
  have hW (s r : ℤ) (h : s < 0 ∨ K < s ∨ r < 0 ∨ K < r) :
      bc n s * bc m r * (∑ᶠ t : ℤ, P b a s r t) = 0 :=
    weighted_box_zero n m K s r (P b a) hK h
  let F (r s : ℤ) := bc m r * bc n s * ∑ᶠ t : ℤ, P a b r s t
  let G (r s : ℤ) := bc n s * bc m r * ∑ᶠ t : ℤ, P b a s r t
  change (∑ᶠ r, ∑ᶠ s, F r s) - (-1 : ℂ) ^ l * (∑ᶠ s, ∑ᶠ r, G r s) = _
  rw [finsum_comm_box (fun s r ↦ G r s) K K hW, mul_finsum]
  rw [← finsum_sub_distrib (finite_of_interval L fun r hr ↦
      finsum_eq_zero_of_forall_eq_zero fun s ↦ hU r s (by omega))
    (finite_of_interval K fun r hr ↦ by
      rw [finsum_eq_zero_of_forall_eq_zero (fun s ↦ hW s r (by omega)), mul_zero])]
  rw [← iterate_slice B a b l m n f x y]
  refine finsum_congr fun r ↦ ?_
  rw [mul_finsum, ← finsum_sub_distrib (finite_of_interval L fun s hs ↦ hU r s (by omega))
    (finite_of_interval K fun s hs ↦ by rw [show G r s = 0 from hW s r (by omega), mul_zero])]
  refine finsum_congr fun s ↦ ?_
  dsimp only [F, G]
  rcases lt_or_ge r 0 with hr | hr
  · simp [b_neg hr]
  rcases lt_or_ge s 0 with hs | hs
  · simp [b_neg hs]
  have hPA : (P a b r s).HasFiniteSupport := by
    simpa only [P, φ, one_mul] using
      weighted_first_leg_finite B a b l f x y 1 L r s hL hr hs
  have hPB : (fun t ↦ (-1 : ℂ) ^ l * P b a s r t).HasFiniteSupport := by
    simpa only [P, φ] using
      weighted_first_leg_finite B b a l f x y ((-1 : ℂ) ^ l) K s r hK hs hr
  have hj := weighted_first_leg_jacobi B a b l r s f x y
  calc
    _ = (bc m r * bc n s) * ∑ᶠ i : ℤ, bc r i *
        φ (((B.field (((A.field a)[[l + i]]) b))[[r + s - i]]) x) := by
      simpa only [mul_assoc, mul_left_comm, mul_comm] using
        weighted_finsum_sub (bc m r * bc n s) ((-1 : ℂ) ^ l)
          (P a b r s) (P b a s r) _ hPA hPB hj
    _ = _ := by
      congr 1

private theorem reindex_left_term (a b : V) (l m n s t : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    bc n (s - t) * sc l t *
        (∑ᶠ j : ℕ, leftTerm B a m (l - t) f (((B.field b)[[s]]) x) y j) =
      ∑ᶠ r : ℤ, bc n (s - t) * sc l t * (bc m r *
        f (((B.field a)[[l - t + r]]) (((B.field b)[[s]]) x) ⊗ₜ[ℂ] y)) := by
  rw [mul_finsum, ← TauCeti.finsum_comp_eq_of_injective (g := fun j : ℕ ↦ (j : ℤ))
    (Nat.cast_injective (R := ℤ)) _ (fun r hr ↦ by
      have hn : r < 0 := by
        by_contra! h
        exact hr ⟨r.toNat, Int.toNat_of_nonneg h⟩
      simp [b_neg hn])]
  refine finsum_congr fun j ↦ ?_
  have hc : (Ring.choose (m : ℂ) j : ℂ) = (Ring.choose m j : ℤ) :=
    (Ring.map_choose (Int.castRingHom ℂ) m j).symm
  simp only [b_nat, leftTerm, hc]

private theorem finsum_add_shift {X : Type*} [AddCommMonoid X] (f : ℤ → X) (t : ℤ) :
    (∑ᶠ s : ℤ, f s) = ∑ᶠ s : ℤ, f (s + t) :=
  (finsum_comp_equiv (Equiv.addRight t) (f := f)).symm

private theorem reindex_left_local (a b : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    (∑ᶠ s : ℤ, ∑ᶠ t : ℤ, bc n (s - t) * sc l t *
      ∑ᶠ j : ℕ, leftTerm B a m (l - t) f (((B.field b)[[s]]) x) y j) =
    ∑ᶠ s : ℤ, ∑ᶠ t : ℤ, ∑ᶠ r : ℤ, bc n (s - t) * sc l t * (bc m r *
      f (((B.field a)[[l - t + r]]) (((B.field b)[[s]]) x) ⊗ₜ[ℂ] y)) := by
  refine finsum_congr fun s ↦ finsum_congr fun t ↦ ?_
  exact reindex_left_term B a b l m n s t f x y


/-- Reindex the actual first local slice to the weighted first-leg Borcherds summands. -/
theorem reindex_left_slice (a b : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    (∑ᶠ s : ℤ, ∑ᶠ t : ℤ, bc n (s - t) * sc l t *
      ∑ᶠ j : ℕ, leftTerm B a m (l - t) f (((B.field b)[[s]]) x) y j) =
    ∑ᶠ r : ℤ, ∑ᶠ s : ℤ, bc m r * bc n s * ∑ᶠ t : ℤ, sc l t *
      f (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x) ⊗ₜ[ℂ] y) := by
  obtain ⟨D, hD⟩ := (B.field b).exists_forall_ncoeff_apply_eq_zero x
  choose K hK using fun s : ℤ ↦
    (B.field a).exists_forall_ncoeff_apply_eq_zero (((B.field b)[[s]]) x)
  let I := (Finset.Icc (0 : ℤ) D).sup K
  let R := (I : ℤ) + D + |l|
  let F (s t r : ℤ) := bc n (s - t) * sc l t * (bc m r *
    f (((B.field a)[[l - t + r]]) (((B.field b)[[s]]) x) ⊗ₜ[ℂ] y))
  have hF (s t r : ℤ) :
      (s < 0 ∨ (D : ℤ) < s ∨ t < 0 ∨ (D : ℤ) < t ∨ r < 0 ∨ R < r) → F s t r = 0 := by
    intro h
    rcases lt_or_ge t 0 with ht | ht
    · simp [F, localizationSigned, b_neg ht]
    rcases lt_or_ge s t with hs | hs
    · simp [F, b_neg (show s - t < 0 by omega)]
    rcases lt_or_ge r 0 with hr | hr
    · simp [F, b_neg hr]
    by_cases hz : (D : ℤ) ≤ s
    · simp [F, hD _ hz]
    · have hle : K s ≤ I := Finset.le_sup (f := K) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
      have hkr : (K s : ℤ) ≤ l - t + r := by
        have hl := neg_abs_le l
        dsimp [R] at h
        omega
      simp [F, hK s _ hkr]
  have hlocal := reindex_left_local B a b l m n f x y
  rw [hlocal, finsum_comm_box (fun s t ↦ ∑ᶠ r, F s t r) D D (fun s t h ↦
    finsum_eq_zero_of_forall_eq_zero fun r ↦ hF s t r (by omega))]
  have hshift (t : ℤ) : (∑ᶠ s : ℤ, ∑ᶠ r : ℤ, F s t r) =
      ∑ᶠ s : ℤ, ∑ᶠ r : ℤ, F (s + t) t r :=
    finsum_add_shift (fun s : ℤ ↦ ∑ᶠ r : ℤ, F s t r) t
  simp only [hshift]
  have hshiftBox (t s r : ℤ) (h : t < 0 ∨ (D : ℤ) < t ∨ s < 0 ∨ (D : ℤ) < s ∨ r < 0 ∨ R < r) :
      F (s + t) t r = 0 := by
    rcases lt_or_ge t 0 with ht | ht
    · simp [F, localizationSigned, b_neg ht]
    rcases lt_or_ge s 0 with hs | hs
    · simp [F, b_neg hs]
    exact hF (s + t) t r (by omega)
  rw [rotate_finsums (fun t s r ↦ F (s + t) t r) D D R hshiftBox]
  refine finsum_congr fun r ↦ ?_
  rw [finsum_comm_box (fun t s ↦ F (s + t) t r) D D (fun t s h ↦ hshiftBox t s r (by omega))]
  refine finsum_congr fun s ↦ ?_
  rw [mul_finsum]
  refine finsum_congr fun t ↦ ?_
  simp only [F, show s + t - t = s by omega, show l - t + r = l + r - t by ring]
  ring


private def firstLeg (a b : V) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) : ℂ :=
  ∑ᶠ r : ℤ, ∑ᶠ s : ℤ, bc m r * bc n s * ∑ᶠ t : ℤ, sc l t *
    f (((B.field a)[[l + r - t]]) (((B.field b)[[s + t]]) x) ⊗ₜ[ℂ] y)

private def secondLeg (a b : V) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) : ℂ :=
  ∑ᶠ t : ℤ, sc l t * f (x ⊗ₜ[ℂ] ((C.field a)[[l + m - t]]) (((C.field b)[[n + t]]) y))

private def localRight (a b : V) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (x : M) (y : N) : ℂ :=
  ∑ᶠ r : ℤ, ∑ᶠ t : ℤ, bc m (r - t) * sc l t *
    ∑ᶠ j : ℕ, rightTerm C b n (l - t) f (((B.field a)[[r]]) x) y j

private theorem split_reversed_last (a b : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    (∑ᶠ i : ℤ, sc l i * coproductDual B C a (l + m - i) f
      (x ⊗ₜ[ℂ] ((C.field b)[[n + i]]) y)) =
      (-1 : ℂ) ^ l * localRight B C a b l m n f x y + secondLeg C a b l m n f x y := by
  rw [show (-1 : ℂ) ^ l * localRight B C a b l m n f x y =
      (∑ᶠ i : ℤ, sc l i * f (translatedMode B a (l + m - i) x ⊗ₜ[ℂ]
        ((C.field b)[[n + i]]) y)) from mixed_slice B C a b l m n f x y]
  have hs (g : ℤ → N → ℂ) (hg : ∀ i, g i 0 = 0) :
      (fun i : ℤ ↦ sc l i * g i (((C.field b)[[n + i]]) y)).HasFiniteSupport := by
    obtain ⟨K, hK⟩ := (C.field b).exists_forall_ncoeff_apply_eq_zero y
    apply finite_of_interval ((K : ℤ) - n)
    intro i hi
    rcases hi with hi | hi
    · simp [localizationSigned, b_neg hi]
    · rw [hK (n + i) (by omega), hg i, mul_zero]
  unfold secondLeg
  rw [← finsum_add_distrib
    (hs (fun i w ↦ f (translatedMode B a (l + m - i) x ⊗ₜ[ℂ] w)) (by simp))
    (hs (fun i w ↦ f (x ⊗ₜ[ℂ] ((C.field a)[[l + m - i]]) w)) (by simp))]
  exact finsum_congr fun i ↦ by rw [coproductDual_apply_tmul, mul_add]

private theorem split_reversed_product (a b : V) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (hf : FullRhoCompatibility B C f) (htr : RhoTruncated B C a f) (x : M) (y : N) :
    (∑ᶠ i : ℤ, sc l i * coproductDual B C b (n + i)
      (coproductDual B C a (l + m - i) f) (x ⊗ₜ[ℂ] y)) =
    firstLeg B a b l m n f x y + localRight B C b a l n m f x y +
      (-1 : ℂ) ^ l * localRight B C a b l m n f x y + secondLeg C a b l m n f x y := by
  rw [localize_reversed_product B C a b m n l f hf htr]
  let L (s t : ℤ) := bc n (s - t) * sc l t *
    ∑ᶠ j : ℕ, leftTerm B a m (l - t) f (((B.field b)[[s]]) x) y j
  let R (s t : ℤ) := bc n (s - t) * sc l t *
    ∑ᶠ j : ℕ, rightTerm C a m (l - t) f (((B.field b)[[s]]) x) y j
  obtain ⟨D, hD⟩ := (B.field b).exists_forall_ncoeff_apply_eq_zero x
  have hz (s t : ℤ) (h : s < 0 ∨ (D : ℤ) < s ∨ t < 0 ∨ s < t) :
      L s t = 0 ∧ R s t = 0 := by
    rcases lt_or_ge t 0 with ht | ht
    · simp [L, R, localizationSigned, b_neg ht]
    rcases lt_or_ge s t with hst | hst
    · simp [L, R, b_neg (show s - t < 0 by omega)]
    have hs := hD s (by omega)
    simp [L, R, hs, leftTerm, rightTerm]
  have hlocal : (∑ᶠ s, ∑ᶠ t, (L s t + R s t)) =
      (∑ᶠ s, ∑ᶠ t, L s t) + ∑ᶠ s, ∑ᶠ t, R s t := by
    have hadd (s : ℤ) : (∑ᶠ t, (L s t + R s t)) = (∑ᶠ t, L s t) + ∑ᶠ t, R s t :=
      finsum_add_distrib (finite_of_interval s fun t ht ↦ (hz s t (by omega)).1)
        (finite_of_interval s fun t ht ↦ (hz s t (by omega)).2)
    rw [finsum_congr hadd, finsum_add_distrib
      (finite_of_interval D fun s hs ↦ finsum_eq_zero_of_forall_eq_zero fun t ↦ (hz s t (by omega)).1)
      (finite_of_interval D fun s hs ↦ finsum_eq_zero_of_forall_eq_zero fun t ↦ (hz s t (by omega)).2)]
  simp only [mul_add]
  change (∑ᶠ s, ∑ᶠ t, (L s t + R s t)) +
    (∑ᶠ i : ℤ, sc l i * coproductDual B C a (l + m - i) f
      (x ⊗ₜ[ℂ] ((C.field b)[[n + i]]) y)) = _
  rw [hlocal]
  have hleft : (∑ᶠ s, ∑ᶠ t, L s t) = firstLeg B a b l m n f x y :=
    reindex_left_slice B a b l m n f x y
  rw [hleft, split_reversed_last B C a b l m n f x y]
  change firstLeg B a b l m n f x y + localRight B C b a l n m f x y +
    ((-1 : ℂ) ^ l * localRight B C a b l m n f x y + secondLeg C a b l m n f x y) = _
  ring


private theorem second_leg_borcherds (a b : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    secondLeg C a b l m n f x y - (-1 : ℂ) ^ l * secondLeg C b a l n m f x y =
    ∑ᶠ i : ℤ, bc m i * f (x ⊗ₜ[ℂ]
      ((C.field (((A.field a)[[l + i]]) b))[[m + n - i]]) y) := by
  let φ := f.comp (TensorProduct.mk ℂ M N x)
  have h := paired_module_jacobi C a b l m n y φ
  obtain ⟨Ka, hKa⟩ := (C.field a).exists_forall_ncoeff_apply_eq_zero y
  obtain ⟨Kb, hKb⟩ := (C.field b).exists_forall_ncoeff_apply_eq_zero y
  have hs (c d : V) (p q K : ℤ) (hK : ∀ j : ℤ, K ≤ j → ((C.field d)[[j]]) y = 0) :
      (fun i ↦ sc l i * φ (((C.field c)[[l + p - i]]) (((C.field d)[[q + i]]) y))).HasFiniteSupport := by
    apply finite_of_interval (K - q)
    intro i hi
    rcases hi with hi | hi
    · simp [localizationSigned, b_neg hi]
    · simp [hK (q + i) (by omega)]
  have hs0 := hs a b m n Kb hKb
  have hs1 : (fun i : ℤ ↦ (-1 : ℂ) ^ l * (sc l i *
      φ (((C.field b)[[l + n - i]]) (((C.field a)[[m + i]]) y)))).HasFiniteSupport := by
    exact (hs b a n m Ka hKa).subset fun i hi hn ↦ hi (by simp only [hn, mul_zero])
  unfold secondLeg
  change (∑ᶠ i : ℤ, sc l i * φ (((C.field a)[[l + m - i]]) (((C.field b)[[n + i]]) y))) -
      (-1 : ℂ) ^ l * (∑ᶠ i : ℤ, sc l i * φ (((C.field b)[[l + n - i]]) (((C.field a)[[m + i]]) y))) =
      ∑ᶠ i : ℤ, bc m i * φ (((C.field (((A.field a)[[l + i]]) b))[[m + n - i]]) y)
  rw [mul_finsum, ← finsum_sub_distrib hs0 hs1, ← h]
  exact finsum_congr fun i ↦ by ring

private theorem rhs_reversed_product (a b : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (x : M) (y : N) :
    (∑ᶠ i : ℤ, bc m i * coproductDual B C (((A.field a)[[l + i]]) b) (m + n - i) f
      (x ⊗ₜ[ℂ] y)) =
      (∑ᶠ i : ℤ, bc m i * ∑ᶠ s : ℤ, bc (m + n - i) s *
        f (((B.field (((A.field a)[[l + i]]) b))[[s]]) x ⊗ₜ[ℂ] y)) +
      (∑ᶠ i : ℤ, bc m i * f (x ⊗ₜ[ℂ] ((C.field (((A.field a)[[l + i]]) b))[[m + n - i]]) y)) := by
  obtain ⟨K, hK⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  have hs (g : ℤ → V → ℂ) (hg : ∀ i, g i 0 = 0) :
      (fun i ↦ bc m i * g i (((A.field a)[[l + i]]) b)).HasFiniteSupport := by
    apply finite_of_interval ((K : ℤ) - l)
    intro i hi
    rcases hi with hi | hi
    · simp [b_neg hi]
    · simp [hK (l + i) (by omega), hg]
  have ht (i : ℤ) := translated_first_sum B (((A.field a)[[l + i]]) b) (m + n - i) f x y
  simp only [← ht]
  rw [← finsum_add_distrib
    (hs (fun i c ↦ f (translatedMode B c (m + n - i) x ⊗ₜ[ℂ] y)) (fun i ↦ by
      have hz : translatedMode B (0 : V) (m + n - i) = 0 := by
        simpa using translatedMode_smul_state B (0 : ℂ) (0 : V) (m + n - i)
      simp [hz]))
    (hs (fun i c ↦ f (x ⊗ₜ[ℂ] ((C.field c)[[m + n - i]]) y)) (by simp))]
  exact finsum_congr fun i ↦ by rw [coproductDual_apply_tmul, mul_add]

private theorem signed_square (l : ℤ) : (-1 : ℂ) ^ l * (-1 : ℂ) ^ l = 1 := by
  rw [← zpow_add₀ (by norm_num), ← two_mul, zpow_mul]
  norm_num

/-- The reversed Jacobi identity for the actual raw coproduct, evaluated on a pure tensor.
Both products and the iterate have all integer mode indices. -/
theorem raw_reversed_jacobi_tmul (a b : V) (l m n : ℤ)
    (f : Module.Dual ℂ (M ⊗[ℂ] N)) (hf : FullRhoCompatibility B C f)
    (ha : RhoTruncated B C a f) (hb : RhoTruncated B C b f) (x : M) (y : N) :
    (∑ᶠ i : ℤ, sc l i * coproductDual B C b (n + i)
      (coproductDual B C a (l + m - i) f) (x ⊗ₜ[ℂ] y)) -
      (-1 : ℂ) ^ l * (∑ᶠ i : ℤ, sc l i * coproductDual B C a (m + i)
        (coproductDual B C b (l + n - i) f) (x ⊗ₜ[ℂ] y)) =
    ∑ᶠ i : ℤ, bc m i * coproductDual B C (((A.field a)[[l + i]]) b) (m + n - i) f (x ⊗ₜ[ℂ] y) := by
  rw [split_reversed_product B C a b l m n f hf ha x y,
    split_reversed_product B C b a l n m f hf hb x y,
    rhs_reversed_product B C a b l m n f x y]
  have h₁ : firstLeg B a b l m n f x y - (-1 : ℂ) ^ l * firstLeg B b a l n m f x y =
      ∑ᶠ i : ℤ, bc m i * ∑ᶠ s : ℤ, bc (m + n - i) s *
        f (((B.field (((A.field a)[[l + i]]) b))[[s]]) x ⊗ₜ[ℂ] y) :=
    weighted_first_leg B a b l m n f x y
  have h₂ := second_leg_borcherds C a b l m n f x y
  linear_combination h₁ + h₂ - localRight B C b a l n m f x y * signed_square l


/-- The raw reversed Borcherds identity as an equality in the full algebraic tensor dual. -/
theorem raw_reversed_jacobi (a b : V) (l m n : ℤ) (f : Module.Dual ℂ (M ⊗[ℂ] N))
    (hf : FullRhoCompatibility B C f) (ha : RhoTruncated B C a f) (hb : RhoTruncated B C b f) :
    (∑ᶠ i : ℤ, sc l i • (coproductDual B C b (n + i) (coproductDual B C a (l + m - i) f) -
      (-1 : ℂ) ^ l • coproductDual B C a (m + i) (coproductDual B C b (l + n - i) f))) =
    ∑ᶠ i : ℤ, bc m i • coproductDual B C (((A.field a)[[l + i]]) b) (m + n - i) f := by
  obtain ⟨P, hP⟩ := ha
  obtain ⟨Q, hQ⟩ := hb
  obtain ⟨K, hK⟩ := (A.field a).exists_forall_ncoeff_apply_eq_zero b
  let U (i : ℤ) := sc l i • coproductDual B C b (n + i) (coproductDual B C a (l + m - i) f)
  let W (i : ℤ) := sc l i • coproductDual B C a (m + i) (coproductDual B C b (l + n - i) f)
  let X (i : ℤ) := bc m i • coproductDual B C (((A.field a)[[l + i]]) b) (m + n - i) f
  have hU : U.HasFiniteSupport := finite_of_interval (l + m - P) fun i hi ↦ by
    rcases hi with hi | hi
    · simp [U, localizationSigned, b_neg hi]
    · simp [U, hP (l + m - i) (by omega)]
  have hW : W.HasFiniteSupport := finite_of_interval (l + n - Q) fun i hi ↦ by
    rcases hi with hi | hi
    · simp [W, localizationSigned, b_neg hi]
    · simp [W, hQ (l + n - i) (by omega)]
  have hX : X.HasFiniteSupport := finite_of_interval ((K : ℤ) - l) fun i hi ↦ by
    rcases hi with hi | hi
    · simp [X, b_neg hi]
    · simp [X, hK (l + i) (by omega)]
  have hscaled : (fun i ↦ (-1 : ℂ) ^ l • W i).HasFiniteSupport :=
    hW.subset fun i hi hzero ↦ hi (by simp [hzero])
  have hsplit : (∑ᶠ i : ℤ, sc l i • (coproductDual B C b (n + i)
        (coproductDual B C a (l + m - i) f) -
      (-1 : ℂ) ^ l • coproductDual B C a (m + i) (coproductDual B C b (l + n - i) f))) =
      (∑ᶠ i, (U i - (-1 : ℂ) ^ l • W i)) := by
    refine finsum_congr fun i ↦ ?_
    simp only [U, W, smul_sub, smul_comm (sc l i) ((-1 : ℂ) ^ l)]
  rw [hsplit, finsum_sub_distrib hU hscaled, ← smul_finsum' _ hW]
  apply TensorProduct.ext'
  intro x y
  let ev : Module.Dual ℂ (M ⊗[ℂ] N) →+ ℂ := {
    toFun g := g (x ⊗ₜ[ℂ] y)
    map_zero' := rfl
    map_add' _ _ := rfl }
  change ev ((∑ᶠ i, U i) - (-1 : ℂ) ^ l • (∑ᶠ i, W i)) = ev (∑ᶠ i, X i)
  have hev (c : ℂ) (g : Module.Dual ℂ (M ⊗[ℂ] N)) : ev (c • g) = c * ev g := rfl
  rw [map_sub, hev, ev.map_finsum hU, ev.map_finsum hW, ev.map_finsum hX]
  exact raw_reversed_jacobi_tmul B C a b l m n f hf ⟨P, hP⟩ ⟨Q, hQ⟩ x y

end Reindexing

end TauCeti.VertexOperator.P1

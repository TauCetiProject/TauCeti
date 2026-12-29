/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.Coxeter.Bruhat.Basic
public import TauCeti.LinearAlgebra.Matrix.Cartan.Realization.Weyl.RealCoroot

/-!
# Real reflections in parabolic Bruhat order

Let `λ` be dominant and let `J` be the set of simple coroots on which it vanishes. In the
Bruhat order on minimal representatives of `W / W_J`, the sign of `(w • λ)(β^∨)` determines
whether reflection in a positive real root `β` moves the coset up, down, or fixes it.
Every descending cover is realized by such a reflection with negative pairing. This gives
the order and sign tests for chains of slopes in the Lakshmibai–Seshadri path model.

The argument uses `CartanRealization.inversionSet_inv_prod` and the monotonicity of the parabolic
projection. The finite root-pairing version in
`TauCeti.LinearAlgebra.RootSystem.Weyl.ParabolicQuotient` uses the same passage from inversions to
cosets. Here the Weyl group may be infinite.
-/

public section

open Module

namespace TauCeti.CartanRealization

variable {I K H : Type*} [DecidableEq I] [Field K] [AddCommGroup H] [Module K H]
  {A : Matrix I I ℤ} (R : CartanRealization (A.map (Int.cast : ℤ → K)) H)
  (hdiag : ∀ i, A i i = 2) (hoff : ∀ i j, i ≠ j → A i j ≤ 0)
  (hzero : ∀ i j, A i j = 0 ↔ A j i = 0)

local notation "W" => R.weylGroup (diag_map_intCast hdiag)
local notation "Φ" => R.realRoots (diag_map_intCast hdiag)
local notation "ν" => R.realCoroot (diag_map_intCast hdiag)
local notation "cs" => R.weylCoxeterSystem hdiag hoff hzero

omit [DecidableEq I] in
/-- Reflection in a real root fixes a weight exactly when its pairing with the coroot is zero. -/
@[simp]
theorem realReflection_smul_eq_self_iff {β : Dual K H} (hβ : β ∈ Φ) (μ : Dual K H) :
    R.realReflection hβ • μ = μ ↔ μ (ν β) = 0 := by
  rw [R.realReflection_smul hβ, sub_eq_self, smul_eq_zero]
  simp [R.ne_zero_of_mem_realRoots _ hβ]

omit [DecidableEq I] in
/-- A real reflection negates the pairing with its own coroot. -/
@[simp]
theorem realReflection_smul_apply_realCoroot {β : Dual K H} (hβ : β ∈ Φ) (μ : Dual K H) :
    (R.realReflection hβ • μ) (ν β) = -μ (ν β) := by
  rw [weylGroup_smul_def, R.weylGroup_apply_apply, realReflection_inv,
    ambientAction_realReflection_realCoroot, map_neg]

section Inversions

variable [CharZero K]

/-- A real root of a realization gives a reflection of its Coxeter system. -/
theorem isReflection_realReflection {β : Dual K H} (hβ : β ∈ Φ) :
    (cs).IsReflection (R.realReflection hβ) := by
  obtain ⟨v, i, rfl⟩ := mem_realRoots_iff.mp hβ
  refine ⟨v, i, ?_⟩
  rw [R.realReflection_eq_mul_weylSimple_mul_inv hdiag hoff hzero, weylCoxeterSystem_simple]

/-- If a positive real root is inverted by `w⁻¹`, reflecting `w` on the left moves one step
down the Bruhat graph. A step can decrease the length by more than one. -/
theorem bruhatStep_realReflection_mul_of_mem_inversionSet_inv {w : W} {β : Dual K H}
    (hβ : β ∈ Φ) (hinv : β ∈ R.inversionSet (diag_map_intCast hdiag) w⁻¹) :
    (cs).BruhatStep (R.realReflection hβ * w) w := by
  obtain ⟨ω, hω, rfl⟩ := (cs).exists_isReduced w
  have hlen := hω.eq
  rw [weylCoxeterSystem_length, weylCoxeterSystem_wordProd] at hlen
  rw [weylCoxeterSystem_wordProd, R.inversionSet_inv_prod hdiag hoff hzero hlen] at hinv
  obtain ⟨l, i, r, rfl, hroot⟩ := hinv
  subst β
  have href : R.realReflection hβ = (cs).wordProd l * (cs).simple i * ((cs).wordProd l)⁻¹ := by
    rw [R.realReflection_eq_mul_weylSimple_mul_inv hdiag hoff hzero,
      weylCoxeterSystem_wordProd, weylCoxeterSystem_simple]
  refine (cs).bruhatStep_iff.mpr
    ⟨R.realReflection hβ, R.isReflection_realReflection hdiag hoff hzero hβ, ?_, ?_⟩
  · rw [← mul_assoc, realReflection_mul_self, one_mul]
  · -- Multiplication by the conjugate deletes the indicated letter of the reduced word.
    have hdel : R.realReflection hβ * (cs).wordProd (l ++ i :: r) = (cs).wordProd (l ++ r) := by
      rw [href, (cs).wordProd_append, (cs).wordProd_cons, (cs).wordProd_append]
      simp only [mul_assoc, inv_mul_cancel_left, (cs).simple_mul_simple_cancel_left]
    rw [hdel, hω.eq]
    exact ((cs).length_wordProd_le _).trans_lt (by simp)

end Inversions

attribute [local instance] IsOrderedRing.toCharZero

variable {lam β : Dual K H}

local notation "J" => (Set.ofPred (fun i : I ↦ lam (R.coroot i) = 0))

section PartialOrder

variable [PartialOrder K] [IsOrderedRing K]

/-- Two elements of the Weyl group have the same minimal representative modulo the wall parabolic
of a dominant weight exactly when their translates of the weight coincide. -/
theorem minimalCosetRep_eq_iff_smul_eq (hlam : R.IsDominant lam) (u v : W) :
    (cs).minimalCosetRep J u = (cs).minimalCosetRep J v ↔ u • lam = v • lam := by
  rw [(cs).minimalCosetRep_eq_minimalCosetRep_iff, R.parabolic_eq_stabilizer hdiag hoff hzero hlam,
    MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff, eq_comm]

/-- A negative pairing with a positive real coroot gives a descending step in the Bruhat graph. -/
theorem bruhatStep_realReflection_mul_of_apply_realCoroot_neg {w : W}
    (hlam : R.IsDominant lam) (hβ : β ∈ Φ) (hpos : β ∈ R.posRootCone) (hneg : (w • lam) (ν β) < 0) :
    (cs).BruhatStep (R.realReflection hβ * w) w := by
  have hw : R.IsDominant (w⁻¹ • (w • lam)) := by simpa using hlam
  exact R.bruhatStep_realReflection_mul_of_mem_inversionSet_inv hdiag hoff hzero hβ
    (R.setOf_apply_realCoroot_neg_subset_inversionSet hdiag hoff hzero hw ⟨hβ, hpos, hneg⟩)

/-- Reflection in a real root preserves the coset of `w` exactly when the translated weight
vanishes on the real coroot. -/
theorem minimalCosetRep_realReflection_mul_eq_iff {w : W}
    (hlam : R.IsDominant lam) (hβ : β ∈ Φ) :
    (cs).minimalCosetRep J (R.realReflection hβ * w) = (cs).minimalCosetRep J w ↔
      (w • lam) (ν β) = 0 := by
  rw [R.minimalCosetRep_eq_iff_smul_eq hdiag hoff hzero hlam, mul_smul,
    R.realReflection_smul_eq_self_iff hdiag hβ]

private theorem bruhatLE_minimalCosetRep_realReflection_mul_of_neg {w : W}
    (hlam : R.IsDominant lam) (hβ : β ∈ Φ) (hpos : β ∈ R.posRootCone) (hneg : (w • lam) (ν β) < 0) :
    (cs).BruhatLE ((cs).minimalCosetRep J (R.realReflection hβ * w)) ((cs).minimalCosetRep J w) :=
  (R.bruhatStep_realReflection_mul_of_apply_realCoroot_neg hdiag hoff hzero hlam hβ hpos
    hneg).bruhatLE.minimalCosetRep J

end PartialOrder

variable [LinearOrder K] [IsStrictOrderedRing K]

/-- The sign test for decreasing parabolic Bruhat order. Reflecting the coset of `w` in a
positive real root strictly decreases it exactly when the real coroot pairs negatively with
the translated weight. The element `w` can be any representative. -/
theorem bruhatLE_and_ne_minimalCosetRep_realReflection_mul_iff_neg {w : W}
    (hlam : R.IsDominant lam) (hβ : β ∈ Φ) (hpos : β ∈ R.posRootCone) :
    (cs).BruhatLE ((cs).minimalCosetRep J (R.realReflection hβ * w)) ((cs).minimalCosetRep J w) ∧
      (cs).minimalCosetRep J (R.realReflection hβ * w) ≠ (cs).minimalCosetRep J w ↔
      (w • lam) (ν β) < 0 := by
  have heq := R.minimalCosetRep_realReflection_mul_eq_iff hdiag hoff hzero (w := w) hlam hβ
  refine ⟨fun ⟨hle, hne⟩ ↦ lt_of_not_ge fun hnonneg ↦ ?_, fun hn ↦
    ⟨R.bruhatLE_minimalCosetRep_realReflection_mul_of_neg hdiag hoff hzero hlam hβ hpos hn,
      fun h ↦ hn.ne (heq.mp h)⟩⟩
  rcases hnonneg.eq_or_lt with hz | hp
  · exact hne (heq.mpr hz.symm)
  · have hn : ((R.realReflection hβ * w) • lam) (ν β) < 0 := by
      simpa only [mul_smul, R.realReflection_smul_apply_realCoroot hdiag hβ, neg_neg_iff_pos]
        using hp
    have hle' := R.bruhatLE_minimalCosetRep_realReflection_mul_of_neg hdiag hoff hzero
      hlam hβ hpos hn
    rw [← mul_assoc, realReflection_mul_self, one_mul] at hle'
    exact hne (hle.antisymm hle')

/-- The sign test for increasing parabolic Bruhat order. Reflecting the coset of `w` in a
positive real root strictly increases it exactly when the pairing is positive. -/
theorem bruhatLE_and_ne_minimalCosetRep_realReflection_mul_iff_pos {w : W}
    (hlam : R.IsDominant lam) (hβ : β ∈ Φ) (hpos : β ∈ R.posRootCone) :
    (cs).BruhatLE ((cs).minimalCosetRep J w) ((cs).minimalCosetRep J (R.realReflection hβ * w)) ∧
      (cs).minimalCosetRep J w ≠ (cs).minimalCosetRep J (R.realReflection hβ * w) ↔
      0 < (w • lam) (ν β) := by
  have h := R.bruhatLE_and_ne_minimalCosetRep_realReflection_mul_iff_neg hdiag hoff hzero
    (w := R.realReflection hβ * w) hlam hβ hpos
  rwa [← mul_assoc, realReflection_mul_self, one_mul, mul_smul,
    R.realReflection_smul_apply_realCoroot hdiag hβ, neg_neg_iff_pos] at h

/-- Every descending cover in the parabolic Bruhat order of a dominant weight is realized
by a positive real root with negative pairing at the upper orbit weight. -/
theorem exists_realReflection_of_parabolicCovBy {u v : W}
    (hlam : R.IsDominant lam) (h : (cs).MinimalCosetRepCovBy J v u) :
    ∃ β : Dual K H, ∃ hβ : β ∈ Φ, β ∈ R.posRootCone ∧
      v = (cs).minimalCosetRep J (R.realReflection hβ * u) ∧ (u • lam) (ν β) < 0 := by
  obtain ⟨t, ht, _, hmem⟩ := h.exists_isReflection
  have hv : v = (cs).minimalCosetRep J (t * u) := (cs).eq_minimalCosetRep_iff.mpr
    ⟨h.isMinimalCosetRep_left, by simpa only [mul_inv_rev, inv_inv] using inv_mem hmem⟩
  obtain ⟨w, i, rfl⟩ := ht
  let γ := w • R.root i
  have hγ : γ ∈ Φ := mem_realRoots_iff.mpr ⟨w, i, rfl⟩
  have ht : R.realReflection hγ = w * (cs).simple i * w⁻¹ := by
    rw [R.realReflection_eq_mul_weylSimple_mul_inv hdiag hoff hzero, weylCoxeterSystem_simple]
  obtain ⟨β, hβ, hpos, href⟩ : ∃ β : Dual K H, ∃ hβ : β ∈ Φ, β ∈ R.posRootCone ∧
      R.realReflection hβ = R.realReflection hγ := by
    rcases R.mem_posRootCone_or_neg_mem_posRootCone_of_mem_realRoots hdiag hoff hzero hγ with
      hp | hn
    · exact ⟨γ, hγ, hp, rfl⟩
    · exact ⟨-γ, (R.neg_mem_realRoots_iff _).mpr hγ, hn, R.realReflection_neg hdiag hoff hzero hγ⟩
  rw [← ht, ← href] at hv
  refine ⟨β, hβ, hpos, hv, ?_⟩
  apply (R.bruhatLE_and_ne_minimalCosetRep_realReflection_mul_iff_neg hdiag hoff hzero
    hlam hβ hpos).mp
  rw [← hv, h.isMinimalCosetRep_right.minimalCosetRep_eq (cs)]
  exact ⟨h.bruhatLE, h.ne⟩

end TauCeti.CartanRealization

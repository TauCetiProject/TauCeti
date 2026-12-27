/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.ConjAct
public import TauCeti.GroupTheory.GroupAction.Stabilizer.Basic

/-!
# Conjugators between two elements or two families

Given one conjugator, the centralizer parametrizes all the others. For two elements this is
`TauCeti.centralizerEquivConjugators`. For two families `f g : ι → H`, a conjugator conjugates
`f i` to `g i` for every `i`, and the centralizer of the range of `f` parametrizes the conjugators
(`TauCeti.centralizerRangeEquivConjugators`).
-/

public section

namespace TauCeti

open ConjAct

variable {H : Type*} [Group H] {x y w : H}

/-- The centralizer is the stabilizer of the element for the conjugation action. -/
def centralizerEquivStabilizer (x : H) :
    Subgroup.centralizer {x} ≃* MulAction.stabilizer (ConjAct H) x where
  toEquiv := toConjAct.toEquiv.subtypeEquiv fun u ↦ by
    rw [Subgroup.centralizer_eq_comap_stabilizer]
    -- Membership in the comap uses the same underlying function as the equivalence.
    exact Iff.rfl
  map_mul' u v := Subtype.ext (map_mul toConjAct u.val v.val)

@[simp]
theorem ofConjAct_centralizerEquivStabilizer_apply (x : H) (u : Subgroup.centralizer {x}) :
    ofConjAct (centralizerEquivStabilizer x u).val = u.val :=
  ofConjAct_toConjAct _

@[simp]
theorem coe_centralizerEquivStabilizer_symm_apply (x : H)
    (u : MulAction.stabilizer (ConjAct H) x) :
    ((centralizerEquivStabilizer x).symm u).val = ofConjAct u.val :=
  by
    rw [← ofConjAct_centralizerEquivStabilizer_apply x ((centralizerEquivStabilizer x).symm u),
      MulEquiv.apply_symm_apply]

/-- An element conjugating `x` to `w` identifies the centralizer of `x` with all such elements. -/
def centralizerEquivConjugators (h : y * x * y⁻¹ = w) :
    Subgroup.centralizer {x} ≃ {z : H // z * x * z⁻¹ = w} :=
  (centralizerEquivStabilizer x).toEquiv.trans <|
    (MulAction.stabilizerEquivTransporter
      (show toConjAct y • x = w by rw [toConjAct_smul, h])).trans
      (toConjAct.toEquiv.subtypeEquiv fun z ↦ by simp [toConjAct_smul]).symm

@[simp]
theorem coe_centralizerEquivConjugators_apply (h : y * x * y⁻¹ = w)
    (u : Subgroup.centralizer {x}) :
    (centralizerEquivConjugators h u : H) = y * u.val := by
  have he := congrArg ofConjAct (MulAction.coe_stabilizerEquivTransporter_apply
    (show toConjAct y • x = w by rw [toConjAct_smul, h]) (centralizerEquivStabilizer x u))
  rw [map_mul, ofConjAct_toConjAct, ofConjAct_centralizerEquivStabilizer_apply] at he
  -- The final subtype equivalence applies ofConjAct to the transporter.
  exact he

@[simp]
theorem coe_centralizerEquivConjugators_symm_apply (h : y * x * y⁻¹ = w)
    (z : {z : H // z * x * z⁻¹ = w}) :
    ((centralizerEquivConjugators h).symm z).val = y⁻¹ * z.val := by
  have he := coe_centralizerEquivConjugators_apply h ((centralizerEquivConjugators h).symm z)
  rw [Equiv.apply_symm_apply] at he
  exact (inv_mul_eq_iff_eq_mul.mpr he).symm

section Family

variable {ι : Sort*} {f g : ι → H}

/-- Let `y` conjugate `f i` to `g i` for every `i`. Then `y * u` does the same if and only if `u`
centralizes the range of `f`. -/
theorem forall_mul_conj_eq_iff_mem_centralizer_range (h : ∀ i, y * f i * y⁻¹ = g i) (u : H) :
    (∀ i, y * u * f i * (y * u)⁻¹ = g i) ↔ u ∈ Subgroup.centralizer (Set.range f) := by
  simp only [Subgroup.mem_centralizer_iff, Set.forall_mem_range]
  refine forall_congr' fun i ↦ ?_
  have hu : y * u * f i * (y * u)⁻¹ = y * (u * f i * u⁻¹) * y⁻¹ :=
    mul_smul (toConjAct y) (toConjAct u) (f i)
  rw [hu, ← h i, mul_left_inj, mul_right_inj, mul_inv_eq_iff_eq_mul]
  exact eq_comm

/-- If `y` conjugates `f i` to `g i` for every `i`, then `u ↦ y * u` identifies the centralizer of
the range of `f` with all elements that do so. -/
def centralizerRangeEquivConjugators (h : ∀ i, y * f i * y⁻¹ = g i) :
    Subgroup.centralizer (Set.range f) ≃ {z : H // ∀ i, z * f i * z⁻¹ = g i} :=
  (Equiv.mulLeft y).subtypeEquiv fun u ↦ by
    simpa only [Equiv.coe_mulLeft] using (forall_mul_conj_eq_iff_mem_centralizer_range h u).symm

@[simp]
theorem coe_centralizerRangeEquivConjugators_apply (h : ∀ i, y * f i * y⁻¹ = g i)
    (u : Subgroup.centralizer (Set.range f)) :
    (centralizerRangeEquivConjugators h u : H) = y * u := by
  simp only [centralizerRangeEquivConjugators, Equiv.subtypeEquiv_apply, Equiv.coe_mulLeft]

@[simp]
theorem coe_centralizerRangeEquivConjugators_symm_apply (h : ∀ i, y * f i * y⁻¹ = g i)
    (z : {z : H // ∀ i, z * f i * z⁻¹ = g i}) :
    ((centralizerRangeEquivConjugators h).symm z : H) = y⁻¹ * z := by
  simp only [centralizerRangeEquivConjugators, Equiv.subtypeEquiv_symm, Equiv.subtypeEquiv_apply,
    Equiv.mulLeft_symm_apply]

end Family

end TauCeti

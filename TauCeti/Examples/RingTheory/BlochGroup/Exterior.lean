/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.ZMod.UnitsCyclic
public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.Exterior

/-!
# Checks for the exterior Bloch group

Over `𝔽₅` the Bloch group is strictly smaller than the exterior Bloch group: the symbol `[3]` lies
in $\tilde{B}(\mathbb{F}_5) = P(\mathbb{F}_5)$ but not in `B(𝔽₅)`. Over an algebraically closed
field the two groups agree. Over `ℚ` the inversion symbol `[2] + [1/2]` does not lie in the
exterior Bloch group. So the extended five-term element `ξ(2, 1) = [2] + [1/2] - [1]` is not a cycle
of the boundary defining the projective exterior Bloch group.
-/

namespace TauCeti.ExteriorBlochGroupChecks

open antisymSquare

/-- Over `𝔽₅` the Bloch group is strictly smaller than the exterior Bloch group. The exterior Bloch
group is all of `P(𝔽₅)`, since `𝔽₅ˣ` is cyclic, while the symbol `[3]` is not in the Bloch group:
its boundary is the diagonal class `3 ∧ 3`, which is nonzero because `3` is not a square in
`𝔽₅`. -/
example : blochGroup (ZMod 5) < exteriorBlochGroup (ZMod 5) := by
  have : IsCyclic (ZMod 5)ˣ := ZMod.isCyclic_units_prime Nat.prime_five
  refine lt_of_le_of_ne (blochGroup_le_exteriorBlochGroup _) fun h ↦ ?_
  have h3 : preBlochSymbol (3 : ZMod 5) ∈ blochGroup (ZMod 5) := by
    rw [h, exteriorBlochGroup_eq_top]
    exact AddSubgroup.mem_top _
  obtain ⟨u, hu⟩ : ∃ u : (ZMod 5)ˣ, (u : ZMod 5) = 3 := ⟨⟨3, 2, by decide, by decide⟩, rfl⟩
  rw [mem_blochGroup, ← hu, preBloch.boundary_preBlochSymbol_coe (v := u) (by rw [hu]; decide),
    mk_ofMul_self_eq_zero_iff] at h3
  exact (by decide : ¬IsSquare (3 : ZMod 5)) (hu ▸ Units.isSquare_coe_iff.2 h3)

/-- Over an algebraically closed field, for instance `ℂ`, every unit is a square, so the exterior
Bloch group is the Bloch group. -/
example {K : Type*} [Field K] [IsAlgClosed K] : exteriorBlochGroup K = blochGroup K :=
  exteriorBlochGroup_eq_blochGroup fun _ ↦ Units.isSquare_coe_iff.1 (IsAlgClosed.isSquare _)

/-- Over `ℚ` the inversion symbol `⟨2⟩ = [2] + [1/2]` is not in the exterior Bloch group. Its
boundary is `2 ∧ (-2)` (`TauCeti.preBloch.boundary_preBlochInvSymbol`), and the alternating form
`(a, b) ↦ s(a) v₂(b) + v₂(a) s(b)` with values in `ZMod 2`, where `s` is the sign and `v₂` the
`2`-adic valuation, takes the value `1` on it. -/
public theorem preBlochInvSymbol_two_notMem_exteriorBlochGroup_rat :
    preBlochInvSymbol (2 : ℚ) ∉ exteriorBlochGroup ℚ := by
  let s : Additive ℚˣ →+ ZMod 2 :=
    AddMonoidHom.mk' (fun a ↦ if (a.toMul : ℚ) < 0 then 1 else 0) fun a b ↦ by
      rcases a.toMul.ne_zero.lt_or_gt with ha | ha <;>
        rcases b.toMul.ne_zero.lt_or_gt with hb | hb <;>
        simp [ha, hb, ha.not_gt, hb.not_gt, mul_neg_iff, CharTwo.add_self_eq_zero]
  let v : Additive ℚˣ →+ ZMod 2 :=
    AddMonoidHom.mk' (fun a ↦ (padicValRat 2 a.toMul : ZMod 2)) fun a b ↦ by
      simp [padicValRat.mul a.toMul.ne_zero b.toMul.ne_zero]
  let ω := (LinearMap.mul ℤ (ZMod 2)).compl₁₂ s.toIntLinearMap v.toIntLinearMap +
    (LinearMap.mul ℤ (ZMod 2)).compl₁₂ v.toIntLinearMap s.toIntLinearMap
  have hω_apply (a b : Additive ℚˣ) : ω a b = s a * v b + v a * s b := by
    simp only [ω, LinearMap.add_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      AddMonoidHom.coe_toIntLinearMap]
  have hω : ω.IsAlt := fun a ↦ by
    rw [hω_apply, mul_comm (v a)]
    exact CharTwo.add_self_eq_zero _
  obtain ⟨u, hu⟩ : ∃ u : ℚˣ, (u : ℚ) = 2 := ⟨Units.mk0 2 two_ne_zero, rfl⟩
  rw [← hu, mem_exteriorBlochGroup, preBloch.boundary_preBlochInvSymbol, toExterior_mk]
  intro h
  have h2 := congrArg (exteriorPower.alternatingMapLinearEquiv hω.toAlternatingMap) h
  simp only [exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
    LinearMap.IsAlt.toAlternatingMap_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_zero] at h2
  rw [hω_apply] at h2
  -- The signs of `2` and `-2` are `0` and `1`, and both have `2`-adic valuation `1`, so the left
  -- side of `h2` is `0 * 1 + 1 * 1 = 1`.
  have hv : padicValRat 2 2 = 1 := by simpa using padicValRat.self (p := 2) one_lt_two
  norm_num [s, v, hu, hv] at h2

/-- The inversion symbol at two has nonzero exterior boundary. Its second summand
has diagonal boundary, so the first summand already has nonzero exterior boundary. -/
public theorem preBlochSymbol_two_notMem_exteriorBlochGroup_rat :
    preBlochSymbol (2 : ℚ) ∉ exteriorBlochGroup ℚ := by
  intro h
  apply preBlochInvSymbol_two_notMem_exteriorBlochGroup_rat
  rw [preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv]
  refine add_mem h ?_
  rw [mem_exteriorBlochGroup, preBloch.boundary_preBlochSymbol_mk0 (by norm_num)
    (by norm_num)]
  have heq : Units.mk0 (1 - (2 : ℚ)⁻¹) (by norm_num) = Units.mk0 (2 : ℚ)⁻¹ (by norm_num) := by
    ext
    norm_num
  rw [heq, toExterior_mk_self]

/-- Over `ℚ` the extended five-term element of the admissible pair `(2, 1)` is not a cycle of the
boundary into the exterior square. So the relations of the extended pre-Bloch group are not
contained in the kernel of that boundary, and the projective exterior Bloch group is the quotient of
the kernel by its intersection with them. -/
example : ¬projFiveTermRelations ℚ ≤ (projExteriorBoundary ℚ).ker := fun h ↦ by
  have h21 := h (projFiveTerm_mem_projFiveTermRelations (X := ((2 : ℚ) : OnePoint ℚ))
    (Y := ((1 : ℚ) : OnePoint ℚ)) (isProjFiveTermAdmissible_iff.2 fun h ↦
      absurd (OnePoint.coe_injective h) (by norm_num)))
  rw [AddMonoidHom.mem_ker, projExteriorBoundary_projFiveTerm_one,
    ← mem_exteriorBlochGroup] at h21
  exact preBlochInvSymbol_two_notMem_exteriorBlochGroup_rat h21

end TauCeti.ExteriorBlochGroupChecks

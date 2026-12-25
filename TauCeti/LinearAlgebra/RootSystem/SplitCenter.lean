/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import Mathlib.Algebra.Module.Rat
public import TauCeti.LinearAlgebra.RootSystem.Basic
import Mathlib.Algebra.Module.Torsion.Free
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.Barycenter

/-!
# Extension from the split centre of a root datum

Apply this to the dual root datum of a real Levi. The weight lattice is
then the cocharacter lattice of the Levi. Its elements fixed by complex
conjugation and killed by all coroots are the cocharacters of the split
centre. To read the real part of the inducing exponent on an ambient
coroot, restrict the inducing weight to that centre and extend by zero
on the derived directions and the anti-invariant directions.

The lattice need not split as a direct sum. For a finite Weyl group and
an involution we express twice the group order times the extended value
as a sum, giving uniqueness for torsion-free targets. A rational vector
space as target also gives existence by division after applying the map.
-/

public section

namespace RootPairing

variable {ι X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
  (P : RootDatum ι X Y) (σ : P.Aut)

/-- The map `g` is invariant under `σ`, vanishes on roots and agrees with `f` on
the weights fixed by `σ` and killed by every coroot. -/
structure IsExtensionFromSplitCenter (f g : X →+ A) : Prop where
  invariant : ∀ x, g (σ • x) = g x
  apply_root : ∀ i, g (P.root i) = 0
  apply_eq_of_smul_eq_of_mem_corootKer : ∀ x, σ • x = x → x ∈ P.corootKer → g x = f x

namespace IsExtensionFromSplitCenter

variable {P σ} {f g h : X →+ A}

/-- Killing the roots implies invariance under the entire Weyl group. -/
theorem apply_weylGroup_smul (hg : P.IsExtensionFromSplitCenter σ f g)
    (w : P.weylGroup) (x : X) : g (w • x) = g x :=
  weylGroup.map_smul_of_forall_root_eq_zero g.toIntLinearMap hg.apply_root w x

/-- Twice the Weyl group order times the extended value is determined by `f`
on the sum of the orbit and its image under the involution. -/
theorem two_mul_card_nsmul_apply [Fintype P.weylGroup]
    (hg : P.IsExtensionFromSplitCenter σ f g) (hσ : σ * σ = 1) (x : X) :
    (2 * Fintype.card P.weylGroup) • g x =
      f ((∑ w : P.weylGroup, w • x) + σ • ∑ w : P.weylGroup, w • x) := by
  let y := ∑ w : P.weylGroup, w • x
  have hy : y ∈ P.corootKer := P.sum_weylGroup_smul_mem_corootKer x
  have hc : y + σ • y ∈ P.corootKer :=
    add_mem hy (σ.weightMap_mem_corootKer_iff.mpr hy)
  have he : σ • (y + σ • y) = y + σ • y := by
    rw [smul_add, ← mul_smul, hσ, one_smul, add_comm]
  have hv : g y = Fintype.card P.weylGroup • g x := by
    simp [y, map_sum, hg.apply_weylGroup_smul]
  rw [← hg.apply_eq_of_smul_eq_of_mem_corootKer _ he hc, map_add, hg.invariant, hv, mul_smul,
    two_nsmul]

variable [Finite P.weylGroup]

/-- With finite Weyl group and involution `σ`, two extensions from the split centre
to a torsion-free target coincide. -/
theorem unique [HasUniqueDiv A] (hg : P.IsExtensionFromSplitCenter σ f g)
    (hh : P.IsExtensionFromSplitCenter σ f h) (hσ : σ * σ = 1) : g = h := by
  let := Fintype.ofFinite P.weylGroup
  ext x
  exact nsmul_right_injective (mul_ne_zero (by decide : 2 ≠ (0 : ℕ)) Fintype.card_ne_zero)
    ((hg.two_mul_card_nsmul_apply hσ x).trans (hh.two_mul_card_nsmul_apply hσ x).symm)

/-- For a finite Weyl group, an involution `σ` and a rational vector space as target, the
restriction to the split centre has a unique extension invariant under `σ` and killing roots. -/
theorem existsUnique [Module ℚ A] (f : X →+ A) (hσ : σ * σ = 1) :
    ∃! g, P.IsExtensionFromSplitCenter σ f g := by
  let := Fintype.ofFinite P.weylGroup
  let := HasUniqueDiv.of_isTorsionFree ℚ A
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have h₂ : IsSMulRegular X (2 : ℤ) := by
    let := HasUniqueDiv.of_isTorsionFree ℤ X
    intro x y h
    apply nsmul_right_injective (by decide : 2 ≠ (0 : ℕ))
    simpa only [two_smul ℤ, two_nsmul] using h
  let n := Fintype.card P.weylGroup
  let t := f.comp P.weylGroupRootRep.norm.toAddMonoidHom
  have ht (x : X) : t x = f (∑ w : P.weylGroup, w • x) := by
    simp [t, weylGroupRootRep, Representation.norm_ofDistribMulAction_eq]
  let g : X →+ A :=
    ((2 * n : ℕ) : ℚ)⁻¹ • (t + t.comp (Equiv.weightHom P σ).toLinearMap.toAddMonoidHom)
  have eq (x : X) : g x = ((2 * n : ℕ) : ℚ)⁻¹ • (t x + t (σ • x)) := by
    simp only [g, AddMonoidHom.smul_apply, add_apply, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, LinearEquiv.coe_toLinearMap, Equiv.weightHom_apply_eq_smul]
  have hg : P.IsExtensionFromSplitCenter σ f g := by
    constructor
    · intro x
      rw [eq, eq, ← mul_smul, hσ, one_smul, add_comm]
    · intro i
      have he (j : ι) : t (P.root j) = 0 := by
        rw [ht, P.sum_weylGroup_smul_root_eq_zero h₂, map_zero]
      rw [eq, ← Equiv.root_indexEquiv_eq_smul, he, he, zero_add, smul_zero]
    · intro x hs hx
      have he : t x = n • f x := by
        rw [ht, map_sum]
        simp [weylGroup_smul_eq_self_of_mem_corootKer hx, n]
      have hn : ((2 * n : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) Fintype.card_ne_zero)
      rw [eq, hs, he, ← two_nsmul, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
        inv_smul_smul₀ hn]
  exact ⟨g, hg, fun h hh ↦ hh.unique hg hσ⟩

end IsExtensionFromSplitCenter

end RootPairing

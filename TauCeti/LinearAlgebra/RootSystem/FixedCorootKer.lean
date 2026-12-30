/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Rat
public import Mathlib.LinearAlgebra.FixedSubmodule
public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import TauCeti.LinearAlgebra.RootSystem.Basic
import Mathlib.Algebra.Module.Torsion.Free
import TauCeti.LinearAlgebra.RootSystem.HomInvariance
import TauCeti.LinearAlgebra.RootSystem.Weyl.Barycenter
import TauCeti.LinearAlgebra.RootSystem.Weyl.Transport

/-!
# Extending additive maps from the fixed part of the coroot kernel

For a root datum `P` and an automorphism `σ`, the submodule
`RootPairing.fixedCorootKer` consists of the weights fixed by `σ` and killed by every coroot.
`RootPairing.IsExtensionFromFixedCorootKer` says an additive map is invariant under `σ`,
kills the roots and restricts to the given map on that submodule.

For finite Weyl group and involutive `σ`, `IsExtensionFromFixedCorootKer.two_mul_card_nsmul_apply`
computes twice the Weyl group order times an extended value by evaluating the original
map on a symmetrized Weyl sum. Thus `IsExtensionFromFixedCorootKer.unique` gives uniqueness
for torsion-free targets. For rational vector spaces `IsExtensionFromFixedCorootKer.existsUnique`
also gives existence by dividing in the target.

For the dual root datum of a real Levi the weights are cocharacters of the Levi.
To read the real part of an inducing exponent on an ambient coroot, extend from
the split centre by zero on derived and anti-invariant directions.
-/

public section

namespace RootPairing

variable {ι X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
  (P : RootDatum ι X Y) (σ : P.Aut)

/-- The submodule of weights fixed by `σ` and killed by every coroot.
On the dual root datum of a real Levi this is the cocharacter lattice of its split centre. -/
noncomputable def fixedCorootKer : Submodule ℤ X :=
  LinearMap.fixedSubmodule σ.weightMap ⊓ P.corootKer

@[simp]
theorem mem_fixedCorootKer {x : X} :
    x ∈ P.fixedCorootKer σ ↔ σ • x = x ∧ x ∈ P.corootKer := by
  rw [fixedCorootKer, Submodule.mem_inf, LinearMap.mem_fixedSubmodule_iff,
    Equiv.weightMap_apply_eq_smul]

section Norm

variable [Fintype P.weylGroup]

/-- The sum of all Weyl translates, counted with multiplicity, plus its image under
the involution `σ`, valued in the fixed part of the coroot kernel. -/
noncomputable def fixedCorootKerNorm (hσ : σ * σ = 1) : X →+ P.fixedCorootKer σ :=
  let n := P.weylGroupRootRep.norm.toAddMonoidHom
  (n + σ.weightMap.toAddMonoidHom.comp n).codRestrict _ fun x ↦ by
    have h : n x ∈ P.corootKer := by
      simpa [n, weylGroupRootRep, Representation.norm_ofDistribMulAction_eq] using
        P.sum_weylGroup_smul_mem_corootKer x
    rw [add_apply, AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe σ.weightMap]
    refine (P.mem_fixedCorootKer σ).mpr ⟨?_, add_mem h (σ.weightMap_mem_corootKer_iff.mpr h)⟩
    rw [Equiv.weightMap_apply_eq_smul, smul_add, ← mul_smul, hσ, one_smul, add_comm]

variable {P σ}

theorem coe_fixedCorootKerNorm_apply (hσ : σ * σ = 1) (x : X) :
    (P.fixedCorootKerNorm σ hσ x : X) =
      (∑ w : P.weylGroup, w • x) + σ • ∑ w : P.weylGroup, w • x := by
  simp only [fixedCorootKerNorm, AddMonoidHom.codRestrict_apply, add_apply,
    AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, Equiv.weightMap_apply_eq_smul,
    weylGroupRootRep, Representation.norm_ofDistribMulAction_eq]

@[simp]
theorem fixedCorootKerNorm_smul (hσ : σ * σ = 1) (x : X) :
    P.fixedCorootKerNorm σ hσ (σ • x) = P.fixedCorootKerNorm σ hσ x := by
  have he : ∑ w : P.weylGroup, w • σ • x = σ • ∑ w : P.weylGroup, w • x := by
    rw [Finset.smul_sum, ← σ.weylGroupEquiv.sum_comp (fun w : P.weylGroup ↦ w • σ • x)]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simpa only [MulEquiv.toEquiv_eq_coe, MulEquiv.coe_toEquiv, Equiv.weightEquiv_apply,
      Equiv.weightMap_apply_eq_smul] using σ.weylGroupEquiv_smul w x
  apply Subtype.ext
  rw [coe_fixedCorootKerNorm_apply, coe_fixedCorootKerNorm_apply, he, ← mul_smul, hσ, one_smul,
    add_comm]

@[simp]
theorem fixedCorootKerNorm_root (hσ : σ * σ = 1) (i : ι) :
    P.fixedCorootKerNorm σ hσ (P.root i) = 0 := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  have h₂ : IsSMulRegular X (2 : ℤ) := .of_ne_zero two_ne_zero
  apply Subtype.ext
  rw [coe_fixedCorootKerNorm_apply, P.sum_weylGroup_smul_root_eq_zero h₂, smul_zero, zero_add,
    ZeroMemClass.coe_zero]

/-- The norm takes the same value throughout each Weyl orbit. -/
@[simp]
theorem fixedCorootKerNorm_weylGroup_smul (hσ : σ * σ = 1) (w : P.weylGroup) (x : X) :
    P.fixedCorootKerNorm σ hσ (w • x) = P.fixedCorootKerNorm σ hσ x := by
  simpa only [AddMonoidHom.coe_toIntLinearMap] using
    apply_weylGroup_smul_of_forall_apply_root_eq_zero (P.fixedCorootKerNorm σ hσ).toIntLinearMap
      (by simpa only [AddMonoidHom.coe_toIntLinearMap] using fixedCorootKerNorm_root hσ) w x

@[simp]
theorem fixedCorootKerNorm_coe (hσ : σ * σ = 1) (x : P.fixedCorootKer σ) :
    P.fixedCorootKerNorm σ hσ (x : X) = (2 * Fintype.card P.weylGroup) • x := by
  obtain ⟨hx, hc⟩ := (P.mem_fixedCorootKer σ).mp x.property
  apply Subtype.ext
  rw [coe_fixedCorootKerNorm_apply]
  simp [weylGroup_smul_eq_self_of_mem_corootKer hc, smul_comm σ, hx, mul_smul, two_nsmul]

end Norm

/-- The map `g` is invariant under `σ`, vanishes on roots and restricts to `f` on the
fixed part of the coroot kernel. -/
structure IsExtensionFromFixedCorootKer (f : P.fixedCorootKer σ →+ A) (g : X →+ A) : Prop where
  invariant : ∀ x, g (σ • x) = g x
  apply_root : ∀ i, g (P.root i) = 0
  apply_coe : ∀ x : P.fixedCorootKer σ, g x = f x

namespace IsExtensionFromFixedCorootKer

variable {P σ} {f : P.fixedCorootKer σ →+ A} {g h : X →+ A}

/-- Killing the roots implies invariance under the entire Weyl group. -/
theorem apply_weylGroup_smul (hg : P.IsExtensionFromFixedCorootKer σ f g)
    (w : P.weylGroup) (x : X) : g (w • x) = g x := by
  simpa only [AddMonoidHom.coe_toIntLinearMap] using
    apply_weylGroup_smul_of_forall_apply_root_eq_zero g.toIntLinearMap
      (by simpa only [AddMonoidHom.coe_toIntLinearMap] using hg.apply_root) w x

/-- For an involution `σ`, twice the Weyl group order times `g x` is `f` applied to
`s + σ • s`, where `s` sums all Weyl translates of `x` with multiplicity. -/
theorem two_mul_card_nsmul_apply [Fintype P.weylGroup]
    (hg : P.IsExtensionFromFixedCorootKer σ f g) (hσ : σ * σ = 1) (x : X) :
    (2 * Fintype.card P.weylGroup) • g x = f (P.fixedCorootKerNorm σ hσ x) := by
  rw [← hg.apply_coe, coe_fixedCorootKerNorm_apply, map_add, hg.invariant, mul_smul, two_nsmul]
  simp [map_sum, hg.apply_weylGroup_smul]

variable [Finite P.weylGroup]

/-- With finite Weyl group and involution `σ`, two extensions from the fixed part of the
coroot kernel to a torsion-free target coincide. -/
theorem unique [HasUniqueDiv A] (hg : P.IsExtensionFromFixedCorootKer σ f g)
    (hh : P.IsExtensionFromFixedCorootKer σ f h) (hσ : σ * σ = 1) : g = h := by
  let := Fintype.ofFinite P.weylGroup
  ext x
  exact nsmul_right_injective (mul_ne_zero (by decide : 2 ≠ (0 : ℕ)) Fintype.card_ne_zero)
    ((hg.two_mul_card_nsmul_apply hσ x).trans (hh.two_mul_card_nsmul_apply hσ x).symm)

/-- For a finite Weyl group, an involution `σ` and a rational vector space as target, a map
on the fixed part of the coroot kernel extends uniquely to an invariant map killing roots. -/
theorem existsUnique [Module ℚ A] (f : P.fixedCorootKer σ →+ A) (hσ : σ * σ = 1) :
    ∃! g, P.IsExtensionFromFixedCorootKer σ f g := by
  let := Fintype.ofFinite P.weylGroup
  let := HasUniqueDiv.of_isTorsionFree ℚ A
  let n := 2 * Fintype.card P.weylGroup
  let g := (n : ℚ)⁻¹ • f.comp (P.fixedCorootKerNorm σ hσ)
  have hg : P.IsExtensionFromFixedCorootKer σ f g := by
    constructor
    · intro x
      simp only [g, AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, fixedCorootKerNorm_smul]
    · intro i
      simp [g]
    · intro x
      have hn : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) Fintype.card_ne_zero)
      rw [AddMonoidHom.smul_apply, AddMonoidHom.comp_apply, fixedCorootKerNorm_coe, map_nsmul,
        ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]
  exact ⟨g, hg, fun h hh ↦ hh.unique hg hσ⟩

end IsExtensionFromFixedCorootKer

end RootPairing

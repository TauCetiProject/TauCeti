/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.WeylGroup
public import Mathlib.Algebra.Module.Rat
import Mathlib.Algebra.Module.Torsion.Free
import TauCeti.LinearAlgebra.RootSystem.Weyl.Group
import TauCeti.LinearAlgebra.RootSystem.Basic

/-!
# Extension from the split centre of a root datum

Apply this to the dual root datum of a real Levi. The weight lattice is
then the cocharacter lattice of the Levi. Its elements fixed by complex
conjugation and killed by all coroots are the cocharacters of the split
centre. To read the real part of the inducing exponent on an ambient
coroot, restrict the inducing weight to that centre and extend by zero
on the derived directions and the anti-invariant directions.

We work on the integral lattice, which need not split as a direct sum.
Averaging on the values gives existence and uniqueness without dividing
in the lattice.

See GaloisParametersForLAlgebraicRepresentations §4.2.
-/

public section

namespace RootPairing

variable {ι X Y A : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup A]
  (P : RootDatum ι X Y) (σ : P.Aut)

/-- An extension of the restriction of `f` to the split centre. Its
invariance under the involution and vanishing on roots specify how to
extend it to the rest of the lattice. Use the dual root datum when
the arguments are cocharacters. -/
structure IsSplitCentralExtension (f g : X →+ A) : Prop where
  invariant : ∀ x, g (σ • x) = g x
  root : ∀ i, g (P.root i) = 0
  central : ∀ x, σ • x = x → (∀ i, P.coroot' i x = 0) → g x = f x

namespace IsSplitCentralExtension

variable {P σ} {f g h : X →+ A}

/-- Killing the roots implies invariance under the entire Weyl group. -/
theorem weyl (hg : P.IsSplitCentralExtension σ f g) (w : P.weylGroup) (x : X) :
    g (w • x) = g x := by
  have hk : P.rootSpan ℤ ≤ LinearMap.ker g.toIntLinearMap :=
    Submodule.span_le.mpr (Set.range_subset_iff.mpr fun i ↦ hg.root i)
  have he : g (w • x - x) = 0 := hk (weylGroup.smul_sub_mem_rootSpan w x)
  rwa [map_sub, sub_eq_zero] at he

section Sum

variable [Fintype P.weylGroup]

local notation "N" => P.weylGroupRootRep.norm

private theorem norm_root (i : ι) : N (P.root i) = 0 := by
  have : Module.IsReflexive ℤ X := .of_isPerfPair P.toLinearMap
  let := HasUniqueDiv.of_isTorsionFree ℤ X
  have h : N (P.reflection i (P.root i)) = N (P.root i) :=
    P.weylGroupRootRep.norm_self_apply (weylGroup.ofIdx P i) _
  rwa [reflection_apply_self, map_neg, neg_eq_iff_add_eq_zero, ← two_nsmul,
    two_nsmul_eq_zero] at h

private theorem apply_norm (hg : P.IsSplitCentralExtension σ f g) (x : X) :
    g (N x) = Fintype.card P.weylGroup • g x := by
  rw [weylGroupRootRep, Representation.norm_ofDistribMulAction_eq, map_sum]
  simp [hg.weyl]

private theorem norm_add_central (σ : P.Aut) (x : X) (i : ι) :
    P.coroot' i (N x + σ • N x) = 0 := by
  have hc (j : ι) : P.coroot' j (N x) = 0 :=
    reflection_apply_eq_self_iff.mp (P.weylGroupRootRep.self_norm_apply (weylGroup.ofIdx P j) x)
  rw [map_add, hc, zero_add, coroot'_smul, hc]

end Sum

variable [Finite P.weylGroup]

/-- The restriction determines the extension for any torsion-free target. -/
theorem unique [HasUniqueDiv A] (hg : P.IsSplitCentralExtension σ f g)
    (hh : P.IsSplitCentralExtension σ f h) (hσ : σ * σ = 1) : g = h := by
  let := Fintype.ofFinite P.weylGroup
  ext x
  let y := P.weylGroupRootRep.norm x
  have he : σ • (y + σ • y) = y + σ • y := by
    rw [smul_add, ← mul_smul, hσ, one_smul, add_comm]
  have hc := (hg.central _ he (norm_add_central σ x)).trans
    (hh.central _ he (norm_add_central σ x)).symm
  rw [map_add, map_add, hg.invariant, hh.invariant, ← two_nsmul, ← two_nsmul] at hc
  have hx := nsmul_right_injective (by decide : 2 ≠ (0 : ℕ)) hc
  dsimp only [y] at hx
  rw [apply_norm hg, apply_norm hh] at hx
  exact nsmul_right_injective Fintype.card_ne_zero hx

/-- Average over the Weyl group and the involution. The denominator
divides values in the target, so the lattice stays integral. -/
theorem existsUnique [Module ℚ A] (f : X →+ A) (hσ : σ * σ = 1) :
    ∃! g, P.IsSplitCentralExtension σ f g := by
  let := Fintype.ofFinite P.weylGroup
  let := HasUniqueDiv.of_isTorsionFree ℚ A
  let n := Fintype.card P.weylGroup
  let t := f.comp P.weylGroupRootRep.norm.toAddMonoidHom
  let g : X →+ A := ((2 * n : ℕ) : ℚ)⁻¹ • (t + t.comp σ.weightMap.toAddMonoidHom)
  have eq (x : X) : g x = ((2 * n : ℕ) : ℚ)⁻¹ • (t x + t (σ • x)) := rfl
  have hg : P.IsSplitCentralExtension σ f g := by
    constructor
    · intro x
      rw [eq, eq, ← mul_smul, hσ, one_smul, add_comm]
    · intro i
      have he (j : ι) : t (P.root j) = 0 := by
        change f (P.weylGroupRootRep.norm (P.root j)) = 0
        rw [norm_root, map_zero]
      rw [eq, ← Equiv.root_indexEquiv_eq_smul, he, he, zero_add, smul_zero]
    · intro x hs hx
      have he : t x = n • f x := by
        change f (P.weylGroupRootRep.norm x) = _
        rw [weylGroupRootRep, Representation.norm_ofDistribMulAction_eq, map_sum]
        simp [weylGroup_smul_eq_self_of_mem_corootKer (mem_corootKer.mpr hx), n]
      have hn : ((2 * n : ℕ) : ℚ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (mul_ne_zero (by decide) Fintype.card_ne_zero)
      rw [eq, hs, he, ← two_nsmul, ← mul_smul, ← Nat.cast_smul_eq_nsmul ℚ,
        inv_smul_smul₀ hn]
  exact ⟨g, hg, fun h hh ↦ hh.unique hg hσ⟩

end IsSplitCentralExtension

end RootPairing

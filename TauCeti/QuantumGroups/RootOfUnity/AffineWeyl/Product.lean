/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.Component.SimpleFactor
public import TauCeti.LinearAlgebra.RootSystem.Weyl.Affine.Product
public import TauCeti.QuantumGroups.RootOfUnity.LevelPairing.Basic

/-!
# The level-`ℓ` affine Weyl group as a product over the simple factors

Let `P` be a finite reduced crystallographic root pairing over a field `K` of characteristic zero,
with weights `M`, a symmetrizer `d` and a level `ℓ > 0`. Its roots need not span `M`. The **simple
factors** of `P` (`RootPairing.simpleFactorPairing`) are the root systems of the irreducible
components of `P`, on the spans of their roots and coroots. This file proves that the level-`ℓ`
affine Weyl group `W_ℓ` of `P`, the affine Weyl group of `RootPairing.levelPairing`, is the product
of the level-`ℓ` affine Weyl groups of the simple factors, for the restrictions of `d`
(`RootPairing.levelAffineWeylGroupEquiv`).

A weight `x` has a projection to the root span of each simple factor `C`, along the other simple
factors and the weights `X^W` on which every coroot vanishes (`RootPairing.simpleFactorProj`); it is
the element on which the coroots of `C` take the same values. An element `w` of `W_ℓ` acts on the
projections through its components, both for the affine action and for the dot action
(`RootPairing.levelAffineWeylGroupEquiv_apply_simpleFactorProj`,
`RootPairing.dotAction_levelAffineWeylGroupEquiv_apply_simpleFactorProj`).

## References

* S. F. Sawin, *Quantum groups at roots of unity and modularity*, J. Knot Theory Ramifications 15
  (2006), §2.
* N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4–6*, Ch. VI, §1.2 and §2.
-/

public section

open Function Set TauCeti

namespace RootPairing

variable {ι K M N : Type*} [Field K] [CharZero K] [AddCommGroup M] [Module K M]
  [AddCommGroup N] [Module K N] [Finite ι] (P : RootPairing ι K M N) [P.IsCrystallographic]
  (C : P.SimpleFactor) [P.IsReduced] {d : ι → ℕ} (hd : P.IsSymmetrizer d) (ℓ : ℕ) [NeZero ℓ]

/-- The level-`ℓ` pairing splits into the level-`ℓ` pairings of the simple factors. -/
noncomputable def levelCorootSplitting :
    (P.levelPairing hd ℓ).CorootSplitting (fun C : P.SimpleFactor ↦ C.supp)
      fun C ↦ (P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ where
  proj := P.simpleFactorProj
  proj_surjective := P.simpleFactorProj_surjective
  existsUnique_mem i := ⟨(P.restrictScalars' K).componentOf i, rfl, fun _ h ↦ h.symm⟩
  root'_proj C i x := by
    rw [root'_levelPairing, root'_levelPairing, coroot'_simpleFactorProj,
      rootLevel_def, rootLevel_def]
  proj_coroot C i := by
    rw [levelPairing_coroot, levelPairing_coroot, map_smul, simpleFactorProj_root,
      rootLevel_def, rootLevel_def]
  proj_coroot_of_notMem C i hi := by
    rw [levelPairing_coroot, map_smul, P.simpleFactorProj_root_of_notMem C hi, smul_zero]

@[simp]
theorem levelCorootSplitting_proj :
    (P.levelCorootSplitting hd ℓ).proj C = P.simpleFactorProj C := (rfl)

/-- **The level-`ℓ` affine Weyl group is the product of the level-`ℓ` affine Weyl groups of the
simple factors.** -/
noncomputable def levelAffineWeylGroupEquiv : (P.levelPairing hd ℓ).affineWeylGroup ≃*
    ∀ C, ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ).affineWeylGroup :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).affineWeylGroupEquiv

/-- **The projection to a simple factor intertwines an element of `W_ℓ` with its component.** -/
@[simp]
theorem levelAffineWeylGroupEquiv_apply_simpleFactorProj
    (w : (P.levelPairing hd ℓ).affineWeylGroup) (x : M) :
    (P.levelAffineWeylGroupEquiv hd ℓ w C).val (P.simpleFactorProj C x) =
      P.simpleFactorProj C (w.val x) :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).affineWeylGroupEquiv_apply_proj w C x

/-- The component of an element `w` of `W_ℓ` at a simple factor is the only element whose action is
intertwined with that of `w` by the projection. -/
theorem levelAffineWeylGroupEquiv_apply_eq_iff {w : (P.levelPairing hd ℓ).affineWeylGroup}
    {g : ((P.simpleFactorPairing C).levelPairing (hd.simpleFactorPairing C) ℓ).affineWeylGroup} :
    P.levelAffineWeylGroupEquiv hd ℓ w C = g ↔
      ∀ x, g.val (P.simpleFactorProj C x) = P.simpleFactorProj C (w.val x) :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).affineWeylGroupEquiv_apply_eq_iff

/-- The affine reflections of a simple factor correspond to those of the level-`ℓ` pairing. -/
@[simp]
theorem levelAffineWeylGroupEquiv_affineCoreflection [DecidableEq P.SimpleFactor] (i : C.supp)
    (c : ℤ) :
    P.levelAffineWeylGroupEquiv hd ℓ ⟨(P.levelPairing hd ℓ).affineCoreflection i c,
        (P.levelPairing hd ℓ).affineCoreflection_mem_affineWeylGroup i c⟩ =
      Pi.mulSingle C ⟨((P.simpleFactorPairing C).levelPairing
          (hd.simpleFactorPairing C) ℓ).affineCoreflection i c,
        affineCoreflection_mem_affineWeylGroup _ i c⟩ :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).affineWeylGroupEquiv_affineCoreflection C i c

/-- **The projection to a simple factor intertwines the dot actions**: `(w ⬝ x)_C = w_C ⬝ x_C`,
for the dot actions with respect to `ρ` and to its projection. -/
theorem dotAction_levelAffineWeylGroupEquiv_apply_simpleFactorProj (ρ : M)
    (w : (P.levelPairing hd ℓ).affineWeylGroup) (x : M) :
    AffineEquiv.dotAction (P.simpleFactorProj C ρ) (P.levelAffineWeylGroupEquiv hd ℓ w C).val
        (P.simpleFactorProj C x) =
      P.simpleFactorProj C (AffineEquiv.dotAction ρ w.val x) :=
  have := HasUniqueDiv.of_isTorsionFree K M
  (P.levelCorootSplitting hd ℓ).dotAction_affineWeylGroupEquiv_apply_proj ρ w C x

end RootPairing

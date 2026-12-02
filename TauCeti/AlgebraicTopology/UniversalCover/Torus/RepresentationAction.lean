/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.ZMod.Basic
public import TauCeti.AlgebraicTopology.FundamentalGroup.RepresentationAction
public import TauCeti.AlgebraicTopology.UniversalCover.Torus.OuterAction
public import TauCeti.GroupTheory.GroupAction.ConjugacyClassHom

/-!
# The shear of the torus acting on characters of its fundamental group

A mapping class `[f]` acts on conjugacy classes of representations by
`[f] · [ρ] = [ρ ∘ Ψ[f]⁻¹]`. This file computes the action for the shear
`f : (u, v) ↦ (u, u + v)` of the torus, of matrix `M = [[1, 0], [1, 1]]`, on the characters
`χ_{a,b} : π₁(S¹ × S¹, (1, 1)) ≅ ℤ² → ℤ/n`, `(p, q) ↦ a p + b q`
(`TauCeti.torusLoopCharacter`): the shear sends the class of `χ_{a,b}` to the class of
`χ_{a,b} ∘ M⁻¹ = χ_{a - b, b}` (`TauCeti.shear_smul_torusLoopCharacter`).

For `n = 3` and `χ_{0,1}`, the monodromy `(p, q) ↦ q mod 3` of a triple cover, the image is the
class of `(p, q) ↦ q - p mod 3`, whose kernel is `M` applied to the kernel of `χ_{0,1}`. It differs
from the class of `χ_{0,1} ∘ M : (p, q) ↦ p + q mod 3`
(`TauCeti.shear_smul_torusLoopCharacter_zero_one_ne`), so the action is the left action through
`Ψ[f]⁻¹`, not the right action by precomposition with `Ψ[f]`. Through the equivariance of the
monodromy class comparison (`TauCeti.ConnectedCoverClass.monodromyClass_mappingClassGroupFull_smul`)
this is the action `[p] ↦ [f ∘ p]` on finite connected covers.

## Main results

* `TauCeti.torusLoopCharacter`: the character `(p, q) ↦ a p + b q` of `π₁(S¹ × S¹, (1, 1))` into
  `ℤ/n`, written multiplicatively.
* `TauCeti.shear_smul_torusLoopCharacter`: the shear sends `[χ_{a,b}]` to `[χ_{a - b, b}]`.
* `TauCeti.shear_smul_torusLoopCharacter_zero_one` and
  `TauCeti.shear_smul_torusLoopCharacter_zero_one_ne`: the triple-cover Check.
-/

public section

noncomputable section

open FundamentalGroup Multiplicative Matrix.SpecialLinearGroup

namespace TauCeti

/-- The character `(p, q) ↦ a p + b q` of `π₁(S¹ × S¹, (1, 1)) ≅ ℤ²` into `ℤ/n`, written
multiplicatively. -/
def torusLoopCharacter (n : ℕ) (a b : ℤ) :
    FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative (ZMod n) where
  toFun g := ofAdd ((a * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).1 +
    b * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).2 : ℤ) : ZMod n)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add]
    push_cast
    ring_nf

/-- The value of `χ_{a,b}` at a loop with degrees `(p, q)` is `a p + b q`. -/
theorem torusLoopCharacter_apply (n : ℕ) (a b : ℤ) (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    torusLoopCharacter n a b g = ofAdd ((a * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).1 +
      b * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).2 : ℤ) : ZMod n) :=
  (rfl)

/-- **The shear acts on characters by `M⁻¹`.** The mapping class of the shear
`(u, v) ↦ (u, u + v)` sends the class of `χ_{a,b}` to the class of `χ_{a,b} ∘ M⁻¹ = χ_{a - b, b}`,
where `M = [[1, 0], [1, 1]]`. -/
theorem shear_smul_torusLoopCharacter (n : ℕ) (a b : ℤ) :
    MappingClassGroupFull.mk _ (toGL ModularGroup.tPrime).torusHomeomorph •
        (torusLoopCharacter n a b).conjugacyClass =
      (torusLoopCharacter n (a - b) b).conjugacyClass := by
  let δ : Path ((1 : Circle), (1 : Circle)) ((toGL ModularGroup.tPrime).torusHomeomorph (1, 1)) :=
    PathConnectedSpace.somePath _ _
  rw [Homeomorph.mappingClassGroupFull_mk_smul_conjugacyClass _ δ]
  congr 1
  ext g
  obtain ⟨h, rfl⟩ :=
    ((toGL ModularGroup.tPrime).torusHomeomorph.homeomorphMulAutOfPath δ).surjective g
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.symm_apply_apply, torusLoopCharacter_apply,
    torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath, toAdd_ofAdd]
  simp
  ring_nf

/-- **The triple-cover Check.** The shear sends the class of the monodromy `(p, q) ↦ q mod 3` to
the class of `(p, q) ↦ q - p mod 3`. -/
theorem shear_smul_torusLoopCharacter_zero_one :
    MappingClassGroupFull.mk _ (toGL ModularGroup.tPrime).torusHomeomorph •
        (torusLoopCharacter 3 0 1).conjugacyClass =
      (torusLoopCharacter 3 (-1) 1).conjugacyClass :=
  shear_smul_torusLoopCharacter 3 0 1

/-- **The action is not the right action.** The image of the class of `(p, q) ↦ q mod 3` under
the shear `f` differs from the class of its precomposition with `Ψ[f]`,
`(p, q) ↦ p + q mod 3`. -/
theorem shear_smul_torusLoopCharacter_zero_one_ne :
    MappingClassGroupFull.mk _ (toGL ModularGroup.tPrime).torusHomeomorph •
        (torusLoopCharacter 3 0 1).conjugacyClass ≠
      (torusLoopCharacter 3 1 1).conjugacyClass := by
  rw [shear_smul_torusLoopCharacter_zero_one, Ne, MonoidHom.conjugacyClass_inj]
  intro h
  have := congrArg toAdd (DFunLike.congr_fun h
    ((torusFundamentalGroupMulEquiv (1, 1)).symm (ofAdd 1, ofAdd 0)))
  simp only [torusLoopCharacter_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd] at this
  revert this
  decide

end TauCeti

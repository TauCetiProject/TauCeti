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
# Linear homeomorphisms of the torus acting on characters of its fundamental group

A mapping class `[f]` acts on conjugacy classes of representations `ρ` of `π₁` by
`[f] · [ρ] = [ρ ∘ Ψ⁻¹]`, where `Ψ` is the automorphism of `π₁` induced by `f` along a path from
the basepoint to its image (`Homeomorph.homeomorphMulAutOfPath`). For the linear homeomorphism of
the torus given by `A ∈ GL₂(ℤ)`, `Ψ` is `A` acting on `π₁(S¹ × S¹, (1, 1)) ≅ ℤ²`. This file
computes the action on the characters
`χ_{a,b} : π₁(S¹ × S¹, (1, 1)) ≅ ℤ² → ℤ/n`, `(p, q) ↦ a p + b q`
(`TauCeti.torusFundamentalGroupCharacter`): `A` sends the class of `χ_{a,b}` to the class of
`χ_{a,b} ∘ A⁻¹ = χ_{(a, b) A⁻¹}` (`TauCeti.torusHomeomorph_smul_torusFundamentalGroupCharacter`).
For the shear `f : (u, v) ↦ (u, u + v)`, of matrix `M = [[1, 0], [1, 1]]`, this is
`χ_{a - b, b}` (`TauCeti.shear_smul_torusFundamentalGroupCharacter`).

For `n = 3` and `χ_{0,1}`, the monodromy `(p, q) ↦ q mod 3` of a triple cover, the image is the
class of `(p, q) ↦ q - p mod 3`, whose kernel is `M` applied to the kernel of `χ_{0,1}`. It differs
from the class of `χ_{0,1} ∘ M : (p, q) ↦ p + q mod 3`
(`TauCeti.shear_smul_torusFundamentalGroupCharacter_zero_one_ne`), so the action is the left action
through `M⁻¹`, not the right action by precomposition with `M`. Through the equivariance of the
monodromy class comparison (`TauCeti.ConnectedCoverClass.monodromyClass_mappingClassGroupFull_smul`)
this is the action `[p] ↦ [f ∘ p]` on finite connected covers.

## Main results

* `TauCeti.torusFundamentalGroupCharacter`: the character `(p, q) ↦ a p + b q` of
  `π₁(S¹ × S¹, (1, 1))` into `ℤ/n`, written multiplicatively.
* `TauCeti.torusHomeomorph_smul_torusFundamentalGroupCharacter`: `A ∈ GL₂(ℤ)` sends `[χ_{a,b}]`
  to `[χ_{(a, b) A⁻¹}]`.
* `TauCeti.shear_smul_torusFundamentalGroupCharacter`: the shear sends `[χ_{a,b}]` to
  `[χ_{a - b, b}]`.
* `TauCeti.shear_smul_torusFundamentalGroupCharacter_zero_one` and
  `TauCeti.shear_smul_torusFundamentalGroupCharacter_zero_one_ne`: the shear sends the class of
  `(p, q) ↦ q mod 3` to the class of `(p, q) ↦ q - p mod 3`, not to that of
  `(p, q) ↦ p + q mod 3`.
-/

public section

noncomputable section

open FundamentalGroup Multiplicative Matrix.SpecialLinearGroup

namespace TauCeti

/-- The character `(p, q) ↦ a p + b q` of `π₁(S¹ × S¹, (1, 1)) ≅ ℤ²` into `ℤ/n`, written
multiplicatively. -/
def torusFundamentalGroupCharacter (n : ℕ) (a b : ℤ) :
    FundamentalGroup (Circle × Circle) (1, 1) →* Multiplicative (ZMod n) where
  toFun g := ofAdd ((a * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).1 +
    b * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).2 : ℤ) : ZMod n)
  map_one' := by simp
  map_mul' g h := by
    simp only [map_mul, Prod.fst_mul, Prod.snd_mul, toAdd_mul, ← ofAdd_add]
    push_cast
    ring_nf

/-- The value of `χ_{a,b}` at a loop with degrees `(p, q)` is `a p + b q`. -/
@[simp]
theorem torusFundamentalGroupCharacter_apply (n : ℕ) (a b : ℤ)
    (g : FundamentalGroup (Circle × Circle) (1, 1)) :
    torusFundamentalGroupCharacter n a b g =
      ofAdd ((a * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).1 +
        b * toAdd (torusFundamentalGroupMulEquiv (1, 1) g).2 : ℤ) : ZMod n) :=
  (rfl)

/-- **A linear homeomorphism of the torus acts on characters by `A⁻¹`.** The mapping class of the
homeomorphism of `S¹ × S¹` given by `A ∈ GL₂(ℤ)` sends the class of `χ_{a,b}` to the class of
`χ_{a,b} ∘ A⁻¹ = χ_{(a, b) A⁻¹}`. -/
theorem torusHomeomorph_smul_torusFundamentalGroupCharacter (A : GL (Fin 2) ℤ) (n : ℕ)
    (a b : ℤ) :
    MappingClassGroupFull.mk _ A.torusHomeomorph •
        (torusFundamentalGroupCharacter n a b).conjugacyClass =
      (torusFundamentalGroupCharacter n (a * A⁻¹ 0 0 + b * A⁻¹ 1 0)
        (a * A⁻¹ 0 1 + b * A⁻¹ 1 1)).conjugacyClass := by
  let δ : Path ((1 : Circle), (1 : Circle)) (A.torusHomeomorph (1, 1)) :=
    PathConnectedSpace.somePath _ _
  rw [Homeomorph.mappingClassGroupFull_mk_smul_conjugacyClass _ δ]
  congr 1
  ext g
  obtain ⟨h, rfl⟩ := (A.torusHomeomorph.homeomorphMulAutOfPath δ).surjective g
  have hA : ((A⁻¹ : GL (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ) * A = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have h₀₀ := congrFun₂ hA 0 0
  have h₀₁ := congrFun₂ hA 0 1
  have h₁₀ := congrFun₂ hA 1 0
  have h₁₁ := congrFun₂ hA 1 1
  simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply_eq,
    Matrix.one_apply_ne zero_ne_one, Matrix.one_apply_ne one_ne_zero] at h₀₀ h₀₁ h₁₀ h₁₁
  simp only [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulEquiv.symm_apply_apply, torusFundamentalGroupCharacter_apply,
    torusFundamentalGroupMulEquiv_homeomorphMulAutOfPath, toAdd_ofAdd]
  congr 1
  linear_combination -(a * toAdd (torusFundamentalGroupMulEquiv (1, 1) h).1) * h₀₀ -
    (b * toAdd (torusFundamentalGroupMulEquiv (1, 1) h).1) * h₁₀ -
    (a * toAdd (torusFundamentalGroupMulEquiv (1, 1) h).2) * h₀₁ -
    (b * toAdd (torusFundamentalGroupMulEquiv (1, 1) h).2) * h₁₁

/-- **The shear acts on characters by `M⁻¹`.** The mapping class of the shear
`(u, v) ↦ (u, u + v)` sends the class of `χ_{a,b}` to the class of `χ_{a,b} ∘ M⁻¹ = χ_{a - b, b}`,
where `M = [[1, 0], [1, 1]]`. -/
theorem shear_smul_torusFundamentalGroupCharacter (n : ℕ) (a b : ℤ) :
    MappingClassGroupFull.mk _ (toGL ModularGroup.tPrime).torusHomeomorph •
        (torusFundamentalGroupCharacter n a b).conjugacyClass =
      (torusFundamentalGroupCharacter n (a - b) b).conjugacyClass := by
  rw [torusHomeomorph_smul_torusFundamentalGroupCharacter]
  simp [← map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two, sub_eq_add_neg]

/-- **The shear on the triple cover `(p, q) ↦ q mod 3`.** The shear sends the class of the
character `(p, q) ↦ q mod 3` to the class of `(p, q) ↦ q - p mod 3`. -/
theorem shear_smul_torusFundamentalGroupCharacter_zero_one :
    MappingClassGroupFull.mk _ (toGL ModularGroup.tPrime).torusHomeomorph •
        (torusFundamentalGroupCharacter 3 0 1).conjugacyClass =
      (torusFundamentalGroupCharacter 3 (-1) 1).conjugacyClass :=
  shear_smul_torusFundamentalGroupCharacter 3 0 1

/-- **The action is not the right action.** The image of the class of `(p, q) ↦ q mod 3` under
the shear, of matrix `M = [[1, 0], [1, 1]]`, differs from the class of its precomposition with
`M`, `(p, q) ↦ p + q mod 3`. -/
theorem shear_smul_torusFundamentalGroupCharacter_zero_one_ne :
    MappingClassGroupFull.mk _ (toGL ModularGroup.tPrime).torusHomeomorph •
        (torusFundamentalGroupCharacter 3 0 1).conjugacyClass ≠
      (torusFundamentalGroupCharacter 3 1 1).conjugacyClass := by
  rw [shear_smul_torusFundamentalGroupCharacter_zero_one, Ne, MonoidHom.conjugacyClass_inj]
  intro h
  have := congrArg toAdd (DFunLike.congr_fun h
    ((torusFundamentalGroupMulEquiv (1, 1)).symm (ofAdd 1, ofAdd 0)))
  simp only [torusFundamentalGroupCharacter_apply, MulEquiv.apply_symm_apply, toAdd_ofAdd] at this
  revert this
  decide

end TauCeti

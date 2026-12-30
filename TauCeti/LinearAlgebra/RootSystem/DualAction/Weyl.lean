/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.DualAction.Cocharacter
public import TauCeti.LinearAlgebra.RootSystem.OrbitSum.FixedWeylGroup

/-!
# The Weyl group action on the coweight space

The dual action `RootPairing.dualGaloisRepresentation` of the Weyl group of a root pairing `P` is
its action on the coweight space `N`, contragredient to the action on the weights. This file
records it in multiplicative notation, which is the form in which it acts on the group algebra of
`N` and on the characters of `N`.

Let `σ` be an automorphism of `P`. The elements of the Weyl group that commute with `σ`, the group
`RootPairing.fixedWeylGroup`, preserve the coweights fixed by `σ`. For the root datum of an
unramified reductive group and the action `σ` of Frobenius, the coweights fixed by `σ` are the
cocharacters of the maximal split torus, and the fixed Weyl group is the relative Weyl group.

## Main definitions

* `RootPairing.weylCoweightAction`: the action of the Weyl group on `N`.
* `RootPairing.fixedWeylCoweightAction`: the action of the fixed Weyl group on the coweights fixed
  by `σ`.
* `RootPairing.fixedCoweightsSubtype`: the inclusion of the coweights fixed by `σ`.

## Main results

* `RootPairing.weylCoweightAction_ofIdx`: a reflection acts by the coreflection.
* `RootPairing.dualAction_weylCoweightAction_cocharacterHom`: the action on the characters of `N`
  given by the weights.
* `RootPairing.fixedCoweightsSubtype_fixedWeylCoweightAction`: the inclusion is equivariant.
-/

public section

namespace RootPairing

variable {ι R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (P : RootPairing ι R M N)

/-- The action of the Weyl group on the coweight space, contragredient to its action on
the weights, in multiplicative notation. -/
noncomputable def weylCoweightAction : P.weylGroup →* MulAut (Multiplicative N) :=
  (P.dualGaloisRepresentation P.weylGroup.subtype).toMulAut

@[simp]
theorem weylCoweightAction_apply (w : P.weylGroup) (μ : Multiplicative N) :
    P.weylCoweightAction w μ = .ofAdd ((w : P.Aut).coweightEquiv.symm μ.toAdd) := by
  simp [weylCoweightAction]

@[simp]
theorem weylCoweightAction_symm_apply (w : P.weylGroup) (μ : Multiplicative N) :
    (P.weylCoweightAction w).symm μ = .ofAdd ((w : P.Aut).coweightEquiv μ.toAdd) := by
  simp [MulEquiv.symm_apply_eq]

/-- The reflection `s_i` of the Weyl group acts on the coweights by the coreflection. -/
theorem weylCoweightAction_ofIdx (i : ι) (μ : Multiplicative N) :
    P.weylCoweightAction (weylGroup.ofIdx P i) μ = .ofAdd (P.coreflection i μ.toAdd) := by
  simp [Equiv.reflection_coweightEquiv, LinearEquiv.symm_apply_eq]

/-- A weight viewed as a character of the coweights, its value at `u`, transforms under the Weyl
group by the action on weights. -/
@[simp]
theorem dualAction_weylCoweightAction_cocharacterHom {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (P : RootPairing ι ℤ M N) {A : Type*} [CommGroup A] (w : P.weylGroup) (x : M) (u : A) :
    P.weylCoweightAction.dualAction A w (P.flip.cocharacterHom x u) =
      P.flip.cocharacterHom (w • x) u := by
  rw [weylCoweightAction, dualAction_cocharacterHom, Subgroup.subtype_apply, Subgroup.smul_def]

variable (σ : P.Aut)

/-- The action of the fixed Weyl group, the elements of the Weyl group that commute with `σ`, on
the coweights fixed by `σ`, in multiplicative notation. -/
noncomputable def fixedWeylCoweightAction :
    P.fixedWeylGroup σ →* MulAut (Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :=
  ((P.dualGaloisRepresentation (P.weylGroup.subtype.comp (P.fixedWeylGroup σ).subtype)
    ).subrepresentation (LinearMap.fixedSubmodule σ.coweightMap) fun w y hy ↦ by
      simpa using
        Equiv.coweightEquiv_symm_mem_fixedSubmodule_of_commute
          (mem_fixedWeylGroup_iff.mp w.property) hy).toMulAut

/-- The fixed Weyl group acts on the coweights fixed by `σ` as on all coweights. -/
@[simp]
theorem coe_toAdd_fixedWeylCoweightAction (w : P.fixedWeylGroup σ)
    (μ : Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :
    ((P.fixedWeylCoweightAction σ w μ).toAdd : N) =
      ((w : P.weylGroup) : P.Aut).coweightEquiv.symm (μ.toAdd : N) := by
  simp [fixedWeylCoweightAction]

@[simp]
theorem coe_toAdd_fixedWeylCoweightAction_symm (w : P.fixedWeylGroup σ)
    (μ : Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :
    (((P.fixedWeylCoweightAction σ w).symm μ).toAdd : N) =
      ((w : P.weylGroup) : P.Aut).coweightEquiv (μ.toAdd : N) := by
  rw [← LinearEquiv.symm_apply_eq, ← coe_toAdd_fixedWeylCoweightAction, MulEquiv.apply_symm_apply]

/-- The inclusion of the coweights fixed by `σ`, in multiplicative notation. -/
def fixedCoweightsSubtype :
    Multiplicative (LinearMap.fixedSubmodule σ.coweightMap) →* Multiplicative N :=
  (LinearMap.fixedSubmodule σ.coweightMap).subtype.toAddMonoidHom.toMultiplicative

@[simp]
theorem fixedCoweightsSubtype_apply (μ : Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :
    P.fixedCoweightsSubtype σ μ = .ofAdd (μ.toAdd : N) :=
  (rfl)

/-- The inclusion of the fixed coweights is equivariant for the fixed Weyl group. -/
theorem fixedCoweightsSubtype_fixedWeylCoweightAction (w : P.fixedWeylGroup σ)
    (μ : Multiplicative (LinearMap.fixedSubmodule σ.coweightMap)) :
    P.fixedCoweightsSubtype σ (P.fixedWeylCoweightAction σ w μ) =
      P.weylCoweightAction ((P.fixedWeylGroup σ).subtype w) (P.fixedCoweightsSubtype σ μ) := by
  simp

end RootPairing

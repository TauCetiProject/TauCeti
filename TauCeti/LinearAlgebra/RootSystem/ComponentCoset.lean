/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
public import TauCeti.LinearAlgebra.RootSystem.Weyl.IwahoriWeyl.NewtonPoint
public import TauCeti.RepresentationTheory.Cyclic.ComponentCoset
import TauCeti.RepresentationTheory.Smooth.Coinvariants

/-!
# The component coset of a cocharacter

Let `P` be an integral root datum with cocharacter lattice `N`, and let a group `Γ` act on it by
`μ : Γ →* P.Aut`. Let `I` be a normal subgroup of `Γ` and `φ : Γ`. The case of interest is the
Galois group `Γ` of a local field acting on the root datum of a reductive group `G`, with inertia
subgroup `I` and Frobenius `φ`. The element `φ` acts on the inertia coinvariants `(π₁)_I` of the
algebraic fundamental group `π₁ = N ⧸ ℤΦ^∨`.

For a cocharacter `x` with class `x_I` in `(π₁)_I`, a homomorphism `κ` from a group `G` to `(π₁)_I`
and `b : G`, the **component coset** is

`c_(b,x) = {c ∈ (π₁)_I | φ c - c = x_I - κ b}`.

In the application `κ` is the Kottwitz homomorphism of `G(L)`, for `L` the completed maximal
unramified extension. If `φ` topologically generates `Γ ⧸ I`, the coset is nonempty exactly when
`κ b` and `x` have the same image in `(π₁)_Γ`, torsion included. This is the condition that the
Kottwitz invariant of `b` is `x^♯`. The class `x_I`, and not a value of `κ`, enters the definition,
since a cocharacter which is not defined over `L` does not give an element of `G(L)`.

For an unramified group, where `I` acts trivially on `N`, the group `N ⋊ W` is the Iwahori–Weyl
group. Its Kottwitz homomorphism `RootPairing.extendedAffineWeylGroupToCoinvariants` is equivariant
for `φ`, so this file also gives the component cosets of its elements. They are the component cosets
of the representatives of these elements in `G(L)`.

## Main definitions

* `RootPairing.fundamentalGroupCoinvariantsRepresentation P μ I`: the action of `Γ` on `(π₁)_I`.
* `RootPairing.componentCoset P μ I φ κ x b`: the component coset `c_(b,x)`.

## Main results

* `RootPairing.nonempty_componentCoset_iff`: the component coset is nonempty exactly when the image
  of `κ b` in `(π₁)_Γ` is `x^♯`.
* `RootPairing.componentCoset_weylGroup_smul`: the component coset only depends on the Weyl orbit of
  `x`.
* `RootPairing.fundamentalGroupCoinvariantsRepresentation_extendedAffineWeylGroupToCoinvariants`:
  the Kottwitz homomorphism of `N ⋊ W` with values in `(π₁)_I` is equivariant for `Γ`.
* `RootPairing.nonempty_componentCoset_extendedAffineWeylGroup_iff`: the component coset of
  `w : N ⋊ W` with translation part `y` is nonempty exactly when `y^♯ = x^♯`.

## References

* I. Gleason, D. G. Lim, Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  §1.1, equations (1.3) and (1.4), and §2.2.
* R. E. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997),
  255–339, §7.
-/

public section

open Representation
open scoped Pointwise

namespace RootPairing

variable {ι M N Γ G : Type*} [AddCommGroup M] [AddCommGroup N] [Group Γ] [Group G]
  (P : RootPairing ι ℤ M N) (μ : Γ →* P.Aut) (I : Subgroup Γ) [I.Normal]

/-- **The action of `Γ` on the coinvariants `(π₁)_I`** of the algebraic fundamental group under a
normal subgroup `I`. For the inertia subgroup `I` of a Galois group, this includes the action of
Frobenius. -/
noncomputable abbrev fundamentalGroupCoinvariantsRepresentation :
    Representation ℤ Γ (Coinvariants (P.fundamentalGroupRepresentation (μ.comp I.subtype))) :=
  Coinvariants.ofNormal (P.fundamentalGroupRepresentation μ) I
    (P.fundamentalGroupRepresentation_comp μ I.subtype)

/-- The class `x_I` of a cocharacter `x` in `(π₁)_I` is equivariant in `x`. -/
theorem fundamentalGroupCoinvariantsRepresentation_hodgeSharp (γ : Γ) (x : N) :
    P.fundamentalGroupCoinvariantsRepresentation μ I γ (P.hodgeSharp (μ.comp I.subtype) x) =
      P.hodgeSharp (μ.comp I.subtype) (P.dualGaloisRepresentation μ γ x) := by
  rw [hodgeSharp_apply, hodgeSharp_apply, ← fundamentalGroupRepresentation_mk]
  exact Coinvariants.ofNormal_mk _ I _ γ _

/-- **The component coset** `c_(b,x) = {c ∈ (π₁)_I | φ c - c = x_I - κ b}` of a cocharacter `x` and
an element `b`, for a homomorphism `κ` with values in `(π₁)_I`. The general theory of
`MonoidHom.componentCoset` applies to it. -/
noncomputable abbrev componentCoset (φ : Γ)
    (κ : G →* Multiplicative (Coinvariants (P.fundamentalGroupRepresentation (μ.comp I.subtype))))
    (x : N) (b : G) :
    AffineSubspace ℤ (Coinvariants (P.fundamentalGroupRepresentation (μ.comp I.subtype))) :=
  κ.componentCoset (P.fundamentalGroupCoinvariantsRepresentation μ I φ)
    (P.hodgeSharp (μ.comp I.subtype) x) b

variable {μ I} {φ : Γ}
  {κ : G →* Multiplicative (Coinvariants (P.fundamentalGroupRepresentation (μ.comp I.subtype)))}
  {x : N} {b : G}

/-- The component coset only depends on the Weyl orbit of the cocharacter. -/
theorem componentCoset_weylGroup_smul (w : P.flip.weylGroup) :
    P.componentCoset μ I φ κ (w • x) b = P.componentCoset μ I φ κ x b := by
  rw [componentCoset, hodgeSharp_weylGroup_smul]

/-- Replacing the cocharacter `x` by `φ x` translates the component coset by `x_I`. -/
theorem componentCoset_dualGaloisRepresentation :
    P.componentCoset μ I φ κ (P.dualGaloisRepresentation μ φ x) b =
      P.hodgeSharp (μ.comp I.subtype) x +ᵥ P.componentCoset μ I φ κ x b := by
  rw [← MonoidHom.componentCoset_add_map_sub, add_sub_cancel,
    fundamentalGroupCoinvariantsRepresentation_hodgeSharp]

section Topology

variable [TopologicalSpace Γ] [SeparatelyContinuousMul Γ] [IsSmooth (P.dualGaloisRepresentation μ)]
  (hφ : Dense (Subgroup.zpowers (φ : Γ ⧸ I) : Set (Γ ⧸ I)))
include hφ

/-- **Compatibility.** If `φ` topologically generates `Γ ⧸ I`, the component coset of `x` and `b` is
nonempty exactly when the image of `κ b` in `(π₁)_Γ` is the integral Hodge invariant `x^♯`. -/
theorem nonempty_componentCoset_iff :
    (SetLike.coe (P.componentCoset μ I φ κ x b)).Nonempty ↔
      Coinvariants.compMap (P.fundamentalGroupRepresentation μ) I.subtype
        (P.fundamentalGroupRepresentation_comp μ I.subtype) (κ b).toAdd = P.hodgeSharp μ x := by
  have h := SetLike.ext_iff.mp (Coinvariants.ker_compMap_subtype_of_dense_zpowers
    (P.fundamentalGroupRepresentation μ) I (P.fundamentalGroupRepresentation_comp μ I.subtype) hφ)
    (P.hodgeSharp (μ.comp I.subtype) x - (κ b).toAdd)
  -- The `ℤ`-module structure of the coinvariants is the one of the underlying additive group.
  refine (MonoidHom.nonempty_componentCoset_iff_mem_range.trans h.symm).trans ?_
  rw [LinearMap.mem_ker, map_sub, compMap_hodgeSharp_comp, sub_eq_zero, eq_comm]

/-- **The component coset of an element of `N ⋊ W`** with translation part `y` is nonempty exactly
when `y^♯ = x^♯`. -/
theorem nonempty_componentCoset_extendedAffineWeylGroup_iff (w : P.extendedAffineWeylGroup) :
    (SetLike.coe (P.componentCoset μ I φ
      (P.extendedAffineWeylGroupToCoinvariants (μ.comp I.subtype)) x w)).Nonempty ↔
      P.hodgeSharp μ (w.val 0) = P.hodgeSharp μ x := by
  rw [P.nonempty_componentCoset_iff hφ, extendedAffineWeylGroupToCoinvariants_apply, toAdd_ofAdd,
    compMap_hodgeSharp_comp]

end Topology

/-! ### Equivariance of the Kottwitz homomorphism of the Iwahori–Weyl group -/

variable (μ I)

/-- **The Kottwitz homomorphism of `N ⋊ W` is equivariant**: with values in the coinvariants of a
normal subgroup `I` of `Γ`, it intertwines the action of `Γ` on `N ⋊ W` by conjugation with the
action on `(π₁)_I`. Read from right to left, this is the hypothesis under which twisted conjugation
translates component cosets (`MonoidHom.componentCoset_mul_mul_inv_map`). -/
theorem fundamentalGroupCoinvariantsRepresentation_extendedAffineWeylGroupToCoinvariants (γ : Γ)
    (f : P.extendedAffineWeylGroup) :
    P.fundamentalGroupCoinvariantsRepresentation μ I γ
        (P.extendedAffineWeylGroupToCoinvariants (μ.comp I.subtype) f).toAdd =
      (P.extendedAffineWeylGroupToCoinvariants (μ.comp I.subtype)
        (P.conjExtendedAffineWeylGroup (μ γ) f)).toAdd := by
  rw [extendedAffineWeylGroupToCoinvariants_apply, extendedAffineWeylGroupToCoinvariants_apply,
    toAdd_ofAdd, toAdd_ofAdd, fundamentalGroupCoinvariantsRepresentation_hodgeSharp,
    conjExtendedAffineWeylGroup_apply_zero, ← Equiv.autFlip_smul_coweight, ← dualGaloisAction_apply,
    ← dualGaloisRepresentation_apply]

end RootPairing

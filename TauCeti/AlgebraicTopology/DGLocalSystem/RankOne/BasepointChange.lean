/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne
public import TauCeti.Topology.PathSpace.Moore.Between.FundamentalGroup

/-!
# Changing the basepoint of a rank-one local system

A rank-one local system `L` on `(B, a)` is a character `ρ` of the Moore loops at `a`, constant along
paths of loops (`TauCeti.RankOneLocalSystem`). This file moves it along a Moore path `δ` from `a` to
`b` to a rank-one local system on `(B, b)`, on which a loop `β` at `b` acts through `ρ` as the loop
`δ ⋆ β ⋆ δ⁻¹` at `a` (`TauCeti.RankOneLocalSystem.changeBasepoint`).

The construction goes through the **holonomy** of `L` along the Moore paths `p` from `a` to `b`,
relative to `δ`: the unit `h p = ρ (p ⋆ δ⁻¹)` (`TauCeti.RankOneLocalSystem.pathHolonomy`). It is
constant along paths of paths, and `h δ = 1`. A loop `ω` at `a` in front of `p` multiplies it by
`ρ ω`, by associativity of the concatenation of Moore paths, and a loop `β` at `b` behind `p`
multiplies it by the unit by which `β` acts on the moved local system, since `p` is joined to
`p ⋆ δ⁻¹ ⋆ δ`. In particular the moved local system is multiplicative in the loop. As the units of
the ground ring commute, it does not depend on `δ`, and moving along a concatenation of paths moves
along each path in turn, as the concatenation of Moore paths is associative.

On fundamental groups, the monodromy of the moved local system is the monodromy of `L` composed with
Mathlib's change of basepoint along `δ`. Moving a local system along a path is compatible with
products and with pullbacks along maps `f : B' → B`.

## Main definitions

* `TauCeti.RankOneLocalSystem.pathHolonomy L δ p`: the holonomy of `L` along a path `p`, relative to
  the path `δ`.
* `TauCeti.RankOneLocalSystem.changeBasepoint R δ`: moving rank-one local systems along `δ`, as a
  homomorphism of groups.

## Main results

* `TauCeti.RankOneLocalSystem.pathHolonomy_smul`, `TauCeti.RankOneLocalSystem.pathHolonomy_op_smul`:
  the holonomy of a path with a loop in front or behind.
* `TauCeti.RankOneLocalSystem.changeBasepoint_eq`: the moved local system does not depend on the
  path.
* `TauCeti.RankOneLocalSystem.changeBasepoint_self`: moving a local system along a loop does not
  change it.
* `TauCeti.RankOneLocalSystem.changeBasepoint_trans`: moving a local system along a concatenation
  of paths moves it along each path in turn.
* `TauCeti.RankOneLocalSystem.monodromy_changeBasepoint`: the monodromy of the moved local system.
* `TauCeti.RankOneLocalSystem.changeBasepoint_pullback`: moving along a path commutes with pullback.
* `TauCeti.RankOneLocalSystem.mul_eq_pullback_of_changeBasepoint`: a relation `N ⊗ L₀ = f^* L₁` is
  kept when the local systems are moved along a path and its image.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Proposition 1.5 (change of
  basepoint of the fundamental group) and Section 3.H (local coefficients).
-/

public section

noncomputable section

open MulOpposite

namespace TauCeti

namespace RankOneLocalSystem

variable {B : Type*} [TopologicalSpace B] {a b : B} {R : Type*} [CommRing R]

/-- The **holonomy** of a rank-one local system `L` at `a` along a Moore path `p` from `a` to `b`,
relative to a reference path `δ` from `a` to `b`: the unit by which `L` acts on the loop
`p ⋆ δ⁻¹`. -/
def pathHolonomy (L : RankOneLocalSystem B a R) (δ p : MoorePathBetween B a b) : Rˣ :=
  L.ρ ((MoorePathBetween.loopAppendHomotopyEquiv δ).symm p)

variable (L L' : RankOneLocalSystem B a R) (δ : MoorePathBetween B a b)

/-- The holonomy along `p` is the unit by which the loop `p ⋆ δ⁻¹` acts. -/
theorem pathHolonomy_def (p : MoorePathBetween B a b) :
    L.pathHolonomy δ p = L.ρ ((MoorePathBetween.loopAppendHomotopyEquiv δ).symm p) :=
  (rfl)

/-- The holonomy depends only on the path component of the path. -/
theorem pathHolonomy_eq_of_joined ⦃p q : MoorePathBetween B a b⦄ (h : Joined p q) :
    L.pathHolonomy δ p = L.pathHolonomy δ q :=
  L.eq_of_joined (h.map (MoorePathBetween.loopAppendHomotopyEquiv δ).symm.continuous)

/-- A loop in front of a path multiplies the holonomy by the unit by which it acts. -/
theorem pathHolonomy_smul (ω : MooreLoopSpace B a) (p : MoorePathBetween B a b) :
    L.pathHolonomy δ (ω • p) = L.ρ ω * L.pathHolonomy δ p := by
  rw [pathHolonomy_def, MoorePathBetween.loopAppendHomotopyEquiv_symm_smul, map_mul,
    pathHolonomy_def]

/-- The holonomy of the reference path is trivial. -/
@[simp]
theorem pathHolonomy_self : L.pathHolonomy δ δ = 1 := by
  -- The loop `δ ⋆ δ⁻¹` is joined to the unit.
  obtain ⟨H⟩ := (MoorePathBetween.loopAppendHomotopyEquiv δ).left_inv
  have h := L.eq_of_joined ⟨H.evalAt 1⟩
  simpa [pathHolonomy_def] using h

/-- **Changing the reference path** from `δ'` to `δ` multiplies the holonomy by that of `δ'`. -/
theorem pathHolonomy_mul_pathHolonomy (δ' p : MoorePathBetween B a b) :
    L.pathHolonomy δ' p * L.pathHolonomy δ δ' = L.pathHolonomy δ p := by
  rw [pathHolonomy_def L δ' p, ← pathHolonomy_smul]
  exact L.pathHolonomy_eq_of_joined δ
    (MoorePathBetween.joined_loopAppendHomotopyEquiv_symm_smul δ' p)

/-- A loop behind a path multiplies the holonomy by that of the conjugated loop `δ ⋆ β ⋆ δ⁻¹`. -/
private theorem pathHolonomy_op_smul_aux (β : MooreLoopSpace B b) (p : MoorePathBetween B a b) :
    L.pathHolonomy δ (op β • p) = L.pathHolonomy δ p * L.pathHolonomy δ (op β • δ) := by
  rw [pathHolonomy_def L δ p, ← pathHolonomy_smul, smul_comm]
  exact L.pathHolonomy_eq_of_joined δ
    ((MoorePathBetween.joined_loopAppendHomotopyEquiv_symm_smul δ p).symm.map
      (continuous_const_smul (op β)))

variable (R) in
/-- **The rank-one local system moved along a path**: for a Moore path `δ` from `a` to `b`, a loop
`β` at `b` acts through `changeBasepoint R δ L` as the loop `δ ⋆ β ⋆ δ⁻¹` at `a` acts through `L`.
It is multiplicative in `L`. -/
def changeBasepoint : RankOneLocalSystem B a R →* RankOneLocalSystem B b R where
  toFun L :=
    { ρ :=
        { toFun := fun β ↦ L.pathHolonomy δ (op β • δ)
          map_one' := by rw [op_one, one_smul, pathHolonomy_self]
          map_mul' := fun β β' ↦ by rw [op_mul, mul_smul, pathHolonomy_op_smul_aux] }
      eq_of_joined := fun _ _ h ↦ L.pathHolonomy_eq_of_joined δ
        (h.map (continuous_op.smul continuous_const)) }
  map_one' := rfl
  map_mul' _ _ := rfl

/-- A loop `β` at `b` acts through the moved local system by the holonomy of `δ ⋆ β`. -/
theorem changeBasepoint_ρ_apply (β : MooreLoopSpace B b) :
    (changeBasepoint R δ L).ρ β = L.pathHolonomy δ (op β • δ) :=
  (rfl)

/-- A loop behind a path multiplies the holonomy by the unit by which it acts through the moved
local system. -/
theorem pathHolonomy_op_smul (β : MooreLoopSpace B b) (p : MoorePathBetween B a b) :
    L.pathHolonomy δ (op β • p) = L.pathHolonomy δ p * (changeBasepoint R δ L).ρ β :=
  L.pathHolonomy_op_smul_aux δ β p

/-- **The moved local system does not depend on the path**, since the units of `R` commute. -/
theorem changeBasepoint_eq (δ' : MoorePathBetween B a b) :
    changeBasepoint R δ L = changeBasepoint R δ' L :=
  RankOneLocalSystem.ext <| MonoidHom.ext fun β ↦
    mul_left_cancel (a := L.pathHolonomy δ δ') <| by
      rw [← pathHolonomy_op_smul, ← L.pathHolonomy_mul_pathHolonomy δ δ', changeBasepoint_ρ_apply,
        mul_comm]

/-- **Moving a local system along a loop does not change it**, since the units of `R` commute. -/
@[simp]
theorem changeBasepoint_self (δ : MoorePathBetween B a a) : changeBasepoint R δ L = L := by
  rw [L.changeBasepoint_eq δ (MoorePathBetween.loopHomeomorph a 1)]
  refine RankOneLocalSystem.ext <| MonoidHom.ext fun β ↦ ?_
  rw [changeBasepoint_ρ_apply, pathHolonomy_def,
    MoorePathBetween.loopAppendHomotopyEquiv_loopHomeomorph_one_symm_apply,
    MoorePathBetween.loopHomeomorph_symm_op_smul, Homeomorph.symm_apply_apply, one_mul]

/-- **Moving a local system along a concatenation of paths** moves it along each path in turn. -/
theorem changeBasepoint_trans {c : B} (ε : MoorePathBetween B b c) :
    changeBasepoint R (δ.trans ε) L = changeBasepoint R ε (changeBasepoint R δ L) :=
  RankOneLocalSystem.ext <| MonoidHom.ext fun γ ↦ by
    rw [changeBasepoint_ρ_apply, changeBasepoint_ρ_apply, pathHolonomy_def, pathHolonomy_def,
      changeBasepoint_ρ_apply, pathHolonomy_def]
    -- Both loops are `δ ⋆ ε ⋆ γ ⋆ ε⁻¹ ⋆ δ⁻¹`, as the concatenation of Moore paths is associative.
    refine congrArg L.ρ (MooreLoopSpace.ext ?_)
    simp [MoorePathBetween.op_smul_eq_rightAct, MoorePathBetween.toMoorePath_rightAct,
      MoorePath.trans_assoc, MoorePathBetween.toMoorePath_trans]

/-- Moving a local system along a path and back along its reversal does not change it. -/
@[simp]
theorem changeBasepoint_symm_changeBasepoint :
    changeBasepoint R δ.symm (changeBasepoint R δ L) = L := by
  rw [← changeBasepoint_trans, changeBasepoint_self]

/-- Moving a local system along the reversal of a path and back along the path does not change
it. -/
@[simp]
theorem changeBasepoint_changeBasepoint_symm (L : RankOneLocalSystem B b R) :
    changeBasepoint R δ (changeBasepoint R δ.symm L) = L := by
  rw [← changeBasepoint_trans, changeBasepoint_self]

/-- The holonomy of the trivial local system is trivial. -/
@[simp]
theorem pathHolonomy_one (p : MoorePathBetween B a b) :
    (1 : RankOneLocalSystem B a R).pathHolonomy δ p = 1 :=
  (rfl)

/-- The holonomy is multiplicative in the local system. -/
@[simp]
theorem pathHolonomy_mul (p : MoorePathBetween B a b) :
    (L * L').pathHolonomy δ p = L.pathHolonomy δ p * L'.pathHolonomy δ p :=
  (rfl)

/-- The holonomy of the inverse local system is the inverse of the holonomy. -/
@[simp]
theorem pathHolonomy_inv (p : MoorePathBetween B a b) :
    L⁻¹.pathHolonomy δ p = (L.pathHolonomy δ p)⁻¹ :=
  (rfl)

/-- **The monodromy of the moved local system** is the monodromy composed with Mathlib's change of
basepoint of fundamental groups along `δ`. -/
@[simp]
theorem monodromy_changeBasepoint :
    (changeBasepoint R δ L).monodromy = L.monodromy.comp
      (FundamentalGroup.fundamentalGroupMulEquivOfPath δ.toPath).symm.toMonoidHom :=
  MooreLoopSpace.fundamentalGroup_hom_ext fun β ↦ by
    rw [monodromy_fundamentalGroupHom, changeBasepoint_ρ_apply, pathHolonomy_def,
      ← monodromy_fundamentalGroupHom, MonoidHom.comp_apply]
    refine congrArg _ ((MulEquiv.eq_symm_apply _).2 ?_)
    open MoorePathBetween in
    exact fundamentalGroupMulEquivOfPath_fundamentalGroupHom_loopAppendHomotopyEquiv_symm_op_smul
      δ β

section Pullback

variable {B' : Type*} [TopologicalSpace B'] (f : C(B', B)) {a' b' : B'}
  (δ' : MoorePathBetween B' a' b') (N : RankOneLocalSystem B (f a') R)

/-- **The holonomy is natural in the space**: along `p` for `f^* L`, relative to `δ`, it is the
holonomy of `L` along `f ∘ p` relative to `f ∘ δ`. -/
theorem pathHolonomy_pullback (p : MoorePathBetween B' a' b') :
    (pullback f rfl N).pathHolonomy δ' p =
      N.pathHolonomy (MoorePathBetween.map f δ') (MoorePathBetween.map f p) := by
  rw [pathHolonomy_def, pathHolonomy_def, pullback_ρ_apply]
  exact congrArg _ (MooreLoopSpace.ext (by simp))

/-- **Moving a local system along a path commutes with pullback**. -/
theorem changeBasepoint_pullback :
    changeBasepoint R δ' (pullback f rfl N) =
      pullback f rfl (changeBasepoint R (MoorePathBetween.map f δ') N) :=
  RankOneLocalSystem.ext <| MonoidHom.ext fun β ↦ by
    rw [changeBasepoint_ρ_apply, pathHolonomy_pullback, MoorePathBetween.map_op_smul,
      pullback_ρ_apply, changeBasepoint_ρ_apply]

/-- The relation `N₀ ⊗ L₀ = f^* L₁` between rank-one local systems is kept when they are moved along
a path `δ'` and its image `f ∘ δ'`. -/
theorem mul_eq_pullback_of_changeBasepoint {L₀ N₀ : RankOneLocalSystem B' a' R}
    {L₁ : RankOneLocalSystem B (f a') R} {L₀' N₀' : RankOneLocalSystem B' b' R}
    {L₁' : RankOneLocalSystem B (f b') R} (hL₀ : changeBasepoint R δ' L₀ = L₀')
    (hN₀ : changeBasepoint R δ' N₀ = N₀')
    (hL₁ : changeBasepoint R (MoorePathBetween.map f δ') L₁ = L₁')
    (hN : N₀ * L₀ = pullback f rfl L₁) : N₀' * L₀' = pullback f rfl L₁' := by
  rw [← hL₀, ← hN₀, ← hL₁, ← map_mul, hN, changeBasepoint_pullback]

end Pullback

end RankOneLocalSystem

end TauCeti

end

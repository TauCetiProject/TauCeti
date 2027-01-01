/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants

/-!
# Functoriality of the Hodge invariants

Let `f : P.Hom Q` be a morphism of root data. Its coweight map goes from the cocharacters of `Q` to
those of `P`. For example, a central extension `G' → G` of split reductive groups, or the projection
of a group to its adjoint group, gives such a morphism from the root datum of the target to that of
the source, and the coweight map is the map on cocharacters. Let a group `Γ` act on `P` and `Q`, and
let the coweight map be equivariant. This file shows that the coweight map is compatible with the
two Hodge invariants of a cocharacter `y` of `Q`:

* the induced map `π₁(Q)_Γ → π₁(P)_Γ` (`RootPairing.Hom.fundamentalGroupIntertwiningMap`) sends
  `y^♯` to `f(y)^♯`;
* if `f` carries simple roots to simple roots and the compact group `Γ` acts smoothly, the extension
  of the coweight map to `ℚ` sends `y^◇` to `f(y)^◇`.

The coweight map need be neither injective nor surjective.

## Main results

* `RootPairing.Hom.coinvariantsMap_fundamentalGroupIntertwiningMap_hodgeSharp`: functoriality of the
  integral invariant.
* `RootPairing.Hom.baseChange_coweightMap_hodgeDiamond`: functoriality of the rational invariant.

## References

* R. Kottwitz, *Isocrystals with additional structure. II*, Compositio Math. 109 (1997), §6.5 (the
  passage to the adjoint group).
* M. Borovoi, *Abelian Galois cohomology of reductive groups*, Mem. Amer. Math. Soc. 626 (1998),
  §1 (functoriality of the algebraic fundamental group).
-/

public section

open Representation TauCeti TensorProduct

namespace RootPairing.Hom

variable {ι ι₂ M N M₂ N₂ Γ : Type*} [AddCommGroup M] [AddCommGroup N] [AddCommGroup M₂]
  [AddCommGroup N₂] {P : RootPairing ι ℤ M N} {Q : RootPairing ι₂ ℤ M₂ N₂} (f : P.Hom Q)

/-! ### The algebraic fundamental group and the integral invariant -/

section Sharp

variable [Monoid Γ] {μ : Γ →* P.Aut} {μ' : Γ →* Q.Aut}
  (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
    P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)

/-- **Functoriality of the integral Hodge invariant**: the map `π₁(Q)_Γ → π₁(P)_Γ` induced by `f`
sends `y^♯` to `f(y)^♯`. -/
@[simp]
theorem coinvariantsMap_fundamentalGroupIntertwiningMap_hodgeSharp (y : N₂) :
    Coinvariants.map _ _ (f.fundamentalGroupIntertwiningMap hf) (Q.hodgeSharp μ' y) =
      P.hodgeSharp μ (f.coweightMap y) := by
  rw [hodgeSharp_apply, Coinvariants.map_mk, fundamentalGroupIntertwiningMap_mk, hodgeSharp_apply]

include hf in
/-- Cocharacters with the same integral Hodge invariant have images with the same integral Hodge
invariant. -/
theorem hodgeSharp_coweightMap_eq_of_hodgeSharp_eq {x y : N₂}
    (h : Q.hodgeSharp μ' x = Q.hodgeSharp μ' y) :
    P.hodgeSharp μ (f.coweightMap x) = P.hodgeSharp μ (f.coweightMap y) := by
  simpa using congrArg (Coinvariants.map _ _ (f.fundamentalGroupIntertwiningMap hf)) h

end Sharp

/-! ### The rational invariant -/

/-- **Functoriality of the rational Hodge invariant**: the extension to `ℚ` of the coweight map
sends `y^◇` to `f(y)^◇`, if `f` carries simple roots to simple roots. -/
theorem baseChange_coweightMap_hodgeDiamond [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {μ : Γ →* P.Aut} {μ' : Γ →* Q.Aut} [Finite ι]
    [Finite ι₂] [P.flip.IsReduced] [Q.flip.IsReduced] [IsSmooth (P.dualGaloisRepresentation μ)]
    [IsSmooth (Q.dualGaloisRepresentation μ')]
    (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
      P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)
    {b : P.Base} {c : Q.Base} (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) (y : N₂) :
    f.coweightMap.baseChange ℚ (c.hodgeDiamond μ' y) = b.hodgeDiamond μ (f.coweightMap y) := by
  let F : (Q.dualGaloisRepresentation μ').IntertwiningMap (P.dualGaloisRepresentation μ) :=
    ⟨f.coweightMap, hf⟩
  have h := IntertwiningMap.map_smoothAverage ((Q.dualGaloisRepresentation μ').baseChange ℚ)
    (hasUnitProOrder_of_algebra ℚ) (F.baseChange ℚ) (1 ⊗ₜ Q.flip.dominantRepresentative c.flip y)
  rw [IntertwiningMap.baseChange_tmul, ← IntertwiningMap.coe_toLinearMap,
    IntertwiningMap.toLinearMap_baseChange] at h
  have hdom := f.flip.weightMap_dominantRepresentative (b := c.flip) (c := b.flip)
    (by simpa using hbase) y
  rw [flip_weightMap] at hdom
  rw [← c.hodgeDiamond_dominantRepresentative, ← b.hodgeDiamond_dominantRepresentative, ← hdom,
    c.hodgeDiamond_of_mem_dominantChamber _ (dominantRepresentative_mem_dominantChamber _ _ _),
    b.hodgeDiamond_of_mem_dominantChamber _
      (hdom ▸ dominantRepresentative_mem_dominantChamber _ _ _)]
  exact h

end RootPairing.Hom

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.RootSystem.HodgeInvariants
import TauCeti.LinearAlgebra.RootSystem.Base.SpanInt

/-!
# Functoriality of the Hodge invariants

Let `f : P.Hom Q` be a morphism of root data. Its coweight map goes from the cocharacters of `Q` to
those of `P`. For example, a central extension `G' → G` of split reductive groups, or the projection
of a group to its adjoint group, gives such a morphism from the root datum of the target to that of
the source, and the coweight map is the map on cocharacters. Let a group `Γ` act on `P` and `Q`, and
let the coweight map be equivariant. This file shows that the coweight map is compatible with the
two Hodge invariants of a cocharacter `y` of `Q`:

* it induces a map `π₁(Q)_Γ → π₁(P)_Γ` which sends `y^♯` to `f(y)^♯`;
* if `f` carries simple roots to simple roots, its extension to `ℚ` sends `y^◇` to `f(y)^◇`.

The coweight map need be neither injective nor surjective. Its extension to `ℚ` preserves and
reflects the order given by the simple coroots on each coset of the span of the coroots.

## Main definitions

* `RootPairing.Hom.fundamentalGroupIntertwiningMap`: the equivariant map of algebraic fundamental
  groups induced by an equivariant morphism of root data.

## Main results

* `RootPairing.Hom.coinvariantsMap_fundamentalGroupIntertwiningMap_hodgeSharp`: functoriality of the
  integral invariant.
* `RootPairing.Hom.mem_basedAut_iff_of_equivariant`: an element of `Γ` preserves the base of `P`
  exactly when it preserves that of `Q`.
* `RootPairing.Hom.baseChange_coweightMap_hodgeDiamond`: functoriality of the rational invariant.
* `RootPairing.Hom.rootConeLE_baseChange_coweightMap_iff`: the comparison of rational coweights.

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

/-- **The map of algebraic fundamental groups** `N₂ ⧸ ℤΦ₂^∨ → N ⧸ ℤΦ^∨` induced by a morphism of
root data whose coweight map is equivariant. -/
noncomputable def fundamentalGroupIntertwiningMap :
    (Q.fundamentalGroupRepresentation μ').IntertwiningMap (P.fundamentalGroupRepresentation μ) where
  toLinearMap := Submodule.mapQ _ _ f.coweightMap fun _ ↦ f.coweightMap_mem_corootSpan
  isIntertwining' γ := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa using congrArg Submodule.Quotient.mk (LinearMap.congr_fun (hf γ) x)

/-- The map of algebraic fundamental groups sends the class of `y` to the class of its image under
the coweight map. -/
@[simp]
theorem fundamentalGroupIntertwiningMap_mk (y : N₂) :
    f.fundamentalGroupIntertwiningMap hf (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (f.coweightMap y) :=
  (rfl)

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

variable {b : P.Base} {c : Q.Base}

/-! ### The action on the indices -/

section Index

variable [Monoid Γ] {μ : Γ →* P.Aut} {μ' : Γ →* Q.Aut}
  (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
    P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)

include hf in
/-- If the coweight map is equivariant, so is the bijection of the root indices. -/
theorem indexEquiv_indexEquiv (γ : Γ) (i : ι) :
    f.indexEquiv ((μ γ).indexEquiv i) = (μ' γ).indexEquiv (f.indexEquiv i) := by
  have h := LinearMap.congr_fun (hf γ) (Q.coroot (f.indexEquiv i))
  simp only [LinearMap.comp_apply, dualGaloisRepresentation_coroot, coroot_coweightMap_apply,
    _root_.Equiv.symm_apply_apply, P.coroot.injective.eq_iff] at h
  rw [← h, _root_.Equiv.apply_symm_apply]

include hf in
/-- If the coweight map is equivariant and `f` carries simple roots to simple roots, an element of
`Γ` preserves the base of the source exactly when it preserves that of the target. -/
theorem mem_basedAut_iff_of_equivariant
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) (γ : Γ) :
    μ γ ∈ b.basedAut ↔ μ' γ ∈ c.basedAut := by
  simp_rw [Base.mem_basedAut_iff_forall_mem_support]
  refine ⟨fun h i hi ↦ ?_, fun h i hi ↦ ?_⟩
  · obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
    rw [← f.indexEquiv_indexEquiv hf]
    exact hbase _ (h i ((f.indexEquiv_mem_support_iff hbase i).mp hi))
  · rw [← f.indexEquiv_mem_support_iff hbase, f.indexEquiv_indexEquiv hf]
    exact h _ (hbase i hi)

end Index

/-! ### The rational invariant -/

/-- **Functoriality of the rational Hodge invariant**: the extension to `ℚ` of the coweight map
sends `y^◇` to `f(y)^◇`, if `f` carries simple roots to simple roots. -/
theorem baseChange_coweightMap_hodgeDiamond [Group Γ] [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {μ : Γ →* P.Aut} {μ' : Γ →* Q.Aut} [Finite ι]
    [Finite ι₂] [P.flip.IsReduced] [Q.flip.IsReduced] [IsSmooth (P.dualGaloisRepresentation μ)]
    [IsSmooth (Q.dualGaloisRepresentation μ')]
    (hf : ∀ γ, f.coweightMap ∘ₗ Q.dualGaloisRepresentation μ' γ =
      P.dualGaloisRepresentation μ γ ∘ₗ f.coweightMap)
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) (y : N₂) :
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

/-- **Comparison of rational coweights along a morphism of root data.** Let `f` carry simple roots
to simple roots. For vectors `x` and `y` of `ℚ ⊗ N₂` which differ by a rational combination of
coroots, `y` is above `x` in the rational cone of the simple coroots exactly when this holds for
their images in `ℚ ⊗ N`. -/
theorem rootConeLE_baseChange_coweightMap_iff [Module.Free ℤ M] [Module.Finite ℤ M]
    [Module.Free ℤ M₂] [Module.Finite ℤ M₂]
    (hbase : ∀ i ∈ b.support, f.indexEquiv i ∈ c.support) {x y : ℚ ⊗[ℤ] N₂}
    (hxy : y - x ∈ (Q.flip.baseChange ℚ).rootSpan ℚ) :
    (P.flip.baseChange ℚ).rootConeLE (b.flip.baseChange ℚ) (f.coweightMap.baseChange ℚ x)
        (f.coweightMap.baseChange ℚ y) ↔
      (Q.flip.baseChange ℚ).rootConeLE (c.flip.baseChange ℚ) x y := by
  have hmap : f.coweightMap.baseChange ℚ = (f.flip.baseChange ℚ).weightMap := by
    rw [weightMap_baseChange, flip_weightMap]
  rw [hmap]
  refine (f.flip.baseChange ℚ).rootConeLE_weightMap_iff (b := c.flip.baseChange ℚ)
    (b.flip.baseChange ℚ) (fun i hi ↦ ?_) hxy
  obtain ⟨i, rfl⟩ := f.indexEquiv.surjective i
  simpa using (f.indexEquiv_mem_support_iff hbase i).mp (by simpa using hi)

end RootPairing.Hom

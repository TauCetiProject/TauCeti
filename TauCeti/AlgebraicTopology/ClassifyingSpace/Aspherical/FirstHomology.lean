/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.ClassifyingSpace.Aspherical.Homology
public import TauCeti.AlgebraicTopology.Homotopy.Hurewicz.One.Basic
import TauCeti.AlgebraicTopology.ClassifyingSpace.Homology.Loop

/-!
# The first homology of a CW `K(G, 1)`

Let `X` be an aspherical Hausdorff CW complex with a base point `x` and an identification
`Ψ : π₁(X, x) ≃* G`, and let `k` be a commutative ring in the common universe of `G` and `X`. This
file evaluates the comparison `TauCeti.IsAspherical.singularHomologyIsoGroupHomology` of `H₁(X; k)`
with the group homology `H₁(G, k)` on the class of a loop `γ` at `x`: the value is the class of the
`1`-cycle `(Ψ γ)⁻¹` with coefficient `1`, which is minus the class of `Ψ γ`.

The inverse comes from the action of `G` on the universal cover `EG` of Milnor's classifying space
`BG`. The pointed comparison `X → BG` induces `Ψ` on fundamental groups. The image of `γ` under it
lifts to a path in `EG` from the base vertex `e` to `(Ψ γ)⁻¹ • e`, while in the bar resolution the
generator `[g]` has boundary `g • [] - []`.

If `k` is isomorphic to `ℤ`, the comparison is therefore the negative of the isomorphism
`H₁(X; k) ≅ Gᵃᵇ ≅ H₁(G, k)` given by the Hurewicz theorem. Such a ring is `ℤ` itself for `G` and `X`
in `Type`, and `ULift ℤ` in any universe.

## Main results

* `TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_loopClass` and
  `TauCeti.IsAspherical.singularHomologyIsoGroupHomology_hom_loopClass_eq_neg`: the comparison
  sends the class of `γ` to the class of `(Ψ γ)⁻¹`, which is minus the class of `Ψ γ`.
* `H1AddEquivOfIsTrivial_singularHomologyIsoGroupHomology_hurewiczHomologyAddEquiv`, in the same
  namespace: for `k ≃+* ℤ`, the Hurewicz isomorphism followed by the comparison and by
  `H₁(G, k) ≅ Gᵃᵇ ⊗ k` sends the class of `p` to minus the class of `Ψ p` tensored with `1`.

## References

* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Theorem 2A.1, p. 166,
  and Section 1.B.
* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Sections II.3 and II.4.
-/

public section

open CategoryTheory FundamentalGroup TauCeti.HurewiczOne groupHomology

universe u

namespace TauCeti

namespace IsAspherical

variable {G : Type u} [Group G] {X : Type u} [TopologicalSpace X] [T2Space X]
  [Topology.CWComplex (Set.univ : Set X)] {x : X} (hX : IsAspherical X x)
  (Ψ : FundamentalGroup X x ≃* G) (k : Type u) [CommRing k]

/-- **The comparison sends a loop to the inverse of its label.** Under
`TauCeti.IsAspherical.singularHomologyIsoGroupHomology`, the class of a loop `γ` at `x` corresponds
to the class of the `1`-cycle `(Ψ γ)⁻¹` with coefficient `1`. -/
theorem singularHomologyIsoGroupHomology_hom_loopClass (γ : Path x x) :
    (hX.singularHomologyIsoGroupHomology Ψ k 1).hom
        (H₁AddEquivHomology k (TopCat.of X) (loopClass k γ)) =
      H1π (Rep.trivial k G k) ((cycles₁IsoOfIsTrivial (Rep.trivial k G k)).inv
        (Finsupp.single (Ψ (fromPath (.mk γ)))⁻¹ 1)) := by
  have h := classifyingSpaceSingularHomologyIsoGroupHomology_homologyMap_loopClass k
    (hX.classifyingSpaceHomotopyEquiv Ψ).toFun
    (hX.classifyingSpaceHomotopyEquiv_toFun_basepoint Ψ) γ
  rw [classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ] at h
  rw [hX.singularHomologyIsoGroupHomology_hom_eq Ψ k 1 _
    (classifyingSpaceFundamentalGroupMulEquiv_mapOfEq_classifyingSpaceHomotopyEquiv hX Ψ),
    ModuleCat.comp_apply]
  exact h

/-- **The comparison sends a loop to minus its label.** The class of a loop `γ` at `x` corresponds
to minus the class of the `1`-cycle `Ψ γ` with coefficient `1`. -/
theorem singularHomologyIsoGroupHomology_hom_loopClass_eq_neg (γ : Path x x) :
    (hX.singularHomologyIsoGroupHomology Ψ k 1).hom
        (H₁AddEquivHomology k (TopCat.of X) (loopClass k γ)) =
      -H1π (Rep.trivial k G k) ((cycles₁IsoOfIsTrivial (Rep.trivial k G k)).inv
        (Finsupp.single (Ψ (fromPath (.mk γ))) 1)) := by
  rw [singularHomologyIsoGroupHomology_hom_loopClass]
  exact TauCeti.groupHomology.H1π_cycles₁IsoOfIsTrivial_inv_single_inv (A := Rep.trivial k G k) _ _

variable {k} in
open TensorProduct in
/-- **`H₁(X; k) ≅ Gᵃᵇ` through the comparison.** Let `e : k ≃+* ℤ`. The Hurewicz isomorphism with
coefficients in `k`, followed by the comparison of `X` with the group homology of `G` and by
Mathlib's `H₁(G, k) ≅ Gᵃᵇ ⊗ k`, sends the class of `p : π₁(X, x)` to minus the class of `Ψ p`
tensored with `1`. -/
theorem H1AddEquivOfIsTrivial_singularHomologyIsoGroupHomology_hurewiczHomologyAddEquiv
    (e : k ≃+* ℤ) (p : FundamentalGroup X x) :
    haveI := hX.pathConnectedSpace
    H1AddEquivOfIsTrivial (Rep.trivial k G k)
        ((hX.singularHomologyIsoGroupHomology Ψ k 1).hom
          (hurewiczHomologyAddEquiv (X := TopCat.of X) x e
            (Additive.ofMul (Group.Abelianization.of p)))) =
      -(Additive.ofMul (Group.Abelianization.of (Ψ p)) ⊗ₜ[ℤ] (1 : k)) := by
  have := hX.pathConnectedSpace
  obtain ⟨γ, rfl⟩ : ∃ γ : Path x x, fromPath (.mk γ) = p := ⟨_, fromPath_mk_out p⟩
  have h := hX.singularHomologyIsoGroupHomology_hom_loopClass_eq_neg Ψ k γ
  rw [← hurewiczHomologyAddEquiv_ofMul_of_mk (X := TopCat.of X) e γ] at h
  refine (congrArg (H1AddEquivOfIsTrivial (Rep.trivial k G k)) h).trans ?_
  rw [map_neg]
  exact congrArg _ (H1AddEquivOfIsTrivial_single (A := Rep.trivial k G k) _ _)

end IsAspherical

end TauCeti

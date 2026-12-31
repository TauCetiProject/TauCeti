/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra.Reversal
public import TauCeti.AlgebraicTopology.DGLocalSystem.RankOne

/-!
# The augmentation of the twist by a rank-one local system

Let `L` be a rank-one local system on a pointed space `(B, b)` and `Φ^L` its twist
(`TauCeti.RankOneLocalSystem.twist`), the automorphism of the chain algebra `C_*(Ω_b B; R)` scaling
a cube of loops by the unit by which `L` acts on its origin. The composite `ε ∘ Φ^L` with the
augmentation counts the `0`-chains of loops weighted by the holonomy of `L`: it is the character of
the loop chains through which they act on the fibre `R` of `L`. It factors through the group ring
`R[π₁(B, b)]`, as the algebra map of the character by which the loops act
(`TauCeti.RankOneLocalSystem.loopChainAugmentation_twist`), and reversing the loops replaces `L` by
its inverse
(`TauCeti.RankOneLocalSystem.loopChainAugmentation_twist_unop_loopChainReversal`).

## Main results

In the namespace `TauCeti.RankOneLocalSystem`:

* `loopChainAugmentation_twist`: `ε ∘ Φ^L` through the group ring of the fundamental group.
* `loopChainAugmentation_twist_cubicalChainPoint`, `loopChainAugmentation_twist_cubicalChainSumMap`:
  its values on point chains and on push-forwards into the Moore loops.
* `loopChainAugmentation_twist_unop_loopChainReversal`: reversing loops inverts `L`.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Floer homology with DG coefficients.
  Applications to cotangent bundles*, arXiv:2404.07953, §2.3.
-/

public section

namespace TauCeti

namespace RankOneLocalSystem

universe u

variable {B : Type u} [TopologicalSpace B] {b : B} {R : Type u} [CommRing R]
  (L : RankOneLocalSystem B b R)

/-- **The augmentation after the twist by `L`** is the composite of the degree-zero ring map to the
group ring `R[π₁(B, b)]` with the algebra map sending the class of a loop `γ` to the unit by which
`γ` acts on `L`. This character is the monodromy of `L⁻¹`, since the monodromy of `L` sends the
class of `γ` to the inverse of that unit
(`TauCeti.RankOneLocalSystem.monodromy_fundamentalGroupHom`). -/
theorem loopChainAugmentation_twist (a : loopChainAlgebra B b R) :
    loopChainAugmentation B b R (L.twist a) =
      MonoidAlgebra.lift R R (FundamentalGroup B b) ((Units.coeHom R).comp L⁻¹.monodromy)
        (loopChainToGroupAlgebra B b R a) := by
  have ha : a ∈ Submodule.span R (Set.range fun p : Σ n, SingularCube (MooreLoopSpace B b) n ↦
      cubicalChainLof (MooreLoopSpace B b) R p.1
        (NormalizedCubicalChain.ofCube (MooreLoopSpace B b) R p.2)) := by
    rw [span_cubicalChainLof_ofCube_eq_top]
    exact Submodule.mem_top
  induction ha using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨⟨n, σ⟩, rfl⟩ := h
    rw [twist_lof_ofCube, map_smul]
    cases n with
    | zero =>
      rw [SingularCube.eq_point σ]
      simp
    | succ n => simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => simp only [map_smul, hx]

/-- The twist by `L` followed by the augmentation sends the point chain of a loop `γ` to the unit by
which `γ` acts on `L`. -/
@[simp]
theorem loopChainAugmentation_twist_cubicalChainPoint (γ : MooreLoopSpace B b) :
    loopChainAugmentation B b R (L.twist (cubicalChainPoint (MooreLoopSpace B b) R γ)) = L.ρ γ := by
  simp [loopChainAugmentation_twist]

/-- **The augmentation of the twist of a push-forward into the Moore loops** counts the `0`-chain
weighted by the holonomy of `L`: for `e : Z → Ω_b B` and a chain on `Z` with `0`-dimensional part
`∑ r_z [z]`, it is `∑ r_z ρ(e z)`. -/
theorem loopChainAugmentation_twist_cubicalChainSumMap {Z : Type*} [TopologicalSpace Z]
    (e : C(Z, MooreLoopSpace B b)) (a : normalizedCubicalChainAlgebra Z R) :
    loopChainAugmentation B b R (L.twist (cubicalChainSumMap R e a)) =
      (NormalizedCubicalChain.zeroEquiv Z R (a 0)).sum fun z r ↦ r * (L.ρ (e z) : R) := by
  rw [loopChainAugmentation_twist, loopChainToGroupAlgebra_cubicalChainSumMap, map_finsuppSum]
  exact Finsupp.sum_congr fun z _ ↦ by simp

/-- **Reversing the loops inverts the local system**: the augmentation of the twist by `L` of the
reversal of a chain on the loops is the augmentation of its twist by `L⁻¹`, since a reversed loop
acts by the inverse unit. -/
theorem loopChainAugmentation_twist_unop_loopChainReversal (a : loopChainAlgebra B b R) :
    loopChainAugmentation B b R (L.twist (GradedOpposite.unop
        (cubicalChainInternalGrading (MooreLoopSpace B b) R) (loopChainReversal B b R a))) =
      loopChainAugmentation B b R (L⁻¹.twist a) := by
  rw [loopChainAugmentation_twist, loopChainAugmentation_twist,
    loopChainToGroupAlgebra_unop_loopChainReversal]
  induction loopChainToGroupAlgebra B b R a using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single g r => simp

end RankOneLocalSystem

end TauCeti

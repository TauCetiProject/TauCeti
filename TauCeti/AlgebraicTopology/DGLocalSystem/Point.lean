/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.DGLocalSystem.LoopAlgebra
import TauCeti.AlgebraicTopology.Singular.Cubical.MonoidAlgebra.Augmentation

/-!
# The loop chain algebra of a point

The Moore loop space `Ω(pt)` of a point is not a point: a Moore loop of a point is determined by
its duration, and the duration is a homeomorphism `Ω(pt) ≃ₜ [0, ∞)`
(`TauCeti.MooreLoopSpace.lengthHomeomorph`) under which concatenation of loops is addition of
durations. So the DG algebra `C^□_*(Ω(pt); R)` over which DG local systems on a point are modules
is the DG algebra of cubical chains of the additive monoid `[0, ∞)`, written multiplicatively as
`Multiplicative ℝ≥0`:

* for every space `X` and `x ∈ X`, the chains on the constant loops are a retract of the loop
  chains, `C_*(length) ∘ C_*(const) = id`
  (`TauCeti.cubicalChainDGAlgHom_lengthHom_comp_constOfLengthHom`);
* when `X` is a point, the two are inverse isomorphisms of DG algebras
  (`TauCeti.cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom`,
  `TauCeti.bijective_cubicalChainDGAlgHom_lengthHom`), compatible with the augmentations as every
  morphism induced by a continuous monoid homomorphism is
  (`TauCeti.cubicalChainAugmentation_comp_dgAlgHom`).

The augmentation `C_*(Ω_x X; R) → R` is a quasi-isomorphism whenever `Ω_x X` is contractible
(`TauCeti.bijective_cohomologyMap_loopChainAugmentation`). Since `Ω(pt)` is contractible
(`TauCeti.MooreLoopSpace.contractibleSpace_of_subsingleton`), the loop chains of a point are the
ground ring up to quasi-isomorphism, `C_*(Ω(pt)) ≃ R`, although they are not `R` itself.

## Main results

* `TauCeti.bijective_cubicalChainDGAlgHom_lengthHom`: `C^□_*(Ω(pt); R) ≅ C^□_*([0, ∞); R)` as
  DG algebras, through the duration of loops.
* `TauCeti.bijective_cohomologyMap_loopChainAugmentation`: the augmentation of the loop chains is
  a quasi-isomorphism when the loop space is contractible, in particular for a point.

## References

* J.-F. Barraud, M. Damian, V. Humilière, A. Oancea, *Morse homology with differential graded
  coefficients*, Progress in Mathematics 360, Birkhäuser, 2025, Chapter 2.
* J. C. Moore, *Le théorème de Freudenthal, la suite exacte de James et l'invariant de Hopf
  généralisé*, Séminaire Henri Cartan 7 (1954–1955), exposé 22.
-/

public section

open scoped NNReal

namespace TauCeti

variable {X : Type*} [TopologicalSpace X] (x : X) (R : Type*) [CommRing R]

open MooreLoopSpace

/-- **The chains on the constant loops are a retract of the loop chains**: pushing chains of
`[0, ∞)` forward to the constant loops of these durations and back along the duration is the
identity of `C^□_*([0, ∞); R)`. -/
theorem cubicalChainDGAlgHom_lengthHom_comp_constOfLengthHom :
    (cubicalChainDGAlgHom R (lengthHom x)).comp (cubicalChainDGAlgHom R (constOfLengthHom x)) =
      DGAlgHom.id (cubicalChain_isDGAlgebra (Multiplicative ℝ≥0) R) := by
  rw [← cubicalChainDGAlgHom_comp, lengthHom_comp_constOfLengthHom, cubicalChainDGAlgHom_id]

/-- **The loop chains of a point are the chains on the constant loops**: when `X` is a point,
pushing loop chains forward along the duration and back to the constant loops is the identity of
`C^□_*(Ω_x X; R)`. -/
theorem cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom [Subsingleton X] :
    (cubicalChainDGAlgHom R (constOfLengthHom x)).comp (cubicalChainDGAlgHom R (lengthHom x)) =
      DGAlgHom.id (loopChain_isDGAlgebra X x R) := by
  rw [← cubicalChainDGAlgHom_comp, constOfLengthHom_comp_lengthHom, cubicalChainDGAlgHom_id]

/-- **`C^□_*(Ω(pt); R) ≅ C^□_*([0, ∞); R)`**: when `X` is a point, the DG algebra morphism induced
by the duration of Moore loops, from the loop chains to the chains of the half-line under addition
of durations, is bijective. Its inverse is induced by the constant loops
(`TauCeti.cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom`). -/
theorem bijective_cubicalChainDGAlgHom_lengthHom [Subsingleton X] :
    Function.Bijective (cubicalChainDGAlgHom R (lengthHom x)) := by
  refine Function.bijective_iff_has_inverse.2 ⟨cubicalChainDGAlgHom R (constOfLengthHom x),
    fun a ↦ ?_, fun a ↦ ?_⟩
  · rw [← DGAlgHom.comp_apply, cubicalChainDGAlgHom_constOfLengthHom_comp_lengthHom,
      DGAlgHom.id_apply]
  · rw [← DGAlgHom.comp_apply, cubicalChainDGAlgHom_lengthHom_comp_constOfLengthHom,
      DGAlgHom.id_apply]

/-- **The loop chains of a contractible loop space are quasi-isomorphic to the ground ring**: when
the Moore loop space `Ω_x X` is contractible, the augmentation `C_*(Ω_x X; R) → R` induces a
bijection on cohomology. This applies to a point, whose Moore loop space is contractible
(`TauCeti.MooreLoopSpace.contractibleSpace_of_subsingleton`). -/
theorem bijective_cohomologyMap_loopChainAugmentation [ContractibleSpace (MooreLoopSpace X x)] :
    Function.Bijective (loopChainAugmentation X x R).cohomologyMap := by
  rw [loopChainAugmentation_def]
  exact bijective_cohomologyMap_cubicalChainAugmentation

end TauCeti

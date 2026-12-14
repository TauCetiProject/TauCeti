/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.RealProjective.Inclusion
public import TauCeti.Topology.CWComplex.Classical.RealProjective.Grassmannian
public import TauCeti.Topology.Homotopy.HomotopyGroup.ConnectedMap.Colimit

/-!
# Connectivity of the stages `RPᴺ → RP∞`

The infinite real projective space `RP∞` is the rank-one infinite Grassmannian
`TauCeti.infiniteGrassmannian ℝ 1`, the colimit in `TopCat` of the finite projective spaces along
the inclusions `RPⁿ ⊆ RPⁿ⁺¹`, with its final topology. The stage `RPᴺ → RP∞`
(`TauCeti.RealProjectiveSpace.toInfiniteGrassmannian`) is `N`-connected
(`TauCeti.RealProjectiveSpace.isNConnected_toInfiniteGrassmannian`). Indeed the inclusion
`RPᵐ → RPᵐ⁺¹` is the inclusion of the `m`-skeleton, hence `m`-connected
(`TauCeti.RealProjectiveSpace.isNConnected_inclusion`), and in a sequential colimit of `T1` spaces
along closed embeddings every compact set lies in a finite stage, so the stage `N` is as connected
as the maps after it (`TauCeti.TopCat.isNConnected_ι_app_of_isColimit`).

## Main declarations

* `TauCeti.RealProjectiveSpace.isNConnected_toInfiniteGrassmannian`: the stage `RPᴺ → RP∞` is
  `N`-connected.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Section 4.1, Corollary 4.12 and Proposition 4.13.
-/

public section

noncomputable section

open CategoryTheory

namespace TauCeti.RealProjectiveSpace

/-- **The stage `RPᴺ → RP∞` is `N`-connected.** The finite Grassmannians `Gr₁(ℝᵐ⁺¹) ≅ RPᵐ` form a
sequence along the inclusions of skeleta, which are `m`-connected, and `RP∞` is its colimit along
closed embeddings. -/
theorem isNConnected_toInfiniteGrassmannian (N : ℕ) :
    (toInfiniteGrassmannian N).IsNConnected N := by
  have hc := infiniteGrassmannian.isColimit ℝ 1
  have hι (m : ℕ) : Topology.IsEmbedding ((infiniteGrassmannian.cocone ℝ 1).ι.app m) :=
    finiteGrassmannian.isClosedEmbedding_toInfinite.isEmbedding
  -- From `Gr₁(ℝᴺ⁺¹)` on, the one-step maps of the sequence are the inclusions `RPᵐ → RPᵐ⁺¹`, read
  -- through the homeomorphisms `RPᵐ ≃ₜ Gr₁(ℝᵐ⁺¹)`.
  have hF (m : ℕ) (hm : N + 1 ≤ m) :
      ((infiniteGrassmannian.diagram ℝ 1).map (homOfLE m.le_succ)).hom.IsNConnected N := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (by omega : 1 ≤ m)
    have hsq : (homeomorphFiniteGrassmannian (m + 1)).toContinuousMap.comp (inclusion m) =
        ((infiniteGrassmannian.diagram ℝ 1).map (homOfLE (m + 1).le_succ)).hom.comp
          (homeomorphFiniteGrassmannian m).toContinuousMap :=
      ContinuousMap.ext fun p ↦ (homeomorphFiniteGrassmannian_inclusion m p).trans
        ((finiteGrassmannian.ambientInclusion_succ _).symm.trans
          (infiniteGrassmannian.diagram_map_apply 1 (homOfLE (m + 1).le_succ) _).symm)
    exact ((homeomorphFiniteGrassmannian m).isWeakHomotopyEquivalence.isNConnected_iff_of_comp_eq
      (homeomorphFiniteGrassmannian (m + 1)).isWeakHomotopyEquivalence hsq).2
      ((isNConnected_inclusion m).mono (by omega))
  have : ∀ m, T1Space ((infiniteGrassmannian.diagram ℝ 1).obj m) := fun m ↦
    inferInstanceAs (T1Space (finiteGrassmannian ℝ 1 m))
  have hstage := TopCat.isNConnected_ι_app_of_isColimit hc hι hF
  -- The stage `RPᴺ → RP∞` is the stage `Gr₁(ℝᴺ⁺¹) → RP∞` after the homeomorphism.
  have heq : toInfiniteGrassmannian N = ((infiniteGrassmannian.cocone ℝ 1).ι.app (N + 1)).hom.comp
      (homeomorphFiniteGrassmannian N).toContinuousMap :=
    ContinuousMap.ext fun p ↦ (toInfiniteGrassmannian_apply N p).trans
      (infiniteGrassmannian.cocone_ι_app_apply 1 (N + 1) _).symm
  rw [heq]
  exact ((homeomorphFiniteGrassmannian N).isWeakHomotopyEquivalence.isNConnected_comp_iff').2
    hstage

end TauCeti.RealProjectiveSpace

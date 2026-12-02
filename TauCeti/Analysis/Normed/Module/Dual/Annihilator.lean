/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.LocallyConvex.WeakDual.Annihilator

/-!
# Dual pairing: lattice laws for continuous annihilators

For `topDualPairing` and its flip, `Submodule.orthogonalBilin_sup` gives the sum laws.
The intersection laws use
`Submodule.orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure` and
`Submodule.map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure`. For annihilators
one takes the closure of their sum in the weak-star topology via `StrongDual.toWeakDual`;
for preannihilators one takes it in the original topology. In both formulas one takes the
closures of the input subspaces before intersecting them.
-/

public section

namespace Submodule

variable {𝕜 E : Type*} [RCLike 𝕜] [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
  [ContinuousAdd E] [PolynormableSpace 𝕜 E]

/-- The annihilator of the intersection of the closures of `S` and `T` is the
weak-star closure of the sum of their annihilators. -/
theorem orthogonalBilin_inf_topDualPairing (S T : Submodule 𝕜 E) :
    ((S.topologicalClosure ⊓ T.topologicalClosure).orthogonalBilin
      (topDualPairing 𝕜 E).flip).map StrongDual.toWeakDual.toLinearMap =
      ((S.orthogonalBilin (topDualPairing 𝕜 E).flip ⊔
        T.orthogonalBilin (topDualPairing 𝕜 E).flip).map
        StrongDual.toWeakDual.toLinearMap).topologicalClosure := by
  have hsum : (S.orthogonalBilin (topDualPairing 𝕜 E).flip ⊔
      T.orthogonalBilin (topDualPairing 𝕜 E).flip).orthogonalBilin (topDualPairing 𝕜 E) =
      S.topologicalClosure ⊓ T.topologicalClosure := by
    simp only [orthogonalBilin_sup,
      orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure]
  rw [← hsum, map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure]

/-- The preannihilator of the intersection of the weak-star closures of `G` and `H` is the
closure in `E` of the sum of their preannihilators. -/
theorem preannihilator_inf_topDualPairing (G H : Submodule 𝕜 (StrongDual 𝕜 E)) :
    (((G.map StrongDual.toWeakDual.toLinearMap).topologicalClosure ⊓
        (H.map StrongDual.toWeakDual.toLinearMap).topologicalClosure).comap
      StrongDual.toWeakDual.toLinearMap).orthogonalBilin (topDualPairing 𝕜 E) =
      (G.orthogonalBilin (topDualPairing 𝕜 E) ⊔
        H.orthogonalBilin (topDualPairing 𝕜 E)).topologicalClosure := by
  have hcomap : (((G.map StrongDual.toWeakDual.toLinearMap).topologicalClosure ⊓
        (H.map StrongDual.toWeakDual.toLinearMap).topologicalClosure).comap
      StrongDual.toWeakDual.toLinearMap) =
      (G.orthogonalBilin (topDualPairing 𝕜 E) ⊔
        H.orthogonalBilin (topDualPairing 𝕜 E)).orthogonalBilin (topDualPairing 𝕜 E).flip := by
    rw [comap_inf, ← map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure G,
      ← map_orthogonalBilin_flip_orthogonalBilin_eq_topologicalClosure H]
    simp only [comap_map_eq_of_injective StrongDual.toWeakDual.injective, orthogonalBilin_sup]
  rw [hcomap, orthogonalBilin_orthogonalBilin_topDualPairing_eq_topologicalClosure]

end Submodule

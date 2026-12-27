/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cellular.EulerCharacteristic.Sphere
public import TauCeti.Geometry.Manifold.PoincareConjecture
import TauCeti.AlgebraicTopology.Sphere.SimplyConnected
import TauCeti.Topology.CWComplex.Classical.ULift

/-!
# Exotic spheres

A smooth `n`-manifold `M` is an **exotic `n`-sphere** (`TauCeti.IsExoticSphere n M`) if it is
homeomorphic, but not diffeomorphic, to the unit sphere `Sⁿ` of `ℝⁿ⁺¹` with its standard smooth
structure. The smooth atlas of `M` is part of the data, so the same topological space can be exotic
for one atlas and standard for another; `Sⁿ` with its own atlas is not exotic
(`TauCeti.not_isExoticSphere_sphere`), and the notion is invariant under diffeomorphism
(`Diffeomorph.isExoticSphere_iff`). The model `ℝⁿ` has no boundary.

The homeomorphism to `Sⁿ` makes an exotic sphere Hausdorff, compact and second countable, simply
connected when `2 ≤ n` (`TauCeti.IsExoticSphere.simplyConnectedSpace`), of finite CW type, and of
Euler characteristic `χ(Sⁿ) = 1 + (-1)ⁿ` (`TauCeti.IsExoticSphere.eulerChar_eq`), which is `2`
for `n = 4`.

Mathlib's smooth Poincaré statement `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n`
asks that every smooth atlas on `M` for which `M` is homotopy equivalent to `Sⁿ` make `M`
diffeomorphic to `Sⁿ`. A homeomorphism is a homotopy equivalence, so an exotic sphere is a
counterexample to it (`TauCeti.IsExoticSphere.not_nonemptyDiffeomorphSphere`), and the existence of
an exotic `n`-sphere refutes the smooth Poincaré statement in dimension `n`
(`TauCeti.not_forall_nonemptyDiffeomorphSphere_of_exists_isExoticSphere`). Likewise an exotic
`n`-sphere, `2 ≤ n`, is a closed simply connected smooth `n`-manifold of Euler characteristic
`1 + (-1)ⁿ` that is not diffeomorphic to `Sⁿ`
(`TauCeti.exists_eulerChar_eq_of_exists_isExoticSphere`).

In dimension four the converses of the last two statements hold as well, but they need the
topological Poincaré conjecture: a smooth four-manifold homotopy equivalent to `S⁴`, or closed,
simply connected and of Euler characteristic two, is homeomorphic to `S⁴` by Freedman's theorem.
These converses are not proved here. Whether an exotic four-sphere exists is open.

## Main definitions

* `TauCeti.IsExoticSphere n M`: `M` is a smooth `n`-manifold homeomorphic but not diffeomorphic
  to `Sⁿ`.

## Main results

* `TauCeti.not_isExoticSphere_sphere`: the standard sphere is not exotic.
* `Diffeomorph.isExoticSphere_iff`: diffeomorphic smooth manifolds are exotic spheres together.
* `TauCeti.IsExoticSphere.compactSpace`, `TauCeti.IsExoticSphere.simplyConnectedSpace`,
  `TauCeti.IsExoticSphere.eulerChar_eq`: an exotic sphere is compact, simply connected in
  dimension at least two, and has the Euler characteristic of `Sⁿ`.
* `TauCeti.IsExoticSphere.not_nonemptyDiffeomorphSphere`: an exotic `n`-sphere violates the smooth
  Poincaré statement in dimension `n`.
* `TauCeti.not_forall_nonemptyDiffeomorphSphere_of_exists_isExoticSphere`: if an exotic `n`-sphere
  exists, the smooth Poincaré statement fails in dimension `n`.
* `TauCeti.exists_eulerChar_eq_of_exists_isExoticSphere`: if an exotic `n`-sphere exists, `2 ≤ n`,
  then some closed simply connected smooth `n`-manifold with `χ = 1 + (-1)ⁿ` is not diffeomorphic
  to `Sⁿ`.

## References

* J. Milnor, *On manifolds homeomorphic to the 7-sphere*, Ann. of Math. 64 (1956), 399–405.
* M. H. Freedman, *The topology of four-dimensional manifolds*, J. Differential Geom. 17 (1982),
  357–453.
* R. E. Gompf, A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in Mathematics
  20, American Mathematical Society, 1999, §9.4 (exotic structures on `S⁴`).
-/

public section

open Metric (sphere)
open ContinuousMap (HomotopyEquiv)
open scoped Manifold ContDiff

universe u

namespace TauCeti

variable (n : ℕ) (M : Type u) [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- A type `M` with an atlas modelled on `ℝⁿ` is an **exotic `n`-sphere** if the atlas is smooth
and `M` is homeomorphic, but not diffeomorphic, to the unit sphere `Sⁿ` of `ℝⁿ⁺¹` with its
standard smooth structure. -/
structure IsExoticSphere : Prop where
  /-- The atlas of `M` is smooth. -/
  isManifold : IsManifold (𝓡 n) ∞ M
  /-- `M` is homeomorphic to `Sⁿ`. -/
  nonempty_homeomorph : Nonempty (M ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
  /-- `M` is not diffeomorphic to `Sⁿ`. -/
  isEmpty_diffeomorph : IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)

/-- **The standard sphere is not exotic**: the identity is a diffeomorphism of `Sⁿ`. -/
theorem not_isExoticSphere_sphere :
    ¬ IsExoticSphere n (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  fun h ↦ h.isEmpty_diffeomorph.false (Diffeomorph.refl _ _ _)

namespace IsExoticSphere

variable {n M}

/-- An exotic sphere is Hausdorff. -/
theorem t2Space (h : IsExoticSphere n M) : T2Space M :=
  h.nonempty_homeomorph.some.isEmbedding.t2Space

/-- An exotic sphere is compact. -/
theorem compactSpace (h : IsExoticSphere n M) : CompactSpace M :=
  h.nonempty_homeomorph.some.symm.compactSpace

/-- An exotic sphere is second countable. -/
theorem secondCountableTopology (h : IsExoticSphere n M) : SecondCountableTopology M :=
  h.nonempty_homeomorph.some.secondCountableTopology

/-- An exotic `n`-sphere with `2 ≤ n` is simply connected. -/
theorem simplyConnectedSpace (h : IsExoticSphere n M) (hn : 2 ≤ n) : SimplyConnectedSpace M :=
  h.nonempty_homeomorph.some.toHomotopyEquiv.simplyConnectedSpace_of_sphere_euclideanSpace hn

/-- An exotic sphere has finite CW type. -/
theorem finiteCWType (h : IsExoticSphere n M) : FiniteCWType M :=
  (h.nonempty_homeomorph.some.trans Homeomorph.ulift.{u}.symm).finiteCWType

/-- **The Euler characteristic of an exotic sphere** is that of `Sⁿ`, namely `1 + (-1)ⁿ`; in
particular it is `2` for an exotic four-sphere. -/
theorem eulerChar_eq (h : IsExoticSphere n M) [FiniteCWType M] : eulerChar M = 1 + (-1) ^ n := by
  rw [(h.nonempty_homeomorph.some.trans Homeomorph.ulift.{u}.symm).eulerChar_eq, eulerChar_ulift,
    eulerChar_sphere finrank_euclideanSpace_fin]

/-- **An exotic `n`-sphere violates the smooth Poincaré statement in dimension `n`**: with its own
atlas it is homotopy equivalent, through its homeomorphism, but not diffeomorphic to `Sⁿ`. The
statement `ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere` is phrased for Hausdorff types;
an exotic sphere is Hausdorff (`TauCeti.IsExoticSphere.t2Space`). -/
theorem not_nonemptyDiffeomorphSphere [T2Space M] (h : IsExoticSphere n M) :
    ¬ HomotopyEquiv.NonemptyDiffeomorphSphere M n := fun hP ↦
  h.isEmpty_diffeomorph.false
    (hP ‹_› h.isManifold h.nonempty_homeomorph.some.toHomotopyEquiv).some

end IsExoticSphere

variable {n M} in
/-- **Being an exotic sphere is invariant under diffeomorphism**: for smooth `n`-manifolds `M` and
`N` and a diffeomorphism `M ≃ N`, `M` is an exotic `n`-sphere exactly when `N` is. -/
theorem _root_.Diffeomorph.isExoticSphere_iff {N : Type*} [TopologicalSpace N]
    [ChartedSpace (EuclideanSpace ℝ (Fin n)) N] [IsManifold (𝓡 n) ∞ M] [IsManifold (𝓡 n) ∞ N]
    (e : M ≃ₘ⟮𝓡 n, 𝓡 n⟯ N) : IsExoticSphere n M ↔ IsExoticSphere n N :=
  ⟨fun h ↦ ⟨‹_›, ⟨e.toHomeomorph.symm.trans h.nonempty_homeomorph.some⟩,
      ⟨fun d ↦ h.isEmpty_diffeomorph.false (e.trans d)⟩⟩,
    fun h ↦ ⟨‹_›, ⟨e.toHomeomorph.trans h.nonempty_homeomorph.some⟩,
      ⟨fun d ↦ h.isEmpty_diffeomorph.false (e.symm.trans d)⟩⟩⟩

/-- **An exotic sphere refutes the smooth Poincaré conjecture.** If an exotic `n`-sphere exists,
then the smooth `n`-dimensional Poincaré statement
`ContinuousMap.HomotopyEquiv.NonemptyDiffeomorphSphere M n` fails for some Hausdorff type `M`.

In dimension four the converse also holds, by Freedman's topological Poincaré conjecture; it is not
proved here. -/
theorem not_forall_nonemptyDiffeomorphSphere_of_exists_isExoticSphere {n : ℕ}
    (h : ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M),
      IsExoticSphere n M) :
    ¬ ∀ (M : Type u) [TopologicalSpace M] [T2Space M],
      HomotopyEquiv.NonemptyDiffeomorphSphere M n := fun hP ↦ by
  obtain ⟨M, _, _, hM⟩ := h
  have := hM.t2Space
  exact hM.not_nonemptyDiffeomorphSphere (hP M)

/-- **An exotic sphere is a closed simply connected smooth manifold with the Euler characteristic of
a sphere, not diffeomorphic to it.** If an exotic `n`-sphere exists, `2 ≤ n`, then there is a
compact, Hausdorff, simply connected smooth `n`-manifold of finite CW type with Euler characteristic
`1 + (-1)ⁿ`, which is `2` for `n = 4`, that is not diffeomorphic to `Sⁿ`.

In dimension four the converse also holds, by Freedman's recognition of homotopy four-spheres; it
is not proved here. -/
theorem exists_eulerChar_eq_of_exists_isExoticSphere {n : ℕ} (hn : 2 ≤ n)
    (h : ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M),
      IsExoticSphere n M) :
    ∃ (M : Type u) (_ : TopologicalSpace M) (_ : ChartedSpace (EuclideanSpace ℝ (Fin n)) M)
      (_ : IsManifold (𝓡 n) ∞ M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : SimplyConnectedSpace M) (_ : FiniteCWType M),
      eulerChar M = 1 + (-1) ^ n ∧
        IsEmpty (M ≃ₘ⟮𝓡 n, 𝓡 n⟯ sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) := by
  obtain ⟨M, _, _, hM⟩ := h
  have := hM.finiteCWType
  exact ⟨M, _, _, hM.isManifold, hM.t2Space, hM.compactSpace, hM.simplyConnectedSpace hn,
    this, hM.eulerChar_eq, hM.isEmpty_diffeomorph⟩

end TauCeti

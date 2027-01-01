/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.RootSystem.Base
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.Basic
import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.Closure
import TauCeti.Algebra.AlgebraicGroup.Hopf.KernelPoints
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.RootVector
import TauCeti.Algebra.AlgebraicGroup.SplitTorus.RootGroups.SimpleRoots

/-!
# The root groups in a closed subgroup

Let `G` be an affine group of finite type over a field `k` of characteristic zero, with a split
maximal torus `T` and root groups `x_i : 𝔾ₐ → G`, and let `B` be a closed subgroup of `G`, for
example a Borel subgroup containing `T`. The positive roots of `B` are defined by the Lie algebra:
`α_i` is positive if its root space lies in `Lie B` (`TauCeti.SplitMaximalTorus.IsPositiveRoot`).
This file reads positivity on points: `x_i(a)` lies in `B` exactly when `α_i` is positive or
`a = 0`, for points with values in any commutative `k`-algebra. The reason is that a closed subgroup
of `𝔾ₐ` in characteristic zero is trivial or everything.

So if `k` is algebraically closed, `G` is connected, `B` contains `T` and the members of a base `b`
of the root datum are positive, then `B(k)` and the root groups of the negatives of the members of
`b` generate `G(k)`.

## Main results

* `TauCeti.SplitMaximalTorus.RootGroups.rootPoints_mem_quotientPointsSubgroup_iff`: the points of
  the root groups in `B`.
* `TauCeti.SplitMaximalTorus.RootGroups.range_rootPoints_le_quotientPointsSubgroup_iff`: a root is
  positive if and only if its root group lies in `B`.
* `TauCeti.SplitMaximalTorus.RootGroups.quotientPointsSubgroup_sup_iSup_range_rootPoints_eq_top`:
  `B(k)` and the root groups of the negatives of the simple roots generate `G(k)`.

## References

* J. E. Humphreys, *Linear Algebraic Groups*, GTM 21, §§26–28.
-/

public section

open CategoryTheory

universe u v w

namespace TauCeti

namespace SplitMaximalTorus

/-- A closed subgroup contains the points of a split maximal torus `T` if its ideal is contained in
the defining ideal of `T`. -/
theorem range_mapDomain_coordinateMap_le_quotientPointsSubgroup {R : Type u} [CommRing R]
    {H : CommHopfAlgCat.{u} R} [Algebra.FiniteType R H] {r : ℕ} (T : SplitMaximalTorus R H r)
    {B : HopfIdeal R H} (hB : B ≤ T.definingIdeal) {A : Type*} [CommRing A] [Algebra R A] :
    (T.coordinateMap.hom.mapDomain (A := A)).range ≤
      CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of R A) := by
  rw [← HopfIdeal.quotientPointsSubgroup_kerOfSurjective_eq_range _ T.surjective (.of R A),
    ← T.definingIdeal_eq_kerOfSurjective]
  exact CommHopfAlgCat.quotientPointsSubgroup_antitone H _ hB

namespace RootGroups

variable {k : Type u} [Field k] [CharZero k] {H : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {r : ℕ} {ι : Type v} {Y : Type w} [AddCommGroup Y] {T : SplitMaximalTorus k H r}
  {P : RootDatum ι (ULift.{u} (Fin r) →₀ ℤ) Y} (D : T.RootGroups P)

section Points

variable (B : HopfIdeal k H) (i : ι) {A : Type*} [CommRing A] [Algebra k A]

/-- **The points of the root groups in a closed subgroup.** In characteristic zero the point
`x_i(a)` lies in the closed subgroup `B` exactly when the root `α_i` is positive for `B` or
`a = 0`. -/
theorem rootPoints_mem_quotientPointsSubgroup_iff (a : A) :
    D.rootPoints i (.ofAdd a) ∈ CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k A) ↔
      T.IsPositiveRoot B (P.root i) ∨ a = 0 := by
  have hi : Multiplicative.ofAdd (P.root i) ∈
      Derivation.nontrivialAdjointWeights T.coordinateMap.hom :=
    D.nontrivialAdjointWeights_eq_range_root ▸ ⟨i, rfl⟩
  rw [T.isPositiveRoot_iff, and_iff_right hi, D.forall_mem_lieSubalgebra_iff, rootVector_def,
    rootPoints_ofAdd, AdditiveGroup.mapDomain_gaPointsMulEquiv_symm_mem_quotientPointsSubgroup_iff]

/-- In characteristic zero a root is positive for a closed subgroup `B` exactly when `B` contains
its root group. -/
theorem range_rootPoints_le_quotientPointsSubgroup_iff [Nontrivial A] :
    (D.rootPoints (A := A) i).range ≤
        CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k A) ↔
      T.IsPositiveRoot B (P.root i) := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · simpa using (D.rootPoints_mem_quotientPointsSubgroup_iff B i (1 : A)).mp (h ⟨_, rfl⟩)
  · rintro h _ ⟨a, rfl⟩
    exact (D.rootPoints_mem_quotientPointsSubgroup_iff B i a.toAdd).mpr (.inl h)

end Points

/-- **A closed subgroup `B ⊇ T` with positive simple roots and the root groups of their negatives
generate `G(k)`.** Here `G` is connected and `k` is algebraically closed of characteristic zero.
This applies to a Borel subgroup `B` containing `T` and a base of positive roots. -/
theorem quotientPointsSubgroup_sup_iSup_range_rootPoints_eq_top [IsAlgClosed k]
    [ConnectedSpace (PrimeSpectrum H)] {B : HopfIdeal k H} (hBT : B ≤ T.definingIdeal) {b : P.Base}
    (hb : ∀ i ∈ b.support, T.IsPositiveRoot B (P.root i)) :
    CommHopfAlgCat.quotientPointsSubgroup H B (CommAlgCat.of k k) ⊔
      ⨆ i ∈ b.support, (D.rootPoints (A := k) (P.reflectionPerm i i)).range = ⊤ :=
  D.sup_iSup_range_rootPoints_reflectionPerm_eq_top b
    (T.range_mapDomain_coordinateMap_le_quotientPointsSubgroup hBT)
    fun i hi ↦ (D.range_rootPoints_le_quotientPointsSubgroup_iff B i).mpr (hb i hi)

end RootGroups

end SplitMaximalTorus

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Borel.Basic
public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Coordinate.HopfAlgebra
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
public import TauCeti.Algebra.AlgebraicGroup.SplitTorus.Maximal
public import TauCeti.NumberTheory.LocalField.Unramified.Torus.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.Radical
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.DiagonalTorus.Over
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.UpperTriangular.Borel
import TauCeti.Algebra.AlgebraicGroup.Torus.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Torus.Maximal.Split
import TauCeti.Algebra.AlgebraicGroup.Torus.Reductive

/-!
# Unramified reductive groups over a local field

A reductive group `G` over a nonarchimedean local field `k` is **unramified** if it is quasi-split,
that is, has a Borel subgroup defined over `k`, and splits over a finite unramified extension of
`k`. These are the groups for which the Satake isomorphism and unramified representations are
stated.

The splitting condition, that over some finite unramified extension of `k` the group has a split
maximal torus, that is, a split torus which stays maximal over an algebraic closure, makes sense for
every affine group of finite type. It is kept as a separate predicate, because it can be established
independently of the existence of a Borel subgroup.

For a torus both conditions reduce to the existence of a finite unramified splitting field
(`TauCeti.TorusCommHopfAlgCat.IsUnramified`), because a torus is its own maximal torus and its own
Borel subgroup.

## Main definitions

* `TauCeti.FiniteTypeCommHopfAlgCat.SplitsOverUnramified`: the group has a split maximal torus over
  a finite unramified extension.
* `TauCeti.FiniteTypeCommHopfAlgCat.IsUnramifiedReductive`: the group is reductive and quasi-split,
  and splits over a finite unramified extension.

## Main results

* `TauCeti.FiniteTypeCommHopfAlgCat.splitsOverUnramified_iff`: a group splits over an unramified
  extension exactly when it has a split maximal torus over some finite subextension of the maximal
  unramified extension of `k` in `AlgebraicClosure k`.
* `TauCeti.FiniteTypeCommHopfAlgCat.SplitsOverUnramified.of_iso` and
  `TauCeti.FiniteTypeCommHopfAlgCat.IsUnramifiedReductive.of_iso`: invariance under isomorphism.
* `TauCeti.TorusCommHopfAlgCat.splitsOverUnramified_iff_isUnramified` and
  `TauCeti.TorusCommHopfAlgCat.isUnramifiedReductive_iff_isUnramified`: the case of a torus.
* `TauCeti.GeneralLinear.isUnramifiedReductive`: `GLₙ` is unramified.

## References

* A. Borel, *Automorphic L-functions*, in *Automorphic Forms, Representations, and L-functions*
  (Corvallis 1977), Part 2.
* J. Tits, *Reductive groups over local fields*, ibid., Part 1, §1.10.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
  [IsNonarchimedeanLocalField k]

namespace FiniteTypeCommHopfAlgCat

/-- An affine group of finite type over a nonarchimedean local field `k` **splits over an unramified
extension** if, over some finite unramified extension of `k`, it has a split torus which is a
maximal torus on every geometric fiber. -/
def SplitsOverUnramified (H : FiniteTypeCommHopfAlgCat.{u, u} k) : Prop :=
  ∃ (L : FiniteUnramifiedSubextension k (AlgebraicClosure k)) (r : ℕ),
    Nonempty (SplitMaximalTorus L.val (CommHopfAlgCat.baseChange (K := L.val) H.obj) r)

/-- A group splits over an unramified extension exactly when it has a split maximal torus over a
finite subextension of the maximal unramified extension of `k`. -/
theorem splitsOverUnramified_iff {H : FiniteTypeCommHopfAlgCat.{u, u} k} :
    H.SplitsOverUnramified ↔ ∃ L : IntermediateField k (AlgebraicClosure k), Module.Finite k L ∧
      L ≤ maximalUnramifiedExtension k (AlgebraicClosure k) ∧
      ∃ r : ℕ, Nonempty (SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H.obj) r) := by
  constructor
  · rintro ⟨L, hL⟩
    exact ⟨L.val, inferInstance, L.le_maximalUnramifiedExtension, hL⟩
  · rintro ⟨L, hfin, hle, hL⟩
    exact ⟨⟨L, (isFiniteUnramifiedSubextension_iff_finite_and_le_maximalUnramifiedExtension
      k (AlgebraicClosure k) L).mpr ⟨hfin, hle⟩⟩, hL⟩

/-- A group with a split maximal torus over `k` splits over an unramified extension. -/
theorem SplitsOverUnramified.of_splitMaximalTorus {H : FiniteTypeCommHopfAlgCat.{u, u} k} {r : ℕ}
    (T : SplitMaximalTorus k H.obj r) : H.SplitsOverUnramified :=
  splitsOverUnramified_iff.mpr ⟨⊥, inferInstance, bot_le, r, ⟨T.baseChange _⟩⟩

/-- Splitting over an unramified extension is invariant under isomorphism. -/
theorem SplitsOverUnramified.of_iso {H H' : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : H.SplitsOverUnramified) (e : H ≅ H') : H'.SplitsOverUnramified := by
  obtain ⟨L, r, ⟨T⟩⟩ := hH
  exact ⟨L, r, ⟨T.comapOfIso ((CommHopfAlgCat.baseChangeFunctor (K := L.val)).mapIso
    ((ObjectProperty.ι _).mapIso e.symm))⟩⟩

/-- A group over a nonarchimedean local field `k` is an **unramified reductive group** if it is
reductive, has a Borel subgroup defined over `k`, and splits over a finite unramified extension
of `k`. -/
structure IsUnramifiedReductive (H : FiniteTypeCommHopfAlgCat.{u, u} k) : Prop where
  /-- The group is reductive. -/
  reductive : reductiveCommHopfAlgProperty k H
  /-- The group is quasi-split: it has a Borel subgroup over the base field. -/
  exists_isBorel : ∃ B : HopfIdeal k H.obj, HopfIdeal.IsBorel k H.obj B
  /-- The group splits over a finite unramified extension. -/
  splitsOverUnramified : H.SplitsOverUnramified

/-- Being an unramified reductive group is invariant under isomorphism. -/
theorem IsUnramifiedReductive.of_iso {H H' : FiniteTypeCommHopfAlgCat.{u, u} k}
    (hH : H.IsUnramifiedReductive) (e : H ≅ H') : H'.IsUnramifiedReductive where
  reductive := (reductiveCommHopfAlgProperty k).prop_of_iso e hH.reductive
  exists_isBorel :=
    let ⟨_, hB⟩ := hH.exists_isBorel
    ⟨_, hB.comapOfIso e.symm⟩
  splitsOverUnramified := hH.splitsOverUnramified.of_iso e

end FiniteTypeCommHopfAlgCat

namespace TorusCommHopfAlgCat

variable {T : TorusCommHopfAlgCat.{u} k}

/-- A torus splits over an unramified extension, in the sense of having a split maximal torus there,
exactly when it is an unramified torus. -/
@[simp]
theorem splitsOverUnramified_iff_isUnramified :
    T.obj.SplitsOverUnramified ↔ T.IsUnramified := by
  rw [FiniteTypeCommHopfAlgCat.splitsOverUnramified_iff, isUnramified_iff]
  refine exists_congr fun L ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  exact (T.property.baseChange L).splitTorusCommHopfAlgProperty_iff_exists_splitMaximalTorus.symm

/-- A torus is an unramified reductive group exactly when it is an unramified torus. -/
@[simp]
theorem isUnramifiedReductive_iff_isUnramified :
    T.obj.IsUnramifiedReductive ↔ T.IsUnramified := by
  rw [← splitsOverUnramified_iff_isUnramified]
  refine ⟨fun h ↦ h.splitsOverUnramified, fun h ↦ ⟨T.property.reductive, ⟨⊥, ?_⟩, h⟩⟩
  exact HopfIdeal.isBorel_bot_iff.mpr ⟨T.property.smooth, T.property.geometricallyConnected,
    geometricallySolvablePointsCommHopfAlgProperty_of_isCocomm k _⟩

end TorusCommHopfAlgCat

variable (k) in
/-- **`GLₙ` is an unramified reductive group** over every nonarchimedean local field: the
upper-triangular matrices are a Borel subgroup and the diagonal torus is split. -/
theorem GeneralLinear.isUnramifiedReductive (n : ℕ) :
    (FiniteTypeCommHopfAlgCat.of k
      (GeneralLinear.coordinateHopfAlgebra k n)).IsUnramifiedReductive where
  reductive := (GeneralLinear.reductiveCoordinateHopfAlgebra k n).property
  exists_isBorel := ⟨_, GeneralLinear.UpperTriangular.isBorel_definingHopfIdeal k n⟩
  splitsOverUnramified := .of_splitMaximalTorus (GeneralLinear.splitMaximalTorus k n)

end TauCeti

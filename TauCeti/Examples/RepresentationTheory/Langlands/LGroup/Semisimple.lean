/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.FinTwo
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.Semisimple
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Conjugation.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semisimple
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.RepresentationTheory.Langlands.LGroup.Semisimple

/-!
# Checks for the L-group and its semisimple elements

* If `W` acts trivially, the L-group is the product `G(K) × W` as a topological group.
* If `w` acts trivially on `GLₙ`, then `(g, w)` is semisimple exactly when the matrix `g` is. In
  particular `(!![1, t; 0, 1], w)` is not semisimple for `t ≠ 0`.
* If `G` is a torus and the order of `σ(W)` is nonzero in `K`, then every element of the L-group is
  semisimple.
* If `w` acts through an automorphism of order `p` and `K` has characteristic `p`, then `(1, w)` is
  not semisimple. So the assumptions on the order of the finite group cannot be dropped.
-/

namespace TauCeti.Langlands.LGroup.SemisimpleChecks

open CategoryTheory SemidirectProduct WithConv TauCeti.GeneralLinear Matrix.GeneralLinearGroup

universe u

variable {k : Type u} [Field k] {W : Type*} [Group W] {K : Type u} [Field K] [Algebra k K]

/-- If `W` acts trivially, the L-group is the product `G(K) × W` as a topological group. -/
noncomputable example {H : CommHopfAlgCat.{u} k} [TopologicalSpace K] [TopologicalSpace W] :
    LGroup (1 : W →* Aut H) K ≃ₜ* WithConv (H →ₐ[k] K) × W :=
  continuousMulEquivProd (CommHopfAlgCat.pointsAction_one K)

/-- If `w` acts trivially on `GLₙ`, for example in the split case, then semisimplicity of `(g, w)`
is that of the matrix `g`. -/
example [PerfectField K] {n : ℕ} {σ : W →* Aut (coordinateHopfAlgebra k n)} [Finite σ.range]
    {x : LGroup σ K} (hx : σ x.right = 1) :
    IsSemisimple x ↔
      Module.End.IsSemisimple (pointToGeneralLinear n x.left : Matrix (Fin n) (Fin n) K).toLin' :=
  (isSemisimple_iff_of_map_right_eq_one hx).trans isSemisimplePoint_iff_isSemisimple_toLin'

/-- If `w` acts trivially on `GL₂`, then `(!![1, t; 0, 1], w)` is not semisimple for `t ≠ 0`. -/
example [PerfectField K] {σ : W →* Aut (coordinateHopfAlgebra k 2)} [Finite σ.range] {w : W}
    (hw : σ w = 1) {t : K} (ht : t ≠ 0) :
    ¬ IsSemisimple (⟨generalLinearToPoint 2 (upperRightHom t), w⟩ : LGroup σ K) := by
  rw [isSemisimple_iff_of_map_right_eq_one hw, isSemisimplePoint_iff_isSemisimple_toLin',
    pointToGeneralLinear_generalLinearToPoint]
  intro hs
  have hu : (toLin (upperRightHom t)).IsUnipotent :=
    UpperUnitriangularGroup.isUnipotent_toLin
      ⟨_, UpperUnitriangularGroup.upperRightHom_mem_upperUnitriangularGroup t⟩
  have h1 : upperRightHom t = 1 := toLin.injective <| by
    rw [((isSemisimple_toLin_iff _).mpr hs).eq_one_of_isUnipotent hu, map_one]
  exact ht (injective_upperRightHom (h1.trans (AddChar.map_zero_eq_one _).symm))

/-- If `G` is a torus and the order of `σ(W)` is nonzero in `K`, then every element of the L-group
is semisimple. -/
example [PerfectField K] {X : Type u} [CommGroup X]
    {σ : W →* Aut (CommHopfAlgCat.of k (MonoidAlgebra k X))}
    [Finite σ.range] [NeZero (Nat.card σ.range : K)] (x : LGroup σ K) : IsSemisimple x :=
  forall_isSemisimple_iff.mpr DiagonalizableGroup.isSemisimplePoint x

/-- In characteristic `p`, an element `w` acting with order `p` is not semisimple. -/
example {H : CommHopfAlgCat.{u} k} {σ : W →* Aut H} [Finite σ.range] (p : ℕ) [CharP K p] {w : W}
    (hw : orderOf (σ w) = p) : ¬ IsSemisimple (inr w : LGroup σ K) := by
  simp [isSemisimple_inr_iff, hw]

end TauCeti.Langlands.LGroup.SemisimpleChecks

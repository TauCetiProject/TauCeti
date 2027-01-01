/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Gauge
public import TauCeti.Algebra.AlgebraicGroup.ProjectiveGeneralLinear.Tangent.Basic

/-!
# The gauge action of the projective general linear group on connection matrices

A connection `D + A` on the trivial `GLₙ`-torsor over a differential ring `B` is given by a matrix
`A`, and `g ∈ GLₙ(B)` transforms it to `g A g⁻¹ - (Dg) g⁻¹` (`Derivation.matrixGauge`). Connections
on the trivial `PGLₙ`-torsor, that is, tangent vectors of `PGLₙ` at the identity with values in `B`,
are given by the same matrices modulo scalars (`TauCeti.ProjectiveGeneralLinear.tangentOfMatrix`),
and an invertible matrix `g` gives a point of `PGLₙ(B)`
(`TauCeti.ProjectiveGeneralLinear.pointOfMatrix`). This file proves that the intrinsic gauge action
`Derivation.pointGauge` of `PGLₙ(B)` is the gauge action of matrices, and that the intrinsic adjoint
connection `Derivation.adConnection` is `x ↦ Dx + [A, x]` on matrices.

So a gauge transformation between `PGLₙ`-connections can be given, and checked, by matrices over `B`
modulo scalars, over every coefficient ring `B`. Not every point of `PGLₙ(B)` need come from a
matrix; it does when `B` is local
(`TauCeti.ProjectiveGeneralLinear.mapPointsFunctor_conjugationMap_app_surjective`).

## Main results

* `TauCeti.ProjectiveGeneralLinear.pointGauge_pointOfMatrix_tangentOfMatrix`: the gauge action in
  terms of matrices.
* `TauCeti.ProjectiveGeneralLinear.adConnection_tangentOfMatrix`: the adjoint connection in terms of
  matrices.
* `TauCeti.ProjectiveGeneralLinear.pointGauge_pointOfMatrix_smul_map`: gauge transformations under a
  change of variables.
-/

public section

open Matrix WithConv

namespace TauCeti.ProjectiveGeneralLinear

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

variable (n : ℕ) {R : Type u} [CommRing R] {B : Type v} [CommRing B] [Algebra R B]

/-- **The gauge action of `PGLₙ` in terms of matrices.** The gauge transform of the connection given
by `A` by the point given by `g` is the connection given by `g A g⁻¹ - (Dg) g⁻¹`. -/
@[simp]
theorem pointGauge_pointOfMatrix_tangentOfMatrix (D : Derivation R B B) (g : GL (Fin n) B)
    (A : Matrix (Fin n) (Fin n) B) :
    D.pointGauge (pointOfMatrix n g) (tangentOfMatrix n A) =
      tangentOfMatrix n (D.matrixGauge g A) := by
  obtain ⟨g, rfl⟩ := (GeneralLinear.pointsMulEquiv (R := R) (A := B) n).surjective g
  obtain ⟨d, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective A
  rw [GeneralLinear.tangentLinearEquivMatrix_apply, pointOfMatrix_pointsMulEquiv,
    ← GeneralLinear.tangentMatrix_pointGauge, tangentOfMatrix_tangentMatrix,
    tangentOfMatrix_tangentMatrix, Derivation.derivationComp_pointGauge]

/-- **Change of variables in the gauge action of `PGLₙ`.** Let `σ : B →+* C` satisfy the chain rule
`D' (σ b) = v * σ (D b)` for a fixed `v`, so that `D + A` pulls back to `D' + v σ(A)`. If `g`
carries the connection given by `A` to the one given by `M`, then `σ(g)` carries the pullback of the
first to that of the second. -/
theorem pointGauge_pointOfMatrix_smul_map {R' C : Type*} [CommRing R'] [CommRing C] [Algebra R' C]
    (D : Derivation R B B) (D' : Derivation R' C C) {σ : B →+* C} {v : C}
    (hσ : ∀ b, D' (σ b) = v * σ (D b)) {g : GL (Fin n) B} {A M : Matrix (Fin n) (Fin n) B}
    (h : D.pointGauge (pointOfMatrix n g) (tangentOfMatrix n A) = tangentOfMatrix n M) :
    D'.pointGauge (pointOfMatrix n (g.map σ)) (tangentOfMatrix n (v • A.map σ)) =
      tangentOfMatrix n (v • M.map σ) := by
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, tangentOfMatrix_eq_iff] at h
  obtain ⟨c, hc⟩ := h
  rw [pointGauge_pointOfMatrix_tangentOfMatrix, D.matrixGauge_smul_map D' hσ,
    tangentOfMatrix_eq_iff, hc]
  refine ⟨v * σ c, ?_⟩
  ext i j
  by_cases hij : i = j <;> simp [hij, mul_add]

-- `simp` indexes the carrier of `coordinateHopfAlgebra n R`, which occurs in the types on the left,
-- differently in a lemma and in a goal, hence the `no_index`.
/-- **The adjoint connection of `PGLₙ` in terms of matrices.** For the connection given by `A`, the
adjoint connection sends the tangent vector given by `x` to the one given by `Dx + [A, x]`. -/
@[simp]
theorem adConnection_tangentOfMatrix (D : Derivation R B B) (A x : Matrix (Fin n) (Fin n) B) :
    D.adConnection (H := no_index _) (no_index (tangentOfMatrix n A))
        (no_index (tangentOfMatrix n x)) =
      tangentOfMatrix n (D.matrixAdConnection A x) := by
  obtain ⟨A, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective A
  obtain ⟨x, rfl⟩ := (GeneralLinear.tangentLinearEquivMatrix (R := R) (B := B) n).surjective x
  rw [GeneralLinear.tangentLinearEquivMatrix_apply, GeneralLinear.tangentLinearEquivMatrix_apply,
    ← GeneralLinear.tangentMatrix_adConnection, tangentOfMatrix_tangentMatrix,
    tangentOfMatrix_tangentMatrix, tangentOfMatrix_tangentMatrix,
    Derivation.derivationComp_adConnection]

end

end TauCeti.ProjectiveGeneralLinear

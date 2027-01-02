/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Chow.Simplicial.HigherChowGroup
import TauCeti.Algebra.Homology.ModuleCat.Basic

/-!
# The diagonal of Bloch's cycle complex

Let `X` be a scheme locally of finite type over a field `k`, and `z_j(X, •)` Bloch's cycle
complex in dimension grading `j`. On the diagonal `j + n = 0` its term in degree `n` consists of
zero-cycles on the algebraic `n`-simplex over `X`, and its terms in lower degrees are zero. So
every zero-cycle has a class in the higher Chow group `CH_j(X, n)`, every class is of this form,
and the class is zero exactly when the zero-cycle is the boundary of a cycle of dimension one on
the `(n+1)`-simplex. The statements hold for `j + n ≤ 0`; below the diagonal all groups are
zero.

For `X = Spec k` and `j = -n` this is the group `CHⁿ(k, n)`, the homology in degree `n` of the
complex `z^n(k, •)` in the grading by codimension.

## Main declarations

* `Chow.diagonalClass`: the class in `CH_j(X, n)` of a zero-cycle on the `n`-simplex over `X`, with
  its description as a homology class (`Chow.diagonalClass_apply`),
  `Chow.diagonalClass_surjective` and `Chow.diagonalClass_eq_zero_iff`.

## References

* S. Bloch, *Algebraic cycles and higher K-theory*, Adv. Math. 61 (1986), 267–304.
-/

public section

noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] {j : ℤ} {n : ℕ}

/- The term of degree `n` of `simplicialCycleComplex k X j` is the group `simplicialCycles X j n` by
definition (`Chow.simplicialCycleModule_obj`). The declarations below use this on purpose: they
regard simplicial cycles as elements of the terms of the complex, and conversely. -/

/-- The class in the higher Chow group `CH_j(X, n)` of a face-admissible cycle on the algebraic
`n`-simplex over `X`, for `j + n ≤ 0`. On the diagonal `j + n = 0` these are the zero-cycles, and
for `j + n < 0` there are none but zero. Every one is a cycle of Bloch's complex
(`Chow.simplicialCycleComplex_d_eq_zero_of_add_nonpos`). -/
def diagonalClass (h : j + n ≤ 0) : simplicialCycles X j n →+ higherChowGroup k X j n :=
  let K := simplicialCycleComplex k X j
  ((higherChowGroupIso k X j rfl).inv.hom ∘ₗ
    K.moduleCatHomologyClass rfl (LinearMap.id : K.X n →ₗ[ℤ] K.X n) fun z ↦
      congr(ModuleCat.Hom.hom
        $(simplicialCycleComplex_d_eq_zero_of_add_nonpos k h _) z)).toAddMonoidHom

/-- The class of `α` is the homology class of `α` as a cycle of Bloch's complex, under the
identification of the higher Chow group with the homology of this complex. -/
theorem diagonalClass_apply (h : j + n ≤ 0) (α : simplicialCycles X j n) :
    diagonalClass k h α = (higherChowGroupIso k X j rfl).inv
      ((simplicialCycleComplex k X j).homologyπ n
        ((simplicialCycleComplex k X j).moduleCatCyclesMk α _ rfl
          congr(ModuleCat.Hom.hom
            $(simplicialCycleComplex_d_eq_zero_of_add_nonpos k h _) α))) :=
  let K := simplicialCycleComplex k X j
  congrArg (higherChowGroupIso k X j rfl).inv
    (K.moduleCatHomologyClass_apply rfl (LinearMap.id : K.X n →ₗ[ℤ] K.X n) _ α)

/-- For `j + n ≤ 0` every class in `CH_j(X, n)` is the class of a zero-cycle. -/
theorem diagonalClass_surjective (h : j + n ≤ 0) :
    Function.Surjective
      (diagonalClass k h : simplicialCycles X j n →+ higherChowGroup k X j n) :=
  let K := simplicialCycleComplex k X j
  (higherChowGroupIso k X j rfl).symm.toLinearEquiv.surjective.comp
    (K.moduleCatHomologyClass_surjective rfl (LinearMap.id : K.X n →ₗ[ℤ] K.X n) _
      fun x _ ↦ ⟨x, rfl⟩)

/-- The class of a zero-cycle is zero exactly when it is the boundary of a cycle of dimension
one. -/
theorem diagonalClass_eq_zero_iff [IsLocallyNoetherian X] (h : j + n ≤ 0)
    {α : simplicialCycles X j n} :
    diagonalClass k h α = 0 ↔ ∃ C : simplicialCycles X j (n + 1),
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • simplicialFace k j i C = α :=
  (map_eq_zero_iff _ (higherChowGroupIso k X j rfl).symm.toLinearEquiv.injective).trans <|
    (HomologicalComplex.moduleCatHomologyClass_eq_zero_iff _ _ _ _ (ChainComplex.prev ℕ n)
      α).trans (exists_congr fun C ↦ Eq.congr_left (simplicialCycleComplex_d_apply k C))

end TauCeti.AlgebraicGeometry.Chow

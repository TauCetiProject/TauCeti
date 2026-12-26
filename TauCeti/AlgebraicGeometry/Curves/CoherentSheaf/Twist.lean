/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.CoherentSheaf.NumericalClass
public import TauCeti.AlgebraicGeometry.LineBundle.GlobalGeneration.Acyclic
import TauCeti.AlgebraicGeometry.Cohomology.Proper.Basic
import TauCeti.AlgebraicGeometry.VectorBundle.Degree

/-!
# The class of a coherent sheaf twisted by a line bundle

Let `X` be an integral scheme, proper over a field `k` and of dimension at most one, possibly
singular. For a line bundle `L` and a coherent sheaf `M` on `X` the twist `L ⊗ M` has the rank of
`M` and the degree `deg M + rk M · deg L`, so its numerical class is the class of `M` twisted by
the integer `deg L` (`TauCeti.CurveSheafClass.twist`).

These are the forms, in terms of the degree of a coherent sheaf, that the formula for
`χ(E ⊗ M)` with `E` a vector bundle
(`FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_tensor_eq_finrank_mul_vectorBundleDegree_add`)
takes when `E` is a line bundle.

## Main results

* `AlgebraicGeometry.Scheme.Modules.eulerDegree_tensorObj_invertibleSheaf`:
  `deg (L ⊗ M) = deg M + rk M · deg L`.
* `AlgebraicGeometry.Scheme.Modules.curveSheafClass_tensorObj_invertibleSheaf`: the class of `L ⊗ M`
  is the class of `M` twisted by `deg L`.
* `AlgebraicGeometry.Scheme.Modules.eulerCharBelow_tensorObj_dual`:
  `χ(M ⊗ L^∨) = deg M - rk M · deg L + rk M · χ(𝒪_X)`.
* `TauCeti.AlgebraicGeometry.InvertibleSheaf.AcyclicallyGenerates.finrank_cohomology_zero`: the
  same formula for `h⁰(M ⊗ L^∨)` when `L` acyclically generates `M`.

## References

* [The Stacks Project, Lemma 0AYV](https://stacks.math.columbia.edu/tag/0AYV).
-/

public section

open CategoryTheory MonoidalCategory TauCeti.AlgebraicGeometry
open TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable (k : Type u) [Field k] {X : Scheme.{u}} [X.Over (Spec (.of k))] [IsIntegral X]
  [IsProper (X ↘ Spec (.of k))] (hX : topologicalKrullDim X ≤ 1) (L : InvertibleSheaf X)
  {M : X.Modules} [M.IsFinitePresentation]

include hX

/-- **The degree of a twist.** On an integral scheme `X` proper over `k` of dimension at most one,
possibly singular, tensoring a coherent sheaf `M` with a line bundle `L` adds `rk M · deg L` to the
degree. -/
theorem eulerDegree_tensorObj_invertibleSheaf :
    (L.obj ⊗ M).eulerDegree k = M.eulerDegree k + M.genericRank * L.eulerDegree k := by
  have h :=
    FiniteLocallyFreeSheaf.FixedRank.eulerCharBelow_tensor_eq_finrank_mul_vectorBundleDegree_add
      k hX ((InvertibleSheaf.toFixedRankOne X).obj L) M
  rw [InvertibleSheaf.toFixedRankOne_obj_obj, ObjectProperty.ιOfLE_obj_obj, ← genericRank_def,
    FiniteLocallyFreeSheaf.FixedRank.vectorBundleDegree_toFixedRankOne_obj,
    eulerCharBelow_eq_eulerDegree_add k (L.obj ⊗ M), eulerCharBelow_eq_eulerDegree_add k M,
    genericRank_tensorObj, L.genericRank_obj] at h
  push_cast at h
  linear_combination h

/-- **The class of a twist.** On an integral scheme `X` proper over `k` of dimension at most one,
possibly singular, the numerical class of `L ⊗ M`, for a line bundle `L` and a coherent sheaf `M`,
is the class of `M` twisted by `deg L`: the rank is unchanged and `rk M · deg L` is added to the
degree. -/
theorem curveSheafClass_tensorObj_invertibleSheaf :
    (L.obj ⊗ M).curveSheafClass k = (M.curveSheafClass k).twist (L.eulerDegree k) :=
  TauCeti.CurveSheafClass.ext (by simp [L.genericRank_obj])
    (by simpa using eulerDegree_tensorObj_invertibleSheaf k hX L)

/-- **Riemann–Roch for a twist by a dual.** On an integral scheme `X` proper over `k` of dimension
at most one, possibly singular, `χ(M ⊗ L^∨) = deg M - rk M · deg L + rk M · χ(𝒪_X)` for a coherent
sheaf `M` and a line bundle `L`. -/
theorem eulerCharBelow_tensorObj_dual :
    eulerCharBelow k X (M ⊗ L.dual.obj) 2 = M.eulerDegree k - M.genericRank * L.eulerDegree k +
      M.genericRank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  have : RelativeDimensionLE 1 (X ↘ Spec (.of k)) := (relativeDimensionLE_iff_of_field _).mpr hX
  rw [eulerCharBelow_congr k (β_ M L.dual.obj), eulerCharBelow_eq_eulerDegree_add,
    eulerDegree_tensorObj_invertibleSheaf k hX, genericRank_tensorObj, L.dual.genericRank_obj,
    InvertibleSheaf.eulerDegree_dual, one_mul]
  ring

end AlgebraicGeometry.Scheme.Modules

namespace TauCeti.AlgebraicGeometry.InvertibleSheaf

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

/-- If a line bundle `A` acyclically generates a coherent sheaf `M`, on an integral scheme proper
over `k` of dimension at most one, then the dimension of `H⁰(X, M ⊗ A^∨)` only depends on `A` and on
the rank and the degree of `M`. -/
theorem AcyclicallyGenerates.finrank_cohomology_zero (k : Type u) [Field k] {X : Scheme.{u}}
    [X.Over (Spec (.of k))] [IsIntegral X] [IsProper (X ↘ Spec (.of k))]
    (hX : topologicalKrullDim X ≤ 1) {A : InvertibleSheaf X} {M : X.Modules}
    [M.IsFinitePresentation] (h : A.AcyclicallyGenerates M) :
    (Module.finrank k (Cohomology (M ⊗ A.dual.obj) 0) : ℤ) =
      M.eulerDegree k - M.genericRank * A.eulerDegree k +
        M.genericRank * eulerCharBelow k X (InvertibleSheaf.trivial X).obj 2 := by
  have := h.subsingleton_cohomology_one
  rw [← eulerCharBelow_tensorObj_dual k hX, eulerCharBelow_two,
    Module.finrank_zero_of_subsingleton (M := Cohomology (M ⊗ A.dual.obj) 1), Nat.cast_zero,
    sub_zero]

end TauCeti.AlgebraicGeometry.InvertibleSheaf

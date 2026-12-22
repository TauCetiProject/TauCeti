/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Cohomology.Genus
public import TauCeti.AlgebraicGeometry.Curves.Normalization
public import TauCeti.AlgebraicGeometry.Normalization.Basic
import TauCeti.AlgebraicGeometry.Geometrically.GlobalSections
import TauCeti.AlgebraicGeometry.Normalization.Finite

/-!
# The normalization genus of a curve

Let `X` be a curve over a field `k`: an integral scheme, proper of dimension one over `k`
(`AlgebraicGeometry.Scheme.IsCurveOver`). Its normalization `X^ν` in its function field is again a
curve over `k` (`AlgebraicGeometry.Scheme.IsCurveOver.isCurveOver_normalization`, over `Spec k`
through `X` by `AlgebraicGeometry.Scheme.Hom.canonicallyOverNormalization`), so `H¹(X^ν, 𝒪)` is
finite-dimensional over `k`
(`AlgebraicGeometry.Scheme.Modules.finiteDimensional_cohomology_trivial_of_isCurveOver`). This
file defines the **normalization genus** of `X` as the genus `dim_k H¹(X^ν, 𝒪)` of `X^ν`.

Over an algebraically closed field, this is the geometric genus of `X`, the genus attached to a
reduced irreducible component of a geometric fibre in the stability conditions for curves and
stable maps. Over an arbitrary field it need not be: when `k' = H⁰(X^ν, 𝒪)` is larger than `k`, the
`k`-dimension counts `[k' : k]` times the `k'`-dimension, and over an imperfect field the genus can
drop after base change to an algebraic closure and renormalization.

When the global functions on the normalization are constants, for instance over an algebraically
closed field, the comparison of genera detects regularity: the genus strictly drops under
normalization exactly at a curve that is not regular. In particular a curve of
arithmetic genus zero over an algebraically closed field is regular.

## Main declarations

* `AlgebraicGeometry.Scheme.normalizationGenus`: the genus of the normalization of a curve.
* `AlgebraicGeometry.Scheme.normalizationGenus_lt_genus_of_not_isRegular_of_surjective`: when
  the global functions on the normalization are constants, the normalization genus of a curve that
  is not regular is strictly smaller than its arithmetic genus.
* `AlgebraicGeometry.Scheme.normalizationGenus_lt_genus_of_not_isRegular`: over an algebraically
  closed field, the normalization genus of a curve that is not regular is strictly smaller than its
  arithmetic genus.
* `AlgebraicGeometry.Scheme.isRegular_of_genus_eq_zero`: over an algebraically closed field, a
  curve of arithmetic genus zero is regular.

## References

* R. Hartshorne, *Algebraic Geometry*, Exercise II.3.8 (normalization) and Chapter IV, §1,
  Exercise IV.1.8 (the genus drops under normalization of a singular curve).
* The comparison over an algebraically closed field is adapted from
  [QPainleve](https://github.com/q-painleve-lean/QPainleve) (Apache-2.0),
  `QPainleve/AlgebraicGeometry/Curves/GenusZero.lean`.
* [The Stacks Project, Section 53.10](https://stacks.math.columbia.edu/tag/0C6L), curves of genus
  zero.
-/

public section

open CategoryTheory TauCeti.AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

universe u

variable (k : Type u) [Field k] (X : Scheme.{u}) [X.Over (Spec (.of k))] [X.IsCurveOver k]

/-- The **normalization genus** of a curve `X` over a field `k`: the genus `dim_k H¹(X^ν, 𝒪)` of
its normalization `X^ν` in its function field. When `k` is algebraically closed this is the
geometric genus of `X`, the genus of a reduced irreducible component of a geometric fibre used in
stability conditions for curves and maps. -/
noncomputable def normalizationGenus : ℕ :=
  (X.fromSpecStalk (genericPoint X)).normalization.genus k

/-- The normalization genus is the genus of the normalization. -/
theorem normalizationGenus_def :
    X.normalizationGenus k = (X.fromSpecStalk (genericPoint X)).normalization.genus k :=
  normalizationGenus.eq_def k X

/-- **Normalization lowers the genus of a singular curve with constant normalization functions.**
If every global function on the normalization of a curve `X` over `k` is a constant in `k`, and
`X` is not regular, then the normalization genus of `X` is strictly smaller than its arithmetic
genus `dim_k H¹(X, 𝒪_X)`. -/
theorem normalizationGenus_lt_genus_of_not_isRegular_of_surjective
    (hconst : Function.Surjective (Modules.baseRingToGlobalSections k
      (X.fromSpecStalk (genericPoint X)).normalization)) (hX : ¬ IsRegular X) :
    X.normalizationGenus k < X.genus k := by
  let ν := (X.fromSpecStalk (genericPoint X)).fromNormalization
  have : IsFinite ν :=
    isFinite_fromNormalization_fromSpecStalk_genericPoint_of_locallyOfFiniteType
      (X ↘ Spec (.of k))
  have : (X.fromSpecStalk (genericPoint X)).normalization.IsCurveOver k :=
    IsCurveOver.isCurveOver_normalization k
  rw [normalizationGenus_def]
  exact lt_of_le_of_ne (genus_le_of_isModification k ν)
    (fun h ↦ hX ((IsCurveOver.isRegular_iff_genus_eq_genus_normalization k hconst).mpr h.symm))

/-- **Normalization lowers the genus of a singular curve.** Over an algebraically closed field `k`,
the normalization genus of a curve `X` that is not regular is strictly smaller than its arithmetic
genus `dim_k H¹(X, 𝒪_X)`. -/
theorem normalizationGenus_lt_genus_of_not_isRegular [IsAlgClosed k] (hX : ¬ IsRegular X) :
    X.normalizationGenus k < X.genus k := by
  have : (X.fromSpecStalk (genericPoint X)).normalization.IsCurveOver k :=
    IsCurveOver.isCurveOver_normalization k
  exact X.normalizationGenus_lt_genus_of_not_isRegular_of_surjective k
    (bijective_baseRingToGlobalSections_of_isAlgClosed_of_isReduced_of_connectedSpace
      _ k).surjective hX

variable {k} in
/-- **Curves of genus zero over an algebraically closed field are regular.** A curve `X` over an
algebraically closed field `k` with `dim_k H¹(X, 𝒪_X) = 0` is regular, since its normalization
cannot have smaller genus. -/
theorem isRegular_of_genus_eq_zero [IsAlgClosed k] (hX : X.genus k = 0) : IsRegular X := by
  by_contra h
  exact Nat.not_lt_zero _ (hX ▸ X.normalizationGenus_lt_genus_of_not_isRegular k h)

end AlgebraicGeometry.Scheme

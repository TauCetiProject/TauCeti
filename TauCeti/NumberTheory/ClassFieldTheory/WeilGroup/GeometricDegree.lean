/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.WeilGroup.Topology

/-!
# The geometric degree of the Weil group

Let `K` be a nonarchimedean local field with Weil group `W_K`. The degree
`TauCeti.ClassFieldTheory.weilDegree` of `W_K` is arithmetic: the lifts of the Frobenius
`x ↦ x ^ q` have degree `1`. Fargues and Scholze use the **geometric degree**, for which the
inverses of these lifts have degree `1`. It is the negative of the arithmetic degree. The change of
sign applies to the degree homomorphism; the group `W_K` stays the same.

As `ℤ` is written multiplicatively, the geometric degree is the inverse of the homomorphism
`weilDegree K`. The simp normal form is the arithmetic degree.

## Main definitions

* `TauCeti.ClassFieldTheory.weilGeometricDegree`: the geometric degree.

## Main results

* `TauCeti.ClassFieldTheory.inv_weilGeometricDegree`: the negative of the geometric degree is the
  arithmetic degree.
* `TauCeti.ClassFieldTheory.weilGeometricDegree_eq_iff`: an element of geometric degree `n` acts on
  the maximal unramified extension as the `(-n)`-th power of arithmetic Frobenius.
* `TauCeti.ClassFieldTheory.weilGeometricDegree_eq_ofAdd_one_iff`: the elements of geometric degree
  `1` are the geometric Frobenius lifts.
* `TauCeti.ClassFieldTheory.ker_weilGeometricDegree`: the two degrees have the same kernel, which is
  the inertia group.

## References

* L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*, proof of
  Theorem VIII.1.3 and Definition VIII.2.4.
* J.-F. Dat, D. Helm, R. Kurinczuk, G. Moss, *Moduli of Langlands parameters*, §4.1.
-/

public section

noncomputable section

namespace TauCeti.ClassFieldTheory

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- **The geometric degree of the Weil group**: the negative of the arithmetic degree `weilDegree`.
The inverses of the arithmetic Frobenius lifts have geometric degree `1`. -/
def weilGeometricDegree : WeilGroup K →* Multiplicative ℤ :=
  (weilDegree K)⁻¹

variable {K} in
/-- The geometric degree is the negative of the arithmetic degree. -/
@[simp]
theorem weilGeometricDegree_apply (w : WeilGroup K) :
    weilGeometricDegree K w = (weilDegree K w)⁻¹ :=
  (rfl)

/-- The negative of the geometric degree is the arithmetic degree. -/
@[simp]
theorem inv_weilGeometricDegree : (weilGeometricDegree K)⁻¹ = weilDegree K := by
  ext w
  simp

/-- The geometric degree and the arithmetic degree have the same kernel. By `ker_weilDegree` it is
the inertia group. -/
@[simp]
theorem ker_weilGeometricDegree : (weilGeometricDegree K).ker = (weilDegree K).ker := by
  ext w
  simp

/-- Each integer is the geometric degree of an element of the Weil group. -/
theorem surjective_weilGeometricDegree : Function.Surjective (weilGeometricDegree K) :=
  inv_surjective.comp (surjective_weilDegree K)

/-- The geometric degree is continuous for the discrete topology on `ℤ`. -/
@[fun_prop]
theorem continuous_weilGeometricDegree : Continuous (weilGeometricDegree K) :=
  (continuous_weilDegree K).inv

variable {K}

/-- The geometric degree of `w` is `n` exactly when `w` acts on the maximal unramified extension as
the `(-n)`-th power of arithmetic Frobenius. -/
theorem weilGeometricDegree_eq_iff {w : WeilGroup K} {n : Multiplicative ℤ} :
    weilGeometricDegree K w = n ↔
      restrictMaximalUnramifiedHom K (weilToAbsolute K w) =
        maximalUnramifiedFrobenius K (AlgebraicClosure K) ^ (-n.toAdd) := by
  rw [weilGeometricDegree_apply, inv_eq_iff_eq_inv, weilDegree_eq_iff, toAdd_inv]

/-- **Geometric normalization of the degree**: the elements of geometric degree `1` are the
geometric Frobenius lifts, that is, the inverses of the arithmetic Frobenius lifts. -/
theorem weilGeometricDegree_eq_ofAdd_one_iff {w : WeilGroup K} :
    weilGeometricDegree K w = .ofAdd 1 ↔ IsArithFrobeniusLift K (weilToAbsolute K w⁻¹) := by
  rw [weilGeometricDegree_apply, ← map_inv, weilDegree_eq_ofAdd_one_iff]

end TauCeti.ClassFieldTheory

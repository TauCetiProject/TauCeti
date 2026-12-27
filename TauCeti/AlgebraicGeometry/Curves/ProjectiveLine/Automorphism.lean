/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Curves.AutomorphismGroup
public import TauCeti.AlgebraicGeometry.Curves.ProjectiveLine.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine.Inversion
public import TauCeti.FieldTheory.RatFunc.Mobius

/-!
# The inversion of the projective line and the automorphism `x ↦ 1 / x` of `k(x)`

The automorphism group of a regular proper curve is anti-isomorphic to the automorphism group of
its function field (`TauCeti.AlgebraicGeometry.RegularProperCurveCat.autMulEquiv`). For the
projective line `ℙ¹_k`, a regular proper curve over the field `k` with function field `k(x)`, this
file computes one instance of the dictionary: the inversion `[x₀ : x₁] ↦ [x₁ : x₀]` of `ℙ¹_k`
(`TauCeti.AlgebraicGeometry.projectiveLine.inversion`) corresponds to the automorphism `x ↦ 1 / x`
of `k(x)`, the linear fractional transformation `(0 · x + 1) / (1 · x + 0)`
(`TauCeti.AlgebraicGeometry.projectiveLine.autMulEquiv_inversionAut`).

## Main declarations

* `TauCeti.AlgebraicGeometry.projectiveLine.inversionAut`: the inversion as an automorphism of
  `ℙ¹_k` in the category of regular proper curves over `k`.
* `TauCeti.AlgebraicGeometry.projectiveLine.functionFieldAut_inversionAut_coordinateFunction`: it
  pulls the affine coordinate `x` back to `x⁻¹`.
* `TauCeti.AlgebraicGeometry.projectiveLine.autMulEquiv_inversionAut`: under the anti-isomorphism
  of automorphism groups and the identification of the function field with `k(X)`, it is the
  automorphism `X ↦ 1 / X`.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Corollary I.6.12.
-/

public section

open CategoryTheory _root_.AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.projectiveLine

variable (k : Type u) [Field k]

/-- The inversion `[x₀ : x₁] ↦ [x₁ : x₀]` of the projective line, as an automorphism of `ℙ¹_k` in
the category of regular proper curves over `k`. -/
noncomputable def inversionAut : Aut (RegularProperCurveCat.of (k := k) (projectiveLine k)) :=
  .of (RegularProperCurveCat.isoMk (inversion k))

/-- The underlying morphism of schemes of `inversionAut k` is the inversion. -/
@[simp]
theorem inversionAut_asIso_hom_hom : (inversionAut k).asIso.hom.hom = (inversion k).hom :=
  (rfl)

/-- **The inversion acts on rational functions by `x ↦ 1 / x`.** -/
theorem functionFieldAut_inversionAut_coordinateFunction :
    RegularProperCurveCat.functionFieldAut (inversionAut k) (coordinateFunction k) =
      (coordinateFunction k)⁻¹ := by
  rw [RegularProperCurveCat.functionFieldAut_apply]
  exact functionFieldMap_inversion_coordinateFunction k

/-- **The inversion of `ℙ¹_k` corresponds to `x ↦ 1 / x` on `k(x)`.** Under the anti-isomorphism
between the automorphism group of `ℙ¹_k` and that of its function field, and the identification
`functionFieldEquiv k` of that function field with `k(X)`, the inversion goes to the linear
fractional transformation `X ↦ (0 · X + 1) / (1 · X + 0) = 1 / X`. -/
theorem autMulEquiv_inversionAut :
    RegularProperCurveCat.autMulEquiv _ (inversionAut k) =
      MulOpposite.op (AlgEquiv.autCongr (functionFieldEquiv k).symm
        (TauCeti.RatFunc.mobiusAutOf (a := 0) (b := 1) (c := 1) (d := 0) (by simp))) := by
  rw [RegularProperCurveCat.autMulEquiv_apply, MulOpposite.op_inj]
  have h : (RegularProperCurveCat.functionFieldAut (inversionAut k)).toAlgHom =
      (AlgEquiv.autCongr (functionFieldEquiv k).symm
        (TauCeti.RatFunc.mobiusAutOf (a := 0) (b := 1) (c := 1) (d := 0) (by simp))).toAlgHom :=
    algHom_ext k (by
      simpa [AlgEquiv.autCongr, TauCeti.RatFunc.mobiusOf_def] using
        functionFieldAut_inversionAut_coordinateFunction k)
  exact AlgEquiv.ext fun a ↦ DFunLike.congr_fun h a

end TauCeti.AlgebraicGeometry.projectiveLine

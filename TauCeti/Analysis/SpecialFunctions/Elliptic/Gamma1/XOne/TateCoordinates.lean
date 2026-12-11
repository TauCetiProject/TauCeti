/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm
public import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.FunctionField.WeakForm
import TauCeti.Analysis.SpecialFunctions.Elliptic.Gamma1.TateNormalForm.WeakForm

/-!
# The Tate coordinates on the compactified modular curve `X₁(N)`

For `N ≥ 4`, the point of the fine moduli scheme `Y₁(N)` attached to `z ∈ ℍ` has coordinates the
Tate normal form coefficients `(a(z), b(z))` of `E_z = ℂ / (ℤ z + ℤ)` with the point `1 / N`. The
functions `a` and `b` are holomorphic and `Γ₁(N)`-invariant on `ℍ`, and they grow at most
exponentially at every cusp: they are weak forms of weight `0` for `Γ₁(N)`
(`UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve`,
`UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve`). This makes them
meromorphic at the cusps (`TauCeti.IsWeakForm.meromorphicFunction`), so that they are meromorphic
functions on the compact Riemann surface `X₁(N) = Γ₁(N) \ ℍ*` (`TauCeti.tateAMeromorphicFunction`,
`TauCeti.tateBMeromorphicFunction`). No expansion at the cusps is computed.

## Main definitions

* `TauCeti.tateAMeromorphicFunction` and `TauCeti.tateBMeromorphicFunction`: `a` and `b` as
  meromorphic functions on `X₁(N)`.

## References

* F. Diamond and J. Shurman, *A First Course in Modular Forms*, Graduate Texts in Mathematics 228,
  Springer, 2005, §§1.5 and 2.4.
-/

public noncomputable section

open CongruenceSubgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane

namespace TauCeti

variable (N : ℕ) [NeZero N]

/-- The first Tate normal form coefficient `a` of `(E_z, 1 / N)`, as a meromorphic function on the
compactified modular curve `X₁(N)`. Its value at the orbit of `z` is `a(z)`
(`TauCeti.tateAMeromorphicFunction_ofQuotient_mk`). -/
def tateAMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_fst_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of `TauCeti.tateAMeromorphicFunction N` at the orbit of `z` is `a(z)`. -/
@[simp]
theorem tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateAMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of `TauCeti.tateAMeromorphicFunction N` at the orbit of `z` is `a(z)`. -/
@[simp]
theorem finitePart_tateAMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateAMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.1 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateAMeromorphicFunction_ofQuotient_mk N z)

/-- The second Tate normal form coefficient `b` of `(E_z, 1 / N)`, as a meromorphic function on
the compactified modular curve `X₁(N)`. Its value at the orbit of `z` is `b(z)`
(`TauCeti.tateBMeromorphicFunction_ofQuotient_mk`). -/
def tateBMeromorphicFunction :
    RiemannSurface.MeromorphicFunction ((Gamma1 N).map sl2zToPSL2R).CompactifiedQuotient :=
  IsWeakForm.meromorphicFunction
    (UpperHalfPlane.isWeakForm_snd_tateNormalFormCoeffs_pointedWeierstrassCurve (N := N))

/-- The value of `TauCeti.tateBMeromorphicFunction N` at the orbit of `z` is `b(z)`. -/
@[simp]
theorem tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    tateBMeromorphicFunction N (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  IsWeakForm.meromorphicFunction_ofQuotient_mk _ z

/-- The finite part of `TauCeti.tateBMeromorphicFunction N` at the orbit of `z` is `b(z)`. -/
@[simp]
theorem finitePart_tateBMeromorphicFunction_ofQuotient_mk (z : ℍ) :
    (tateBMeromorphicFunction N).finitePart (ofQuotient (Quotient.mk _ z)) =
      (z.pointedWeierstrassCurve N).tateNormalFormCoeffs.2 :=
  RiemannSurface.MeromorphicFunction.finitePart_of_eq_coe
    (tateBMeromorphicFunction_ofQuotient_mk N z)

end TauCeti

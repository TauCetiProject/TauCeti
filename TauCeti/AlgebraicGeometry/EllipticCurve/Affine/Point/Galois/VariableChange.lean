/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Intertwining
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.Galois.Representation
public import TauCeti.AlgebraicGeometry.EllipticCurve.Affine.Point.VariableChange

/-!
# The Galois action on torsion under a change of variables

Let `W` be a Weierstrass curve over a field `K`, let `Ω` be an extension of `K` and let
`C : VariableChange K`. The isomorphism `(C • W)(Ω) ≃ W(Ω)` induced by `C`
(`WeierstrassCurve.pointEquivVariableChange`) commutes with every `K`-automorphism of `Ω`, since
`C` is defined over `K`. This file records the consequence that the Galois actions on the
`n`-torsion of `C • W` and of `W` have the same image, so one is surjective exactly when the
other is, and that the mod `n` Galois representations of `C • W` and of `W` are isomorphic.

## Main definitions

* `WeierstrassCurve.torsionVariableChangeRepresentationEquiv`: the isomorphism between the Galois
  representations on the `n`-torsion of `C • W` and of `W`.

## Main results

* `WeierstrassCurve.surjective_torsionGaloisAction_smul_iff`: surjectivity of the Galois action
  on `n`-torsion is invariant under isomorphism over `K`.

## References

* E. Lemos, *Some cases of Serre's uniformity problem*, Math. Z. 292 (2019), §2, proof of
  Theorem 1.1.
-/

public section

namespace WeierstrassCurve

variable {K : Type*} [Field K] (Ω : Type*) [Field Ω] [Algebra K Ω] [DecidableEq Ω]

/-- **Surjectivity of the Galois action on torsion is invariant under isomorphism over `K`.** The
change of variables `C` is defined over `K`, so the isomorphism `(C • W)(Ω) ≃ W(Ω)` it induces
commutes with every `K`-automorphism of `Ω`. -/
theorem surjective_torsionGaloisAction_smul_iff (W : WeierstrassCurve K) (C : VariableChange K)
    (n : ℤ) :
    Function.Surjective ((C • W).torsionGaloisAction (K := Ω) n) ↔
      Function.Surjective (W.torsionGaloisAction (K := Ω) n) := by
  set e :=
    AddEquiv.toMultiplicative (AddAut.congr ((W.pointEquivVariableChange Ω C).torsionByCongr n))
  have he : W.torsionGaloisAction (K := Ω) n =
      e.toMonoidHom.comp ((C • W).torsionGaloisAction (K := Ω) n) := by
    ext σ P
    simp [e, AddAut.congr_apply]
  rw [he, MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom, EquivLike.comp_surjective]

variable (W : WeierstrassCurve K) (C : VariableChange K) (n : ℕ)

/-- **The mod `n` Galois representation is invariant under isomorphism over `K`**: the change of
variables `C` identifies the representation on `(C • W)(Ω)[n]` with that on `W(Ω)[n]`. -/
noncomputable def torsionVariableChangeRepresentationEquiv :
    Representation.Equiv ((C • W).torsionGaloisRepresentation Ω n)
      (W.torsionGaloisRepresentation Ω n) :=
  .mk { ((W.pointEquivVariableChange Ω C).torsionByCongr (n : ℤ)).toAddMonoidHom.toZModLinearMap n,
        (W.pointEquivVariableChange Ω C).torsionByCongr (n : ℤ) with }
    fun σ ↦ LinearMap.ext fun P ↦ Subtype.ext <| by
      simp [map_pointEquivVariableChange]

/-- On points, `torsionVariableChangeRepresentationEquiv` is the change of variables. -/
@[simp]
theorem coe_torsionVariableChangeRepresentationEquiv_apply
    (P : AddSubgroup.torsionBy ((C • W)⁄Ω).toAffine.Point (n : ℤ)) :
    (W.torsionVariableChangeRepresentationEquiv Ω C n P : (W⁄Ω).toAffine.Point) =
      W.pointEquivVariableChange Ω C P := by
  simp [torsionVariableChangeRepresentationEquiv]

/-- On points, the inverse of `torsionVariableChangeRepresentationEquiv` is the inverse change of
variables. -/
@[simp]
theorem coe_torsionVariableChangeRepresentationEquiv_symm_apply
    (P : AddSubgroup.torsionBy (W⁄Ω).toAffine.Point (n : ℤ)) :
    ((W.torsionVariableChangeRepresentationEquiv Ω C n).symm P : ((C • W)⁄Ω).toAffine.Point) =
      (W.pointEquivVariableChange Ω C).symm P := by
  rw [AddEquiv.eq_symm_apply, ← coe_torsionVariableChangeRepresentationEquiv_apply,
    Representation.Equiv.apply_symm_apply]

end WeierstrassCurve

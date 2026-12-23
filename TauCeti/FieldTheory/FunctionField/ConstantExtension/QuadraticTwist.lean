/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Genus
public import TauCeti.RingTheory.TensorProduct.QuadraticTwist
import TauCeti.FieldTheory.FunctionField.ConstantExtension.FractionField
import TauCeti.FieldTheory.FunctionField.ConstantExtension.GaloisDescent
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Genus.Basic
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Equiv

/-!
# Quadratic twists of function fields

Let `F / k` be an algebraic function field with exact constant field `k`, let `w` be an involution
of `F` over `k`, and let `δ` be a sign character of a finite Galois extension `M / k`. The
quadratic twist `F^δ` of `F` by `w` along `δ` (`AlgEquiv.quadraticTwist`) is then the function
field of a curve over `k`, the twist of the curve of `F` by the cocycle of `δ` with values in
`{1, w}`. The two function fields have the same constant field extension `F ⊗[k] M` to `M`, so
the twist again has exact constant field `k`, and it has the same genus as `F`.

The twist is constructed as a subalgebra of `F ⊗[k] M`, which is a field by
`AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn`. The invariants are stated for a field
`E` with an isomorphism from `E` to the twist, so that they apply to every model of it.

## Main results

* `AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn`: the twist is a field.
* `TauCeti.IsFunctionField.of_algEquiv_quadraticTwist`: it is an algebraic function field.
* `IsIntegrallyClosedIn.of_algEquiv_quadraticTwist`: its field of constants is `k`.
* `TauCeti.genus_eq_of_algEquiv_quadraticTwist`: twisting preserves the genus.

## References

* H. Stichtenoth, *Algebraic Function Fields and Codes*, second edition, Section III.6.
-/

public section

open TauCeti IntermediateField
open scoped TensorProduct

variable {k F M : Type*} [Field k] [Field F] [Algebra k F] [Field M] [Algebra k M]
  (w : F ≃ₐ[k] F) (hw : w * w = 1) (δ : (M ≃ₐ[k] M) →* ℤˣ)

/-- If `k` is the exact constant field of `F` and `M / k` is separable, every quadratic twist of
`F` along a character of `M / k` is a field. -/
theorem AlgEquiv.isField_quadraticTwist_of_isIntegrallyClosedIn [Algebra.IsSeparable k M]
    (hex : IsIntegrallyClosedIn k F) : IsField (w.quadraticTwist hw δ) := by
  exact w.isField_quadraticTwist hw δ (isField_tensorProduct_of_isIntegrallyClosedIn hex M)

variable {E : Type*} [Field E] [Algebra k E] (e : E ≃ₐ[k] w.quadraticTwist hw δ)

include e in
/-- **A quadratic twist of a function field is a function field**, as soon as it is a field. -/
theorem TauCeti.IsFunctionField.of_algEquiv_quadraticTwist [FiniteDimensional k M]
    (hF : IsFunctionField k F) : IsFunctionField k E := by
  -- A residue field `Q` of `F ⊗[k] M` is finite over `F` and algebraic over the twist.
  obtain ⟨I, hI⟩ := Ideal.exists_maximal (F ⊗[k] M)
  let _ : Field (F ⊗[k] M ⧸ I) := Ideal.Quotient.field I
  have hQ : IsFunctionField k (F ⊗[k] M ⧸ I) := hF.finite_extension
  let i : E →ₐ[k] F ⊗[k] M ⧸ I :=
    (Ideal.Quotient.mkₐ k I).comp ((w.quadraticTwist hw δ).val.comp e.toAlgHom)
  let _ : Algebra E (F ⊗[k] M ⧸ I) := i.toRingHom.toAlgebra
  have : IsScalarTower k E (F ⊗[k] M ⧸ I) := .of_algebraMap_eq fun c ↦ (i.commutes c).symm
  have hi (x : E) :
      algebraMap E (F ⊗[k] M ⧸ I) x = Ideal.Quotient.mk I (e x : F ⊗[k] M) := by
    simp [i, RingHom.algebraMap_toAlgebra]
  have := w.isIntegral_quadraticTwist hw δ
  have : Algebra.IsIntegral E (F ⊗[k] M ⧸ I) := ⟨fun q ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine (Algebra.IsIntegral.isIntegral (R := w.quadraticTwist hw δ) z).map_of_comp_eq
      e.symm.toRingHom (Ideal.Quotient.mk I) (RingHom.ext fun x ↦ (hi (e.symm x)).trans ?_)
    rw [e.apply_symm_apply, RingHom.comp_apply, Subalgebra.algebraMap_apply]⟩
  exact hQ.of_isAlgebraic_top

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- A model of the twist is isomorphic to the fixed field of the twisted action. -/
private noncomputable def equivFixedField (h : IsField (F ⊗[k] M)) :
    letI := h.toField
    E ≃ₐ[k] fixedField (w.quadraticTwistAction hw δ).range :=
  letI := h.toField
  e.trans (Subalgebra.equivOfEq _ _ (w.toSubalgebra_fixedField_quadraticTwistAction hw δ h).symm)

include e in
/-- **A quadratic twist has the same exact constant field.** -/
theorem IsIntegrallyClosedIn.of_algEquiv_quadraticTwist [IsGalois k M]
    (hex : IsIntegrallyClosedIn k F) :
    IsIntegrallyClosedIn k E := by
  have h := isField_tensorProduct_of_isIntegrallyClosedIn hex M
  let _ : Field (F ⊗[k] M) := h.toField
  have hexM : IsIntegrallyClosedIn M (F ⊗[k] M) := hex.of_constantCompositum_eq_top
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k))
  exact (equivFixedField w hw δ e h).symm.isIntegrallyClosedIn.mp
    (GaloisDescent.isIntegrallyClosedIn_fixedField (w.quadraticTwistAction_algebraMap hw δ) hexM)

include e in
/-- **Quadratic twists preserve the genus.** -/
theorem TauCeti.genus_eq_of_algEquiv_quadraticTwist [IsGalois k M] [FiniteDimensional k M]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) : genus k E = genus k F := by
  have h := isField_tensorProduct_of_isIntegrallyClosedIn hex M
  let _ : Field (F ⊗[k] M) := h.toField
  let e' := equivFixedField w hw δ e h
  -- Both function fields have the genus of the common constant field extension `F ⊗[k] M`.
  have hE : genus k E = genus k (fixedField (w.quadraticTwistAction hw δ).range) :=
    genus_eq_of_ringEquiv (RingEquiv.refl k) e'.symm.toRingEquiv (by simp)
  rw [hE, ← genus_eq_genus_of_constantCompositum_eq_top (k' := M) (F' := F ⊗[k] M)
      (.of_algEquiv_quadraticTwist w hw δ (e'.symm.trans e) hF)
      (.of_algEquiv_quadraticTwist w hw δ (e'.symm.trans e) hex)
      (GaloisDescent.constantCompositum_fixedField_eq_top (w.quadraticTwistAction_algebraMap hw δ)),
    genus_eq_genus_of_constantCompositum_eq_top hF hex
      (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k))]

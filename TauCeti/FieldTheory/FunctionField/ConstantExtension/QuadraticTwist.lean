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
  have := isDomain_tensorProduct_of_isIntegrallyClosedIn hex M
  exact w.isField_quadraticTwist hw δ
    (Algebra.TensorProduct.isField_of_isAlgebraic k F M (.inr inferInstance))

/-- The twist consists of the invariants of a finite group, so the extension of constants is
integral over it. -/
private theorem isIntegral_quadraticTwist [FiniteDimensional k M] :
    Algebra.IsIntegral (w.quadraticTwist hw δ) (F ⊗[k] M) := by
  have : Finite (w.quadraticTwistAction hw δ).range :=
    Set.finite_range (w.quadraticTwistAction hw δ)
  have : Algebra.IsInvariant (w.quadraticTwist hw δ) (F ⊗[k] M)
      (w.quadraticTwistAction hw δ).range := ⟨fun z hz ↦
    ⟨⟨z, (w.mem_quadraticTwist_iff hw δ).2 fun g ↦ hz ⟨_, g, rfl⟩⟩, rfl⟩⟩
  exact Algebra.IsInvariant.isIntegral _ _ (w.quadraticTwistAction hw δ).range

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
  have := isIntegral_quadraticTwist (M := M) w hw δ
  have : Algebra.IsIntegral E (F ⊗[k] M ⧸ I) := ⟨fun q ↦ by
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective q
    refine (Algebra.IsIntegral.isIntegral (R := w.quadraticTwist hw δ) z).map_of_comp_eq
      e.symm.toRingHom (Ideal.Quotient.mk I) (RingHom.ext fun x ↦ (hi (e.symm x)).trans ?_)
    rw [e.apply_symm_apply, RingHom.comp_apply, Subalgebra.algebraMap_apply]⟩
  exact hQ.of_isAlgebraic_top

attribute [local instance] Algebra.TensorProduct.rightAlgebra
  Algebra.TensorProduct.right_isScalarTower

/-- The twisted action is semilinear over the constants. -/
private theorem quadraticTwistAction_algebraMap (g : M ≃ₐ[k] M) (c : M) :
    w.quadraticTwistAction hw δ g (algebraMap M (F ⊗[k] M) c) = algebraMap M (F ⊗[k] M) (g c) := by
  simp [RingHom.algebraMap_toAlgebra]

/-- When `F ⊗[k] M` is a field, the twist is the fixed field of the twisted action. -/
private theorem toSubalgebra_fixedField_quadraticTwistAction (h : IsField (F ⊗[k] M)) :
    letI := h.toField
    (fixedField (w.quadraticTwistAction hw δ).range).toSubalgebra = w.quadraticTwist hw δ := by
  let _ := h.toField
  ext z
  simp [mem_fixedField_iff, AlgEquiv.mem_quadraticTwist_iff]

include e in
/-- **A quadratic twist has the same exact constant field.** -/
theorem IsIntegrallyClosedIn.of_algEquiv_quadraticTwist [IsGalois k M]
    (hex : IsIntegrallyClosedIn k F) :
    IsIntegrallyClosedIn k E := by
  have := isDomain_tensorProduct_of_isIntegrallyClosedIn hex M
  have h : IsField (F ⊗[k] M) :=
    Algebra.TensorProduct.isField_of_isAlgebraic k F M (.inr inferInstance)
  let _ : Field (F ⊗[k] M) := h.toField
  have hexM : IsIntegrallyClosedIn M (F ⊗[k] M) := hex.of_constantCompositum_eq_top
    (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k))
  exact (e.trans (Subalgebra.equivOfEq _ _
    (toSubalgebra_fixedField_quadraticTwistAction w hw δ h).symm)).symm.isIntegrallyClosedIn.mp
      (GaloisDescent.isIntegrallyClosedIn_fixedField (quadraticTwistAction_algebraMap w hw δ) hexM)

include e in
/-- **Quadratic twists preserve the genus.** -/
theorem TauCeti.genus_eq_of_algEquiv_quadraticTwist [IsGalois k M] [FiniteDimensional k M]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) : genus k E = genus k F := by
  have := isDomain_tensorProduct_of_isIntegrallyClosedIn hex M
  have h : IsField (F ⊗[k] M) :=
    Algebra.TensorProduct.isField_of_isAlgebraic k F M (.inr inferInstance)
  let _ : Field (F ⊗[k] M) := h.toField
  let e' : E ≃ₐ[k] fixedField (w.quadraticTwistAction hw δ).range :=
    e.trans (Subalgebra.equivOfEq _ _ (toSubalgebra_fixedField_quadraticTwistAction w hw δ h).symm)
  -- Both function fields have the genus of the common constant field extension `F ⊗[k] M`.
  have hE : genus k E = genus k (fixedField (w.quadraticTwistAction hw δ).range) :=
    genus_eq_of_ringEquiv (RingEquiv.refl k) e'.symm.toRingEquiv (by simp)
  rw [hE, ← genus_eq_genus_of_constantCompositum_eq_top (k' := M) (F' := F ⊗[k] M)
      (.of_algEquiv_quadraticTwist w hw δ (e'.symm.trans e) hF)
      (.of_algEquiv_quadraticTwist w hw δ (e'.symm.trans e) hex)
      (GaloisDescent.constantCompositum_fixedField_eq_top (quadraticTwistAction_algebraMap w hw δ)),
    genus_eq_genus_of_constantCompositum_eq_top hF hex
      (constantCompositum_eq_top_of_isFractionRing_tensorProduct (k := k))]

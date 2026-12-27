/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.QuantumGroups.UqSl2.Chevalley.Basic
public import TauCeti.QuantumGroups.UqSl2.Weights
public import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
public import Mathlib.RingTheory.SimpleModule.Basic
import TauCeti.Algebra.Algebra.Tower

/-!
# Restriction of scalars along the native Chevalley involution

The Chevalley twist is the existing `ModuleCat.restrictScalars` construction. It changes
only the action of `UqSl2 q`, exchanging raising and lowering and inverting weights.
Twisting twice gives the canonical identity isomorphism. Simplicity and complex
finite dimensionality are preserved. No new module category or transport framework is needed.

J. C. Jantzen, *Lectures on Quantum Groups*, GSM 6, AMS, 1996, §2.13, p. 24,
uses this twist in the finite-dimensional simple-module classification at odd roots of
unity. The transport statements here require none of those classification hypotheses.
-/

public noncomputable section

namespace TauCeti.UqSl2

variable (q : ℂ)

/-- The scalar-restriction functor along the same-parameter Chevalley involution. -/
abbrev chevalleyTwistFunctor :=
  ModuleCat.restrictScalars (chevalleyInvolution q).toAlgHom.toRingHom

/-- A module with scalars restricted along the native Chevalley involution. -/
abbrev chevalleyTwist (M : ModuleCat (UqSl2 q)) : ModuleCat (UqSl2 q) :=
  (chevalleyTwistFunctor q).obj M

variable (M : ModuleCat (UqSl2 q))

/-- The canonical module-linear equivalence from a module to its double twist. -/
def chevalleyTwistTwistEquiv : M ≃ₗ[UqSl2 q] chevalleyTwist q (chevalleyTwist q M) :=
  (ModuleCat.restrictScalarsComp'App (chevalleyInvolution q).toAlgHom.toRingHom
    (chevalleyInvolution q).toAlgHom.toRingHom (RingHom.id _)
    (RingHom.ext fun a => (chevalleyInvolution_chevalleyInvolution q a).symm) M).toLinearEquiv

/-- The double-twist equivalence is the identity on vectors. -/
@[simp] theorem chevalleyTwistTwistEquiv_apply (v : M) :
    chevalleyTwistTwistEquiv q M v = v :=
  (CategoryTheory.Iso.toLinearEquiv_apply _ _).trans
    (ModuleCat.restrictScalarsComp'App_hom_apply _ _ _ _ _ _)

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- Restricting scalars along the Chevalley involution preserves and reflects simplicity. -/
theorem isSimpleModule_chevalleyTwist_iff :
    IsSimpleModule (UqSl2 q) (chevalleyTwist q M) ↔ IsSimpleModule (UqSl2 q) M := by
  let φ := (chevalleyInvolution q).toRingEquiv.restrictScalarsSemilinearEquiv M
  exact φ.toLinearMap.isSimpleModule_iff_of_bijective φ.bijective

variable [Module ℂ M]

instance : Module ℂ (chevalleyTwist q M) := inferInstanceAs (Module ℂ M)

/-- Twisting leaves the complex vector space unchanged. -/
@[expose] def chevalleyTwistLinearEquiv : M ≃ₗ[ℂ] chevalleyTwist q M := LinearEquiv.refl ℂ M

/-- Complex finite dimensionality is preserved and reflected by twisting. -/
theorem finiteDimensional_chevalleyTwist_iff :
    FiniteDimensional ℂ (chevalleyTwist q M) ↔ FiniteDimensional ℂ M :=
  ⟨fun _ => (chevalleyTwistLinearEquiv q M).symm.finiteDimensional,
    fun _ => (chevalleyTwistLinearEquiv q M).finiteDimensional⟩

variable [IsScalarTower ℂ (UqSl2 q) M]

instance : IsScalarTower ℂ (UqSl2 q) (chevalleyTwist q M) :=
  (chevalleyInvolution q).toAlgHom.isScalarTower_compHom (M := M)

omit [IsScalarTower ℂ (UqSl2 q) M] in
/-- A twisted action is the original action of the image under the involution. -/
theorem smul_chevalleyTwist (a : UqSl2 q) (v : M) :
    a • chevalleyTwistLinearEquiv q M v =
      chevalleyTwistLinearEquiv q M (chevalleyInvolution q a • v) := rfl

/-- A weight becomes its inverse under the Chevalley twist, including the zero-weight case. -/
theorem chevalleyTwist_mem_weightSpace_iff {μ : ℂ} {v : M} :
    chevalleyTwistLinearEquiv q M v ∈ weightSpace q (chevalleyTwist q M) μ⁻¹ ↔
      v ∈ weightSpace q M μ := by
  constructor
  · intro hv
    have h := kInv_smul_of_mem_weightSpace (q := q)
      (V := chevalleyTwist q M) hv
    rw [mem_weightSpace_iff]
    apply (chevalleyTwistLinearEquiv q M).injective
    simpa only [smul_chevalleyTwist, chevalleyInvolution_kInv, inv_inv,
      ← LinearEquiv.map_smul] using h
  · intro hv
    rw [mem_weightSpace_iff, smul_chevalleyTwist, chevalleyInvolution_k,
      kInv_smul_of_mem_weightSpace hv, LinearEquiv.map_smul]

omit [IsScalarTower ℂ (UqSl2 q) M] in
/-- A highest vector in the twist is precisely a lowest vector in the original module. -/
theorem e_smul_chevalleyTwist_eq_zero_iff (v : M) :
    e q • chevalleyTwistLinearEquiv q M v = 0 ↔ f q • v = 0 := by
  rw [smul_chevalleyTwist, chevalleyInvolution_e,
    ← (chevalleyTwistLinearEquiv q M).map_zero, (chevalleyTwistLinearEquiv q M).injective.eq_iff]

omit [IsScalarTower ℂ (UqSl2 q) M] in
/-- A lowest vector in the twist is precisely a highest vector in the original module. -/
theorem f_smul_chevalleyTwist_eq_zero_iff (v : M) :
    f q • chevalleyTwistLinearEquiv q M v = 0 ↔ e q • v = 0 := by
  rw [smul_chevalleyTwist, chevalleyInvolution_f,
    ← (chevalleyTwistLinearEquiv q M).map_zero, (chevalleyTwistLinearEquiv q M).injective.eq_iff]

end TauCeti.UqSl2

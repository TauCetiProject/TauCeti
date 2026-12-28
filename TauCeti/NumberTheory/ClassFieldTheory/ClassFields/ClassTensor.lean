/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.Conjugation
public import TauCeti.NumberTheory.NumberField.Cyclotomic.PrimaryClass

/-!
# Arithmetic Artin reciprocity on p-adic class tensors

The arithmetic Artin isomorphism identifies the p-adic class tensor with the p-primary
subgroup of the Galois group of the Hilbert class field. For a cyclotomic field, every
unit residue acts there by conjugation through any lift of its cyclotomic automorphism.
This specifies the direction of the action when passing from class group eigenspaces to
unramified Galois groups.

We use `hilbertClassArtinEquiv_conj` and the linear comparison with primary components.
See R. Sharifi, *Iwasawa Theory*, Propositions 1.3.1–1.3.2, and B. Mazur,
*Modular curves and the Eisenstein ideal*, I §2, equations (2.4)–(2.6).
-/

public noncomputable section

open NumberField IsCyclotomicExtension.Rat TauCeti.AddCommGroup
open scoped TensorProduct IsMulCommutative

namespace TauCeti.ClassFieldTheory

variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [NumberField K]

/-- The p-adic class tensor maps isomorphically onto the p-primary part of the Hilbert
class field Galois group by arithmetic reciprocity. -/
def classTensorArtinEquiv :
    ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K)) ≃ₗ[ℤ_[p]]
      AddCommGroup.primaryComponent (Additive Gal(hilbertClassField K/K)) p :=
  ((hilbertClassArtinEquiv K).toAdditive.toIntLinearEquiv.baseChange ℤ ℤ_[p] _ _).trans
    (padicIntTensorEquivPrimaryComponent p _)

variable {p K}

/-- The automorphism attached to a tensor is the Artin symbol of its primary class. -/
@[simp]
theorem classTensorArtinEquiv_apply (t : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :
    (classTensorArtinEquiv p K t).val.toMul =
      hilbertClassArtinEquiv K (padicIntTensorEquivPrimaryComponent p _ t).val.toMul := by
  let e := (hilbertClassArtinEquiv K).toAdditive
  have he : e.toIntLinearEquiv.toLinearMap = e.toAddMonoidHom.toIntLinearMap := by
    ext
    simp
  rw [classTensorArtinEquiv, LinearEquiv.trans_apply,
    ← LinearEquiv.coe_toLinearMap (e.toIntLinearEquiv.baseChange ℤ ℤ_[p] _ _)]
  simp only [LinearEquiv.coe_baseChange, he,
    AddMonoidHom.padicIntTensorEquivPrimaryComponent_baseChange,
    AddMonoidHom.coe_primaryComponentLinearMap_apply]
  simp [e]

/-- The inverse sends a p-primary automorphism to one tensored with its inverse Artin image. -/
@[simp]
theorem classTensorArtinEquiv_symm_apply
    (σ : AddCommGroup.primaryComponent (Additive Gal(hilbertClassField K/K)) p) :
    (classTensorArtinEquiv p K).symm σ =
      (1 : ℤ_[p]) ⊗ₜ[ℤ] Additive.ofMul ((hilbertClassArtinEquiv K).symm σ.val.toMul) := by
  simp [classTensorArtinEquiv]

/-- **Arithmetic Artin equivariance.** The residue `a` acts on tensors as conjugation by
any lift of `σ_a` to the Hilbert class field. -/
theorem classTensorArtinEquiv_cyclotomicClassAction {m : ℕ} [NeZero m]
    [IsCyclotomicExtension {m} ℚ K] (a : (ZMod m)ˣ)
    {τ : hilbertClassField K ≃+* hilbertClassField K}
    (hτ : ∀ x : K, τ (algebraMap K (hilbertClassField K) x) =
      algebraMap K (hilbertClassField K) ((galEquivZMod m K).symm a x))
    (t : ℤ_[p] ⊗[ℤ] Additive (ClassGroup (𝓞 K))) :
    (classTensorArtinEquiv p K (cyclotomicClassAction ℤ_[p] m K a t)).val.toMul =
      RingEquiv.algAutCongr ((galEquivZMod m K).symm a).toRingEquiv τ hτ
        (classTensorArtinEquiv p K t).val.toMul := by
  rw [classTensorArtinEquiv_apply, padicIntTensorEquivPrimaryComponent_cyclotomicClassAction,
    coe_cyclotomicPrimaryClassAction, classTensorArtinEquiv_apply]
  simpa [cyclotomicClassGroupAction_apply, RingEquiv.classGroupEquiv_def] using
    hilbertClassArtinEquiv_conj (σ := ((galEquivZMod m K).symm a).toRingEquiv) (τ := τ) hτ
      (padicIntTensorEquivPrimaryComponent p _ t).val.toMul

end TauCeti.ClassFieldTheory

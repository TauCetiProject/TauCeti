/-
Copyright (c) 2026 Jin-Cheng Guu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jin-Cheng Guu
-/
module

public import TauCeti.QuantumGroups.UqSl2.TypeOne.Closure
public import TauCeti.QuantumGroups.UqSl2.LadderModule.SignTensor
public import TauCeti.CategoryTheory.Monoidal.Action.Basic
public import TauCeti.QuantumGroups.UqSl2.TypeOne.Category
public import Mathlib.CategoryTheory.ObjectProperty.Equivalence

/-!
# Tensoring with the sign representation

The native sign ladder module is its own tensor inverse. Its left tensor action is therefore
an autoequivalence, using the existing monoidal action equivalence.

## References

* J. C. Jantzen, Lectures on Quantum Groups, Sections 5.2--5.4.
-/

public noncomputable section

open CategoryTheory MonoidalCategory

namespace TauCeti.UqSl2

open BialgebraModule

variable (q : ℂ) [Fact (q ≠ 0)]

namespace LadderModule

/-- The positive zero ladder is the native counit representation. -/
def trivialEquiv : LadderModule q 0 1 ≃ₗ[UqSl2 q] Trivial ℂ (UqSl2 q) := by
  let φ := (BialgebraModule.trivialEquiv ℂ (UqSl2 q)).symm.toLinearMap.comp
    ((basis q 0 1).coord 0)
  have he : ∀ j : ℕ, j ≤ 0 → φ (e q • vec q 0 1 j) = e q • φ (vec q 0 1 j) := by
    intro j hj
    have : j = 0 := by omega
    subst j
    apply (BialgebraModule.trivialEquiv ℂ (UqSl2 q)).injective
    simp [φ, vec_eq_zero_of_neg]
  have hf : ∀ j : ℕ, j ≤ 0 → φ (f q • vec q 0 1 j) = f q • φ (vec q 0 1 j) := by
    intro j hj
    have : j = 0 := by omega
    subst j
    apply (BialgebraModule.trivialEquiv ℂ (UqSl2 q)).injective
    simp [φ]
  have hk : ∀ j : ℕ, j ≤ 0 → φ (k q • vec q 0 1 j) = k q • φ (vec q 0 1 j) := by
    intro j hj
    have : j = 0 := by omega
    subst j
    apply (BialgebraModule.trivialEquiv ℂ (UqSl2 q)).injective
    simp [φ]
  refine LinearEquiv.ofBijective (homOfVec φ he hf hk) ?_
  have hfun : ⇑(homOfVec φ he hf hk) = φ := funext (homOfVec_apply φ he hf hk)
  rw [hfun]
  constructor
  · intro x y h
    apply (basis q 0 1).repr.injective
    ext i
    have : i = 0 := Fin.ext (by omega)
    subst i
    simpa [φ] using congrArg (BialgebraModule.trivialEquiv ℂ (UqSl2 q)) h
  · intro y
    refine ⟨BialgebraModule.trivialEquiv ℂ (UqSl2 q) y • vec q 0 1 0, ?_⟩
    apply (BialgebraModule.trivialEquiv ℂ (UqSl2 q)).injective
    simp [φ, vec_zero]

end LadderModule

/-- The sign ladder module is its own tensor inverse in the native finite Hopf module category. -/
def signTensorSquareIso :
    FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) (LadderModule q 0 (-1)) ⊗
      FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) (LadderModule q 0 (-1)) ≅
        𝟙_ (FiniteHopfModuleCat ℂ (UqSl2 q)) := by
  have comparison (M N : FiniteHopfModuleCat ℂ (UqSl2 q))
      (eM : M ≃ₗ[UqSl2 q] LadderModule q 0 (-1))
      (eN : N ≃ₗ[UqSl2 q] LadderModule q 0 (-1)) :
      (M ⊗ N : FiniteHopfModuleCat ℂ (UqSl2 q)) ≃ₗ[UqSl2 q]
        Tensor ℂ (UqSl2 q) (LadderModule q 0 (-1)) (LadderModule q 0 (-1)) := by
    with_unfolding_all exact tensorCongr ℂ (UqSl2 q) eM eN
  let S := FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) (LadderModule q 0 (-1))
  let eS : S ≃ₗ[UqSl2 q] LadderModule q 0 (-1) := LinearEquiv.refl _ _
  let eT : Trivial ℂ (UqSl2 q) ≃ₗ[UqSl2 q]
      (𝟙_ (FiniteHopfModuleCat ℂ (UqSl2 q)) : FiniteHopfModuleCat ℂ (UqSl2 q)) :=
    LinearEquiv.refl _ _
  let e0 : LadderModule q 0 (-(-1 : ℤˣ)) ≃ₗ[UqSl2 q] Trivial ℂ (UqSl2 q) := by
    rw [show -(-1 : ℤˣ) = 1 from Units.ext (by norm_num)]
    exact LadderModule.trivialEquiv q
  exact (((comparison S S eS eS).trans
    (LadderModule.signTensorEquiv q 0 (-1))).trans (e0.trans eT)).toFiniteHopfModuleCatIso

/-- Left tensoring with the sign ladder is an autoequivalence of native finite Hopf modules. -/
def signTensorEquivalence : FiniteHopfModuleCat ℂ (UqSl2 q) ≌
    FiniteHopfModuleCat ℂ (UqSl2 q) :=
  MonoidalLeftAction.actionLeftEquivOfIso (FiniteHopfModuleCat ℂ (UqSl2 q))
    (signTensorSquareIso q) (signTensorSquareIso q)

/-- The left sign tensor action has the raw native coproduct tensor carrier, with the canonical
scalar-field action of the finite Hopf module on its right factor. -/
def signTensorCarrierEquiv (V : FiniteHopfModuleCat ℂ (UqSl2 q)) :
    ((signTensorEquivalence q).functor.obj V : FiniteHopfModuleCat ℂ (UqSl2 q)) ≃ₗ[UqSl2 q]
      Tensor ℂ (UqSl2 q) (LadderModule q 0 (-1)) V := by
  have comparison (M N : FiniteHopfModuleCat ℂ (UqSl2 q))
      (eM : M ≃ₗ[UqSl2 q] LadderModule q 0 (-1)) (eN : N ≃ₗ[UqSl2 q] V) :
      (M ⊗ N : FiniteHopfModuleCat ℂ (UqSl2 q)) ≃ₗ[UqSl2 q]
        Tensor ℂ (UqSl2 q) (LadderModule q 0 (-1)) V := by
    with_unfolding_all exact tensorCongr ℂ (UqSl2 q) eM eN
  let S := FiniteHopfModuleCat.of (k := ℂ) (H := UqSl2 q) (LadderModule q 0 (-1))
  have hf : (signTensorEquivalence q).functor =
      MonoidalLeftAction.actionLeft (FiniteHopfModuleCat ℂ (UqSl2 q)) S :=
    MonoidalLeftAction.actionLeftEquivOfIso_functor _ (signTensorSquareIso q)
      (signTensorSquareIso q)
  let e : (signTensorEquivalence q).functor.obj V ≅ S ⊗ V :=
    eqToIso ((congrArg (fun F => F.obj V) hf).trans (by rfl))
  exact (FiniteHopfModuleCat.isoToLinearEquiv e).trans
    (comparison S V (LinearEquiv.refl _ _) (LinearEquiv.refl _ _))

/-- The negative-weight full subcategory of the native finite Hopf module category. -/
@[expose]
def negativeWeights : ObjectProperty (FiniteHopfModuleCat ℂ (UqSl2 q)) :=
  fun V => IsWeightModule q V (Set.range fun n : ℤ => -q ^ n)

instance : (negativeWeights q).IsClosedUnderIsomorphisms where
  of_iso e hV := hV.of_surjective e.hom.hom.hom (by
    simpa only [Function.Surjective, FiniteHopfModuleCat.isoToLinearEquiv_apply] using
      (FiniteHopfModuleCat.isoToLinearEquiv e).surjective)

variable {q} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (UqSl2 q) V] [IsScalarTower ℂ (UqSl2 q) V] {S : Set ℂ}

/-- Left tensoring with the sign module negates the prescribed weight set. -/
theorem IsWeightModule.signTensor (hV : IsWeightModule q V S) :
    IsWeightModule q (Tensor ℂ (UqSl2 q) (LadderModule q 0 (-1)) V) (Neg.neg '' S) := by
  have hS : IsWeightModule q (LadderModule q 0 (-1)) {(-1 : ℂ)} :=
    LadderModule.isWeightModule (by intro j; have : j = 0 := Fin.ext (by omega); subst j; simp)
  refine (IsWeightModule.tensor hS hV).mono ?_
  rintro _ ⟨μ, hμ, ν, hν, rfl⟩
  rw [Set.mem_singleton_iff] at hμ
  subst μ
  exact ⟨ν, hν, by simp⟩

/-- The actual categorical left sign tensor action negates the prescribed weights. -/
theorem isWeightModule_signTensorEquivalence (V : FiniteHopfModuleCat ℂ (UqSl2 q))
    (hV : IsWeightModule q V S) :
    IsWeightModule q ((signTensorEquivalence q).functor.obj V) (Neg.neg '' S) :=
  hV.signTensor.of_surjective (signTensorCarrierEquiv q V).symm.toLinearMap
    (signTensorCarrierEquiv q V).symm.surjective

/-- The categorical sign action sends positive modules to negative modules. -/
theorem negativeWeights_signTensorEquivalence (V : FiniteHopfModuleCat ℂ (UqSl2 q))
    (hV : IsTypeOne q V) : negativeWeights q ((signTensorEquivalence q).functor.obj V) := by
  refine (isWeightModule_signTensorEquivalence V hV).mono ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, rfl⟩

/-- The categorical sign action sends negative modules to positive modules. -/
theorem isTypeOne_signTensorEquivalence (V : FiniteHopfModuleCat ℂ (UqSl2 q))
    (hV : negativeWeights q V) : IsTypeOne q ((signTensorEquivalence q).functor.obj V) := by
  refine (isWeightModule_signTensorEquivalence V hV).mono ?_
  rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
  exact ⟨n, by simp⟩

/-- The sign autoequivalence exchanges precisely the positive and negative object properties. -/
theorem isTypeOne_iff_negativeWeights_signTensorEquivalence
    (V : FiniteHopfModuleCat ℂ (UqSl2 q)) :
    IsTypeOne q V ↔ negativeWeights q ((signTensorEquivalence q).functor.obj V) := by
  refine ⟨negativeWeights_signTensorEquivalence V, fun hV => ?_⟩
  have h2 := isTypeOne_signTensorEquivalence ((signTensorEquivalence q).functor.obj V) hV
  have he : (signTensorEquivalence q).inverse = (signTensorEquivalence q).functor := by
    simp only [signTensorEquivalence, MonoidalLeftAction.actionLeftEquivOfIso_functor,
      MonoidalLeftAction.actionLeftEquivOfIso_inverse]
  let e := FiniteHopfModuleCat.isoToLinearEquiv
    (((signTensorEquivalence q).unitIso.app V) ≪≫
      eqToIso (congrArg (fun F => F.obj ((signTensorEquivalence q).functor.obj V)) he))
  exact h2.of_surjective e.symm.toLinearMap e.symm.surjective

variable (q)

/-- The sign autoequivalence restricts to an equivalence between the positive and negative full
subcategories, using the native full-subcategory restriction of equivalences. -/
def signTypeOneEquivalence : TypeOne q ≌ (negativeWeights q).FullSubcategory :=
  (signTensorEquivalence q).congrFullSubcategory (by
    funext V
    exact propext (isTypeOne_iff_negativeWeights_signTensorEquivalence V).symm)

end TauCeti.UqSl2

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.BalancedExtension

import TauCeti.Algebra.Module.LinearMap.CompHom
import TauCeti.Algebra.Ring.Prod
import TauCeti.RingTheory.Idempotents.Module

/-!
# Coordinate decomposition of modules over a product ring via balanced extension

Any `(R × S)`-module `P` decomposes as the product of its balanced extensions of scalars along the
projections `RingHom.fst R S` and `RingHom.snd R S`, viewed back as `(R × S)`-modules by
restriction of scalars (`TauCeti.BalancedExtension.prodModuleLinearEquiv`).

## Main definitions

* `TauCeti.BalancedExtension.prodModuleLinearEquiv`: coordinate decomposition of an
  `(R × S)`-module into extensions along `RingHom.fst R S` and `RingHom.snd R S`.
-/

public section

namespace TauCeti.BalancedExtension

universe u₁ u₂ v

section Split

variable {E : Type u₁} {A : Type u₂} [Ring E] [Ring A]

private noncomputable def splitInclude (p : E →+* A) (P : ModuleCat.{v} E) :
    P →ₗ[E] (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) :=
  letI : Module E (BalancedExtension p P) := Module.compHom _ p
  (includeRight p P).toLinearMapOfCompHom (fun _ _ ↦ rfl)

private theorem splitInclude_apply (p : E →+* A) (P : ModuleCat.{v} E) (x : P) :
    splitInclude p P x =
      (show (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) from
        tmul p 1 x) :=
  -- `ModuleCat.restrictScalars` keeps the carrier `BalancedExtension p P` with action
  -- `Module.compHom _ p`.
  letI : Module E (BalancedExtension p P) := Module.compHom _ p
  (congrFun (LinearMap.coe_toLinearMapOfCompHom (includeRight p P) fun _ _ ↦ rfl) x).trans
    (includeRight_apply (f := p) (P := P) x)

section SplitLift

variable (p : E →+* A) (j : A →+ E) (hL : ∀ e a, e * j a = j (p e * a))
  (hR : ∀ a e, j a * e = j (a * p e)) (P : ModuleCat.{v} E)

private noncomputable def splitLiftAddHom : BalancedExtension p P →+ P :=
  (BalancedTensorProduct.lift
    (LinearMap.mk₂ ℤ (fun a x ↦ j ((Scalars.of p).symm a) • x)
      (fun _ _ _ ↦ by rw [_root_.map_add, _root_.map_add, add_smul])
      (fun _ _ _ ↦ by rw [map_zsmul, map_zsmul, smul_assoc])
      (fun _ _ _ ↦ smul_add _ _ _) (fun _ _ _ ↦ smul_comm _ _ _))
    fun _ a _ ↦ by
      obtain ⟨a, rfl⟩ := (Scalars.of p).surjective a
      simp only [LinearMap.mk₂_apply, Scalars.op_smul_of, AddEquiv.symm_apply_apply,
        ← mul_smul, hR]).toAddMonoidHom

private theorem splitLiftAddHom_tmul (a : A) (x : P) :
    splitLiftAddHom p j hR P (tmul p a x) = j a • x := by
  rw [tmul_def]
  exact (BalancedTensorProduct.lift_tmul _ _ _ x).trans
    (by simp only [LinearMap.mk₂_apply, AddEquiv.symm_apply_apply])

private noncomputable def splitLift :
    (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) →ₗ[E] P where
  toFun q := splitLiftAddHom p j hR P q
  map_add' _ _ := _root_.map_add _ _ _
  map_smul' e q := by
    rw [ModuleCat.restrictScalars.smul_def, RingHom.id_apply]
    induction (show BalancedExtension p P from q) using induction_on with
    | tmul a x =>
      rw [smul_tmul, splitLiftAddHom_tmul, splitLiftAddHom_tmul, ← hL, mul_smul]
    | add _ _ hx hy => rw [smul_add, _root_.map_add, hx, hy, _root_.map_add, smul_add]

private theorem splitLift_tmul (a : A) (x : P) :
    splitLift p j hL hR P
      (show (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) from
        tmul p a x) = j a • x :=
  splitLiftAddHom_tmul p j hR P a x

end SplitLift

private theorem tmul_splitLiftAddHom_self {p : E →+* A} {j : A →+ E} (hpj : ∀ a, p (j a) = a)
    {hR : ∀ a e, j a * e = j (a * p e)} {P : ModuleCat.{v} E} (q : BalancedExtension p P) :
    tmul p 1 (splitLiftAddHom p j hR P q) = q := by
  induction q using induction_on with
  | tmul a x => rw [splitLiftAddHom_tmul, tmul_smul, one_mul, hpj]
  | add _ _ hx hy => rw [_root_.map_add, tmul_add, hx, hy]

end Split

section Prod

open scoped Pointwise

private noncomputable def splitSummandEquiv {E : Type u₁} {A : Type u₂} [Ring E] [Ring A]
    (p : E →+* A) (j : A →+ E) (hpj : ∀ a, p (j a) = a)
    (hL : ∀ e a, e * j a = j (p e * a)) (hR : ∀ a e, j a * e = j (a * p e))
    (c : Subring.center E) (hc : (c : E) = j 1) (hc_idem : IsIdempotentElem c)
    (P : ModuleCat.{v} E) :
    ↥(c • (⊤ : Submodule E P)) ≃ₗ[E]
      (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P)) :=
  LinearEquiv.ofLinearMap
    ((splitInclude p P).comp (Submodule.subtype _))
    ((splitLift p j hL hR P).codRestrict _ fun q ↦ by
      have hfix : (c : E) • splitLift p j hL hR P q = splitLift p j hL hR P q := by
        rw [← (splitLift p j hL hR P).map_smul, ModuleCat.restrictScalars.smul_def, hc, hpj,
          one_smul]
      rw [← hfix]
      exact Submodule.smul_mem_pointwise_smul _ _ _ Submodule.mem_top)
    (LinearMap.ext fun q ↦ by
      simp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.codRestrict_apply,
        LinearMap.id_apply, splitInclude_apply]
      exact tmul_splitLiftAddHom_self hpj (hR := hR) q)
    (LinearMap.ext fun ⟨x, hx⟩ ↦ Subtype.ext <| by
      dsimp only [LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.id_apply]
      rw [LinearMap.codRestrict_apply, splitInclude_apply, splitLift_tmul, ← hc]
      exact hc_idem.smul_eq_self_of_mem_smul_top hx)

private theorem splitSummandEquiv_apply {E : Type u₁} {A : Type u₂} [Ring E] [Ring A]
    (p : E →+* A) (j : A →+ E) (hpj : ∀ a, p (j a) = a)
    (hL : ∀ e a, e * j a = j (p e * a)) (hR : ∀ a e, j a * e = j (a * p e))
    (c : Subring.center E) (hc : (c : E) = j 1) (hc_idem : IsIdempotentElem c)
    (P : ModuleCat.{v} E) (x : ↥(c • (⊤ : Submodule E P))) :
    splitSummandEquiv p j hpj hL hR c hc hc_idem P x = splitInclude p P (x : P) := rfl

private theorem splitSummandEquiv_symm_apply {E : Type u₁} {A : Type u₂} [Ring E] [Ring A]
    (p : E →+* A) (j : A →+ E) (hpj : ∀ a, p (j a) = a)
    (hL : ∀ e a, e * j a = j (p e * a)) (hR : ∀ a e, j a * e = j (a * p e))
    (c : Subring.center E) (hc : (c : E) = j 1) (hc_idem : IsIdempotentElem c)
    (P : ModuleCat.{v} E)
    (q : (ModuleCat.restrictScalars p).obj (ModuleCat.of A (BalancedExtension p P))) :
    ((splitSummandEquiv p j hpj hL hR c hc hc_idem P).symm q : P) = splitLift p j hL hR P q := rfl

variable (R : Type u₁) (S : Type u₂) [Ring R] [Ring S]

private def prodCenterFst : Subring.center (R × S) :=
  ⟨(1, 0), Subring.mem_center_iff.mpr fun _ ↦ by ext <;> simp⟩

private def prodCenterSnd : Subring.center (R × S) :=
  ⟨(0, 1), Subring.mem_center_iff.mpr fun _ ↦ by ext <;> simp⟩

private theorem isIdempotentElem_prodCenterFst : IsIdempotentElem (prodCenterFst R S) :=
  Subtype.ext (by ext <;> simp [prodCenterFst])

private theorem isIdempotentElem_prodCenterSnd : IsIdempotentElem (prodCenterSnd R S) :=
  Subtype.ext (by ext <;> simp [prodCenterSnd])

private theorem prodCenterFst_add_prodCenterSnd : prodCenterFst R S + prodCenterSnd R S = 1 :=
  Subtype.ext (by ext <;> simp [prodCenterFst, prodCenterSnd])

private theorem fst_inl_apply (a : R) : RingHom.fst R S (AddMonoidHom.inl R S a) = a := rfl
private theorem snd_inr_apply (b : S) : RingHom.snd R S (AddMonoidHom.inr R S b) = b := rfl
private theorem coe_prodCenterFst : (prodCenterFst R S : R × S) = AddMonoidHom.inl R S 1 := rfl
private theorem coe_prodCenterSnd : (prodCenterSnd R S : R × S) = AddMonoidHom.inr R S 1 := rfl

/-- **Coordinate decomposition of a module over a product ring `R × S`.** Any `(R × S)`-module `P`
is canonically isomorphic to the product of its extensions of scalars along `RingHom.fst R S` and
`RingHom.snd R S` (viewed back as `(R × S)`-modules by restriction of scalars). -/
noncomputable def prodModuleLinearEquiv (P : ModuleCat.{v} (R × S)) :
    P ≃ₗ[R × S]
      ((ModuleCat.restrictScalars (RingHom.fst R S)).obj
        (ModuleCat.of R (BalancedExtension (RingHom.fst R S) P))) ×
      ((ModuleCat.restrictScalars (RingHom.snd R S)).obj
        (ModuleCat.of S (BalancedExtension (RingHom.snd R S) P))) :=
  ((isIdempotentElem_prodCenterFst R S).smulTopProdEquiv (S := R × S) (f := prodCenterSnd R S)
      (prodCenterFst_add_prodCenterSnd R S)).trans
    ((splitSummandEquiv (RingHom.fst R S) (AddMonoidHom.inl R S) (fst_inl_apply R S)
        (fun e a ↦ by rw [RingHom.coe_fst]; exact Prod.mul_inl e a)
        (fun a e ↦ by rw [RingHom.coe_fst]; exact Prod.inl_mul e a)
        (prodCenterFst R S) (coe_prodCenterFst R S)
        (isIdempotentElem_prodCenterFst R S) P).prodCongr
      (splitSummandEquiv (RingHom.snd R S) (AddMonoidHom.inr R S) (snd_inr_apply R S)
        (fun e b ↦ by rw [RingHom.coe_snd]; exact Prod.mul_inr e b)
        (fun b e ↦ by rw [RingHom.coe_snd]; exact Prod.inr_mul e b)
        (prodCenterSnd R S) (coe_prodCenterSnd R S) (isIdempotentElem_prodCenterSnd R S) P))

/-- The product-module decomposition sends `p` to the pair of unit tensors `(1 ⊗ p, 1 ⊗ p)` in
the two factor extensions. -/
@[simp] theorem prodModuleLinearEquiv_apply (P : ModuleCat.{v} (R × S)) (p : P) :
    prodModuleLinearEquiv R S P p =
      ((show (ModuleCat.restrictScalars (RingHom.fst R S)).obj
          (ModuleCat.of R (BalancedExtension (RingHom.fst R S) P)) from
          tmul (RingHom.fst R S) 1 p),
        (show (ModuleCat.restrictScalars (RingHom.snd R S)).obj
          (ModuleCat.of S (BalancedExtension (RingHom.snd R S) P)) from
          tmul (RingHom.snd R S) 1 p)) := by
  simp only [prodModuleLinearEquiv, LinearEquiv.trans_apply,
    IsIdempotentElem.smulTopProdEquiv_apply, LinearEquiv.prodCongr_apply,
    splitSummandEquiv_apply, TauCeti.coe_smulTopRetraction_apply]
  refine Prod.ext ?_ ?_ <;> dsimp only
  · have h1 : RingHom.fst R S (prodCenterFst R S : R × S) = 1 := rfl
    rw [Submonoid.smul_def, (splitInclude (RingHom.fst R S) P).map_smul,
      ModuleCat.restrictScalars.smul_def, h1, one_smul, splitInclude_apply]
  · have h2 : RingHom.snd R S (prodCenterSnd R S : R × S) = 1 := rfl
    rw [Submonoid.smul_def, (splitInclude (RingHom.snd R S) P).map_smul,
      ModuleCat.restrictScalars.smul_def, h2, one_smul, splitInclude_apply]

/-- The inverse of the product-module decomposition sends `(r ⊗ p₁, s ⊗ p₂)` to
`(r, 0) • p₁ + (0, s) • p₂` via the two coordinate inclusions. -/
@[simp] theorem prodModuleLinearEquiv_symm_tmul (P : ModuleCat.{v} (R × S)) (r : R) (p₁ : P)
    (s : S) (p₂ : P) :
    (prodModuleLinearEquiv R S P).symm
        ((show (ModuleCat.restrictScalars (RingHom.fst R S)).obj
            (ModuleCat.of R (BalancedExtension (RingHom.fst R S) P)) from
            tmul (RingHom.fst R S) r p₁),
          (show (ModuleCat.restrictScalars (RingHom.snd R S)).obj
            (ModuleCat.of S (BalancedExtension (RingHom.snd R S) P)) from
            tmul (RingHom.snd R S) s p₂)) =
      (r, (0 : S)) • p₁ + ((0 : R), s) • p₂ := by
  simp only [prodModuleLinearEquiv, LinearEquiv.trans_symm, LinearEquiv.prodCongr_symm,
    LinearEquiv.trans_apply, LinearEquiv.prodCongr_apply,
    IsIdempotentElem.smulTopProdEquiv_symm_apply]
  refine congrArg₂ (· + ·) ?_ ?_
  · exact (splitSummandEquiv_symm_apply (RingHom.fst R S) (AddMonoidHom.inl R S)
      (fst_inl_apply R S) _ _ (prodCenterFst R S) (coe_prodCenterFst R S)
      (isIdempotentElem_prodCenterFst R S) P _).trans
      (splitLift_tmul (RingHom.fst R S) (AddMonoidHom.inl R S) _ _ P r p₁)
  · exact (splitSummandEquiv_symm_apply (RingHom.snd R S) (AddMonoidHom.inr R S)
      (snd_inr_apply R S) _ _ (prodCenterSnd R S) (coe_prodCenterSnd R S)
      (isIdempotentElem_prodCenterSnd R S) P _).trans
      (splitLift_tmul (RingHom.snd R S) (AddMonoidHom.inr R S) _ _ P s p₂)

end Prod

end TauCeti.BalancedExtension

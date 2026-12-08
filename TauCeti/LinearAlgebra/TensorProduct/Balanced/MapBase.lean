/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.TensorProduct.Balanced.Basic

/-!
# Balanced tensors over a map of coefficient rings

Maps of the two factors compatible with a homomorphism of coefficient rings induce a
map of balanced tensors. Equivalences of the coefficient rings and factors induce an
equivalence. This supplies the degree-two map for changes of relative quadratic presentations.

Adapted from stage 10 of the unpublished `DGAInfinity-11.1-remaining-milestones`
formalisation, with the two tensor factors allowed to be different.
-/

public section

namespace TauCeti.BalancedTensorProduct

open MulOpposite

variable {k A B M N M' N' : Type*} [CommRing k] [Semiring A] [Semiring B]
  [AddCommGroup M] [Module k M] [Module Aᵐᵒᵖ M]
  [AddCommGroup N] [Module k N] [Module A N]
  [AddCommGroup M'] [Module k M'] [Module Bᵐᵒᵖ M']
  [AddCommGroup N'] [Module k N'] [Module B N']

section Map

variable (b : A →+* B) (f : M →ₗ[k] M') (g : N →ₗ[k] N')
  (hf : ∀ (a : A) m, f (op a • m) = op (b a) • f m)
  (hg : ∀ (a : A) n, g (a • n) = b a • g n)

/-- Tensor maps compatible with a change of coefficient ring. -/
def mapBase : BalancedTensorProduct k A M N →ₗ[k] BalancedTensorProduct k B M' N' :=
  lift (((mk k B).comp f).compl₂ g) (fun a m n ↦ by
    simp only [LinearMap.compl₂_apply, LinearMap.comp_apply, mk_apply, hf, hg]
    exact balance k B (b a) (f m) (g n))

/-- The induced map applies the factor maps to a pure balanced tensor. -/
@[simp]
theorem mapBase_tmul (m : M) (n : N) :
    mapBase b f g hf hg (tmul k A m n) = tmul k B (f m) (g n) := by
  simp [mapBase]

end Map

variable (b : A ≃+* B) (f : M ≃ₗ[k] M') (g : N ≃ₗ[k] N')
  (hf : ∀ (a : A) m, f (op a • m) = op (b a) • f m)
  (hg : ∀ (a : A) n, g (a • n) = b a • g n)

/-- Simultaneous equivalences of the coefficient ring and factors identify balanced tensors. -/
def congrBase : BalancedTensorProduct k A M N ≃ₗ[k] BalancedTensorProduct k B M' N' :=
  LinearEquiv.ofLinearMap (mapBase b.toRingHom f.toLinearMap g.toLinearMap hf hg)
    (mapBase b.symm.toRingHom f.symm.toLinearMap g.symm.toLinearMap
      (fun a m ↦ f.injective (by simp [hf]))
      (fun a n ↦ g.injective (by simp [hg])))
    (hom_ext fun _ _ ↦ by simp) (hom_ext fun _ _ ↦ by simp)

/-- The forward map of the equivalence is the induced balanced tensor map. -/
theorem congrBase_apply (z : BalancedTensorProduct k A M N) :
    congrBase b f g hf hg z = mapBase b.toRingHom f.toLinearMap g.toLinearMap hf hg z :=
  (rfl)

/-- The coefficient-ring comparison preserves the order of the two factors. -/
@[simp]
theorem congrBase_tmul (m : M) (n : N) :
    congrBase b f g hf hg (tmul k A m n) = tmul k B (f m) (g n) := by
  simp [congrBase]

/-- The inverse comparison applies the inverse factor maps. -/
@[simp]
theorem congrBase_symm_tmul (m : M') (n : N') :
    (congrBase b f g hf hg).symm (tmul k B m n) = tmul k A (f.symm m) (g.symm n) := by
  simp [congrBase]

section SameBase

variable {P Q : Type*} [AddCommGroup P] [Module k P] [Module Aᵐᵒᵖ P]
  [AddCommGroup Q] [Module k Q] [Module A Q]

/-- Fixing the coefficient ring recovers the existing tensor congruence on the factors. -/
theorem congrBase_refl (f : M ≃ₗ[k] P) (g : N ≃ₗ[k] Q)
    (hf : ∀ (a : A) m, f (op a • m) = op a • f m)
    (hg : ∀ (a : A) n, g (a • n) = a • g n) :
    congrBase (RingEquiv.refl A) f g hf hg = congr f g hf hg := by
  apply LinearEquiv.toLinearMap_injective
  exact hom_ext fun m n ↦ (congrBase_tmul (RingEquiv.refl A) f g hf hg m n).trans
    (congr_tmul f g hf hg m n).symm

end SameBase

end TauCeti.BalancedTensorProduct

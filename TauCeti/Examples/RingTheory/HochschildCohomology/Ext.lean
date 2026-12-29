/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.RingTheory.HochschildCohomology.Ext

/-!
# Examples: Hochschild cohomology as Ext over the enveloping algebra

* There is a `k`-linear isomorphism `HHⁿ(A, M) ≃ Extⁿ_{Aᵉ}(A, M)`, stated with the module structures
  of `TensorProduct.Algebra.module` and `instModuleTensorProductMop` and the linear structure of
  `ModuleCat.Algebra.instLinear`.
* The identity of `A` is the class in `Ext⁰` of the central element `1` of the bimodule `A`.
* For `A = k`, the cochains of degree one do not vanish, but a derivation `k → M` is zero, so `HH¹`
  and `Ext¹` vanish: `Extⁿ` is the cohomology of the cochains and not their term of degree `n`.
-/

public section

open CategoryTheory MulOpposite
open scoped TensorProduct ModuleCat.Algebra

namespace TauCeti.Examples.HochschildExt

universe u

attribute [local instance 10] TensorProduct.Algebra.module
attribute [local instance] Algebra.TensorProduct.isScalarTower_module instModuleTensorProductMop

section

variable (k A M : Type u) [CommRing k] [Ring A] [Algebra k A] [Module.Projective k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M] [IsScalarTower k A M]
  [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass A Aᵐᵒᵖ M]

example (n : ℕ) : Nonempty (hochschildBimoduleCohomology k A M n ≃ₗ[k]
    Abelian.Ext.{u} (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A) (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) M) n) :=
  ⟨hochschildBimoduleCohomologyExtEquiv k A M n⟩

example : hochschildBimoduleCohomologyExtEquiv.{u} k A A 0 (hochschildBimoduleCohomology.mk k A A 0
      ((hochschildBimoduleCocyclesZeroEquivHom k A A).symm LinearMap.id)) =
    Abelian.Ext.mk₀ (𝟙 (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) A)) := by
  rw [hochschildBimoduleCohomologyExtEquiv_zero_mk, LinearEquiv.apply_symm_apply,
    ModuleCat.ofHom_id]

end

section

variable (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsScalarTower k kᵐᵒᵖ M] [SMulCommClass k kᵐᵒᵖ M]

example [Nontrivial M] : Nontrivial ((Fin 1 → k) →ₘₗ[k] M) :=
  ((MultilinearMap.ofSubsingleton (RingHom.id k) k M (0 : Fin 1)).symm.trans
    (LinearMap.ringLmapEquivSelf k k M).toEquiv).nontrivial

example : Subsingleton (Abelian.Ext.{u}
    (ModuleCat.of (k ⊗[k] kᵐᵒᵖ) k) (ModuleCat.of (k ⊗[k] kᵐᵒᵖ) M) 1) := by
  refine (hochschildBimoduleCohomologyExtEquiv k k M 1).symm.toEquiv.subsingleton_congr.2
    ((subsingleton_iff_forall_eq 0).2 fun x ↦ ?_)
  obtain ⟨ψ, rfl⟩ := hochschildBimoduleCohomology.mk_surjective k k M 1 x
  -- A derivation vanishes at `1`, hence on `k`.
  have h₁ : ψ.val (fun _ ↦ 1) = 0 := by
    simpa using (mem_hochschildBimoduleCocycles_one_iff ψ.val).1 ψ.property 1 1
  obtain rfl : ψ = 0 := Subtype.ext <| MultilinearMap.ext_ring (by simpa using h₁)
  exact map_zero _

end

end TauCeti.Examples.HochschildExt

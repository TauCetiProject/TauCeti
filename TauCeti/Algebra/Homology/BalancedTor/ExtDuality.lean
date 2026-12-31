/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import TauCeti.Algebra.Homology.BalancedTor.Linear
public import TauCeti.Algebra.Homology.Ext.Basic
public import TauCeti.Algebra.Homology.Ext.Equivalence
public import TauCeti.CategoryTheory.Preadditive.ModCat.Tor.ExtDuality
public import TauCeti.LinearAlgebra.TensorProduct.Balanced.SingleObj

/-!
# Duality between `Tor` and `Ext` over a ring

Let `A` be an algebra over a commutative ring `R`, `M` a right and `N` a left `A`-module, and `E`
an injective `R`-module. Then
`Hom_R(Tor_n^A(M, N), E) ≃ₗ[R] Ext^n_{Aᵐᵒᵖ}(M, Hom_R(N, E))`, where `Hom_R(N, E)` is the right
`A`-module `(TauCeti.BalancedTensorProduct.homRight R A N).obj E` on which `A` acts by
precomposition (`TauCeti.balancedTorExtDualityLinearEquiv`, and
`TauCeti.nonempty_balancedTorExtDualityEquiv`).

The equivalence is not proved over the ring directly. Over the one-object category
`SingleObj Aᵐᵒᵖ`, `Tor` is the `R`-linear `ModCat.linearTor` (`TauCeti.balancedTorLinearIso`) and
the right module `Hom_R(N, E)` is the dual `ModCat.dual R E` of the module corresponding to `N`
(`TauCeti.BalancedTensorProduct.homRightSingleObjIso`). The equivalence is therefore the
componentwise `Tor`–`Ext` duality over a linear category, `ModCat.torExtDualityLinearEquiv`,
transported back along the `R`-linear equivalence `moduleCatMulOppositeEquivModCatOp A`.

## References

* H. Cartan and S. Eilenberg, *Homological Algebra*, Princeton Univ. Press (1956), Ch. VI, §5,
  Proposition 5.1, p. 120, the isomorphism
  `Ext^n_Λ(A, Hom_Γ(B, C)) ≅ Hom_Γ(Tor_n^Λ(A, B), C)` for a `Γ`-injective module `C`.
* J. Lambek, *A module is flat if and only if its character module is injective*, Canad. Math. Bull.
  7 (1964), 237–243, p. 241, for the case `R = ℤ` and `E = ℚ ⧸ ℤ`.
-/

public section

noncomputable section

open CategoryTheory Opposite Abelian

universe v u t

namespace TauCeti

variable {R : Type t} [CommRing R] {A : Type u} [Ring A] [Algebra R A] [Small.{v} A]

-- The `R`-linear structures on the categories of `A`-modules and of modules over `SingleObj Aᵐᵒᵖ`.
open scoped ModCat ModuleCat.Algebra

/-- **`Tor`–`Ext` duality over a ring.** For an injective `R`-module `E`, a right `A`-module `M`
and a left `A`-module `N`, the `R`-module `Hom_R(Tor_n^A(M, N), E)` is linearly equivalent to
`Ext^n_{Aᵐᵒᵖ}(M, Hom_R(N, E))`, where `Hom_R(N, E)` is a right `A`-module by precomposition. -/
def balancedTorExtDualityLinearEquiv (E : ModuleCat.{v} R) [Injective E]
    (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (n : ℕ) :
    (((BalancedTor R A n).obj M).obj N ⟶ E) ≃ₗ[R]
      Ext.{v} M ((BalancedTensorProduct.homRight R A N).obj E) n :=
  Linear.homCongr R (((balancedTorLinearIso R A n).app M).app N) (Iso.refl E) ≪≫ₗ
    ModCat.torExtDualityLinearEquiv R E n _ _ ≪≫ₗ
      extLinearEquivOfIso R (Iso.refl _) (BalancedTensorProduct.homRightSingleObjIso N E) n ≪≫ₗ
        (extLinearEquivOfEquivalence R (moduleCatMulOppositeEquivModCatOp.{v} A) M _ n).symm

/-- `balancedTorExtDualityLinearEquiv` precomposes with the comparison of `Tor` with
`ModCat.linearTor`, applies `ModCat.torExtDualityLinearEquiv`, changes the coefficients along
`homRightSingleObjIso`, and transports the result along `moduleCatMulOppositeEquivModCatOp A`. -/
theorem balancedTorExtDualityLinearEquiv_apply (E : ModuleCat.{v} R) [Injective E]
    (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (n : ℕ)
    (h : ((BalancedTor R A n).obj M).obj N ⟶ E) :
    balancedTorExtDualityLinearEquiv E M N n h =
      (extLinearEquivOfEquivalence R (moduleCatMulOppositeEquivModCatOp.{v} A) M _ n).symm
        (extLinearEquivOfIso R (Iso.refl _) (BalancedTensorProduct.homRightSingleObjIso N E) n
          (ModCat.torExtDualityLinearEquiv R E n _ _
            ((((balancedTorLinearIso R A n).app M).app N).inv ≫ h))) := by
  simp only [balancedTorExtDualityLinearEquiv, LinearEquiv.trans_apply, Linear.homCongr_apply,
    Iso.refl_hom, Category.comp_id]

/-- **`Tor`–`Ext` duality over a ring.** For an injective `R`-module `E`, a right `A`-module `M`
and a left `A`-module `N`, `Hom_R(Tor_n^A(M, N), E) ≃ₗ[R] Ext^n_{Aᵐᵒᵖ}(M, Hom_R(N, E))`. -/
theorem nonempty_balancedTorExtDualityEquiv (E : ModuleCat.{v} R) [Injective E]
    (M : ModuleCat.{v} Aᵐᵒᵖ) (N : ModuleCat.{v} A) (n : ℕ) :
    Nonempty ((((BalancedTor R A n).obj M).obj N ⟶ E) ≃ₗ[R]
      Ext.{v} M ((BalancedTensorProduct.homRight R A N).obj E) n) :=
  ⟨balancedTorExtDualityLinearEquiv E M N n⟩

end TauCeti

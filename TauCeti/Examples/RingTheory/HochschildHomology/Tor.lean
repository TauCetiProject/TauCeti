/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Matrix.Basis
public import Mathlib.RingTheory.Flat.Localization
public import TauCeti.RingTheory.HochschildHomology.Tor
import TauCeti.LinearAlgebra.Matrix.Trace.CyclicQuotient
import Mathlib.Algebra.Category.Grp.AB
import TauCeti.Algebra.Homology.BalancedTor.Colimits
import TauCeti.RingTheory.Flat.Balanced.Closure
import TauCeti.RingTheory.Flat.Balanced.Projective

/-!
# Checks for Hochschild homology as `Tor` over the enveloping algebra

* `Torₙ₊₁^{Aᵉ}(M, Aᵉ) = 0`.
* The functor `M ⊗_{Aᵉ} -` commutes with direct sums.
* For `A = k`, `HHₙ₊₁(k, M) = 0`, since `k` is free of rank one over `k ⊗[k] kᵐᵒᵖ`.
* `Tor₀^{Aᵉ}(M, Aᵉ) ≅ M`, and `Tor₀^{Aᵉ}(A, A) ≅ k` for `A = Mat₂(k)`, through the trace.
* The comparison with `Tor` applies to the flat `ℤ`-algebra `ℚ`.
* The formula `(a ⊗ op b) m = a m b` does not define a right action of `Aᵉ`: for `A = M = Mat₂(k)`,
  acting on `1` by `E₁₂ ⊗ 1` and then by `E₂₁ ⊗ 1` gives `E₂₂`, and acting by the product
  `(E₁₂ ⊗ 1)(E₂₁ ⊗ 1) = E₁₁ ⊗ 1` gives `E₁₁`.
-/

public section

open CategoryTheory Limits MulOpposite
open scoped TensorProduct

namespace TauCeti.Examples.HochschildTor

universe u

attribute [local instance 10] envelopingRightModule
attribute [local instance] isScalarTower_envelopingRightModule instModuleTensorProductMop

section Functor

variable (k : Type u) {A : Type u} [CommRing k] [Ring A] [Algebra k A]

/-- `Torₙ₊₁^{Aᵉ}(M, Aᵉ) = 0`. -/
example (M : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ) (n : ℕ) :
    IsZero (((BalancedTor k (A ⊗[k] Aᵐᵒᵖ) (n + 1)).obj M).obj
      (.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ))) :=
  have : Projective (ModuleCat.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ)) :=
    (IsProjective.iff_projective (R := A ⊗[k] Aᵐᵒᵖ) _).mp inferInstance
  isZero_balancedTor_succ_of_projective _ _ _ _ n

/-- `Tor₀^{Aᵉ}(M, Aᵉ) ≅ M`, as abelian groups with the action of `k` through `Aᵉ`. -/
noncomputable example (M : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ) :
    letI := BalancedTensorProduct.moduleRight k M
    ((BalancedTor k (A ⊗[k] Aᵐᵒᵖ) 0).obj M).obj (.of (A ⊗[k] Aᵐᵒᵖ) (A ⊗[k] Aᵐᵒᵖ)) ≅
      ModuleCat.of k M :=
  letI := BalancedTensorProduct.moduleRight k M
  haveI := BalancedTensorProduct.isScalarTower_moduleRight k M
  ((asIso (fromBalancedTorZero k (A ⊗[k] Aᵐᵒᵖ))).app M).app _ ≪≫
    BalancedTensorProduct.tensorObjIsoOfLinearEquiv k (.refl _ M) (.refl _ (A ⊗[k] Aᵐᵒᵖ)) ≪≫
    (BalancedTensorProduct.rid k (A ⊗[k] Aᵐᵒᵖ) M).toModuleIso

/-- `M ⊗_{Aᵉ} -` commutes with direct sums. -/
example (M : ModuleCat.{u} (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ) (ι : Type u) :
    PreservesColimitsOfShape (Discrete ι)
      ((BalancedTensorProduct.functor k (A ⊗[k] Aᵐᵒᵖ)).obj M) :=
  have : HasExactColimitsOfShape (Discrete ι) AddCommGrpCat.{u} :=
    have := AB4.of_AB5 AddCommGrpCat.{u}
    AB4OfSize.ofShape ι
  preservesColimitsOfShape_of_natIso
    ((asIso (fromBalancedTorZero k (A ⊗[k] Aᵐᵒᵖ))).app M)

end Functor

section BaseRing

variable (k M : Type u) [CommRing k] [AddCommGroup M] [Module k M] [Module kᵐᵒᵖ M]
  [IsScalarTower k kᵐᵒᵖ M] [SMulCommClass k kᵐᵒᵖ M]

/-- Over `k ⊗[k] kᵐᵒᵖ`, the module `k` is free of rank one. -/
theorem bijective_smul_one :
    Function.Bijective (LinearMap.toSpanSingleton (k ⊗[k] kᵐᵒᵖ) k 1) := by
  have h (e : k ⊗[k] kᵐᵒᵖ) : (e • (1 : k)) ⊗ₜ[k] (1 : kᵐᵒᵖ) = e := by
    induction e using TensorProduct.inductionOn with
    | tmul a b =>
      rw [TensorProduct.Algebra.smul_def, MulOpposite.smul_eq_mul_unop, one_mul, smul_eq_mul,
        mul_comm, ← smul_eq_mul, TensorProduct.smul_tmul]
      congr 1
      exact MulOpposite.unop_injective (by simp)
    | add e f he hf => rw [add_smul, TensorProduct.add_tmul, he, hf]
  refine ⟨fun e f hef ↦ ?_, fun a ↦ ⟨a ⊗ₜ 1, by simp [TensorProduct.Algebra.smul_def]⟩⟩
  rw [LinearMap.toSpanSingleton_apply, LinearMap.toSpanSingleton_apply] at hef
  rw [← h e, ← h f, hef]

/-- `HHₙ₊₁(k, M) = 0`. -/
example (n : ℕ) : IsZero (hochschildHomology k k M (n + 1)) :=
  have : Module.BalancedFlat (k ⊗[k] kᵐᵒᵖ) (ModuleCat.of (k ⊗[k] kᵐᵒᵖ) k) :=
    .of_linearEquiv (M := k ⊗[k] kᵐᵒᵖ) (LinearEquiv.ofBijective _ (bijective_smul_one k)).symm
  isZero_hochschildHomology_of_hasFlatDimensionLT (d := 1) (Nat.le_add_left 1 n)

end BaseRing

/-- The comparison with `Tor` for the flat `ℤ`-algebra `ℚ`. -/
noncomputable example (n : ℕ) :
    hochschildHomology ℤ ℚ ℚ n ≅
      ((BalancedTor ℤ (ℚ ⊗[ℤ] ℚᵐᵒᵖ) n).obj (.of (ℚ ⊗[ℤ] ℚᵐᵒᵖ)ᵐᵒᵖ ℚ)).obj
        (.of (ℚ ⊗[ℤ] ℚᵐᵒᵖ) ℚ) :=
  have : Module.Flat ℤ ℚ := IsLocalization.flat ℚ (nonZeroDivisors ℤ)
  hochschildHomologyIsoBalancedTor ℤ ℚ ℚ n

/-- For `A = Mat₂(k)`, `Tor₀^{Aᵉ}(A, A) ≅ A / [A, A] ≅ k`, the last isomorphism being the trace. -/
noncomputable example (k : Type u) [CommRing k] :
    let A := Matrix (Fin 2) (Fin 2) k
    ((BalancedTor k (A ⊗[k] Aᵐᵒᵖ) 0).obj (.of (A ⊗[k] Aᵐᵒᵖ)ᵐᵒᵖ A)).obj (.of (A ⊗[k] Aᵐᵒᵖ) A) ≅
      ModuleCat.of k k :=
  balancedTorZeroEnvelopingIso k (Matrix (Fin 2) (Fin 2) k) (Matrix (Fin 2) (Fin 2) k) ≪≫
    ((Submodule.quotEquivOfEq _ _ ((bimoduleCommutator_self k _).trans
      (commutatorSubmodule_matrix_eq_ker_trace k k (Fin 2)))).trans
        ((Matrix.traceLinearMap (Fin 2) k k).quotKerEquivOfSurjective fun c ↦
          ⟨.single 0 0 c, by simp⟩)).toModuleIso

/-- The left action `(a ⊗ op b) m = a m b` of the enveloping algebra of `Mat₂(k)` is not a right
action. -/
example (k : Type u) [CommRing k] [Nontrivial k] :
    let E (i j : Fin 2) : Matrix (Fin 2) (Fin 2) k := .single i j 1
    let e : Matrix (Fin 2) (Fin 2) k ⊗[k] (Matrix (Fin 2) (Fin 2) k)ᵐᵒᵖ := E 0 1 ⊗ₜ 1
    let f : Matrix (Fin 2) (Fin 2) k ⊗[k] (Matrix (Fin 2) (Fin 2) k)ᵐᵒᵖ := E 1 0 ⊗ₜ 1
    f • e • (1 : Matrix (Fin 2) (Fin 2) k) ≠ (e * f) • (1 : Matrix (Fin 2) (Fin 2) k) := by
  intro E e f h
  have h' := congrFun (congrFun h 0) 0
  simp [E, e, f, TensorProduct.Algebra.smul_def] at h'

end TauCeti.Examples.HochschildTor

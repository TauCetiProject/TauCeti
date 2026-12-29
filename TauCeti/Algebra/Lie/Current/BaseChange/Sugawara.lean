/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.Sugawara.CompletedDifferential
public import TauCeti.Algebra.Lie.Derivation.BaseChange

/-!
# Coefficient extension of the derivations of differentials on `PGL₂`-opers

Let `L` be a finite-dimensional Lie algebra over a field `K` with nondegenerate Killing form `κ`,
and let `Û` be the completed enveloping algebra at the critical level `2 a Φ = κ`. The functions on
`PGL₂`-opers map to the center of `Û`, by `ψ q_j = (6 / dim L) S_{-j-2}` for the Segal--Sugawara
modes `Sₙ`, and a continuous differential `ξ = ∑ⱼ f_j dq_j` gives the derivation
`D_ξ = ∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ t^{-j-1} d/dt` of `Û`
(`TauCeti.CurrentAlgebra.hasSum_completedLevelDividedDerivation_sugawaraOperLift`).

For a commutative `K`-algebra `S`, this file computes the extension of `D_ξ` to `S ⊗[K] Û` by the
same series, which converges in the completed enveloping algebra `Û_S` over `S`.

## Main results

* `hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift`, in the namespace
  `TauCeti.CurrentAlgebra`: the extension of `D_ξ` as a convergent series.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open LieAlgebra TauCeti.LaurentCoordinateAlgebra

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] (S : Type*) [CommRing S] [Algebra K S]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a
local notation "ψ" => sugawaraOperHom hΦ hΦs h
local notation "λ₀" => (6 / Module.finrank K L * a⁻¹ : K)
local notation "D[" p "]" => vectorFieldCompletedEnvelopingDerivation Φ hΦ hΦs a
  (HahnSeries.single (-Prod.snd p - 1) 1)
local notation "D₀" => completedLevelDividedDerivation (continuous_sugawaraOperHom hΦ hΦs h)
  (tendsto_sugawaraOperLift hΦ hΦs h)

/-- **The extension of `D_ξ` to `S ⊗[K] Û` as a convergent series**, in the completed enveloping
algebra over `S`. -/
theorem hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift
    (ξ : CompletedDifferential Unit K) (z : S ⊗[K] Û) :
    HasSum (fun p : Unit × ℤ ↦ E (1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û) *
        (derivationLieAlgebra.baseChange S (λ₀ • D[p]) : Module.End S (S ⊗[K] Û)) z))
      (E ((derivationLieAlgebra.baseChange S (D₀ ξ : derivationLieAlgebra K Û) :
        Module.End S (S ⊗[K] Û)) z)) := by
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simpa only [map_add, mul_add] using hz.add hw
  | tmul s x =>
    have := (hasSum_completedLevelDividedDerivation_sugawaraOperLift hΦ hΦs h ξ x).map
      ((E).toLinearMap.toAddMonoidHom.comp (TensorProduct.mk K S Û s).toAddMonoidHom)
      (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a s)
    simpa only [derivationLieAlgebra.baseChange_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      SetLike.val_smul, LinearMap.smul_apply, Function.comp_def, AddMonoidHom.comp_apply,
      LinearMap.toAddMonoidHom_coe, AlgHom.toLinearMap_apply, TensorProduct.mk_apply] using this

end TauCeti.CurrentAlgebra

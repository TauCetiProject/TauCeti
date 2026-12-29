/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.Current.BaseChange.Completion
public import TauCeti.Algebra.Lie.Current.Sugawara.CompletedDifferential
public import TauCeti.Algebra.Lie.Derivation.BaseChange
import TauCeti.Algebra.Central.TensorProduct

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
* `TauCeti.CurrentAlgebra.summable_completedEnvelopingBaseChangeHom_sugawaraOperHom_mul`: series
  with coefficients `1 ⊗ ψ (f_j)` converge in `Û_S`.

## References

* E. Frenkel, D. Gaitsgory, *Local geometric Langlands correspondence and affine Kac–Moody
  algebras*, [arXiv:math/0508382](https://arxiv.org/abs/math/0508382), §7.4.
-/

public section

noncomputable section

open scoped LaurentSeries TensorProduct
open Filter LieAlgebra TauCeti.LaurentCoordinateAlgebra Topology

-- The coefficientwise algebra structure matches the module used by the tensor product.
attribute [local instance 1100] HahnSeries.instAlgebra

namespace TauCeti.CurrentAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  [LieAlgebra.IsKilling K L] (S : Type*) [CommRing S] [Algebra K S]
  {Φ : LinearMap.BilinForm K L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : K}
  (h : (2 * a) • Φ = killingForm K L)

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ÛS" => CompletedEnveloping (Φ.baseChange S) (hΦ.baseChange S)
  (LinearMap.BilinForm.isSymm_baseChange S hΦs) (algebraMap K S a)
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

/-- **Convergence of series with central coefficients.** For finite-dimensional `S`, the series
`∑ⱼ (1 ⊗ ψ (f_j)) m_j` converge in the completed enveloping algebra over `S` if the `m_j`
tend to zero as `j → -∞`. -/
theorem summable_completedEnvelopingBaseChangeHom_sugawaraOperHom_mul [Module.Finite K S]
    {m : Unit × ℤ → ÛS}
    (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0)) (ξ : CompletedDifferential Unit K) :
    Summable fun p : Unit × ℤ ↦ E (1 ⊗ₜ (ψ (CompletedDifferential.coeff p ξ) : Û)) * m p := by
  let : Algebra K ÛS := Algebra.compHom ÛS (algebraMap K S)
  have : IsScalarTower K S ÛS := .of_algebraMap_eq fun _ ↦ rfl
  -- The coefficients `1 ⊗ ψ f` are central, since the comparison is surjective.
  let c : LaurentCoordinateAlgebra Unit K →ₐ[K] Subalgebra.center K ÛS :=
    (((E).restrictScalars K).comp (Algebra.TensorProduct.includeRight.comp
      ((Subalgebra.center K Û).val.comp ψ))).codRestrict _ fun f ↦
        Subalgebra.map_center_le_center (f := (E).restrictScalars K)
          (completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a)
          ⟨_, Algebra.TensorProduct.tmul_mem_center (one_mem _) (ψ f).property, rfl⟩
  have hc_apply (f : LaurentCoordinateAlgebra Unit K) : (c f : ÛS) = E (1 ⊗ₜ (ψ f : Û)) := by
    simp [c]
  have hc : Continuous c := by
    rw [continuous_induced_rng]
    simpa only [Function.comp_def, hc_apply] using
      (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a 1).comp
        (continuous_subtypeVal.comp (continuous_sugawaraOperHom hΦ hΦs h))
  simpa only [hc_apply] using (CompletedDifferential.hasSum_centerLift c hc hm ξ).summable

end TauCeti.CurrentAlgebra

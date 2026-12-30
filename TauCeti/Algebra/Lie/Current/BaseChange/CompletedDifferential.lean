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
# Continuous differentials and coefficient extension of the completed enveloping algebra

Let `Û` be the completed enveloping algebra of the residue central extension of the currents
`L((t))` over a commutative ring `R`, and let `S` be a commutative `R`-algebra. A continuous
differential `ξ = ∑ f_(i,j) dq_(i,j)` on the Laurent tuples and a continuous homomorphism `χ` from
their coordinate algebra to the center of `Û` give series `∑ (1 ⊗ χ (f_(i,j))) m_(i,j)` in the
completed enveloping algebra `Û_S` over `S`. For `S` finite over `R` this file shows that they
converge if the `m_(i,j)` tend to zero as `j → -∞`, uniformly in `i`.

The main case is the following. Let `L` be a finite-dimensional Lie algebra over a field `K` with
nondegenerate Killing form `κ`, and let `Û` be the completed enveloping algebra at the critical
level `2 a Φ = κ`. The functions on `PGL₂`-opers map to the center of `Û`, by
`ψ q_j = (6 / dim L) S_{-j-2}` for the Segal--Sugawara modes `Sₙ`, and a continuous differential
`ξ = ∑ⱼ f_j dq_j` gives the derivation
`D_ξ = ∑ⱼ ψ (f_j) (6 / dim L) a⁻¹ t^{-j-1} d/dt` of `Û`
(`TauCeti.CurrentAlgebra.hasSum_completedLevelDividedDerivation_sugawaraOperLift`).

For every commutative `K`-algebra `S`, the extension of `D_ξ` to `S ⊗[K] Û` is given by the same
series, which converges in `Û_S`.

## Main results

* `TauCeti.CurrentAlgebra.summable_completedEnvelopingBaseChangeHom_coeff_mul`: the convergence of
  the series with coefficients in the center of `Û`.
* `hasSum_baseChange_completedLevelDividedDerivation_sugawaraOperLift`, in the namespace
  `TauCeti.CurrentAlgebra`: the extension of `D_ξ` as a convergent series.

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

section Center

variable {R L : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] [LieRing L]
  [LieAlgebra R L] {Φ : LinearMap.BilinForm R L} {hΦ : Φ.lieInvariant L} {hΦs : Φ.IsSymm} {a : R}

local notation "Û" => CompletedEnveloping Φ hΦ hΦs a
local notation "ÛS" => CompletedEnveloping (Φ.baseChange S) (hΦ.baseChange S)
  (LinearMap.BilinForm.isSymm_baseChange S hΦs) (algebraMap R S a)
local notation "E" => completedEnvelopingBaseChangeHom S Φ hΦ hΦs a

/-- **Series with coefficients in the center of `Û`.** Let `χ` be a continuous homomorphism from the
coordinate algebra of Laurent tuples to the center of `Û`, and let `ξ = ∑ f_(i,j) dq_(i,j)` be a
continuous differential. For a finite `R`-module `S`, the series `∑ (1 ⊗ χ (f_(i,j))) m_(i,j)`
converges in the completed enveloping algebra over `S` if the `m_(i,j)` tend to zero as `j → -∞`,
uniformly in `i`. -/
theorem summable_completedEnvelopingBaseChangeHom_coeff_mul [Module.Finite R S] {ι : Type*}
    {χ : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R Û} (hχ : Continuous χ)
    {m : ι × ℤ → ÛS} (hm : Tendsto m (comap Prod.snd atBot) (𝓝 0))
    (ξ : CompletedDifferential ι R) :
    Summable fun p : ι × ℤ ↦ E (1 ⊗ₜ (χ (CompletedDifferential.coeff p ξ) : Û)) * m p := by
  let : Algebra R ÛS := Algebra.compHom _ (algebraMap R S)
  have : IsScalarTower R S ÛS := .of_algebraMap_eq fun _ ↦ rfl
  let g := (E).restrictScalars R
  -- The elements `1 ⊗ χ f` have central images, since the comparison is surjective.
  let c : LaurentCoordinateAlgebra ι R →ₐ[R] Subalgebra.center R ÛS :=
    (g.comp (Algebra.TensorProduct.includeRight.comp
      ((Subalgebra.center R _).val.comp χ))).codRestrict _ fun f ↦
        Subalgebra.map_center_le_center (f := g)
          (completedEnvelopingBaseChangeHom_surjective S Φ hΦ hΦs a)
          ⟨_, Algebra.TensorProduct.tmul_mem_center (one_mem _) (χ f).property, rfl⟩
  have hc_apply (f : LaurentCoordinateAlgebra ι R) :
      (c f : ÛS) = E (1 ⊗ₜ (χ f : Û)) := by
    simp [c, g]
  have hc : Continuous c := by
    rw [continuous_induced_rng]
    simpa only [Function.comp_def, hc_apply] using
      (continuous_completedEnvelopingBaseChangeHom_tmul S Φ hΦ hΦs a 1).comp
        (continuous_subtypeVal.comp hχ)
  simpa only [hc_apply] using (CompletedDifferential.hasSum_centerLift c hc hm ξ).summable

end Center

section Sugawara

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

end Sugawara

end TauCeti.CurrentAlgebra

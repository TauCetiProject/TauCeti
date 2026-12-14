/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.Convolution.IdempotentKernel.Basic
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# Products and transports of idempotent kernels

For a finite family of groups `G i` with σ-finite measures `μ i` and idempotent kernels `e i`
(`TauCeti.IsIdempotentKernel`), the product `x ↦ ∏ i, e i (x i)` is an idempotent kernel on
`∀ i, G i` for the product measure `Measure.pi μ`: every condition, the defining identity
included, is the product of the conditions at the factors, the identity by Fubini's theorem for
products of functions of one coordinate each (`MeasureTheory.integral_fintype_prod_eq_prod`).
An idempotent kernel is also carried along an isomorphism `φ : G ≃ₜ* H` of topological groups
with Borel σ-algebras, to `e ∘ φ` for the measure `μ.map φ.symm`.

Together they give the product over the infinite places of idempotent kernels on the archimedean
adelic unitary group, the idempotence half of ShortGRH, sub-roadmap
`AdelicUnitaryGroupsAndAlgebraicModularForms` §5.2 (a).

## Main results

* `TauCeti.IsIdempotentKernel.pi`: the product of idempotent kernels is an idempotent kernel for
  the product measure.
* `TauCeti.IsIdempotentKernel.comp_continuousMulEquiv`: an idempotent kernel transported along an
  isomorphism of topological groups.

## Provenance

The product step is the proof of `New.isIdempotentKernel_typeKernel` in
`grh/src/Lib/Adelic/AutomorphicForms/RealConvolution.lean` of grh-lean
(https://github.com/lsernau/grh-lean at `72fead1`, Apache 2.0, Copyright 2026 Anthropic, PBC),
there for the discrete series kernels on the product of the complex unitary groups; here it is
stated for arbitrary factors.
-/

public section

noncomputable section

open MeasureTheory
open scoped ComplexConjugate

namespace TauCeti.IsIdempotentKernel

/-- **The product of idempotent kernels is an idempotent kernel**: for idempotent kernels `e i`
on finitely many groups `G i` with σ-finite measures `μ i`, the product `x ↦ ∏ i, e i (x i)` is
an idempotent kernel on `∀ i, G i` for the product measure `Measure.pi μ`. -/
theorem pi {ι : Type*} [Fintype ι] {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] [∀ i, MeasurableSpace (G i)] {μ : ∀ i, Measure (G i)}
    [∀ i, SigmaFinite (μ i)] {e : ∀ i, G i → ℂ} (he : ∀ i, IsIdempotentKernel (e i) (μ i)) :
    IsIdempotentKernel (fun x ↦ ∏ i, e i (x i)) (Measure.pi μ) where
  continuous := continuous_finsetProd _ fun i _ ↦ (he i).continuous.comp (continuous_apply i)
  integrable := .fintype_prod_dep fun i ↦ (he i).integrable
  apply_inv g := by simp [(he _).apply_inv, map_prod]
  apply_one_ne_zero := Finset.prod_ne_zero_iff.2 fun i _ ↦ (he i).apply_one_ne_zero
  integral_mul_mul_inv_mul x y := by
    simp only [Pi.mul_apply, Pi.inv_apply, ← Finset.prod_mul_distrib, Pi.one_apply,
      integral_fintype_prod_eq_prod (fun i z ↦ e i z * e i ((z * x i)⁻¹ * y i)),
      (he _).integral_mul_mul_inv_mul, ← Finset.prod_div_distrib]

/-- **An idempotent kernel transported along an isomorphism of topological groups**: for an
idempotent kernel `e` on `H` for `μ` and `φ : G ≃ₜ* H` between groups with Borel σ-algebras,
`e ∘ φ` is an idempotent kernel on `G` for the measure `μ.map φ.symm`. -/
theorem comp_continuousMulEquiv {G H : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
    {e : H → ℂ} {μ : Measure H} (he : IsIdempotentKernel e μ) (φ : G ≃ₜ* H) :
    IsIdempotentKernel (fun g ↦ e (φ g)) (μ.map φ.symm) where
  continuous := he.continuous.comp φ.continuous
  integrable := (integrable_map_equiv φ.symm.toHomeomorph.toMeasurableEquiv _).2 <| by
    simpa [Function.comp_def] using he.integrable
  apply_inv g := by simp [he.apply_inv]
  apply_one_ne_zero := by simpa using he.apply_one_ne_zero
  integral_mul_mul_inv_mul x y := by
    have hψ : ⇑φ.symm.toHomeomorph.toMeasurableEquiv = ⇑φ.symm := rfl
    rw [← hψ, integral_map_equiv]
    simpa using he.integral_mul_mul_inv_mul (φ x) (φ y)

end TauCeti.IsIdempotentKernel

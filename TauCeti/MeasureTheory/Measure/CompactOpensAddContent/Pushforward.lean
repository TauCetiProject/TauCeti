/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Measure.CompactOpensAddContent.Dual
public import TauCeti.Topology.LocallyConstant.CompactSupport.Comap
import Mathlib.Algebra.BigOperators.Pi

/-!
# Pushforward of distributions along proper maps

Let `f : X → Y` be a cocompact map into a Hausdorff space, a continuous map along which preimages
of compact sets are compact; between locally compact Hausdorff spaces, such as locally profinite
sets, these are the proper continuous maps. A finitely additive function `μ` on the compact open
subsets of `X` pushes forward to the finitely additive function `K ↦ μ(f⁻¹(K))` on those of `Y`
(`TauCeti.CompactOpensAddContent.pushforward`). This is covariantly functorial in `f`, additive and
homogeneous in `μ`, and sends the Dirac function `δ_x` to `δ_{f(x)}`.

Integration against the pushforward is the **change of variables formula**
`∫ g d(f_* μ) = ∫ (g ∘ f) dμ` for test functions `g` on `Y`
(`TauCeti.CompactOpensAddContent.integral_pushforward`). Hence, under the identification of finitely
additive functions with distributions (`TauCeti.CompactOpensAddContent.equivDual`), pushforward is
the transpose `L ↦ (g ↦ L(g ∘ f))` of the pullback of test functions
(`TauCeti.CompactOpensAddContent.equivDual_pushforward`): it is the map
`Dist(X, R) → Dist(Y, R)` induced by a proper map of locally profinite sets.

The `map` of `TauCeti.CompactOpensAddContent` changes the coefficients; the pushforward here moves
the underlying space.

## Main definitions

* `TauCeti.CompactOpensAddContent.pushforward f μ`: the pushforward `K ↦ μ(f⁻¹(K))` of `μ` along a
  cocompact map `f`.
* `TauCeti.CompactOpensAddContent.pushforwardₗ R f`: the pushforward as an `R`-linear map.

## Main results

* `TauCeti.CompactOpensAddContent.pushforward_id`,
  `TauCeti.CompactOpensAddContent.pushforward_comp`: functoriality.
* `TauCeti.CompactOpensAddContent.pushforward_dirac`: `f_* δ_x = δ_{f(x)}`.
* `TauCeti.CompactOpensAddContent.integral_pushforward`: the change of variables formula.
* `TauCeti.CompactOpensAddContent.equivDual_pushforward`: on distributions, pushforward is the dual
  of the pullback of test functions.

## References

* D. Hansen, T. Kaletha and J. Weinstein, *On the Kottwitz conjecture for local shtuka spaces*,
  Forum Math. Pi 10 (2022), Example 4.2.1, p. 25.
-/

public section

open TopologicalSpace LocallyConstant

namespace TauCeti.CompactOpensAddContent

variable {A X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
  [T2Space Y]

section AddCommMonoid

variable [AddCommMonoid A]

/-- The **pushforward** `f_* μ : K ↦ μ(f⁻¹(K))` of a finitely additive function on compact open
sets along a cocompact map `f`, for instance a proper continuous map, into a Hausdorff space. -/
def pushforward (f : CocompactMap X Y) (μ : CompactOpensAddContent A X) :
    CompactOpensAddContent A Y where
  toFun K := μ (CompactOpens.comap f K)
  map_bot' := by simp
  map_sup' K L h := by
    rw [CompactOpens.comap_sup]
    exact μ.apply_sup (by simpa using h.preimage f)

@[simp]
theorem pushforward_apply (f : CocompactMap X Y) (μ : CompactOpensAddContent A X)
    (K : CompactOpens Y) : pushforward f μ K = μ (CompactOpens.comap f K) :=
  (rfl)

@[simp]
theorem pushforward_id [T2Space X] (μ : CompactOpensAddContent A X) :
    pushforward (CocompactMap.id X) μ = μ :=
  ext fun K ↦ by simp

theorem pushforward_comp [T2Space Z] (g : CocompactMap Y Z) (f : CocompactMap X Y)
    (μ : CompactOpensAddContent A X) :
    pushforward (g.comp f) μ = pushforward g (pushforward f μ) :=
  ext fun K ↦ by simp [CompactOpens.comap_comp]

@[simp]
theorem pushforward_zero (f : CocompactMap X Y) :
    pushforward f (0 : CompactOpensAddContent A X) = 0 :=
  ext fun _ ↦ rfl

@[simp]
theorem pushforward_add (f : CocompactMap X Y) (μ ν : CompactOpensAddContent A X) :
    pushforward f (μ + ν) = pushforward f μ + pushforward f ν :=
  ext fun _ ↦ rfl

@[simp]
theorem pushforward_smul {R : Type*} [DistribSMul R A] (f : CocompactMap X Y) (c : R)
    (μ : CompactOpensAddContent A X) : pushforward f (c • μ) = c • pushforward f μ :=
  ext fun _ ↦ by simp

variable (R : Type*) [Semiring R] [Module R A] in
/-- The pushforward along a cocompact map `f`, as an `R`-linear map. -/
def pushforwardₗ (f : CocompactMap X Y) :
    CompactOpensAddContent A X →ₗ[R] CompactOpensAddContent A Y where
  toFun := pushforward f
  map_add' := pushforward_add f
  map_smul' := pushforward_smul f

@[simp]
theorem pushforwardₗ_apply (R : Type*) [Semiring R] [Module R A] (f : CocompactMap X Y)
    (μ : CompactOpensAddContent A X) : pushforwardₗ R f μ = pushforward f μ :=
  (rfl)

end AddCommMonoid

/-- The pushforward of the Dirac function `δ_x` is the Dirac function `δ_{f(x)}`. -/
@[simp]
theorem pushforward_dirac [AddCommMonoidWithOne A] (f : CocompactMap X Y) (x : X) :
    pushforward f (dirac A x) = dirac A (f x) := by
  ext K
  by_cases hx : f x ∈ K
  · simp [hx, CompactOpens.mem_comap.2 hx]
  · simp [hx, mt CompactOpens.mem_comap.1 hx]

section CommSemiring

variable [CommSemiring A] {M : Type*} [AddCommMonoid M] [Module A M]

/-- **Change of variables.** Integrating a test function `g` on `Y` against the pushforward `f_* μ`
is integrating the pullback `g ∘ f` against `μ`: `∫ g d(f_* μ) = ∫ (g ∘ f) dμ`. -/
theorem integral_pushforward (f : CocompactMap X Y) (μ : CompactOpensAddContent A X)
    (g : compactlySupported A Y M) :
    (pushforward f μ).integral g = μ.integral (compactlySupported.comapₗ A M f g) := by
  -- Expand `g` by its nonzero fibres `K p`; then `g ∘ f` is expanded by their preimages.
  obtain ⟨s, K, -, hfib, hd, hsum⟩ :=
    exists_pairwiseDisjoint_sum_indicator (mem_compactlySupported.1 g.property)
  have hv (p : M) (hp : p ∈ s) (y : Y) (hy : y ∈ K p) : (g : LocallyConstant Y M) y = p := by
    rwa [← SetLike.mem_coe, hfib p hp] at hy
  have hcov (y : Y) (hy : (g : LocallyConstant Y M) y ≠ 0) : ∃ p ∈ s, y ∈ K p := by
    by_contra! h
    refine hy ?_
    rw [hsum, Finset.sum_apply]
    exact Finset.sum_eq_zero fun p hp ↦ Set.indicator_of_notMem (h p hp) _
  rw [integral_eq_sum _ g hd hv hcov, integral_eq_sum μ _ (s := s)
    (K := fun p ↦ CompactOpens.comap f (K p)) (v := fun p ↦ p)
    (fun p hp q hq hpq ↦ by simpa [Function.onFun] using (hd hp hq hpq).preimage f)
    (fun p hp x hx ↦ by
      rw [compactlySupported.comapₗ_apply]
      exact hv p hp (f x) (CompactOpens.mem_comap.1 hx))
    fun x hx ↦ (hcov (f x) (by rwa [compactlySupported.comapₗ_apply] at hx)).imp
      fun p hp ↦ ⟨hp.1, CompactOpens.mem_comap.2 hp.2⟩]
  simp only [pushforward_apply]

/-- **Pushforward of distributions.** Under the identification of finitely additive functions with
distributions, the pushforward along a cocompact map `f` is the transpose `L ↦ (g ↦ L(g ∘ f))` of
the pullback of test functions along `f`. -/
theorem equivDual_pushforward [T2Space X] (f : CocompactMap X Y) (μ : CompactOpensAddContent A X) :
    equivDual A Y (pushforward f μ) =
      (compactlySupported.comapₗ A A f).dualMap (equivDual A X μ) :=
  LinearMap.ext fun g ↦ by
    rw [equivDual_apply, LinearMap.dualMap_apply, equivDual_apply, integral_pushforward]

end CommSemiring

end TauCeti.CompactOpensAddContent

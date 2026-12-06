/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.SmoothMap
public import TauCeti.Analysis.Distribution.WaveFrontSet.NormalTopology.TensorProduct
public import TauCeti.Analysis.Distribution.WaveFrontSet.Product.Cone
public import TauCeti.Analysis.Distribution.WaveFrontSet.Pullback.Product
import TauCeti.Topology.Sets.Opens.Prod

/-!
# Continuity of the product of distributions in the normal topology

Let `Γ₁` and `Γ₂` be cones of nonzero covectors over an open set `Ω` of a finite-dimensional real
inner product space `E`, closed in `Ω × (E \ {0})`, such that no covector `(x, ξ)` of `Γ₁` is
opposite to a covector `(x, -ξ)` of `Γ₂` at a point `x ∈ Ω`. Then any `u ∈ 𝓓'_{Γ₁}(Ω)` and
`v ∈ 𝓓'_{Γ₂}(Ω)` satisfy Hörmander's condition for the product (Hörmander I, Theorem 8.2.10), so
their product `u v` (`Distribution.product`) is defined, and its wave front set lies in the fixed
cone

`Γ₁ + Γ₂ = {(x, ξ + η) ≠ (x, 0) | ξ = 0 or (x, ξ) ∈ Γ₁, η = 0 or (x, η) ∈ Γ₂}`
(`TauCeti.productCone`)

(`Distribution.waveFrontSet_product_subset_productCone`). This file proves that the product is
separately continuous for the normal topologies of Hörmander's spaces: for fixed `v`, and for
fixed `u`,

`· v : 𝓓'_{Γ₁}(Ω) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(Ω)` (`TauCeti.WaveFrontSpace.productRightCLM`),
`u · : 𝓓'_{Γ₂}(Ω) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(Ω)` (`TauCeti.WaveFrontSpace.productLeftCLM`).

The cone `Γ₁ + Γ₂` and its properties are in
`TauCeti.Analysis.Distribution.WaveFrontSet.Product.Cone`. It is again closed in `Ω × (E \ {0})`
(`TauCeti.isOpen_diff_productCone`), so the target spaces are of the same kind as the sources, and
products of several factors compose.

The product is moreover **hypocontinuous**: the maps `u ↦ (v ↦ u v)`
(`TauCeti.WaveFrontSpace.continuous_productLeftCLM`) and `v ↦ (u ↦ u v)`
(`TauCeti.WaveFrontSpace.continuous_productRightCLM`) are continuous into the spaces of
continuous linear maps with the topology of uniform convergence on bounded sets, so as one factor
tends to `0` the product tends to `0` uniformly for the other factor in a bounded set. This follows
from the hypocontinuity of the tensor product
(`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`) by composing with the fixed continuous
pullback along the diagonal.

## The argument

The product is the pullback of the tensor product along the diagonal `Δ x = (x, x)`
(`Distribution.pullback_diagonal_transportCLM_tensorProduct_eq_product`), so `· v` is the
composition of two maps already known to be continuous in the normal topology, with fixed cones in
between:

* `· ⊗ v : 𝓓'_{Γ₁}(Ω) →L[ℂ] 𝓓'_{Γ₁ ⊠ Γ₂}(Ω × Ω)` (`TauCeti.WaveFrontSpace.tensorProductRightCLM`);
* `Δ^* : 𝓓'_{Γ₁ ⊠ Γ₂}(Ω × Ω) →L[ℂ] 𝓓'_{Δ^* (Γ₁ ⊠ Γ₂)}(Ω)` (`TauCeti.WaveFrontSpace.pullbackCLM`).

The transpose of the derivative of `Δ` is `(ξ, η) ↦ ξ + η`, so a covector of `Γ₁ ⊠ Γ₂` over the
diagonal is in the normal set of `Δ` only if it is `(ξ, -ξ)` with `(x, ξ) ∈ Γ₁` and
`(x, -ξ) ∈ Γ₂`, which the hypothesis excludes
(`TauCeti.adjoint_fderiv_diagonal_apply_ne_zero_of_mem_tensorCone`); and
`Δ^* (Γ₁ ⊠ Γ₂) ⊆ Γ₁ + Γ₂`. Continuity in the second factor follows by commutativity of the product
(`Distribution.product_comm`).

## Main declarations

* `TauCeti.WaveFrontSpace.noOppositeCovectorsOn_toDistribution`: elements of `𝓓'_{Γ₁}(Ω)` and
  `𝓓'_{Γ₂}(Ω)` satisfy Hörmander's condition for the product.
* `TauCeti.WaveFrontSpace.productRightCLM`, `TauCeti.WaveFrontSpace.productLeftCLM`: the product
  as a continuous linear map in each factor, with `toDistribution_productRightCLM`,
  `toDistribution_productLeftCLM` and `productLeftCLM_apply`.
* `TauCeti.WaveFrontSpace.continuous_productRightCLM`,
  `TauCeti.WaveFrontSpace.continuous_productLeftCLM`: hypocontinuity of the product.

## References

* L. Hörmander, *The Analysis of Linear Partial Differential Operators I*, second edition,
  Springer, 1990, Theorem 8.2.10 (the product of distributions and its wave front set).
* C. Brouder, N. V. Dang, F. Hélein, *Continuity of the fundamental operations on distributions
  having a specified wave front set (with a counterexample by Semyon Alesker)*, Studia Math. 232
  (2016), arXiv:1409.7662v2, §6, Theorem 6.3 (the product as the pullback of the tensor product
  by the diagonal, and its hypocontinuity in the normal topology).
-/

public section

noncomputable section

open Set TopologicalSpace WithLp
open scoped Distributions ContDiff

/-! ### The product as a continuous linear map -/

namespace TauCeti

namespace WaveFrontSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {Ω : Opens E}
  {Γ₁ Γ₂ : Set (E × E)}

private theorem isOpen_diff_tensorCone_prodL2Opens (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂)) :
    IsOpen (((prodL2Opens Ω : Set (WithLp 2 (E × E))) ×ˢ {0}ᶜ) \ tensorCone Γ₁ Γ₂) :=
  isOpen_diff_tensorCone (prodL2Opens Ω).isOpen (fun _ hp ↦ by simpa [prodL2Opens] using hp)
    hΓ₁ hΓ₂

variable [FiniteDimensional ℝ E]

/-- Pulling `Γ₁ ⊠ Γ₂` back along the diagonal gives covectors of `productCone Γ₁ Γ₂`. -/
private theorem covectorPullback_diagonal_tensorCone_subset
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    covectorPullback (fun x : E ↦ toLp 2 (x, x)) Ω (tensorCone Γ₁ Γ₂) ⊆
      productCone Γ₁ Γ₂ := by
  rintro ⟨x, ζ⟩ hxζ
  obtain ⟨hx, η, hη, hηζ⟩ := mem_covectorPullback.1 hxζ
  have hne := adjoint_fderiv_diagonal_apply_ne_zero_of_mem_tensorCone (hopp x hx) hη
  rw [hηζ] at hne
  rw [adjoint_fderiv_toLp_diag_apply] at hηζ
  obtain ⟨-, h₁, h₂⟩ := mem_tensorCone.1 hη
  simp only [toLp_fst, toLp_snd] at h₁ h₂
  exact mem_productCone.2 ⟨hne, η.fst, η.snd, h₁, h₂, hηζ⟩

/-- Cones without opposite covectors over `Ω` give distributions satisfying Hörmander's condition
for the product at every point. -/
theorem noOppositeCovectorsOn_toDistribution
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁)
    (v : WaveFrontSpace Ω Γ₂) (x : E) :
    Distribution.NoOppositeCovectorsOn u.toDistribution v.toDistribution {x} :=
  Distribution.noOppositeCovectorsOn_singleton_iff.2 fun ξ hu hv ↦
    hopp x (Distribution.mem_waveFrontSet_iff.1 hu).1 ξ (u.waveFrontSet_toDistribution_subset hu)
      (v.waveFrontSet_toDistribution_subset hv)

variable [MeasurableSpace E] [BorelSpace E]

/-- **Continuity of the product in the normal topology.** Let `Γ₁` and `Γ₂` be cones of nonzero
covectors over `Ω`, closed in `Ω × (E \ {0})`, with no covector of `Γ₁` opposite to a covector of
`Γ₂` at a point of `Ω`. For a fixed `v ∈ 𝓓'_{Γ₂}(Ω)`, the product `u ↦ u v`
(`Distribution.product`) is a continuous linear map from `𝓓'_{Γ₁}(Ω)` to
`𝓓'_{Γ₁ + Γ₂}(Ω)`, where `Γ₁ + Γ₂` (`TauCeti.productCone`) consists of the nonzero covectors
`(x, ξ + η)` with `ξ` either `0` or a frequency of `Γ₁` at `x`, and `η` either `0` or a frequency
of `Γ₂` at `x`. -/
def productRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (v : WaveFrontSpace Ω Γ₂) :
    WaveFrontSpace Ω Γ₁ →L[ℂ] WaveFrontSpace Ω (productCone Γ₁ Γ₂) :=
  inclusionCLM (covectorPullback_diagonal_tensorCone_subset hopp) ∘L
    pullbackCLM (fun x : E ↦ toLp 2 (x, x)) (contDiff_toLp_diag ℝ E).contDiffOn
      (mapsTo_diagonal_prodL2Opens Ω) (isOpen_diff_tensorCone_prodL2Opens hΓ₁ hΓ₂)
      (fun _ hp _ ht ↦ smul_mem_tensorCone hcone₁ hcone₂ hp ht)
      (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
      (fun x hx _ hη ↦ adjoint_fderiv_diagonal_apply_ne_zero_of_mem_tensorCone (hopp x hx) hη) ∘L
    tensorProductRightCLM (Opens.coe_prod Ω Ω) (mapsTo_prodL2Opens Ω) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂
      hΓ₂0 v

@[simp]
theorem toDistribution_productRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (v : WaveFrontSpace Ω Γ₂)
    (u : WaveFrontSpace Ω Γ₁) :
    (productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u).toDistribution =
      u.toDistribution.product v.toDistribution
        (noOppositeCovectorsOn_toDistribution hopp u v) := by
  simp only [productRightCLM, ContinuousLinearMap.comp_apply, toDistribution_inclusionCLM,
    toDistribution_pullbackCLM, toDistribution_tensorProductRightCLM]
  exact Distribution.pullback_diagonal_transportCLM_tensorProduct_eq_product (Opens.coe_prod Ω Ω)
    (mapsTo_prodL2Opens Ω) _ (mapsTo_diagonal_prodL2Opens Ω)

/-- **Continuity of the product in the second factor.** Under the hypotheses of
`TauCeti.WaveFrontSpace.productRightCLM`, for a fixed `u ∈ 𝓓'_{Γ₁}(Ω)` the product `v ↦ u v`
(`Distribution.product`) is a continuous linear map from `𝓓'_{Γ₂}(Ω)` to
`𝓓'_{Γ₁ + Γ₂}(Ω)`. Since the product is commutative, it is `productRightCLM` with the roles of
`Γ₁` and `Γ₂` exchanged. -/
def productLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁) :
    WaveFrontSpace Ω Γ₂ →L[ℂ] WaveFrontSpace Ω (productCone Γ₁ Γ₂) :=
  inclusionCLM productCone_comm.subset ∘L
    productRightCLM hΓ₂ hcone₂ hΓ₂0 hΓ₁ hcone₁ hΓ₁0
      (fun x hx ξ h₂ h₁ ↦ hopp x hx (-ξ) h₁ (by rwa [neg_neg])) u

@[simp]
theorem toDistribution_productLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁)
    (v : WaveFrontSpace Ω Γ₂) :
    (productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v).toDistribution =
      u.toDistribution.product v.toDistribution
        (noOppositeCovectorsOn_toDistribution hopp u v) := by
  simp only [productLeftCLM, ContinuousLinearMap.comp_apply, toDistribution_inclusionCLM,
    toDistribution_productRightCLM]
  exact Distribution.product_comm _

/-- The two partial maps of the product agree: `productLeftCLM u v = productRightCLM v u`, both
being the product `u v`. -/
theorem productLeftCLM_apply (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) (u : WaveFrontSpace Ω Γ₁)
    (v : WaveFrontSpace Ω Γ₂) :
    productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp u v =
      productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp v u :=
  ext (by simp)

/-! ### Hypocontinuity -/

/-- The factorisation of `TauCeti.WaveFrontSpace.productRightCLM` through the tensor product:
`v ↦ (u ↦ u v)` is `v ↦ (u ↦ u ⊗ v)` followed by the fixed pullback along the diagonal. -/
private theorem productRightCLM_eq_postcomp (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp =
      ContinuousLinearMap.postcomp (WaveFrontSpace Ω Γ₁)
        (inclusionCLM (covectorPullback_diagonal_tensorCone_subset hopp) ∘L
          pullbackCLM (fun x : E ↦ toLp 2 (x, x)) (contDiff_toLp_diag ℝ E).contDiffOn
            (mapsTo_diagonal_prodL2Opens Ω) (isOpen_diff_tensorCone_prodL2Opens hΓ₁ hΓ₂)
            (fun _ hp _ ht ↦ smul_mem_tensorCone hcone₁ hcone₂ hp ht)
            (fun _ hp ↦ ne_zero_of_mem_tensorCone hp)
            (fun x hx _ hη ↦
              adjoint_fderiv_diagonal_apply_ne_zero_of_mem_tensorCone (hopp x hx) hη)) ∘
        tensorProductRightCLM (Opens.coe_prod Ω Ω) (mapsTo_prodL2Opens Ω) hΓ₁ hcone₁ hΓ₁0 hΓ₂
          hcone₂ hΓ₂0 := by
  ext v u : 2
  simp [productRightCLM]

/-- The factorisation of `TauCeti.WaveFrontSpace.productLeftCLM` through
`TauCeti.WaveFrontSpace.productRightCLM` with the roles of `Γ₁` and `Γ₂` exchanged. -/
private theorem productLeftCLM_eq_postcomp (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp =
      ContinuousLinearMap.postcomp (WaveFrontSpace Ω Γ₂) (inclusionCLM productCone_comm.subset) ∘
        productRightCLM hΓ₂ hcone₂ hΓ₂0 hΓ₁ hcone₁ hΓ₁0
          (fun x hx ξ h₂ h₁ ↦ hopp x hx (-ξ) h₁ (by rwa [neg_neg])) := by
  ext u v : 2
  simp [productLeftCLM]

/-- **Hypocontinuity of the product in the normal topology, second factor.** Under the hypotheses
of `TauCeti.WaveFrontSpace.productRightCLM`, the map `v ↦ (u ↦ u v)`
(`TauCeti.WaveFrontSpace.productRightCLM`) is continuous from `𝓓'_{Γ₂}(Ω)` to the continuous
linear maps `𝓓'_{Γ₁}(Ω) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(Ω)` with the topology of uniform convergence on
bounded sets: as `v` tends to `0`, `u v` tends to `0` uniformly for `u` in a bounded set of
`𝓓'_{Γ₁}(Ω)`. It is the pullback along the diagonal of the hypocontinuous tensor product
(`TauCeti.WaveFrontSpace.continuous_tensorProductRightCLM`). -/
theorem continuous_productRightCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    Continuous (productRightCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) := by
  rw [productRightCLM_eq_postcomp]
  exact (ContinuousLinearMap.postcomp _ _).continuous.comp (continuous_tensorProductRightCLM
    (Opens.coe_prod Ω Ω) (mapsTo_prodL2Opens Ω) hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0)

/-- **Hypocontinuity of the product in the normal topology, first factor.** Under the hypotheses
of `TauCeti.WaveFrontSpace.productRightCLM`, the map `u ↦ (v ↦ u v)`
(`TauCeti.WaveFrontSpace.productLeftCLM`) is continuous from `𝓓'_{Γ₁}(Ω)` to the continuous
linear maps `𝓓'_{Γ₂}(Ω) →L[ℂ] 𝓓'_{Γ₁ + Γ₂}(Ω)` with the topology of uniform convergence on
bounded sets: as `u` tends to `0`, `u v` tends to `0` uniformly for `v` in a bounded set of
`𝓓'_{Γ₂}(Ω)`. Together with `TauCeti.WaveFrontSpace.continuous_productRightCLM`, the product is
hypocontinuous (Brouder, Dang and Hélein, Theorem 6.3). -/
theorem continuous_productLeftCLM (hΓ₁ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₁))
    (hcone₁ : ∀ p ∈ Γ₁, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₁) (hΓ₁0 : ∀ p ∈ Γ₁, p.2 ≠ 0)
    (hΓ₂ : IsOpen (((Ω : Set E) ×ˢ {0}ᶜ) \ Γ₂))
    (hcone₂ : ∀ p ∈ Γ₂, ∀ t : ℝ, 0 < t → (p.1, t • p.2) ∈ Γ₂) (hΓ₂0 : ∀ p ∈ Γ₂, p.2 ≠ 0)
    (hopp : ∀ x ∈ Ω, ∀ ξ, (x, ξ) ∈ Γ₁ → (x, -ξ) ∉ Γ₂) :
    Continuous (productLeftCLM hΓ₁ hcone₁ hΓ₁0 hΓ₂ hcone₂ hΓ₂0 hopp) := by
  -- `u ↦ (v ↦ u v)` is `productRightCLM` with the roles of `Γ₁` and `Γ₂` exchanged.
  rw [productLeftCLM_eq_postcomp]
  exact (ContinuousLinearMap.postcomp _ _).continuous.comp
    (continuous_productRightCLM _ _ _ _ _ _ _)

end WaveFrontSpace

end TauCeti

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Cocharacter.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Points
public import TauCeti.Algebra.AlgebraicGroup.Parabolic.Over
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Over
public import TauCeti.NumberTheory.LocalField.Haar.DynamicParabolicModulus
import TauCeti.Algebra.AlgebraicGroup.Dynamic.Iwasawa.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.IntegralPoints
import TauCeti.Algebra.AlgebraicGroup.IntegralModel.Topology
import TauCeti.MeasureTheory.Group.OrbitCutoff.Iwasawa
import TauCeti.NumberTheory.LocalField.Henselian
import TauCeti.Topology.Algebra.ValuativeRel.Integer

/-!
# The Iwasawa integration formula for a dynamic parabolic subgroup

Let `K` be a nonarchimedean local field with ring of integers `𝒪`, let `G` be a smooth affine group
over `𝒪` with connected fibres, and let `λ` be a cocharacter of `G` over `𝒪` such that the dynamic
subgroup `P(λ) = U(λ) ⋊ Z(λ)` is a parabolic subgroup of `G`. Write `N = U(λ)(K)`, `M = Z(λ)(K)` and
`δ(m) = |det(Ad(m) | Lie U(λ))|`. By the Iwasawa decomposition
(`TauCeti.Cocharacter.exists_eq_unipotent_mul_levi_mul_integralPoints`), `G(K) = N M G(𝒪)`, and

`∫_{G(𝒪)} ∫_M δ(m)⁻¹ ∫_N f(n m k) dn dm dk = c ∫_{G(K)} f(g) dg`

for arbitrary left Haar measures. The constant is
`c = vol(G(𝒪)) vol(M ∩ G(𝒪)) vol(N ∩ G(𝒪)) / vol(G(𝒪))`, where the first factor is the volume for
`dk` and the denominator is the volume for `dg`. In particular `c = 1` if the four volumes are `1`.

This applies in particular if `G` is a reductive group scheme, and then `G(𝒪)` is a hyperspecial
subgroup of `G(K)`. The characteristic of `K` is arbitrary and no splitting assumption is made. It
is not assumed that `G(K)` or `M` is unimodular; for reductive `G` the group `G(K)` is, by
`TauCeti.reductiveCommHopfAlgProperty.modularCharacter_eq_one`, and `N` always is, by
`BialgHom.modularCharacter_unipotent_eq_one`.

The formula is the case of `MeasureTheory.lintegral_iwasawa_eq_of_isOpen` in which the Levi
subgroup normalizes `N` and the limit homomorphism `P(λ) → Z(λ)` preserves integral points. For
`GL₂` and its diagonal torus see `TauCeti.GL2.lintegral_iwasawa`.

## Main results

* `TauCeti.Cocharacter.lintegral_iwasawa`, `TauCeti.Cocharacter.integral_iwasawa`: the integration
  formula with its constant, for nonnegative measurable and for integrable functions.
* `TauCeti.reductiveCommHopfAlgPropertyOver.integral_eq_integral_iwasawa`: the formula for a
  reductive group scheme and normalized Haar measures.

## References

* P. Cartier, *Representations of `p`-adic groups: a survey*, Proc. Sympos. Pure Math. 33 (1979),
  part 1, §4.1, formulas (3), (4) and (9).
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.5.
-/

public section

open MeasureTheory Measure Set ValuativeRel TauCeti TauCeti.Cocharacter TauCeti.IntegralModel
open scoped ENNReal NNReal TensorProduct TauCeti.PointTopology

universe u

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

namespace TauCeti.Cocharacter

variable {H : Type u} [CommRing H] [HopfAlgebra 𝒪[K] H] {l : H →ₐc[𝒪[K]] LaurentPolynomial 𝒪[K]}

variable [Algebra.Smooth 𝒪[K] H]

/-- `BialgHom.lintegral_unipotent_conj` for elements of the Levi subgroup, with a real weight. -/
private theorem lintegral_levi_conj [MeasurableSpace (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))]
    [BorelSpace (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))]
    (lam : Measure (unipotent K (l.baseChangeCocharacter K))) [lam.IsHaarMeasure]
    (m : levi K (l.baseChangeCocharacter K)) (f : WithConv (K ⊗[𝒪[K]] H →ₐ[K] K) → ℝ≥0∞) :
    ∫⁻ n : unipotent K (l.baseChangeCocharacter K),
      f ((levi K (l.baseChangeCocharacter K)).subtype m * n *
        ((levi K (l.baseChangeCocharacter K)).subtype m)⁻¹) ∂lam =
      .ofReal (normalizedAbsoluteValue K ((l.baseChangeCocharacter K).unipotentAdjointDet
        (leviToParabolic K _ m) : Kˣ) : ℝ)⁻¹ *
        ∫⁻ n : unipotent K (l.baseChangeCocharacter K), f n ∂lam := by
  have h := (l.baseChangeCocharacter K).lintegral_unipotent_conj lam (leviToParabolic K _ m) f
  rw [coe_leviToParabolic_apply] at h
  rw [Subgroup.subtype_apply, h, ENNReal.ofReal_inv_of_pos (coe_normalizedAbsoluteValue_pos _),
    ← ENNReal.ofReal_coe_nnreal]
  norm_cast

variable [ConnectedSpace (PrimeSpectrum (K ⊗[𝒪[K]] H))]
  [ConnectedSpace (PrimeSpectrum (𝓀[K] ⊗[𝒪[K]] H))]
  (hl : HopfIdeal.IsParabolicOver 𝒪[K] (.of 𝒪[K] H) (parabolicDefiningHopfIdeal l))

variable [MeasurableSpace (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))]
  [BorelSpace (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))]
  (μ : Measure (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))) [μ.IsHaarMeasure]
  (κ : Measure (integralPoints 𝒪[K] K H)) [κ.IsHaarMeasure]
  (ν : Measure (levi K (l.baseChangeCocharacter K))) [ν.IsHaarMeasure]
  (lam : Measure (unipotent K (l.baseChangeCocharacter K))) [lam.IsHaarMeasure]

include hl in
/-- **The Iwasawa integration formula**, for nonnegative measurable functions. Let `G` be a smooth
affine group over `𝒪[K]` with connected fibres and `λ` a cocharacter of `G` such that `P(λ)` is a
parabolic subgroup. Then, for left Haar measures,
`∫_{G(𝒪)} ∫_{Z(λ)(K)} |det(Ad(m) | Lie U(λ))|⁻¹ ∫_{U(λ)(K)} f(n m k) dn dm dk` is the integral of
`f` over `G(K)` times `κ(G(𝒪)) ν(Z(λ)(K) ∩ G(𝒪)) lam(U(λ)(K) ∩ G(𝒪)) / μ(G(𝒪))`. -/
theorem lintegral_iwasawa {f : WithConv (K ⊗[𝒪[K]] H →ₐ[K] K) → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ k : integralPoints 𝒪[K] K H, ∫⁻ m : levi K (l.baseChangeCocharacter K),
      ((normalizedAbsoluteValue K ((l.baseChangeCocharacter K).unipotentAdjointDet
        (leviToParabolic K _ m) : Kˣ) : ℝ≥0) : ℝ≥0∞)⁻¹ *
      ∫⁻ n : unipotent K (l.baseChangeCocharacter K), f (n * m * k) ∂lam ∂ν ∂κ =
    κ univ * ν ((integralPoints 𝒪[K] K H).subgroupOf (levi K (l.baseChangeCocharacter K))) *
      lam ((integralPoints 𝒪[K] K H).subgroupOf (unipotent K (l.baseChangeCocharacter K))) /
        μ (integralPoints 𝒪[K] K H) * ∫⁻ g, f g ∂μ := by
  rw [← Subgroup.comap_subtype, ← lintegral_iwasawa_eq_of_isOpen (κ := κ) (ν := ν) (lam := lam)
    (i := (levi K (l.baseChangeCocharacter K)).subtype) μ (BialgHom.isClosed_unipotent _)
    (isOpen_integralPoints H isOpenEmbedding_ofId_integer.isOpen_range) continuous_subtypeVal
    (exists_eq_unipotent_mul_levi_mul_integralPoints hl)
    (fun m f _ ↦ lintegral_levi_conj lam m f) levi_mem_integralPoints_of_mul_mem hf]
  refine lintegral_congr fun k ↦ lintegral_congr fun m ↦ ?_
  simpa [mul_assoc] using ((l.baseChangeCocharacter K).lintegral_unipotent_conj lam
    (leviToParabolic K _ m) fun x ↦ f (x * m * k)).symm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

include hl in
/-- **The Iwasawa integration formula**, for functions with values in a real normed space that are
integrable over `G(K)`, in the setting of `TauCeti.Cocharacter.lintegral_iwasawa`. -/
theorem integral_iwasawa {f : WithConv (K ⊗[𝒪[K]] H →ₐ[K] K) → E} (hf : Integrable f μ) :
    ∫ k : integralPoints 𝒪[K] K H, ∫ m : levi K (l.baseChangeCocharacter K),
      (normalizedAbsoluteValue K ((l.baseChangeCocharacter K).unipotentAdjointDet
        (leviToParabolic K _ m) : Kˣ) : ℝ)⁻¹ •
      ∫ n : unipotent K (l.baseChangeCocharacter K), f (n * m * k) ∂lam ∂ν ∂κ =
    (κ univ * ν ((integralPoints 𝒪[K] K H).subgroupOf (levi K (l.baseChangeCocharacter K))) *
      lam ((integralPoints 𝒪[K] K H).subgroupOf (unipotent K (l.baseChangeCocharacter K))) /
        μ (integralPoints 𝒪[K] K H)).toReal • ∫ g, f g ∂μ := by
  have hν : ν ((integralPoints 𝒪[K] K H).subgroupOf (levi K (l.baseChangeCocharacter K))) ≠ ∞ :=
    ((BialgHom.isClosed_levi _).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_iff_compactSpace.2 (compactSpace_integralPoints H))).measure_lt_top.ne
  rw [← Subgroup.comap_subtype] at hν ⊢
  exact integral_smul_iwasawa_eq_of_isOpen (κ := κ) (ν := ν) (lam := lam)
    (i := (levi K (l.baseChangeCocharacter K)).subtype) μ (BialgHom.isClosed_unipotent _)
    (isOpen_integralPoints H isOpenEmbedding_ofId_integer.isOpen_range) continuous_subtypeVal
    (exists_eq_unipotent_mul_levi_mul_integralPoints hl)
    (fun m f _ ↦ lintegral_levi_conj lam m f) levi_mem_integralPoints_of_mul_mem hν hf

end TauCeti.Cocharacter

namespace TauCeti.reductiveCommHopfAlgPropertyOver

variable {H : FiniteTypeCommHopfAlgCat.{u, u} 𝒪[K]}
  {l : H →ₐc[𝒪[K]] LaurentPolynomial 𝒪[K]}
  [MeasurableSpace (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))]
  [BorelSpace (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The Iwasawa integration formula for a reductive group scheme** `G` over the ring of integers
`𝒪[K]` of a nonarchimedean local field. Let `λ` be a cocharacter of `G` such that `P(λ)` is a
parabolic subgroup, and choose the Haar measures such that the hyperspecial subgroup `G(𝒪[K])` and
its intersections with `Z(λ)(K)` and `U(λ)(K)` have volume one. Then
`∫_{G(K)} f = ∫_{G(𝒪)} ∫_{Z(λ)(K)} |det(Ad(m) | Lie U(λ))|⁻¹ ∫_{U(λ)(K)} f(n m k) dn dm dk` for
every integrable `f`. -/
theorem integral_eq_integral_iwasawa (hH : reductiveCommHopfAlgPropertyOver 𝒪[K] H)
    (hl : HopfIdeal.IsParabolicOver 𝒪[K] H.obj (parabolicDefiningHopfIdeal l))
    (μ : Measure (WithConv (K ⊗[𝒪[K]] H →ₐ[K] K))) [μ.IsHaarMeasure]
    (κ : Measure (integralPoints 𝒪[K] K H)) [κ.IsHaarMeasure]
    (ν : Measure (levi K (l.baseChangeCocharacter K))) [ν.IsHaarMeasure]
    (lam : Measure (unipotent K (l.baseChangeCocharacter K))) [lam.IsHaarMeasure]
    (hμ : μ (integralPoints 𝒪[K] K H) = 1) (hκ : κ univ = 1)
    (hν : ν ((integralPoints 𝒪[K] K H).subgroupOf (levi K (l.baseChangeCocharacter K))) = 1)
    (hlam : lam ((integralPoints 𝒪[K] K H).subgroupOf
      (unipotent K (l.baseChangeCocharacter K))) = 1)
    {f : WithConv (K ⊗[𝒪[K]] H →ₐ[K] K) → E} (hf : Integrable f μ) :
    ∫ g, f g ∂μ = ∫ k : integralPoints 𝒪[K] K H, ∫ m : levi K (l.baseChangeCocharacter K),
      (normalizedAbsoluteValue K ((l.baseChangeCocharacter K).unipotentAdjointDet
        (leviToParabolic K _ m) : Kˣ) : ℝ)⁻¹ •
      ∫ n : unipotent K (l.baseChangeCocharacter K), f (n * m * k) ∂lam ∂ν ∂κ := by
  have := hH.smooth
  have := hH.connectedSpace_baseChange K
  have := hH.connectedSpace_baseChange 𝓀[K]
  rw [integral_iwasawa hl μ κ ν lam hf, hμ, hκ, hν, hlam]
  simp

end TauCeti.reductiveCommHopfAlgPropertyOver

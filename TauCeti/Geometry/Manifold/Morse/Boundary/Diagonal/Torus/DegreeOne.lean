/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle.Cohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedCohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Cohomology

/-!
# Morse cohomology of the two-torus in degree one

On the two-torus `T = S¹ × S¹`, with `S¹ = ℝ ⧸ 2πℤ`, take the separated sum of
`f = δ cos (2 (θ - r))` and `g = δ' cos (2 (θ' - r'))` with `δ, δ' > 0`
(`TauCeti.circleCosTwo`), arbitrary adapted pseudo-gradients and orientation data, and the product
orientation data. This file computes the integral Morse cohomology `H¹(T; R)` with coefficients in
any commutative ring `R`: it is `R × R`, detected by evaluation on the two cycles `[S¹] ⊗ q'₀` and
`q₀ ⊗ [S¹]`, where `q₀`, `q'₀` are minima of `f` and `g` and `[S¹]` are the fundamental chains of
the circle for an orientation `oS`. The main declarations are in the namespace
`TauCeti.IsAdaptedPseudoGradient`. With the computation of `H²(T; R) ≃ R` in
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus.Cohomology`, this gives the additive
structure of the integral Morse cohomology of the torus in positive degrees.

**Cocycles vanishing on the two circles are coboundaries.** Let `Φ` be a linear form of degree one
on the Morse chains with `Φ ∘ ∂ = 0`, vanishing on `[S¹] ⊗ q'₀` and `q₀ ⊗ [S¹]`
(`exists_eq_comp_signedMorseBoundary_prod_circleCosTwo_of_comp_eq_zero`).
The boundary of the torus on `c ⊗ d` is `∂ c ⊗ d + ε c ⊗ ∂ d`, for the parity sign `ε`
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseBoundary_morseChainProdEquiv_symm_tmul`).

* Since `∂ [S¹] = 0` and `ε [S¹] = -[S¹]`, the form `d ↦ Φ ([S¹] ⊗ d)` of degree zero on the second
  circle kills boundaries; on the circle such a form is a multiple of the augmentation
  (`TauCeti.IsAdaptedPseudoGradient.eq_smul_signedMorseAugmentation_circleCosTwo`), here the zero
  multiple, as it vanishes at `q'₀`.
* So for each minimum `q'_j`, the form `c ↦ Φ (c ⊗ q'_j)` of degree one on the first circle vanishes
  on `[S¹]`, hence is `η_j ∘ ∂` with `η_j` of degree zero
  (`TauCeti.IsAdaptedPseudoGradient.exists_eq_comp_signedMorseBoundary_circleCosTwo`). By the
  Leibniz rule for the cross product, `ψ = Φ - (∑ⱼ η_j × q'_j^*) ∘ ∂` vanishes on every `c ⊗ q'_j`.
* For each maximum `p'_k`, the form `c ↦ ψ (c ⊗ p'_k)` of degree zero kills boundaries, hence is a
  multiple of the augmentation `ε` of the first circle. So `ψ = ε × γ` for a form `γ` of degree one
  on the second circle, which vanishes on `[S¹]` because `Φ` vanishes on `q₀ ⊗ [S¹]`. Then
  `γ = ζ ∘ ∂` and `ψ = (ε × ζ) ∘ ∂`, as `ε ∘ ∂ = 0`.

**The cohomology.** Hence a cocycle of degree one of the integral Morse cochain complex is a
coboundary exactly when its extension vanishes on the two cycles
(`mem_range_signedMorseCochainComplex_d_zero_one_prod_circleCosTwo_iff`),
and evaluation on them is an isomorphism

`H¹(f ⊞ g; R) ≃ R × R`

(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyOneEquivCircleCosTwo`). For cochains `α` and
`β` of degree one of the two circles taking the value `1` on `[S¹]`, the classes of the cocycles
`α × ε'` and `ε × β`, for the unit cocycles `ε`, `ε'`, go to `(ε'(q'₀), 0)` and `(0, ε(q₀))`, where
`ε(q₀), ε'(q'₀) = ±1` are augmentation signs (in the namespace `TauCeti.IsAdaptedPseudoGradient`,
`signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_right` and
`signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_left`); so they span `H¹`
(`TauCeti.IsAdaptedPseudoGradient.span_homologyπ_circleCosTwo_eq_top`). For the Morse data of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus`, these are the classes `[a]` and `[b']`
whose linear independence is
`TauCeti.IsAdaptedPseudoGradient.linearIndependent_homologyπ_circleCosTwo`, so they form a basis of
`H¹`. The identification of these Morse cohomologies with each other and with the singular
cohomology of `T` is not treated here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_eq_comp_signedMorseBoundary_prod_circleCosTwo_of_comp_eq_zero`: a cocycle of degree one
  on the torus vanishing on `[S¹] ⊗ q'₀` and `q₀ ⊗ [S¹]` is a coboundary.
* `mem_range_signedMorseCochainComplex_d_zero_one_prod_circleCosTwo_iff`: the coboundaries of degree
  one among the cocycles.
* `signedMorseCohomologyOneEquivCircleCosTwo` and
  `signedMorseCohomologyOneEquivCircleCosTwo_homologyπ`: `H¹(T; R) ≃ R × R` by evaluation on the two
  cycles.
* `signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_right`,
  `signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_left`: the values of this
  isomorphism on the classes of `α × ε'` and `ε × β`.
* `span_homologyπ_circleCosTwo_eq_top`: the classes of `α × ε'` and `ε × β` span `H¹(T; R)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the Morse complex of a product, and Morse cohomology).
-/

public section

open CategoryTheory Limits Module
open scoped Manifold ContDiff Real TensorProduct

namespace TauCeti

local instance morseTorusDegreeOneTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable {δ δ' r r' : ℝ} {X Y : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {hY : IsAdaptedPseudoGradient (circleCosTwo δ' r') Y}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X} {𝔬' : MorseOrientation (circleCosTwo δ' r') Y}
  {hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)} {hg : IsMorse 𝓘(ℝ) (circleCosTwo δ' r')}
  {R : Type*} [CommRing R]

/-! ### Forms of degree one on the two-torus -/

variable (hX hY) in
/-- The Morse index of the critical point `(p, q)` of the torus is the sum of the indices. -/
private theorem manifoldMorseIndex_symm_circleCosTwo (hδ : 0 < δ) (hδ' : 0 < δ')
    (p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) (q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r')) :
    manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable
          hY.mdifferentiable).symm (p, q) : AddCircle (2 * π) × AddCircle (2 * π)) =
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p +
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q :=
  manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    ((isMorse_circleCosTwo hδ.ne' r).contMDiff.of_le (by norm_num))
    ((isMorse_circleCosTwo hδ'.ne' r').contMDiff.of_le (by norm_num)) p q

variable (hX 𝔬 hf) in
/-- The parity sign acts by `-1` on the fundamental chain of the circle, a combination of
maxima. -/
private theorem signEquiv_signedMorseFundamentalChain_circleCosTwo (hδ : 0 < δ)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    Finsupp.signEquiv (A := R) R (fun p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) ↦
        (-1) ^ manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p)
        (hX.signedMorseFundamentalChain 𝔬 oS hf R) =
      (-1 : R) • hX.signedMorseFundamentalChain 𝔬 oS hf R := by
  rw [signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R]
  simp only [map_add, Finsupp.signEquiv_single, coe_circleCosTwoMaxCrit,
    manifoldMorseIndex_circleCosTwoMax hδ, pow_one, Units.val_neg, Units.val_one,
    neg_smul, one_smul, Finsupp.single_neg, smul_add]

variable (hX hY 𝔬 hf) in
/-- The fundamental chain of the circle in the first factor, tensored with `d`, is the combination
of the two maxima `p_i` tensored with `d` weighted by their fundamental signs. -/
private theorem morseChainProdEquiv_symm_signedMorseFundamentalChain_tmul (hδ : 0 < δ)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (d : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) :
    (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
        (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ d) =
      ∑ i : Fin 2, (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r i) : R) •
        (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (Finsupp.single (circleCosTwoMaxCrit δ r i) 1 ⊗ₜ d) := by
  rw [signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R, Fin.sum_univ_two,
    ← Finsupp.smul_single_one, ← Finsupp.smul_single_one (circleCosTwoMaxCrit δ r 1),
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul', map_add,
    map_smul, map_smul]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- A cocycle `Φ` of degree one on the torus vanishing on `[S¹] ⊗ q'₀` vanishes on `[S¹] ⊗ d` for
every chain `d` of the second factor: `d ↦ Φ ([S¹] ⊗ d)` is a form of degree zero killing
boundaries, hence a multiple of the augmentation, determined by its value at `q'₀`. -/
private theorem apply_symm_signedMorseFundamentalChain_tmul_eq_zero (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 1 → Φ (Finsupp.single P 1) = 0)
    (hΦd : Φ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    (hΦ₁ : Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
        Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)) = 0)
    (d : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) :
    Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ d)) = 0 := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  set L : (criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) →ₗ[R] R :=
    Φ ∘ₗ (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm.toLinearMap ∘ₗ
      TensorProduct.mk R _ _ (hX.signedMorseFundamentalChain 𝔬 oS hf R)
  have hL (d) : L d = Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ d)) := rfl
  -- `L` has degree zero: on `[S¹] ⊗ p'_k` the indices add up to two.
  have hLdeg (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'))
      (hy : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') y ≠ 0) : L (Finsupp.single y 1) = 0 := by
    obtain ⟨k, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ'.ne' r' y
    · rw [hL, morseChainProdEquiv_symm_signedMorseFundamentalChain_tmul hX hY 𝔬 hf hδ,
        map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul, morseChainProdEquiv_symm_single_tmul_single, hΦ _ (by
        rw [manifoldMorseIndex_symm_circleCosTwo hX hY hδ hδ',
          manifoldMorseIndex_circleCosTwoMaxCrit hδ, manifoldMorseIndex_circleCosTwoMaxCrit hδ'];
          decide), smul_zero]
    · exact absurd (manifoldMorseIndex_circleCosTwoMinCrit hδ' r' k) hy
  -- `L` kills boundaries, since `∂ [S¹] = 0` and the parity sign acts on `[S¹]` by `-1`.
  have hLd : L ∘ₗ hY.signedMorseBoundary 𝔬' hg R = 0 := by
    refine LinearMap.ext fun d ↦ ?_
    have h := LinearMap.congr_fun hΦd ((morseChainProdEquiv _ _ R hX.mdifferentiable
      hY.mdifferentiable).symm (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ d))
    rw [LinearMap.comp_apply,
      hXs.signedMorseBoundary_morseChainProdEquiv_symm_tmul hf hg 𝔬 𝔬' hYs R,
      hXs.signedMorseBoundary_signedMorseFundamentalChain,
      signEquiv_signedMorseFundamentalChain_circleCosTwo hX 𝔬 hf hδ,
      ← TensorProduct.smul_tmul'] at h
    rw [LinearMap.comp_apply, hL, LinearMap.zero_apply]
    simpa only [TensorProduct.zero_tmul, zero_add, map_smul, smul_eq_mul, neg_one_mul, neg_eq_zero,
      LinearMap.zero_apply] using h
  have h := eq_smul_signedMorseAugmentation_circleCosTwo hδ' hY 𝔬' hg hLdeg hLd
  rw [(hL _).trans hΦ₁, mul_zero, zero_smul] at h
  exact LinearMap.congr_fun h d

variable (hX hY 𝔬 𝔬' hf hg) in
/-- The chain `[S¹] ⊗ q'₀` of the torus is a cycle. -/
private theorem signedMorseBoundary_prod_symm_signedMorseFundamentalChain_tmul (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)) = 0 := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  rw [hXs.signedMorseBoundary_morseChainProdEquiv_symm_tmul hf hg 𝔬 𝔬' hYs R,
    hXs.signedMorseBoundary_signedMorseFundamentalChain,
    signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero (hX := hY) (𝔬 := 𝔬') hg
      (manifoldMorseIndex_circleCosTwoMinCrit hδ' r' 0),
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- The chain `q₀ ⊗ [S¹]` of the torus is a cycle. -/
private theorem signedMorseBoundary_prod_symm_tmul_signedMorseFundamentalChain (hδ : 0 < δ)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R)) = 0 := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  rw [hXs.signedMorseBoundary_morseChainProdEquiv_symm_tmul hf hg 𝔬 𝔬' hYs R,
    signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero (hX := hX) (𝔬 := 𝔬) hf
      (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0),
    hYs.signedMorseBoundary_signedMorseFundamentalChain,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- For a cocycle `ψ` of degree one on the torus vanishing on `c ⊗ q'_m` for every minimum `q'_m`
of the second factor and on the pairs of maxima, and a maximum `p'_k` of the second factor,
`c ↦ ψ (c ⊗ p'_k)` is a form of degree zero killing boundaries, hence the multiple
`ε(q₀) ψ (q₀ ⊗ p'_k)` of the augmentation `ε`. -/
private theorem apply_symm_single_tmul_single_circleCosTwoMaxCrit (hδ : 0 < δ) (hδ' : 0 < δ')
    {ψ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hψd : ψ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    (hψq : ∀ (c : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) (m : Fin 2),
      ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
        (c ⊗ₜ Finsupp.single (circleCosTwoMinCrit δ' r' m) 1)) = 0)
    (hψp : ∀ i k : Fin 2, ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (Finsupp.single (circleCosTwoMaxCrit δ r i) 1 ⊗ₜ
        Finsupp.single (circleCosTwoMaxCrit δ' r' k) 1)) = 0)
    (k : Fin 2) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) :
    ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
        (Finsupp.single x 1 ⊗ₜ Finsupp.single (circleCosTwoMaxCrit δ' r' k) 1)) =
      ((𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R) *
        ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
            Finsupp.single (circleCosTwoMaxCrit δ' r' k) 1))) *
        𝔬.signedMorseAugmentation R (Finsupp.single x 1) := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  set η : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R :=
    ψ ∘ₗ (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm.toLinearMap ∘ₗ
      (TensorProduct.mk R _ _).flip (Finsupp.single (circleCosTwoMaxCrit δ' r' k) 1)
  have hη (c) : η c = ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (c ⊗ₜ Finsupp.single (circleCosTwoMaxCrit δ' r' k) 1)) := rfl
  have hηdeg (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
      (hx : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 0) : η (Finsupp.single x 1) = 0 := by
    obtain ⟨i, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
    · rw [hη]
      exact hψp i k
    · exact absurd (manifoldMorseIndex_circleCosTwoMinCrit hδ r i) hx
  -- The cocycle condition on `c ⊗ p'_k`, where `∂ p'_k` is a combination of minima.
  have hηd : η ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 := by
    refine LinearMap.ext fun c ↦ ?_
    have h := LinearMap.congr_fun hψd ((morseChainProdEquiv _ _ R hX.mdifferentiable
      hY.mdifferentiable).symm (c ⊗ₜ Finsupp.single (circleCosTwoMaxCrit δ' r' k) 1))
    rw [LinearMap.comp_apply,
      hXs.signedMorseBoundary_morseChainProdEquiv_symm_tmul hf hg 𝔬 𝔬' hYs R,
      signedMorseBoundary_single_circleCosTwoMaxCrit hδ' hY 𝔬' hg R k,
      ← Finsupp.smul_single_one (circleCosTwoMinCrit δ' r' 0),
      ← Finsupp.smul_single_one (circleCosTwoMinCrit δ' r' 1), TensorProduct.tmul_add,
      TensorProduct.tmul_smul, TensorProduct.tmul_smul] at h
    simp only [map_add, map_smul, hψq, smul_zero, add_zero, LinearMap.zero_apply] at h
    rw [LinearMap.comp_apply, hη, LinearMap.zero_apply, h]
  have h := LinearMap.congr_fun (eq_smul_signedMorseAugmentation_circleCosTwo hδ hX 𝔬 hf hηdeg hηd)
    (Finsupp.single x 1)
  rwa [hη, hη, LinearMap.smul_apply, smul_eq_mul] at h

variable (hX hY 𝔬 𝔬' hf hg) in
/-- A cocycle `ψ` of degree one on the torus is a coboundary if it vanishes on `c ⊗ q'_m` for every
chain `c` of the first factor and every minimum `q'_m` of the second, on the pairs of maxima
`p_i ⊗ p'_k`, and on `q₀ ⊗ [S¹]`. For each maximum `p'_k`, `c ↦ ψ (c ⊗ p'_k)` is a form of degree
zero killing boundaries, hence a multiple of the augmentation `ε`; so `ψ = ε × γ` for a form `γ` of
degree one of the second factor vanishing on `[S¹]`. Then `γ = ζ ∘ ∂` and `ψ = (ε × ζ) ∘ ∂` by the
Leibniz rule. -/
private theorem exists_eq_comp_signedMorseBoundary_of_apply_symm_tmul_single_eq_zero
    (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    {ψ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hψd : ψ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    (hψq : ∀ (c : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) (m : Fin 2),
      ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
        (c ⊗ₜ Finsupp.single (circleCosTwoMinCrit δ' r' m) 1)) = 0)
    (hψp : ∀ i k : Fin 2, ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (Finsupp.single (circleCosTwoMaxCrit δ r i) 1 ⊗ₜ
        Finsupp.single (circleCosTwoMaxCrit δ' r' k) 1)) = 0)
    (hψS : ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
        hY.signedMorseFundamentalChain 𝔬' oS hg R)) = 0) :
    ∃ Ψ : (criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd) →₀ R) →ₗ[R] R,
      ψ = Ψ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  set a₀ := (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R)
  -- For each maximum `p'_k`, `c ↦ ψ (c ⊗ p'_k)` is a multiple of the augmentation.
  have hβ := apply_symm_single_tmul_single_circleCosTwoMaxCrit hX hY 𝔬 𝔬' hf hg hδ hδ' hψd hψq hψp
  -- So `ψ = ε × γ`.
  set γ : (criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) →ₗ[R] R := a₀ •
    (ψ ∘ₗ (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm.toLinearMap ∘ₗ
      TensorProduct.mk R _ _ (Finsupp.single (circleCosTwoMinCrit δ r 0) 1))
  have hγ (d) : γ d = a₀ * ψ ((morseChainProdEquiv _ _ R hX.mdifferentiable
      hY.mdifferentiable).symm (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ d)) := rfl
  have hψγ : ψ = morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
      (𝔬.signedMorseAugmentation R) γ := by
    refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
    obtain ⟨⟨x, y⟩, rfl⟩ := (criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable
      hY.mdifferentiable).symm.surjective P
    simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
    rw [morseCrossProduct_apply_single, hγ,
      ← morseChainProdEquiv_symm_single_tmul_single]
    obtain ⟨k, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ'.ne' r' y
    · rw [hβ]
      ring
    · rw [hψq, hψq, mul_zero, mul_zero]
  have hγdeg (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'))
      (hy : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') y ≠ 1) : γ (Finsupp.single y 1) = 0 := by
    obtain ⟨k, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ'.ne' r' y
    · exact absurd (manifoldMorseIndex_circleCosTwoMaxCrit hδ' r' k) hy
    · rw [hγ, hψq, mul_zero]
  obtain ⟨ζ, -, hγζ⟩ := exists_eq_comp_signedMorseBoundary_circleCosTwo hδ' hY 𝔬' oS hg hγdeg
    (by rw [hγ, hψS, mul_zero])
  -- The Leibniz rule for `ε × ζ`, with `ε ∘ ∂ = 0`.
  have hL := hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (k := 0)
    (fun p hp ↦ by rw [MorseOrientation.signedMorseAugmentation_single,
      𝔬.augmentationSign_of_morseIndex_ne_zero hp, Int.cast_zero, mul_zero]) ζ
  rw [hXs.signedMorseAugmentation_comp_signedMorseBoundary hf 𝔬 R, map_zero, LinearMap.zero_apply,
    zero_add, pow_zero, one_smul, ← hγζ, ← hψγ] at hL
  exact ⟨_, hL.symm⟩

variable (hX hY 𝔬 𝔬' hf hg) in
/-- For a cocycle `Φ` of degree one on the torus vanishing on `[S¹] ⊗ q'₀` and a minimum `q'_j` of
the second factor, `c ↦ Φ (c ⊗ q'_j)` has degree one and vanishes on `[S¹]`, so it is `η_j ∘ ∂`
with `η_j` of degree zero. -/
private theorem exists_comp_flip_mk_single_eq_comp_signedMorseBoundary (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 1 → Φ (Finsupp.single P 1) = 0)
    (hΦd : Φ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    (hΦ₁ : Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
        Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)) = 0)
    (j : Fin 2) :
    ∃ η : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R,
      (∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 0 → η (Finsupp.single p 1) = 0) ∧
      Φ ∘ₗ (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm.toLinearMap ∘ₗ
          (TensorProduct.mk R _ _).flip (Finsupp.single (circleCosTwoMinCrit δ' r' j) 1) =
        η ∘ₗ hX.signedMorseBoundary 𝔬 hf R := by
  have hΦj (c) : (Φ ∘ₗ
      (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm.toLinearMap ∘ₗ
        (TensorProduct.mk R _ _).flip (Finsupp.single (circleCosTwoMinCrit δ' r' j) 1)) c =
      Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
        (c ⊗ₜ Finsupp.single (circleCosTwoMinCrit δ' r' j) 1)) := rfl
  refine exists_eq_comp_signedMorseBoundary_circleCosTwo hδ hX 𝔬 oS hf (fun x hx ↦ ?_) ?_
  · rw [hΦj, morseChainProdEquiv_symm_single_tmul_single]
    exact hΦ _ (by
      rwa [manifoldMorseIndex_symm_circleCosTwo hX hY hδ hδ',
        manifoldMorseIndex_circleCosTwoMinCrit hδ', add_zero])
  · rw [hΦj]
    exact apply_symm_signedMorseFundamentalChain_tmul_eq_zero hX hY 𝔬 𝔬' hf hg hδ hδ' oS hΦ hΦd
      hΦ₁ _

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **Cocycles of degree one vanishing on the two circles are coboundaries on the two-torus.** On
`T = S¹ × S¹`, with the separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` for
`δ, δ' > 0`, arbitrary adapted pseudo-gradients `X` and `Y`, arbitrary orientation data and the
product data, let `Φ` be a linear form of degree one on the Morse chains with coefficients in a
commutative ring `R`, with `Φ ∘ ∂ = 0`. If `Φ` vanishes on the two cycles `[S¹] ⊗ q'₀` and
`q₀ ⊗ [S¹]`, for the minima `q₀` and `q'₀` and the fundamental chains `[S¹]` for an orientation
`oS` of the circle, then `Φ` is the coboundary `Ψ ∘ ∂` of a linear form `Ψ`. -/
theorem exists_eq_comp_signedMorseBoundary_prod_circleCosTwo_of_comp_eq_zero (hδ : 0 < δ)
    (hδ' : 0 < δ') (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 1 → Φ (Finsupp.single P 1) = 0)
    (hΦd : Φ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    (hΦ₁ : Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
        Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)) = 0)
    (hΦ₂ : Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
        hY.signedMorseFundamentalChain 𝔬' oS hg R)) = 0) :
    ∃ Ψ : (criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd) →₀ R) →ₗ[R] R,
      Φ = Ψ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  -- For each minimum `q'_j`, `c ↦ Φ (c ⊗ q'_j)` is `η_j ∘ ∂` with `η_j` of degree zero.
  choose η hη0 hαη using exists_comp_flip_mk_single_eq_comp_signedMorseBoundary hX hY 𝔬 𝔬' hf hg
    hδ hδ' oS hΦ hΦd hΦ₁
  set Ψ₁ := ∑ j : Fin 2, morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable (η j)
    (Finsupp.lapply (R := R) (M := R) (circleCosTwoMinCrit δ' r' j))
  -- `Ψ₁ ∘ ∂` agrees with `Φ` on `c ⊗ q'_j`, by the Leibniz rule.
  have hΨ₁ (c : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R)
      (d : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) :
      (Ψ₁ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R)
          ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm (c ⊗ₜ d)) =
        ∑ j : Fin 2, (Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (c ⊗ₜ Finsupp.single (circleCosTwoMinCrit δ' r' j) 1)) * d (circleCosTwoMinCrit δ' r' j) +
            η j c * hY.signedMorseBoundary 𝔬' hg R d (circleCosTwoMinCrit δ' r' j)) := by
    simp only [Ψ₁, Fin.sum_univ_two, LinearMap.add_comp, LinearMap.add_apply]
    rw [hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (hη0 0),
      hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (hη0 1), ← hαη, ← hαη]
    simp
  -- The difference `Φ - Ψ₁ ∘ ∂` satisfies the hypotheses of the previous step.
  refine (exists_eq_comp_signedMorseBoundary_of_apply_symm_tmul_single_eq_zero hX hY 𝔬 𝔬' hf hg
    hδ hδ' oS (ψ := Φ - Ψ₁ ∘ₗ (hX.prod hY).signedMorseBoundary
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R) ?_ (fun c m ↦ ?_) (fun i k ↦ ?_) ?_).elim
    fun Ψ hΨ ↦ ⟨Ψ₁ + Ψ, by rw [LinearMap.add_comp, ← hΨ, add_sub_cancel]⟩
  · rw [LinearMap.sub_comp, hΦd, LinearMap.comp_assoc,
      signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one hX hY hf hg 𝔬 𝔬'
        (finrank_self ℝ) (finrank_self ℝ) R, LinearMap.comp_zero, sub_zero]
  · rw [LinearMap.sub_apply, hΨ₁, signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero
      (hX := hY) (𝔬 := 𝔬') hg (manifoldMorseIndex_circleCosTwoMinCrit hδ' r' m)]
    fin_cases m <;> simp
  · rw [LinearMap.sub_apply, hΨ₁, morseChainProdEquiv_symm_single_tmul_single, hΦ _ (by
      rw [manifoldMorseIndex_symm_circleCosTwo hX hY hδ hδ',
        manifoldMorseIndex_circleCosTwoMaxCrit hδ, manifoldMorseIndex_circleCosTwoMaxCrit hδ'];
      decide)]
    have hi : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMaxCrit δ r i) ≠ 0 := by
      rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ]; exact one_ne_zero
    simp [hη0 0 _ hi, hη0 1 _ hi]
  · rw [LinearMap.sub_apply, hΦ₂, LinearMap.comp_apply,
      signedMorseBoundary_prod_symm_tmul_signedMorseFundamentalChain hX hY 𝔬 𝔬' hf hg hδ oS,
      map_zero, sub_zero]

/-! ### The integral Morse cohomology of the two-torus in degree one -/

variable (hsq : (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ ∘ₗ
  (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ = 0)

variable (hX hY 𝔬 𝔬' hf hg) in
/-- The extension of a coboundary `δy` of degree one of the torus vanishes on every cycle. -/
private theorem signedMorseCochainExtension_d_apply_eq_zero
    {z : criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R}
    (hz : (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R z = 0)
    (y : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).X 0) :
    signedMorseCochainExtension _ R 1 ((((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 0 1).hom y) z = 0 := by
  rw [(congrArg _ (signedMorseCochainComplex_d_apply hsq 0 y)).trans
    (signedMorseCochainExtension_comp_signedMorseBoundaryAt (hX := hX.prod hY)
      (𝔬 := 𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf := hf.comp_fst_add_comp_snd_chartedSpaceProd hg) 0 y), LinearMap.comp_apply, hz,
    map_zero]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The coboundaries of degree one of the two-torus.** For the integral Morse cochain complex of
the separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` on `T = S¹ × S¹`, with
`δ, δ' > 0` and coefficients in a commutative ring `R`, a cocycle `c` of degree one is a coboundary
exactly when its extension to all Morse chains vanishes on the two cycles `[S¹] ⊗ q'₀` and
`q₀ ⊗ [S¹]`. -/
theorem mem_range_signedMorseCochainComplex_d_zero_one_prod_circleCosTwo_iff (hδ : 0 < δ)
    (hδ' : 0 < δ') (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    {c : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).X 1}
    (hc : (((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 1 2).hom c = 0) :
    c ∈ LinearMap.range (((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 0 1).hom ↔
      signedMorseCochainExtension _ R 1 c
          ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
            (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
              Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)) = 0 ∧
        signedMorseCochainExtension _ R 1 c
          ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
            (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
              hY.signedMorseFundamentalChain 𝔬' oS hg R)) = 0 := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨signedMorseCochainExtension_d_apply_eq_zero hX hY 𝔬 𝔬' hf hg hsq
        (signedMorseBoundary_prod_symm_signedMorseFundamentalChain_tmul hX hY 𝔬 𝔬' hf hg hδ' oS) y,
      signedMorseCochainExtension_d_apply_eq_zero hX hY 𝔬 𝔬' hf hg hsq
        (signedMorseBoundary_prod_symm_tmul_signedMorseFundamentalChain hX hY 𝔬 𝔬' hf hg hδ oS) y⟩
  · -- A cocycle vanishing on both cycles extends to a form `Ψ ∘ ∂`, whose restriction is a
    -- coboundary.
    rintro ⟨h₁, h₂⟩
    obtain ⟨Ψ, hΨ⟩ := exists_eq_comp_signedMorseBoundary_prod_circleCosTwo_of_comp_eq_zero hX hY 𝔬
      𝔬' hf hg hδ hδ' oS (Φ := signedMorseCochainExtension _ R 1 c)
      (fun P hP ↦ signedMorseCochainExtension_single_of_ne _ c hP 1)
      ((signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff c).2
        ((signedMorseCochainComplex_d_apply hsq 1 c).symm.trans hc)) h₁ h₂
    have hc' := signedMorseCochainRestriction_signedMorseCochainExtension (R := R) 1 c
    rw [hΨ] at hc'
    rw [← hc']
    exact signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range hsq 1 Ψ

variable (hX hY 𝔬 𝔬' hf hg) in
/-- Evaluation of an integral cochain `c` of degree one of the two-torus on the cycles `[S¹] ⊗ q'₀`
and `q₀ ⊗ [S¹]`: the values there of its extension to all Morse chains. -/
private noncomputable def signedMorseCochainEvalCircleCosTwo
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).X 1 →ₗ[R] R × R :=
  (LinearMap.applyₗ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
        Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)) ∘ₗ
      signedMorseCochainExtension _ R 1).prod
    (LinearMap.applyₗ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
        hY.signedMorseFundamentalChain 𝔬' oS hg R)) ∘ₗ
      signedMorseCochainExtension _ R 1)

variable (hX hY 𝔬 𝔬' hf hg) in
private theorem signedMorseCochainEvalCircleCosTwo_apply
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (c : ((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).X 1) :
    signedMorseCochainEvalCircleCosTwo hX hY 𝔬 𝔬' hf hg hsq oS c =
      (signedMorseCochainExtension _ R 1 c
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)),
      signedMorseCochainExtension _ R 1 c
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R))) :=
  rfl

variable (hX hY 𝔬 𝔬' hf hg) in
/-- The extension of the cocycle `α × ε'`, for a cochain `α` of degree one of the first factor
taking the value `1` on `[S¹]` and the unit cocycle `ε'` of the second, takes the values
`(ε'(q'₀), 0)` on `[S¹] ⊗ q'₀` and `q₀ ⊗ [S¹]`. -/
private theorem apply_signedMorseCochainCrossProduct_unit_right_circleCosTwo (hδ : 0 < δ)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (α : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα : signedMorseCochainExtension _ R 1 α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1) :
    (signedMorseCochainExtension _ R 1
        (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 1 0 1 rfl α
          (𝔬'.signedMorseCochainUnit R))
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)),
      signedMorseCochainExtension _ R 1
        (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 1 0 1 rfl α
          (𝔬'.signedMorseCochainUnit R))
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R))) =
      ((𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' 0) : R), 0) := by
  rw [signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right 𝔬' hf hg,
    morseCrossProduct_apply_symm_tmul, morseCrossProduct_apply_symm_tmul, hα,
    signedMorseCochainExtension_single_of_ne _ α
      (by rw [manifoldMorseIndex_circleCosTwoMinCrit hδ]; exact zero_ne_one),
    MorseOrientation.signedMorseAugmentation_single, one_mul, one_mul, zero_mul]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- The extension of the cocycle `ε × β`, for the unit cocycle `ε` of the first factor and a
cochain `β` of degree one of the second taking the value `1` on `[S¹]`, takes the values
`(0, ε(q₀))` on `[S¹] ⊗ q'₀` and `q₀ ⊗ [S¹]`. -/
private theorem apply_signedMorseCochainCrossProduct_unit_left_circleCosTwo (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (β : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hβ : signedMorseCochainExtension _ R 1 β (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1) :
    (signedMorseCochainExtension _ R 1
        (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) β)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)),
      signedMorseCochainExtension _ R 1
        (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) β)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R))) =
      (0, (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R)) := by
  rw [signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left 𝔬 hf hg,
    morseCrossProduct_apply_symm_tmul, morseCrossProduct_apply_symm_tmul, hβ,
    signedMorseCochainExtension_single_of_ne _ β
      (by rw [manifoldMorseIndex_circleCosTwoMinCrit hδ']; exact zero_ne_one),
    MorseOrientation.signedMorseAugmentation_single, one_mul, mul_one, mul_zero]

/-- For signs `a` and `a'` (`a * a = 1`, `a' * a' = 1`), every pair `(s, t)` is
`(s a') • (a', 0) + (t a) • (0, a)`: the images of `[α × ε']` and `[ε × β]` span `R × R`. -/
private theorem smul_mk_zero_add_smul_zero_mk {a a' : R} (ha : a * a = 1) (ha' : a' * a' = 1)
    (st : R × R) : (st.1 * a') • (a', (0 : R)) + (st.2 * a) • ((0 : R), a) = st := by
  ext
  · simp [mul_assoc, ha']
  · simp [mul_assoc, ha]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- Evaluation on `[S¹] ⊗ q'₀` and `q₀ ⊗ [S¹]` is surjective on the cocycles of degree one of the
two-torus: the cocycles `α × ε'` and `ε × β` go to `(±1, 0)` and `(0, ±1)`. -/
private theorem surjective_signedMorseCochainEvalCircleCosTwo_comp_subtype (hδ : 0 < δ)
    (hδ' : 0 < δ') (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    Function.Surjective (signedMorseCochainEvalCircleCosTwo (R := R) hX hY 𝔬 𝔬' hf hg hsq oS ∘ₗ
      (LinearMap.ker (((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 1 2).hom).subtype) := by
  obtain ⟨α, hα⟩ := exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo hδ hX 𝔬 oS hf R
  obtain ⟨β, hβ⟩ :=
    exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo hδ' hY 𝔬' oS hg R
  have hd₁ :=
    signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_of_finrank_eq_one hX hY
      𝔬 𝔬' hf hg hsq (finrank_self ℝ) (finrank_self ℝ) α
  have hd₂ := signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_of_finrank_eq_one
    hX hY 𝔬 𝔬' hf hg hsq (finrank_self ℝ) (finrank_self ℝ) β
  intro st
  refine ⟨(st.1 * 𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' 0)) •
      ⟨_, LinearMap.mem_ker.2 hd₁⟩ +
    (st.2 * 𝔬.augmentationSign (circleCosTwoMinCrit δ r 0)) • ⟨_, LinearMap.mem_ker.2 hd₂⟩, ?_⟩
  rw [map_add, map_smul, map_smul, LinearMap.comp_apply, LinearMap.comp_apply,
    Submodule.subtype_apply, Submodule.subtype_apply, signedMorseCochainEvalCircleCosTwo_apply,
    signedMorseCochainEvalCircleCosTwo_apply,
    apply_signedMorseCochainCrossProduct_unit_right_circleCosTwo hX hY 𝔬 𝔬' hf hg hδ oS α hα,
    apply_signedMorseCochainCrossProduct_unit_left_circleCosTwo hX hY 𝔬 𝔬' hf hg hδ' oS β hβ]
  exact smul_mk_zero_add_smul_zero_mk
    (𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0))
    (𝔬'.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ' r' 0)) st

variable (hX hY 𝔬 𝔬' hf hg R) in
/-- **The integral Morse cohomology of the two-torus in degree one is `R × R`.** For the separated
sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` on `T = S¹ × S¹`, with `δ, δ' > 0`,
arbitrary adapted pseudo-gradients and orientation data, and coefficients in a commutative ring
`R`, evaluation on the cycles `[S¹] ⊗ q'₀` and `q₀ ⊗ [S¹]`, for the minima `q₀`, `q'₀` and the
fundamental chains for an orientation `oS` of the circle, is an isomorphism `H¹(T; R) ≃ R × R`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyOneEquivCircleCosTwo_homologyπ`). -/
noncomputable def signedMorseCohomologyOneEquivCircleCosTwo (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homology 1 ≃ₗ[R] R × R :=
  HomologicalComplex.homologyLinearEquivOfSurjective _ (m := 2) (by simp) (p := 0) (by simp)
    (signedMorseCochainEvalCircleCosTwo hX hY 𝔬 𝔬' hf hg hsq oS ∘ₗ Submodule.subtype _)
    (surjective_signedMorseCochainEvalCircleCosTwo_comp_subtype hX hY 𝔬 𝔬' hf hg hsq hδ hδ' oS)
    fun z ↦ by
      rw [LinearMap.comp_apply, Submodule.subtype_apply, signedMorseCochainEvalCircleCosTwo_apply,
        Prod.mk_eq_zero, mem_range_signedMorseCochainComplex_d_zero_one_prod_circleCosTwo_iff hX hY
          𝔬 𝔬' hf hg hsq hδ hδ' oS (LinearMap.mem_ker.1 z.property)]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The isomorphism `H¹(T; R) ≃ R × R` is evaluation on `[S¹] ⊗ q'₀` and `q₀ ⊗ [S¹]`**: it sends
the class of a cocycle `z` of degree one to the values on these two cycles of its extension to all
Morse chains. -/
@[simp]
theorem signedMorseCohomologyOneEquivCircleCosTwo_homologyπ (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (z : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).cycles 1) :
    signedMorseCohomologyOneEquivCircleCosTwo hX hY 𝔬 𝔬' hf hg R hsq hδ hδ' oS
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 1).hom z) =
      (signedMorseCochainExtension _ R 1
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 1).hom z)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            Finsupp.single (circleCosTwoMinCrit δ' r' 0) 1)),
      signedMorseCochainExtension _ R 1
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 1).hom z)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (Finsupp.single (circleCosTwoMinCrit δ r 0) 1 ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R))) := by
  rw [← HomologicalComplex.moduleCatKerHomologyClass_moduleCatCyclesToKer _ (m := 2) (by simp),
    signedMorseCohomologyOneEquivCircleCosTwo,
    HomologicalComplex.homologyLinearEquivOfSurjective_moduleCatKerHomologyClass,
    LinearMap.comp_apply, Submodule.subtype_apply,
    HomologicalComplex.coe_moduleCatCyclesToKer, signedMorseCochainEvalCircleCosTwo_apply]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The class `[α × ε']` under `H¹(T; R) ≃ R × R`.** For a cochain `α` of degree one of the
first factor whose extension takes the value `1` on the fundamental chain `[S¹]` for an orientation
`oS` of the circle, and the unit cocycle `ε'` of the second factor, the class of a cocycle `z`
equal to `α × ε'` goes to `(ε'(q'₀), 0)`, where `ε'(q'₀) = ±1` is the augmentation sign of the
minimum `q'₀`. -/
theorem signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_right (hδ : 0 < δ)
    (hδ' : 0 < δ') (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (α : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα : signedMorseCochainExtension _ R 1 α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (z : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).cycles 1)
    (hz : (((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 1).hom z =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 1 0 1 rfl α
          (𝔬'.signedMorseCochainUnit R)) :
    signedMorseCohomologyOneEquivCircleCosTwo hX hY 𝔬 𝔬' hf hg R hsq hδ hδ' oS
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 1).hom z) =
      ((𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' 0) : R), 0) := by
  rw [signedMorseCohomologyOneEquivCircleCosTwo_homologyπ, hz,
    apply_signedMorseCochainCrossProduct_unit_right_circleCosTwo hX hY 𝔬 𝔬' hf hg hδ oS α hα]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The class `[ε × β]` under `H¹(T; R) ≃ R × R`.** For the unit cocycle `ε` of the first factor
and a cochain `β` of degree one of the second whose extension takes the value `1` on the
fundamental chain `[S¹]` for an orientation `oS` of the circle, the class of a cocycle `z` equal to
`ε × β` goes to `(0, ε(q₀))`, where `ε(q₀) = ±1` is the augmentation sign of the minimum `q₀`. -/
theorem signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_left (hδ : 0 < δ)
    (hδ' : 0 < δ') (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (β : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hβ : signedMorseCochainExtension _ R 1 β (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1)
    (z : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).cycles 1)
    (hz : (((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 1).hom z =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) β) :
    signedMorseCohomologyOneEquivCircleCosTwo hX hY 𝔬 𝔬' hf hg R hsq hδ hδ' oS
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 1).hom z) =
      (0, (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R)) := by
  rw [signedMorseCohomologyOneEquivCircleCosTwo_homologyπ, hz,
    apply_signedMorseCochainCrossProduct_unit_left_circleCosTwo hX hY 𝔬 𝔬' hf hg hδ' oS β hβ]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The classes `[α × ε']` and `[ε × β]` span the integral Morse cohomology of the two-torus in
degree one.** For the separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` on
`T = S¹ × S¹`, with `δ, δ' > 0`, arbitrary adapted pseudo-gradients and orientation data, let `α`
and `β` be cochains of degree one of the two factors whose extensions take the value `1` on the
fundamental chains for an orientation `oS` of the circle. Then the classes of the cocycles
`α × ε'` and `ε × β`, for the unit cocycles `ε` and `ε'` of the factors, span `H¹(T; R)`: under
`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyOneEquivCircleCosTwo` they go to `(±1, 0)` and
`(0, ±1)`. -/
theorem span_homologyπ_circleCosTwo_eq_top (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (α : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα : signedMorseCochainExtension _ R 1 α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (β : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hβ : signedMorseCochainExtension _ R 1 β (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1)
    (z₁ z₂ : ((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).cycles 1)
    (hz₁ : (((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 1).hom z₁ =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 1 0 1 rfl α
          (𝔬'.signedMorseCochainUnit R))
    (hz₂ : (((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 1).hom z₂ =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) β) :
    Submodule.span R {(((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 1).hom z₁,
      (((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 1).hom z₂} = ⊤ := by
  set e := signedMorseCohomologyOneEquivCircleCosTwo hX hY 𝔬 𝔬' hf hg R hsq hδ hδ' oS
  -- A class `x` with `e x = (s, t)` is `(s ε'(q'₀)) [α × ε'] + (t ε(q₀)) [ε × β]`.
  refine Submodule.eq_top_iff'.2 fun x ↦ Submodule.mem_span_pair.2
    ⟨(e x).1 * 𝔬'.augmentationSign (circleCosTwoMinCrit δ' r' 0),
      (e x).2 * 𝔬.augmentationSign (circleCosTwoMinCrit δ r 0), e.injective ?_⟩
  rw [map_add, map_smul, map_smul,
    signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_right hX hY 𝔬 𝔬' hf hg
      hsq hδ hδ' oS α hα z₁ hz₁,
    signedMorseCohomologyOneEquivCircleCosTwo_homologyπ_crossProduct_unit_left hX hY 𝔬 𝔬' hf hg
      hsq hδ hδ' oS β hβ z₂ hz₂]
  exact smul_mk_zero_add_smul_zero_mk
    (𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0))
    (𝔬'.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ' r' 0)) (e x)

end IsAdaptedPseudoGradient

end TauCeti

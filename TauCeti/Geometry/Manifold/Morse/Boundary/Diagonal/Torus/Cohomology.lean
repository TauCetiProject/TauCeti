/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.SignedCohomology
public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus
public import TauCeti.Geometry.Manifold.Morse.Boundary.Prod.Cohomology

/-!
# The integral Morse cohomology ring of the two-torus

On the two-torus `T = S¹ × S¹`, with `S¹ = ℝ ⧸ 2πℤ`, this file computes the top Morse cohomology
`H²(T; R)` and the integral Morse cup products of the classes of degree one built from the
factors. The cup products are those of the Morse data of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus`, which evaluates them on the chain `[T]`
at the level of cochains; here they become relations between cohomology classes, with coefficients
in any commutative ring `R`.

**The top cohomology.** Let `f = δ cos (2 (θ - r))` and `g = δ' cos (2 (θ' - r'))` with
`δ, δ' > 0` (`TauCeti.circleCosTwo`), with arbitrary adapted pseudo-gradients and orientation data,
and let `[T]` be the cross product of the fundamental chains of the two circles. On the circle, a
linear form `α` of degree one on the Morse chains that vanishes on the fundamental chain `[S¹]` is a
coboundary `η ∘ ∂` with `η` of degree zero
(`TauCeti.IsAdaptedPseudoGradient.exists_eq_comp_signedMorseBoundary_circleCosTwo`): the two maxima
`p₀`, `p₁` are joined to the minimum `q₀` by trajectories whose signs `c₀`, `c₁` satisfy
`σ₀ c₀ + σ₁ c₁ = 0`, the coefficient of `q₀` in `∂ [S¹] = 0`, where `σⱼ` are the fundamental signs.
On the torus, a form of degree two is a combination of the cross products of the duals of the
maxima of the two factors. Writing each factor as a multiple of a fixed form plus a coboundary and
using the Leibniz rule for the cross product
(`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.morseCrossProduct_comp_signedMorseBoundary`), a form
of degree two on `T` vanishing on `[T]` is a coboundary
(`TauCeti.IsAdaptedPseudoGradient.exists_eq_comp_signedMorseBoundary_prod_circleCosTwo`). Since
`[T]` is a cycle, a cochain of degree two of the integral Morse cochain complex of `f ⊞ g` is a
coboundary exactly when it vanishes on `[T]`
(`TauCeti.IsAdaptedPseudoGradient.mem_range_signedMorseCochainComplex_d_prod_circleCosTwo_iff`), and
evaluation on `[T]` is an isomorphism

`H²(f ⊞ g; R) ≃ R`

(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyTwoEquivCircleCosTwo`).

**Classes of degree one.** For a cochain `a` of degree one of `f` and the unit cocycle `ε'` of `g`
(`TauCeti.MorseOrientation.signedMorseCochainUnit`), the cross product `a × ε'` is a cocycle of
degree one of `f ⊞ g`, and so is `ε × b` for the unit cocycle `ε` of `f` and a cochain `b` of
degree one of `g`. They are the Morse counterparts of the classes of degree one pulled back from
the two factors.

**The cup products.** Take the root `f ⊞ f`, the first leaf `f ⊞ f'` and the second leaf `f' ⊞ f`
of `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus`, with `f = cos 2θ` and
`f' = cos (2θ - π / 2)`. For cochains of degree one taking the value `1` on the fundamental chains,
let `a = α × ε'` and `b' = ε × β'` be the cocycles of the first leaf and `a' = α' × ε` and
`b = ε' × β` those of the second. Under the isomorphism `H²(f ⊞ f; R) ≃ R`,

`[a] ∪ [b] ↦ 1`, `[b'] ∪ [a'] ↦ -1`, `[a] ∪ [a'] = 0`, `[b'] ∪ [b] = 0`.

These are the relations of the exterior algebra over `R` on two generators of degree one: the
product of the two generators spans the top degree, exchanging them changes the sign, and each
squares to zero. In particular `[a]` and `[b']` are linearly independent in `H¹(f ⊞ f'; R)`, since
their products with `[b]` and `[a']` form the matrix `[[1, 0], [0, -1]]`. That `[a]` and `[b']`
span `H¹`, and the identification of the Morse cohomologies of the three Morse data with each other
and with the singular cohomology of `T`, so that the two classes of each leaf become the same
generators, are not proved here.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_eq_comp_signedMorseBoundary_circleCosTwo`: a form of degree one on the circle vanishing
  on `[S¹]` is a coboundary.
* `exists_eq_comp_signedMorseBoundary_prod_circleCosTwo`: a form of degree two on the torus
  vanishing on `[T]` is a coboundary.
* `mem_range_signedMorseCochainComplex_d_prod_circleCosTwo_iff`: the coboundaries of degree two of
  the torus are the cochains vanishing on `[T]`.
* `signedMorseCohomologyTwoEquivCircleCosTwo`,
  `signedMorseCohomologyTwoEquivCircleCosTwo_homologyπ`: `H²(T; R) ≃ R` by evaluation on `[T]`.
* `signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_circleCosTwo`,
  `signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_circleCosTwo`: the
  cocycles `a × ε'` and `ε × b` of degree one.
* `signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_fst_snd`,
  `signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_snd_fst`,
  `signedMorseCohomologyCupProduct_homologyπ_circleCosTwo_fst_fst`,
  `signedMorseCohomologyCupProduct_homologyπ_circleCosTwo_snd_snd`: the four cup products.
* `linearIndependent_homologyπ_circleCosTwo`: `[a]` and `[b']` are linearly independent.

## References

* S. Mescher, *Perturbed gradient flow trees and A∞-algebra structures in Morse cohomology*,
  arXiv:1611.07916, §§1–5 (the cup product from Y-flow lines of three Morse functions).
* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the Morse complex of a product, and Morse cohomology).
-/

public section

open CategoryTheory Limits Module
open scoped Manifold ContDiff Real TensorProduct

namespace TauCeti

local instance morseTorusCohomologyTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable {δ δ' r r' : ℝ} {X Y : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-! ### Forms of top degree on the circle -/

/-- The fundamental chain of the circle is `σ₀ p₀ + σ₁ p₁`, for the fundamental signs `σⱼ` of the
two maxima `pⱼ`: the minima have index `0`. -/
private theorem signedMorseFundamentalChain_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [Ring R] :
    hX.signedMorseFundamentalChain 𝔬 oS hf R =
      Finsupp.single (circleCosTwoMaxCrit δ r 0)
          (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) +
        Finsupp.single (circleCosTwoMaxCrit δ r 1)
          (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 1) : R) := by
  ext x
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · fin_cases j <;> simp
  · rw [signedMorseFundamentalChain_apply, fundamentalSign_of_morseIndex_ne (by
      rw [manifoldMorseIndex_circleCosTwoMinCrit hδ, finrank_self]; exact zero_ne_one)]
    simp

/-- The boundary coefficients from the two maxima of the circle to a minimum are signs. -/
private theorem signedMorseBoundaryCoeff_mul_self_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) {R : Type*} [CommRing R] (i j : Fin 2) :
    (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) : R) *
      hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) =
        1 := by
  have hε := fundamentalSign_mul_self (R := R) (hX := hX) (𝔬 := 𝔬)
    (oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
    (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hη := 𝔬.augmentationSign_mul_self (R := R) (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  rw [signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬 i j]
  split_ifs <;> push_cast <;>
    linear_combination hη + (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R) ^ 2 * hε

/-- The boundary coefficients `cⱼ` from the two maxima `pⱼ` of the circle to the minimum `q₀`
satisfy `σ₀ c₀ + σ₁ c₁ = 0`, for the fundamental signs `σⱼ`: this is the coefficient of `q₀` in
the boundary of the fundamental cycle. -/
private theorem fundamentalSign_mul_signedMorseBoundaryCoeff_add_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [Ring R] :
    (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) *
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r 0) (circleCosTwoMinCrit δ r 0) +
      (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 1) : R) *
        hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r 1) (circleCosTwoMinCrit δ r 0) =
      0 := by
  have h := congrArg (· (circleCosTwoMinCrit δ r 0))
    (IsMorseSmale.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬) (oM := oS) hf (R := R)
      (hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)))
  simpa [signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R,
    signedMorseBoundary_single_apply] using h

/-- **Forms of degree one vanishing on the fundamental chain are coboundaries on the circle.** For
`δ > 0`, every adapted pseudo-gradient of `θ ↦ δ cos (2 (θ - r))`, all orientation data and every
orientation `oS` of the circle, a linear form `α` of degree one on the Morse chains with
coefficients in a commutative ring `R`, vanishing on the fundamental chain `[S¹]`, is the
coboundary `η ∘ ∂` of a linear form `η` of degree zero. -/
theorem exists_eq_comp_signedMorseBoundary_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) {R : Type*} [CommRing R]
    {α : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    (hα : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → α (Finsupp.single p 1) = 0)
    (hα₀ : α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 0) :
    ∃ η : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R,
      (∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 0 → η (Finsupp.single p 1) = 0) ∧
      α = η ∘ₗ hX.signedMorseBoundary 𝔬 hf R := by
  classical
  set q₀ := circleCosTwoMinCrit δ r 0
  set σ : Fin 2 → R := fun j ↦ (hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r j) : R)
  set c : Fin 2 → R := fun j ↦ (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) q₀ : R)
  set a : Fin 2 → R := fun j ↦ α (Finsupp.single (circleCosTwoMaxCrit δ r j) 1)
  have hσ (j : Fin 2) : σ j * σ j = 1 :=
    fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hc (j : Fin 2) : c j * c j = 1 := signedMorseBoundaryCoeff_mul_self_circleCosTwo hδ hX 𝔬 0 j
  have hS := signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 oS hf R
  -- Since `[S¹]` is a cycle, `σ₀ c₀ + σ₁ c₁ = 0`.
  have hcyc : σ 0 * c 0 + σ 1 * c 1 = 0 :=
    fundamentalSign_mul_signedMorseBoundaryCoeff_add_circleCosTwo hδ hX 𝔬 oS hf R
  have hlin (p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) (s : R) :
      α (Finsupp.single p s) = s * α (Finsupp.single p 1) := by
    have h := map_smul α s (Finsupp.single p 1)
    rwa [Finsupp.smul_single_one, smul_eq_mul] at h
  have hα₀' : σ 0 * a 0 + σ 1 * a 1 = 0 := by
    rwa [hS, map_add, hlin _ (σ 0), hlin _ (σ 1)] at hα₀
  refine ⟨(a 1 * c 1) • Finsupp.lapply q₀, fun p hp ↦ ?_, Finsupp.lhom_ext fun x b ↦ ?_⟩
  · have hpq : p ≠ q₀ := by
      rintro rfl
      exact hp (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0)
    simp [hpq]
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x
  · rw [hlin]
    simp only [LinearMap.comp_apply, LinearMap.smul_apply, Finsupp.lapply_apply,
      signedMorseBoundary_single_apply, smul_eq_mul]
    -- The values at `p₀` and `p₁`, with `σ₀ a₀ + σ₁ a₁ = 0` and `σ₀ c₀ + σ₁ c₁ = 0`; `change`
    -- folds the values into the local abbreviations `a` and `c`.
    match j with
    | 0 =>
      change b * a 0 = a 1 * c 1 * (b * c 0)
      linear_combination b * (σ 0 * hα₀' - a 1 * σ 0 * c 1 * hcyc + a 1 * σ 0 * σ 1 * hc 1 +
        a 1 * c 0 * c 1 * hσ 0 - a 0 * hσ 0)
    | 1 =>
      change b * a 1 = a 1 * c 1 * (b * c 1)
      linear_combination -(b * a 1 * hc 1)
  · have hx : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) (circleCosTwoMinCrit δ r j) = 0 :=
      manifoldMorseIndex_circleCosTwoMinCrit hδ r j
    have hcoeff : hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMinCrit δ r j) q₀ = 0 :=
      signedMorseBoundaryCoeff_eq_zero_of_morseIndex_ne_add_one (by
        rw [hx, manifoldMorseIndex_circleCosTwoMinCrit hδ]; exact zero_ne_one)
    rw [hlin, hα _ (by rw [hx]; exact zero_ne_one)]
    simp [hcoeff]

/-- A linear form of degree one on the Morse chains of the circle kills boundaries, since the
circle has no critical point of index two. -/
private theorem comp_signedMorseBoundary_eq_zero_circleCosTwo
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    {R : Type*} [CommRing R] {β : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    (hβ : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → β (Finsupp.single p 1) = 0) :
    β ∘ₗ hX.signedMorseBoundary 𝔬 hf R = 0 := by
  rw [← signedMorseCochainExtension_signedMorseCochainRestriction 1 hβ,
    signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff]
  have : IsEmpty {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1 + 1} :=
    ⟨fun p ↦ by
      have h := manifoldMorseIndex_le_finrank (I := 𝓘(ℝ)) (f := circleCosTwo δ r) (x := p.val.val)
      rw [p.property, finrank_self] at h
      omega⟩
  exact LinearMap.ext fun c ↦ by rw [Subsingleton.elim c 0, map_zero, LinearMap.zero_apply]

/-- The dual form of a maximum of the circle has degree one. -/
private theorem lapply_circleCosTwoMaxCrit_single_eq_zero (hδ : 0 < δ) {R : Type*} [CommRing R]
    (i : Fin 2) {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)}
    (hp : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1) :
    Finsupp.lapply (R := R) (M := R) (circleCosTwoMaxCrit δ r i) (Finsupp.single p 1) = 0 := by
  have hne : circleCosTwoMaxCrit δ r i ≠ p := by
    rintro rfl
    exact hp (manifoldMorseIndex_circleCosTwoMaxCrit hδ r i)
  simp [hne.symm]

/-- The circle carries a linear form of degree one taking the value `1` on the fundamental chain:
the dual of the maximum `p₀` weighted by its fundamental sign. -/
private theorem exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [CommRing R] :
    ∃ u : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R,
      (∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → u (Finsupp.single p 1) = 0) ∧
      u (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1 := by
  refine ⟨(hX.fundamentalSign 𝔬 oS (circleCosTwoMaxCrit δ r 0) : R) •
    Finsupp.lapply (circleCosTwoMaxCrit δ r 0), fun p hp ↦ ?_, ?_⟩
  · rw [LinearMap.smul_apply, lapply_circleCosTwoMaxCrit_single_eq_zero hδ 0 hp, smul_zero]
  · simp [fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r 0)]

/-- The circle carries an integral Morse cochain of degree one whose extension takes the value `1`
on the fundamental chain. -/
private theorem exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo (hδ : 0 < δ)
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X)
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (R : Type*) [CommRing R] :
    ∃ a : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R,
      signedMorseCochainExtension _ R 1 a (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1 := by
  obtain ⟨u, hu, hu₁⟩ :=
    exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo hδ hX 𝔬 oS hf R
  exact ⟨signedMorseCochainRestriction _ R 1 u, by
    rw [signedMorseCochainExtension_signedMorseCochainRestriction 1 hu, hu₁]⟩

/-! ### Forms of top degree on the two-torus -/

section Torus

variable {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {hY : IsAdaptedPseudoGradient (circleCosTwo δ' r') Y}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X} {𝔬' : MorseOrientation (circleCosTwo δ' r') Y}
  {oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))}
  {hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)} {hg : IsMorse 𝓘(ℝ) (circleCosTwo δ' r')}
  {R : Type*} [CommRing R]

/-- The cross product of two forms of degree one on the circles is, modulo coboundaries of the
torus, the product of their values on the fundamental chains times the cross product of two forms
taking the value `1` there. -/
private theorem morseCrossProduct_sub_smul_mem_range_lcomp (hδ : 0 < δ) (hδ' : 0 < δ')
    {α u : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    {β u' : (criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) →ₗ[R] R}
    (hα : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → α (Finsupp.single p 1) = 0)
    (hu : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → u (Finsupp.single p 1) = 0)
    (hβ : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q ≠ 1 → β (Finsupp.single q 1) = 0)
    (hu' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q ≠ 1 → u' (Finsupp.single q 1) = 0)
    (hu₁ : u (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (hu'₁ : u' (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1) :
    morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable α β -
        (α (hX.signedMorseFundamentalChain 𝔬 oS hf R) *
          β (hY.signedMorseFundamentalChain 𝔬' oS hg R)) •
          morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable u u' ∈
      LinearMap.range (LinearMap.lcomp R R ((hX.prod hY).signedMorseBoundary
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R)) := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  set a := α (hX.signedMorseFundamentalChain 𝔬 oS hf R)
  set b := β (hY.signedMorseFundamentalChain 𝔬' oS hg R)
  -- Write `α = a u + η ∘ ∂` and `β = b u' + η' ∘ ∂'` with `η`, `η'` of degree zero.
  obtain ⟨η, hη, hαη⟩ := exists_eq_comp_signedMorseBoundary_circleCosTwo hδ hX 𝔬 oS hf
    (α := α - a • u) (fun p hp ↦ by simp [hα p hp, hu p hp]) (by simp [a, hu₁])
  obtain ⟨η', -, hβη'⟩ := exists_eq_comp_signedMorseBoundary_circleCosTwo hδ' hY 𝔬' oS hg
    (α := β - b • u') (fun q hq ↦ by simp [hβ q hq, hu' q hq]) (by simp [b, hu'₁])
  -- The Leibniz rule, with `β ∘ ∂' = 0` and `u ∘ ∂ = 0` in top degree.
  have h₀ := hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (k := 0) hη β
  have h₁ := hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (k := 1) hu η'
  rw [comp_signedMorseBoundary_eq_zero_circleCosTwo hY 𝔬' hg hβ, map_zero, smul_zero,
    add_zero] at h₀
  rw [comp_signedMorseBoundary_eq_zero_circleCosTwo hX 𝔬 hf hu, map_zero, LinearMap.zero_apply,
    zero_add] at h₁
  refine ⟨morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable η β -
    a • morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable u η', ?_⟩
  rw [LinearMap.lcomp_apply', LinearMap.sub_comp, LinearMap.smul_comp, h₀, h₁, ← hαη, ← hβη']
  simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply]
  module

/-- A linear form of degree two on the Morse chains of the torus is determined by its values at the
four critical points `(p_i, p'_j)` of index two, pairs of maxima: it is the sum of these values
times the cross products of the dual forms of `p_i` and `p'_j`. -/
private theorem eq_sum_smul_morseCrossProduct_lapply (hδ : 0 < δ) (hδ' : 0 < δ')
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 2 → Φ (Finsupp.single P 1) = 0) :
    Φ = ∑ i : Fin 2, ∑ j : Fin 2,
      Φ (Finsupp.single ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable
          hY.mdifferentiable).symm (circleCosTwoMaxCrit δ r i, circleCosTwoMaxCrit δ' r' j)) 1) •
        morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
          (Finsupp.lapply (circleCosTwoMaxCrit δ r i))
          (Finsupp.lapply (circleCosTwoMaxCrit δ' r' j)) := by
  classical
  refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨x, y⟩, rfl⟩ :=
    (criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable hY.mdifferentiable).symm.surjective
      P
  have hind := manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
    (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
    ((isMorse_circleCosTwo hδ.ne' r).contMDiff.of_le (by norm_num))
    ((isMorse_circleCosTwo hδ'.ne' r').contMDiff.of_le (by norm_num)) x y
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Fin.sum_univ_two]
  obtain ⟨i, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r x <;>
    obtain ⟨j, rfl | rfl⟩ :=
      exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ'.ne' r' y
  · fin_cases i <;> fin_cases j <;> simp
  · rw [hΦ _ (by rw [hind, manifoldMorseIndex_circleCosTwoMaxCrit hδ,
      manifoldMorseIndex_circleCosTwoMinCrit hδ']; decide)]
    simp
  · rw [hΦ _ (by rw [hind, manifoldMorseIndex_circleCosTwoMinCrit hδ,
      manifoldMorseIndex_circleCosTwoMaxCrit hδ']; decide)]
    simp
  · rw [hΦ _ (by rw [hind, manifoldMorseIndex_circleCosTwoMinCrit hδ,
      manifoldMorseIndex_circleCosTwoMinCrit hδ']; decide)]
    simp

/-- The cross product `[T]` of the fundamental chains of the two circles is a cycle of the torus. -/
private theorem signedMorseBoundary_morseChainProdEquiv_symm_tmul_circleCosTwo :
    (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R)) = 0 := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  apply (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).injective
  have h := LinearMap.congr_fun (hXs.morseChainProdEquiv_comp_signedMorseBoundary hf hg 𝔬 𝔬' hYs R)
    ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ hY.signedMorseFundamentalChain 𝔬' oS hg R))
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply,
    LinearMap.add_apply, LinearMap.rTensor_tmul, TensorProduct.map_tmul] at h
  rw [h, hXs.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬) (oM := oS) hf,
    hYs.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬') (oM := oS) hg,
    TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero, map_zero]

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **Forms of degree two vanishing on the fundamental chain are coboundaries on the two-torus.**
On `T = S¹ × S¹`, with the separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` for
`δ, δ' > 0`, arbitrary adapted pseudo-gradients `X` and `Y`, arbitrary orientation data and the
product data, a linear form `Φ` of degree two on the Morse chains with coefficients in a
commutative ring `R` is the coboundary `Ψ ∘ ∂` of a linear form `Ψ` as soon as it vanishes on the
cross product `[T]` of the fundamental chains of the two circles, for an orientation `oS` of the
circle. -/
theorem exists_eq_comp_signedMorseBoundary_prod_circleCosTwo (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 2 → Φ (Finsupp.single P 1) = 0)
    (hΦ₀ : Φ ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
      (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ hY.signedMorseFundamentalChain 𝔬' oS hg R)) =
        0) :
    ∃ Ψ : (criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd) →₀ R) →ₗ[R] R,
      Φ = Ψ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R := by
  set T := (morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
    (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ hY.signedMorseFundamentalChain 𝔬' oS hg R)
  set B := LinearMap.range (LinearMap.lcomp R R ((hX.prod hY).signedMorseBoundary
    (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R))
  -- Coboundaries vanish on the cycle `[T]`.
  have hB : ∀ Ψ ∈ B, Ψ T = 0 := by
    rintro _ ⟨Ψ, rfl⟩
    rw [LinearMap.lcomp_apply', LinearMap.comp_apply,
      signedMorseBoundary_morseChainProdEquiv_symm_tmul_circleCosTwo, map_zero]
  -- Forms `u`, `u'` of degree one taking the value `1` on the fundamental chains.
  obtain ⟨u, hu, hu₁⟩ :=
    exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo hδ hX 𝔬 oS hf R
  obtain ⟨u', hu', hu'₁⟩ :=
    exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo hδ' hY 𝔬' oS hg R
  set w := morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable u u'
  set s : Fin 2 → Fin 2 → R := fun i j ↦
    Finsupp.lapply (R := R) (M := R) (circleCosTwoMaxCrit δ r i)
        (hX.signedMorseFundamentalChain 𝔬 oS hf R) *
      Finsupp.lapply (R := R) (M := R) (circleCosTwoMaxCrit δ' r' j)
        (hY.signedMorseFundamentalChain 𝔬' oS hg R)
  set t := ∑ i : Fin 2, ∑ j : Fin 2, Φ (Finsupp.single
    ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable hY.mdifferentiable).symm
      (circleCosTwoMaxCrit δ r i, circleCosTwoMaxCrit δ' r' j)) 1) * s i j
  -- Modulo coboundaries, `Φ` is the multiple `t w` of `w = u × u'`.
  have hmem : Φ - t • w ∈ B := by
    have hdecomp := eq_sum_smul_morseCrossProduct_lapply (R := R) (hX := hX) (hY := hY) hδ hδ' hΦ
    have heq : Φ - t • w = ∑ i : Fin 2, ∑ j : Fin 2, Φ (Finsupp.single
        ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable hY.mdifferentiable).symm
          (circleCosTwoMaxCrit δ r i, circleCosTwoMaxCrit δ' r' j)) 1) •
        (morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
          (Finsupp.lapply (circleCosTwoMaxCrit δ r i))
          (Finsupp.lapply (circleCosTwoMaxCrit δ' r' j)) - s i j • w) := by
      conv_lhs => rw [hdecomp]
      simp only [smul_sub, Finset.sum_sub_distrib, smul_smul, t, Finset.sum_smul]
    rw [heq]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _
      (morseCrossProduct_sub_smul_mem_range_lcomp hδ hδ'
        (fun _ ↦ lapply_circleCosTwoMaxCrit_single_eq_zero hδ i) hu
        (fun _ ↦ lapply_circleCosTwoMaxCrit_single_eq_zero hδ' j) hu' hu₁ hu'₁)
  -- Evaluating on `[T]`, where `w` takes the value `1`, gives `t = Φ [T] = 0`.
  have ht : t = 0 := by simpa [w, T, hu₁, hu'₁, hΦ₀] using hB _ hmem
  obtain ⟨Ψ, hΨ⟩ : Φ ∈ B := by simpa [ht] using hmem
  exact ⟨Ψ, hΨ.symm⟩

/-! ### The integral Morse cohomology of the two-torus in degree two -/

variable (hsq : (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ ∘ₗ
  (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ = 0)

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The coboundaries of degree two of the two-torus.** For the integral Morse cochain complex of
the separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` on `T = S¹ × S¹`, with
`δ, δ' > 0` and coefficients in a commutative ring `R`, a cochain `c` of degree two is a
coboundary exactly when its extension to all Morse chains vanishes on the cross product `[T]` of
the fundamental chains of the two circles. -/
theorem mem_range_signedMorseCochainComplex_d_prod_circleCosTwo_iff (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (c : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).X 2) :
    c ∈ LinearMap.range (((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 1 2).hom ↔
      signedMorseCochainExtension _ R 2 c
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R)) = 0 := by
  constructor
  · -- The extension of `δy = y ∘ ∂` is the extension of `y` composed with `∂`, and `∂ [T] = 0`.
    rintro ⟨y, rfl⟩
    have key : signedMorseCochainExtension _ R 2
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 1 2).hom y) =
        signedMorseCochainExtension _ R 1 y ∘ₗ (hX.prod hY).signedMorseBoundary
          (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R :=
      (congrArg _ (signedMorseCochainComplex_d_apply hsq 1 y)).trans
        (signedMorseCochainExtension_comp_signedMorseBoundaryAt (hX := hX.prod hY)
          (𝔬 := 𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf := hf.comp_fst_add_comp_snd_chartedSpaceProd hg) 1 y)
    rw [key, LinearMap.comp_apply, signedMorseBoundary_morseChainProdEquiv_symm_tmul_circleCosTwo,
      map_zero]
  · -- A form of degree two vanishing on `[T]` is `Ψ ∘ ∂`, whose restriction is a coboundary.
    intro h
    obtain ⟨Ψ, hΨ⟩ := exists_eq_comp_signedMorseBoundary_prod_circleCosTwo hX hY 𝔬 𝔬' hf hg hδ hδ'
      oS (Φ := signedMorseCochainExtension _ R 2 c)
      (fun P hP ↦ signedMorseCochainExtension_single_of_ne _ c hP 1) h
    have hc := signedMorseCochainRestriction_signedMorseCochainExtension (R := R) 2 c
    rw [hΨ] at hc
    rw [← hc]
    exact signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range hsq 2 Ψ

variable (hX hY 𝔬 𝔬' hf hg) in
/-- Evaluation on `[T]` of the integral Morse cohomology of the two-torus in degree two: the class
of a cocycle `c` goes to the value of its extension on `[T]`, which vanishes on coboundaries. -/
private noncomputable def signedMorseCohomologyTwoEvalCircleCosTwo (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homology 2 →ₗ[R] R :=
  (CokernelCofork.IsColimit.desc' (((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyIsCokernel 1 2 (by simp))
    (ModuleCat.ofHom ((LinearMap.applyₗ ((morseChainProdEquiv _ _ R hX.mdifferentiable
        hY.mdifferentiable).symm (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
          hY.signedMorseFundamentalChain 𝔬' oS hg R)) ∘ₗ signedMorseCochainExtension _ R 2) ∘ₗ
      (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 2).hom)) (by
      ext y
      -- The value at the cycle `toCycles y = δy` vanishes, since `δy` is a coboundary.
      exact (mem_range_signedMorseCochainComplex_d_prod_circleCosTwo_iff hX hY 𝔬 𝔬' hf hg hsq hδ
        hδ' oS _).1
          ⟨y, (HomologicalComplex.moduleCat_iCycles_toCycles_apply _ 2 1 y).symm⟩)).val.hom

variable (hX hY 𝔬 𝔬' hf hg) in
private theorem signedMorseCohomologyTwoEvalCircleCosTwo_homologyπ (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (z : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).cycles 2) :
    signedMorseCohomologyTwoEvalCircleCosTwo hX hY 𝔬 𝔬' hf hg hsq hδ hδ' oS
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 2).hom z) =
      signedMorseCochainExtension _ R 2
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 2).hom z)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R)) :=
  ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc' _ _ _).property z

variable (hX hY 𝔬 𝔬' hf hg) in
/-- Evaluation on `[T]` is bijective on the integral Morse cohomology of the two-torus in degree
two: a class vanishing on `[T]` is the class of a coboundary, and the class of `a • (u × u')`, for
forms `u` and `u'` of degree one taking the value `1` on the fundamental chains, takes the value
`a`. -/
private theorem bijective_signedMorseCohomologyTwoEvalCircleCosTwo (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    Function.Bijective
      (signedMorseCohomologyTwoEvalCircleCosTwo (R := R) hX hY 𝔬 𝔬' hf hg hsq hδ hδ' oS) := by
  set K := (hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun a ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := K.moduleCat_homologyπ_surjective 2 x
    rw [signedMorseCohomologyTwoEvalCircleCosTwo_homologyπ hX hY 𝔬 𝔬' hf hg] at hx
    obtain ⟨y, hy⟩ := (mem_range_signedMorseCochainComplex_d_prod_circleCosTwo_iff hX hY 𝔬 𝔬' hf
      hg hsq hδ hδ' oS _).2 hx
    exact (K.moduleCat_homologyπ_eq_zero_iff_exists_d_eq (m := 1) (by simp) z).2 ⟨y, hy⟩
  obtain ⟨u, hu, hu₁⟩ :=
    exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo hδ hX 𝔬 oS hf R
  obtain ⟨u', hu', hu'₁⟩ :=
    exists_apply_signedMorseFundamentalChain_eq_one_circleCosTwo hδ' hY 𝔬' oS hg R
  have hdeg := fun (P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
      (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd))
      (hP : manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ)
      (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 1 + 1) ↦
    morseCrossProduct_apply_single_eq_zero (hf := hX.mdifferentiable) (hg := hY.mdifferentiable)
      hf hg hu hu' hP
  have hd : K.d 2 3 = 0 :=
    (isZero_signedMorseCochainComplex_X_of_finrank_lt hsq (by simp)).eq_of_tgt _ _
  set c : K.X 2 := a • signedMorseCochainRestriction _ R 2
    (morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable u u')
  have hz : (K.iCycles 2).hom (K.moduleCatCyclesMk c 3 (by simp) (by simp [hd])) = c :=
    K.iCycles_moduleCatCyclesMk _ _ _ _ _
  refine ⟨(K.homologyπ 2).hom (K.moduleCatCyclesMk c 3 (by simp) (by simp [hd])), ?_⟩
  rw [signedMorseCohomologyTwoEvalCircleCosTwo_homologyπ hX hY 𝔬 𝔬' hf hg, hz, map_smul,
    signedMorseCochainExtension_signedMorseCochainRestriction 2 hdeg, LinearMap.smul_apply,
    morseCrossProduct_apply_symm_tmul, hu₁, hu'₁, mul_one, smul_eq_mul, mul_one]

variable (hX hY 𝔬 𝔬' hf hg R) in
/-- **The integral Morse cohomology of the two-torus in degree two is `R`.** For the separated sum
of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` on `T = S¹ × S¹`, with `δ, δ' > 0`, arbitrary
adapted pseudo-gradients and orientation data, and coefficients in a commutative ring `R`,
evaluation on the cross product `[T]` of the fundamental chains of the two circles is an
isomorphism `H²(T; R) ≃ R`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyTwoEquivCircleCosTwo_homologyπ`). -/
noncomputable def signedMorseCohomologyTwoEquivCircleCosTwo (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))) :
    ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homology 2 ≃ₗ[R] R :=
  LinearEquiv.ofBijective _
    (bijective_signedMorseCohomologyTwoEvalCircleCosTwo (R := R) hX hY 𝔬 𝔬' hf hg hsq hδ hδ' oS)

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The isomorphism `H²(T; R) ≃ R` is evaluation on `[T]`**: it sends the class of a cocycle `z`
of degree two to the value on `[T]` of its extension to all Morse chains. -/
@[simp]
theorem signedMorseCohomologyTwoEquivCircleCosTwo_homologyπ (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (z : ((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).cycles 2) :
    signedMorseCohomologyTwoEquivCircleCosTwo hX hY 𝔬 𝔬' hf hg R hsq hδ hδ' oS
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 2).hom z) =
      signedMorseCochainExtension _ R 2
        ((((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).iCycles 2).hom z)
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            hY.signedMorseFundamentalChain 𝔬' oS hg R)) :=
  signedMorseCohomologyTwoEvalCircleCosTwo_homologyπ hX hY 𝔬 𝔬' hf hg hsq hδ hδ' oS z

/-! ### Cocycles of degree one of the two-torus -/

variable (hsq₁ : (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ ∘ₗ
  (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ = 0)

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **`a × ε` is a cocycle on the two-torus.** For a cochain `a` of degree one of
`δ cos (2 (θ - r))` and the unit cocycle `ε` of `δ' cos (2 (θ' - r'))`, with `δ, δ' > 0`, the cross
product `a × ε` is a cocycle of degree one of the separated sum: `a` has top degree and `ε` is a
cocycle. -/
theorem signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_circleCosTwo
    (a : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R) :
    (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq₁).d 1 2).hom
      (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 1 0 1 rfl a
        (𝔬'.signedMorseCochainUnit R)) = 0 := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  have hsqX := signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one (hX := hX)
    (𝔬 := 𝔬) (hf := hf) (R := ℤ) (finrank_self ℝ).le
  have hsqY := signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one (hX := hY)
    (𝔬 := 𝔬') (hf := hg) (R := ℤ) (finrank_self ℝ).le
  -- `δa` lies in the zero module of cochains of degree two of the circle, and `δε = 0`.
  -- There are no cochains of degree two on the circle.
  have hsub : Subsingleton (({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1 + 1} →₀ ℤ) →ₗ[ℤ] R) :=
    ModuleCat.isZero_iff_subsingleton.1
      (isZero_signedMorseCochainComplex_X_of_finrank_lt hsqX (by simp))
  refine (IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainCrossProduct hXs hYs hf hg 𝔬
    𝔬' hsqX hsqY (rfl : 1 + 0 = 1) a (𝔬'.signedMorseCochainUnit R)).trans ?_
  rw [@Subsingleton.elim _ hsub (((hX.signedMorseCochainComplex 𝔬 hf R hsqX).d 1 (1 + 1)).hom a) 0,
    LinearMap.map_zero₂, zero_add,
    IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainUnit hYs 𝔬' hg R hsqY]
  -- The zero cochain of the complex is the zero linear map, up to unfolding `ModuleCat.of`.
  exact smul_eq_zero_of_right _ (map_zero _)

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **`ε × b` is a cocycle on the two-torus.** For the unit cocycle `ε` of `δ cos (2 (θ - r))` and
a cochain `b` of degree one of `δ' cos (2 (θ' - r'))`, with `δ, δ' > 0`, the cross product `ε × b`
is a cocycle of degree one of the separated sum: `ε` is a cocycle and `b` has top degree. -/
theorem signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_circleCosTwo
    (b : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q = 1} →₀ ℤ) →ₗ[ℤ] R) :
    (((hX.prod hY).signedMorseCochainComplex (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq₁).d 1 2).hom
      (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl
        (𝔬.signedMorseCochainUnit R) b) = 0 := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  have hsqX := signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one (hX := hX)
    (𝔬 := 𝔬) (hf := hf) (R := ℤ) (finrank_self ℝ).le
  have hsqY := signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one (hX := hY)
    (𝔬 := 𝔬') (hf := hg) (R := ℤ) (finrank_self ℝ).le
  -- There are no cochains of degree two on the circle.
  have hsub : Subsingleton (({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') p = 1 + 1} →₀ ℤ) →ₗ[ℤ] R) :=
    ModuleCat.isZero_iff_subsingleton.1
      (isZero_signedMorseCochainComplex_X_of_finrank_lt hsqY (by simp))
  refine (IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainCrossProduct hXs hYs hf hg 𝔬
    𝔬' hsqX hsqY (rfl : 0 + 1 = 1) (𝔬.signedMorseCochainUnit R) b).trans ?_
  rw [@Subsingleton.elim _ hsub (((hY.signedMorseCochainComplex 𝔬' hg R hsqY).d 1 (1 + 1)).hom b) 0,
    map_zero, IsMorseSmale.signedMorseCochainComplex_d_signedMorseCochainUnit hXs 𝔬 hf R hsqX]
  simp only [smul_zero, add_zero]
  -- The zero cochain of the complex is the zero linear map, up to unfolding `ModuleCat.of`.
  exact LinearMap.map_zero₂ (signedMorseCochainCrossProduct _ _ hX.mdifferentiable
    hY.mdifferentiable R (0 + 1) 1 (0 + 1 + 1) rfl) b

end Torus

/-! ### The cup products of the classes of degree one of the two-torus -/

section CupProduct

variable {X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient (circleCosTwo 1 0) X)
  (hX' : IsAdaptedPseudoGradient (circleCosTwo 1 (π / 4)) X')
  {𝔬 : MorseOrientation (circleCosTwo 1 0) X} {𝔬' : MorseOrientation (circleCosTwo 1 (π / 4)) X'}
  {oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))} {R : Type*}
  [CommRing R] (hf : IsMorse 𝓘(ℝ) (circleCosTwo 1 0))
  (hf' : IsMorse 𝓘(ℝ) (circleCosTwo 1 (π / 4)))
  (hsq₀ : (hX.prod hX).signedMorseBoundary (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf) ℤ ∘ₗ
    (hX.prod hX).signedMorseBoundary (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf) ℤ = 0)
  (hsq₁ : (hX.prod hX').signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') ℤ ∘ₗ
    (hX.prod hX').signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') ℤ = 0)
  (hsq₂ : (hX'.prod hX).signedMorseBoundary (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) ℤ ∘ₗ
    (hX'.prod hX).signedMorseBoundary (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) ℤ = 0)

/-- The isomorphism `H²(T; R) ≃ R` evaluates the cup product of the classes of two cocycles on
`[T]`, through the cup product of their extensions to linear forms on all Morse chains. -/
private theorem signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct
    (z₁ : ((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).cycles 1)
    (z₂ : ((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).cycles 1) :
    signedMorseCohomologyTwoEquivCircleCosTwo hX hX 𝔬 𝔬 hf hf R hsq₀ one_pos one_pos oS
        (signedMorseCohomologyCupProduct (hX.prod hX) (hX.prod hX') (hX'.prod hX)
          (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
          (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R
          (signedMorseDiagonalMap_comp_signedMorseBoundary_torus hX hX' 𝔬 𝔬' R) hsq₀ hsq₁ hsq₂
          1 1 2 rfl
          ((((hX.prod hX').signedMorseCochainComplex
            (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁)
          ((((hX'.prod hX).signedMorseCochainComplex
            (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
            (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).homologyπ 1).hom z₂)) =
      (hX.prod hX).signedMorseCupProduct (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
        (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R
        (signedMorseCochainExtension _ R 1 ((((hX.prod hX').signedMorseCochainComplex
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).iCycles 1).hom z₁))
        (signedMorseCochainExtension _ R 1 ((((hX'.prod hX).signedMorseCochainComplex
          (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
          (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).iCycles 1).hom z₂))
        ((morseChainProdEquiv _ _ R hX.mdifferentiable hX.mdifferentiable).symm
          (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ
            hX.signedMorseFundamentalChain 𝔬 oS hf R)) := by
  -- The product field has its tangent spaces for the product model, so `rw` cannot rewrite the
  -- cup product of the product data; `Eq.trans` expands it.
  refine (congrArg _ (signedMorseCohomologyCupProduct_homologyπ
    (signedMorseDiagonalMap_comp_signedMorseBoundary_torus hX hX' 𝔬 𝔬' R) hsq₀ hsq₁ hsq₂ rfl z₁
      z₂)).trans ((signedMorseCohomologyTwoEquivCircleCosTwo_homologyπ hX hX 𝔬 𝔬 hf hf hsq₀
        one_pos one_pos oS _).trans ?_)
  exact congrArg (fun c ↦ signedMorseCochainExtension _ R 2 c _)
      (TauCeti.CochainComplex.iCycles_moduleCatCyclesMap₂ _ _ 1 1 2 rfl z₁ z₂) |>.trans
    (LinearMap.congr_fun (signedMorseCochainExtension_signedMorseCochainCupProduct
      (hX₀ := hX.prod hX) (hX₁ := hX.prod hX') (hX₂ := hX'.prod hX)
      (𝔬₀ := 𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
      (𝔬₁ := 𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (𝔬₂ := 𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf₁ := hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
      (hf₂ := hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) (i := 1) (j := 1) (n := 2) rfl _ _) _)

/-- The extension of the cross product `a × ε` of a cochain `a` of degree one of a circle with the
unit cocycle of the other circle is the cross product of the extension of `a` with the augmentation.
-/
private theorem signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right
    {δ r δ' r' : ℝ} {X Y : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (hY : IsAdaptedPseudoGradient (circleCosTwo δ' r') Y)
    (𝔬' : MorseOrientation (circleCosTwo δ' r') Y) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (hg : IsMorse 𝓘(ℝ) (circleCosTwo δ' r'))
    (a : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension _ R 1
        (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 1 0 1 rfl a
          (𝔬'.signedMorseCochainUnit R)) =
      morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
        (signedMorseCochainExtension _ R 1 a) (𝔬'.signedMorseAugmentation R) := by
  rw [signedMorseCochainExtension_signedMorseCochainCrossProduct hf hg,
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit]

/-- The extension of the cross product `ε × b` of the unit cocycle of a circle with a cochain `b` of
degree one of the other circle is the cross product of the augmentation with the extension of `b`.
-/
private theorem signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left
    {δ r δ' r' : ℝ} {X Y : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
    (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
    (hY : IsAdaptedPseudoGradient (circleCosTwo δ' r') Y)
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (hg : IsMorse 𝓘(ℝ) (circleCosTwo δ' r'))
    (b : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q = 1} →₀ ℤ) →ₗ[ℤ] R) :
    signedMorseCochainExtension _ R 1
        (signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) b) =
      morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
        (𝔬.signedMorseAugmentation R) (signedMorseCochainExtension _ R 1 b) := by
  rw [signedMorseCochainExtension_signedMorseCochainCrossProduct hf hg,
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit]

/-- **`[a] ∪ [b]` generates `H²` of the two-torus.** On `T = S¹ × S¹`, take the root `f ⊞ f`, the
first leaf `f ⊞ f'` and the second leaf `f' ⊞ f`, where `f = cos 2θ` and `f' = cos (2θ - π / 2)`,
with arbitrary adapted pseudo-gradients and orientation data, as in
`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_torus`. Let `α`
and `β` be cochains of degree one of `f` whose extensions take the value `1` on the fundamental
chain of the circle for an orientation `oS`. Then the integral Morse cup product of the classes of
the cocycles `a = α × ε'` of the first leaf and `b = ε' × β` of the second, for the unit cocycle
`ε'` of `f'`, is the class of `H²(f ⊞ f; R)` that evaluation on `[T]` sends to `1`
(`TauCeti.IsAdaptedPseudoGradient.signedMorseCohomologyTwoEquivCircleCosTwo`). -/
theorem signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_fst_snd
    (α β : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα : signedMorseCochainExtension _ R 1 α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (hβ : signedMorseCochainExtension _ R 1 β (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (z₁ : ((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).cycles 1)
    (hz₁ : (((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).iCycles 1).hom z₁ =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hX'.mdifferentiable R 1 0 1 rfl α
          (𝔬'.signedMorseCochainUnit R))
    (z₂ : ((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).cycles 1)
    (hz₂ : (((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).iCycles 1).hom z₂ =
        signedMorseCochainCrossProduct _ _ hX'.mdifferentiable hX.mdifferentiable R 0 1 1 rfl
          (𝔬'.signedMorseCochainUnit R) β) :
    signedMorseCohomologyTwoEquivCircleCosTwo hX hX 𝔬 𝔬 hf hf R hsq₀ one_pos one_pos oS
        (signedMorseCohomologyCupProduct (hX.prod hX) (hX.prod hX') (hX'.prod hX)
          (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
          (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R
          (signedMorseDiagonalMap_comp_signedMorseBoundary_torus hX hX' 𝔬 𝔬' R) hsq₀ hsq₁ hsq₂
          1 1 2 rfl
          ((((hX.prod hX').signedMorseCochainComplex
            (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁)
          ((((hX'.prod hX).signedMorseCochainComplex
            (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
            (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).homologyπ 1).hom z₂)) =
      1 := by
  rw [signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct hX hX' hf hf'
    hsq₀ hsq₁ hsq₂, hz₁, hz₂,
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right hX hX' 𝔬' hf hf',
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left hX' hX 𝔬' hf' hf]
  exact signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_snd hX hX' oS _ _ hα hβ

/-- **`[b'] ∪ [a'] = -([a] ∪ [b])` on the two-torus.** For the Morse data of
`signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_fst_snd`, let `α'` and
`β'` be cochains of degree one of `f' = cos (2θ - π / 2)` whose extensions take the value `1` on its
fundamental chain. Then the cup product of the classes of `b' = ε × β'` and `a' = α' × ε`, for the
unit cocycle `ε` of `f = cos 2θ`, is sent to `-1` by evaluation on `[T]`: exchanging the two classes
of degree one costs the sign `(-1) ^ (1 * 1)`. -/
theorem signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_snd_fst
    (α' β' : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα' : signedMorseCochainExtension _ R 1 α' (hX'.signedMorseFundamentalChain 𝔬' oS hf' R) = 1)
    (hβ' : signedMorseCochainExtension _ R 1 β' (hX'.signedMorseFundamentalChain 𝔬' oS hf' R) = 1)
    (z₁ : ((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).cycles 1)
    (hz₁ : (((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).iCycles 1).hom z₁ =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hX'.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) β')
    (z₂ : ((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).cycles 1)
    (hz₂ : (((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).iCycles 1).hom z₂ =
        signedMorseCochainCrossProduct _ _ hX'.mdifferentiable hX.mdifferentiable R 1 0 1 rfl α'
          (𝔬.signedMorseCochainUnit R)) :
    signedMorseCohomologyTwoEquivCircleCosTwo hX hX 𝔬 𝔬 hf hf R hsq₀ one_pos one_pos oS
        (signedMorseCohomologyCupProduct (hX.prod hX) (hX.prod hX') (hX'.prod hX)
          (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
          (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R
          (signedMorseDiagonalMap_comp_signedMorseBoundary_torus hX hX' 𝔬 𝔬' R) hsq₀ hsq₁ hsq₂
          1 1 2 rfl
          ((((hX.prod hX').signedMorseCochainComplex
            (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
            (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁)
          ((((hX'.prod hX).signedMorseCochainComplex
            (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
            (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).homologyπ 1).hom z₂)) =
      -1 := by
  rw [signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct hX hX' hf hf'
    hsq₀ hsq₁ hsq₂, hz₁, hz₂,
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left hX hX' 𝔬 hf hf',
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right hX' hX 𝔬 hf' hf]
  exact signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_fst hX hX' oS _ _
    (fun _ hr ↦ signedMorseCochainExtension_single_of_ne _ α' hr 1)
    (fun _ hq ↦ signedMorseCochainExtension_single_of_ne _ β' hq 1) hα' hβ'

/-- **`[a] ∪ [a'] = 0` on the two-torus.** For the Morse data of
`signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_fst_snd` and cochains
`α` of degree one of `f = cos 2θ` and `α'` of degree one of `f' = cos (2θ - π / 2)`, the cup product
of the classes of `a = α × ε'` and `a' = α' × ε` vanishes in `H²(f ⊞ f; R)`. -/
theorem signedMorseCohomologyCupProduct_homologyπ_circleCosTwo_fst_fst
    (α : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (α' : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (z₁ : ((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).cycles 1)
    (hz₁ : (((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).iCycles 1).hom z₁ =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hX'.mdifferentiable R 1 0 1 rfl α
          (𝔬'.signedMorseCochainUnit R))
    (z₂ : ((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).cycles 1)
    (hz₂ : (((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).iCycles 1).hom z₂ =
        signedMorseCochainCrossProduct _ _ hX'.mdifferentiable hX.mdifferentiable R 1 0 1 rfl α'
          (𝔬.signedMorseCochainUnit R)) :
    signedMorseCohomologyCupProduct (hX.prod hX) (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hf)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
        (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R
        (signedMorseDiagonalMap_comp_signedMorseBoundary_torus hX hX' 𝔬 𝔬' R) hsq₀ hsq₁ hsq₂
        1 1 2 rfl
        ((((hX.prod hX').signedMorseCochainComplex
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁)
        ((((hX'.prod hX).signedMorseCochainComplex
          (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
          (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).homologyπ 1).hom z₂) =
      0 := by
  -- `H²` is detected by evaluation on `[T]`, for any orientation of the circle.
  refine (signedMorseCohomologyTwoEquivCircleCosTwo hX hX 𝔬 𝔬 hf hf R hsq₀ one_pos one_pos
    ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))).injective ?_
  rw [map_zero, signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct hX hX'
    hf hf' hsq₀ hsq₁ hsq₂, hz₁, hz₂,
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right hX hX' 𝔬' hf hf',
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_right hX' hX 𝔬 hf' hf,
    signedMorseCupProduct_morseCrossProduct_circleCosTwo_fst_fst hX hX' _ _
      (fun _ hq ↦ signedMorseCochainExtension_single_of_ne _ α hq 1)
      (fun _ hr ↦ signedMorseCochainExtension_single_of_ne _ α' hr 1), LinearMap.zero_apply]

/-- **`[b'] ∪ [b] = 0` on the two-torus.** For the Morse data of
`signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_fst_snd` and cochains
`β'` of degree one of `f' = cos (2θ - π / 2)` and `β` of degree one of `f = cos 2θ`, the cup product
of the classes of `b' = ε × β'` and `b = ε' × β` vanishes in `H²(f ⊞ f; R)`. -/
theorem signedMorseCohomologyCupProduct_homologyπ_circleCosTwo_snd_snd
    (β' : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (β : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (z₁ : ((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).cycles 1)
    (hz₁ : (((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).iCycles 1).hom z₁ =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hX'.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) β')
    (z₂ : ((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).cycles 1)
    (hz₂ : (((hX'.prod hX).signedMorseCochainComplex
      (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
      (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).iCycles 1).hom z₂ =
        signedMorseCochainCrossProduct _ _ hX'.mdifferentiable hX.mdifferentiable R 0 1 1 rfl
          (𝔬'.signedMorseCochainUnit R) β) :
    signedMorseCohomologyCupProduct (hX.prod hX) (hX.prod hX') (hX'.prod hX)
        (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hf)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
        (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R
        (signedMorseDiagonalMap_comp_signedMorseBoundary_torus hX hX' 𝔬 𝔬' R) hsq₀ hsq₁ hsq₂
        1 1 2 rfl
        ((((hX.prod hX').signedMorseCochainComplex
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁)
        ((((hX'.prod hX).signedMorseCochainComplex
          (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
          (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂).homologyπ 1).hom z₂) =
      0 := by
  -- `H²` is detected by evaluation on `[T]`, for any orientation of the circle.
  refine (signedMorseCohomologyTwoEquivCircleCosTwo hX hX 𝔬 𝔬 hf hf R hsq₀ one_pos one_pos
    ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))).injective ?_
  rw [map_zero, signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct hX hX'
    hf hf' hsq₀ hsq₁ hsq₂, hz₁, hz₂,
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left hX hX' 𝔬 hf hf',
    signedMorseCochainExtension_signedMorseCochainCrossProduct_unit_left hX' hX 𝔬' hf' hf,
    signedMorseCupProduct_morseCrossProduct_circleCosTwo_snd_snd hX hX' _ _
      (fun _ hq ↦ signedMorseCochainExtension_single_of_ne _ β' hq 1)
      (fun _ hr ↦ signedMorseCochainExtension_single_of_ne _ β hr 1), LinearMap.zero_apply]

/-- **The classes `[a]` and `[b']` of degree one of the two-torus are linearly independent.** For
the Morse data of
`signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_fst_snd`, let `α` be a
cochain of degree one of `f = cos 2θ` and `β'` one of `f' = cos (2θ - π / 2)` whose extensions take
the value `1` on the fundamental chains of the circle. Then the classes of `a = α × ε'` and
`b' = ε × β'` in `H¹(f ⊞ f'; R)` are linearly independent over `R`: their cup products with the
classes of `ε' × β` and `α' × ε` of `H¹(f' ⊞ f; R)` form the matrix `[[1, 0], [0, -1]]` under the
isomorphism `H²(f ⊞ f; R) ≃ R`. -/
theorem linearIndependent_homologyπ_circleCosTwo
    (α : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 0) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 0) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (β' : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo 1 (π / 4)) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo 1 (π / 4)) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα : signedMorseCochainExtension _ R 1 α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (hβ' : signedMorseCochainExtension _ R 1 β' (hX'.signedMorseFundamentalChain 𝔬' oS hf' R) = 1)
    (z₁ z₁' : ((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).cycles 1)
    (hz₁ : (((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).iCycles 1).hom z₁ =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hX'.mdifferentiable R 1 0 1 rfl α
          (𝔬'.signedMorseCochainUnit R))
    (hz₁' : (((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).iCycles 1).hom z₁' =
        signedMorseCochainCrossProduct _ _ hX.mdifferentiable hX'.mdifferentiable R 0 1 1 rfl
          (𝔬.signedMorseCochainUnit R) β') :
    LinearIndependent R ![(((hX.prod hX').signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁,
      (((hX.prod hX').signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁'] := by
  have hsq₀ := signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one hX hX hf hf 𝔬 𝔬
    (finrank_self ℝ) (finrank_self ℝ) ℤ
  have hsq₂ := signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one hX' hX hf' hf 𝔬'
    𝔬 (finrank_self ℝ) (finrank_self ℝ) ℤ
  -- Cocycles `ε' × β` and `α' × ε` of the second leaf, for `β` and `α'` taking the value `1` on
  -- the fundamental chains.
  obtain ⟨β, hβ⟩ :=
    exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo one_pos hX 𝔬 oS hf R
  obtain ⟨α', hα'⟩ :=
    exists_signedMorseCochainExtension_apply_eq_one_circleCosTwo one_pos hX' 𝔬' oS hf' R
  set K₂ := (hX'.prod hX).signedMorseCochainComplex
    (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
    (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R hsq₂
  have hd₂ := signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_left_circleCosTwo hX'
    hX 𝔬' 𝔬 hf' hf hsq₂ β
  have hd₂' := signedMorseCochainComplex_d_signedMorseCochainCrossProduct_unit_right_circleCosTwo
    hX' hX 𝔬' 𝔬 hf' hf hsq₂ α'
  have hz₂ := K₂.iCycles_moduleCatCyclesMk (n := 1) _ 2 (by simp) hd₂
  have hz₂' := K₂.iCycles_moduleCatCyclesMk (n := 1) _ 2 (by simp) hd₂'
  -- The four cup products, under the isomorphism `e : H²(f ⊞ f; R) ≃ R`.
  set μ := signedMorseCohomologyCupProduct (hX.prod hX) (hX.prod hX') (hX'.prod hX)
    (𝔬.prod 𝔬 hX.mdifferentiable hX.mdifferentiable)
    (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
    (𝔬'.prod 𝔬 hX'.mdifferentiable hX.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hf) (hf.comp_fst_add_comp_snd_chartedSpaceProd hf')
    (hf'.comp_fst_add_comp_snd_chartedSpaceProd hf) R
    (signedMorseDiagonalMap_comp_signedMorseBoundary_torus hX hX' 𝔬 𝔬' R) hsq₀ hsq₁ hsq₂ 1 1 2 rfl
  set e := signedMorseCohomologyTwoEquivCircleCosTwo hX hX 𝔬 𝔬 hf hf R hsq₀ one_pos one_pos oS
  set c₂ := (K₂.homologyπ 1).hom (K₂.moduleCatCyclesMk _ 2 (by simp) hd₂)
  set c₂' := (K₂.homologyπ 1).hom (K₂.moduleCatCyclesMk _ 2 (by simp) hd₂')
  have h₁ : e (μ _ c₂) = 1 :=
    signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_fst_snd hX hX' hf hf'
      hsq₀ hsq₁ hsq₂ α β hα hβ z₁ hz₁ _ hz₂
  have h₂ : μ _ c₂ = 0 := signedMorseCohomologyCupProduct_homologyπ_circleCosTwo_snd_snd hX hX' hf
    hf' hsq₀ hsq₁ hsq₂ β' β z₁' hz₁' _ hz₂
  have h₃ : μ _ c₂' = 0 := signedMorseCohomologyCupProduct_homologyπ_circleCosTwo_fst_fst hX hX' hf
    hf' hsq₀ hsq₁ hsq₂ α α' z₁ hz₁ _ hz₂'
  have h₄ : e (μ _ c₂') = -1 :=
    signedMorseCohomologyTwoEquivCircleCosTwo_signedMorseCohomologyCupProduct_snd_fst hX hX' hf hf'
      hsq₀ hsq₁ hsq₂ α' β' hα' hβ' z₁' hz₁' _ hz₂'
  -- Pairing with the two classes of the second leaf sends `[a]` to `(1, 0)` and `[b']` to
  -- `(0, -1)`.
  refine LinearIndependent.of_comp ((e.toLinearMap ∘ₗ μ.flip c₂).prod (e.toLinearMap ∘ₗ μ.flip c₂'))
    (Fintype.linearIndependent_iff.2 fun g hg ↦ Fin.forall_fin_two.2 ?_)
  simpa [Fin.sum_univ_two, h₁, h₂, h₃, h₄] using hg

end CupProduct

end IsAdaptedPseudoGradient

end TauCeti

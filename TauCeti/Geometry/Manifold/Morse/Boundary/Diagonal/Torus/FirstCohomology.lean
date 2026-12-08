/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus.Cohomology

/-!
# The first Morse cohomology of the two-torus

On the two-torus `T = S¹ × S¹`, with `S¹ = ℝ ⧸ 2πℤ`, take the separated sum of
`f = δ cos (2 (θ - r))` and `g = δ' cos (2 (θ' - r'))` with `δ, δ' > 0` (`TauCeti.circleCosTwo`),
arbitrary adapted pseudo-gradients and orientation data, and coefficients in a commutative ring `R`.
This file shows that the integral Morse cohomology `H¹(f ⊞ g; R)` is spanned by the classes of the
cocycles `α × ε'` and `ε × β` pulled back from the two factors, where `α` and `β` are cochains of
degree one taking the value `1` on the fundamental chains of the circles and `ε`, `ε'` are the unit
cocycles (`TauCeti.MorseOrientation.signedMorseCochainUnit`). For the Morse data of
`TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus` these two classes are also linearly
independent (`TauCeti.IsAdaptedPseudoGradient.linearIndependent_homologyπ_circleCosTwo`), so they
form a basis of the Morse cohomology `H¹(f ⊞ g; R) ≅ R²` of those data. Identifying this Morse
cohomology with the singular cohomology of `T`, or with the Morse cohomology of other Morse data,
is not done here.

At the level of linear forms on Morse chains, `u` and `u'` denote forms of degree one on the Morse
chains of the two circles taking the value `1` on the fundamental chains (the extensions of `α`
and `β` are such forms), and `ε`, `ε'` denote the augmentations
(`TauCeti.MorseOrientation.signedMorseAugmentation`), which extend the unit cocycles.

**The argument.** It is the Künneth argument, carried out on the sixteen critical points. Write a
linear form `Φ` on the Morse chains of the torus through its slices `Φ(·, y)` at the critical
points `y` of `g`: `Φ` is the sum of the cross products of these slices with the dual forms of the
`y`. Let `Φ` have degree one and `Φ ∘ ∂ = 0`.

* At a minimum `q'ⱼ` of `g` the slice `Aⱼ` has degree one. By the Leibniz rule for the cross
  product and `∂ [S¹] = 0`, the cocycle condition at `[S¹] × p'` for the maxima `p'` of `g` says
  that `Σⱼ Aⱼ([S¹]) q'ⱼ*` is a form of degree zero vanishing on boundaries, hence a multiple `κ ε'`
  of the augmentation
  (`TauCeti.IsAdaptedPseudoGradient.eq_smul_signedMorseAugmentation_circleCosTwo`, which is
  `H⁰(S¹; R) = R`). Each `Aⱼ - Aⱼ([S¹]) u` vanishes on `[S¹]`, so it is a coboundary
  `ηⱼ ∘ ∂` of the circle
  (`TauCeti.IsAdaptedPseudoGradient.exists_eq_comp_signedMorseBoundary_circleCosTwo`). Modulo
  coboundaries of the torus, `Φ` is then `κ (u × ε')` plus a form `Ψ` that vanishes off the
  critical points `(q, p')` with `q` a minimum of `f` and `p'` a maximum of `g`.
* Such a `Ψ` with `Ψ ∘ ∂ = 0` is `Σₖ Cₖ × p'ₖ*` with slices `Cₖ` of degree zero vanishing on
  boundaries, so each `Cₖ` is a multiple of the augmentation `ε` and `Ψ = ε × b` for a form `b` of
  degree one. Writing `b = b([S¹]) u' + η' ∘ ∂` and using `ε ∘ ∂ = 0`, `Ψ` is `b([S¹]) (ε × u')`
  modulo coboundaries.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `exists_sub_smul_sub_smul_mem_range_lcomp_prod_circleCosTwo`: a form of degree one on the
  torus vanishing on boundaries is a combination of `u × ε'` and `ε × u'` modulo coboundaries.
* `exists_sub_smul_sub_smul_mem_range_signedMorseCochainComplex_d_prod_circleCosTwo`: the same for
  the cocycles of degree one of the integral Morse cochain complex and `α × ε'`, `ε × β`.
* `span_range_homologyπ_circleCosTwo_eq_top`: the classes of `α × ε'` and `ε × β` span
  `H¹(f ⊞ g; R)`.
* `signedMorseCohomologyOneBasisCircleCosTwo`: for the Morse data of
  `TauCeti.Geometry.Manifold.Morse.Boundary.Diagonal.Torus`, these two classes form a basis of
  `H¹(f ⊞ g; R)`.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §3 (the Morse complex of a product, and Morse cohomology).
-/

public section

open CategoryTheory Limits Module
open scoped Manifold ContDiff Real TensorProduct

namespace TauCeti

local instance morseTorusFirstCohomologyTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

attribute [local instance low] chartedSpaceProd

attribute [local instance] isManifold_chartedSpaceProd

namespace IsAdaptedPseudoGradient

variable {δ δ' r r' : ℝ} {X Y : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-! ### Forms of degree one on the two-torus -/

section Torus

variable {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {hY : IsAdaptedPseudoGradient (circleCosTwo δ' r') Y}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X} {𝔬' : MorseOrientation (circleCosTwo δ' r') Y}
  {oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))}
  {hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)} {hg : IsMorse 𝓘(ℝ) (circleCosTwo δ' r')}
  {R : Type*} [CommRing R]

variable (hX hY) in
/-- The slice `x ↦ Φ (x, y)` of a linear form `Φ` on the Morse chains of the torus at a critical
point `y` of the second factor. -/
private noncomputable def torusSlice
    (Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R) (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r')) :
    (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R :=
  Φ ∘ₗ Finsupp.lmapDomain R R fun x ↦
    (criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable hY.mdifferentiable).symm (x, y)

/-- The slice of `Φ` at `y` takes at `a • x` the value of `Φ` at `a • (x, y)`. -/
@[simp]
private theorem torusSlice_single
    (Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R) (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'))
    (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)) (a : R) :
    torusSlice hX hY Φ y (Finsupp.single x a) =
      Φ (Finsupp.single ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable
        hY.mdifferentiable).symm (x, y)) a) := by
  simp [torusSlice]

/-- A linear form `Φ` on the Morse chains of the torus is the sum over the critical points `y` of
the second factor of the cross products of its slices `x ↦ Φ (x, y)` with the dual forms of `y`. -/
private theorem eq_sum_morseCrossProduct_torusSlice (hδ' : 0 < δ')
    (Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R) :
    Φ = ∑ j : Fin 2, morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
          (torusSlice hX hY Φ (circleCosTwoMaxCrit δ' r' j))
          (Finsupp.lapply (circleCosTwoMaxCrit δ' r' j)) +
        ∑ j : Fin 2, morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
          (torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j))
          (Finsupp.lapply (circleCosTwoMinCrit δ' r' j)) := by
  classical
  refine Finsupp.lhom_ext' fun P ↦ LinearMap.ext_ring ?_
  obtain ⟨⟨x, y⟩, rfl⟩ :=
    (criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable hY.mdifferentiable).symm.surjective
      P
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ'.ne' r' y <;>
    fin_cases j <;> simp [Fin.sum_univ_two]

/-- **The Leibniz rule on slices.** If the slices of a linear form `Φ` on the Morse chains of the
torus have degree zero at the maxima `p'ⱼ` of the second factor and degree one at its minima `q'ⱼ`,
then `Φ ∘ ∂ = Σⱼ (Φ(·, p'ⱼ) ∘ ∂) × p'ⱼ* + Σⱼ ((Φ(·, q'ⱼ) ∘ ∂) × q'ⱼ* - Φ(·, q'ⱼ) × (q'ⱼ* ∘ ∂))`. -/
private theorem comp_signedMorseBoundary_prod_eq_sum_torusSlice (hδ' : 0 < δ')
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hB : ∀ (j : Fin 2) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 0 →
        torusSlice hX hY Φ (circleCosTwoMaxCrit δ' r' j) (Finsupp.single x 1) = 0)
    (hA : ∀ (j : Fin 2) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 1 →
        torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j) (Finsupp.single x 1) = 0) :
    Φ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      ∑ j : Fin 2, morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
          (torusSlice hX hY Φ (circleCosTwoMaxCrit δ' r' j) ∘ₗ hX.signedMorseBoundary 𝔬 hf R)
          (Finsupp.lapply (circleCosTwoMaxCrit δ' r' j)) +
        ∑ j : Fin 2, (morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
          (torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j) ∘ₗ hX.signedMorseBoundary 𝔬 hf R)
          (Finsupp.lapply (circleCosTwoMinCrit δ' r' j)) -
          morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
            (torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j))
            (Finsupp.lapply (circleCosTwoMinCrit δ' r' j) ∘ₗ hY.signedMorseBoundary 𝔬' hg R)) := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  -- The dual forms of the maxima have top degree, so they vanish on boundaries.
  have htop (j : Fin 2) : Finsupp.lapply (R := R) (M := R) (circleCosTwoMaxCrit δ' r' j) ∘ₗ
      hY.signedMorseBoundary 𝔬' hg R = 0 :=
    comp_signedMorseBoundary_eq_zero_of_finrank_le (finrank_self ℝ).le
      fun _ hq ↦ lapply_circleCosTwoMaxCrit_single_eq_zero hδ' j hq
  conv_lhs => rw [eq_sum_morseCrossProduct_torusSlice (hX := hX) (hY := hY) hδ' Φ]
  simp only [Fin.sum_univ_two, LinearMap.add_comp,
    hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (k := 0) (hB _),
    hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (k := 1) (hA _), htop,
    map_zero, smul_zero, add_zero, pow_one, neg_smul, one_smul, sub_eq_add_neg]

/-- For a form `b` of degree one on the second circle, `ε × b` is `b([S¹]) (ε × u')` modulo
coboundaries, where `ε` is the augmentation of the first circle and `u'` is a form of degree one
taking the value `1` on the fundamental chain `[S¹]` of the second: writing
`b = b([S¹]) u' + η' ∘ ∂`, the Leibniz rule and `ε ∘ ∂ = 0` give `ε × (η' ∘ ∂) = (ε × η') ∘ ∂`. -/
private theorem morseCrossProduct_signedMorseAugmentation_sub_smul_mem_range_lcomp (hδ' : 0 < δ')
    {b u' : (criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) →ₗ[R] R}
    (hb : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q ≠ 1 → b (Finsupp.single q 1) = 0)
    (hu' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q ≠ 1 → u' (Finsupp.single q 1) = 0)
    (hu'₁ : u' (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1) :
    morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable (𝔬.signedMorseAugmentation R) b -
        b (hY.signedMorseFundamentalChain 𝔬' oS hg R) • morseCrossProduct _ _ R
          hX.mdifferentiable hY.mdifferentiable (𝔬.signedMorseAugmentation R) u' ∈
      LinearMap.range (LinearMap.lcomp R R ((hX.prod hY).signedMorseBoundary
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R)) := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  obtain ⟨η', -, hbη'⟩ := exists_eq_comp_signedMorseBoundary_circleCosTwo hδ' hY 𝔬' oS hg
    (α := b - b (hY.signedMorseFundamentalChain 𝔬' oS hg R) • u')
    (fun q hq ↦ by simp [hb q hq, hu' q hq]) (by simp [hu'₁])
  refine ⟨morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
    (𝔬.signedMorseAugmentation R) η', ?_⟩
  rw [LinearMap.lcomp_apply', hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬'
    (k := 0) (fun p hp ↦ by simp [𝔬.augmentationSign_of_morseIndex_ne_zero hp]),
    hXs.signedMorseAugmentation_comp_signedMorseBoundary hf 𝔬 R, ← hbη']
  simp only [map_zero, LinearMap.zero_apply, zero_add, pow_zero, one_smul, map_sub, map_smul]

/-- **Forms of type `(0, 1)` vanishing on boundaries.** On the torus, a linear form `Ψ` on the
Morse chains vanishing at every critical point `(x, y)` other than those with `x` of index `0` and
`y` of index `1`, with `Ψ ∘ ∂ = 0`, is a multiple of the cross product `ε × u'` of the augmentation
of the first factor with a form `u'` of degree one taking the value `1` on the fundamental chain of
the second, modulo coboundaries. -/
private theorem exists_sub_smul_morseCrossProduct_signedMorseAugmentation_mem_range_lcomp
    (hδ : 0 < δ) (hδ' : 0 < δ')
    {Ψ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΨ : ∀ (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
      (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r')),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 0 ∨
          manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') y ≠ 1 →
        Ψ (Finsupp.single ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable
          hY.mdifferentiable).symm (x, y)) 1) = 0)
    (hΨ₀ : Ψ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    {u' : (criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) →ₗ[R] R}
    (hu' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q ≠ 1 → u' (Finsupp.single q 1) = 0)
    (hu'₁ : u' (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1) :
    ∃ t : R, Ψ - t • morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
        (𝔬.signedMorseAugmentation R) u' ∈
      LinearMap.range (LinearMap.lcomp R R ((hX.prod hY).signedMorseBoundary
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R)) := by
  classical
  set μ := morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
  set ε := 𝔬.signedMorseAugmentation R
  -- The slices `Cₖ = Ψ(·, p'ₖ)` have degree zero, and those at the minima vanish.
  have hC (k : Fin 2) : ∀ x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 0 →
        torusSlice hX hY Ψ (circleCosTwoMaxCrit δ' r' k) (Finsupp.single x 1) = 0 :=
    fun x hx ↦ by simpa using hΨ x (circleCosTwoMaxCrit δ' r' k) (Or.inl hx)
  have hmin (j : Fin 2) : torusSlice hX hY Ψ (circleCosTwoMinCrit δ' r' j) = 0 :=
    Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring (by
      simpa using hΨ x _ (Or.inr (by rw [manifoldMorseIndex_circleCosTwoMinCrit hδ']; simp)))
  have hdec := eq_sum_morseCrossProduct_torusSlice (hX := hX) (hY := hY) hδ' Ψ
  have hexp := comp_signedMorseBoundary_prod_eq_sum_torusSlice (𝔬 := 𝔬) (𝔬' := 𝔬') (hf := hf)
    (hg := hg) hδ' hC (fun j x _ ↦ by rw [hmin, LinearMap.zero_apply])
  simp only [hmin, map_zero, LinearMap.zero_apply, LinearMap.zero_comp, sub_zero,
    Finset.sum_const_zero, add_zero] at hdec hexp
  -- The cocycle condition at `(x, p'ₘ)` is `Cₘ (∂ x) = 0`, so `Cₘ = κₘ ε` (`H⁰(S¹; R) = R`).
  have hCd (m : Fin 2) : torusSlice hX hY Ψ (circleCosTwoMaxCrit δ' r' m) ∘ₗ
      hX.signedMorseBoundary 𝔬 hf R = 0 := by
    refine Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring ?_
    have h := LinearMap.congr_fun (hexp.symm.trans hΨ₀) (Finsupp.single
      ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable hY.mdifferentiable).symm
        (x, circleCosTwoMaxCrit δ' r' m)) 1)
    fin_cases m <;> simpa [Fin.sum_univ_two] using h
  set κ : Fin 2 → R := fun k ↦ (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R) *
    torusSlice hX hY Ψ (circleCosTwoMaxCrit δ' r' k) (Finsupp.single (circleCosTwoMinCrit δ r 0) 1)
  have hCe (k : Fin 2) : torusSlice hX hY Ψ (circleCosTwoMaxCrit δ' r' k) = κ k • ε :=
    eq_smul_signedMorseAugmentation_circleCosTwo hδ hX 𝔬 hf (hC k) (hCd k)
  -- So `Ψ = ε × b` for `b = Σₖ κₖ p'ₖ*`, a form of degree one.
  set b := ∑ k : Fin 2, κ k • Finsupp.lapply (R := R) (M := R) (circleCosTwoMaxCrit δ' r' k)
  have hb (q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'))
      (hq : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q ≠ 1) : b (Finsupp.single q 1) = 0 := by
    have hq' (j : Fin 2) : q ≠ circleCosTwoMaxCrit δ' r' j := by
      rintro rfl
      exact hq (manifoldMorseIndex_circleCosTwoMaxCrit hδ' r' j)
    simp [b, hq']
  refine ⟨b (hY.signedMorseFundamentalChain 𝔬' oS hg R), ?_⟩
  have hΨb : Ψ = μ ε b := by
    conv_lhs => rw [hdec]
    simp only [hCe, b, map_sum, map_smul, LinearMap.smul_apply, μ]
  rw [hΨb]
  exact morseCrossProduct_signedMorseAugmentation_sub_smul_mem_range_lcomp (hX := hX) (hf := hf)
    hδ' hb hu' hu'₁

/-- **The `H⁰` step.** For a linear form `Φ` of degree one on the Morse chains of the torus with
`Φ ∘ ∂ = 0`, the values on the fundamental chain `[S¹]` of the first circle of the slices of `Φ` at
the minima `q'ⱼ` of the second factor are the coefficients of a multiple of its augmentation `ε'`:
`Σⱼ Φ([S¹], q'ⱼ) q'ⱼ* = κ ε'`. By the Leibniz rule and `∂ [S¹] = 0`, the cocycle condition at
`[S¹] × p'` for the maxima `p'` says that this form vanishes on boundaries. -/
private theorem exists_sum_smul_lapply_eq_smul_signedMorseAugmentation (hδ' : 0 < δ')
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hB : ∀ (j : Fin 2) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 0 →
        torusSlice hX hY Φ (circleCosTwoMaxCrit δ' r' j) (Finsupp.single x 1) = 0)
    (hA : ∀ (j : Fin 2) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r)),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 1 →
        torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j) (Finsupp.single x 1) = 0)
    (hΦ₀ : Φ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0) :
    ∃ κ : R, ∑ j : Fin 2, torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j)
        (hX.signedMorseFundamentalChain 𝔬 oS hf R) •
        Finsupp.lapply (R := R) (M := R) (circleCosTwoMinCrit δ' r' j) =
      κ • 𝔬'.signedMorseAugmentation R := by
  classical
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  set q' := circleCosTwoMinCrit δ' r'
  set Λ := ∑ j : Fin 2, torusSlice hX hY Φ (q' j) (hX.signedMorseFundamentalChain 𝔬 oS hf R) •
    Finsupp.lapply (R := R) (M := R) (q' j)
  have hΛ (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'))
      (hy : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') y ≠ 0) : Λ (Finsupp.single y 1) = 0 := by
    have hy' (j : Fin 2) : y ≠ q' j := by
      rintro rfl
      exact hy (manifoldMorseIndex_circleCosTwoMinCrit hδ' r' j)
    simp [Λ, hy']
  have hΛ₀ : Λ ∘ₗ hY.signedMorseBoundary 𝔬' hg R = 0 := by
    refine Finsupp.lhom_ext' fun y ↦ LinearMap.ext_ring ?_
    have h := LinearMap.congr_fun
      ((comp_signedMorseBoundary_prod_eq_sum_torusSlice (𝔬 := 𝔬) (𝔬' := 𝔬') (hf := hf) (hg := hg)
        hδ' hB hA).symm.trans hΦ₀)
      ((morseChainProdEquiv _ _ R hX.mdifferentiable hY.mdifferentiable).symm
        (hX.signedMorseFundamentalChain 𝔬 oS hf R ⊗ₜ Finsupp.single y 1))
    simp only [Fin.sum_univ_two, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      morseCrossProduct_apply_symm_tmul,
      hXs.signedMorseBoundary_signedMorseFundamentalChain (𝔬 := 𝔬) (oM := oS) hf, map_zero,
      zero_mul, zero_add, zero_sub, LinearMap.zero_apply, Finsupp.lapply_apply] at h
    simp only [Λ, Fin.sum_univ_two, LinearMap.comp_apply, LinearMap.add_apply,
      LinearMap.smul_apply, Finsupp.lapply_apply, LinearMap.zero_apply, smul_eq_mul,
      Finsupp.lsingle_apply]
    linear_combination -h
  exact ⟨_, eq_smul_signedMorseAugmentation_circleCosTwo hδ' hY 𝔬' hg hΛ hΛ₀⟩

/-- The slice at `y` of a linear form of degree one on the Morse chains of the torus vanishes at
the critical points `x` with `index x + index y ≠ 1`. -/
private theorem torusSlice_single_eq_zero (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (hg : IsMorse 𝓘(ℝ) (circleCosTwo δ' r'))
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 1 → Φ (Finsupp.single P 1) = 0)
    (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r')) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
    (hxy : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x +
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') y ≠ 1) :
    torusSlice hX hY Φ y (Finsupp.single x 1) = 0 := by
  simpa using hΦ _ (by
    rwa [manifoldMorseIndex_criticalPointsCompFstAddCompSndEquiv_symm
      (hf.contMDiff.of_le (by norm_num)) (hg.contMDiff.of_le (by norm_num))])

/-- **The reduction to type `(0, 1)`.** A linear form `Φ` of degree one on the Morse chains of the
torus with `Φ ∘ ∂ = 0` is `κ (u × ε')` plus a coboundary plus a form that vanishes off the critical
points `(x, y)` with `x` of index `0` and `y` of index `1`. Here `u` is a form of degree one on the
first circle taking the value `1` on its fundamental chain and `ε'` is the augmentation of the
second. -/
private theorem exists_sub_smul_morseCrossProduct_sub_comp_apply_eq_zero (hδ : 0 < δ)
    (hδ' : 0 < δ')
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 1 → Φ (Finsupp.single P 1) = 0)
    (hΦ₀ : Φ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    {u : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    (hu : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → u (Finsupp.single p 1) = 0)
    (hu₁ : u (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1) :
    ∃ (κ : R) (Θ : (criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd) →₀ R) →ₗ[R] R),
      ∀ (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
        (y : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r')),
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 0 ∨
            manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') y ≠ 1 →
          (Φ - κ • morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable u
              (𝔬'.signedMorseAugmentation R) - Θ ∘ₗ (hX.prod hY).signedMorseBoundary
                (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
                (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R)
            (Finsupp.single ((criticalPointsCompFstAddCompSndEquiv _ _ hX.mdifferentiable
              hY.mdifferentiable).symm (x, y)) 1) = 0 := by
  classical
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  set μ := morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
  -- The slices at the maxima of the second factor have degree zero, those at its minima degree one.
  have hB (j : Fin 2) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
      (hx : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 0) :
      torusSlice hX hY Φ (circleCosTwoMaxCrit δ' r' j) (Finsupp.single x 1) = 0 :=
    torusSlice_single_eq_zero hf hg hΦ _ x
      (by rw [manifoldMorseIndex_circleCosTwoMaxCrit hδ']; omega)
  have hA (j : Fin 2) (x : criticalPoints 𝓘(ℝ) (circleCosTwo δ r))
      (hx : manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) x ≠ 1) :
      torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j) (Finsupp.single x 1) = 0 :=
    torusSlice_single_eq_zero hf hg hΦ _ x
      (by rw [manifoldMorseIndex_circleCosTwoMinCrit hδ']; omega)
  -- `Σⱼ Φ([S¹], q'ⱼ) q'ⱼ* = κ ε'`, and each `Φ(·, q'ⱼ) - Φ([S¹], q'ⱼ) u` is `ηⱼ ∘ ∂`.
  obtain ⟨κ, hκ⟩ := exists_sum_smul_lapply_eq_smul_signedMorseAugmentation (oS := oS) (hf := hf)
    (hg := hg) hδ' hB hA hΦ₀
  -- Name the values `τⱼ = Φ([S¹], q'ⱼ)`, so that `simp` does not unfold them.
  have hτ : ∃ τ : Fin 2 → R, ∀ j, torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j)
      (hX.signedMorseFundamentalChain 𝔬 oS hf R) = τ j := ⟨_, fun _ ↦ rfl⟩
  obtain ⟨τ, hτ⟩ := hτ
  simp only [hτ] at hκ
  have hη (j : Fin 2) := exists_eq_comp_signedMorseBoundary_circleCosTwo hδ hX 𝔬 oS hf
    (α := torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j) - τ j • u)
    (fun p hp ↦ by simp [hA j p hp, hu p hp]) (by simp [hτ, hu₁])
  choose η hηdeg hAη using hη
  refine ⟨κ, ∑ j : Fin 2, μ (η j) (Finsupp.lapply (circleCosTwoMinCrit δ' r' j)),
    fun x y hxy ↦ ?_⟩
  -- What is left is `Σⱼ Φ(·, p'ⱼ) × p'ⱼ* - Σⱼ ηⱼ × (q'ⱼ* ∘ ∂)`.
  have hA' (j : Fin 2) : torusSlice hX hY Φ (circleCosTwoMinCrit δ' r' j) =
      τ j • u + η j ∘ₗ hX.signedMorseBoundary 𝔬 hf R := by
    rw [← hAη j]; abel
  have hΨ : Φ - κ • μ u (𝔬'.signedMorseAugmentation R) - (∑ j : Fin 2, μ (η j)
      (Finsupp.lapply (circleCosTwoMinCrit δ' r' j))) ∘ₗ (hX.prod hY).signedMorseBoundary
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R =
      ∑ j : Fin 2, μ (torusSlice hX hY Φ (circleCosTwoMaxCrit δ' r' j))
          (Finsupp.lapply (circleCosTwoMaxCrit δ' r' j)) -
        ∑ j : Fin 2, μ (η j) (Finsupp.lapply (circleCosTwoMinCrit δ' r' j) ∘ₗ
          hY.signedMorseBoundary 𝔬' hg R) := by
    rw [← map_smul, ← hκ]
    conv_lhs => rw [eq_sum_morseCrossProduct_torusSlice (hX := hX) (hY := hY) hδ' Φ]
    simp only [hA', Fin.sum_univ_two, LinearMap.add_comp, map_add, map_smul, LinearMap.add_apply,
      LinearMap.smul_apply, μ, pow_zero, one_smul,
      hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (k := 0) (hηdeg _)]
    abel
  rw [hΨ]
  rcases hxy with hx | hy
  · simp [μ, hB _ x hx, hηdeg _ x hx]
  · obtain ⟨k, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ'.ne' r' y
    · exact absurd (manifoldMorseIndex_circleCosTwoMaxCrit hδ' r' k) hy
    · simp [μ, signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero hg
        (manifoldMorseIndex_circleCosTwoMinCrit hδ' r' k)]

/-- **Forms of degree one vanishing on boundaries on the two-torus.** On `T = S¹ × S¹`, with the
separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` for `δ, δ' > 0`, arbitrary adapted
pseudo-gradients and orientation data and the product data, let `u` and `u'` be linear forms of
degree one on the Morse chains of the two circles taking the value `1` on their fundamental chains,
for an orientation `oS` of the circle, and let `ε` and `ε'` be the augmentations. Then every linear
form `Φ` of degree one on the Morse chains of the torus with coefficients in a commutative ring `R`
and with `Φ ∘ ∂ = 0` is a combination `s (u × ε') + t (ε × u')` modulo coboundaries `Ψ ∘ ∂`. -/
theorem exists_sub_smul_sub_smul_mem_range_lcomp_prod_circleCosTwo (hδ : 0 < δ) (hδ' : 0 < δ')
    {Φ : (criticalPoints 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
      →₀ R) →ₗ[R] R}
    (hΦ : ∀ P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd),
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) ≠ 1 → Φ (Finsupp.single P 1) = 0)
    (hΦ₀ : Φ ∘ₗ (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0)
    {u : (criticalPoints 𝓘(ℝ) (circleCosTwo δ r) →₀ R) →ₗ[R] R}
    {u' : (criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') →₀ R) →ₗ[R] R}
    (hu : ∀ p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p ≠ 1 → u (Finsupp.single p 1) = 0)
    (hu' : ∀ q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r'),
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q ≠ 1 → u' (Finsupp.single q 1) = 0)
    (hu₁ : u (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (hu'₁ : u' (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1) :
    ∃ s t : R, Φ - s • morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable u
        (𝔬'.signedMorseAugmentation R) - t • morseCrossProduct _ _ R hX.mdifferentiable
          hY.mdifferentiable (𝔬.signedMorseAugmentation R) u' ∈
      LinearMap.range (LinearMap.lcomp R R ((hX.prod hY).signedMorseBoundary
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R)) := by
  have hXs := hX.isMorseSmale_of_finrank_eq_one hf (finrank_self ℝ)
  have hYs := hY.isMorseSmale_of_finrank_eq_one hg (finrank_self ℝ)
  set μ := morseCrossProduct _ _ R hX.mdifferentiable hY.mdifferentiable
  set D := (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R
  -- Modulo a coboundary `Θ ∘ ∂`, `Φ` is `κ (u × ε')` plus a form `Ψ` of type `(0, 1)`.
  obtain ⟨κ, Θ, hΨ⟩ := exists_sub_smul_morseCrossProduct_sub_comp_apply_eq_zero (hX := hX)
    (hY := hY) (𝔬 := 𝔬) (𝔬' := 𝔬') (hf := hf) (hg := hg) hδ hδ' hΦ hΦ₀ hu hu₁
  -- `Ψ ∘ ∂ = 0`, since `Φ ∘ ∂ = 0`, `(u × ε') ∘ ∂ = 0` and `∂ ∘ ∂ = 0`.
  have hΨ₀ : (Φ - κ • μ u (𝔬'.signedMorseAugmentation R) - Θ ∘ₗ D) ∘ₗ D = 0 := by
    have hDD : D ∘ₗ D = 0 := signedMorseBoundary_comp_signedMorseBoundary_prod_of_finrank_eq_one
      hX hY hf hg 𝔬 𝔬' (finrank_self ℝ) (finrank_self ℝ) R
    rw [LinearMap.sub_comp, LinearMap.sub_comp, hΦ₀, LinearMap.smul_comp,
      hXs.morseCrossProduct_comp_signedMorseBoundary hYs hf hg 𝔬 𝔬' (k := 1) hu,
      comp_signedMorseBoundary_eq_zero_of_finrank_le (finrank_self ℝ).le hu,
      hYs.signedMorseAugmentation_comp_signedMorseBoundary hg 𝔬' R, LinearMap.comp_assoc, hDD]
    simp
  obtain ⟨t, ht⟩ := exists_sub_smul_morseCrossProduct_signedMorseAugmentation_mem_range_lcomp
    (hX := hX) (hf := hf) hδ hδ' hΨ hΨ₀ hu' hu'₁
  refine ⟨κ, t, ?_⟩
  convert Submodule.add_mem _ ht (LinearMap.mem_range_self (LinearMap.lcomp R R D) Θ) using 1
  rw [LinearMap.lcomp_apply']
  simp only [μ, D]
  abel

/-! ### The integral Morse cohomology of the two-torus in degree one -/

variable (hsq : (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ ∘ₗ
  (hX.prod hY).signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
    (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) ℤ = 0)

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **Cocycles of degree one of the two-torus.** For the integral Morse cochain complex of the
separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` on `T = S¹ × S¹`, with
`δ, δ' > 0`, arbitrary adapted pseudo-gradients and orientation data and coefficients in a
commutative ring `R`, let `α` and `β` be cochains of degree one of the two circles whose extensions
take the value `1` on the fundamental chains, for an orientation `oS` of the circle, and let `ε`
and `ε'` be the unit cocycles. Then every cocycle `c` of degree one is
`s (α × ε') + t (ε × β)` up to a coboundary. -/
theorem exists_sub_smul_sub_smul_mem_range_signedMorseCochainComplex_d_prod_circleCosTwo
    (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (α : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (β : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα : signedMorseCochainExtension _ R 1 α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
    (hβ : signedMorseCochainExtension _ R 1 β (hY.signedMorseFundamentalChain 𝔬' oS hg R) = 1)
    (c : ({P : criticalPoints 𝓘(ℝ, ℝ × ℝ)
        (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd) //
      manifoldMorseIndex 𝓘(ℝ, ℝ × ℝ) (circleCosTwo δ r ∘ Prod.fst + circleCosTwo δ' r' ∘ Prod.snd)
        (P : AddCircle (2 * π) × AddCircle (2 * π)) = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hc : (((hX.prod hY).signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 1 2).hom c = 0) :
    ∃ s t : R, c - s • signedMorseCochainCrossProduct _ _ hX.mdifferentiable hY.mdifferentiable R
        1 0 1 rfl α (𝔬'.signedMorseCochainUnit R) - t • signedMorseCochainCrossProduct _ _
          hX.mdifferentiable hY.mdifferentiable R 0 1 1 rfl (𝔬.signedMorseCochainUnit R) β ∈
      LinearMap.range (((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).d 0 1).hom := by
  -- The extension `Φ` of `c` is a form of degree one vanishing on boundaries.
  have hΦ₀ : signedMorseCochainExtension _ R 1 c ∘ₗ (hX.prod hY).signedMorseBoundary
      (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R = 0 :=
    (signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff c).2
      ((signedMorseCochainComplex_d_apply hsq 1 c).symm.trans hc)
  obtain ⟨s, t, Ψ, hΨ⟩ := exists_sub_smul_sub_smul_mem_range_lcomp_prod_circleCosTwo hδ hδ'
    (fun P hP ↦ signedMorseCochainExtension_single_of_ne _ c hP 1) hΦ₀
    (fun p hp ↦ signedMorseCochainExtension_single_of_ne _ α hp 1)
    (fun q hq ↦ signedMorseCochainExtension_single_of_ne _ β hq 1) hα hβ
  refine ⟨s, t, ?_⟩
  -- Restricting to the chains of index one turns `Ψ ∘ ∂` into a coboundary.
  have hmem := signedMorseCochainRestriction_comp_signedMorseBoundary_mem_range hsq 1 Ψ
  rw [LinearMap.lcomp_apply'] at hΨ
  rw [hΨ] at hmem
  simp only [map_sub, map_smul, signedMorseCochainRestriction_signedMorseCochainExtension] at hmem
  simp only [signedMorseCochainCrossProduct_apply,
    MorseOrientation.signedMorseCochainExtension_signedMorseCochainUnit]
  -- `hmem` is stated with the coboundary from degree `1 - 1`, which is `0` by computation.
  exact hmem

variable (hX hY 𝔬 𝔬' hf hg) in
/-- **The classes `[α × ε']` and `[ε × β]` span the Morse `H¹` of the two-torus.** For the integral
Morse cochain complex of the separated sum of `δ cos (2 (θ - r))` and `δ' cos (2 (θ' - r'))` on
`T = S¹ × S¹`, with `δ, δ' > 0`, arbitrary adapted pseudo-gradients and orientation data and
coefficients in a commutative ring `R`, let `α` and `β` be cochains of degree one of the two
circles whose extensions take the value `1` on the fundamental chains, for an orientation `oS` of
the circle. Then the classes of the cocycles `α × ε'` and `ε × β`, for the unit cocycles `ε` and
`ε'`, span the Morse cohomology `H¹(f ⊞ g; R)` of the separated sum `f ⊞ g` of these two
functions. -/
theorem span_range_homologyπ_circleCosTwo_eq_top (hδ : 0 < δ) (hδ' : 0 < δ')
    (oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)))
    (α : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] R)
    (β : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ' r') //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ' r') q = 1} →₀ ℤ) →ₗ[ℤ] R)
    (hα : signedMorseCochainExtension _ R 1 α (hX.signedMorseFundamentalChain 𝔬 oS hf R) = 1)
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
    Submodule.span R (Set.range ![(((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 1).hom z₁,
      (((hX.prod hY).signedMorseCochainComplex
        (𝔬.prod 𝔬' hX.mdifferentiable hY.mdifferentiable)
        (hf.comp_fst_add_comp_snd_chartedSpaceProd hg) R hsq).homologyπ 1).hom z₂]) = ⊤ := by
  refine eq_top_iff.2 fun x _ ↦ ?_
  obtain ⟨z, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ 1 x
  obtain ⟨s, t, y, hy⟩ :=
    exists_sub_smul_sub_smul_mem_range_signedMorseCochainComplex_d_prod_circleCosTwo hX hY 𝔬 𝔬' hf
      hg hsq hδ hδ' oS α β hα hβ _ (HomologicalComplex.iCycles_d_apply _ 1 2 z)
  -- The class of `z - s z₁ - t z₂` vanishes, since its underlying cocycle is the coboundary `δy`.
  have h := (HomologicalComplex.moduleCat_homologyπ_eq_zero_iff_exists_d_eq _ (m := 0) (by simp)
    (z - s • z₁ - t • z₂)).2 ⟨y, by
      rw [hy, map_sub, map_sub, map_smul, map_smul, hz₁, hz₂]
      -- The two sides differ only in where the subtraction and the `R`-action are taken: on the
      -- left on the linear forms, on the right on the carrier of the term of degree `1` of the
      -- cochain complex. That carrier is those linear forms by definition
      -- (`signedMorseCochainComplex_X`), with the same operations, so `rfl` closes the goal.
      rfl⟩
  rw [map_sub, map_sub, map_smul, map_smul, sub_sub, sub_eq_zero] at h
  rw [h]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, by simp⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, by simp⟩))

end Torus

/-! ### A basis of the first Morse cohomology of the two-torus -/

section Basis

variable {X' : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}
  (hX : IsAdaptedPseudoGradient (circleCosTwo 1 0) X)
  (hX' : IsAdaptedPseudoGradient (circleCosTwo 1 (π / 4)) X')
  {𝔬 : MorseOrientation (circleCosTwo 1 0) X} {𝔬' : MorseOrientation (circleCosTwo 1 (π / 4)) X'}
  {oS : Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ))} {R : Type*}
  [CommRing R] (hf : IsMorse 𝓘(ℝ) (circleCosTwo 1 0))
  (hf' : IsMorse 𝓘(ℝ) (circleCosTwo 1 (π / 4)))
  (hsq₁ : (hX.prod hX').signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') ℤ ∘ₗ
    (hX.prod hX').signedMorseBoundary (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') ℤ = 0)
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
        (𝔬.signedMorseCochainUnit R) β')

/-- **A basis of the Morse `H¹` of the two-torus.** On `T = S¹ × S¹`, take the first leaf
`f ⊞ f'` of the Morse data of
`TauCeti.IsAdaptedPseudoGradient.signedMorseDiagonalMap_comp_signedMorseBoundary_torus`, with
`f = cos 2θ` and `f' = cos (2θ - π / 2)`, arbitrary adapted pseudo-gradients and orientation data,
and coefficients in a commutative ring `R`. Let `α` be a cochain of degree one of `f` and
`β'` one of `f'` whose extensions take the value `1` on the fundamental chains of the circle. Then
the classes of the cocycles `a = α × ε'` and `b' = ε × β'`, for the unit cocycles `ε` and `ε'`,
form a basis of the integral Morse cohomology `H¹(f ⊞ f'; R)`
(`TauCeti.IsAdaptedPseudoGradient.coe_signedMorseCohomologyOneBasisCircleCosTwo`), which is
therefore free of rank two. -/
noncomputable def signedMorseCohomologyOneBasisCircleCosTwo :
    Basis (Fin 2) R (((hX.prod hX').signedMorseCochainComplex
      (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
      (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homology 1) :=
  Basis.mk
    (linearIndependent_homologyπ_circleCosTwo hX hX' hf hf' hsq₁ α β' hα hβ' z₁ z₁' hz₁ hz₁')
    (span_range_homologyπ_circleCosTwo_eq_top hX hX' 𝔬 𝔬' hf hf' hsq₁ one_pos one_pos oS α β' hα hβ'
      z₁ z₁' hz₁ hz₁').ge

/-- The basis `signedMorseCohomologyOneBasisCircleCosTwo` of the Morse `H¹(f ⊞ f'; R)` of the
two-torus consists of the classes of `a = α × ε'` and `b' = ε × β'`. -/
@[simp]
theorem coe_signedMorseCohomologyOneBasisCircleCosTwo :
    ⇑(signedMorseCohomologyOneBasisCircleCosTwo hX hX' hf hf' hsq₁ α β' hα hβ' z₁ z₁' hz₁ hz₁') =
      ![(((hX.prod hX').signedMorseCochainComplex
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁,
        (((hX.prod hX').signedMorseCochainComplex
          (𝔬.prod 𝔬' hX.mdifferentiable hX'.mdifferentiable)
          (hf.comp_fst_add_comp_snd_chartedSpaceProd hf') R hsq₁).homologyπ 1).hom z₁'] :=
  Basis.coe_mk _ _

end Basis

end IsAdaptedPseudoGradient

end TauCeti

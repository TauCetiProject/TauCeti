/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
import TauCeti.Algebra.Homology.ModuleCat.HomologyOfDEqZero

/-!
# The integral Morse homology of `δ cos (2 (θ - r))` on the circle

On the circle `ℝ ⧸ 2πℤ`, the function `f_r(θ) = δ cos (2 (θ - r))` with `δ > 0`
(`TauCeti.circleCosTwo δ r`) has the two maxima `p_j = r + j π`, of index `1`, and the two minima
`q_j = r + π / 2 + j π`, of index `0`. Its integral Morse boundary is computed in
`TauCeti.Geometry.Manifold.Morse.Boundary.Circle`: with `ε_j` the fundamental sign of `p_j` and
`η_i` the augmentation sign of `q_i`, the coefficient of `q_i` in the boundary of `p_j` is
`-ε_j η_i` for `i = j` and `ε_j η_i` otherwise. This file computes its integral Morse homology.

**Homology.** Over every ring `R` and for every choice of orientations, the complex is
`R² → R²` in degrees `1 → 0`, and `∂² = 0` holds since the circle has dimension one
(`signedMorseBoundary_comp_signedMorseBoundary_eq_zero_of_finrank_le_one`). A chain `c` of index
`1` is a cycle exactly when `c(p₀) ε₀ = c(p₁) ε₁`
(`signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff`), so the cycles are the multiples of
`ε₀ p₀ + ε₁ p₁` and `H₁ = R` (`nonempty_linearEquiv_homology_one_signedMorseComplex_circleCosTwo`);
the boundaries are the kernel of the signed augmentation `c ↦ c(q₀) η₀ + c(q₁) η₁`
(`mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff`), so `H₀ = R`
(`nonempty_linearEquiv_homology_zero_signedMorseComplex_circleCosTwo`). This is the integral
homology of the circle.

**The exchange and the chain homotopy `K = -I`.** When the differential is `D = I - S`, the
exchange `S` of the two maxima and of the two minima is a chain map
(`circleCosTwoExchange`), and the map `K = -I : q_i ↦ -p_i` from degree `0` to degree `1`
satisfies `D K = S - I` and `K D = S - I` in the two degrees where they act. So `K` is a chain
homotopy from `S` to the identity (`circleCosTwoExchangeHomotopy`), and `S` induces the identity on
homology (`homologyMap_circleCosTwoExchange`). These are the matrices `D = I - S`, `S` and
`K = -I` of the circle continuation examples, where continuation maps computed along different
paths differ on chains by the exchange `S` (modulo two,
`TauCeti.morseContinuationMap_single_circleCosTwoMaxCrit_add_pi`). The integral continuation maps
on homology are compared in
`TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Homology`.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff`: the cycles of degree one.
* `mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff`: the boundaries of degree zero.
* `nonempty_linearEquiv_homology_zero_signedMorseComplex_circleCosTwo`,
  `nonempty_linearEquiv_homology_one_signedMorseComplex_circleCosTwo`: `H₀ = H₁ = R`.
* `signedMorseComplex_circleCosTwo_hom_ext`: a morphism out of the integral Morse complex is
  determined by its values on the critical points.
* `circleCosTwoExchange`, `circleCosTwoExchange_f_zero_single`,
  `circleCosTwoExchange_f_one_single`: the exchange `S` as a chain map, when `D = I - S`.
* `circleCosTwoExchangeHomotopy`, `circleCosTwoExchangeHomotopy_hom_zero_one_single`: the chain
  homotopy `K = -I` from `S` to the identity.
* `homologyMap_circleCosTwoExchange`: `S` induces the identity on homology.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §2.3 (orientations and the Morse complex over `ℤ`) and
  §4.1–4.2 (continuation maps).
-/

public section

open Function Module Set
open scoped Manifold ContDiff Real

namespace TauCeti

local instance morseBoundaryCircleHomologyTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {δ r : ℝ} {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

namespace IsAdaptedPseudoGradient

/-! ### The integral Morse homology of the circle -/

/-- The maxima `p_0` and `p_1` enumerate the critical points of index `1`. -/
private noncomputable def circleCosTwoMaxEquiv (hδ : 0 < δ) (r : ℝ) :
    Fin 2 ≃ {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} :=
  Equiv.ofBijective
    (fun j ↦ ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩)
    ⟨fun _ _ h ↦ (circleCosTwoMaxCrit_inj δ r).1 (congrArg Subtype.val h), fun p ↦ by
      obtain ⟨j, hj⟩ :=
        exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r p.val.property p.property
      exact ⟨j, Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMaxCrit, hj]))⟩⟩

/-- The minima `q_0` and `q_1` enumerate the critical points of index `0`. -/
private noncomputable def circleCosTwoMinEquiv (hδ : 0 < δ) (r : ℝ) :
    Fin 2 ≃ {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} :=
  Equiv.ofBijective
    (fun j ↦ ⟨circleCosTwoMinCrit δ r j, manifoldMorseIndex_circleCosTwoMinCrit hδ r j⟩)
    ⟨fun _ _ h ↦ (circleCosTwoMinCrit_inj δ r).1 (congrArg Subtype.val h), fun p ↦ by
      obtain ⟨j, hj⟩ :=
        exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r p.val.property p.property
      exact ⟨j, Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMinCrit, hj]))⟩⟩

/-- A chain of index `1` is the sum of its terms at the two maxima. -/
private theorem eq_single_add_single_circleCosTwoMaxEquiv {R : Type*} [Ring R] (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) :
    c = Finsupp.single (circleCosTwoMaxEquiv hδ r 0) (c (circleCosTwoMaxEquiv hδ r 0)) +
      Finsupp.single (circleCosTwoMaxEquiv hδ r 1) (c (circleCosTwoMaxEquiv hδ r 1)) := by
  ext p
  obtain ⟨j, rfl⟩ := (circleCosTwoMaxEquiv hδ r).surjective p
  fin_cases j <;> simp [(circleCosTwoMaxEquiv hδ r).injective.eq_iff]

section Homology

variable {R : Type*} [Ring R] {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X} {hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)}

private theorem circleCosTwoMaxEquiv_apply (hδ : 0 < δ) (j : Fin 2) :
    circleCosTwoMaxEquiv hδ r j =
      ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ :=
  (rfl)

private theorem circleCosTwoMinEquiv_apply (hδ : 0 < δ) (i : Fin 2) :
    circleCosTwoMinEquiv hδ r i =
      ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ :=
  (rfl)

/-- The graded integral differential of the circle on a chain of index `1`, at the minimum `q_i`:
`(∂ c)(q_i) = ∑ j, c(p_j) [∂ p_j : q_i]`. -/
private theorem signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sum (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) (i : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) =
      ∑ j : Fin 2, c (circleCosTwoMaxEquiv hδ r j) *
        (hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j) (circleCosTwoMinCrit δ r i) :
          R) := by
  conv_lhs => rw [eq_single_add_single_circleCosTwoMaxEquiv hδ c]
  rw [map_add, Finsupp.add_apply, signedMorseBoundaryAt_single_apply,
    signedMorseBoundaryAt_single_apply, Fin.sum_univ_two]
  simp only [circleCosTwoMaxEquiv_apply, circleCosTwoMinEquiv_apply]

/-- The graded integral differential of the circle at the minimum `q_i`, in normal form:
`(∂ c)(q_i) = (c(p_{i + 1}) ε_{i + 1} - c(p_i) ε_i) η_i`. -/
private theorem signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sub_mul (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) (i : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) =
      (c (circleCosTwoMaxEquiv hδ r (i + 1)) * (hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r (i + 1)) : R) -
        c (circleCosTwoMaxEquiv hδ r i) * (hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r i) : R)) *
        (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R) := by
  rw [signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sum, Fin.sum_univ_two,
    signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬, signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬]
  match i with
  | 0 =>
    rw [ite_eq_left rfl, ite_eq_right zero_ne_one, zero_add]
    push_cast
    noncomm_ring
  | 1 =>
    rw [ite_eq_right one_ne_zero, ite_eq_left rfl]
    simp only [Fin.reduceAdd]
    push_cast
    noncomm_ring

/-- A chain of index `0` vanishes when it vanishes at both minima. -/
private theorem eq_zero_of_forall_circleCosTwoMinEquiv (hδ : 0 < δ)
    {c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R}
    (h : ∀ i, c (circleCosTwoMinEquiv hδ r i) = 0) : c = 0 := by
  ext q
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  exact h i

/-- **The cycles of degree one of the circle.** For `δ > 0`, every adapted pseudo-gradient and
every choice of orientations, a chain `c` of index `1` with coefficients in a ring `R` is an
integral Morse cycle exactly when `c(p₀) ε₀ = c(p₁) ε₁`, where `ε_j = ±1` is the fundamental sign
of the maximum `p_j` for the positive orientation of the circle. So the cycles are the multiples of
`ε₀ p₀ + ε₁ p₁`. -/
theorem signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c = 0 ↔
      c ⟨circleCosTwoMaxCrit δ r 0, manifoldMorseIndex_circleCosTwoMaxCrit hδ r 0⟩ *
          (hX.fundamentalSign 𝔬
            ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
            (circleCosTwoMaxCrit δ r 0) : R) =
        c ⟨circleCosTwoMaxCrit δ r 1, manifoldMorseIndex_circleCosTwoMaxCrit hδ r 1⟩ *
          (hX.fundamentalSign 𝔬
            ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
            (circleCosTwoMaxCrit δ r 1) : R) := by
  -- The sign `η_i = ±1` is a unit, so it cancels from `(∂ c)(q_i) = (⋯) η_i = 0`.
  have hcancel (i : Fin 2) (x : R) :
      x * (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R) = 0 ↔ x = 0 :=
    have hη := 𝔬.augmentationSign_mul_self (R := R) (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
    (Units.mk _ _ hη hη).isUnit.mul_left_eq_zero
  -- The chain `∂ c` vanishes exactly when it vanishes at both minima.
  have hzero : hX.signedMorseBoundaryAt 𝔬 hf R 0 c = 0 ↔
      ∀ i, hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) = 0 :=
    ⟨fun h i ↦ by rw [h, Finsupp.zero_apply], eq_zero_of_forall_circleCosTwoMinEquiv hδ⟩
  rw [hzero, Fin.forall_fin_two, ← circleCosTwoMaxEquiv_apply hδ 0,
    ← circleCosTwoMaxEquiv_apply hδ 1]
  simp only [signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sub_mul, hcancel, zero_add,
    Fin.reduceAdd, sub_eq_zero, eq_comm (a := c (circleCosTwoMaxEquiv hδ r 1) * _), and_self]

/-- **`H₁` of the circle is `R`.** For `δ > 0`, every adapted pseudo-gradient, every choice of
orientations and every ring `R` of coefficients, the integral Morse homology of
`θ ↦ δ cos (2 (θ - r))` in degree `1` is isomorphic to `R`. -/
theorem nonempty_linearEquiv_homology_one_signedMorseComplex_circleCosTwo (hδ : 0 < δ)
    (hMS : hX.IsMorseSmale) :
    Nonempty ((hMS.signedMorseComplex 𝔬 hf R).homology 1 ≃ₗ[R] R) := by
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  set K := hMS.signedMorseComplex 𝔬 hf R
  set ε : Fin 2 → R := fun j ↦ (hX.fundamentalSign 𝔬 oM (circleCosTwoMaxCrit δ r j) : R)
  have hε (j : Fin 2) : ε j * ε j = 1 :=
    fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  -- The fundamental cycle `z = ε₀ p₀ + ε₁ p₁` spans the cycles, freely.
  set z := Finsupp.single (circleCosTwoMaxEquiv hδ r 0) (ε 0) +
    Finsupp.single (circleCosTwoMaxEquiv hδ r 1) (ε 1)
  have hz (j : Fin 2) : z (circleCosTwoMaxEquiv hδ r j) = ε j := by
    fin_cases j <;> simp [z, (circleCosTwoMaxEquiv hδ r).injective.eq_iff]
  set φ := LinearMap.toSpanSingleton R _ z
  have hφ : Injective φ := fun a b hab ↦ by
    have h := congrArg (fun c ↦ c (circleCosTwoMaxEquiv hδ r 0) * ε 0) hab
    simpa [φ, hz, mul_assoc, hε] using h
  have hrange : LinearMap.range φ = LinearMap.ker (hX.signedMorseBoundaryAt 𝔬 hf R 0) := by
    ext c
    rw [LinearMap.mem_range, LinearMap.mem_ker,
      signedMorseBoundaryAt_zero_circleCosTwo_eq_zero_iff hδ, ← circleCosTwoMaxEquiv_apply hδ 0,
      ← circleCosTwoMaxEquiv_apply hδ 1]
    constructor
    · rintro ⟨a, rfl⟩
      have h : φ a (circleCosTwoMaxEquiv hδ r 0) * ε 0 =
          φ a (circleCosTwoMaxEquiv hδ r 1) * ε 1 := by
        simp [φ, hz, mul_assoc, hε]
      simpa only [ε] using h
    · intro h
      have h' : c (circleCosTwoMaxEquiv hδ r 0) * ε 0 = c (circleCosTwoMaxEquiv hδ r 1) * ε 1 := by
        simpa only [ε] using h
      refine ⟨c (circleCosTwoMaxEquiv hδ r 0) * ε 0, ?_⟩
      ext p
      obtain ⟨j, rfl⟩ := (circleCosTwoMaxEquiv hδ r).surjective p
      match j with
      | 0 => simp [φ, hz, mul_assoc, hε]
      | 1 =>
        simp only [φ, LinearMap.toSpanSingleton_apply, Finsupp.smul_apply, smul_eq_mul]
        rw [hz, h', mul_assoc, hε, mul_one]
  -- In degree `1` the homology is the kernel of `∂`, since there are no chains of index `2`.
  have hd21 : K.d 2 1 = 0 :=
    (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp : finrank ℝ ℝ < 2)).eq_of_src _ _
  have hg : ∀ j, j = 0 → LinearMap.ker (K.d 1 j).hom =
      LinearMap.ker (hX.signedMorseBoundaryAt 𝔬 hf R 0) := by
    rintro j rfl
    exact congrArg LinearMap.ker (LinearMap.ext (hMS.signedMorseComplex_d_apply 0))
  have e₁ := K.homologyLinearEquivKerOfIncomingDEqZero (by simp) rfl hd21
  have e₂ := LinearEquiv.ofEq (LinearMap.ker (K.d 1 ((ComplexShape.down ℕ).next 1)).hom)
    (LinearMap.range φ) ((hg _ (ChainComplex.next_nat_succ 0)).trans hrange.symm)
  exact ⟨e₁.trans (e₂.trans (LinearEquiv.ofInjective φ hφ).symm)⟩

/-- **The boundaries of degree zero of the circle.** For `δ > 0`, every adapted pseudo-gradient
and every choice of orientations, a chain `c` of index `0` with coefficients in a ring `R` is an
integral Morse boundary exactly when its signed augmentation `c(q₀) η₀ + c(q₁) η₁` vanishes, where
`η_i = ±1` is the augmentation sign of the minimum `q_i`. -/
theorem mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) :
    c ∈ LinearMap.range (hX.signedMorseBoundaryAt 𝔬 hf R 0) ↔
      c ⟨circleCosTwoMinCrit δ r 0, manifoldMorseIndex_circleCosTwoMinCrit hδ r 0⟩ *
          (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : R) +
        c ⟨circleCosTwoMinCrit δ r 1, manifoldMorseIndex_circleCosTwoMinCrit hδ r 1⟩ *
          (𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) : R) = 0 := by
  rw [LinearMap.mem_range, ← circleCosTwoMinEquiv_apply hδ 0, ← circleCosTwoMinEquiv_apply hδ 1]
  set oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)
  set ε : Fin 2 → R := fun j ↦ (hX.fundamentalSign 𝔬 oM (circleCosTwoMaxCrit δ r j) : R)
  set η : Fin 2 → R := fun i ↦ (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R)
  have hε (j : Fin 2) : ε j * ε j = 1 :=
    fundamentalSign_mul_self (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hη (i : Fin 2) : η i * η i = 1 :=
    𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  have hD (b) (i : Fin 2) : hX.signedMorseBoundaryAt 𝔬 hf R 0 b (circleCosTwoMinEquiv hδ r i) =
      (b (circleCosTwoMaxEquiv hδ r (i + 1)) * ε (i + 1) -
        b (circleCosTwoMaxEquiv hδ r i) * ε i) * η i :=
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sub_mul hδ b i
  -- The augmentation, in terms of the signs `η i`. `set` cannot fold the casts
  -- `(𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R)` into `η i` here, since they are
  -- beta-instances of the lambda defining `η` rather than syntactic occurrences of it, so we fold
  -- them by `change`, which holds by unfolding the local definition `η`.
  change _ ↔ c (circleCosTwoMinEquiv hδ r 0) * η 0 + c (circleCosTwoMinEquiv hδ r 1) * η 1 = 0
  constructor
  · -- The augmentation of a boundary vanishes.
    rintro ⟨b, rfl⟩
    simp only [hD, zero_add, Fin.reduceAdd, mul_assoc, hη, mul_one, sub_add_sub_cancel, sub_self]
  · -- If `c(q₀) η₀ + c(q₁) η₁ = 0`, then `c` is the boundary of `c(q₀) η₀ ε₁ p₁`.
    intro h
    refine ⟨Finsupp.single (circleCosTwoMaxEquiv hδ r 1) (c (circleCosTwoMinEquiv hδ r 0) *
      η 0 * ε 1), ?_⟩
    ext q
    obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
    rw [hD]
    match i with
    | 0 =>
      simp only [zero_add, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne ((circleCosTwoMaxEquiv hδ r).injective.ne zero_ne_one), zero_mul,
        sub_zero, mul_assoc, hε, mul_one, hη]
    | 1 =>
      have h' : c (circleCosTwoMinEquiv hδ r 1) =
          -(c (circleCosTwoMinEquiv hδ r 0) * η 0) * η 1 := by
        rw [← eq_neg_of_add_eq_zero_right h, mul_assoc, hη, mul_one]
      simp only [h', Fin.reduceAdd, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne ((circleCosTwoMaxEquiv hδ r).injective.ne zero_ne_one), zero_mul,
        zero_sub, mul_assoc, hε, mul_one, neg_mul]

/-- **`H₀` of the circle is `R`.** For `δ > 0`, every adapted pseudo-gradient, every choice of
orientations and every ring `R` of coefficients, the integral Morse homology of
`θ ↦ δ cos (2 (θ - r))` in degree `0` is isomorphic to `R`. The boundaries are described by
`mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff`. -/
theorem nonempty_linearEquiv_homology_zero_signedMorseComplex_circleCosTwo (hδ : 0 < δ)
    (hMS : hX.IsMorseSmale) :
    Nonempty ((hMS.signedMorseComplex 𝔬 hf R).homology 0 ≃ₗ[R] R) := by
  set K := hMS.signedMorseComplex 𝔬 hf R
  set η : Fin 2 → R := fun i ↦ (𝔬.augmentationSign (circleCosTwoMinCrit δ r i) : R)
  have hη (i : Fin 2) : η i * η i = 1 :=
    𝔬.augmentationSign_mul_self (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  -- The augmentation `ψ c = c(q₀) η₀ + c(q₁) η₁` is onto, with kernel the boundaries.
  let ψ : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) →ₗ[R] R :=
    LinearMap.mulRight R (η 0) ∘ₗ Finsupp.lapply (circleCosTwoMinEquiv hδ r 0) +
      LinearMap.mulRight R (η 1) ∘ₗ Finsupp.lapply (circleCosTwoMinEquiv hδ r 1)
  have hψ : Surjective ψ := fun a ↦ ⟨Finsupp.single (circleCosTwoMinEquiv hδ r 0) (a * η 0), by
    simp [ψ, (circleCosTwoMinEquiv hδ r).injective.eq_iff, mul_assoc, hη]⟩
  have hexact : Function.Exact (hX.signedMorseBoundaryAt 𝔬 hf R 0) ψ := fun c ↦ by
    rw [← LinearMap.coe_range, SetLike.mem_coe,
      mem_range_signedMorseBoundaryAt_zero_circleCosTwo_iff hδ]
    simp [ψ, η, circleCosTwoMinEquiv_apply]
  -- In degree `0` the homology is the cokernel of `∂`.
  have hd : (K.d (0 + 1) 0).hom = hX.signedMorseBoundaryAt 𝔬 hf R 0 :=
    LinearMap.ext (hMS.signedMorseComplex_d_apply 0)
  rw [← hd, ← ChainComplex.prev ℕ 0] at hexact
  exact ⟨(K.homologyLinearEquivQuotOfOutgoingDEqZero rfl ChainComplex.next_nat_zero
    (K.shape 0 0 (by simp))).trans (hexact.linearEquivOfSurjective hψ)⟩

/-- **Morphisms out of the integral Morse complex of the circle are determined on the critical
points.** For `δ > 0`, two morphisms from the integral Morse complex of `θ ↦ δ cos (2 (θ - r))` to a
chain complex of `R`-modules agree when they agree on the minima `q_i` in degree `0` and on the
maxima `p_j` in degree `1`: there are no other critical points, and no chains of higher index. -/
theorem signedMorseComplex_circleCosTwo_hom_ext (hδ : 0 < δ)
    {hMS : hX.IsMorseSmale}
    {C : ChainComplex (ModuleCat R) ℕ} {F G : hMS.signedMorseComplex 𝔬 hf R ⟶ C}
    (h₀ : ∀ i, (F.f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ 1) =
      (G.f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ 1))
    (h₁ : ∀ j, (F.f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ 1) =
      (G.f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ 1)) :
    F = G := by
  ext n : 1
  match n with
  | 0 =>
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_)
    obtain ⟨i, hi⟩ :=
      exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r p.val.property p.property
    obtain rfl : p = ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ :=
      Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMinCrit, hi]))
    exact h₀ i
  | 1 =>
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_)
    obtain ⟨j, hj⟩ :=
      exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r p.val.property p.property
    obtain rfl : p = ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ :=
      Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMaxCrit, hj]))
    exact h₁ j
  | n + 2 =>
    -- There are no chains of index `n + 2`.
    exact (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp)).eq_of_src _ _

/-! ### The exchange of the critical points and the chain homotopy `K = -I` -/

/-- The exchange `p_j ↦ p_{j + 1}` of the two maxima. -/
private noncomputable def circleCosTwoMaxSwap (hδ : 0 < δ) (r : ℝ) :
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} ≃
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} :=
  (circleCosTwoMaxEquiv hδ r).permCongr (Equiv.addRight 1)

/-- The exchange `q_i ↦ q_{i + 1}` of the two minima. -/
private noncomputable def circleCosTwoMinSwap (hδ : 0 < δ) (r : ℝ) :
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} ≃
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} :=
  (circleCosTwoMinEquiv hδ r).permCongr (Equiv.addRight 1)

private theorem circleCosTwoMaxSwap_apply (hδ : 0 < δ) (j : Fin 2) :
    circleCosTwoMaxSwap hδ r (circleCosTwoMaxEquiv hδ r j) =
      circleCosTwoMaxEquiv hδ r (j + 1) := by
  simp [circleCosTwoMaxSwap, Equiv.permCongr_apply]

private theorem circleCosTwoMinSwap_apply (hδ : 0 < δ) (i : Fin 2) :
    circleCosTwoMinSwap hδ r (circleCosTwoMinEquiv hδ r i) =
      circleCosTwoMinEquiv hδ r (i + 1) := by
  simp [circleCosTwoMinSwap, Equiv.permCongr_apply]

private theorem circleCosTwoMaxSwap_symm_apply (hδ : 0 < δ) (j : Fin 2) :
    (circleCosTwoMaxSwap hδ r).symm (circleCosTwoMaxEquiv hδ r j) =
      circleCosTwoMaxEquiv hδ r (j + 1) := by
  rw [Equiv.symm_apply_eq, circleCosTwoMaxSwap_apply]
  fin_cases j <;> rfl

private theorem circleCosTwoMinSwap_symm_apply (hδ : 0 < δ) (i : Fin 2) :
    (circleCosTwoMinSwap hδ r).symm (circleCosTwoMinEquiv hδ r i) =
      circleCosTwoMinEquiv hδ r (i + 1) := by
  rw [Equiv.symm_apply_eq, circleCosTwoMinSwap_apply]
  fin_cases i <;> rfl

/-- The map `q_i ↦ -p_i` from the chains of index `0` to those of index `1`. -/
private noncomputable def circleCosTwoHomotopyMap (hδ : 0 < δ) (r : ℝ) :
    ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) →ₗ[R]
    ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) :=
  -(Finsupp.domLCongr
    ((circleCosTwoMinEquiv hδ r).symm.trans (circleCosTwoMaxEquiv hδ r))).toLinearMap

private theorem circleCosTwoHomotopyMap_apply (hδ : 0 < δ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 0} →₀ R) (j : Fin 2) :
    circleCosTwoHomotopyMap hδ r c (circleCosTwoMaxEquiv hδ r j) =
      -c (circleCosTwoMinEquiv hδ r j) := by
  simp [circleCosTwoHomotopyMap, Finsupp.domLCongr_apply]

private theorem circleCosTwoHomotopyMap_single (hδ : 0 < δ) (i : Fin 2) (a : R) :
    circleCosTwoHomotopyMap hδ r (Finsupp.single (circleCosTwoMinEquiv hδ r i) a) =
      Finsupp.single (circleCosTwoMaxEquiv hδ r i) (-a) := by
  simp [circleCosTwoHomotopyMap]

variable (hδ : 0 < δ)
  (hMS : hX.IsMorseSmale)
  (hD : ∀ i j : Fin 2, hX.signedMorseBoundaryCoeff 𝔬 (circleCosTwoMaxCrit δ r j)
    (circleCosTwoMinCrit δ r i) = if i = j then 1 else -1)

include hD in
/-- When the differential is `I - S`, `(∂ c)(q_i) = c(p_i) - c(p_{i + 1})`. -/
private theorem signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ R) (i : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 c (circleCosTwoMinEquiv hδ r i) =
      c (circleCosTwoMaxEquiv hδ r i) - c (circleCosTwoMaxEquiv hδ r (i + 1)) := by
  rw [signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_eq_sum, Fin.sum_univ_two, hD, hD]
  fin_cases i <;> simp <;> abel

include hD in
/-- `∂ ∘ S = S ∘ ∂` on chains of index `1`, when the differential is `I - S`. -/
private theorem signedMorseBoundaryAt_zero_comp_domLCongr_circleCosTwoMaxSwap :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 ∘ₗ
        (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap ∘ₗ
        hX.signedMorseBoundaryAt 𝔬 hf R 0 := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun q ↦ ?_
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply,
    Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply, circleCosTwoMinSwap_symm_apply,
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite hδ hD,
    circleCosTwoMaxSwap_symm_apply]

include hD in
/-- `D K + I = S` on chains of index `0`, when the differential is `D = I - S` and `K = -I`. -/
private theorem signedMorseBoundaryAt_zero_comp_circleCosTwoHomotopyMap_add_id :
    hX.signedMorseBoundaryAt 𝔬 hf R 0 ∘ₗ circleCosTwoHomotopyMap hδ r + LinearMap.id =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun q ↦ ?_
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.add_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,
    circleCosTwoMinSwap_symm_apply,
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite hδ hD,
    circleCosTwoHomotopyMap_apply]
  abel

include hD in
/-- `K D + I = S` on chains of index `1`, when the differential is `D = I - S` and `K = -I`. -/
private theorem circleCosTwoHomotopyMap_comp_signedMorseBoundaryAt_zero_add_id :
    circleCosTwoHomotopyMap hδ r ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf R 0 + LinearMap.id =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap := by
  refine LinearMap.ext fun c ↦ Finsupp.ext fun p ↦ ?_
  obtain ⟨j, rfl⟩ := (circleCosTwoMaxEquiv hδ r).surjective p
  simp only [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.id_apply, Finsupp.add_apply,
    LinearEquiv.coe_toLinearMap, Finsupp.domLCongr_apply, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply,
    circleCosTwoMaxSwap_symm_apply, circleCosTwoHomotopyMap_apply,
    signedMorseBoundaryAt_zero_apply_circleCosTwoMinEquiv_of_eq_ite hδ hD]
  abel

variable (R 𝔬 hf) in
/-- The degree-`n` component of `circleCosTwoExchange`. -/
private noncomputable def circleCosTwoExchangeF :
    (n : ℕ) → (hMS.signedMorseComplex 𝔬 hf R).X n ⟶ (hMS.signedMorseComplex 𝔬 hf R).X n
  | 0 => ModuleCat.ofHom (Finsupp.domLCongr (circleCosTwoMinSwap hδ r)).toLinearMap
  | 1 => ModuleCat.ofHom (Finsupp.domLCongr (circleCosTwoMaxSwap hδ r)).toLinearMap
  | _ + 2 => CategoryTheory.CategoryStruct.id _

variable (R 𝔬 hf) in
/-- The components of `circleCosTwoExchangeHomotopy`: `K = -I` from degree `0` to degree `1`,
and `0` otherwise. -/
private noncomputable def circleCosTwoExchangeHomotopyHom :
    (i j : ℕ) → (hMS.signedMorseComplex 𝔬 hf R).X i ⟶ (hMS.signedMorseComplex 𝔬 hf R).X j
  | 0, 1 => ModuleCat.ofHom (circleCosTwoHomotopyMap hδ r)
  | _, _ => 0

/-- The differential from degree `1` to degree `0`, as a linear map, is the graded boundary. -/
private theorem signedMorseComplex_d_one_zero_hom :
    ((hMS.signedMorseComplex 𝔬 hf R).d 1 0).hom = hX.signedMorseBoundaryAt 𝔬 hf R 0 :=
  LinearMap.ext (hMS.signedMorseComplex_d_apply 0)

/-- In degree `0`, `circleCosTwoExchangeF` is the exchange of the minima. -/
private theorem circleCosTwoExchangeF_zero_hom :
    (circleCosTwoExchangeF R 𝔬 hf hδ hMS 0).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap :=
  rfl

/-- In degree `1`, `circleCosTwoExchangeF` is the exchange of the maxima. -/
private theorem circleCosTwoExchangeF_one_hom :
    (circleCosTwoExchangeF R 𝔬 hf hδ hMS 1).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap :=
  rfl

/-- From degree `0` to degree `1`, `circleCosTwoExchangeHomotopyHom` is `K = -I`. -/
private theorem circleCosTwoExchangeHomotopyHom_zero_one_hom :
    (circleCosTwoExchangeHomotopyHom R 𝔬 hf hδ hMS 0 1).hom = circleCosTwoHomotopyMap hδ r :=
  rfl

/-- From degree `1` to degree `2`, `circleCosTwoExchangeHomotopyHom` vanishes. -/
private theorem circleCosTwoExchangeHomotopyHom_one_two :
    circleCosTwoExchangeHomotopyHom R 𝔬 hf hδ hMS 1 2 = 0 :=
  rfl

include hD in
variable (R hf) in
/-- **The exchange `S` of the critical points of the circle.** For `δ > 0`, an adapted
pseudo-gradient and orientations for which the integral Morse differential of
`θ ↦ δ cos (2 (θ - r))` is `I - S` (the coefficient of `q_i` in `∂ p_j` is `1` for `i = j` and
`-1` otherwise, as for the orientations of
`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_circleCosTwo_eq_ite`), the exchange
`p_j ↦ p_{j + 1}`, `q_i ↦ q_{i + 1}` of the two maxima and of the two minima is a chain map of the
integral Morse complex. -/
noncomputable def circleCosTwoExchange :
    hMS.signedMorseComplex 𝔬 hf R ⟶ hMS.signedMorseComplex 𝔬 hf R where
  f := circleCosTwoExchangeF R 𝔬 hf hδ hMS
  comm' := by
    rintro (_ | _ | n) j (h : j + 1 = _)
    · omega
    · obtain rfl : j = 0 := by omega
      ext1
      rw [ModuleCat.hom_comp, ModuleCat.hom_comp, signedMorseComplex_d_one_zero_hom,
        circleCosTwoExchangeF_zero_hom, circleCosTwoExchangeF_one_hom]
      exact signedMorseBoundaryAt_zero_comp_domLCongr_circleCosTwoMaxSwap hδ hD
    · -- There are no chains of index `n + 2`.
      exact (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp)).eq_of_src _ _

/-- In degree `0`, `circleCosTwoExchange` is the exchange of the minima. -/
private theorem circleCosTwoExchange_f_zero_hom :
    ((circleCosTwoExchange R hf hδ hMS hD).f 0).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMinSwap hδ r)).toLinearMap :=
  circleCosTwoExchangeF_zero_hom hδ hMS

/-- In degree `1`, `circleCosTwoExchange` is the exchange of the maxima. -/
private theorem circleCosTwoExchange_f_one_hom :
    ((circleCosTwoExchange R hf hδ hMS hD).f 1).hom =
      (Finsupp.domLCongr (R := R) (M := R) (circleCosTwoMaxSwap hδ r)).toLinearMap :=
  circleCosTwoExchangeF_one_hom hδ hMS

/-- The exchange `S` sends the minimum `q_i` to `q_{i + 1}`. -/
@[simp]
theorem circleCosTwoExchange_f_zero_single (i : Fin 2) (a : R) :
    ((circleCosTwoExchange R hf hδ hMS hD).f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ a) =
      Finsupp.single
        ⟨circleCosTwoMinCrit δ r (i + 1), manifoldMorseIndex_circleCosTwoMinCrit hδ r (i + 1)⟩ a :=
  (Finsupp.domLCongr_single _ _ _).trans
    (congrArg (Finsupp.single · a) (circleCosTwoMinSwap_apply hδ i))

/-- The exchange `S` sends the maximum `p_j` to `p_{j + 1}`. -/
@[simp]
theorem circleCosTwoExchange_f_one_single (j : Fin 2) (a : R) :
    ((circleCosTwoExchange R hf hδ hMS hD).f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩ a) =
      Finsupp.single
        ⟨circleCosTwoMaxCrit δ r (j + 1), manifoldMorseIndex_circleCosTwoMaxCrit hδ r (j + 1)⟩ a :=
  (Finsupp.domLCongr_single _ _ _).trans
    (congrArg (Finsupp.single · a) (circleCosTwoMaxSwap_apply hδ j))

variable (R hf) in
/-- **The chain homotopy `K = -I` between the exchange and the identity.** When the integral Morse
differential of `θ ↦ δ cos (2 (θ - r))` is `D = I - S`, the map `K = -I : q_i ↦ -p_i` from
degree `0` to degree `1` satisfies `D K = S - I` in degree `0` and `K D = S - I` in degree `1`, so
it is a chain homotopy from the exchange `S` to the identity. -/
noncomputable def circleCosTwoExchangeHomotopy :
    Homotopy (circleCosTwoExchange R hf hδ hMS hD) (CategoryTheory.CategoryStruct.id _) where
  hom := circleCosTwoExchangeHomotopyHom R 𝔬 hf hδ hMS
  zero
    | 0, 1, h => absurd rfl h
    | 0, 0, _ => rfl
    | 0, _ + 2, _ => rfl
    | _ + 1, _, _ => rfl
  comm
    | 0 => by
      -- In degree `0`: `S = D K + I`.
      rw [Homotopy.dNext_zero_chainComplex,
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl), zero_add, HomologicalComplex.id_f]
      ext1
      rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, circleCosTwoExchange_f_zero_hom,
        circleCosTwoExchangeHomotopyHom_zero_one_hom, signedMorseComplex_d_one_zero_hom]
      exact (signedMorseBoundaryAt_zero_comp_circleCosTwoHomotopyMap_add_id hδ hD).symm
    | 1 => by
      -- In degree `1`: `S = K D + I`.
      rw [dNext_eq _ (show (ComplexShape.down ℕ).Rel 1 0 from rfl),
        prevD_eq _ (show (ComplexShape.down ℕ).Rel 2 1 from rfl), HomologicalComplex.id_f,
        circleCosTwoExchangeHomotopyHom_one_two, CategoryTheory.Limits.zero_comp, add_zero]
      ext1
      rw [ModuleCat.hom_add, ModuleCat.hom_comp, ModuleCat.hom_id, circleCosTwoExchange_f_one_hom,
        circleCosTwoExchangeHomotopyHom_zero_one_hom, signedMorseComplex_d_one_zero_hom]
      exact (circleCosTwoHomotopyMap_comp_signedMorseBoundaryAt_zero_add_id hδ hD).symm
    | n + 2 => (hMS.isZero_signedMorseComplex_X_of_finrank_lt (by simp)).eq_of_src _ _

/-- The chain homotopy `K` sends the minimum `q_i` to `-p_i`. -/
@[simp]
theorem circleCosTwoExchangeHomotopy_hom_zero_one_single (i : Fin 2) (a : R) :
    ((circleCosTwoExchangeHomotopy R hf hδ hMS hD).hom 0 1).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩ a) =
      Finsupp.single ⟨circleCosTwoMaxCrit δ r i, manifoldMorseIndex_circleCosTwoMaxCrit hδ r i⟩
        (-a) :=
  circleCosTwoHomotopyMap_single hδ i a

/-- **The exchange acts trivially on the integral Morse homology of the circle.** When the integral
Morse differential of `θ ↦ δ cos (2 (θ - r))` is `I - S`, the exchange `S` of the critical points
induces the identity on homology in every degree, being chain homotopic to the identity through
`K = -I`. -/
theorem homologyMap_circleCosTwoExchange (n : ℕ) :
    HomologicalComplex.homologyMap (circleCosTwoExchange R hf hδ hMS hD) n =
      CategoryTheory.CategoryStruct.id _ :=
  ((circleCosTwoExchangeHomotopy R hf hδ hMS hD).homologyMap_eq n).trans
    (HomologicalComplex.homologyMap_id _ n)

end Homology

end IsAdaptedPseudoGradient

end TauCeti

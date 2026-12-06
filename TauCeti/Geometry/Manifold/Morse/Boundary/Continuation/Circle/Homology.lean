/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Rotating
public import TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Signed.Hom

/-!
# The circle continuation maps on integral Morse homology

On the circle `S¹ = ℝ ⧸ 2πℤ`, the function `f_r(θ) = δ cos (2 (θ - r))` with `δ > 0` has the
maxima `p_j(r) = r + j π` and the minima `q_j(r) = r + π / 2 + j π`, `j ∈ ℤ/2`. Orient the unstable
lines of both maxima by `+∂_θ` and both minima negatively, so that the integral Morse differential
is `D = I - S`, where `S` exchanges the two labels
(`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_circleCosTwo_eq_ite`). This file
studies continuation maps between such complexes that *shift the labels*: integral continuation
maps from `f_{r₀}` to `f_{r₁}` sending `p_j(r₀)` to `p_{j + k}(r₁)` and `q_j(r₀)` to `q_{j + k}(r₁)`
for a fixed `k ∈ ℤ/2`. These are the integral continuation maps of the rotating continuation fields
of `TauCeti.Geometry.Manifold.Morse.Boundary.Continuation.Circle.Rotating`, for all large rates.

* Such a map commutes with the differentials, since both are `I - S` and the shift commutes with
  the exchange (`signedMorseBoundary_comp_signedContinuationMap_circleCosTwo`), so it is a morphism
  of integral Morse complexes, `TauCeti.IsAdaptedPseudoGradient.signedContinuationHom`.
* If `Φ` shifts the labels from `f_{r₀}` to `f_{r₁}` by `k`, `Ψ` from `f_{r₁}` to `f_{r₂}` by `k'`
  and `Θ` from `f_{r₀}` to `f_{r₂}` by `m`, then the morphism of `Θ` is the composite of those of
  `Φ` and `Ψ` when `m = k + k'` (`signedContinuationHom_circleCosTwo_eq_comp`), and that composite
  followed by the exchange `S` of `f_{r₂}` when `m = k + k' + 1`
  (`signedContinuationHom_circleCosTwo_eq_comp_comp_circleCosTwoExchange`). In the second case the
  morphism of `Θ` is not the composite, over any nontrivial ring
  (`signedContinuationHom_circleCosTwo_ne_comp`).
* Whatever the shifts, the morphism of `Θ` and the composite agree on homology
  (`homologyMap_signedContinuationHom_circleCosTwo_eq_comp`): `S` is chain homotopic to the
  identity through `K = -I` (`TauCeti.IsAdaptedPseudoGradient.circleCosTwoExchangeHomotopy`).

**The third-turns.** Let `ρ` be smooth, `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`, let
`Γ₁ = r₀ + (π / 3) ρ` run from `r₀` to `r₁ = r₀ + π / 3`, let `Γ₂ = r₁ + (π / 3) ρ` run from `r₁`
to `r₂ = r₁ + π / 3`, and let their concatenation at double speed be
`Γ₂ * Γ₁ = r₀ + (π / 3) ρ (2 t) + (π / 3) ρ (2 t - 1)`. For all large rates `C`, each third-turn
keeps the tracked labels, `Φ_{Γ₁} = Φ_{Γ₂} = I`, while their concatenation exchanges them,
`Φ_{Γ₂ * Γ₁} = S`
(`eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_two_mul_pi_div_three` and its
companions). So `Φ_{Γ₂ * Γ₁} = S ∘ Φ_{Γ₂} ∘ Φ_{Γ₁} ≠ Φ_{Γ₂} ∘ Φ_{Γ₁}` on chains, but the two
agree on integral Morse homology, where `H₀ = H₁ = ℤ`
(`eventually_signedContinuationHom_concat_circleCosTwo`): integral continuation maps compose only
up to chain homotopy.

## Main results

In the namespace `TauCeti.IsAdaptedPseudoGradient`:

* `signedMorseBoundary_comp_signedContinuationMap_circleCosTwo`: a continuation map shifting the
  labels commutes with the differentials `I - S`.
* `signedContinuationHom_circleCosTwo_eq_comp`,
  `signedContinuationHom_circleCosTwo_eq_comp_comp_circleCosTwoExchange`: the morphism of a
  continuation map shifting the labels by `m` is the composite of those shifting them by `k` and
  `k'`, followed by the exchange when `m = k + k' + 1`.
* `signedContinuationHom_circleCosTwo_ne_comp`: in the second case it is not the composite.
* `homologyMap_signedContinuationHom_circleCosTwo_eq_comp`: on homology it is the composite.
* `eventually_signedContinuationHom_concat_circleCosTwo`: the third-turns `Γ₁`, `Γ₂` and their
  concatenation.

## References

* M. Hutchings, *Lecture notes on Morse homology (with an eye towards Floer theory and
  pseudoholomorphic curves)*, 2002, §4.1–4.2 (continuation maps over `ℤ` and their composition up
  to chain homotopy).
-/

public section

open CategoryTheory Filter Module
open scoped ContDiff Manifold Real

namespace TauCeti

local instance circleCosTwoHomologyTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

namespace IsAdaptedPseudoGradient

/-! ### Continuation maps shifting the labels -/

section Shift

variable {δ r₀ r₁ r₂ : ℝ} {X₀ X₁ X₂ : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  {hX₀ : IsAdaptedPseudoGradient (circleCosTwo δ r₀) X₀}
  {hX₁ : IsAdaptedPseudoGradient (circleCosTwo δ r₁) X₁}
  {hX₂ : IsAdaptedPseudoGradient (circleCosTwo δ r₂) X₂}
  {𝔬₀ : MorseOrientation (circleCosTwo δ r₀) X₀} {𝔬₁ : MorseOrientation (circleCosTwo δ r₁) X₁}
  {𝔬₂ : MorseOrientation (circleCosTwo δ r₂) X₂}
  {hf₀ : IsMorse 𝓘(ℝ) (circleCosTwo δ r₀)} {hf₁ : IsMorse 𝓘(ℝ) (circleCosTwo δ r₁)}
  {hf₂ : IsMorse 𝓘(ℝ) (circleCosTwo δ r₂)}
  {Φ Ψ Θ : AddCircle (2 * π) ≃ₘ^∞⟮𝓘(ℝ), 𝓘(ℝ)⟯ AddCircle (2 * π)} {R : Type*} [Ring R]

/-- **A continuation map shifting the labels is a chain map.** For `δ > 0`, let the integral Morse
differentials of `f_{r₀}` and `f_{r₁}` be `I - S`: the coefficient of `q_i` in the boundary of
`p_j` is `1` for `i = j` and `-1` otherwise. If the integral continuation map along `Φ` sends
`p_j(r₀)` to `p_{j + k}(r₁)` and `q_i(r₀)` to `q_{i + k}(r₁)`, then it commutes with the integral
Morse boundaries. -/
theorem signedMorseBoundary_comp_signedContinuationMap_circleCosTwo (hδ : 0 < δ)
    (hD₀ : ∀ i j : Fin 2, hX₀.signedMorseBoundaryCoeff 𝔬₀ (circleCosTwoMaxCrit δ r₀ j)
      (circleCosTwoMinCrit δ r₀ i) = if i = j then 1 else -1)
    (hD₁ : ∀ i j : Fin 2, hX₁.signedMorseBoundaryCoeff 𝔬₁ (circleCosTwoMaxCrit δ r₁ j)
      (circleCosTwoMinCrit δ r₁ i) = if i = j then 1 else -1)
    {k : Fin 2}
    (hmax : ∀ j, hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R
      (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMaxCrit δ r₁ (j + k)) 1)
    (hmin : ∀ i, hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R
      (Finsupp.single (circleCosTwoMinCrit δ r₀ i) 1) =
        Finsupp.single (circleCosTwoMinCrit δ r₁ (i + k)) 1) :
    hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R := by
  refine Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_
  simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
  obtain ⟨j, rfl | rfl⟩ := exists_eq_circleCosTwoMaxCrit_or_eq_circleCosTwoMinCrit hδ.ne' r₀ p
  · -- At a maximum: `D (p_{j + k}) = q_{j + k} - q_{j + k + 1}` is the shift of `q_j - q_{j + 1}`.
    rw [hmax, signedMorseBoundary_single_circleCosTwoMaxCrit_of_eq_ite hδ hD₁,
      signedMorseBoundary_single_circleCosTwoMaxCrit_of_eq_ite hδ hD₀, map_sub, hmin, hmin,
      add_right_comm]
  · -- At a minimum both sides vanish.
    rw [hmin, signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero hf₁
        (manifoldMorseIndex_circleCosTwoMinCrit hδ r₁ _),
      signedMorseBoundary_single_eq_zero_of_morseIndex_eq_zero hf₀
        (manifoldMorseIndex_circleCosTwoMinCrit hδ r₀ _), map_zero]

/-- A continuation map shifting the labels of the maxima by `k`, on the chains of index `1`. -/
private theorem signedContinuationMapAt_one_single_circleCosTwoMaxCrit (hδ : 0 < δ) {k : Fin 2}
    (hmax : ∀ j, hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R
      (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
        Finsupp.single (circleCosTwoMaxCrit δ r₁ (j + k)) 1) (j : Fin 2) (a : R) :
    hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R 1 (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r₀ j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r₀ j⟩ a) =
      Finsupp.single
        ⟨circleCosTwoMaxCrit δ r₁ (j + k), manifoldMorseIndex_circleCosTwoMaxCrit hδ r₁ (j + k)⟩
        a := by
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  rw [mapDomain_signedContinuationMapAt, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    ← Finsupp.smul_single_one (circleCosTwoMaxCrit δ r₀ j), map_smul, hmax,
    Finsupp.smul_single_one]

/-- A continuation map shifting the labels of the minima by `k`, on the chains of index `0`. -/
private theorem signedContinuationMapAt_zero_single_circleCosTwoMinCrit (hδ : 0 < δ) {k : Fin 2}
    (hmin : ∀ i, hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R
      (Finsupp.single (circleCosTwoMinCrit δ r₀ i) 1) =
        Finsupp.single (circleCosTwoMinCrit δ r₁ (i + k)) 1) (i : Fin 2) (a : R) :
    hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R 0 (Finsupp.single
        ⟨circleCosTwoMinCrit δ r₀ i, manifoldMorseIndex_circleCosTwoMinCrit hδ r₀ i⟩ a) =
      Finsupp.single
        ⟨circleCosTwoMinCrit δ r₁ (i + k), manifoldMorseIndex_circleCosTwoMinCrit hδ r₁ (i + k)⟩
        a := by
  refine Finsupp.mapDomain_injective Subtype.val_injective ?_
  rw [mapDomain_signedContinuationMapAt, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    ← Finsupp.smul_single_one (circleCosTwoMinCrit δ r₀ i), map_smul, hmin,
    Finsupp.smul_single_one]

/-- Two morphisms between the integral Morse complexes of `f_{r₀}` and `f_{r₁}` agree when they
agree on the minima in degree `0` and on the maxima in degree `1`: there are no other critical
points. -/
private theorem circleCosTwo_hom_ext (hδ : 0 < δ)
    {hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R = 0}
    {hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = 0}
    {F G : hX₀.signedMorseComplex 𝔬₀ hf₀ R hsq₀ ⟶ hX₁.signedMorseComplex 𝔬₁ hf₁ R hsq₁}
    (h₀ : ∀ i, (F.f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r₀ i, manifoldMorseIndex_circleCosTwoMinCrit hδ r₀ i⟩ 1) =
      (G.f 0).hom (Finsupp.single
        ⟨circleCosTwoMinCrit δ r₀ i, manifoldMorseIndex_circleCosTwoMinCrit hδ r₀ i⟩ 1))
    (h₁ : ∀ j, (F.f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r₀ j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r₀ j⟩ 1) =
      (G.f 1).hom (Finsupp.single
        ⟨circleCosTwoMaxCrit δ r₀ j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r₀ j⟩ 1)) :
    F = G := by
  ext n : 1
  match n with
  | 0 =>
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_)
    obtain ⟨i, hi⟩ :=
      exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r₀ p.val.property p.property
    obtain rfl : p = ⟨circleCosTwoMinCrit δ r₀ i, manifoldMorseIndex_circleCosTwoMinCrit hδ r₀ i⟩ :=
      Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMinCrit, hi]))
    exact h₀ i
  | 1 =>
    refine ModuleCat.hom_ext (Finsupp.lhom_ext' fun p ↦ LinearMap.ext_ring ?_)
    obtain ⟨j, hj⟩ :=
      exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r₀ p.val.property p.property
    obtain rfl : p = ⟨circleCosTwoMaxCrit δ r₀ j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r₀ j⟩ :=
      Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMaxCrit, hj]))
    exact h₁ j
  | n + 2 =>
    -- There are no chains of index `n + 2`.
    exact (isZero_signedMorseComplex_X_of_finrank_lt hsq₀ (by simp)).eq_of_src _ _

/-- A composite of a continuation morphism with any morphism, in degree `n`, applied to a chain. -/
private theorem signedContinuationHom_comp_f_hom_apply
    {hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R = 0}
    {hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = 0}
    (hcomm : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
      hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
    {C : ChainComplex (ModuleCat R) ℕ} (G : hX₁.signedMorseComplex 𝔬₁ hf₁ R hsq₁ ⟶ C) (n : ℕ)
    (c : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r₀) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r₀) p = n} →₀ R) :
    ((signedContinuationHom hsq₀ hsq₁ hcomm ≫ G).f n).hom c =
      (G.f n).hom (hX₀.signedContinuationMapAt hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R n c) := by
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact congrArg (G.f n).hom (signedContinuationHom_f_apply hsq₀ hsq₁ hcomm n c)

variable (hsq₀ : hX₀.signedMorseBoundary 𝔬₀ hf₀ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R = 0)
  (hsq₁ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R = 0)
  (hsq₂ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₂.signedMorseBoundary 𝔬₂ hf₂ R = 0)
  {k k' m : Fin 2}
  (hΦmax : ∀ j, hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R
    (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
      Finsupp.single (circleCosTwoMaxCrit δ r₁ (j + k)) 1)
  (hΦmin : ∀ i, hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R
    (Finsupp.single (circleCosTwoMinCrit δ r₀ i) 1) =
      Finsupp.single (circleCosTwoMinCrit δ r₁ (i + k)) 1)
  (hΨmax : ∀ j, hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R
    (Finsupp.single (circleCosTwoMaxCrit δ r₁ j) 1) =
      Finsupp.single (circleCosTwoMaxCrit δ r₂ (j + k')) 1)
  (hΨmin : ∀ i, hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R
    (Finsupp.single (circleCosTwoMinCrit δ r₁ i) 1) =
      Finsupp.single (circleCosTwoMinCrit δ r₂ (i + k')) 1)
  (hΘmax : ∀ j, hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R
    (Finsupp.single (circleCosTwoMaxCrit δ r₀ j) 1) =
      Finsupp.single (circleCosTwoMaxCrit δ r₂ (j + m)) 1)
  (hΘmin : ∀ i, hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R
    (Finsupp.single (circleCosTwoMinCrit δ r₀ i) 1) =
      Finsupp.single (circleCosTwoMinCrit δ r₂ (i + m)) 1)
  (hcommΦ : hX₁.signedMorseBoundary 𝔬₁ hf₁ R ∘ₗ hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R =
    hX₀.signedContinuationMap hX₁ 𝔬₀ 𝔬₁ Φ hf₁ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)
  (hcommΨ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R =
    hX₁.signedContinuationMap hX₂ 𝔬₁ 𝔬₂ Ψ hf₂ R ∘ₗ hX₁.signedMorseBoundary 𝔬₁ hf₁ R)
  (hcommΘ : hX₂.signedMorseBoundary 𝔬₂ hf₂ R ∘ₗ hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R =
    hX₀.signedContinuationMap hX₂ 𝔬₀ 𝔬₂ Θ hf₂ R ∘ₗ hX₀.signedMorseBoundary 𝔬₀ hf₀ R)

include hΦmax hΦmin hΨmax hΨmin hΘmax hΘmin

/-- **Continuation maps shifting the labels compose.** For `δ > 0`, let `Φ`, `Ψ` and `Θ` be
diffeomorphisms of the circle whose integral continuation maps shift the labels of the critical
points by `k` from `f_{r₀}` to `f_{r₁}`, by `k'` from `f_{r₁}` to `f_{r₂}` and by `m = k + k'` from
`f_{r₀}` to `f_{r₂}`. Then the continuation morphism of `Θ` is the composite of those of `Φ` and
`Ψ`. -/
theorem signedContinuationHom_circleCosTwo_eq_comp (hδ : 0 < δ) (hm : m = k + k') :
    signedContinuationHom hsq₀ hsq₂ hcommΘ =
      signedContinuationHom hsq₀ hsq₁ hcommΦ ≫ signedContinuationHom hsq₁ hsq₂ hcommΨ := by
  subst hm
  refine circleCosTwo_hom_ext hδ (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [signedContinuationHom_comp_f_hom_apply, signedContinuationHom_f_apply,
      signedContinuationMapAt_zero_single_circleCosTwoMinCrit hδ hΦmin,
      signedContinuationMapAt_zero_single_circleCosTwoMinCrit hδ hΨmin,
      signedContinuationMapAt_zero_single_circleCosTwoMinCrit hδ hΘmin, add_assoc]
    rfl
  · simp only [signedContinuationHom_comp_f_hom_apply, signedContinuationHom_f_apply,
      signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΦmax,
      signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΨmax,
      signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΘmax, add_assoc]
    rfl

/-- **Continuation maps shifting the labels compose up to the exchange.** For `δ > 0`, let `Φ`,
`Ψ` and `Θ` be diffeomorphisms of the circle whose integral continuation maps shift the labels of
the critical points by `k` from `f_{r₀}` to `f_{r₁}`, by `k'` from `f_{r₁}` to `f_{r₂}` and by
`m = k + k' + 1` from `f_{r₀}` to `f_{r₂}`, where the integral Morse differential of `f_{r₂}` is
`I - S`. Then the continuation morphism of `Θ` is the composite of those of `Φ` and `Ψ`, followed by
the exchange `S` of the critical points of `f_{r₂}`. -/
theorem signedContinuationHom_circleCosTwo_eq_comp_comp_circleCosTwoExchange (hδ : 0 < δ)
    (hD₂ : ∀ i j : Fin 2, hX₂.signedMorseBoundaryCoeff 𝔬₂ (circleCosTwoMaxCrit δ r₂ j)
      (circleCosTwoMinCrit δ r₂ i) = if i = j then 1 else -1)
    (hm : m = k + k' + 1) :
    signedContinuationHom hsq₀ hsq₂ hcommΘ =
      signedContinuationHom hsq₀ hsq₁ hcommΦ ≫ signedContinuationHom hsq₁ hsq₂ hcommΨ ≫
        circleCosTwoExchange hδ hsq₂ hD₂ := by
  subst hm
  refine circleCosTwo_hom_ext hδ (fun i ↦ ?_) (fun j ↦ ?_)
  · simp only [signedContinuationHom_comp_f_hom_apply, signedContinuationHom_f_apply,
      signedContinuationMapAt_zero_single_circleCosTwoMinCrit hδ hΦmin,
      signedContinuationMapAt_zero_single_circleCosTwoMinCrit hδ hΨmin,
      signedContinuationMapAt_zero_single_circleCosTwoMinCrit hδ hΘmin,
      circleCosTwoExchange_f_zero_single, add_assoc]
    rfl
  · simp only [signedContinuationHom_comp_f_hom_apply, signedContinuationHom_f_apply,
      signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΦmax,
      signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΨmax,
      signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΘmax,
      circleCosTwoExchange_f_one_single, add_assoc]
    rfl

omit hΦmin hΨmin hΘmin in
/-- **Continuation maps shifting the labels do not compose strictly.** In the setting of
`IsAdaptedPseudoGradient.signedContinuationHom_circleCosTwo_eq_comp_comp_circleCosTwoExchange`,
over a nontrivial ring, the continuation morphism of `Θ`, shifting the labels by `k + k' + 1`, is
not the composite of those of `Φ` and `Ψ`, which shifts them by `k + k'`: the two send the maximum
`p_0(r₀)` to different maxima of `f_{r₂}`. -/
theorem signedContinuationHom_circleCosTwo_ne_comp [Nontrivial R] (hδ : 0 < δ)
    (hm : m = k + k' + 1) :
    signedContinuationHom hsq₀ hsq₂ hcommΘ ≠
      signedContinuationHom hsq₀ hsq₁ hcommΦ ≫ signedContinuationHom hsq₁ hsq₂ hcommΨ := by
  subst hm
  intro h
  have h₁ := congrArg (fun F ↦ (F.f 1).hom (Finsupp.single
    ⟨circleCosTwoMaxCrit δ r₀ 0, manifoldMorseIndex_circleCosTwoMaxCrit hδ r₀ 0⟩ (1 : R))) h
  simp only [signedContinuationHom_comp_f_hom_apply, signedContinuationHom_f_apply,
    signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΦmax,
    signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΨmax,
    signedContinuationMapAt_one_single_circleCosTwoMaxCrit hδ hΘmax] at h₁
  have h₂ := (circleCosTwoMaxCrit_inj δ r₂).1
    (Subtype.mk.inj ((Finsupp.single_left_inj one_ne_zero).1 h₁))
  have key : ∀ a b : Fin 2, (0 : Fin 2) + (a + b + 1) ≠ 0 + a + b := by decide
  exact key k k' h₂

/-- **Continuation maps shifting the labels compose on homology.** For `δ > 0`, let `Φ`, `Ψ` and
`Θ` be diffeomorphisms of the circle whose integral continuation maps shift the labels of the
critical points by any `k` from `f_{r₀}` to `f_{r₁}`, `k'` from `f_{r₁}` to `f_{r₂}` and `m` from
`f_{r₀}` to `f_{r₂}`, where the integral Morse differential of `f_{r₂}` is `I - S`. Then on integral
Morse homology, in every degree, the continuation map of `Θ` is the composite of those of `Φ` and
`Ψ`. -/
theorem homologyMap_signedContinuationHom_circleCosTwo_eq_comp (hδ : 0 < δ)
    (hD₂ : ∀ i j : Fin 2, hX₂.signedMorseBoundaryCoeff 𝔬₂ (circleCosTwoMaxCrit δ r₂ j)
      (circleCosTwoMinCrit δ r₂ i) = if i = j then 1 else -1)
    (n : ℕ) :
    HomologicalComplex.homologyMap (signedContinuationHom hsq₀ hsq₂ hcommΘ) n =
      HomologicalComplex.homologyMap (signedContinuationHom hsq₀ hsq₁ hcommΦ) n ≫
        HomologicalComplex.homologyMap (signedContinuationHom hsq₁ hsq₂ hcommΨ) n := by
  rw [← HomologicalComplex.homologyMap_comp]
  have key : ∀ a b c : Fin 2, c = a + b ∨ c = a + b + 1 := by decide
  obtain hm | hm := key k k' m
  · rw [signedContinuationHom_circleCosTwo_eq_comp hsq₀ hsq₁ hsq₂ hΦmax hΦmin hΨmax hΨmin hΘmax
      hΘmin hcommΦ hcommΨ hcommΘ hδ hm]
  · rw [signedContinuationHom_circleCosTwo_eq_comp_comp_circleCosTwoExchange hsq₀ hsq₁ hsq₂ hΦmax
      hΦmin hΨmax hΨmin hΘmax hΘmin hcommΦ hcommΨ hcommΘ hδ hD₂ hm,
      HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp,
      homologyMap_circleCosTwoExchange, Category.comp_id, HomologicalComplex.homologyMap_comp]

end Shift

/-! ### The third-turns and their concatenation -/

section ThirdTurns

variable {δ : ℝ} {X : (θ : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) θ}
  (hX : IsAdaptedPseudoGradient (circleCosTwo δ 0) X) {ρ : ℝ → ℝ} (hρ : ContDiff ℝ ∞ ρ)
  (h0 : ∀ t ≤ 1 / 3, ρ t = 0) (h1 : ∀ t ≥ 2 / 3, ρ t = 1) (hδ : 0 < δ) {R : Type*} [Ring R]
include hρ h0 h1 hδ

/-- For all large rates, the third-turn `s + (π / 3) ρ` from `f_s` to `f_{s'}`, `s' = s + π / 3`,
keeps the labels of the critical points. -/
private theorem eventually_signedContinuationMap_single_third_turn {s s' : ℝ} (hs : s + π / 3 = s')
    {𝔬 : MorseOrientation (circleCosTwo δ s) (circleRotatedField X s)}
    {𝔬' : MorseOrientation (circleCosTwo δ s') (circleRotatedField X s')}
    (hmax : ∀ j, (hX.circleRotatedField_circleCosTwo s).fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ s j) = 1)
    (hmin : ∀ i, 𝔬.augmentationSign (circleCosTwoMinCrit δ s i) = -1)
    (hmax' : ∀ j, (hX.circleRotatedField_circleCosTwo s').fundamentalSign 𝔬'
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ s' j) = 1)
    (hmin' : ∀ i, 𝔬'.augmentationSign (circleCosTwoMinCrit δ s' i) = -1) :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 3) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (2 / 3) + 1) / C,
        (∀ j, (hX.circleRotatedField_circleCosTwo s).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo s') 𝔬 𝔬'
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦ s + π / 3 * ρ t) C) a b)
            (isMorse_circleCosTwo hδ.ne' s') R (Finsupp.single (circleCosTwoMaxCrit δ s j) 1) =
          Finsupp.single (circleCosTwoMaxCrit δ s' (j + 0)) 1) ∧
        ∀ i, (hX.circleRotatedField_circleCosTwo s).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo s') 𝔬 𝔬'
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦ s + π / 3 * ρ t) C) a b)
            (isMorse_circleCosTwo hδ.ne' s') R (Finsupp.single (circleCosTwoMinCrit δ s i) 1) =
          Finsupp.single (circleCosTwoMinCrit δ s' (i + 0)) 1 := by
  subst hs
  filter_upwards [eventually_all.2 fun j ↦
      eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_pi_div_three hX hρ h0 h1 hδ _
        𝔬 𝔬' j (hmax j) (hmax' j) R,
    eventually_all.2 fun i ↦
      eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_pi_div_three hX hρ h0 h1 hδ
        𝔬 𝔬' i (hmin i) (hmin' i) R] with C hCmax hCmin a ha b hb
  simp only [add_zero]
  exact ⟨fun j ↦ hCmax j a ha b hb, fun i ↦ hCmin i a ha b hb⟩

/-- For all large rates, the concatenation `s + (π / 3) ρ (2 t) + (π / 3) ρ (2 t - 1)` of two
third-turns, from `f_s` to `f_{s''}`, `s'' = s + 2 π / 3`, exchanges the labels of the critical
points. -/
private theorem eventually_signedContinuationMap_single_concat {s s'' : ℝ}
    (hs : s + 2 * π / 3 = s'')
    {𝔬 : MorseOrientation (circleCosTwo δ s) (circleRotatedField X s)}
    {𝔬'' : MorseOrientation (circleCosTwo δ s'') (circleRotatedField X s'')}
    (hmax : ∀ j, (hX.circleRotatedField_circleCosTwo s).fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ s j) = 1)
    (hmin : ∀ i, 𝔬.augmentationSign (circleCosTwoMinCrit δ s i) = -1)
    (hmax'' : ∀ j, (hX.circleRotatedField_circleCosTwo s'').fundamentalSign 𝔬''
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ s'' j) = 1)
    (hmin'' : ∀ i, 𝔬''.augmentationSign (circleCosTwoMinCrit δ s'' i) = -1) :
    ∀ᶠ C in atTop, ∀ a ≤ (intervalBaseTimeCoordinate (1 / 6) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (5 / 6) + 1) / C,
        (∀ j, (hX.circleRotatedField_circleCosTwo s).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo s'') 𝔬 𝔬''
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦
                s + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1)) C) a b)
            (isMorse_circleCosTwo hδ.ne' s'') R (Finsupp.single (circleCosTwoMaxCrit δ s j) 1) =
          Finsupp.single (circleCosTwoMaxCrit δ s'' (j + 1)) 1) ∧
        ∀ i, (hX.circleRotatedField_circleCosTwo s).signedContinuationMap
            (hX.circleRotatedField_circleCosTwo s'') 𝔬 𝔬''
            (continuationTransition C (contMDiff_circleRotatingContinuationField hX.contMDiff
              (by fun_prop : ContDiff ℝ ∞ fun t ↦
                s + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1)) C) a b)
            (isMorse_circleCosTwo hδ.ne' s'') R (Finsupp.single (circleCosTwoMinCrit δ s i) 1) =
          Finsupp.single (circleCosTwoMinCrit δ s'' (i + 1)) 1 := by
  subst hs
  filter_upwards [eventually_all.2 fun j ↦
      eventually_signedContinuationMap_single_circleCosTwoMaxCrit_add_two_mul_pi_div_three hX hρ h0
        h1 hδ _ 𝔬 𝔬'' j (hmax j) (hmax'' (j + 1)) R,
    eventually_all.2 fun i ↦
      eventually_signedContinuationMap_single_circleCosTwoMinCrit_add_two_mul_pi_div_three hX hρ h0
        h1 hδ 𝔬 𝔬'' i (hmin i) (hmin'' (i + 1)) R] with C hCmax hCmin a ha b hb
  exact ⟨fun j ↦ hCmax j a ha b hb, fun i ↦ hCmin i a ha b hb⟩

/-- **The circle continuation counterexample on homology.** Let `X` be a pseudo-gradient adapted
to `δ cos (2 θ)` with `δ > 0`, let `ρ` be smooth, `0` for `t ≤ 1/3` and `1` for `t ≥ 2/3`, and let
`r₁ = r₀ + π / 3` and `r₂ = r₁ + π / 3`. Orient the maxima of `f_{r₀}`, `f_{r₁}` and `f_{r₂}` by
`+∂_θ` and their minima negatively, so that their integral Morse differentials are `I - S`. Let
`Γ₁ = r₀ + (π / 3) ρ` and `Γ₂ = r₁ + (π / 3) ρ` be the third-turns and
`Γ₂ * Γ₁ = r₀ + (π / 3) ρ (2 t) + (π / 3) ρ (2 t - 1)` their concatenation. For all large rates
`C`, and all times beyond the windows of the three rotating continuation fields, their integral
continuation maps commute with the differentials, and their continuation morphisms satisfy:

* on chains, `Φ_{Γ₂ * Γ₁} = S ∘ Φ_{Γ₂} ∘ Φ_{Γ₁}`, for the exchange `S` of the critical points of
  `f_{r₂}`;
* over a nontrivial ring, `Φ_{Γ₂ * Γ₁} ≠ Φ_{Γ₂} ∘ Φ_{Γ₁}` on chains;
* in every degree, `Φ_{Γ₂ * Γ₁} = Φ_{Γ₂} ∘ Φ_{Γ₁}` on integral Morse homology. -/
theorem eventually_signedContinuationHom_concat_circleCosTwo {r₀ r₁ r₂ : ℝ}
    (hr₁ : r₀ + π / 3 = r₁) (hr₂ : r₁ + π / 3 = r₂)
    {𝔬₀ : MorseOrientation (circleCosTwo δ r₀) (circleRotatedField X r₀)}
    {𝔬₁ : MorseOrientation (circleCosTwo δ r₁) (circleRotatedField X r₁)}
    {𝔬₂ : MorseOrientation (circleCosTwo δ r₂) (circleRotatedField X r₂)}
    (hmax₀ : ∀ j, (hX.circleRotatedField_circleCosTwo r₀).fundamentalSign 𝔬₀
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ r₀ j) = 1)
    (hmin₀ : ∀ i, 𝔬₀.augmentationSign (circleCosTwoMinCrit δ r₀ i) = -1)
    (hmax₁ : ∀ j, (hX.circleRotatedField_circleCosTwo r₁).fundamentalSign 𝔬₁
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ r₁ j) = 1)
    (hmin₁ : ∀ i, 𝔬₁.augmentationSign (circleCosTwoMinCrit δ r₁ i) = -1)
    (hmax₂ : ∀ j, (hX.circleRotatedField_circleCosTwo r₂).fundamentalSign 𝔬₂
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ r₂ j) = 1)
    (hmin₂ : ∀ i, 𝔬₂.augmentationSign (circleCosTwoMinCrit δ r₂ i) = -1)
    {hf₀ : IsMorse 𝓘(ℝ) (circleCosTwo δ r₀)}
    (hsq₀ : (hX.circleRotatedField_circleCosTwo r₀).signedMorseBoundary 𝔬₀ hf₀ R ∘ₗ
      (hX.circleRotatedField_circleCosTwo r₀).signedMorseBoundary 𝔬₀ hf₀ R = 0)
    (hsq₁ : (hX.circleRotatedField_circleCosTwo r₁).signedMorseBoundary 𝔬₁
        (isMorse_circleCosTwo hδ.ne' r₁) R ∘ₗ
      (hX.circleRotatedField_circleCosTwo r₁).signedMorseBoundary 𝔬₁
        (isMorse_circleCosTwo hδ.ne' r₁) R = 0)
    (hsq₂ : (hX.circleRotatedField_circleCosTwo r₂).signedMorseBoundary 𝔬₂
        (isMorse_circleCosTwo hδ.ne' r₂) R ∘ₗ
      (hX.circleRotatedField_circleCosTwo r₂).signedMorseBoundary 𝔬₂
        (isMorse_circleCosTwo hδ.ne' r₂) R = 0) :
    ∀ᶠ C in atTop, ∀ a₁ ≤ (intervalBaseTimeCoordinate (1 / 3) - 1) / C,
      ∀ b₁ ≥ (intervalBaseTimeCoordinate (2 / 3) + 1) / C,
      ∀ a₂ ≤ (intervalBaseTimeCoordinate (1 / 3) - 1) / C,
      ∀ b₂ ≥ (intervalBaseTimeCoordinate (2 / 3) + 1) / C,
      ∀ a ≤ (intervalBaseTimeCoordinate (1 / 6) - 1) / C,
      ∀ b ≥ (intervalBaseTimeCoordinate (5 / 6) + 1) / C,
        ∃ hcomm₁ hcomm₂ hcomm,
          signedContinuationHom (Φ := continuationTransition C
              (contMDiff_circleRotatingContinuationField hX.contMDiff
                (by fun_prop : ContDiff ℝ ∞ fun t ↦
                  r₀ + π / 3 * ρ (2 * t) + π / 3 * ρ (2 * t - 1)) C) a b) hsq₀ hsq₂ hcomm =
            signedContinuationHom (Φ := continuationTransition C
                (contMDiff_circleRotatingContinuationField hX.contMDiff
                  (by fun_prop : ContDiff ℝ ∞ fun t ↦ r₀ + π / 3 * ρ t) C) a₁ b₁)
                hsq₀ hsq₁ hcomm₁ ≫
              signedContinuationHom (Φ := continuationTransition C
                (contMDiff_circleRotatingContinuationField hX.contMDiff
                  (by fun_prop : ContDiff ℝ ∞ fun t ↦ r₁ + π / 3 * ρ t) C) a₂ b₂)
                hsq₁ hsq₂ hcomm₂ ≫
              circleCosTwoExchange hδ hsq₂
                (signedMorseBoundaryCoeff_circleCosTwo_eq_ite hδ _ hmax₂ hmin₂) ∧
          (Nontrivial R → signedContinuationHom hsq₀ hsq₂ hcomm ≠
            signedContinuationHom hsq₀ hsq₁ hcomm₁ ≫ signedContinuationHom hsq₁ hsq₂ hcomm₂) ∧
          ∀ n, HomologicalComplex.homologyMap (signedContinuationHom hsq₀ hsq₂ hcomm) n =
            HomologicalComplex.homologyMap (signedContinuationHom hsq₀ hsq₁ hcomm₁) n ≫
              HomologicalComplex.homologyMap (signedContinuationHom hsq₁ hsq₂ hcomm₂) n := by
  have hD₀ := signedMorseBoundaryCoeff_circleCosTwo_eq_ite hδ _ hmax₀ hmin₀
  have hD₁ := signedMorseBoundaryCoeff_circleCosTwo_eq_ite hδ _ hmax₁ hmin₁
  have hD₂ := signedMorseBoundaryCoeff_circleCosTwo_eq_ite hδ _ hmax₂ hmin₂
  filter_upwards [eventually_signedContinuationMap_single_third_turn hX hρ h0 h1 hδ (R := R) hr₁
      hmax₀ hmin₀ hmax₁ hmin₁,
    eventually_signedContinuationMap_single_third_turn hX hρ h0 h1 hδ (R := R) hr₂
      hmax₁ hmin₁ hmax₂ hmin₂,
    eventually_signedContinuationMap_single_concat hX hρ h0 h1 hδ (R := R)
      (by rw [← hr₂, ← hr₁]; ring) hmax₀ hmin₀ hmax₂ hmin₂]
    with C hC₁ hC₂ hC a₁ ha₁ b₁ hb₁ a₂ ha₂ b₂ hb₂ a ha b hb
  obtain ⟨hΦmax, hΦmin⟩ := hC₁ a₁ ha₁ b₁ hb₁
  obtain ⟨hΨmax, hΨmin⟩ := hC₂ a₂ ha₂ b₂ hb₂
  obtain ⟨hΘmax, hΘmin⟩ := hC a ha b hb
  have hcomm₁ := signedMorseBoundary_comp_signedContinuationMap_circleCosTwo (hf₀ := hf₀) hδ hD₀
    hD₁ hΦmax hΦmin
  have hcomm₂ := signedMorseBoundary_comp_signedContinuationMap_circleCosTwo
    (hf₀ := isMorse_circleCosTwo hδ.ne' r₁) hδ hD₁ hD₂ hΨmax hΨmin
  have hcomm := signedMorseBoundary_comp_signedContinuationMap_circleCosTwo (hf₀ := hf₀) hδ hD₀ hD₂
    hΘmax hΘmin
  exact ⟨hcomm₁, hcomm₂, hcomm,
    signedContinuationHom_circleCosTwo_eq_comp_comp_circleCosTwoExchange hsq₀ hsq₁ hsq₂ hΦmax hΦmin
      hΨmax hΨmin hΘmax hΘmin hcomm₁ hcomm₂ hcomm hδ hD₂ rfl,
    fun _ ↦ signedContinuationHom_circleCosTwo_ne_comp hsq₀ hsq₁ hsq₂ hΦmax hΨmax hΘmax hcomm₁
      hcomm₂ hcomm hδ rfl,
    homologyMap_signedContinuationHom_circleCosTwo_eq_comp hsq₀ hsq₁ hsq₂ hΦmax hΦmin hΨmax hΨmin
      hΘmax hΘmin hcomm₁ hcomm₂ hcomm hδ hD₂⟩

end ThirdTurns

end IsAdaptedPseudoGradient

end TauCeti

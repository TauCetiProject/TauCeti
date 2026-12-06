/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.DeterminantLine.Involution.Complex
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DeterminantSign
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation

/-!
# Anti-invariant frames, the deck translation of a torus and determinant signs

Let `C' = ℂ ⧸ Λ'` be a torus and `a ∈ C'` with `a + a = 0`, so that translation `τ_a : x ↦ a + x`
is an involution of `C'`. This is the situation of the double cover `C' → C = ℂ ⧸ Λ` cut out by a
nonzero sign character `ι : Λ → ℤ/2`, with `Λ' = ker ι` and `a` the class of a lattice vector
`ω₀ ∈ Λ` with `ι ω₀ = 1`. Let `D = ∂bar + ν + μ conj` be a normal Cauchy–Riemann operator on the
trivial line over `C'` whose coefficients are invariant under `τ_a`, as they are when pulled back
from `C`. Pulling back along `τ_a` is a continuous involution of `W^{1,p}(C', ℂ)` and of
`Lᵖ(C', Λ^{0,1})` that commutes with multiplication by `i` and with the realization of `D`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`), so the determinant sign of the
canonical orientation of `D` is the product of those of its restrictions `D₊` and `D₋` to the
`1`- and `-1`-eigenspaces
(`TauCeti.IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul`). This file supplies
the torus input for reading `D₋` as the `1`-eigenspace part of another normal operator on `C'`:
the operator `D` in a frame that changes sign under the deck translation.

**Anti-invariant frames.** Let `e` be a smooth nowhere vanishing function on `C'` with
`e (a + x) = -e x`. For a real linear form `d` with `exp (2π i d ω) = 1` on `Λ'`, the phase
`e_d (z) = exp (2π i d z)` on `C'` (`TauCeti.torusLinearPhase`) is such a function as soon as
`exp (2π i d ω₀) = -1` for a representative `ω₀` of `a`
(`TauCeti.torusLinearPhase_add_eq_neg`); on the double cover this is the phase frame of a lift
`d` of `ι`. Multiplication by `e` (`TauCeti.torusFrameSobolevEquiv`,
`TauCeti.torusFrameZeroOneEquiv`) anticommutes with the pullback along `τ_a`
(`TauCeti.compDiffeomorphL_constVAdd_comp_torusFrameSobolevEquiv`,
`TauCeti.torusZeroOneTranslateL_comp_torusFrameZeroOneEquiv`), so it maps the `1`-eigenspaces
isomorphically onto the `-1`-eigenspaces (`ContinuousLinearEquiv.restrictEigenspaceNeg`).

**The operator in the new frame.** With `ν' = ν + ∂bar e / e` and `μ' = μ conj e / e`, the
operator `D'` with coefficients `ν'` and `μ'` satisfies `D ∘ e = e ∘ D'`
(`TauCeti.torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv`), and it commutes with the deck
involution as well (`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame`): its
coefficients are invariant under `τ_a` (`TauCeti.apply_add_eq_of_eq_add_dbarFunction_div`,
`TauCeti.apply_add_eq_of_eq_mul_conj_div`), since `∂bar` commutes with translations
(`TauCeti.SmoothAlmostComplexStructure.dbarFunction_ofComplexManifold_comp_add_left`).
Multiplication by `e` commutes with multiplication by `i` and conjugates the complex-linear parts
`∂bar + ν'` and `∂bar + ν` too.

**The determinant sign.** For `1 < p < ∞` the realization of a normal operator with
`τ_a`-invariant coefficients restricts to its deck-invariant part `D₊`, between the
`τ_a`-invariant sections and `(0,1)`-forms, whose canonical orientation has the determinant sign
`TauCeti.torusDeckDetLineSign`. The determinant sign of `D` is the product of those of `D₊` and of
the deck-invariant part `D'₊` of the operator in an anti-invariant frame
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_mul`): the sign of `D` is the product of
the signs of its parts on the `1`- and `-1`-eigenspaces of the deck involution, and multiplication
by `e` carries `D'₊` to the part of `D` on the `-1`-eigenspaces
(`IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul_of_anticomm`).

On the double cover, with `e` the phase frame of a lift of `ι`, the `1`-eigenspaces consist of the
sections and forms pulled back from `C`, and `D'` is the pullback of the operator on `C` twisted by
`ι` in its phase frame. The comparison of `D₊` with `D` on `C`, and of `D'₊` with the twisted
operator on `C`, through the pullback along the covering map, is made in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.DoubleCover`: there the sign of the normal
operator of the double cover is the product of the untwisted and the `ι`-twisted signs of `C`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_of_eq_map_ker`).

## Main definitions

* `TauCeti.torusDeckDetLineSign`: the determinant sign of the deck-invariant part of the
  normal operator of a torus.

## Main results

* `TauCeti.compDiffeomorphL_constVAdd_comp_torusFrameSobolevEquiv`,
  `TauCeti.torusZeroOneTranslateL_comp_torusFrameZeroOneEquiv`: multiplication by an
  anti-invariant frame anticommutes with the deck involution on sections and on `(0,1)`-forms.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame`: the operator in an
  anti-invariant frame commutes with the deck involution.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_mul`: the determinant sign of the
  normal operator is the product of the determinant signs of the deck-invariant parts of the
  operator and of the operator in an anti-invariant frame.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle MeasureTheory Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ : AddSubgroup ℂ} [DiscreteTopology Λ]

/-! ### Anti-invariant frames anticommute with the deck involution -/

section Frame

variable {e : ℂ ⧸ Λ → ℂ} {a : ℂ ⧸ Λ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) (p : ℝ≥0∞) [Fact (1 ≤ p)]
  (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)

/-- **Anti-invariant frames anticommute with translations on sections.** If `e (a + x) = -e x`,
multiplication by `e` on `W^{1,p}(ℂ ⧸ Λ, ℂ)` (`TauCeti.torusFrameSobolevEquiv`) anticommutes with
the pullback along the translation `τ_a`. -/
theorem compDiffeomorphL_constVAdd_comp_torusFrameSobolevEquiv (hea : ∀ x, e (a + x) = -e x) :
    (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1).comp
        (torusFrameSobolevEquiv A p he he₀ : SobolevSection A volume p 1 →L[ℝ] _) =
      -(torusFrameSobolevEquiv A p he he₀ : SobolevSection A volume p 1 →L[ℝ] _).comp
        (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1) := by
  ext1 w
  obtain ⟨t, ht⟩ := SobolevSection.exists_ae_eq_coord w
  have h₁ : (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1
      (torusFrameSobolevEquiv A p he he₀ w)).Represents
        ((fun x ↦ e x * t x) ∘ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) :=
    SobolevSection.Represents.compDiffeomorphL
      (chartValueL_torusFrameSobolevEquiv_ae_coord he he₀ ht)
  have h₂ : (-torusFrameSobolevEquiv A p he he₀
      (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1
        w)).Represents
          ((-1 : ℝ) • fun x ↦ e x * (t ∘ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) x) := by
    rw [← neg_one_smul ℝ (torusFrameSobolevEquiv A p he he₀ _)]
    exact SobolevSection.Represents.smul (-1)
      (chartValueL_torusFrameSobolevEquiv_ae_coord he he₀
        (SobolevSection.Represents.compDiffeomorphL ht))
  have hs : (fun x ↦ e x * t x) ∘ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a =
      (-1 : ℝ) • fun x ↦ e x * (t ∘ Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) x := by
    funext x
    simp [hea]
  rw [hs] at h₁
  exact SobolevSection.eq_of_ae_eq_coord h₁ h₂

/-- **Anti-invariant frames anticommute with translations on `(0,1)`-forms.** If
`e (a + x) = -e x`, multiplication by `e` on `Lᵖ(ℂ ⧸ Λ, Λ^{0,1})`
(`TauCeti.torusFrameZeroOneEquiv`) anticommutes with the pullback along the translation `τ_a`
(`TauCeti.torusZeroOneTranslateL`). -/
theorem torusZeroOneTranslateL_comp_torusFrameZeroOneEquiv (hea : ∀ x, e (a + x) = -e x) :
    (torusZeroOneTranslateL A p 0 a).comp
        (torusFrameZeroOneEquiv A p he he₀ : zeroOneSobolevSections A volume p 0 →L[ℝ] _) =
      -(torusFrameZeroOneEquiv A p he he₀ : zeroOneSobolevSections A volume p 0 →L[ℝ] _).comp
        (torusZeroOneTranslateL A p 0 a) := by
  ext1 w
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord
    (w : SobolevSection A.tangentHom volume p 0)
  have h₁ : ((torusZeroOneTranslateL A p 0 a (torusFrameZeroOneEquiv A p he he₀ w) :
      SobolevSection A.tangentHom volume p 0)).Represents fun x ↦ e (a + x) • θ (a + x) := by
    rw [coe_torusZeroOneTranslateL]
    exact SobolevSection.Represents.torusOneFormTranslateL a
      (chartValueL_torusFrameZeroOneEquiv_ae_coord he he₀ hθ)
  have h₂ : ((-torusFrameZeroOneEquiv A p he he₀ (torusZeroOneTranslateL A p 0 a w) :
      zeroOneSobolevSections A volume p 0) : SobolevSection A.tangentHom volume p 0).Represents
        ((-1 : ℝ) • fun x ↦ e x • θ (a + x)) := by
    rw [← neg_one_smul ℝ (torusFrameZeroOneEquiv A p he he₀ _), Submodule.coe_smul]
    refine SobolevSection.Represents.smul (-1)
      (chartValueL_torusFrameZeroOneEquiv_ae_coord he he₀ ?_)
    rw [coe_torusZeroOneTranslateL]
    exact SobolevSection.Represents.torusOneFormTranslateL a hθ
  have hs : (fun x ↦ e (a + x) • θ (a + x)) = (-1 : ℝ) • fun x ↦ e x • θ (a + x) := by
    funext x
    ext v
    simp [hea]
  rw [hs] at h₁
  exact Subtype.ext (SobolevSection.eq_of_ae_eq_coord h₁ h₂)

end Frame

/-! ### The operator in an anti-invariant frame -/

section Operator

variable {ν μ ν' μ' e : ℂ ⧸ Λ → ℂ} {a : ℂ ⧸ Λ}
  {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)

include hν hμ he he₀ in
/-- **The operator in an anti-invariant frame commutes with the deck involution.** Let the
coefficients `ν` and `μ` be invariant under translation by `a`, let `e (a + x) = -e x`, and let
`ν' = ν + ∂bar e / e` and `μ' = μ conj e / e` be the coefficients of `D = ∂bar + ν + μ conj` in the
frame changed by `e`. Then for `1 ≤ p < ∞` the realization of `D'` intertwines the pullbacks along
`τ_a` of sections and of `(0,1)`-forms, as that of `D` does
(`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`): `D' = e⁻¹ ∘ D ∘ e`, and both
multiplications by `e` anticommute with the pullbacks. -/
theorem torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame
    (hνa : ∀ x, ν (a + x) = ν x) (hμa : ∀ x, μ (a + x) = μ x) (hea : ∀ x, e (a + x) = -e x)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A hν's hμ's p).comp
        (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1) =
      (torusZeroOneTranslateL A p 0 a).comp (torusCauchyRiemannSobolevL A hν's hμ's p) := by
  ext1 w
  refine (torusFrameZeroOneEquiv A p he he₀).injective ?_
  have hσ : SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1
      (torusFrameSobolevEquiv A p he he₀ w) = -torusFrameSobolevEquiv A p he he₀
        (SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1 w) :=
    by simpa using congr($(compDiffeomorphL_constVAdd_comp_torusFrameSobolevEquiv A p he he₀ hea) w)
  have hσ' := congr($(torusZeroOneTranslateL_comp_torusFrameZeroOneEquiv A p he he₀ hea)
    (torusCauchyRiemannSobolevL A hν's hμ's p w))
  have hD := congr($(torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν hμ hνa hμa hp)
    (torusFrameSobolevEquiv A p he he₀ w))
  simp only [ContinuousLinearMap.comp_apply, _root_.neg_apply,
    ContinuousLinearEquiv.coe_coe] at hσ' hD ⊢
  rw [← torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp,
    ← _root_.neg_neg (torusFrameSobolevEquiv A p he he₀ _), ← hσ, map_neg, hD,
    torusCauchyRiemannSobolevL_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ' hp, hσ',
    _root_.neg_neg]

end Operator

/-! ### Determinant signs along the deck eigenspaces -/

section Sign

variable {ν μ ν' μ' e : ℂ ⧸ Λ → ℂ} {a : ℂ ⧸ Λ}
  (A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)) {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν) (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)

/-- The **determinant sign of the deck-invariant part** of the normal operator of a torus. Let
`a + a = 0` and let the coefficients of `D = ∂bar + ν + μ conj` be invariant under the translation
`τ_a`. For `1 < p < ∞` the realization `D : W^{1,p} → Lᵖ` commutes with the pullbacks along `τ_a`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL`), which are involutions, so it
restricts to an operator `D₊` between the `τ_a`-invariant sections and `(0,1)`-forms. This is the
determinant sign of the canonical orientation of `D₊`, built from the restriction of the
complex-linear realization of `∂bar + ν`
(`TauCeti.IsComplexLinearMap.restrictEigenspaceOneDetLineSign`). On the double cover of a torus,
with `τ_a` the deck transformation, `D₊` is the part of `D` on the sections and forms invariant
under the deck transformation. -/
def torusDeckDetLineSign (ha : a + a = 0) (hνa : ∀ x, ν (a + x) = ν x)
    (hμa : ∀ x, μ (a + x) = μ x) (hp : 1 < p) (hp_top : p ≠ ⊤) : SignType :=
  (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).restrictEigenspaceOneDetLineSign
    (SobolevSection.compDiffeomorphL_constVAdd_involutive A volume p 1 ha)
    (torusZeroOneTranslateL_involutive A p 0 ha)
    (fun _ ↦ SobolevSection.compDiffeomorphL_almostComplexStructure _)
    (torusZeroOneTranslateL_almostComplexStructure a)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν contMDiff_const hνa (fun _ ↦ rfl) hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν hμ hνa hμa hp_top)

theorem torusDeckDetLineSign_def (ha : a + a = 0) (hνa : ∀ x, ν (a + x) = ν x)
    (hμa : ∀ x, μ (a + x) = μ x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusDeckDetLineSign A hν hμ ha hνa hμa hp hp_top =
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p).restrictEigenspaceOneDetLineSign
        (SobolevSection.compDiffeomorphL_constVAdd_involutive A volume p 1 ha)
        (torusZeroOneTranslateL_involutive A p 0 ha)
        (fun _ ↦ SobolevSection.compDiffeomorphL_almostComplexStructure _)
        (torusZeroOneTranslateL_almostComplexStructure a)
        (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
        (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
        (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν contMDiff_const hνa (fun _ ↦ rfl)
          hp_top)
        (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν hμ hνa hμa hp_top) :=
  (rfl)

/-- **The first coefficient in an anti-invariant frame is invariant.** If `ν` is invariant under
`τ_a` and `e (a + x) = -e x`, then so is `ν' = ν + ∂bar e / e`. -/
theorem apply_add_eq_of_eq_add_dbarFunction_div (hνa : ∀ x, ν (a + x) = ν x)
    (hea : ∀ x, e (a + x) = -e x)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (x : ℂ ⧸ Λ) : ν' (a + x) = ν' x := by
  have h : (fun y ↦ e (a + y)) = -e := funext fun y ↦ by simp [hea]
  have hd : (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e (a + x) (1 : ℂ) =
      -(ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) := by
    rw [← dbarFunction_ofComplexManifold_comp_add_left, h, dbarFunction_neg]
    -- `(-L) 1 = -(L 1)` for a continuous linear map `L`, by definition of its negation.
    rfl
  rw [hν', hν', hνa, hea, hd, neg_div_neg_eq]

omit [DiscreteTopology Λ] in
/-- **The second coefficient in an anti-invariant frame is invariant.** If `μ` is invariant under
`τ_a` and `e (a + x) = -e x`, then so is `μ' = μ conj e / e`. -/
theorem apply_add_eq_of_eq_mul_conj_div (hμa : ∀ x, μ (a + x) = μ x)
    (hea : ∀ x, e (a + x) = -e x) (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (x : ℂ ⧸ Λ) :
    μ' (a + x) = μ' x := by
  rw [hμ', hμ', hμa, hea, map_neg, mul_neg, neg_div_neg_eq]

variable (hν's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ's : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
  (he : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ e) (he₀ : ∀ x, e x ≠ 0)

include he he₀ in
/-- **The determinant sign splits along the deck eigenspaces.** Let `a + a = 0`, let the
coefficients of `D = ∂bar + ν + μ conj` be invariant under the translation `τ_a`, and let `e` be a
smooth nowhere vanishing function with `e (a + x) = -e x`, in which `D` has the coefficients
`ν' = ν + ∂bar e / e` and `μ' = μ conj e / e` of an operator `D'`. For `1 < p < ∞` the determinant
sign of `D` is the product of the determinant signs of the deck-invariant parts `D₊` and `D'₊` of
`D` and `D'` (`TauCeti.torusDeckDetLineSign`).

The sign of `D` is the product of the signs of its parts on the `1`- and `-1`-eigenspaces of the
deck involution, and multiplication by `e`, which anticommutes with the involution and conjugates
`D'` to `D`, carries the `1`-eigenspace part of `D'` to the `-1`-eigenspace part of `D`
(`IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul_of_anticomm`). On the double
cover of a torus, with `e` the phase frame of the covering sign character, this writes the
determinant sign of the cover as the product of two signs of operators on invariant sections. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_mul (ha : a + a = 0)
    (hνa : ∀ x, ν (a + x) = ν x) (hμa : ∀ x, μ (a + x) = μ x) (hea : ∀ x, e (a + x) = -e x)
    (hν' : ∀ x, ν' x = ν x + (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction e x (1 : ℂ) / e x)
    (hμ' : ∀ x, μ' x = μ x * conj (e x) / e x) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign =
      torusDeckDetLineSign A hν hμ ha hνa hμa hp hp_top *
        torusDeckDetLineSign A hν's hμ's ha (apply_add_eq_of_eq_add_dbarFunction_div hνa hea hν')
          (apply_add_eq_of_eq_mul_conj_div hμa hea hμ') hp hp_top := by
  -- The two sides are those of the abstract statement, by `torusCanonicalDetLineOrientation_def`
  -- and the definition of `torusDeckDetLineSign`, which `exact` unfolds. They are matched by
  -- `Eq.trans` rather than by rewriting, which would recheck the large realizations in the motive,
  -- and the operators, involutions and frames of the abstract statement are named, to spare the
  -- elaborator inferring them.
  refine (congrArg Module.Ray.detLineSign
    (torusCanonicalDetLineOrientation_def A hν hμ hp hp_top)).trans ?_
  exact IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_eq_mul_of_anticomm
    (J := SobolevSection.almostComplexStructure A volume p 1)
    (J' := zeroOneSobolevSections.almostComplexStructure A volume p 0)
    (σE := SobolevSection.compDiffeomorphL A A (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) volume p 1)
    (σF := torusZeroOneTranslateL A p 0 a)
    (A := torusCauchyRiemannSobolevL A hν (μ := fun _ ↦ 0) contMDiff_const p)
    (B := torusCauchyRiemannSobolevL A hν hμ p)
    (A' := torusCauchyRiemannSobolevL A hν's (μ := fun _ ↦ 0) contMDiff_const p)
    (B' := torusCauchyRiemannSobolevL A hν's hμ's p)
    (g := torusFrameSobolevEquiv A p he he₀) (g' := torusFrameZeroOneEquiv A p he he₀)
    (SobolevSection.compDiffeomorphL_constVAdd_involutive A volume p 1 ha)
    (torusZeroOneTranslateL_involutive A p 0 ha)
    (fun _ ↦ SobolevSection.compDiffeomorphL_almostComplexStructure _)
    (torusZeroOneTranslateL_almostComplexStructure a)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
    (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν contMDiff_const hνa (fun _ ↦ rfl) hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL hν hμ hνa hμa hp_top)
    (isComplexLinearMap_torusCauchyRiemannSobolevL A hν's p)
    (isFredholm_torusCauchyRiemannSobolevL A hν's contMDiff_const p hp hp_top)
    (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν's p hμ's hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame (μ := fun _ ↦ 0)
      (μ' := fun _ ↦ 0) hν contMDiff_const hν's contMDiff_const he he₀ hνa (fun _ ↦ rfl) hea hν'
      (fun x ↦ by simp) hp_top)
    (torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame hν hμ hν's hμ's he he₀ hνa hμa hea
      hν' hμ' hp_top)
    (compDiffeomorphL_constVAdd_comp_torusFrameSobolevEquiv A p he he₀ hea)
    (torusZeroOneTranslateL_comp_torusFrameZeroOneEquiv A p he he₀ hea)
    (torusFrameSobolevEquiv_almostComplexStructure he he₀ hp_top)
    (torusFrameZeroOneEquiv_almostComplexStructure he he₀ hp_top)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν contMDiff_const hν's
      contMDiff_const he he₀ hν' (fun x ↦ by rw [zero_mul, zero_div]) hp_top)
    (torusCauchyRiemannSobolevL_comp_torusFrameSobolevEquiv A hν hμ hν's hμ's he he₀ hν' hμ'
      hp_top)

end Sign

end TauCeti

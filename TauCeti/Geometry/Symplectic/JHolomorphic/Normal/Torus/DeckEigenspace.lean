/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FrameChange
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation

/-!
# Anti-invariant frames and the deck translation of a torus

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
involution as well (`TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame`).
Multiplication by `e` commutes with multiplication by `i` and conjugates the complex-linear parts
`∂bar + ν'` and `∂bar + ν` too. These are the hypotheses of
`IsComplexLinearMap.detLineSign_canonicalDetLineOrientation_restrictEigenspace_neg_one_eq`,
by which the sign of `D₋` is the sign of the restriction `D'₊` of `D'` to the `1`-eigenspaces.

On the double cover, with `e` the phase frame of a lift of `ι`, the `1`-eigenspaces consist of the
sections and forms pulled back from `C`, and `D'` is the pullback of the operator on `C` twisted by
`ι` in its phase frame. The comparison of `D'₊` with the twisted operator on `C`, and of `D₊` with
`D`, through the pullback along the covering map, is not made here.

## Main results

* `TauCeti.torusLinearPhase_add_eq_neg`: the phase of a real linear form changes sign under
  translation by a half period.
* `TauCeti.compDiffeomorphL_constVAdd_comp_torusFrameSobolevEquiv`,
  `TauCeti.torusZeroOneTranslateL_comp_torusFrameZeroOneEquiv`: multiplication by an
  anti-invariant frame anticommutes with the deck involution on sections and on `(0,1)`-forms.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compDiffeomorphL_of_frame`: the operator in an
  anti-invariant frame commutes with the deck involution.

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

/-! ### Phases changing sign under a translation -/

omit [DiscreteTopology Λ] in
/-- **Translating the phase of a real linear form.** On `ℂ ⧸ Λ`, translating the phase
`e_d (z) = exp (2π i d z)` by the class of `z₀` multiplies it by `e_d (z₀)`. -/
theorem torusLinearPhase_mk_add {d : ℂ →L[ℝ] ℝ} (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1)
    (z₀ : ℂ) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd ((z₀ : ℂ ⧸ Λ) + x) = linearPhase d z₀ * torusLinearPhase Λ d hd x := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← QuotientAddGroup.mk_add, torusLinearPhase_mk, torusLinearPhase_mk, linearPhase_add]

omit [DiscreteTopology Λ] in
/-- **The phase of a real linear form is anti-invariant under a half period.** If
`exp (2π i d z₀) = -1`, the phase `e_d` on `ℂ ⧸ Λ` changes sign under translation by the class of
`z₀`. On the double cover `ℂ ⧸ ker ι` of a torus, this is the phase frame of a lift `d` of `ι`
under the deck translation. -/
theorem torusLinearPhase_add_eq_neg {d : ℂ →L[ℝ] ℝ} (hd : ∀ g : Λ, cexp (2 * π * I * d g) = 1)
    {z₀ : ℂ} (hz₀ : cexp (2 * π * I * d z₀) = -1) (x : ℂ ⧸ Λ) :
    torusLinearPhase Λ d hd ((z₀ : ℂ ⧸ Λ) + x) = -torusLinearPhase Λ d hd x := by
  rw [torusLinearPhase_mk_add, linearPhase_apply, hz₀, neg_one_mul]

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

end TauCeti

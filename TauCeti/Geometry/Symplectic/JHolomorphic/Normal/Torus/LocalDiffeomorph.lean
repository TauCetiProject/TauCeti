/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Torus
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.FrameChange
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Operator
import TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Density
import TauCeti.Geometry.Manifold.VectorBundle.Section.Trivial

/-!
# Local diffeomorphisms of tori acting on the realizations of the normal operator

Let `Λ` and `Λ'` be discrete subgroups of `ℂ` and `f : ℂ ⧸ Λ' → ℂ ⧸ Λ` a smooth surjective local
diffeomorphism, such as a translation of a torus (`Λ' = Λ`, `Diffeomorph.constVAdd`) or the
projection of a cover (`Λ' ≤ Λ`, `AddSubgroup.quotientMapOfLE`). Precomposition with `f` acts on
the two spaces between which the normal Cauchy–Riemann operator of a torus is realized
(`TauCeti.torusCauchyRiemannSobolevL`): on the Sobolev sections of the trivial line by pulling
back, `σ ↦ σ ∘ f` (`TauCeti.SobolevSection.compLocalDiffeomorphL`), and on the Sobolev
`(0,1)`-forms by `TauCeti.torusZeroOneCompL`
(`TauCeti.Geometry.Manifold.VectorBundle.Sobolev.Torus`). This file shows that it intertwines the
realizations of two such operators whenever it intertwines the operators themselves. The
translations and the covers are treated in
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation` and
`TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Cover.Pullback`.

If `D' (σ ∘ f) = (D σ) ∘ f` for normal operators `D` on `ℂ ⧸ Λ` and `D'` on `ℂ ⧸ Λ'`, then for
`1 ≤ p < ∞` their realizations intertwine the pullback of Sobolev sections along `f` with the
precomposition of Sobolev `(0,1)`-forms with `f`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`), by density of `C¹` sections.
More generally, if `D' (σ ∘ f) = c • (D σ) ∘ f` for a constant `c ≠ 0`, as for the dilation of
tori induced by `z ↦ a z` with `c = conj a`, the realizations intertwine the pullback of sections
with `c` times the precomposition of `(0,1)`-forms, multiplication by `c` being the change of
trivialization by the constant frame `c` (`TauCeti.torusFrameZeroOneEquiv`)
(`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_of_eq_smul`).

## Main results

* `TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL`: the realizations of two normal
  operators intertwined by `f` intertwine the pullback of sections with the precomposition of
  `(0,1)`-forms.
* `TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_of_eq_smul`: the same for
  operators intertwined up to a constant factor `c ≠ 0`, with the precomposition of `(0,1)`-forms
  multiplied by `c`.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/
public section

noncomputable section

open Bundle Set MeasureTheory ComplexConjugate
open scoped Manifold ContDiff ENNReal

namespace TauCeti

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ']

/-! ### Local diffeomorphisms intertwining the realizations of the normal operator -/

section Operator

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}
  {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
  (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') {f : ℂ ⧸ Λ' → ℂ ⧸ Λ}
  (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ f) (hfs : Function.Surjective f)

include hν hμ in
/-- **A local diffeomorphism intertwining two normal operators up to a constant factor intertwines
their realizations.** If `D' (σ ∘ f) = c • (D σ) ∘ f` for every function `σ` on `ℂ ⧸ Λ` and a
constant `c ≠ 0`, where `D = ∂bar + ν + μ conj` on `ℂ ⧸ Λ` and `D' = ∂bar + ν' + μ' conj` on
`ℂ ⧸ Λ'`, then for `1 ≤ p < ∞` the realizations `W^{1,p} → Lᵖ`
(`TauCeti.torusCauchyRiemannSobolevL`) of `D'` and `D` intertwine the pullback along `f` of
sections (`TauCeti.SobolevSection.compLocalDiffeomorphL`) with the precomposition with `f` of
`(0,1)`-forms (`TauCeti.torusZeroOneCompL`) followed by multiplication by `c`, the change of
trivialization by the constant frame `c` (`TauCeti.torusFrameZeroOneEquiv`). For a holomorphic
`f` with constant derivative `a`, the pullback of a `(0,1)`-form `θ` is `conj a • θ ∘ f`, and
`c = conj a`. -/
theorem torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_of_eq_smul {c : ℂ}
    (hc : c ≠ 0) (hD : ∀ (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ'),
      torusCauchyRiemannOperator Λ' ν' μ' (fun y ↦ σ (f y)) x =
        c • torusCauchyRiemannOperator Λ ν μ σ (f x)) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A' hν' hμ' p).comp
        (SobolevSection.compLocalDiffeomorphL A' A f hf hfs volume p 1) =
      (torusFrameZeroOneEquiv A' p contMDiff_const fun _ ↦ hc :
          zeroOneSobolevSections A' volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0).comp
        ((torusZeroOneCompL A A' p 0 f hf hfs).comp (torusCauchyRiemannSobolevL A hν hμ p)) := by
  -- Both sides are continuous, so it suffices to compare them on the dense `C¹` sections.
  refine ContinuousLinearMap.ext fun w ↦ congrFun (Continuous.ext_on
    (SobolevSection.denseRange_ofContMDiffSection A volume p 1 hp)
    (ContinuousLinearMap.continuous _) (ContinuousLinearMap.continuous _) ?_) w
  rintro _ ⟨σ, rfl⟩
  -- The pullback `x ↦ σ (f x)` of `σ` along `f`, a `C¹` section over `ℂ ⧸ Λ'`.
  set σ' := ContMDiffSection.trivialPullback ⟨f, hf.contMDiff.of_le (by exact_mod_cast le_top)⟩ σ
  have hσf : ⇑σ' = fun x ↦ σ (f x) := funext (ContMDiffSection.trivialPullback_apply _ σ)
  -- The pullback of the Sobolev section of `σ` is the Sobolev section of its pullback.
  have hσ' := SobolevSection.chartValueL_ofContMDiffSection_ae A' volume p 1 σ'
  rw [hσf] at hσ'
  have hC : SobolevSection.compLocalDiffeomorphL A' A f hf hfs volume p 1
      (SobolevSection.ofContMDiffSection A volume p 1 σ) =
        SobolevSection.ofContMDiffSection A' volume p 1 σ' :=
    (SobolevSection.compLocalDiffeomorphL_apply_eq_iff
      (SobolevSection.chartValueL_ofContMDiffSection_ae A volume p 1 σ)).2 hσ'
  -- The operator `D'` applied to the pullback of `σ` is `c` times `D σ` precomposed with `f`.
  have hDσ' := represents_torusCauchyRiemannSobolevL_ofContMDiffSection A' hν' hμ' p σ'
  rw [hσf, funext (hD σ)] at hDσ'
  simp only [Function.comp_apply, ContinuousLinearMap.coe_comp]
  rw [hC]
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord hDσ' fun i ↦ ?_)
  refine chartValueL_torusFrameZeroOneEquiv_ae_coord contMDiff_const (fun _ ↦ hc) ?_ i
  rw [coe_torusZeroOneCompL]
  exact SobolevSection.Represents.torusOneFormCompL
    (represents_torusCauchyRiemannSobolevL_ofContMDiffSection A hν hμ p σ)

include hν hμ in
/-- **A local diffeomorphism intertwining two normal operators intertwines their realizations.**
If `D' (σ ∘ f) = (D σ) ∘ f` for every function `σ` on `ℂ ⧸ Λ`, where `D = ∂bar + ν + μ conj` on
`ℂ ⧸ Λ` and `D' = ∂bar + ν' + μ' conj` on `ℂ ⧸ Λ'`, then for `1 ≤ p < ∞` the realizations
`W^{1,p} → Lᵖ` (`TauCeti.torusCauchyRiemannSobolevL`) of `D'` and `D` intertwine the pullback
along `f` of sections (`TauCeti.SobolevSection.compLocalDiffeomorphL`) with the precomposition
with `f` of `(0,1)`-forms (`TauCeti.torusZeroOneCompL`). The latter is the pullback of
`(0,1)`-forms when the derivative of `f` is the identity of `ℂ`, as for translations and covers.
This is the case `c = 1` of
`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_of_eq_smul`. -/
theorem torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL
    (hD : ∀ (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ'),
      torusCauchyRiemannOperator Λ' ν' μ' (fun y ↦ σ (f y)) x =
        torusCauchyRiemannOperator Λ ν μ σ (f x)) (hp : p ≠ ⊤) :
    (torusCauchyRiemannSobolevL A' hν' hμ' p).comp
        (SobolevSection.compLocalDiffeomorphL A' A f hf hfs volume p 1) =
      (torusZeroOneCompL A A' p 0 f hf hfs).comp (torusCauchyRiemannSobolevL A hν hμ p) := by
  rw [torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_of_eq_smul hν hμ hν' hμ' hf hfs
    one_ne_zero (fun σ x ↦ by rw [hD, one_smul]) hp]
  -- Multiplication by the constant frame `1` fixes every representative, so it is the identity.
  ext1 w
  obtain ⟨θ, hθ⟩ := SobolevSection.exists_ae_eq_coord
    (torusZeroOneCompL A A' p 0 f hf hfs (torusCauchyRiemannSobolevL A hν hμ p w) :
      SobolevSection A'.tangentHom volume p 0)
  refine Subtype.ext (SobolevSection.eq_of_ae_eq_coord (fun i ↦ ?_) hθ)
  simpa only [one_smul, ContinuousLinearMap.coe_comp, ContinuousLinearEquiv.coe_coe,
    Function.comp_apply] using
    chartValueL_torusFrameZeroOneEquiv_ae_coord contMDiff_const (fun _ ↦ one_ne_zero) hθ i

end Operator

end TauCeti

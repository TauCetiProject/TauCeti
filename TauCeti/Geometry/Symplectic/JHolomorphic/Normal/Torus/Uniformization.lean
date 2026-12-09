/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.Translation
public import TauCeti.Geometry.Symplectic.JHolomorphic.Normal.Torus.TwistSign
import TauCeti.Analysis.Complex.Coordinates
import TauCeti.Geometry.Manifold.VectorBundle.CauchyRiemann.Trivial.Quotient

/-!
# The labels of a torus do not depend on its uniformization

An embedded square-zero torus `C` in Taubes's count is written as `ℂ ⧸ Λ` by a uniformization,
which is unique up to the affine biholomorphisms `z ↦ a z + b` of `ℂ`: a translation of `ℂ ⧸ Λ`,
and a dilation `ℂ ⧸ Λ' → ℂ ⧸ Λ` induced by `z ↦ a z`, `a ≠ 0`, when `Λ = a Λ'`. The normal
operator of `C` read in two uniformizations is `D = ∂bar + ν + μ conj` on `ℂ ⧸ Λ` and its pullback
`D'` on `ℂ ⧸ Λ'`. This file proves that the determinant sign of `D`
(`TauCeti.torusCanonicalDetLineOrientation`) and its twisted signs (`TauCeti.torusTwistSign`) are
the same in both, so that the label `(σ, i)` of the torus, and its local series, are invariants of
`C` and not of the uniformization.

**Dilations.** For `a ≠ 0` with `a Λ' = Λ`, multiplication by `a` induces a diffeomorphism
`TauCeti.torusDilation : ℂ ⧸ Λ' → ℂ ⧸ Λ`, and an isomorphism of lattices
`TauCeti.torusDilationLatticeEquiv : Λ' ≃+ Λ`, the map on `H₁`. Since
`∂bar (σ (a ·)) = conj a • (∂bar σ)(a ·)` (`TauCeti.conjWirtingerDeriv_comp_mul_left`,
`TauCeti.dbarFunction_ofComplexManifold_comp_torusDilation`), the pullback of `D` along the
dilation is the operator `D'` on `ℂ ⧸ Λ'` with coefficients `conj a • ν (a ·)` and
`conj a • μ (a ·)`, that is, `D' (σ (a ·)) = conj a • (D σ)(a ·)`.

**The determinant sign.** Let `f : ℂ ⧸ Λ' → ℂ ⧸ Λ` be a diffeomorphism and `c ≠ 0` a constant with
`∂bar (σ ∘ f) = c • (∂bar σ) ∘ f` for every function `σ`, and let `D'` have the coefficients
`c ν ∘ f` and `c μ ∘ f`, so that `D' (σ ∘ f) = c • (D σ) ∘ f`
(`TauCeti.torusCauchyRiemannOperator_comp_of_dbarFunction_comp`). Pulling sections back along `f`
and multiplying the precomposition of `(0,1)`-forms with `f` by `c`, a change of trivialization by
a constant frame (`TauCeti.torusFrameZeroOneEquiv`), are isomorphisms commuting with multiplication
by `i`, which conjugate the realizations of `D` and of its complex-linear reference `∂bar + ν` to
those of `D'` and of `∂bar + c ν ∘ f`
(`TauCeti.torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_of_eq_smul`). By naturality of the
canonical orientation (`TauCeti.IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation`)
the two determinant signs agree
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_diffeomorph`). This applies to
translations, with `c = 1`
(`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_translation`), and to dilations, with
`c = conj a` (`TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_torusDilation`).

**The twisted signs.** A lift `c` of a sign character `χ` of `Λ` gives the lift `c (a ·)` of the
sign character `χ (a ·)` of `Λ'`, and the operator twisted by `χ (a ·)` in this phase frame is the
pullback of the operator twisted by `χ`. So the twisted sign of `D'` at `χ (a ·)` is the twisted
sign of `D` at `χ` (`TauCeti.torusTwistSign_comp_torusDilationLatticeEquiv`). Under a translation
by the class of `z₀` the phase frame `e_c` of a lift changes by the constant factor `e_c (z₀)`, a
change of trivialization, so the twisted signs do not change
(`TauCeti.torusTwistSign_eq_of_translation`). Hence the twist index, the label and the local series
read off the twisted signs are the same in both uniformizations
(`TauCeti.twistLabel_torusTwistSign_eq_of_torusDilation`,
`TauCeti.torusWeightSeries_torusTwistSign_eq_of_torusDilation`).

## Main results

* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_diffeomorph`: a diffeomorphism
  intertwining two normal operators up to a constant factor preserves the determinant sign.
* `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_translation`,
  `TauCeti.detLineSign_torusCanonicalDetLineOrientation_eq_of_torusDilation`: the determinant sign
  is invariant under translations and dilations.
* `TauCeti.torusTwistSign_eq_of_translation`,
  `TauCeti.torusTwistSign_comp_torusDilationLatticeEquiv`: so are the twisted signs.
* `TauCeti.twistLabel_torusTwistSign_eq_of_torusDilation`,
  `TauCeti.torusWeightSeries_torusTwistSign_eq_of_torusDilation`: the label and the local series
  of a torus do not depend on the uniformization.

## References

* C. H. Taubes, *Counting pseudo-holomorphic submanifolds in dimension 4*, J. Differential Geom.
  **44** (1996), 818–893.
-/

public section

noncomputable section

open Bundle Set MeasureTheory Complex ComplexConjugate
open scoped Manifold ContDiff ENNReal Real

namespace TauCeti

open SmoothAlmostComplexStructure

variable {Λ Λ' : AddSubgroup ℂ} [DiscreteTopology Λ] [DiscreteTopology Λ']

/-! ### `∂bar` under dilations of tori -/

section Dilation

variable {a : ℂ} {ha : a ≠ 0} {h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ'}

/-- **`∂bar` under a dilation.** `∂bar (σ (a ·)) = conj a • (∂bar σ)(a ·)`, the one-forms at `x`
and at `a x` both read on the tangent space `ℂ`. -/
theorem dbarFunction_ofComplexManifold_comp_torusDilation (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ') :
    (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction (fun y ↦ σ (torusDilation Λ Λ' ha h y)) x =
      conj a • (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (torusDilation Λ Λ' ha h x) := by
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [torusDilation_mk]
  refine ContinuousLinearMap.ext fun v ↦ ((dbarFunction_ofComplexManifold_quotientMk_apply _ z
    v).trans ?_).trans
    (congrArg (conj a • ·) (dbarFunction_ofComplexManifold_quotientMk_apply σ (a * z) v).symm)
  -- The lift of `σ ∘ f` to `ℂ` is `w ↦ σ (a w)`, by `TauCeti.torusDilation_mk`.
  simp only [torusDilation_mk]
  exact conjWirtingerDeriv_comp_mul_left (fun w : ℂ ↦ σ w) a z v

end Dilation

/-! ### The normal operator under a diffeomorphism -/

/-- **The normal operator under a map multiplying `∂bar` by a constant.** If
`∂bar (σ ∘ f) = c • (∂bar σ) ∘ f` for every function `σ`, then the operator `D'` on `ℂ ⧸ Λ'` with
coefficients `c ν ∘ f` and `c μ ∘ f` satisfies `D' (σ ∘ f) = c • (D σ) ∘ f`, where
`D = ∂bar + ν + μ conj` on `ℂ ⧸ Λ`. -/
theorem torusCauchyRiemannOperator_comp_of_dbarFunction_comp {ν μ : ℂ ⧸ Λ → ℂ}
    {ν' μ' : ℂ ⧸ Λ' → ℂ} {f : ℂ ⧸ Λ' → ℂ ⧸ Λ} {c : ℂ}
    (hf : ∀ (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ'),
      (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction (fun y ↦ σ (f y)) x =
        c • (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (f x))
    (hν' : ∀ x, ν' x = c * ν (f x)) (hμ' : ∀ x, μ' x = c * μ (f x)) (σ : ℂ ⧸ Λ → ℂ)
    (x : ℂ ⧸ Λ') :
    torusCauchyRiemannOperator Λ' ν' μ' (fun y ↦ σ (f y)) x =
      c • torusCauchyRiemannOperator Λ ν μ σ (f x) := by
  refine ContinuousLinearMap.ext fun (v : ℂ) ↦ ?_
  have hv : (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction (fun y ↦ σ (f y)) x v =
      c * (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (f x) v :=
    congr($(hf σ x) v)
  calc torusCauchyRiemannOperator Λ' ν' μ' (fun y ↦ σ (f y)) x v
      = (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction (fun y ↦ σ (f y)) x v +
          (ν' x * σ (f x) + μ' x * conj (σ (f x))) * conj v :=
        torusCauchyRiemannOperator_apply _ x v
    _ = c * ((ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (f x) v +
          (ν (f x) * σ (f x) + μ (f x) * conj (σ (f x))) * conj v) := by
        rw [hv, hν', hμ']
        ring
    _ = c • torusCauchyRiemannOperator Λ ν μ σ (f x) v := by
        rw [torusCauchyRiemannOperator_apply, smul_eq_mul]

/-! ### The determinant sign under a diffeomorphism -/

section Sign

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}
  {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ) (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
  (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')

variable (A A' p) in
/-- The pullback of sections along a diffeomorphism `f` of tori, and `c` times the precomposition of
`(0,1)`-forms with `f`, as the isomorphism of `(0,1)`-forms. -/
private def torusZeroOneCompSMulEquiv (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ)) {c : ℂ}
    (hc : c ≠ 0) :
    zeroOneSobolevSections A volume p 0 ≃L[ℝ] zeroOneSobolevSections A' volume p 0 :=
  (torusZeroOneCompEquiv A A' p 0 f).trans
    (torusFrameZeroOneEquiv A' p contMDiff_const fun _ ↦ hc)

private theorem torusZeroOneCompSMulEquiv_apply (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ))
    {c : ℂ} (hc : c ≠ 0) (w : zeroOneSobolevSections A volume p 0) :
    torusZeroOneCompSMulEquiv A A' p f hc w =
      torusFrameZeroOneEquiv A' p contMDiff_const (fun _ ↦ hc)
        (torusZeroOneCompL A A' p 0 f f.isLocalDiffeomorph f.surjective w) := by
  rw [torusZeroOneCompSMulEquiv, ContinuousLinearEquiv.trans_apply, coe_torusZeroOneCompEquiv]

/-- The isomorphism `TauCeti.torusZeroOneCompSMulEquiv` commutes with multiplication by `i`. -/
private theorem torusZeroOneCompSMulEquiv_almostComplexStructure
    (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ)) {c : ℂ} (hc : c ≠ 0)
    (w : zeroOneSobolevSections A volume p 0) :
    torusZeroOneCompSMulEquiv A A' p f hc
        (zeroOneSobolevSections.almostComplexStructure A volume p 0 w) =
      zeroOneSobolevSections.almostComplexStructure A' volume p 0
        (torusZeroOneCompSMulEquiv A A' p f hc w) := by
  rw [torusZeroOneCompSMulEquiv_apply, torusZeroOneCompSMulEquiv_apply,
    torusZeroOneCompL_almostComplexStructure, torusFrameZeroOneEquiv_almostComplexStructure]

include hν hμ hν' hμ' in
/-- If `∂bar (σ ∘ f) = c • (∂bar σ) ∘ f`, `ν' = c ν ∘ f` and `μ' = c μ ∘ f`, the realizations of
`∂bar + ν + μ conj` on `ℂ ⧸ Λ` and of `∂bar + ν' + μ' conj` on `ℂ ⧸ Λ'` are conjugate by the
pullback of sections along `f` and `c` times the precomposition of `(0,1)`-forms with `f`. -/
private theorem torusCauchyRiemannSobolevL_comp_compDiffeomorphEquiv
    (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ)) {c : ℂ} (hc : c ≠ 0)
    (hf : ∀ (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ'),
      (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction (fun y ↦ σ (f y)) x =
        c • (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (f x))
    (hν'f : ∀ x, ν' x = c * ν (f x)) (hμ'f : ∀ x, μ' x = c * μ (f x)) (hp_top : p ≠ ⊤) :
    torusCauchyRiemannSobolevL A' hν' hμ' p ∘L
        (SobolevSection.compDiffeomorphEquiv A' A f volume p 1 :
          SobolevSection A volume p 1 →L[ℝ] SobolevSection A' volume p 1) =
      (torusZeroOneCompSMulEquiv A A' p f hc :
          zeroOneSobolevSections A volume p 0 →L[ℝ] zeroOneSobolevSections A' volume p 0) ∘L
        torusCauchyRiemannSobolevL A hν hμ p := by
  ext1 w
  have hw := congr($(torusCauchyRiemannSobolevL_comp_compLocalDiffeomorphL_of_eq_smul hν hμ
    hν' hμ' (A := A) (A' := A') f.isLocalDiffeomorph f.surjective hc
    (torusCauchyRiemannOperator_comp_of_dbarFunction_comp hf hν'f hμ'f) hp_top) w)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.coe_coe,
    SobolevSection.coe_compDiffeomorphEquiv, torusZeroOneCompSMulEquiv_apply,
    SobolevSection.compDiffeomorphL_eq_compLocalDiffeomorphL]
  exact hw

include hν hμ hν' hμ' in
/-- **The determinant sign is invariant under a diffeomorphism.** Let `f : ℂ ⧸ Λ' → ℂ ⧸ Λ` be a
diffeomorphism and `c ≠ 0` a constant with `∂bar (σ ∘ f) = c • (∂bar σ) ∘ f` for every function
`σ`, such as a translation (`c = 1`) or a dilation `z ↦ a z` (`c = conj a`). If `ν' = c ν ∘ f`
and `μ' = c μ ∘ f`, then for `1 < p < ∞` the normal operators `∂bar + ν + μ conj` on `ℂ ⧸ Λ` and
`∂bar + ν' + μ' conj` on `ℂ ⧸ Λ'` have the same determinant sign. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_diffeomorph
    (f : (ℂ ⧸ Λ') ≃ₘ⟮𝓘(ℝ, ℂ), 𝓘(ℝ, ℂ)⟯ (ℂ ⧸ Λ)) {c : ℂ} (hc : c ≠ 0)
    (hf : ∀ (σ : ℂ ⧸ Λ → ℂ) (x : ℂ ⧸ Λ'),
      (ofComplexManifold ℂ (ℂ ⧸ Λ')).dbarFunction (fun y ↦ σ (f y)) x =
        c • (ofComplexManifold ℂ (ℂ ⧸ Λ)).dbarFunction σ (f x))
    (hν'f : ∀ x, ν' x = c * ν (f x)) (hμ'f : ∀ x, μ' x = c * μ (f x)) (hp : 1 < p)
    (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign := by
  -- Both isomorphisms commute with multiplication by `i`, and they conjugate the complex-linear
  -- references `∂bar + ν` and `∂bar + ν'` as well as the operators.
  rw [torusCanonicalDetLineOrientation_def, torusCanonicalDetLineOrientation_def,
    ← IsComplexLinearMap.map_detLineCongr_canonicalDetLineOrientation
      (isComplexLinearMap_torusCauchyRiemannSobolevL A hν p)
      (isFredholm_torusCauchyRiemannSobolevL A hν contMDiff_const p hp hp_top)
      (isCompactOperator_torusCauchyRiemannSobolevL_sub A hν p hμ hp_top)
      (isComplexLinearMap_torusCauchyRiemannSobolevL A' hν' p)
      (isFredholm_torusCauchyRiemannSobolevL A' hν' contMDiff_const p hp hp_top)
      (isCompactOperator_torusCauchyRiemannSobolevL_sub A' hν' p hμ' hp_top)
      (SobolevSection.compDiffeomorphEquiv A' A f volume p 1)
      (torusZeroOneCompSMulEquiv A A' p f hc)
      (fun w ↦ by
        rw [SobolevSection.coe_compDiffeomorphEquiv]
        exact SobolevSection.compDiffeomorphL_almostComplexStructure w)
      (torusZeroOneCompSMulEquiv_almostComplexStructure f hc)
      (torusCauchyRiemannSobolevL_comp_compDiffeomorphEquiv hν contMDiff_const hν'
        contMDiff_const f hc hf hν'f (fun _ ↦ by rw [mul_zero]) hp_top)
      (torusCauchyRiemannSobolevL_comp_compDiffeomorphEquiv hν hμ hν' hμ' f hc hf hν'f hμ'f
        hp_top),
    Module.Ray.detLineSign_map_detLineCongr]

include hν hμ in
/-- **The determinant sign is invariant under translations.** For `a ∈ ℂ ⧸ Λ`, the normal
operators `∂bar + ν + μ conj` and `∂bar + ν (a + ·) + μ (a + ·) conj` of `ℂ ⧸ Λ`, the second the
pullback of the first along the translation by `a`, have the same determinant sign. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_translation {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (a : ℂ ⧸ Λ)
    (hν'a : ∀ x, ν' x = ν (a + x)) (hμ'a : ∀ x, μ' x = μ (a + x)) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A hν' hμ' hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign :=
  detLineSign_torusCanonicalDetLineOrientation_eq_of_diffeomorph hν hμ hν' hμ'
    (Diffeomorph.constVAdd 𝓘(ℝ, ℂ) ∞ a) one_ne_zero
    (fun σ x ↦ by
      -- The point `τ_a x` is rewritten by `rw`; `simp` rewrites the translate under the binder.
      rw [Diffeomorph.constVAdd_apply, vadd_eq_add, one_smul]
      simpa only [Diffeomorph.constVAdd_apply, vadd_eq_add]
        using dbarFunction_ofComplexManifold_comp_add_left σ a x)
    (fun x ↦ by simp [hν'a]) (fun x ↦ by simp [hμ'a]) hp hp_top

include hν hμ in
/-- **The determinant sign is invariant under dilations.** For `a ≠ 0` with `a Λ' = Λ`, the normal
operators `∂bar + ν + μ conj` on `ℂ ⧸ Λ` and `∂bar + conj a ν (a ·) + conj a μ (a ·) conj` on
`ℂ ⧸ Λ'`, the second the pullback of the first along the dilation `TauCeti.torusDilation`, have the
same determinant sign. -/
theorem detLineSign_torusCanonicalDetLineOrientation_eq_of_torusDilation {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ') (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'a : ∀ x, ν' x = conj a * ν (torusDilation Λ Λ' ha h x))
    (hμ'a : ∀ x, μ' x = conj a * μ (torusDilation Λ Λ' ha h x)) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    (torusCanonicalDetLineOrientation A' hν' hμ' hp hp_top).detLineSign =
      (torusCanonicalDetLineOrientation A hν hμ hp hp_top).detLineSign :=
  detLineSign_torusCanonicalDetLineOrientation_eq_of_diffeomorph hν hμ hν' hμ'
    (torusDilation Λ Λ' ha h) ((map_ne_zero conj).2 ha)
    dbarFunction_ofComplexManifold_comp_torusDilation hν'a hμ'a hp hp_top

end Sign

/-! ### The twisted signs under translations and dilations -/

section TwistSign

variable {A : FiniteBundleAtlas ℂ (ℂ ⧸ Λ) ℂ (Trivial (ℂ ⧸ Λ) ℂ)}
  {A' : FiniteBundleAtlas ℂ (ℂ ⧸ Λ') ℂ (Trivial (ℂ ⧸ Λ') ℂ)} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {ν μ : ℂ ⧸ Λ → ℂ} {ν' μ' : ℂ ⧸ Λ' → ℂ} (hν : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν)
  (hμ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ)
  [IsZLattice ℝ Λ.toIntSubmodule]

include hν hμ in
/-- **The twisted signs are invariant under translations.** For `a ∈ ℂ ⧸ Λ`, the normal operators
`∂bar + ν + μ conj` and `∂bar + ν (a + ·) + μ (a + ·) conj` of `ℂ ⧸ Λ` have the same determinant
sign twisted by every sign character. -/
theorem torusTwistSign_eq_of_translation {ν' μ' : ℂ ⧸ Λ → ℂ}
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ') (a : ℂ ⧸ Λ)
    (hν'a : ∀ x, ν' x = ν (a + x)) (hμ'a : ∀ x, μ' x = μ (a + x)) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusTwistSign A hν' hμ' hp hp_top = torusTwistSign A hν hμ hp hp_top := by
  funext χ
  obtain ⟨z₀, rfl⟩ := QuotientAddGroup.mk_surjective a
  have hE := cexp_neg_two_smul_signCharacterLift χ
  -- The coefficients of the twisted operator on `ℂ ⧸ Λ`, and their smoothness.
  have hνt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦
      ν x + π * I * (signCharacterLift χ 1 + I * signCharacterLift χ I) :=
    hν.add contMDiff_const
  have hμt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦
      μ x * torusLinearPhase Λ (-2 • signCharacterLift χ) hE x :=
    contDiff_mul.comp_contMDiff (hμ.prodMk_space (contMDiff_torusLinearPhase hE))
  have hτ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x : ℂ ⧸ Λ ↦ (z₀ : ℂ ⧸ Λ) + x :=
    contMDiff_const.add contMDiff_id (f := fun _ ↦ (z₀ : ℂ ⧸ Λ))
  rw [torusTwistSign_def, torusTwistSign_def,
    ← detLineSign_torusCanonicalDetLineOrientation_eq_of_translation hνt hμt (hνt.comp hτ)
      (hμt.comp hτ) (z₀ : ℂ ⧸ Λ) (fun _ ↦ rfl) (fun _ ↦ rfl) hp hp_top]
  -- The translate of the twisted operator is the twisted translate in the frame changed by the
  -- constant `e_c (z₀)`.
  refine (detLineSign_torusCanonicalDetLineOrientation_eq_of_frame (hνt.comp hτ) (hμt.comp hτ)
    (contMDiff_const (c := linearPhase (signCharacterLift χ) z₀))
    (fun _ ↦ linearPhase_ne_zero _ z₀) (fun x ↦ ?_) (fun x ↦ ?_) hp hp_top).symm
  · -- `∂bar` of the constant frame vanishes; its value at `1` is read on the tangent space `ℂ`.
    simp only [hν'a, dbarFunction_const, Function.comp_apply]
    exact (add_eq_left.2 (zero_div _)).symm
  · rw [mul_div_assoc, conj_linearPhase_div, hμ'a, Function.comp_apply, torusLinearPhase_mk_add]
    ring

variable [IsZLattice ℝ Λ'.toIntSubmodule]

include hν hμ in
/-- **The twisted signs are invariant under dilations.** For `a ≠ 0` with `a Λ' = Λ`, the
determinant sign of `∂bar + conj a ν (a ·) + conj a μ (a ·) conj` on `ℂ ⧸ Λ'` twisted by the sign
character `χ (a ·)` of `Λ'` is the determinant sign of `∂bar + ν + μ conj` on `ℂ ⧸ Λ` twisted by
`χ`. -/
theorem torusTwistSign_comp_torusDilationLatticeEquiv {a : ℂ} (ha : a ≠ 0)
    (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ') (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν')
    (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'a : ∀ x, ν' x = conj a * ν (torusDilation Λ Λ' ha h x))
    (hμ'a : ∀ x, μ' x = conj a * μ (torusDilation Λ Λ' ha h x)) (hp : 1 < p) (hp_top : p ≠ ⊤)
    (χ : Λ →+ ZMod 2) :
    torusTwistSign A' hν' hμ' hp hp_top
        (χ.comp (torusDilationLatticeEquiv Λ Λ' ha h).toAddMonoidHom) =
      torusTwistSign A hν hμ hp hp_top χ := by
  set c := signCharacterLift χ
  have hE := cexp_neg_two_smul_signCharacterLift χ
  set f := torusDilation Λ Λ' ha h
  -- The coefficients of the operator on `ℂ ⧸ Λ` twisted by `χ`, and their smoothness.
  have hνt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ ν x + π * I * (c 1 + I * c I) :=
    hν.add contMDiff_const
  have hμt : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ μ x * torusLinearPhase Λ (-2 • c) hE x :=
    contDiff_mul.comp_contMDiff (hμ.prodMk_space (contMDiff_torusLinearPhase hE))
  -- Their pullbacks along the dilation, multiplied by `conj a`.
  have hνt' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦ conj a * (ν (f x) + π * I * (c 1 + I * c I)) :=
    contDiff_mul.comp_contMDiff (contMDiff_const.prodMk_space (hνt.comp f.contMDiff))
  have hμt' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ fun x ↦
      conj a * (μ (f x) * torusLinearPhase Λ (-2 • c) hE (f x)) :=
    contDiff_mul.comp_contMDiff (contMDiff_const.prodMk_space (hμt.comp f.contMDiff))
  -- The lift `c (a ·)` of `χ (a ·)`. In its phase frame, the operator twisted by `χ (a ·)` is the
  -- pullback along the dilation of the operator twisted by `χ` in the phase frame of `c`, since
  -- `c a + i c (a i) = conj a (c 1 + i c i)`.
  set c' : ℂ →L[ℝ] ℝ := c.comp (ContinuousLinearMap.mul ℝ ℂ a)
  have hc'z (z : ℂ) : c' z = c (a * z) := rfl
  rw [torusTwistSign_eq_detLineSign A' hν' hμ' hp hp_top c'
      (fun g ↦ by
        simpa [hc'z] using cexp_signCharacterLift χ (torusDilationLatticeEquiv Λ Λ' ha h g))
      hνt' hμt' (fun z ↦ ?_) (fun z ↦ ?_), torusTwistSign_def]
  · exact detLineSign_torusCanonicalDetLineOrientation_eq_of_torusDilation hνt hμt ha h hνt' hμt'
      (fun _ ↦ rfl) (fun _ ↦ rfl) hp hp_top
  · rw [hν'a, torusDilation_mk, hc'z, hc'z,
      c.ofReal_apply_mul_one_add_I_mul_ofReal_apply_mul_I a]
    ring
  · rw [hμ'a, torusDilation_mk, torusLinearPhase_mk, linearPhase_apply, linearPhase_apply]
    simp only [FunLike.coe_smul, Pi.smul_apply, hc'z]
    ring

include hν hμ in
/-- **The twist label does not depend on the uniformization.** For `a ≠ 0` with `a Λ' = Λ`, the
label `i ∈ Fin 4` read off the twisted signs of `∂bar + conj a ν (a ·) + conj a μ (a ·) conj` on
`ℂ ⧸ Λ'` is the label of `∂bar + ν + μ conj` on `ℂ ⧸ Λ`: the dilation of lattices matches their
sign characters and their twisted signs. -/
theorem twistLabel_torusTwistSign_eq_of_torusDilation [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ'] [Module.Finite ℤ Λ'] (hrank : Module.finrank ℤ Λ = 2)
    (hrank' : Module.finrank ℤ Λ' = 2) {a : ℂ} (ha : a ≠ 0) (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ')
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'a : ∀ x, ν' x = conj a * ν (torusDilation Λ Λ' ha h x))
    (hμ'a : ∀ x, μ' x = conj a * μ (torusDilation Λ Λ' ha h x)) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    twistLabel hrank' (torusTwistSign A' hν' hμ' hp hp_top) =
      twistLabel hrank (torusTwistSign A hν hμ hp hp_top) := by
  have hs : torusTwistSign A hν hμ hp hp_top = torusTwistSign A' hν' hμ' hp hp_top ∘
      (torusDilationLatticeEquiv Λ Λ' ha h).symm.addMonoidHomCongrLeft :=
    funext fun χ ↦
      (torusTwistSign_comp_torusDilationLatticeEquiv hν hμ ha h hν' hμ' hν'a hμ'a hp hp_top χ).symm
  exact Fin.ext (by rw [val_twistLabel, val_twistLabel, hs, twistIndex_comp_addMonoidHomCongrLeft])

include hν hμ in
/-- **The local series of a torus does not depend on the uniformization.** For `a ≠ 0` with
`a Λ' = Λ`, the local series `f_(σ, i)` read off the twisted signs of
`∂bar + conj a ν (a ·) + conj a μ (a ·) conj` on `ℂ ⧸ Λ'` is that of `∂bar + ν + μ conj` on
`ℂ ⧸ Λ`. -/
theorem torusWeightSeries_torusTwistSign_eq_of_torusDilation [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
    [Module.Free ℤ Λ'] [Module.Finite ℤ Λ'] (hrank : Module.finrank ℤ Λ = 2)
    (hrank' : Module.finrank ℤ Λ' = 2) {a : ℂ} (ha : a ≠ 0) (h : ∀ z, a * z ∈ Λ ↔ z ∈ Λ')
    (hν' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ ν') (hμ' : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ μ')
    (hν'a : ∀ x, ν' x = conj a * ν (torusDilation Λ Λ' ha h x))
    (hμ'a : ∀ x, μ' x = conj a * μ (torusDilation Λ Λ' ha h x)) (hp : 1 < p) (hp_top : p ≠ ⊤) :
    torusWeightSeries (decide (torusTwistSign A' hν' hμ' hp hp_top 0 = 1))
        (twistLabel hrank' (torusTwistSign A' hν' hμ' hp hp_top)) =
      torusWeightSeries (decide (torusTwistSign A hν hμ hp hp_top 0 = 1))
        (twistLabel hrank (torusTwistSign A hν hμ hp hp_top)) := by
  have h₀ := torusTwistSign_comp_torusDilationLatticeEquiv (A := A) (A' := A') hν hμ ha h hν' hμ'
    hν'a hμ'a hp hp_top 0
  rw [AddMonoidHom.zero_comp] at h₀
  rw [h₀, twistLabel_torusTwistSign_eq_of_torusDilation hν hμ hrank hrank' ha h hν' hμ' hν'a hμ'a hp
    hp_top]

end TwistSign

end TauCeti

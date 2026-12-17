/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
public import TauCeti.Geometry.Manifold.Morse.Boundary.WittenIntegral
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
import TauCeti.Geometry.Manifold.Morse.Boundary.Circle.Cohomology
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.AddCircle

/-!
# The Witten integration map of `δ cos (2 (θ - r))` on the circle

Helffer and Sjöstrand compare Witten's deformation `d_t = e^{-t f} d e^{t f}` of the de Rham complex
with the Morse cochain complex through the integration map `I_t(ω)(p) = ∫_{W^u(p)} e^{t f} ω`,
which integrates a form of degree `ind p` against the weight `e^{t f}` over the unstable manifold of
the critical point `p`. This file constructs that map on the circle `S¹ = ℝ ⧸ 2πℤ` for the Morse
function `f = δ cos (2 (θ - r))` with `δ > 0` (`TauCeti.circleCosTwo`), every adapted
pseudo-gradient and all orientation data, proves its cochain identity, and shows that it induces an
isomorphism from the cohomology of `d_t` onto real Morse cohomology for every `t`. Unlike the local
model on a coordinate plane (`TauCeti.euclideanWittenIntegral`), the unstable manifolds of the
maxima are arcs with two ends, so the Morse coboundary enters the identity.

The function `f` has the two minima `q_i` of index `0` and the two maxima `p_j` of index `1`. The
unstable manifold of `q_i` is the point `q_i`, oriented by its augmentation sign `η_i = ±1`, and
that of `p_j` is the open arc `(r + j π - π / 2, r + j π + π / 2)` from `q_{j + 1}` to `q_j`
(`TauCeti.IsAdaptedPseudoGradient.mem_unstableSet_circleCosTwoMax_iff`), whose orientation is
`ε_j = ±1` times `+∂_θ`, `ε_j` being the fundamental sign of `p_j`. So the integration map is
(`TauCeti.MorseOrientation.wittenIntegralZero`, defined for every function on every manifold,
and `TauCeti.IsAdaptedPseudoGradient.circleCosTwoWittenIntegralOne`)

* `I_t g (q) = η_q e^{t f(q)} g(q)` on functions `g`, and
* `I_t α (p) = ε_p ∫_{y - π / 2}^{y + π / 2} e^{t f} α` on `1`-forms `α`, the integral running
  along the quotient map `ℝ → S¹` from `y - π / 2` to `y + π / 2` for a real lift `y` of `p`,

with values in the integral Morse cochains `Hom_ℤ(CM_k(f; ℤ), ℝ)` of index `k`, the terms of
`TauCeti.IsAdaptedPseudoGradient.IsMorseSmale.signedMorseCochainComplex`, whose coboundary is
`δa = a ∘ ∂`.

* **The cochain identity.** `I_t (d_t g) = -(I_t g) ∘ ∂`
  (`TauCeti.IsAdaptedPseudoGradient.circleCosTwoWittenIntegralOne_wittenExtDerivₗ`). Since
  `e^{t f} d_t g = d (e^{t f} g)`, the fundamental theorem of calculus computes the integral over
  the arc of `p_j` as `e^{t f} g` at `q_j` minus its value at `q_{j + 1}`, while the coefficient of
  `q_i` in the integral Morse boundary of `p_j` is `-ε_j η_i` for `i = j` and `ε_j η_i` otherwise
  (`TauCeti.IsAdaptedPseudoGradient.signedMorseBoundaryCoeff_circleCosTwo`). The sign records that
  these coefficients orient the ends of the unstable arc opposite to the outward-normal-first
  convention of Stokes' theorem; equivalently, `I_t` in degree zero and `-I_t` in degree one
  commute with the differentials.
* **Degree one.** A `1`-form `α` is `d_t g` for some `g` exactly when `I_t α` is a coboundary
  (`exists_wittenExtDerivₗ_eq_iff_exists_circleCosTwoWittenIntegralOne_eq_comp`), and every cochain
  of degree one is `I_t α` plus a coboundary
  (`exists_eq_circleCosTwoWittenIntegralOne_add_comp`). A cochain `b` is a coboundary exactly
  when its value `ε₀ b(p₀) + ε₁ b(p₁)` on the fundamental cycle vanishes, and for `b = I_t α` this
  value is the integral of `e^{t f} α` over the circle, as the two unstable arcs tile it
  (`AddCircle.pathIntegral_coe_add_period_eq_integralTopForm`). The form `α` is `d_t`-exact
  exactly when `e^{t f} α` is exact (`TauCeti.exists_wittenExtDerivₗ_eq_iff_mem_exactForms`), and
  a top form on the circle is exact exactly when its integral vanishes
  (`TauCeti.mem_exactForms_iff_integralTopForm_eq_zero`).
* **Degree zero.** The integral of a function `g` with `d_t g = 0` is a cocycle
  (`wittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero_circleCosTwo`); it vanishes only for
  `g = 0` (`eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero_circleCosTwo`); and
  every cocycle is the integral of such a `g`
  (`exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq_circleCosTwo`). The kernel of `d_t`
  on functions is spanned by `e^{-t f}`
  (`TauCeti.wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul`), which `I_t` sends to the cochain
  `q ↦ η_q`.

So in both degrees, and for every `t`, `I_t` induces a bijection from the cohomology of the Witten
complex, which is de Rham cohomology (`TauCeti.wittenCohomologyIso`), onto real Morse cohomology.
The comparison theorems are in the namespace `TauCeti.IsAdaptedPseudoGradient`, except the
degree-zero injectivity theorem, which only involves the orientation data and is in the namespace
`TauCeti.MorseOrientation`.

## Main definitions

* `TauCeti.IsAdaptedPseudoGradient.circleCosTwoWittenIntegralOne`: the integration map on
  `1`-forms.

## References

* E. Witten, *Supersymmetry and Morse theory*, J. Differential Geom. **17** (1982), 661–692, §2.
* B. Helffer and J. Sjöstrand, *Puits multiples en mécanique semi-classique IV: étude du
  complexe de Witten*, Comm. Partial Differential Equations **10** (1985), 245–340 (the
  comparison of the Witten complex with the Morse complex by integration over the unstable
  manifolds).
-/

public section

noncomputable section

open Function Module Set
open scoped Manifold ContDiff Real

namespace TauCeti

local instance circleWittenIntegralTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

variable {δ r : ℝ} {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

/-- The positive orientation of the circle, indexed by `Fin (finrank ℝ ℝ)`. -/
private abbrev circleOrientation :
    Manifold.Orientation 𝓘(ℝ) (AddCircle (2 * π)) (Fin (finrank ℝ ℝ)) :=
  (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)

/-- A real lift of a point of the circle. -/
private def circleLift (x : AddCircle (2 * π)) : ℝ := AddCircle.equivIco (2 * π) 0 x

private theorem coe_circleLift (x : AddCircle (2 * π)) : (circleLift x : AddCircle (2 * π)) = x :=
  (AddCircle.equivIco (2 * π) 0).symm_apply_apply x

/-- The line integral of `1`-forms along the quotient map `ℝ → ℝ ⧸ 2πℤ` over `a..b`, as a linear
map. -/
private def arcIntegralₗ (a b : ℝ) : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1 →ₗ[ℝ] ℝ where
  toFun φ := pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) a b
  map_add' φ ψ := pathIntegral_add
    (φ.isSmoothForm.of_le zero_le |>.intervalIntegrable_apply_curveVelocity
      (AddCircle.contMDiff_coe (2 * π) 1) a b)
    (ψ.isSmoothForm.of_le zero_le |>.intervalIntegrable_apply_curveVelocity
      (AddCircle.contMDiff_coe (2 * π) 1) a b)
  map_smul' c φ := pathIntegral_smul c φ.val _ a b

private theorem arcIntegralₗ_apply (a b : ℝ) (φ : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) :
    arcIntegralₗ a b φ = pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) a b :=
  (rfl)

namespace IsAdaptedPseudoGradient

variable (hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X)
  (𝔬 : MorseOrientation (circleCosTwo δ r) X)

/-- **The Witten integration map in degree one.** For an adapted pseudo-gradient of
`f = δ cos (2 (θ - r))`, orientation data of its unstable manifolds and `t : ℝ`, the linear map
sending a `1`-form `α` on the circle to the integral Morse cochain of index `1` whose value at a
critical point `p` of index `1` is `ε_p ∫_{y - π / 2}^{y + π / 2} e^{t f} α`, the integral along the
quotient map over the arc of length `π` around a real lift `y` of `p`, weighted by the fundamental
sign `ε_p` of `p` for the positive orientation of the circle
(`TauCeti.IsAdaptedPseudoGradient.circleCosTwoWittenIntegralOne_single`). For `δ > 0` that arc is
the unstable manifold of the maximum `p`, and `ε_p` compares its orientation with `+∂_θ`. -/
def circleCosTwoWittenIntegralOne (t : ℝ) :
    SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1 →ₗ[ℝ]
      (({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] ℝ) :=
  (Finsupp.llift ℝ ℤ ℝ _).toLinearMap ∘ₗ LinearMap.pi fun p ↦
    (hX.fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)) p.val : ℝ) •
      arcIntegralₗ (circleLift p.val.val - π / 2) (circleLift p.val.val + π / 2) ∘ₗ
        (expSMulEquiv 1 (circleCosTwoSmooth δ r) t).toLinearMap

/-- The Witten integration map in degree one at a maximum `p`, computed on the arc
`[y - π / 2, y + π / 2]` around any real lift `y` of `p`. -/
theorem circleCosTwoWittenIntegralOne_single (t : ℝ)
    (α : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1)
    (p : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1}) (n : ℤ) {y : ℝ}
    (hy : (y : AddCircle (2 * π)) = p.val.val) :
    hX.circleCosTwoWittenIntegralOne 𝔬 t α (Finsupp.single p n) =
      n * (hX.fundamentalSign 𝔬
        ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm)) p.val *
        pathIntegral (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).val
          ((↑) : ℝ → AddCircle (2 * π)) (y - π / 2) (y + π / 2)) := by
  simp only [circleCosTwoWittenIntegralOne, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, Finsupp.llift_apply, Finsupp.lift_apply, LinearMap.pi_apply,
    LinearMap.smul_apply, arcIntegralₗ_apply, smul_eq_mul, zsmul_eq_mul]
  rw [Finsupp.sum_single_index (by simp), sub_eq_add_neg, sub_eq_add_neg,
    AddCircle.pathIntegral_coe_add_eq_of_coe_eq (2 * π) _ (-(π / 2)) (π / 2)
      ((coe_circleLift p.val.val).trans hy.symm)]

end IsAdaptedPseudoGradient

/-! ### The cochain identity -/

/-- The real number `r + j π` lifts the maximum `p_j`. -/
private theorem coe_add_mul_pi_eq_circleCosTwoMaxEquiv (hδ : 0 < δ) (j : Fin 2) :
    ((r + (j : ℕ) * π : ℝ) : AddCircle (2 * π)) = (circleCosTwoMaxEquiv hδ r j).val.val := by
  rw [circleCosTwoMaxEquiv_apply, coe_circleCosTwoMaxCrit, circleCosTwoMax_def]

/-- The left end of the unstable arc `(r + j π - π / 2, r + j π + π / 2)` of the maximum `p_j` is
the minimum `q_{j + 1}`. -/
private theorem coe_sub_pi_div_two_eq_circleCosTwoMin (r : ℝ) (j : Fin 2) :
    ((r + j * π - π / 2 : ℝ) : AddCircle (2 * π)) = circleCosTwoMin r (j + 1) := by
  rw [circleCosTwoMin_def, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub,
    AddCircle.coe_eq_zero_iff]
  fin_cases j
  · exact ⟨1, by simp; ring⟩
  · exact ⟨0, by simp; ring⟩

/-- The right end of the unstable arc `(r + j π - π / 2, r + j π + π / 2)` of the maximum `p_j` is
the minimum `q_j`. -/
private theorem coe_add_pi_div_two_eq_circleCosTwoMin (r : ℝ) (j : Fin 2) :
    ((r + j * π + π / 2 : ℝ) : AddCircle (2 * π)) = circleCosTwoMin r j := by
  rw [circleCosTwoMin_def]
  congr 1
  ring

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X}

/-- The Witten integration map in degree one at the maximum `p_j`, computed on its unstable arc
`[r + j π - π / 2, r + j π + π / 2]`. -/
private theorem circleCosTwoWittenIntegralOne_single_circleCosTwoMaxEquiv (hδ : 0 < δ) (t : ℝ)
    (α : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) (j : Fin 2) :
    hX.circleCosTwoWittenIntegralOne 𝔬 t α (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) =
      hX.fundamentalSign 𝔬 circleOrientation (circleCosTwoMaxCrit δ r j) *
        pathIntegral (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).val
          ((↑) : ℝ → AddCircle (2 * π)) (r + (j : ℕ) * π - π / 2) (r + (j : ℕ) * π + π / 2) := by
  rw [circleCosTwoWittenIntegralOne_single _ _ _ _ _ _
    (coe_add_mul_pi_eq_circleCosTwoMaxEquiv hδ j), Int.cast_one, one_mul,
    circleCosTwoMaxEquiv_apply]

/-- The graded integral Morse boundary of the maximum `p_j` is `-ε_j η_j q_j + ε_j η_{j+1} q_{j+1}`,
where `ε_j` is the fundamental sign of `p_j` and `η_i` the augmentation sign of `q_i`. -/
private theorem signedMorseBoundaryAt_single_circleCosTwoMaxEquiv (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (j : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) =
      Finsupp.single (circleCosTwoMinEquiv hδ r j) (-(hX.fundamentalSign 𝔬 circleOrientation
          (circleCosTwoMaxCrit δ r j) * 𝔬.augmentationSign (circleCosTwoMinCrit δ r j))) +
        Finsupp.single (circleCosTwoMinEquiv hδ r (j + 1)) (hX.fundamentalSign 𝔬 circleOrientation
          (circleCosTwoMaxCrit δ r j) * 𝔬.augmentationSign (circleCosTwoMinCrit δ r (j + 1))) := by
  ext q
  obtain ⟨i, rfl⟩ := (circleCosTwoMinEquiv hδ r).surjective q
  rw [signedMorseBoundaryAt_single_apply, add_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [(circleCosTwoMinEquiv hδ r).injective.eq_iff]
  rw [circleCosTwoMaxEquiv_apply, circleCosTwoMinEquiv_apply,
    signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬]
  fin_cases i <;> fin_cases j <;> simp

/-- **The cochain identity of the Witten integration map on the circle.** For `δ > 0`, every
adapted pseudo-gradient of `f = δ cos (2 (θ - r))` and all orientation data, the Witten integration
maps intertwine the Witten differential `d_t` with the Morse coboundary `δa = a ∘ ∂` up to sign:
`I_t (d_t g) = -(I_t g) ∘ ∂` for every function `g`. -/
theorem circleCosTwoWittenIntegralOne_wittenExtDerivₗ (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    (g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0) :
    hX.circleCosTwoWittenIntegralOne 𝔬 t (wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g) =
      -(𝔬.wittenIntegralZero t g ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) := by
  refine Finsupp.lhom_ext fun p n ↦ ?_
  obtain ⟨j, rfl⟩ := (circleCosTwoMaxEquiv hδ r).surjective p
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
  congr 1
  rw [circleCosTwoWittenIntegralOne_single_circleCosTwoMaxEquiv hδ, expSMulEquiv_wittenExtDerivₗ,
    mextDerivₗ_apply,
    pathIntegral_mextDeriv ((expSMulEquiv 0 (circleCosTwoSmooth δ r) t g).isSmoothForm.of_le
      (by simp)) (AddCircle.contMDiff_coe (2 * π) 1),
    coe_add_pi_div_two_eq_circleCosTwoMin, coe_sub_pi_div_two_eq_circleCosTwoMin,
    LinearMap.neg_apply, LinearMap.comp_apply,
    signedMorseBoundaryAt_single_circleCosTwoMaxEquiv hδ hf, map_add]
  have hη (i : Fin 2) := 𝔬.augmentationSign_mul_self (R := ℝ)
    (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  simp only [MorseOrientation.wittenIntegralZero_single, circleCosTwoMinEquiv_apply,
    coe_expSMulEquiv, coe_circleCosTwoSmooth, Int.cast_neg, Int.cast_mul, _root_.smul_apply,
    smul_eq_mul]
  rw [coe_circleCosTwoMinCrit, coe_circleCosTwoMinCrit]
  linear_combination -(hX.fundamentalSign 𝔬 circleOrientation (circleCosTwoMaxCrit δ r j) : ℝ) *
    ((Real.exp (t * circleCosTwo δ r (circleCosTwoMin r j)) * g.val (circleCosTwoMin r j) 0) *
      (hη j) -
    (Real.exp (t * circleCosTwo δ r (circleCosTwoMin r (j + 1))) *
      g.val (circleCosTwoMin r (j + 1)) 0) * (hη (j + 1)))

/-! ### Comparison in degree one -/

/-- The signed sum `ε₀ I_t α (p₀) + ε₁ I_t α (p₁)` of the Witten integration map over the two
maxima is the integral of `e^{t f} α` over the circle: the two unstable arcs tile the circle. -/
private theorem sum_fundamentalSign_mul_circleCosTwoWittenIntegralOne (hδ : 0 < δ) (t : ℝ)
    (α : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) :
    ∑ j : Fin 2, (hX.fundamentalSign 𝔬 circleOrientation (circleCosTwoMaxCrit δ r j) : ℝ) *
        hX.circleCosTwoWittenIntegralOne 𝔬 t α (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) =
      integralTopForm (AddCircle.orientation (2 * π))
        (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).val := by
  set φ := expSMulEquiv 1 (circleCosTwoSmooth δ r) t α
  have hε (j : Fin 2) := hX.fundamentalSign_mul_self (R := ℝ) (𝔬 := 𝔬) (oM := circleOrientation)
    (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hint (a b : ℝ) := φ.isSmoothForm.of_le zero_le |>.intervalIntegrable_apply_curveVelocity
    (AddCircle.contMDiff_coe (2 * π) 1) a b
  simp only [Fin.sum_univ_two, circleCosTwoWittenIntegralOne_single_circleCosTwoMaxEquiv hδ]
  rw [← AddCircle.pathIntegral_coe_add_period_eq_integralTopForm (2 * π)
      (φ.isSmoothForm.integrableTopForm
        (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
        (Module.Basis.singleton (Fin 1) ℝ)) (r - π / 2),
    ← pathIntegral_add_adjacent (hint (r - π / 2) (r + π / 2)) (hint _ _)]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul]
  rw [show r + π - π / 2 = r + π / 2 by ring, show r + π + π / 2 = r - π / 2 + 2 * π by ring]
  linear_combination
    pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) (r - π / 2) (r + π / 2) * hε 0 +
    pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) (r + π / 2) (r - π / 2 + 2 * π) * hε 1

/-- **Coboundaries of degree one on the circle.** A cochain `b` of degree one is a Morse coboundary
`a ∘ ∂` exactly when `ε₀ b(p₀) + ε₁ b(p₁) = 0`, its value on the fundamental cycle. -/
private theorem exists_eq_comp_iff_sum_eq_zero (hδ : 0 < δ) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (b : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] ℝ) :
    (∃ a, b = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) ↔
      ∑ j : Fin 2, (hX.fundamentalSign 𝔬 circleOrientation (circleCosTwoMaxCrit δ r j) : ℝ) *
        b (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) = 0 := by
  -- The sum is the value of the extension of `b` on the fundamental chain `[S¹]`.
  have hS : signedMorseCochainExtension _ ℝ 1 b
      (hX.signedMorseFundamentalChain 𝔬 circleOrientation hf ℝ) =
      ∑ j : Fin 2, (hX.fundamentalSign 𝔬 circleOrientation (circleCosTwoMaxCrit δ r j) : ℝ) *
        b (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1) := by
    rw [signedMorseFundamentalChain_circleCosTwo hδ hX 𝔬 _ hf ℝ, map_add,
      signedMorseCochainExtension_single_of_eq _ _ (manifoldMorseIndex_circleCosTwoMaxCrit hδ r 0),
      signedMorseCochainExtension_single_of_eq _ _ (manifoldMorseIndex_circleCosTwoMaxCrit hδ r 1),
      Fin.sum_univ_two, circleCosTwoMaxEquiv_apply, circleCosTwoMaxEquiv_apply]
  rw [← hS]
  constructor
  · rintro ⟨a, rfl⟩
    rw [signedMorseCochainExtension_comp_signedMorseBoundaryAt, LinearMap.comp_apply,
      (isMorseSmale_circleCosTwo hδ.ne' hX).signedMorseBoundary_signedMorseFundamentalChain,
      map_zero]
  · intro hb
    obtain ⟨η, -, hη⟩ := exists_eq_comp_signedMorseBoundary_circleCosTwo hδ hX 𝔬 _ hf
      (fun p hp ↦ signedMorseCochainExtension_single_of_ne _ _ hp _) hb
    refine ⟨signedMorseCochainRestriction _ ℝ 0 η, ?_⟩
    rw [signedMorseCochainRestriction_comp_signedMorseBoundaryAt, ← hη,
      signedMorseCochainRestriction_signedMorseCochainExtension]

/-- **Comparison in degree one: exactness.** For `δ > 0`, every adapted pseudo-gradient of
`f = δ cos (2 (θ - r))` and all orientation data, a `1`-form `α` on the circle is exact for the
Witten differential, `α = d_t g`, exactly when its Witten integral `I_t α` is a Morse coboundary
`a ∘ ∂`. -/
theorem exists_wittenExtDerivₗ_eq_iff_exists_circleCosTwoWittenIntegralOne_eq_comp (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    (α : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) :
    (∃ g, wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = α) ↔
      ∃ a, hX.circleCosTwoWittenIntegralOne 𝔬 t α = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 := by
  rw [exists_wittenExtDerivₗ_eq_iff_mem_exactForms,
    mem_exactForms_iff_integralTopForm_eq_zero (AddCircle.orientation (2 * π)),
    exists_eq_comp_iff_sum_eq_zero hδ hf, sum_fundamentalSign_mul_circleCosTwoWittenIntegralOne hδ]

/-- **Comparison in degree one: surjectivity.** For `δ > 0`, every adapted pseudo-gradient of
`f = δ cos (2 (θ - r))` and all orientation data, every Morse cochain `b` of degree one differs from
the Witten integral `I_t α` of some `1`-form `α` by a coboundary `a ∘ ∂`. -/
theorem exists_eq_circleCosTwoWittenIntegralOne_add_comp (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    (b : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] ℝ) :
    ∃ α a, b = hX.circleCosTwoWittenIntegralOne 𝔬 t α + a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 := by
  set c := ∑ j : Fin 2, (hX.fundamentalSign 𝔬 circleOrientation (circleCosTwoMaxCrit δ r j) : ℝ) *
    b (Finsupp.single (circleCosTwoMaxEquiv hδ r j) 1)
  -- The multiple of `e^{-t f} dθ` whose weighted integral is the value `c` of `b` on `[S¹]`.
  set α := (c / (2 * π)) • expSMulEquiv 1 (circleCosTwoSmooth δ r) (-t) (AddCircle.timeForm (2 * π))
  have hα : expSMulEquiv 1 (circleCosTwoSmooth δ r) t α =
      (c / (2 * π)) • AddCircle.timeForm (2 * π) := by
    rw [map_smul, ← expSMulEquiv_symm, LinearEquiv.apply_symm_apply]
  obtain ⟨a, ha⟩ := (exists_eq_comp_iff_sum_eq_zero (hX := hX) (𝔬 := 𝔬) hδ hf
    (b - hX.circleCosTwoWittenIntegralOne 𝔬 t α)).2 (by
      simp only [LinearMap.sub_apply, mul_sub, Finset.sum_sub_distrib]
      rw [sum_fundamentalSign_mul_circleCosTwoWittenIntegralOne hδ t α, hα, Submodule.coe_smul,
        integralTopForm_smul, AddCircle.integralTopForm_timeForm]
      field_simp [Real.pi_pos.ne']
      ring)
  exact ⟨α, a, by rw [← ha, add_sub_cancel]⟩

/-! ### Comparison in degree zero -/

/-- **Comparison in degree zero: cocycles.** The Witten integral of a function `g` with `d_t g = 0`
is a Morse cocycle. -/
theorem wittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero_circleCosTwo (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    {g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0}
    (hg : wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0) :
    𝔬.wittenIntegralZero t g ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0 := by
  rw [← neg_eq_zero, ← circleCosTwoWittenIntegralOne_wittenExtDerivₗ hδ hf, hg, map_zero]

end IsAdaptedPseudoGradient

namespace MorseOrientation

/-- The Witten integration map in degree zero sends the generator `e^{-t f}` of the kernel of `d_t`
to the cochain `q ↦ η_q`, the augmentation signs at the minima. -/
private theorem wittenIntegralZero_expSMulEquiv_neg_circleCosTwo
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (t : ℝ)
    (q : {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0}) (n : ℤ) :
    𝔬.wittenIntegralZero t (expSMulEquiv 0 (circleCosTwoSmooth δ r) (-t)
      (SmoothForm.ofFunction (ContMDiffMap.const 1))) (Finsupp.single q n) =
      n * 𝔬.augmentationSign q.val := by
  rw [wittenIntegralZero_single]
  simp only [coe_expSMulEquiv, _root_.smul_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, ContMDiffMap.const_apply, smul_eq_mul, mul_one,
    coe_circleCosTwoSmooth, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

/-- **Comparison in degree zero: injectivity.** A function `g` with `d_t g = 0` whose Witten
integral vanishes is zero. -/
theorem eq_zero_of_wittenExtDerivₗ_eq_zero_of_wittenIntegralZero_eq_zero_circleCosTwo
    (𝔬 : MorseOrientation (circleCosTwo δ r) X) (hδ : 0 < δ) (t : ℝ)
    {g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0}
    (hg : wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0)
    (hI : 𝔬.wittenIntegralZero t g = 0) : g = 0 := by
  obtain ⟨c, rfl⟩ := (wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul g).1 hg
  have h := LinearMap.congr_fun hI (Finsupp.single (circleCosTwoMinEquiv hδ r 0) 1)
  rw [map_smul, LinearMap.smul_apply, wittenIntegralZero_expSMulEquiv_neg_circleCosTwo,
    LinearMap.zero_apply, Int.cast_one, one_mul, smul_eq_mul, mul_eq_zero] at h
  have hη := 𝔬.augmentationSign_mul_self (R := ℝ) (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0)
  rcases h with rfl | h
  · rw [zero_smul]
  · rw [circleCosTwoMinEquiv_apply] at h
    rw [h, zero_mul] at hη
    exact absurd hη zero_ne_one

end MorseOrientation

namespace IsAdaptedPseudoGradient

variable {hX : IsAdaptedPseudoGradient (circleCosTwo δ r) X}
  {𝔬 : MorseOrientation (circleCosTwo δ r) X}

/-- **Comparison in degree zero: surjectivity.** Every Morse cocycle `a` of degree zero is the
Witten integral of a function `g` with `d_t g = 0`, a constant multiple of `e^{-t f}`. -/
theorem exists_wittenExtDerivₗ_eq_zero_and_wittenIntegralZero_eq_circleCosTwo (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    {a : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0) :
    ∃ g, wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0 ∧ 𝔬.wittenIntegralZero t g = a := by
  -- The extension of the cocycle `a` is a multiple `c • ε` of the augmentation.
  obtain ⟨c, hc⟩ : ∃ c : ℝ, signedMorseCochainExtension _ ℝ 0 a = c • 𝔬.signedMorseAugmentation ℝ :=
    ⟨_, eq_smul_signedMorseAugmentation_circleCosTwo hδ hX 𝔬 hf
      (fun p hp ↦ signedMorseCochainExtension_single_of_ne _ _ hp _)
      ((signedMorseCochainExtension_comp_signedMorseBoundary_eq_zero_iff a).2 ha)⟩
  have hη := congrArg (signedMorseCochainRestriction _ ℝ 0) hc
  rw [signedMorseCochainRestriction_signedMorseCochainExtension] at hη
  refine ⟨c • expSMulEquiv 0 (circleCosTwoSmooth δ r) (-t)
      (SmoothForm.ofFunction (ContMDiffMap.const 1)), by
      rw [map_smul, wittenExtDerivₗ_expSMulEquiv_neg_ofFunction_one, smul_zero],
    Finsupp.lhom_ext fun q n ↦ ?_⟩
  rw [map_smul, LinearMap.smul_apply,
    MorseOrientation.wittenIntegralZero_expSMulEquiv_neg_circleCosTwo, hη,
    signedMorseCochainRestriction_single, LinearMap.smul_apply,
    MorseOrientation.signedMorseAugmentation_single, smul_eq_mul, smul_eq_mul, zsmul_eq_mul]
  ring

end IsAdaptedPseudoGradient

end TauCeti

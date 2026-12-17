/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Witten
public import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Path
public import TauCeti.Geometry.Manifold.Morse.Boundary.Circle
import TauCeti.Geometry.Manifold.DeRham.Integration.Bijective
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
(`TauCeti.MorseOrientation.circleCosTwoWittenIntegralZero`,
`TauCeti.IsAdaptedPseudoGradient.circleCosTwoWittenIntegralOne`)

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
  value is the integral of `e^{t f} α` over the circle, as the two unstable arcs tile it; a top
  form on the circle is exact exactly when its integral vanishes
  (`TauCeti.mem_exactForms_iff_integralTopForm_eq_zero`).
* **Degree zero.** The integral of a function `g` with `d_t g = 0` is a cocycle
  (`circleCosTwoWittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero`); it vanishes only for
  `g = 0` (`eq_zero_of_wittenExtDerivₗ_eq_zero_of_circleCosTwoWittenIntegralZero_eq_zero`); and
  every cocycle is the integral of such a `g`
  (`exists_wittenExtDerivₗ_eq_zero_and_circleCosTwoWittenIntegralZero_eq`). The kernel of `d_t` on
  functions is spanned by `e^{-t f}` (`TauCeti.wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul`),
  which `I_t` sends to the cochain `q ↦ η_q`.

So in both degrees, and for every `t`, `I_t` induces a bijection from the cohomology of the Witten
complex, which is de Rham cohomology (`TauCeti.wittenCohomologyIso`), onto real Morse cohomology.
The comparison theorems are in the namespace `TauCeti.IsAdaptedPseudoGradient`.

## Main definitions

* `TauCeti.circleCosTwoSmooth`: `θ ↦ δ cos (2 (θ - r))` as a smooth function on the circle.
* `TauCeti.MorseOrientation.circleCosTwoWittenIntegralZero`: the integration map on functions.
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

/-- The function `θ ↦ δ cos (2 (θ - r))` on the circle `ℝ ⧸ 2πℤ`, bundled as a smooth function. -/
def circleCosTwoSmooth (δ r : ℝ) : C^∞⟮𝓘(ℝ), AddCircle (2 * π); ℝ⟯ :=
  ⟨circleCosTwo δ r, contMDiff_circleCosTwo δ r⟩

/-- The bundled smooth function `TauCeti.circleCosTwoSmooth δ r` is `θ ↦ δ cos (2 (θ - r))`. -/
@[simp]
theorem coe_circleCosTwoSmooth (δ r : ℝ) : ⇑(circleCosTwoSmooth δ r) = circleCosTwo δ r :=
  (rfl)

variable {δ r : ℝ} {X : (x : AddCircle (2 * π)) → TangentSpace 𝓘(ℝ) x}

namespace MorseOrientation

variable (𝔬 : MorseOrientation (circleCosTwo δ r) X)

/-- **The Witten integration map in degree zero.** For orientation data of the unstable manifolds of
`f = δ cos (2 (θ - r))` and `t : ℝ`, the linear map sending a function `g` on the circle to the
integral Morse cochain of index `0` whose value at a critical point `q` of index `0` is the
integral `η_q e^{t f(q)} g(q)` of `e^{t f} g` over the point `W^u(q) = {q}`, oriented by the
augmentation sign `η_q` (`TauCeti.MorseOrientation.circleCosTwoWittenIntegralZero_single`). -/
def circleCosTwoWittenIntegralZero (t : ℝ) :
    SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0 →ₗ[ℝ]
      (({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0} →₀ ℤ) →ₗ[ℤ] ℝ) where
  toFun g := Finsupp.llift ℝ ℤ ℝ _ fun q ↦
    𝔬.augmentationSign q.val * (expSMulEquiv 0 (circleCosTwoSmooth δ r) t g).val q.val.val 0
  map_add' g h := by
    rw [← map_add]
    congr 1
    funext q
    simp [mul_add]
  map_smul' c g := by
    rw [← map_smul]
    congr 1
    funext q
    simp [mul_left_comm]

/-- The Witten integration map in degree zero at a minimum `q`: the value of `e^{t f} g` at `q`,
weighted by the augmentation sign of `q`. -/
theorem circleCosTwoWittenIntegralZero_single (t : ℝ) (g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0)
    (q : {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
        manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0}) (n : ℤ) :
    𝔬.circleCosTwoWittenIntegralZero t g (Finsupp.single q n) =
      n * (𝔬.augmentationSign q.val *
        (Real.exp (t * circleCosTwo δ r q.val.val) * g.val q.val.val 0)) := by
  simp [circleCosTwoWittenIntegralZero, Finsupp.llift_apply, zsmul_eq_mul]

end MorseOrientation

/-- A real lift of a point of the circle. -/
private def circleLift (x : AddCircle (2 * π)) : ℝ := AddCircle.equivIco (2 * π) 0 x

private theorem coe_circleLift (x : AddCircle (2 * π)) : (circleLift x : AddCircle (2 * π)) = x :=
  (AddCircle.equivIco (2 * π) 0).symm_apply_apply x

/-- Smooth `1`-forms on the circle are interval integrable along the quotient map. -/
private theorem SmoothForm.intervalIntegrable_coe_addCircle
    (φ : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) (a b : ℝ) :
    IntervalIntegrable (fun s ↦ φ.val (s : AddCircle (2 * π)) fun _ ↦
      Manifold.curveVelocity 𝓘(ℝ) ((↑) : ℝ → AddCircle (2 * π)) s) MeasureTheory.volume a b :=
  φ.isSmoothForm.of_le zero_le |>.intervalIntegrable_apply_curveVelocity
    (AddCircle.contMDiff_coe (2 * π) 1) a b

/-- The line integral of `1`-forms along the quotient map `ℝ → ℝ ⧸ 2πℤ` over `a..b`, as a linear
map. -/
private def arcIntegralₗ (a b : ℝ) : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1 →ₗ[ℝ] ℝ where
  toFun φ := pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) a b
  map_add' φ ψ := pathIntegral_add (φ.intervalIntegrable_coe_addCircle a b)
    (ψ.intervalIntegrable_coe_addCircle a b)
  map_smul' c φ := pathIntegral_smul c φ.val _ a b

private theorem arcIntegralₗ_apply (a b : ℝ) (φ : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) :
    arcIntegralₗ a b φ = pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) a b :=
  (rfl)

/-- The line integral of a `1`-form over an arc `[y - π / 2, y + π / 2]` of the circle depends
only on the class of `y`. -/
private theorem pathIntegral_coe_sub_pi_div_two_eq (φ : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1)
    {y y' : ℝ} (h : (y : AddCircle (2 * π)) = y') :
    pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) (y - π / 2) (y + π / 2) =
      pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) (y' - π / 2) (y' + π / 2) := by
  have hper : Function.Periodic (fun s : ℝ ↦ φ.val (s : AddCircle (2 * π)) fun _ ↦
      Manifold.curveVelocity 𝓘(ℝ) ((↑) : ℝ → AddCircle (2 * π)) s) (2 * π) :=
    Function.Periodic.apply_curveVelocity (fun s ↦ AddCircle.coe_add_period (2 * π) s) φ.val
  obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (p := 2 * π)).mp
    (show ((y' - y : ℝ) : AddCircle (2 * π)) = 0 by rw [AddCircle.coe_sub, h, sub_self])
  have hy' : y' = y + n • (2 * π) := by rw [hn]; ring
  simp only [pathIntegral_def]
  rw [hy', show y + n • (2 * π) - π / 2 = y - π / 2 + n • (2 * π) by ring,
    show y + n • (2 * π) + π / 2 = y + π / 2 + n • (2 * π) by ring,
    ← intervalIntegral.integral_comp_add_right]
  exact intervalIntegral.integral_congr fun s _ ↦ ((hper.zsmul n) s).symm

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
  rw [Finsupp.sum_single_index (by simp),
    pathIntegral_coe_sub_pi_div_two_eq _ ((coe_circleLift p.val.val).trans hy.symm)]

end IsAdaptedPseudoGradient

/-! ### The cochain identity -/

/-- The minimum `q_i` as a critical point of index `0`. -/
private abbrev minIdx (hδ : 0 < δ) (r : ℝ) (i : Fin 2) :
    {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0} :=
  ⟨circleCosTwoMinCrit δ r i, manifoldMorseIndex_circleCosTwoMinCrit hδ r i⟩

/-- The maximum `p_j` as a critical point of index `1`. -/
private abbrev maxIdx (hδ : 0 < δ) (r : ℝ) (j : Fin 2) :
    {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} :=
  ⟨circleCosTwoMaxCrit δ r j, manifoldMorseIndex_circleCosTwoMaxCrit hδ r j⟩

private theorem exists_eq_minIdx (hδ : 0 < δ)
    (q : {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0}) : ∃ i, q = minIdx hδ r i := by
  obtain ⟨i, hi⟩ :=
    exists_eq_circleCosTwoMin_of_manifoldMorseIndex_eq_zero hδ r q.val.property q.property
  exact ⟨i, Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMinCrit, hi]))⟩

private theorem exists_eq_maxIdx (hδ : 0 < δ)
    (p : {p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1}) : ∃ j, p = maxIdx hδ r j := by
  obtain ⟨j, hj⟩ :=
    exists_eq_circleCosTwoMax_of_manifoldMorseIndex_eq_one hδ r p.val.property p.property
  exact ⟨j, Subtype.ext (Subtype.ext (by rw [coe_circleCosTwoMaxCrit, hj]))⟩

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

/-- The graded integral Morse boundary of the maximum `p_j` is `-ε_j η_j q_j + ε_j η_{j+1} q_{j+1}`,
where `ε_j` is the fundamental sign of `p_j` and `η_i` the augmentation sign of `q_i`. -/
private theorem signedMorseBoundaryAt_single_maxIdx (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (j : Fin 2) :
    hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 (Finsupp.single (maxIdx hδ r j) 1) =
      Finsupp.single (minIdx hδ r j) (-(hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r j) * 𝔬.augmentationSign (circleCosTwoMinCrit δ r j))) +
        Finsupp.single (minIdx hδ r (j + 1)) (hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r j) * 𝔬.augmentationSign (circleCosTwoMinCrit δ r (j + 1))) := by
  ext q
  obtain ⟨i, rfl⟩ := exists_eq_minIdx hδ q
  rw [signedMorseBoundaryAt_single_apply, signedMorseBoundaryCoeff_circleCosTwo hδ hX 𝔬,
    add_apply, Finsupp.single_apply, Finsupp.single_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- **The cochain identity of the Witten integration map on the circle.** For `δ > 0`, every
adapted pseudo-gradient of `f = δ cos (2 (θ - r))` and all orientation data, the Witten integration
maps intertwine the Witten differential `d_t` with the Morse coboundary `δa = a ∘ ∂` up to sign:
`I_t (d_t g) = -(I_t g) ∘ ∂` for every function `g`. -/
theorem circleCosTwoWittenIntegralOne_wittenExtDerivₗ (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    (g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0) :
    hX.circleCosTwoWittenIntegralOne 𝔬 t (wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g) =
      -(𝔬.circleCosTwoWittenIntegralZero t g ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) := by
  refine Finsupp.lhom_ext fun p n ↦ ?_
  obtain ⟨j, rfl⟩ := exists_eq_maxIdx hδ p
  rw [← Finsupp.smul_single_one, map_zsmul, map_zsmul]
  congr 1
  rw [circleCosTwoWittenIntegralOne_single (y := r + j * π) _ _ _ _ _ _
      (by rw [← circleCosTwoMax_def, ← coe_circleCosTwoMaxCrit]),
    expSMulEquiv_wittenExtDerivₗ, mextDerivₗ_apply,
    pathIntegral_mextDeriv ((expSMulEquiv 0 (circleCosTwoSmooth δ r) t g).isSmoothForm.of_le
      (by simp)) (AddCircle.contMDiff_coe (2 * π) 1),
    coe_add_pi_div_two_eq_circleCosTwoMin, coe_sub_pi_div_two_eq_circleCosTwoMin,
    LinearMap.neg_apply, LinearMap.comp_apply, signedMorseBoundaryAt_single_maxIdx hδ hf, map_add,
    MorseOrientation.circleCosTwoWittenIntegralZero_single,
    MorseOrientation.circleCosTwoWittenIntegralZero_single, coe_circleCosTwoMinCrit,
    coe_circleCosTwoMinCrit]
  have hη (i : Fin 2) := 𝔬.augmentationSign_mul_self (R := ℝ)
    (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  simp only [coe_expSMulEquiv, coe_circleCosTwoSmooth, Int.cast_one, one_mul, Int.cast_neg,
    Int.cast_mul, _root_.smul_apply, smul_eq_mul]
  linear_combination -(hX.fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ r j) : ℝ) *
    ((Real.exp (t * circleCosTwo δ r (circleCosTwoMin r j)) * g.val (circleCosTwoMin r j) 0) *
      (hη j) -
    (Real.exp (t * circleCosTwo δ r (circleCosTwoMin r (j + 1))) *
      g.val (circleCosTwoMin r (j + 1)) 0) * (hη (j + 1)))

/-! ### Comparison in degree one -/

/-- The line integral of a `1`-form over a period of the quotient map is its integral over the
circle. -/
private theorem pathIntegral_coe_add_two_pi_eq_integralTopForm
    (φ : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) (a : ℝ) :
    pathIntegral φ.val ((↑) : ℝ → AddCircle (2 * π)) a (a + 2 * π) =
      integralTopForm (AddCircle.orientation (2 * π)) φ.val := by
  rw [AddCircle.integralTopForm_eq_setIntegral (2 * π) (φ.isSmoothForm.integrableTopForm
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
      (Module.Basis.singleton (Fin 1) ℝ)) a, pathIntegral_def,
    intervalIntegral.integral_of_le (by linarith [Real.two_pi_pos]),
    ← MeasureTheory.integral_Ico_eq_integral_Ioc]
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ico fun s _ ↦ ?_
  simp only [Manifold.curveVelocity_apply, AddCircle.mfderiv_coe]
  -- The velocity of the quotient map is the real number `1`.
  rfl

/-- **Witten-exact `1`-forms on the circle.** A `1`-form `α` is `d_t g` for some `g` exactly when
`e^{t f} α` has integral zero over the circle. -/
private theorem exists_wittenExtDerivₗ_eq_iff_integralTopForm_eq_zero (t : ℝ)
    (α : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) :
    (∃ g, wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = α) ↔
      integralTopForm (AddCircle.orientation (2 * π))
        (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).val = 0 := by
  rw [← mem_exactForms_iff_integralTopForm_eq_zero, exactForms_succ]
  constructor
  · rintro ⟨g, rfl⟩
    exact ⟨_, (expSMulEquiv_wittenExtDerivₗ _ t g).symm⟩
  · rintro ⟨h, hh⟩
    refine ⟨expSMulEquiv 0 (circleCosTwoSmooth δ r) (-t) h, ?_⟩
    apply (expSMulEquiv 1 (circleCosTwoSmooth δ r) t).injective
    rw [expSMulEquiv_wittenExtDerivₗ, ← expSMulEquiv_symm, LinearEquiv.apply_symm_apply, hh]

/-- The signed sum `ε₀ I_t α (p₀) + ε₁ I_t α (p₁)` of the Witten integration map over the two
maxima is the integral of `e^{t f} α` over the circle: the two unstable arcs tile the circle. -/
private theorem sum_fundamentalSign_mul_circleCosTwoWittenIntegralOne (hδ : 0 < δ) (t : ℝ)
    (α : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) :
    ∑ j : Fin 2, (hX.fundamentalSign 𝔬
        ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
        (circleCosTwoMaxCrit δ r j) : ℝ) *
        hX.circleCosTwoWittenIntegralOne 𝔬 t α (Finsupp.single (maxIdx hδ r j) 1) =
      integralTopForm (AddCircle.orientation (2 * π))
        (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).val := by
  have hε (j : Fin 2) := hX.fundamentalSign_mul_self (R := ℝ) (𝔬 := 𝔬)
    (oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
    (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hint := (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).intervalIntegrable_coe_addCircle
  simp only [Fin.sum_univ_two]
  rw [circleCosTwoWittenIntegralOne_single (y := r + ((0 : Fin 2) : ℕ) * π) _ _ _ _ _ _
      (by rw [← circleCosTwoMax_def, ← coe_circleCosTwoMaxCrit]),
    circleCosTwoWittenIntegralOne_single (y := r + ((1 : Fin 2) : ℕ) * π) _ _ _ _ _ _
      (by rw [← circleCosTwoMax_def, ← coe_circleCosTwoMaxCrit]),
    ← pathIntegral_coe_add_two_pi_eq_integralTopForm _ (r - π / 2),
    ← pathIntegral_add_adjacent (hint (r - π / 2) (r + π / 2)) (hint _ _)]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, zero_mul, add_zero, one_mul,
    Int.cast_one]
  rw [show r + π - π / 2 = r + π / 2 by ring, show r + π + π / 2 = r - π / 2 + 2 * π by ring]
  linear_combination
    pathIntegral (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).val ((↑) : ℝ → AddCircle (2 * π))
      (r - π / 2) (r + π / 2) * hε 0 +
    pathIntegral (expSMulEquiv 1 (circleCosTwoSmooth δ r) t α).val ((↑) : ℝ → AddCircle (2 * π))
      (r + π / 2) (r - π / 2 + 2 * π) * hε 1

/-- An additive map on free abelian chains is determined on multiples of a generator by its value
on the generator. -/
private theorem apply_single_eq_mul {ι : Type*} (a : (ι →₀ ℤ) →ₗ[ℤ] ℝ) (i : ι) (n : ℤ) :
    a (Finsupp.single i n) = n * a (Finsupp.single i 1) := by
  rw [← Finsupp.smul_single_one, map_zsmul, zsmul_eq_mul]

/-- The value of a coboundary `a ∘ ∂` at the maximum `p_j`. -/
private theorem comp_signedMorseBoundaryAt_single_maxIdx (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (a : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0} →₀ ℤ) →ₗ[ℤ] ℝ) (j : Fin 2) :
    (a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) (Finsupp.single (maxIdx hδ r j) 1) =
      (hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r j) : ℝ) *
        ((𝔬.augmentationSign (circleCosTwoMinCrit δ r (j + 1)) : ℝ) *
            a (Finsupp.single (minIdx hδ r (j + 1)) 1) -
          (𝔬.augmentationSign (circleCosTwoMinCrit δ r j) : ℝ) *
            a (Finsupp.single (minIdx hδ r j) 1)) := by
  rw [LinearMap.comp_apply, signedMorseBoundaryAt_single_maxIdx hδ hf, map_add,
    apply_single_eq_mul a (minIdx hδ r j), apply_single_eq_mul a (minIdx hδ r (j + 1))]
  push_cast
  ring

/-- **Coboundaries of degree one on the circle.** A cochain `b` of degree one is a Morse coboundary
`a ∘ ∂` exactly when `ε₀ b(p₀) + ε₁ b(p₁) = 0`, its value on the fundamental cycle. -/
private theorem exists_eq_comp_iff_sum_eq_zero (hδ : 0 < δ) (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r))
    (b : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] ℝ) :
    (∃ a, b = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0) ↔
      ∑ j : Fin 2, (hX.fundamentalSign 𝔬
        ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
        (circleCosTwoMaxCrit δ r j) : ℝ) * b (Finsupp.single (maxIdx hδ r j) 1) = 0 := by
  have hε (j : Fin 2) := hX.fundamentalSign_mul_self (R := ℝ) (𝔬 := 𝔬)
    (oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
    (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r j)
  have hη (i : Fin 2) := 𝔬.augmentationSign_mul_self (R := ℝ)
    (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  rw [Fin.sum_univ_two]
  constructor
  · rintro ⟨a, rfl⟩
    rw [comp_signedMorseBoundaryAt_single_maxIdx hδ hf,
      comp_signedMorseBoundaryAt_single_maxIdx hδ hf]
    simp only [Fin.isValue, zero_add, show (1 : Fin 2) + 1 = 0 from rfl]
    linear_combination ((𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) : ℝ) *
        a (Finsupp.single (minIdx hδ r 1) 1) -
      (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : ℝ) *
        a (Finsupp.single (minIdx hδ r 0) 1)) * (hε 0 - hε 1)
  · intro hb
    set e₀ := (hX.fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ r 0) : ℝ)
    set e₁ := (hX.fundamentalSign 𝔬
      ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
      (circleCosTwoMaxCrit δ r 1) : ℝ)
    set h₁ := (𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) : ℝ)
    set b₀ := b (Finsupp.single (maxIdx hδ r 0) 1)
    set b₁ := b (Finsupp.single (maxIdx hδ r 1) 1)
    -- The cochain `a` vanishes at `q₀` and takes the value `η₁ ε₀ b(p₀)` at `q₁`.
    refine ⟨Finsupp.llift ℝ ℤ ℝ _ (Pi.single (minIdx hδ r 1) (h₁ * e₀ * b₀)),
      Finsupp.lhom_ext fun p n ↦ ?_⟩
    obtain ⟨j, rfl⟩ := exists_eq_maxIdx hδ p
    have hne : minIdx hδ r 0 ≠ minIdx hδ r 1 := fun h ↦ by
      simpa using (circleCosTwoMinCrit_inj δ r).1 (congrArg Subtype.val h)
    rw [apply_single_eq_mul b, apply_single_eq_mul (_ ∘ₗ _),
      comp_signedMorseBoundaryAt_single_maxIdx hδ hf]
    simp only [Finsupp.llift_apply, Finsupp.lift_apply, Finsupp.sum_single_index, zero_smul,
      one_smul]
    fin_cases j
    · simp only [Fin.zero_eta, Fin.isValue, zero_add, Pi.single_eq_same, Pi.single_eq_of_ne hne,
        mul_zero, sub_zero]
      linear_combination -(n : ℝ) * b₀ * hε 0 - (n : ℝ) * b₀ * e₀ * e₀ * hη 1
    · simp only [Fin.mk_one, Fin.isValue, show (1 : Fin 2) + 1 = 0 from rfl, Pi.single_eq_same,
        Pi.single_eq_of_ne hne, mul_zero, zero_sub]
      linear_combination (n : ℝ) * e₁ * hb - (n : ℝ) * b₁ * hε 1 + (n : ℝ) * e₁ * e₀ * b₀ * hη 1

/-- **Comparison in degree one: exactness.** For `δ > 0`, every adapted pseudo-gradient of
`f = δ cos (2 (θ - r))` and all orientation data, a `1`-form `α` on the circle is exact for the
Witten differential, `α = d_t g`, exactly when its Witten integral `I_t α` is a Morse coboundary
`a ∘ ∂`. -/
theorem exists_wittenExtDerivₗ_eq_iff_exists_circleCosTwoWittenIntegralOne_eq_comp (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    (α : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 1) :
    (∃ g, wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = α) ↔
      ∃ a, hX.circleCosTwoWittenIntegralOne 𝔬 t α = a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 := by
  rw [exists_wittenExtDerivₗ_eq_iff_integralTopForm_eq_zero, exists_eq_comp_iff_sum_eq_zero hδ hf,
    sum_fundamentalSign_mul_circleCosTwoWittenIntegralOne hδ]

/-- **Comparison in degree one: surjectivity.** For `δ > 0`, every adapted pseudo-gradient of
`f = δ cos (2 (θ - r))` and all orientation data, every Morse cochain `b` of degree one differs from
the Witten integral `I_t α` of some `1`-form `α` by a coboundary `a ∘ ∂`. -/
theorem exists_eq_circleCosTwoWittenIntegralOne_add_comp (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    (b : ({p : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) p = 1} →₀ ℤ) →ₗ[ℤ] ℝ) :
    ∃ α a, b = hX.circleCosTwoWittenIntegralOne 𝔬 t α + a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 := by
  set c := ∑ j : Fin 2, (hX.fundamentalSign 𝔬
    ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
    (circleCosTwoMaxCrit δ r j) : ℝ) * b (Finsupp.single (maxIdx hδ r j) 1)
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

/-- The Witten integration map in degree zero sends the generator `e^{-t f}` of the kernel of `d_t`
to the cochain `q ↦ η_q`, the augmentation signs at the minima. -/
private theorem circleCosTwoWittenIntegralZero_expSMulEquiv_neg (t : ℝ)
    (q : {q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0}) (n : ℤ) :
    𝔬.circleCosTwoWittenIntegralZero t (expSMulEquiv 0 (circleCosTwoSmooth δ r) (-t)
      (SmoothForm.ofFunction (ContMDiffMap.const 1))) (Finsupp.single q n) =
      n * 𝔬.augmentationSign q.val := by
  rw [MorseOrientation.circleCosTwoWittenIntegralZero_single]
  simp only [coe_expSMulEquiv, _root_.smul_apply, SmoothForm.coe_ofFunction,
    RoughForm.ofFunction_apply, ContMDiffMap.const_apply, smul_eq_mul, mul_one,
    coe_circleCosTwoSmooth, ← Real.exp_add, neg_mul, add_neg_cancel, Real.exp_zero]

/-- **Comparison in degree zero: cocycles.** The Witten integral of a function `g` with `d_t g = 0`
is a Morse cocycle. -/
theorem circleCosTwoWittenIntegralZero_comp_signedMorseBoundaryAt_eq_zero (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    {g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0}
    (hg : wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0) :
    𝔬.circleCosTwoWittenIntegralZero t g ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0 := by
  rw [← neg_eq_zero, ← circleCosTwoWittenIntegralOne_wittenExtDerivₗ hδ hf, hg, map_zero]

/-- **Comparison in degree zero: injectivity.** A function `g` with `d_t g = 0` whose Witten
integral vanishes is zero. -/
theorem eq_zero_of_wittenExtDerivₗ_eq_zero_of_circleCosTwoWittenIntegralZero_eq_zero (hδ : 0 < δ)
    (t : ℝ) {g : SmoothForm 𝓘(ℝ) (AddCircle (2 * π)) ℝ 0}
    (hg : wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0)
    (hI : 𝔬.circleCosTwoWittenIntegralZero t g = 0) : g = 0 := by
  obtain ⟨c, rfl⟩ := (wittenExtDerivₗ_apply_eq_zero_iff_exists_eq_smul g).1 hg
  have h := LinearMap.congr_fun hI (Finsupp.single (minIdx hδ r 0) 1)
  rw [map_smul, LinearMap.smul_apply, circleCosTwoWittenIntegralZero_expSMulEquiv_neg,
    LinearMap.zero_apply, Int.cast_one, one_mul, smul_eq_mul, mul_eq_zero] at h
  have hη := 𝔬.augmentationSign_mul_self (R := ℝ) (manifoldMorseIndex_circleCosTwoMinCrit hδ r 0)
  rcases h with rfl | h
  · rw [zero_smul]
  · rw [h, zero_mul] at hη
    exact absurd hη zero_ne_one

/-- **Comparison in degree zero: surjectivity.** Every Morse cocycle `a` of degree zero is the
Witten integral of a function `g` with `d_t g = 0`, a constant multiple of `e^{-t f}`. -/
theorem exists_wittenExtDerivₗ_eq_zero_and_circleCosTwoWittenIntegralZero_eq (hδ : 0 < δ)
    (hf : IsMorse 𝓘(ℝ) (circleCosTwo δ r)) (t : ℝ)
    {a : ({q : criticalPoints 𝓘(ℝ) (circleCosTwo δ r) //
      manifoldMorseIndex 𝓘(ℝ) (circleCosTwo δ r) q = 0} →₀ ℤ) →ₗ[ℤ] ℝ}
    (ha : a ∘ₗ hX.signedMorseBoundaryAt 𝔬 hf ℤ 0 = 0) :
    ∃ g, wittenExtDerivₗ (circleCosTwoSmooth δ r) t 0 g = 0 ∧
      𝔬.circleCosTwoWittenIntegralZero t g = a := by
  have hε := hX.fundamentalSign_mul_self (R := ℝ) (𝔬 := 𝔬)
    (oM := (AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
    (manifoldMorseIndex_circleCosTwoMaxCrit_eq_finrank hδ r 0)
  have hη (i : Fin 2) := 𝔬.augmentationSign_mul_self (R := ℝ)
    (manifoldMorseIndex_circleCosTwoMinCrit hδ r i)
  -- At the maximum `p₀`, `a ∘ ∂ = 0` says `η₁ a(q₁) = η₀ a(q₀)`.
  have h0 := LinearMap.congr_fun ha (Finsupp.single (maxIdx hδ r 0) 1)
  rw [comp_signedMorseBoundaryAt_single_maxIdx hδ hf, LinearMap.zero_apply] at h0
  simp only [Fin.isValue, zero_add] at h0
  set c := (𝔬.augmentationSign (circleCosTwoMinCrit δ r 0) : ℝ) *
    a (Finsupp.single (minIdx hδ r 0) 1)
  refine ⟨c • expSMulEquiv 0 (circleCosTwoSmooth δ r) (-t)
    (SmoothForm.ofFunction (ContMDiffMap.const 1)), by
      rw [map_smul, wittenExtDerivₗ_expSMulEquiv_neg_ofFunction_one, smul_zero],
    Finsupp.lhom_ext fun q n ↦ ?_⟩
  obtain ⟨i, rfl⟩ := exists_eq_minIdx hδ q
  rw [map_smul, LinearMap.smul_apply, circleCosTwoWittenIntegralZero_expSMulEquiv_neg,
    apply_single_eq_mul a, smul_eq_mul]
  fin_cases i
  · simp only [Fin.zero_eta]
    linear_combination (n : ℝ) * a (Finsupp.single (minIdx hδ r 0) 1) * hη 0
  · simp only [Fin.mk_one]
    linear_combination -(n : ℝ) * (𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) : ℝ) *
        (hX.fundamentalSign 𝔬
          ((AddCircle.orientation (2 * π)).reindex (finCongr (finrank_self ℝ).symm))
          (circleCosTwoMaxCrit δ r 0) : ℝ) * h0 +
      (n : ℝ) * (𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) : ℝ) *
        ((𝔬.augmentationSign (circleCosTwoMinCrit δ r 1) : ℝ) *
          a (Finsupp.single (minIdx hδ r 1) 1) - c) * hε +
      (n : ℝ) * a (Finsupp.single (minIdx hδ r 1) 1) * hη 1

end IsAdaptedPseudoGradient

end TauCeti

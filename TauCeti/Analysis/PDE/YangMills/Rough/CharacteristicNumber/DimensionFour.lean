/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.Rough.CharacteristicNumber.Basic
public import TauCeti.Analysis.PDE.YangMills.Rough.Energy
public import TauCeti.Analysis.PDE.YangMills.SelfDuality
import TauCeti.Analysis.Calculus.IteratedFDeriv.Basic

/-!
# The characteristic number of the inner product in dimension four

Let `S` be a compact matrix structure group with its `Ad(G)`-invariant inner product `⟨·,·⟩` on the
Lie algebra. In dimension four the bilinear form `f = -⟨·,·⟩`
(`TauCeti.CompactMatrixStructureGroup.negInner`) gives the characteristic number

`χ(A) = -∫_Ω ⟨F ∧ F⟩ = -∫_Ω 2 (⟨F₀₁, F₂₃⟩ - ⟨F₀₂, F₁₃⟩ + ⟨F₀₃, F₁₂⟩)`

in an orthonormal basis indexed by `Fin 4`. Its density is minus the wedge density
`LinearMap.BilinForm.wedgeDensity` of the curvature. So the pointwise Bogomol'nyi inequality gives
the **topological lower bound of the energy** `|χ(A)| ≤ ∫_Ω |F|²`, and `χ(A)` is an absolutely
convergent integral for every finite-energy connection.

## Main definitions

* `TauCeti.CompactMatrixStructureGroup.negInner`: the form `f(X, Y) = -⟨X, Y⟩`.

## Main results

* `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn.characteristicNumber_negInner_eq`: the formula
  for `χ(A)` in an orthonormal frame.
* the theorem `characteristicNumber_negInner_eq_wedgeDensity` in the namespace
  `TauCeti.CompactMatrixStructureGroup.HasCurvatureOn`: the comparison with
  `LinearMap.BilinForm.wedgeDensity`.
* `TauCeti.CompactMatrixStructureGroup.ofReal_abs_characteristicNumber_negInner_le_energy`: the
  bound `|χ(A)| ≤ ∫_Ω |F|²`.

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Section 1.
* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 6.
-/

public section

noncomputable section

open MeasureTheory Module Set TopologicalSpace exteriorPower
open scoped ENNReal

namespace TauCeti

namespace CompactMatrixStructureGroup

variable {n E : Type*} [Fintype n] [DecidableEq n] (S : CompactMatrixStructureGroup n)
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The bilinear form `f(X, Y) = -⟨X, Y⟩` on the Lie algebra of a structure group, whose
characteristic number in dimension four is `χ(A) = -∫ ⟨F ∧ F⟩`. -/
def negInner : S.NormedLieAlgebra [×2]→L[ℝ] ℝ :=
  -(continuousMultilinearCurryFin2 ℝ S.NormedLieAlgebra ℝ).symm (innerSL ℝ)

@[simp]
theorem negInner_apply (X : Fin 2 → S.NormedLieAlgebra) :
    S.negInner X = -inner ℝ (X 0) (X 1) := by
  simp only [negInner, _root_.neg_apply, continuousMultilinearCurryFin2_symm_apply]
  exact congrArg _ (innerSL_apply_apply ℝ (X 0) (X 1))

/-- The form `-⟨·,·⟩` is `Ad(G)`-invariant. -/
theorem negInner_Ad (g : S.group) (X : Fin 2 → S.NormedLieAlgebra) :
    S.negInner (fun i ↦ S.Ad g (X i)) = S.negInner X := by
  simp only [negInner_apply, LinearIsometryEquiv.inner_map_map]

/-- **The density of `χ` in an orthonormal frame**: for a skew bilinear map `T`, the four-form
`-⟨T ∧ T⟩` takes on `(a, b, c, d)` the value
`-2 (⟨T(a, b), T(c, d)⟩ - ⟨T(a, c), T(b, d)⟩ + ⟨T(a, d), T(b, c)⟩)`. -/
theorem bilinearWedgePow_negInner_apply {T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (hT : ∀ v w, T w v = -T v w) (v : Fin 4 → E) :
    S.negInner.bilinearWedgePow T v = -(2 * (inner ℝ (T (v 0) (v 1)) (T (v 2) (v 3)) -
      inner ℝ (T (v 0) (v 2)) (T (v 1) (v 3)) + inner ℝ (T (v 0) (v 3)) (T (v 1) (v 2)))) := by
  have hv : ![v 0, v 1, v 2, v 3] = v := FinVec.etaExpand_eq v
  have h := S.negInner.bilinearWedgePow_two_apply
    (fun x y ↦ by simp only [negInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      real_inner_comm]) hT (v 0) (v 1) (v 2) (v 3)
  rw [hv] at h
  refine h.trans ?_
  simp only [negInner_apply, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  ring

variable {S}

/-- The density of `χ` is minus the wedge density `⋆⟨F ∧ F⟩` of the curvature, read as a linear map
on bivectors. -/
theorem bilinearWedgePow_negInner_eq_neg_wedgeDensity
    {T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} {T' : ⋀[ℝ]^2 E →ₗ[ℝ] S.NormedLieAlgebra}
    (hT : ∀ v w, T' (ιMulti ℝ 2 ![v, w]) = T v w) (e : OrthonormalBasis (Fin 4) ℝ E) :
    S.negInner.bilinearWedgePow T e =
      -LinearMap.BilinForm.wedgeDensity (innerₗ S.NormedLieAlgebra) e T' := by
  have hs (v w : E) : T w v = -T v w := by
    have h : ![w, v] = ![v, w] ∘ Equiv.swap 0 1 := by
      ext i
      fin_cases i <;> rfl
    rw [← hT, ← hT, h, AlternatingMap.map_swap _ _ (by decide), map_neg]
  rw [S.bilinearWedgePow_negInner_apply hs, LinearMap.BilinForm.wedgeDensity_def]
  simp only [hT, innerₗ_apply_apply]

variable [FiniteDimensional ℝ E]

/-- **The pointwise Bogomol'nyi inequality for the density of `χ`**: in an orthonormal frame,
`|⟨T ∧ T⟩| ≤ |T|²`, where `|T|² = ½ ∑_{i,j} |T(eᵢ, eⱼ)|²`. -/
theorem abs_bilinearWedgePow_negInner_le {T : E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}
    (hT : ∀ v w, T w v = -T v w) (e : OrthonormalBasis (Fin 4) ℝ E) :
    |S.negInner.bilinearWedgePow T e| ≤ 2⁻¹ * T.bilinearHilbertSchmidtEnergy := by
  let φ : E [⋀^Fin 2]→L[ℝ] S.NormedLieAlgebra :=
    (2⁻¹ : ℝ) • ContinuousAlternatingMap.alternatizeBilinCLM ℝ E S.NormedLieAlgebra T
  let T' : ⋀[ℝ]^2 E →ₗ[ℝ] S.NormedLieAlgebra := alternatingMapLinearEquiv φ.toAlternatingMap
  have hT' (v w : E) : T' (ιMulti ℝ 2 ![v, w]) = T v w := by
    rw [alternatingMapLinearEquiv_apply_ιMulti]
    change φ ![v, w] = _
    simp only [φ, _root_.smul_apply, ContinuousAlternatingMap.alternatizeBilinCLM_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hT v w]
    module
  have : Fact (finrank ℝ E = 4) := ⟨by simp [finrank_eq_card_basis e.toBasis]⟩
  rw [bilinearWedgePow_negInner_eq_neg_wedgeDensity hT', abs_neg,
    ContinuousLinearMap.bilinearHilbertSchmidtEnergy_eq_two_mul_vectorFormInner hT',
    inv_mul_cancel_left₀ two_ne_zero]
  exact Orientation.abs_wedgeDensity_le (o := e.toBasis.orientation) rfl
    ⟨fun X Y ↦ real_inner_comm Y X⟩ ⟨fun _ ↦ real_inner_self_nonneg⟩ T'

variable [MeasurableSpace E] [BorelSpace E] {μ : Measure E} {Ω : Opens E}
  {e : OrthonormalBasis (Fin 4) ℝ E} {A : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

omit [FiniteDimensional ℝ E] in
/-- **The characteristic number `χ(A) = -∫ ⟨F ∧ F⟩` in dimension four**, in an orthonormal frame. -/
theorem HasCurvatureOn.characteristicNumber_negInner_eq (h : S.HasCurvatureOn Ω A F μ) :
    S.characteristicNumber (k := 2) Ω e S.negInner A μ =
      -∫ x in Ω, 2 * (inner ℝ (F x (e 0) (e 1)) (F x (e 2) (e 3)) -
        inner ℝ (F x (e 0) (e 2)) (F x (e 1) (e 3)) +
        inner ℝ (F x (e 0) (e 3)) (F x (e 1) (e 2))) ∂μ := by
  rw [h.characteristicNumber_eq, ← integral_neg]
  exact integral_congr_ae (h.ae_apply_swap.mono fun x hx =>
    S.bilinearWedgePow_negInner_apply hx e)

omit [FiniteDimensional ℝ E] in
/-- **The characteristic number in dimension four through the wedge density**: if `F'` is the
curvature read as a linear map on bivectors, then `χ(A) = -∫ ⋆⟨F' ∧ F'⟩`. -/
theorem HasCurvatureOn.characteristicNumber_negInner_eq_wedgeDensity
    (h : S.HasCurvatureOn Ω A F μ) {F' : E → ⋀[ℝ]^2 E →ₗ[ℝ] S.NormedLieAlgebra}
    (hF' : ∀ᵐ x ∂μ.restrict Ω, ∀ v w, F' x (ιMulti ℝ 2 ![v, w]) = F x v w) :
    S.characteristicNumber (k := 2) Ω e S.negInner A μ =
      -∫ x in Ω, LinearMap.BilinForm.wedgeDensity (innerₗ S.NormedLieAlgebra) e (F' x) ∂μ := by
  rw [h.characteristicNumber_eq, ← integral_neg]
  exact integral_congr_ae (hF'.mono fun x hx =>
    bilinearWedgePow_negInner_eq_neg_wedgeDensity hx e)

/-- **The energy bounds the characteristic number**: `|χ(A)| ≤ ∫_Ω |F|²` in dimension four. The
right-hand side is `∞` if `A` has no curvature or its curvature is not square integrable. -/
theorem ofReal_abs_characteristicNumber_negInner_le_energy :
    ENNReal.ofReal |S.characteristicNumber (k := 2) Ω e S.negInner A μ| ≤ S.energy Ω A μ := by
  by_cases hF : ∃ F, S.HasCurvatureOn Ω A F μ
  · obtain ⟨F, hF⟩ := hF
    rw [hF.characteristicNumber_eq, hF.energy_eq, ← Real.eNorm_eq_ofReal_abs]
    refine (eNorm_integral_le_lintegral_eNorm _).trans
      (lintegral_mono_ae (hF.ae_apply_swap.mono fun x hx => ?_))
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal (abs_bilinearWedgePow_negInner_le hx e)
  · simp [energy_eq_top hF]

/-- For a potential of finite energy in dimension four the integral defining `χ(A)` converges
absolutely. -/
theorem IsFiniteEnergyPotential.integrableOn_bilinearWedgePow_negInner
    (hA : S.IsFiniteEnergyPotential Ω A μ) (h : S.HasCurvatureOn Ω A F μ) :
    IntegrableOn (fun x => S.negInner.bilinearWedgePow (F x) e) Ω μ :=
  h.integrableOn_bilinearWedgePow (by exact_mod_cast h.energy_lt_top_iff.1 hA.energy_lt_top)
    two_ne_zero e S.negInner

/-- **The topological lower bound of the energy**: a finite-energy connection in dimension four has
`|χ(A)| ≤ ∫_Ω |F|²`. -/
theorem IsFiniteEnergyPotential.abs_characteristicNumber_negInner_le
    (hA : S.IsFiniteEnergyPotential Ω A μ) :
    |S.characteristicNumber (k := 2) Ω e S.negInner A μ| ≤ (S.energy Ω A μ).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hA.energy_lt_top.ne).1
    ofReal_abs_characteristicNumber_negInner_le_energy

omit [FiniteDimensional ℝ E] in
/-- **Gauge invariance of `χ` in dimension four**: gauge transformations of class `W^{2,2}_loc` do
not change the characteristic number `χ` of a rough potential. -/
theorem IsGaugeTransformOn.characteristicNumber_negInner_eq [μ.IsAddHaarMeasure]
    {O : E → Matrix n n ℂ} {A' : E → E →L[ℝ] S.NormedLieAlgebra}
    (h : S.IsGaugeTransformOn Ω O A A' μ) (hO : S.group.MemWkpLoc 2 2 Ω O μ)
    (hA : S.IsRoughPotential Ω A μ) :
    S.characteristicNumber (k := 2) Ω e S.negInner A' μ =
      S.characteristicNumber (k := 2) Ω e S.negInner A μ := by
  have hE : finrank ℝ E = 4 := by simp [finrank_eq_card_basis e.toBasis]
  have h2 : ((finrank ℝ E : ℕ) / 2 : ℝ≥0∞) = 2 := by
    rw [hE, eq_comm, ENNReal.eq_div_iff two_ne_zero ENNReal.ofNat_ne_top]
    norm_num
  exact h.characteristicNumber_eq (by rwa [h2]) (by omega) hA S.negInner_Ad

end CompactMatrixStructureGroup

end TauCeti

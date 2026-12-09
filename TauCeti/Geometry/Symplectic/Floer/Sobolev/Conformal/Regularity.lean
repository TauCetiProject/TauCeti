/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Conformal.ZeroSet
import TauCeti.Analysis.Complex.CauchyRiemann.Weak.Bootstrap.RealCoordinates
import TauCeti.Analysis.Sobolev.Conformal.WeakDeriv

/-!
# Weak solutions of the Floer equation for a conformal metric are classical

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` open with a conformal
weight `ρ` of bounded geometry, and `(J, K_s, K_t)` Floer data on `U`, with Floer operator
`F(u) = ∂s u - X_{K_s}(u) + J(u) (∂t u - X_{K_t}(u))`. For the pair of pants `ℂ ∖ {0, 1}` and for
the plane, with their cylindrical weights, the solutions of `F(u) = 0` are the pairs of pants of the
pair-of-pants product and the PSS planes. Solutions are sought as `u = w + ξ` near a reference map
`w`, with an increment `x = (ξ, ξ_s, ξ_t)` in `W^{1,p}_0(U, V)`, `2 < p < ∞`, solving the Floer
equation in the orthonormal frame of the metric `ρ (ds² + dt²)` almost everywhere,

`ρ^(-1/2) ∂s w + ξ_s + J(u) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(u) = 0`,
`G = -X_{K_s} - J X_{K_t}`.

This is the form in which the Newton iteration produces solutions
(`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`), with `w` an approximate
solution such as a pre-glued map. When `w` is itself a solution, these are the zeros of the
conformal Floer section `TauCeti.SymplecticForm.floerConformalSection` around `w`
(`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff`). This file shows that they are
classical solutions, as regular as the data, as `TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet`
does for the Floer section of the cylinder.

* **Regularity.** If `w` and `J` are of class `C^ℓ` and `K_s`, `K_t` of class `C^(ℓ+1)` on `U`,
  `ℓ ≥ 1`, and `J(z, u z)² = -1`, then every such `u = w + ξ` is of class `C^ℓ` on `U`
  (`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`), in particular
  smooth for smooth data. The weak derivatives of `ξ` on `U` are `√ρ ξ_s` and `√ρ ξ_t`
  (`TauCeti.ConformalSobolev.hasWeakFDerivOn_continuousValue`), locally in `Lᵖ`, so `u` is a weak
  solution of the quasilinear equation `∂s u + J(z, u) ∂t u + G(z, u) = 0` on `U`, with `G` of
  class `C^ℓ` on `U × V` (`TauCeti.SymplecticForm.contDiffOn_uncurry_floerZerothOrder`), and
  interior elliptic bootstrapping (`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`)
  applies. The data only need to be regular on `U`, not at the punctures of the domain, and `w`
  need not solve the Floer equation.
* **Classical solutions.** Such a map `u` then solves the Floer equation at every point of `U`
  (`floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal`, in the namespace
  `TauCeti.SymplecticForm`): its classical derivative agrees almost everywhere with its weak one,
  so the equation holds almost everywhere on `U`, and the Floer operator of a `C¹` map is
  continuous. For a family of complex structures and an increment of norm at most `ε`, this gives
  a classical solution within `‖ι‖ ε` of `w` at every point, `ι` the continuous-representative map
  (`exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal`, in the namespace
  `TauCeti.SymplecticForm`), the form in which the gluing theorems use it.
* **Zeros of the conformal Floer section.** In particular, around a solution `w` the zeros of
  `floerConformalSection`, such as those in the charts of
  `TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_floerConformalSection_eq_zero`, are
  `C^ℓ` classical Floer solutions
  (`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero`,
  `floerOperator_add_continuousValue_eq_zero_of_floerConformalSection_eq_zero`), not merely weak
  ones.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B.4, on elliptic bootstrapping for the zeros of Fredholm sections in `W^{1,p}`.
* A. Floer, H. Hofer and D. Salamon, *Transversality in elliptic Morse theory for the symplectic
  action*, Duke Math. J. 80 (1995), 251–292, on the `W^{1,p}` setting of the Floer equation.
-/

public section

open MeasureTheory Filter Function TauCeti.ConformalSobolev
open scoped ENNReal NNReal

namespace TauCeti.SymplecticForm

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {p : ℝ≥0∞} [Fact (1 ≤ p)]

variable {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {ω : SymplecticForm V} {J : ℝ × ℝ → V → V →L[ℝ] V}
  {Ks Kt : ℝ × ℝ → V → ℝ} {w : ℝ × ℝ → V}

/-! ### Solutions in the orthonormal frame -/

/-- The Floer equation in the orthonormal frame, almost everywhere for the area measure, is the weak
Floer equation almost everywhere on `U` for Lebesgue measure, with the weak derivatives `√ρ ξ_s`,
`√ρ ξ_t` of the increment. -/
private theorem ae_floer_of_ae_floerConformal (hρ : HasBoundedGeometry U ρ)
    {x : ConformalSobolev.W1p V U ρ p}
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0) :
    ∀ᵐ z ∂volume.restrict U,
      fderiv ℝ w z (1, 0) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p hρ x z) +
        J z (w z + continuousValue p hρ x z)
          (fderiv ℝ w z (0, 1) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p hρ x z)) = 0 := by
  refine hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le ?_
  filter_upwards [h, ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z hz hzU
  rw [floerConformalZerothOrder_def, floerZerothOrder_def] at hz
  exact (inv_sqrt_smul_floer_eq_zero_iff (hρ.isWeight.pos z hzU) _ _ _ _ _ _ _).1 hz

/-- **Solutions in the orthonormal frame are as regular as the data.** Let `2 < p < ∞`, let `ρ`
have bounded geometry on `U` and `1 ≤ ℓ ≤ ∞`. Let `w` be of class `C^ℓ` on `U`, `J` of class `C^ℓ`
and `K_s`, `K_t` of class `C^(ℓ+1)` jointly on `U × V`. If `u = w + ξ`, for
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)` with `ξ` its continuous representative, satisfies
`J(z, u z)² = -1` and solves the Floer equation in the orthonormal frame,
`ρ^(-1/2) ∂s w + ξ_s + J(u) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(u) = 0`, almost everywhere for the
area measure, then `u` is of class `C^ℓ` on `U`. The reference map `w` need not solve the Floer
equation. -/
theorem contDiffOn_add_continuousValue_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValue p hρ x z) U := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUo := hρ.isWeight.isOpen
  have hw1 : ContDiffOn ℝ 1 w U := hw.of_le (by exact_mod_cast hℓ)
  -- The weak derivative of `u = w + ξ` on `U` is `Dw + Dξ`, locally in `Lᵖ`.
  have hDu := (hw1.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hUo⟩)).add
    (ConformalSobolev.hasWeakFDerivOn_continuousValue hρ hp hpt x)
  have hDuloc := (hw1.continuousOn_fderiv_of_isOpen hUo le_rfl).memLpLoc.add
    (ConformalSobolev.memLpLoc_fst_smulRight_add_snd_smulRight_of_mem_W1p hρ.isWeight x)
  -- The bootstrap takes the coefficient `J` in the unfolded form `fun y ↦ J y.1 y.2`.
  have hJ' : ContDiffOn ℝ ℓ (fun y : (ℝ × ℝ) × V ↦ J y.1 y.2) (U ×ˢ Set.univ) := by
    rwa [uncurry_def] at hJ
  -- `u` solves `∂s u + J(z, u) ∂t u + G(z, u) = 0` weakly on `U`.
  refine contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero hp (Ω := ⟨U, hUo⟩)
    (hUo.prod isOpen_univ) hJ' (ω.contDiffOn_uncurry_floerZerothOrder hUo hJ hKs hKt)
    (hw.continuousOn.add (continuousValue p hρ x).continuous.continuousOn)
    (fun z hz ↦ ⟨hz, Set.mem_univ _⟩) hDu hDuloc
    (hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le hJ2) ?_
  filter_upwards [ae_floer_of_ae_floerConformal hρ h] with z hz
  rw [← hz, floerZerothOrder_def]
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero,
    zero_add, map_add, map_sub]
  abel

/-- **Solutions in the orthonormal frame are classical solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`, the `C^ℓ` map
`u = w + ξ` solves the Floer equation `∂s u - X_{K_s}(u) + J(z, u) (∂t u - X_{K_t}(u)) = 0` at
every point of `U`. -/
theorem floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p hρ x z) z = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUo := hρ.isWeight.isOpen
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  set ξ := continuousValue p hρ x
  set u : ℝ × ℝ → V := fun z ↦ w z + ξ z
  have hu : ContDiffOn ℝ 1 u U :=
    (contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hℓ hJ hKs hKt hw hJ2 h).of_le
      hℓ'
  have hw1 : ContDiffOn ℝ 1 w U := hw.of_le hℓ'
  have hξ : ContDiffOn ℝ 1 (ξ : ℝ × ℝ → V) U :=
    (hu.sub hw1).congr fun z _ ↦ by simp [u]
  -- The classical derivative of `ξ` is its weak derivative, whose components are `√ρ ξ_s` and
  -- `√ρ ξ_t`, so the Floer equation holds almost everywhere on `U`.
  have hDeq := (hξ.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hUo⟩)).ae_eq
    (ConformalSobolev.hasWeakFDerivOn_continuousValue hρ hp hpt x)
  have hFae : ∀ᵐ z ∂volume.restrict U, ω.floerOperator J Ks Kt u z = 0 := by
    filter_upwards [ae_floer_of_ae_floerConformal hρ h, hDeq,
      ae_restrict_mem hUo.measurableSet]
      with z hz hDz hzU
    rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
      fderiv_fun_add ((hw1.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hzU))
        ((hξ.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hzU)),
      add_apply, add_apply, hDz]
    refine Eq.trans ?_ hz
    simp [u, ξ]
  -- The Floer operator of the `C¹` map `u` is continuous on `U`, so it vanishes everywhere there.
  have hd := hu.continuousOn_fderiv_of_isOpen hUo le_rfl
  have hpt' : ContinuousOn (fun z : ℝ × ℝ ↦ (z, u z)) U := continuousOn_id.prodMk hu.continuousOn
  have hmaps : Set.MapsTo (fun z : ℝ × ℝ ↦ (z, u z)) U (U ×ˢ Set.univ) :=
    fun z hz ↦ ⟨hz, Set.mem_univ _⟩
  have hFc : ContinuousOn (ω.floerOperator J Ks Kt u) U :=
    (((hd.clm_apply continuousOn_const).add ((hJ.continuousOn.comp hpt' hmaps).clm_apply
      (hd.clm_apply continuousOn_const))).add
        ((ω.contDiffOn_uncurry_floerZerothOrder hUo hJ hKs hKt).continuousOn.comp hpt' hmaps)).congr
      fun z _ ↦ floerOperator_eq_add_floerZerothOrder ω J Ks Kt u z
  exact Measure.eqOn_open_of_ae_eq hFae hUo hFc continuousOn_const hz

/-- **Small weak solutions give nearby classical solutions.** Let `2 < p < ∞`, let `ρ` have bounded
geometry on `U` and `1 ≤ ℓ ≤ ∞`, and let `J` be a family of complex structures on `V`, of class
`C^ℓ` jointly on `U × V` as operators, with `K_s`, `K_t` of class `C^(ℓ+1)` there. Let `w` be of
class `C^ℓ` on `U`. If `x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)` has norm at most `ε` and `w + ξ`, for
`ξ` the continuous representative, solves the Floer equation in the orthonormal frame almost
everywhere for the area measure, then there is a map of class `C^ℓ` on `U` which solves the Floer
equation at every point of `U` and lies within `‖ι‖ ε` of `w` at every point, where `ι` is the
continuous-representative map `TauCeti.ConformalSobolev.continuousValue`. This is the form in which
gluing by the Newton iteration produces classical solutions near a pre-glued map `w`. -/
theorem exists_contDiffOn_floerOperator_eq_zero_norm_sub_le_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ContDiffOn ℝ ℓ (uncurry fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {x : ConformalSobolev.W1p V U ρ p} {ε : ℝ} (hx : ‖x‖ ≤ ε)
    (h : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          (J z (w z + continuousValue p hρ x z)).toLinearMap
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt z
          (w z + continuousValue p hρ x z) = 0) :
    ∃ u : ℝ × ℝ → V, ContDiffOn ℝ ℓ u U ∧
      (∀ z ∈ U,
        ω.floerOperator (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z = 0) ∧
      ∀ z, ‖u z - w z‖ ≤ ‖continuousValue (V := V) p hρ‖ * ε := by
  have hJ2 (z : ℝ × ℝ) (y : V) := (J z y).toContinuousLinearMap_mul_self
  -- The regularity theorems apply `J` as a continuous linear map.
  have h' := h.mono fun z hz ↦ by rwa [← LinearMap.coe_toContinuousLinearMap'] at hz
  refine ⟨fun z ↦ w z + continuousValue p hρ x z,
    contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hℓ hJ hKs hKt hw
      (.of_forall fun z ↦ hJ2 z _) h',
    fun z hz ↦ floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal hρ hp hpt hℓ hJ hKs
      hKt hw (.of_forall fun z ↦ hJ2 z _) h' hz, fun z ↦ ?_⟩
  rw [add_sub_cancel_left]
  exact ((continuousValue p hρ x).norm_coe_le_norm z).trans
    (((continuousValue p hρ).le_opNorm x).trans (by gcongr))


/-! ### Zeros of the conformal Floer section -/

/-- Around a solution `w`, a zero of the conformal Floer section solves the Floer equation in the
orthonormal frame almost everywhere for the area measure: the statement of
`TauCeti.SymplecticForm.add_floerConformalSection_eq_zero_iff` with the zero defect, for data
continuous on `U`. -/
private theorem ae_floerConformal_of_floerConformalSection_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContinuousOn w U)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hFw : ∀ᵐ z ∂areaMeasure U ρ, ω.floerOperator J Ks Kt w z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hx : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0) :
    ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0 := by
  have hUm := hρ.isWeight.isOpen.measurableSet
  have hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ) :=
    ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder hρ.isWeight.isOpen hJ hKs hKt).continuousOn
  -- Since `F(w) = 0`, the zero class represents the defect `ρ^(-1/2) F(w)` of the reference map.
  have hc : (0 : Lp V p (areaMeasure U ρ)) =ᵐ[areaMeasure U ρ]
      fun z ↦ (√(ρ z))⁻¹ • ω.floerOperator J Ks Kt w z := by
    filter_upwards [Lp.coeFn_zero V p (areaMeasure U ρ), hFw] with z h₁ h₂
    rw [h₁, h₂, smul_zero, Pi.zero_apply]
  refine (add_floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt)
    (ae_areaMeasure_mem hUm) hJ.continuousOn hGc hρ.isWeight.aemeasurable
    ((hw.aestronglyMeasurable hUm).mono_ac areaMeasure_absolutelyContinuous) hwB hJC hJL hGL hc
    x).1 ?_
  rw [hx, add_zero]

/-- **Zeros of the conformal Floer section are as regular as the data.** Let `2 < p < ∞`, let `ρ`
have bounded geometry on `U` and `1 ≤ ℓ ≤ ∞`. Let `w` be of class `C^ℓ` on `U`, `J` of class `C^ℓ`
and `K_s`, `K_t` of class `C^(ℓ+1)` jointly on `U × V`, let `ρ^(-1/2) ∂t w` and `J` be bounded,
`J` and the zeroth-order term `ρ^(-1/2) G` in the orthonormal frame Lipschitz in `y` uniformly in
`z`, and let `w` solve the Floer equation almost everywhere on `U`. If the conformal Floer section
on `W^{1,p}_0(U, V)` around `w` vanishes at `x = (ξ, ξ_s, ξ_t)` and `J(z, u z)² = -1` along
`u = w + ξ`, with `ξ` its continuous representative, then `u` is of class `C^ℓ` on `U`. -/
theorem contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hFw : ∀ᵐ z ∂areaMeasure U ρ, ω.floerOperator J Ks Kt w z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hx : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValue p hρ x z) U :=
  contDiffOn_add_continuousValue_of_ae_floerConformal hρ hp hpt hℓ hJ hKs hKt hw hJ2
    (ae_floerConformal_of_floerConformalSection_eq_zero hρ hp hpt hJ hKs hKt hw.continuousOn hwB
      hJC hJL hGL hFw hx)

/-- **Zeros of the conformal Floer section are classical solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero`, the
`C^ℓ` map `u = w + ξ` solves the Floer equation
`∂s u - X_{K_s}(u) + J(z, u) (∂t u - X_{K_t}(u)) = 0` at every point of `U`. -/
theorem floerOperator_add_continuousValue_eq_zero_of_floerConformalSection_eq_zero
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ ℓ w U)
    {B C : ℝ} {K L : ℝ≥0} (hwB : ∀ z, ‖(√(ρ z))⁻¹ • fderiv ℝ w z (0, 1)‖ ≤ B)
    (hJC : ∀ z y, ‖J z y‖ ≤ C) (hJL : ∀ z, LipschitzWith K (J z))
    (hGL : ∀ z, LipschitzWith L (ω.floerConformalZerothOrder ρ J Ks Kt z))
    (hFw : ∀ᵐ z ∂areaMeasure U ρ, ω.floerOperator J Ks Kt w z = 0)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hx : ω.floerConformalSection ρ (continuousValue p hρ) J Ks Kt w x = 0) {z : ℝ × ℝ}
    (hz : z ∈ U) :
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p hρ x z) z = 0 :=
  floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal hρ hp hpt hℓ hJ hKs hKt hw hJ2
    (ae_floerConformal_of_floerConformalSection_eq_zero hρ hp hpt hJ hKs hKt hw.continuousOn hwB
      hJC hJL hGL hFw hx) hz

end TauCeti.SymplecticForm

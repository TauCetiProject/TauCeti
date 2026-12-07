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
# Zeros of the conformal Floer section are classical solutions

Let `(V, ω)` be a finite-dimensional symplectic vector space, `U ⊆ ℝ × ℝ` open with a conformal
weight `ρ` of bounded geometry, and `w` a solution of the Floer equation
`F(w) = ∂s w - X_{K_s}(w) + J(w) (∂t w - X_{K_t}(w)) = 0` for Floer data `(J, K_s, K_t)`. For the
pair of pants `ℂ ∖ {0, 1}` and for the plane, with their cylindrical weights, these are the pairs of
pants of the pair-of-pants product and the PSS planes. The solutions near `w` are sought as
`u = w + ξ` with an increment `x = (ξ, ξ_s, ξ_t)` in `W^{1,p}_0(U, V)`, `2 < p < ∞`, as the zeros
of the conformal Floer section `TauCeti.SymplecticForm.floerConformalSection`, and the zeros are
the weak solutions of the Floer equation
(`TauCeti.SymplecticForm.floerConformalSection_eq_zero_iff`). This file shows that they are
classical solutions, as regular as the data, as
`TauCeti.Geometry.Symplectic.Floer.Sobolev.ZeroSet` does for the Floer section of the cylinder.

* **Regularity.** If `w` and `J` are of class `C^ℓ` and `K_s`, `K_t` of class `C^(ℓ+1)` on `U`,
  `ℓ ≥ 1`, and `J(z, u z)² = -1`, then every zero `u = w + ξ` is of class `C^ℓ` on `U`
  (`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero`), in
  particular smooth for smooth data. The weak derivatives of `ξ` on `U` are `√ρ ξ_s` and `√ρ ξ_t`
  (`TauCeti.ConformalSobolev.hasWeakFDerivOn_continuousValue`), locally in `Lᵖ`, so `u` is a weak
  solution of the quasilinear equation `∂s u + J(z, u) ∂t u + G(z, u) = 0`,
  `G = -X_{K_s} - J X_{K_t}`, on `U`, with `G` of class `C^ℓ` on `U × V`
  (`TauCeti.SymplecticForm.contDiffOn_uncurry_floerZerothOrder`), and interior elliptic
  bootstrapping (`TauCeti.contDiffOn_of_hasWeakFDerivOn_of_ae_add_eq_zero`) applies. The data only
  need to be regular on `U`, not at the punctures of the domain.
* **Classical solutions.** Such a zero then solves the Floer equation at every point of `U`
  (`floerOperator_add_continuousValue_eq_zero_of_floerConformalSection_eq_zero`, in the namespace
  `TauCeti.SymplecticForm`): its classical derivative agrees almost everywhere with its weak one,
  so the equation holds almost everywhere on `U`, and the Floer operator of a `C¹` map is
  continuous.

* **Solutions in jet form.** The same holds for the solutions `u = w + ξ` of the Floer equation in
  jet form in the orthonormal frame,
  `ρ^(-1/2) ∂s w + ξ_s + J(u) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(u) = 0` almost everywhere, around
  any `C¹` reference map `w`, which need not solve the Floer equation: these are the solutions found
  by the Newton iteration near an approximate solution
  (`TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add`), such as a pre-glued
  map. They are of class `C^ℓ` on `U`
  (`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`) and solve the
  Floer equation at every point of `U`
  (`floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal`, in the namespace
  `TauCeti.SymplecticForm`). Multiplying the equation by `√ρ` turns it into the weak equation
  (`TauCeti.SymplecticForm.inv_sqrt_smul_floer_eq_zero_iff`), and only the `C¹` regularity of `w`
  enters the weak derivative of `u`.

So the zeros of `floerConformalSection`, such as those in the charts of
`TauCeti.SymplecticForm.exists_openPartialHomeomorph_setOf_floerConformalSection_eq_zero`, are
`C^ℓ` classical Floer solutions under the hypotheses above, and smooth when the data are smooth,
not merely weak ones.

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

/-- The zeros of the conformal Floer section solve the Floer equation weakly almost everywhere on
`U` for Lebesgue measure, with the weak derivatives `√ρ ξ_s`, `√ρ ξ_t` of the increment: the
statement of `TauCeti.SymplecticForm.floerConformalSection_eq_zero_iff` for data regular on `U`. -/
private theorem ae_floer_of_floerConformalSection_eq_zero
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
    ∀ᵐ z ∂volume.restrict U,
      fderiv ℝ w z (1, 0) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p hρ x z) +
        J z (w z + continuousValue p hρ x z)
          (fderiv ℝ w z (0, 1) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p hρ x z)) = 0 := by
  have hUm := hρ.isWeight.isOpen.measurableSet
  have hU : ∀ᵐ z ∂areaMeasure U ρ, z ∈ U := ae_areaMeasure_mem hUm
  have hGc : ContinuousOn (uncurry (ω.floerConformalZerothOrder ρ J Ks Kt)) (U ×ˢ Set.univ) :=
    ω.continuousOn_floerConformalZerothOrder hρ.isWeight.continuousOn hρ.isWeight.pos
      (ω.contDiffOn_uncurry_floerZerothOrder hρ.isWeight.isOpen hJ hKs hKt).continuousOn
  have hwm : AEStronglyMeasurable w (areaMeasure U ρ) :=
    (hw.aestronglyMeasurable hUm).mono_ac areaMeasure_absolutelyContinuous
  exact hρ.isWeight.volume_restrict_absolutelyContinuous.ae_le
    ((floerConformalSection_eq_zero_iff (fst_ae_eq_continuousValue hρ hp hpt) hU
      hJ.continuousOn hGc hρ.isWeight.aemeasurable (hU.mono fun z hz ↦ hρ.isWeight.pos z hz)
      hwm hwB hJC hJL hGL hFw x).1 hx)

/-- A solution of the Floer equation in jet form, read in the orthonormal frame of the conformal
metric almost everywhere for the area measure, solves it weakly almost everywhere on `U` for
Lebesgue measure, with the weak derivatives `√ρ ξ_s`, `√ρ ξ_t` of the increment. -/
private theorem ae_floer_of_ae_floerConformal (hρ : HasBoundedGeometry U ρ)
    {x : ConformalSobolev.W1p V U ρ p}
    (hx : ∀ᵐ z ∂areaMeasure U ρ,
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
  filter_upwards [hx, ae_areaMeasure_mem hρ.isWeight.isOpen.measurableSet] with z hz hzU
  rw [floerConformalZerothOrder_def, floerZerothOrder_def] at hz
  exact (inv_sqrt_smul_floer_eq_zero_iff (hρ.isWeight.pos z hzU) _ _ _ _ _ _ _).1 hz

/-- **Elliptic regularity from the weak Floer equation.** If `w` is `C¹` on `U` and `u = w + ξ`,
with `ξ` the continuous value of `x ∈ W^{1,p}_0(U, V)`, solves the Floer equation weakly almost
everywhere on `U`, with the weak derivatives `√ρ ξ_s`, `√ρ ξ_t` of `ξ`, then `u` is as regular as
the data. -/
private theorem contDiffOn_add_continuousValue_of_ae_floer
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ 1 w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hE : ∀ᵐ z ∂volume.restrict U,
      fderiv ℝ w z (1, 0) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p hρ x z) +
        J z (w z + continuousValue p hρ x z)
          (fderiv ℝ w z (0, 1) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p hρ x z)) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValue p hρ x z) U := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUo := hρ.isWeight.isOpen
  -- The weak derivative of `u = w + ξ` on `U` is `Dw + Dξ`, locally in `Lᵖ`.
  have hDu := (hw.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hUo⟩)).add
    (ConformalSobolev.hasWeakFDerivOn_continuousValue hρ hp hpt x)
  have hDuloc := (hw.continuousOn_fderiv_of_isOpen hUo le_rfl).memLpLoc.add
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
  filter_upwards [hE] with z hz
  rw [← hz, floerZerothOrder_def]
  simp only [Pi.add_apply, add_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', one_smul, zero_smul, add_zero,
    zero_add, map_add, map_sub]
  abel

/-- **Weak Floer solutions are classical.** Under the hypotheses of
`contDiffOn_add_continuousValue_of_ae_floer` for `C¹` data, the `C¹` map `u = w + ξ` solves the
Floer equation at every point of `U`. -/
private theorem floerOperator_add_continuousValue_eq_zero_of_ae_floer
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞)
    (hJ : ContDiffOn ℝ 1 (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ 2 (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ 2 (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ 1 w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hE : ∀ᵐ z ∂volume.restrict U,
      fderiv ℝ w z (1, 0) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 -
          ω.hamiltonianVectorField (Ks z) (w z + continuousValue p hρ x z) +
        J z (w z + continuousValue p hρ x z)
          (fderiv ℝ w z (0, 1) + √(ρ z) • ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2 -
            ω.hamiltonianVectorField (Kt z) (w z + continuousValue p hρ x z)) = 0)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p hρ x z) z = 0 := by
  have : CompleteSpace V := FiniteDimensional.completeSpace ℝ V
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]
    infer_instance
  have hUo := hρ.isWeight.isOpen
  set ξ := continuousValue p hρ x
  set u : ℝ × ℝ → V := fun z ↦ w z + ξ z
  have hu : ContDiffOn ℝ 1 u U :=
    contDiffOn_add_continuousValue_of_ae_floer hρ hp hpt hJ hKs hKt hw hJ2 hE
  have hξ : ContDiffOn ℝ 1 (ξ : ℝ × ℝ → V) U :=
    (hu.sub hw).congr fun z _ ↦ by simp [u]
  -- The classical derivative of `ξ` is its weak derivative, whose components are `√ρ ξ_s` and
  -- `√ρ ξ_t`, so the Floer equation holds almost everywhere on `U`.
  have hDeq := (hξ.hasWeakFDerivOn_fderiv (μ := volume) (Ω := ⟨U, hUo⟩)).ae_eq
    (ConformalSobolev.hasWeakFDerivOn_continuousValue hρ hp hpt x)
  have hFae : ∀ᵐ z ∂volume.restrict U, ω.floerOperator J Ks Kt u z = 0 := by
    filter_upwards [hE, hDeq, ae_restrict_mem hUo.measurableSet] with z hz hDz hzU
    rw [floerOperator_def, stdComplexLineReal_eq, stdComplexLineImag_eq,
      fderiv_fun_add ((hw.differentiableOn one_ne_zero).differentiableAt (hUo.mem_nhds hzU))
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
  contDiffOn_add_continuousValue_of_ae_floer hρ hp hpt hJ hKs hKt (hw.of_le (by exact_mod_cast hℓ))
    hJ2 (ae_floer_of_floerConformalSection_eq_zero hρ hp hpt hJ hKs hKt hw.continuousOn hwB hJC
      hJL hGL hFw hx)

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
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p hρ x z) z = 0 := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 <| by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  exact floerOperator_add_continuousValue_eq_zero_of_ae_floer hρ hp hpt (hJ.of_le hℓ')
    (hKs.of_le h2) (hKt.of_le h2) (hw.of_le hℓ') hJ2
    (ae_floer_of_floerConformalSection_eq_zero hρ hp hpt hJ hKs hKt hw.continuousOn hwB hJC hJL hGL
      hFw hx) hz

/-- **Solutions in jet form are as regular as the data.** Let `2 < p < ∞`, let `ρ` have bounded
geometry on `U` and `ℓ ≤ ∞`. Let `w` be `C¹` on `U`, `J` of class `C^ℓ` and `K_s`, `K_t` of class
`C^(ℓ+1)` jointly on `U × V`. If `u = w + ξ`, with `ξ` the continuous value of
`x = (ξ, ξ_s, ξ_t) ∈ W^{1,p}_0(U, V)`, solves the Floer equation in jet form in the orthonormal
frame almost everywhere,
`ρ^(-1/2) ∂s w + ξ_s + J(u) (ρ^(-1/2) ∂t w + ξ_t) + ρ^(-1/2) G(u) = 0`, as the solutions of the
Newton iteration `TauCeti.SymplecticForm.exists_mem_range_norm_le_ae_floerConformal_add` do, and
`J(z, u z)² = -1`, then `u` is of class `C^ℓ` on `U`. Unlike
`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_floerConformalSection_eq_zero`, `w`
need not solve the Floer equation: it is any `C¹` reference map, such as a pre-glued map. -/
theorem contDiffOn_add_continuousValue_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞}
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ 1 w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hx : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0) :
    ContDiffOn ℝ ℓ (fun z ↦ w z + continuousValue p hρ x z) U :=
  contDiffOn_add_continuousValue_of_ae_floer hρ hp hpt hJ hKs hKt hw hJ2
    (ae_floer_of_ae_floerConformal hρ hx)

/-- **Solutions in jet form are classical solutions.** Under the hypotheses of
`TauCeti.SymplecticForm.contDiffOn_add_continuousValue_of_ae_floerConformal`, with `1 ≤ ℓ`, the
`C^ℓ` map `u = w + ξ` solves the Floer equation
`∂s u - X_{K_s}(u) + J(z, u) (∂t u - X_{K_t}(u)) = 0` at every point of `U`. -/
theorem floerOperator_add_continuousValue_eq_zero_of_ae_floerConformal
    (hρ : HasBoundedGeometry U ρ) (hp : 2 < p) (hpt : p ≠ ∞) {ℓ : ℕ∞} (hℓ : 1 ≤ ℓ)
    (hJ : ContDiffOn ℝ ℓ (uncurry J) (U ×ˢ Set.univ))
    (hKs : ContDiffOn ℝ (ℓ + 1) (uncurry Ks) (U ×ˢ Set.univ))
    (hKt : ContDiffOn ℝ (ℓ + 1) (uncurry Kt) (U ×ˢ Set.univ)) (hw : ContDiffOn ℝ 1 w U)
    {x : ConformalSobolev.W1p V U ρ p}
    (hJ2 : ∀ᵐ z ∂areaMeasure U ρ,
      J z (w z + continuousValue p hρ x z) * J z (w z + continuousValue p hρ x z) = -1)
    (hx : ∀ᵐ z ∂areaMeasure U ρ,
      (√(ρ z))⁻¹ • fderiv ℝ w z (1, 0) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.1 +
          J z (w z + continuousValue p hρ x z)
            ((√(ρ z))⁻¹ • fderiv ℝ w z (0, 1) + ((x : Lp (V × V × V) p (areaMeasure U ρ)) z).2.2) +
        ω.floerConformalZerothOrder ρ J Ks Kt z (w z + continuousValue p hρ x z) = 0)
    {z : ℝ × ℝ} (hz : z ∈ U) :
    ω.floerOperator J Ks Kt (fun z ↦ w z + continuousValue p hρ x z) z = 0 := by
  have hℓ' : ((1 : ℕ∞) : WithTop ℕ∞) ≤ ℓ := by exact_mod_cast hℓ
  have h2 : ((2 : ℕ∞) : WithTop ℕ∞) ≤ ↑(ℓ + 1) := WithTop.coe_le_coe.2 <| by
    calc (2 : ℕ∞) = 1 + 1 := by norm_num
      _ ≤ ℓ + 1 := by gcongr
  exact floerOperator_add_continuousValue_eq_zero_of_ae_floer hρ hp hpt (hJ.of_le hℓ')
    (hKs.of_le h2) (hKt.of_le h2) hw hJ2
    (ae_floer_of_ae_floerConformal hρ hx) hz

end TauCeti.SymplecticForm

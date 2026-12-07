/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Fredholm.SemiFredholm
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Cokernel
import TauCeti.Analysis.Calculus.BumpFunction.Punctured.Plane
import TauCeti.Analysis.Complex.RealChart
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.LeftCapping.Domain
import TauCeti.MeasureTheory.Function.Jacobian
import TauCeti.Topology.UniformSpace.UniformConvergence.Bounded

/-!
# The linearized operator along the input-exchange family capped at `0` is Fredholm

The left unit of the pair-of-pants product is compared with continuation maps along the
input-exchange family capped at `0`, `K_c = TauCeti.Floer.cappedExchangePerturbation H L c` for
`0 ≤ c ≤ 1`. Its domain is the capped surface `U = ℂ ∖ {1}`: the input end at `1` carries `H_1`
and is read in the positive end chart `φ'_1` of the pair of pants, the output end carries `H_∞` and
is read in the end chart `c + φ'_∞` recentred at `c`, and the capped puncture `0` is an interior
point. Along a map `u` that solves the Floer equation far out on the two ends and converges there
to nondegenerate orbits, the realization `D_u : W^{1,2}_0(U, V) → L²(U, V)` of the linearized Floer
operator, for the cylindrical weight `ρ` of the capped surface
(`TauCeti.Floer.cappedCylindricalWeight`), has finite-dimensional kernel and closed range
(`finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation` and
`isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation`, in the namespace
`TauCeti.SymplecticForm`). This file proves that its cokernel is finite-dimensional too, so that
`D_u` is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerConformalSobolevOperator_cappedExchangePerturbation`).
These are the operators that cut out the moduli spaces of the family behind the left unit law of
the product.

The cokernel is the kernel of the formal adjoint `D_u^*`, and Peetre's argument
(`finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le`, in
the namespace `TauCeti.SymplecticForm`) shows it is finite-dimensional once every cokernel element
`η` satisfies `∫_U ‖η‖² ≤ A ∫_Σ ‖η‖²` for a compact core `Σ ⊆ U`. This bound comes from cutting
`η` off (`setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff`, in the same
namespace), given three facts about the capped surface.

* **The `L²` norm from the energies.** The core
  `Σ_T = {exp (-2πT) / 2 ≤ |w - 1|, |w - c| ≤ 2 exp (2πT)}` (`TauCeti.Floer.cappedCore`) and the
  images of the bands `(T, ∞) × [0, 1)` under the charts `φ'_1` and `c + φ'_∞`
  (`TauCeti.Floer.cappedEndChart`) cover `U`
  (`TauCeti.Floer.cappedDomain_subset_cappedCore_union_iUnion_image`). Both charts are holomorphic,
  the second being the real chart of `w ↦ c + φ_∞(-w)`
  (`TauCeti.Floer.cappedEndChart_false_eq_realChart`), so a covector field `η` and its pullback
  `η'` to an end satisfy `det (dψ) ‖η ∘ ψ‖² ≤ (1 + ‖J‖)² ‖η'‖²`
  (`TauCeti.Floer.abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart`). Since `J` is
  bounded along `u` on `U`, changing variables bounds `∫_U ‖η‖²` by the energies on the left of
  the semi-Fredholm estimate of `D_u^*`
  (`exists_forall_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_add`, in
  the namespace `TauCeti.SymplecticForm`), whose right side is
  `C (∫ ρ⁻¹ ‖D_u^* η‖² + ∫_{Σ_{T+1}} ‖η‖²)`.
* **Cutoffs.** The weight satisfies `ρ^{-1/2} ≤ 1 + |w|` and `ρ^{-1/2} ≤ |w - 1|`, so the cutoffs
  of the plane minus the single center `1` (`TauCeti.exists_cutoff_puncturedPlaneHeight`)
  have `ρ^{-1/2} |dχ_n|` bounded uniformly in `n`, and supported where the height
  `|w| + 2 / |w - 1|` is at least `n`.
* **`J` is bounded along `u`**, far out on the ends because the ends of `u` converge to the orbits,
  and on the compact core by continuity.

The same three facts show that the cokernel vanishes when `D_u^*` satisfies an injectivity
estimate, bounding the energies of a compactly supported covector field `η` on the bands and on the
core by `C ∫ ρ⁻¹ ‖D_u^* η‖²` with no term on the core on the right
(`TauCeti.SymplecticForm.orthogonal_range_floerConformalSobolevOperator_capped_eq_bot`). Here `u`
is any map regular enough for the cokernel to be represented by covector fields; it need not solve
the Floer equation. This is the sense in which such an estimate, which is what gluing produces
along pre-glued maps, expresses that `D_u` has dense range, so `D_u` is onto whenever its range is
closed.

The target is a symplectic vector space. The index of `D_u` is not computed here.

## References

* S. Piunikhin, D. Salamon and M. Schwarz, *Symplectic Floer–Donaldson theory and quantum
  cohomology*, in *Contact and symplectic geometry*, Publ. Newton Inst. 8 (1996), 171–200, on the
  unit of the pair-of-pants product.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 3.1 and Appendices B and C, on the formal adjoint and
  the Fredholm property of real Cauchy–Riemann operators on punctured Riemann surfaces.
-/

public section

open Set Function Filter MeasureTheory Real TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped ENNReal NNReal Manifold Topology
open TauCeti.Complex (realChart)

namespace TauCeti.SymplecticForm

open Floer ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {c : ℝ}

/-! ### `J` is bounded along `u` -/

/-- **`J` is bounded along `u` on the capped surface.** Let `J` be continuous along `u` on the
capped surface, equal beyond a height `R₁` to continuous families `J_q(t)` in the end charts `φ'_1`
and `c + φ'_∞`, and let the loops of `u` in these end charts converge uniformly to loops continuous
on `[0, 1]`. Then `‖J(z, u z)‖` is bounded on the capped surface. -/
private theorem exists_forall_norm_le_of_capped {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ContinuousOn (x q) (Icc 0 1))
    {Je : Puncture → ℝ → V → AlmostComplexStructure V}
    (hJe : ∀ q, q ≠ zero →
      Continuous fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ContinuousAt (fun z ↦ (J z (u z)).toLinearMap.toContinuousLinearMap) z)
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1)) :
    ∃ B, ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B := by
  -- Far out on an end `J` is bounded along the loops of `u`, which converge to the orbit.
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn
    (hx one (by decide)) (hJe one (by decide)) hux
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 hB₁
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_eventually_forall_norm_le_of_tendstoUniformlyOn
    (hx inf (by decide)) (hJe inf (by decide)) hux_inf
  obtain ⟨S₂, hS₂⟩ := eventually_atTop.1 hB₂
  set T : ℝ := |R₁| + |S₁| + |S₂|
  obtain ⟨B₀, hB₀⟩ := IsCompact.exists_bound_of_continuousOn (isCompact_cappedCore c T)
    fun z hz ↦ (hJ z (mem_cappedDomain.1 (cappedCore_subset c T hz))).continuousWithinAt
  refine ⟨|B₀| + |B₁| + |B₂|, fun z hz ↦ ?_⟩
  rcases cappedDomain_subset_cappedCore_union_iUnion_image c T (mem_cappedDomain.2 hz) with
    hzT | hzT
  · linarith [hB₀ z hzT, le_abs_self B₀, abs_nonneg B₁, abs_nonneg B₂]
  obtain ⟨e, ⟨s, t⟩, hζ, rfl⟩ := mem_iUnion.1 hzT
  have h1 : T < s := hζ.1
  cases e
  · rw [cappedEndChart_false,
      hJeq_inf (s, t) (by linarith [le_abs_self R₁, abs_nonneg S₁, abs_nonneg S₂])]
    linarith [hS₂ s (by linarith [le_abs_self S₂, abs_nonneg R₁, abs_nonneg S₁]) t
      (Ico_subset_Icc_self hζ.2), le_abs_self B₂, abs_nonneg B₀, abs_nonneg B₁]
  · rw [cappedEndChart_true,
      hJeq (s, t) (by linarith [le_abs_self R₁, abs_nonneg S₁, abs_nonneg S₂])]
    linarith [hS₁ s (by linarith [le_abs_self S₁, abs_nonneg R₁, abs_nonneg S₂]) t
      (Ico_subset_Icc_self hζ.2), le_abs_self B₁, abs_nonneg B₀, abs_nonneg B₂]

/-! ### The `L²` norm from the energies on the ends -/

/-- **The `L²` density on the band of an end.** If `‖J(z, u z)‖ ≤ B` on the capped surface and
`c ∈ [0, 1]`, then beyond the height `0` of the end `e` the quantity `|det dψ| ‖g ∘ ψ‖²`, for the
chart `ψ = cappedEndChart c e` of that end, is at most `(1 + B)²` times the energy density of the
pulled-back form: `ψ` is the real chart of the holomorphic map `w ↦ φ_1(w)` or
`w ↦ c + φ_∞(-w)`. -/
private theorem abs_det_mul_norm_sq_le_mul_sobolevDensity_cappedEndChart (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) (e : Bool) {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V}
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    (g : ℝ × ℝ → V →L[ℝ] ℝ) {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) :
    |(fderiv ℝ (cappedEndChart c e) ζ).det| * ‖g (cappedEndChart c e ζ)‖ ^ 2 ≤
      (1 + B) ^ 2 * sobolevDensity (covectorPullback (cappedEndChart c e)
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ := by
  cases e
  · have hφ := cappedEndChart_false_eq_realChart c
    rw [hφ]
    exact abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart
      (f := fun w ↦ (c : ℂ) + inf.cylindricalEndLift ((inf.endSign : ℂ) * w))
      (((inf.hasDerivAt_cylindricalEndLift _).comp _
        ((hasDerivAt_id (Complex.equivRealProdCLM.symm ζ)).const_mul
          (inf.endSign : ℂ))).const_add (c : ℂ))
      (by rw [← hφ, cappedEndChart_false, fderiv_add_const]
          exact det_fderiv_positiveEndChart_pos inf ζ) J u g
      (by rw [← hφ, cappedEndChart_false]
          exact hB _ (equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁ hζ))
  · have hφ := cappedEndChart_true_eq_realChart (c := c)
    rw [hφ]
    exact abs_det_mul_norm_sq_le_mul_sobolevDensity_realChart
      (f := fun w ↦ one.cylindricalEndLift ((one.endSign : ℂ) * w))
      ((one.hasDerivAt_cylindricalEndLift _).comp _
        ((hasDerivAt_id (Complex.equivRealProdCLM.symm ζ)).const_mul (one.endSign : ℂ)))
      (by rw [← hφ, cappedEndChart_true]; exact det_fderiv_positiveEndChart_pos one ζ) J u g
      (by rw [← hφ, cappedEndChart_true]; exact hB _ (by simpa [endCenter_one] using
        equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ))

/-- **The `L²` norm on the capped surface from the energies.** Let `J` and `u` be `C¹` along `u`
on the capped surface, with `‖J(z, u z)‖ ≤ B` there, and let `T ≥ 0`. Then for every `C¹`
covector field `g` with compact support in the capped surface, `∫ ‖g‖²` over the capped surface is
at most `(1 + B)²` times the energies of the pulled-back forms on the half-cylinders `s > T` of the
end charts `φ'_1` and `c + φ'_∞`, plus the `W^{1,2}` energy of `g` on the core `Σ_T`. -/
private theorem setIntegral_norm_sq_le_of_capped (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {J : ℝ × ℝ → V → AlmostComplexStructure V} {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    {B : ℝ} (hB : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 →
      ‖(J z (u z)).toLinearMap.toContinuousLinearMap‖ ≤ B)
    {g : ℝ × ℝ → V →L[ℝ] ℝ} (hg : ContDiff ℝ 1 g) (hgc : HasCompactSupport g)
    (hgU : tsupport g ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1}) {T : ℝ} (hT : 0 ≤ T) :
    ∫ z in {z | Complex.equivRealProdCLM.symm z ≠ 1}, ‖g z‖ ^ 2 ≤
      (1 + B) ^ 2 * ((∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback
          (positiveEndChart one) (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
        ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity
          (covectorPullback (fun ζ ↦ positiveEndChart inf ζ + (c, 0))
            (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u g) ζ) +
      ∫ z in cappedCore c T, sobolevDensity g z := by
  have := Measure.prod.instIsAddHaarMeasure (volume : Measure ℝ) (volume : Measure ℝ)
  have hAnn := isCompact_cappedCore c T
  -- Change variables along the end charts on the bands, which cover the surface with the core.
  refine (setIntegral_le_sum_setIntegral_add_setIntegral_of_subset_union_iUnion_image volume
    (fun z hz ↦ cappedDomain_subset_cappedCore_union_iUnion_image c T (mem_cappedDomain.2 hz))
    hAnn.measurableSet (measurableSet_Ioi.prod measurableSet_Ico).nullMeasurableSet
    (prod_mono subset_rfl Ico_subset_Icc_self)
    (fun e ζ _ ↦ ((contDiff_cappedEndChart e (n := 1)).differentiable one_ne_zero
      ζ).hasFDerivAt.hasFDerivWithinAt)
    (fun e ↦ (injOn_cappedEndChart e).mono (prod_mono (subset_univ _) subset_rfl))
    (fun z ↦ sq_nonneg ‖g z‖) (fun z _ ↦ norm_sq_le_sobolevDensity g z)
    ((continuous_sobolevDensity hg).continuousOn.integrableOn_compact hAnn)
    (fun e ζ hζ ↦ abs_det_mul_norm_sq_le_mul_sobolevDensity_cappedEndChart hc₀ hc₁ e hB g
      (hT.trans_lt hζ.1))
    (fun e ζ ↦ mul_nonneg (sq_nonneg _) (sobolevDensity_nonneg _ ζ))
    fun e ↦ (integrableOn_sobolevDensity_covectorPullback_cappedEndChart (c := c)
      (J := fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
      (fun z hz ↦ hJ z (mem_cappedDomain.1 hz)) (fun z hz ↦ hu z (mem_cappedDomain.1 hz)) hg hgc
      (fun z hz ↦ mem_cappedDomain.2 (hgU hz)) e T).const_mul _).trans_eq ?_
  simp only [Fintype.sum_bool, cappedEndChart_true, cappedEndChart_false, integral_const_mul]
  ring

/-! ### Cutoffs on the capped surface -/

/-- **Cutoffs on the capped surface.** There is `M` such that for every large `n` there is a `C²`
cutoff `χ` with compact support in the capped surface, equal to `1` where the height
`|w| + 2 / |w - 1|` of the plane minus the single center `1` is less than `n`, with
`ρ^{-1/2} |dχ| ≤ M` where the height is at least `n` and `dχ = 0` at the other points of the
capped surface, for the cylindrical weight `ρ` of the capped surface. -/
private theorem exists_cutoff_capped :
    ∃ M, ∀ᶠ n : ℕ in atTop, ∃ χ : ℝ × ℝ → ℝ, ContDiff ℝ 2 χ ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1} ∧
      (∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 1},
        puncturedPlaneHeight (fun _ : Unit ↦ (1 : ℂ)) z < n → χ z = 1) ∧
      ∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 1},
        (√(cappedCylindricalWeight z))⁻¹ * ‖fderiv ℝ χ z‖ ≤
          {z | (n : ℝ) ≤ puncturedPlaneHeight (fun _ : Unit ↦ (1 : ℂ)) z}.indicator
            (fun _ ↦ M) z := by
  obtain ⟨M, hM⟩ := exists_cutoff_puncturedPlaneHeight (c := fun _ : Unit ↦ (1 : ℂ))
    (Function.injective_of_subsingleton _) inv_sqrt_cappedCylindricalWeight_le
    fun z _ hz ↦ inv_sqrt_cappedCylindricalWeight_le_norm_sub_one hz
  have hU : {z : ℝ × ℝ | ∀ _ : Unit, Complex.equivRealProdCLM.symm z ≠ 1} =
      {z | Complex.equivRealProdCLM.symm z ≠ 1} := by
    simp only [forall_const]
  rw [hU] at hM
  exact ⟨M, hM.mono fun _ ⟨χ, hχ, h⟩ ↦ ⟨χ, hχ.of_le (by simp), h⟩⟩

/-! ### Cokernel elements are controlled on the core -/

/-- For `c ≥ 0`, the height `|w| + 2 / |w - 1|` of the capped surface, with the single center `1`,
is at most `c + 2 exp (2πT) + 4 / exp (-2πT)` on the core `Σ_T`, where `|w - c| ≤ 2 exp (2πT)` and
`|w - 1| ≥ exp (-2πT) / 2`. -/
private theorem puncturedPlaneHeight_le_of_mem_cappedCore (hc₀ : 0 ≤ c) {T : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ cappedCore c T) :
    puncturedPlaneHeight (fun _ : Unit ↦ (1 : ℂ)) z ≤
      c + 2 * Real.exp (2 * π * T) + 4 / Real.exp (-(2 * π * T)) := by
  obtain ⟨hz₁, hz₂⟩ := mem_cappedCore.1 hz
  have h₁ := norm_le_norm_sub_add (Complex.equivRealProdCLM.symm z) (c : ℂ)
  rw [Complex.norm_real, Real.norm_of_nonneg hc₀] at h₁
  have hd : 0 < Real.exp (-(2 * π * T)) := Real.exp_pos _
  have h₂ : 2 / ‖Complex.equivRealProdCLM.symm z - 1‖ ≤ 4 / Real.exp (-(2 * π * T)) := by
    rw [div_le_div_iff₀ (by linarith) hd]
    linarith
  simp only [puncturedPlaneHeight_apply, Fintype.sum_unique]
  linarith


/-- **The `L²` norm of a cokernel element is controlled on the core.** Under the hypotheses of
the semi-Fredholm estimate of the formal adjoint along the input-exchange family capped at `0`
(`exists_forall_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_add`), there
are `A` and `T` such that every covector field `η`, `C²` on the capped surface, with `D_u^* η = 0`
there and `‖η‖²` integrable there, satisfies `∫ ‖η‖² ≤ A ∫_{Σ_T} ‖η‖²` for the core `Σ_T`, the
integral on the left over the capped surface. The cutoffs are those of the plane minus the single
center `1` (`TauCeti.exists_cutoff_puncturedPlaneHeight`). -/
private theorem exists_setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_capped
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 2 (uncurry (H q))) {L : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 1 u z)
    (hu₂ : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart one ζ))
    (hu₂_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)))
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    ∃ A T, ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄,
      ContDiffOn ℝ 2 η {z | Complex.equivRealProdCLM.symm z ≠ 1} →
      (∀ z ∈ {z : ℝ × ℝ | Complex.equivRealProdCLM.symm z ≠ 1},
        ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u η z = 0) →
      IntegrableOn (fun z ↦ ‖η z‖ ^ 2) {z | Complex.equivRealProdCLM.symm z ≠ 1} →
      ∫ z in {z | Complex.equivRealProdCLM.symm z ≠ 1}, ‖η z‖ ^ 2 ≤
        A * ∫ z in cappedCore c T, ‖η z‖ ^ 2 := by
  -- The constants: the adjoint estimate, the bound of `J` and the cutoffs, which are those of the
  -- plane minus the single center `1`.
  obtain ⟨C, -, T, hT, hest⟩ :=
    ω.exists_forall_le_mul_integral_floerLinearizationAdjoint_cappedExchangePerturbation_add hH
      hHs hL hc₀ hc₁ hX hx hnd hJe hJex hJeq hJeq_inf hJ hu hu₂ hu₂_inf hc hF hF_inf hux hux_inf hδ
      hδ_inf
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_capped (c := c)
    (fun q hq ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn)
    (fun q hq ↦ (hJe q hq).continuous) hJeq hJeq_inf
    (fun z hz ↦ ((hJ z hz).comp₂ contDiffAt_id (hu z hz)).continuousAt) hux hux_inf
  obtain ⟨M, hM⟩ := exists_cutoff_capped
  refine ⟨max 1 ((1 + B) ^ 2) * max C 0 * max 1 1, T + 1, fun η hη hD hηi ↦
    setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff ω
      isWeight_cappedCylindricalWeight.isOpen isWeight_cappedCylindricalWeight.pos hJ hu hB
      (measurable_puncturedPlaneHeight _) hM
      (isCompact_cappedCore c (T + 1)).measurableSet
      (fun z hz ↦ mem_cappedDomain.1 (cappedCore_subset c (T + 1) hz))
      (fun z hz ↦ puncturedPlaneHeight_le_of_mem_cappedCore hc₀ hz)
      (by positivity) (fun g hg hgc hgU ↦ ?_) hη hD hηi⟩
  -- The a priori estimate: `∫ ‖g‖² ≤ (1 + B)² (energies on the bands) + (energy on `Σ_T`)`, and
  -- these energies are at most `C (∫ ρ⁻¹ ‖D_u^* g‖² + ∫_{Σ_{T+1}} ‖g‖²)`.
  have hL2 := setIntegral_norm_sq_le_of_capped hc₀ hc₁ hJ hu hB (hg.of_le one_le_two) hgc hgU
    (T := T) (by linarith)
  have hest' := hest hg hgc hgU
  -- The adjoint estimate is stated on the cores `Σ_T`, written out as sets.
  rw [← cappedCore_eq_setOf, ← cappedCore_eq_setOf] at hest'
  have hIoi : MeasurableSet (Ioi T ×ˢ Icc (0 : ℝ) 1) := measurableSet_Ioi.prod measurableSet_Icc
  refine le_max_mul_max_mul_max_mul_add_of_le (C := C) hL2
    (add_nonneg (setIntegral_nonneg hIoi fun ζ _ ↦ sobolevDensity_nonneg _ ζ)
      (setIntegral_nonneg hIoi fun ζ _ ↦ sobolevDensity_nonneg _ ζ))
    (setIntegral_nonneg (isCompact_cappedCore c T).measurableSet
      fun z _ ↦ sobolevDensity_nonneg _ z) zero_le_one
    (integral_nonneg fun z ↦ by have := cappedCylindricalWeight_nonneg z; positivity)
    (setIntegral_nonneg (isCompact_cappedCore c (T + 1)).measurableSet fun z _ ↦ sq_nonneg _) ?_
  rw [one_mul]
  exact hest'


/-! ### The Fredholm property -/

/-- **The linearized operator along the input-exchange family capped at `0` is Fredholm.** Let `H_q`
be jointly `C⁴` period-one Hamiltonians, let `L > 4` and `c ∈ [0, 1]`, and let `K_c` be the member
`c` of the input-exchange family capped at `0`, `TauCeti.Floer.cappedExchangePerturbation H L c`,
with components `K_s`, `K_t`, on the capped surface `ℂ ∖ {1}`. Suppose that on the input end at `1`
and on the output end the positive end Hamiltonians `H'_q` have globally Lipschitz suspended vector
fields, and let `x_q` be orbits of `H'_q` starting at nondegenerate fixed points of the time-one
maps. Let `J` be almost complex structures on `ℂ ∖ {1}` that far out on these two ends, beyond a
height `R₁`, are `C²` families `J_q(t)` compatible along `x_q`: in the positive end chart `φ'_1` on
the input end and in the recentred end chart `c + φ'_∞` on the output end, where `K_c` is
`H_q(t) dt`. Let `u` and `J` along `u` be `C³` on `ℂ ∖ {1}`, with `J` compatible along `u` there,
let `u` solve the Floer equation for `(J, K_c)` beyond `R₁` on the two ends, and let its ends, read
in these end charts, converge uniformly to the orbits `x_q` while the slice defects tend uniformly
to zero. Then the realization `D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` of the linearized
Floer operator of `(J, K_c)`, for the cylindrical weight of the capped surface, is Fredholm. -/
theorem isFredholm_floerConformalSobolevOperator_cappedExchangePerturbation
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ∀ q, ContDiff ℝ 4 (uncurry (H q))) {L c : ℝ} (hL : 4 < L) (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Λ : Puncture → ℝ≥0}
    (hX : ∀ q (_ : q ≠ zero), LipschitzWith (Λ q)
      (ω.timeDependentHamiltonianSuspension (positiveEndHamiltonian H q)))
    {x : Puncture → ℝ → V}
    (hx : ∀ q, q ≠ zero → ∀ t, HasDerivAt (x q)
      (ω.hamiltonianVectorField (positiveEndHamiltonian H q t) (x q t)) t)
    (hnd : ∀ q (hq : q ≠ zero), IsNondegenerateFixedPt 𝓘(ℝ, V)
      (ω.timeDependentHamiltonianFlow (positiveEndHamiltonian H q) (hX q hq) 0 1) (x q 0))
    {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Je : Puncture → ℝ → V → AlmostComplexStructure V} {R₁ : ℝ}
    (hJe : ∀ q, q ≠ zero →
      ContDiff ℝ 2 fun p : ℝ × V ↦ (Je q p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJex : ∀ q, q ≠ zero → ∀ t, ω.Compatible (Je q t (x q t)))
    (hJeq : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart one ζ) = Je one ζ.2)
    (hJeq_inf : ∀ ζ : ℝ × ℝ, R₁ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je inf ζ.2)
    {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hc : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ω.Compatible (J z (u z)))
    (hF : ∀ z ∈ thricePuncturedSphereReal, R₁ ≤ (positiveEndCoord one z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J z (u z)) (ω.perturbedFDeriv
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
          Complex.I) u z : ℝ × ℝ →ₗ[ℝ] V))
    (hF_inf : ∀ z : ℝ × ℝ, R₁ ≤ (positiveEndCoord inf z).1 →
      IsComplexLinearMap (AlmostComplexStructure.product ℝ) (J (z + (c, 0)) (u (z + (c, 0))))
        (ω.perturbedFDeriv
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
          (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x
            Complex.I) u (z + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hux : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart one (s, t))) (x one) atTop
      (Icc 0 1))
    (hux_inf : TendstoUniformlyOn (fun s t ↦ u (positiveEndChart inf (s, t) + (c, 0))) (x inf)
      atTop (Icc 0 1))
    (hδ : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H one t))
        (u ∘ positiveEndChart one) (s, t)) 0 atTop (Icc 0 1))
    (hδ_inf : TendstoUniformlyOn (fun s t ↦ sliceDefect
      (fun t ↦ ω.hamiltonianVectorField (positiveEndHamiltonian H inf t))
        (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t)) 0 atTop (Icc 0 1)) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x 1)
      (fun z x ↦ cappedExchangePerturbation H L c (Complex.equivRealProdCLM.symm z) x Complex.I)
      u).IsFredholm := by
  have hHs₂ (q : Puncture) := (hHs q).of_le (by norm_num : (2 : WithTop ℕ∞) ≤ 4)
  have hJe₁ (q : Puncture) (hq : q ≠ zero) := (hJe q hq).of_le one_le_two
  have hJ₁ (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu₁ (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- Beyond the height `max R₁ 1` the two ends lie in the capped surface, so `u` is `C²` there.
  set R₂ := max R₁ 1
  have hR₂ : R₁ ≤ R₂ := le_max_left _ _
  have hu₂ (ζ : ℝ × ℝ) (_ : R₂ ≤ ζ.1) : ContDiffAt ℝ 2 u (positiveEndChart one ζ) :=
    (hu _ (by simpa [endCenter_one] using
      equivRealProdCLM_symm_positiveEndChart_ne_endCenter one ζ)).of_le (by norm_num)
  have hu₂_inf (ζ : ℝ × ℝ) (hζ : R₂ ≤ ζ.1) :
      ContDiffAt ℝ 2 u (positiveEndChart inf ζ + (c, 0)) :=
    (hu _ (equivRealProdCLM_symm_positiveEndChart_inf_add_ne_one hc₀ hc₁
      (by linarith [le_max_right R₁ 1]))).of_le (by norm_num)
  obtain ⟨A, T, hglob⟩ :=
    exists_setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_capped ω hH hHs₂ hL hc₀
      hc₁ hX hx hnd hJe hJex (fun ζ hζ ↦ hJeq ζ (hR₂.trans hζ))
      (fun ζ hζ ↦ hJeq_inf ζ (hR₂.trans hζ)) hJ₁ hu₁ hu₂ hu₂_inf hc
      (fun z hz hζ ↦ hF z hz (hR₂.trans hζ)) (fun z hζ ↦ hF_inf z (hR₂.trans hζ)) hux hux_inf hδ
      hδ_inf
  exact .of_finite_ker_of_isClosed_range_of_finite_orthogonal _
    (finiteDimensional_ker_floerConformalSobolevOperator_cappedExchangePerturbation ω hH hHs₂ hL
      hc₀ hc₁ hX hx hnd hJe₁ hJex hJeq hJeq_inf hJ₁ hu₁ hc hF hF_inf hux hux_inf hδ hδ_inf)
    (isClosed_range_floerConformalSobolevOperator_cappedExchangePerturbation ω hH hHs₂ hL hc₀ hc₁
      hX hx hnd hJe₁ hJex hJeq hJeq_inf hJ₁ hu₁ hc hF hF_inf hux hux_inf hδ hδ_inf)
    (finiteDimensional_orthogonal_range_floerConformalSobolevOperator_of_setIntegral_norm_sq_le ω
      isWeight_cappedCylindricalWeight hJ
      (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz (u z) 1)
      (fun z hz ↦ contDiffAt_uncurry_cappedExchangePerturbation hH hHs hL c hz (u z) Complex.I)
      hu hc
      (ω.memLp_floerConformalJetCoeff_cappedExchangePerturbation hH hHs₂ hL hc₀ hc₁
        (fun q hq ↦ (continuous_iff_continuousAt.2 fun t ↦ (hx q hq t).continuousAt).continuousOn)
        hJe₁ hJeq hJeq_inf hJ₁ hu₁ hF hF_inf hux hux_inf hδ hδ_inf)
      (isCompact_cappedCore c T) (fun z hz ↦ mem_cappedDomain.1 (cappedCore_subset c T hz)) hglob)

/-! ### The injectivity estimate kills the cokernel -/

/-- **The injectivity estimate of the formal adjoint kills the cokernel on the capped surface.**
Let `c ∈ [0, 1]`. Let `J` be `C³` and `K_s`, `K_t` be `C⁴` at the points `(z, u z)` along a map `u`
that is `C³` on the capped surface `ℂ ∖ {1}`, and let the coefficient field of the linearized
Floer operator `D_u` on the conformal jets of the cylindrical weight `ρ` of the capped surface be
essentially bounded there. Suppose that for some `T ≥ 0` the formal adjoint satisfies the
injectivity estimate `E_u(η) ≤ C ∫ ρ⁻¹ ‖D_u^* η‖²` for every `C²` covector field `η` with compact
support in the capped surface, where `E_u(η)` is the energy of the `(0, 1)`-forms
`η (ψ ·) ∘ (a' + b' J)` on the half-cylinders `s > T` of the charts
`ψ = TauCeti.Floer.cappedEndChart c e` of the input end and of the output end recentred at `c`,
plus the `W^{1,2}` energy of `η` on the core `Σ_T` (`TauCeti.Floer.cappedCore c T`). Then the
orthogonal complement of the range of the realization
`D_u : W^{1,2}_0(ℂ ∖ {1}, V) → L²(ℂ ∖ {1}, V)` is zero. -/
theorem orthogonal_range_floerConformalSobolevOperator_capped_eq_bot (ω : SymplecticForm V)
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    {Ks Kt : ℝ × ℝ → V → ℝ} {u : ℝ × ℝ → V}
    (hJ : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, u z))
    (hKs : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 4 (uncurry Ks) (z, u z))
    (hKt : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 4 (uncurry Kt) (z, u z))
    (hu : ∀ z, Complex.equivRealProdCLM.symm z ≠ 1 → ContDiffAt ℝ 3 u z)
    (hM : MemLp (ω.floerConformalJetCoeff cappedCylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict {z | Complex.equivRealProdCLM.symm z ≠ 1}))
    {T C : ℝ} (hT : 0 ≤ T)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ cappedDomain →
      (∑ e, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (cappedEndChart c e)
          (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) u η) ζ) +
        ∫ z in cappedCore c T, sobolevDensity η z ≤
      C * ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u η z‖ ^ 2) :
    (ω.floerConformalSobolevOperator {z | Complex.equivRealProdCLM.symm z ≠ 1}
      cappedCylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
      u).rangeᗮ = ⊥ := by
  have hU := isWeight_cappedCylindricalWeight.isOpen
  have hJ₁ (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hJ z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  have hu₁ (z : ℝ × ℝ) (hz : Complex.equivRealProdCLM.symm z ≠ 1) :=
    (hu z hz).of_le (by norm_num : (1 : WithTop ℕ∞) ≤ 3)
  -- The constants: a bound of `J` along `u` and the cutoffs.
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_memLp_floerConformalJetCoeff ω hU
    (fun z hz ↦ ((hJ₁ z hz).comp₂ contDiffAt_id (hu₁ z hz)).continuousAt.continuousWithinAt) hM
  obtain ⟨M, hcut⟩ := exists_cutoff_capped
  -- The a priori estimate: `∫ ‖g‖²` is at most `(1 + B)²` times the energies on the bands plus
  -- the energy on `Σ_T`, and these energies are at most `C ∫ ρ⁻¹ ‖D_u^* g‖²`.
  have hpri : ∀ ⦃g : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 g → HasCompactSupport g →
      tsupport g ⊆ {z | Complex.equivRealProdCLM.symm z ≠ 1} →
      ∫ z in {z | Complex.equivRealProdCLM.symm z ≠ 1}, ‖g z‖ ^ 2 ≤
        max 1 ((1 + B) ^ 2) * max C 0 * ((∫ z, (cappedCylindricalWeight z)⁻¹ *
          ‖ω.floerLinearizationAdjoint (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap)
            Ks Kt u g z‖ ^ 2) + ∫ z in (∅ : Set (ℝ × ℝ)), ‖g z‖ ^ 2) := by
    intro g hg hgc hgU
    have hL2 := setIntegral_norm_sq_le_of_capped hc₀ hc₁ hJ₁ hu₁ hB (hg.of_le one_le_two) hgc hgU
      hT
    have hest' := hest hg hgc fun z hz ↦ mem_cappedDomain.2 (hgU hz)
    simp only [Fintype.sum_bool, cappedEndChart_true, cappedEndChart_false] at hest'
    have hIoi : MeasurableSet (Ioi T ×ˢ Icc (0 : ℝ) 1) :=
      measurableSet_Ioi.prod measurableSet_Icc
    have h := le_max_mul_max_mul_max_mul_add_of_le (C := C) (k := 1)
      (W := ∫ z, (cappedCylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint
        (fun w y ↦ (J w y).toLinearMap.toContinuousLinearMap) Ks Kt u g z‖ ^ 2) hL2
      (add_nonneg (setIntegral_nonneg hIoi fun ζ _ ↦ sobolevDensity_nonneg _ ζ)
        (setIntegral_nonneg hIoi fun ζ _ ↦ sobolevDensity_nonneg _ ζ))
      (setIntegral_nonneg (isCompact_cappedCore c T).measurableSet
        fun z _ ↦ sobolevDensity_nonneg _ z) zero_le_one
      (integral_nonneg fun z ↦ by have := cappedCylindricalWeight_nonneg z; positivity)
      (le_refl (0 : ℝ)) (by rw [one_mul, add_zero]; exact hest')
    rw [Measure.restrict_empty, integral_zero_measure]
    simpa only [max_self, mul_one] using h
  refine ω.orthogonal_range_floerConformalSobolevOperator_eq_bot_of_setIntegral_norm_sq_nonpos
    isWeight_cappedCylindricalWeight hJ hKs hKt hu hM fun η hη hD hηi ↦ ?_
  -- Cutting `η` off along the height and applying the a priori estimate gives `∫ ‖η‖² ≤ 0`.
  have hle := ω.setIntegral_norm_sq_le_of_floerLinearizationAdjoint_eq_zero_of_cutoff hU
    isWeight_cappedCylindricalWeight.pos hJ₁ hu₁ hB (measurable_puncturedPlaneHeight _) hcut
    MeasurableSet.empty (empty_subset _) (N := 0) (fun z hz ↦ absurd hz (notMem_empty z))
    (by positivity) hpri hη hD hηi
  rwa [Measure.restrict_empty, integral_zero_measure, mul_zero] at hle

end TauCeti.SymplecticForm

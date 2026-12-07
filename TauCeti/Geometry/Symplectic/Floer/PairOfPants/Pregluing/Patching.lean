/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.Linearization.Adjoint
public import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev
public import TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Density
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.SpecialFunctions.SmoothTransition
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm
import TauCeti.MeasureTheory.Integral.Bochner.Set

/-!
# Patching the estimate of the formal adjoint along the pre-glued pair of pants

Let `u` be a Floer pair of pants on `S = ℂ ∖ {0, 1}`, in the real coordinates `ℝ × ℝ ≃ ℂ`, and let
`v` be a Floer cylinder breaking off its end `q` at an orbit `x`. Gluing the broken configuration
starts from the pre-glued pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`),
which is `u` up to the height `R - 1` of the end `q` and the translate of `v` beyond `R + 1`. The
Newton iteration that corrects `w_R` to a solution needs a right inverse of the linearized operator
along `w_R` whose norm does not depend on `R`. For regular `u` and `v` it comes from an injectivity
estimate for the formal adjoint `D^*_{w_R}` (`TauCeti.SymplecticForm.floerLinearizationAdjoint`)
with a constant independent of `R`, as for broken Floer cylinders in
`TauCeti.Geometry.Symplectic.Floer.Pregluing.Adjoint`.

The energy of a covector field `η` is read in a family `φ` of `C²` end charts: on each end `p` the
`W^{1,2}` energy beyond a height `T` of the `(0, 1)`-form `η'_p = η (φ p ·) ∘ (a' + b' J)`, `η`
read in the chart `φ p` (`TauCeti.Floer.covectorPullback`), and on the truncation `S_T` the
`W^{1,2}` energy of `η`. The chart of the glued end `q` is the positive end chart `φ'_q`, and every
chart reaches out along its own end. Examples are the positive end charts `φ'_p` themselves, as in
the semi-Fredholm estimate of the adjoint on the pair of pants
(`TauCeti.Geometry.Symplectic.Floer.PairOfPants.SemiFredholm`), and, for the input-exchange
family, the positive end charts of the input ends with the recentred chart of the output end. The
adjoint is measured by `∫ ρ⁻¹ ‖D^* η‖²` for the cylindrical weight `ρ`
(`TauCeti.Floer.cylindricalWeight`). This file patches the injectivity
estimate along `w_R` together from two pieces:

* **the near part**, where `w_R = u`, from the injectivity estimate for `D^*_u` on all of `S`,
  which expresses that `u` is regular;
* **the far part** of the end `q`, where `w_R` is close to the translate of `v`, from an estimate
  for covector fields supported in the part `±s > R / 2` of the end, which is a hypothesis here.

The covector field is cut as `η = f η + (1 - f) η` by a cutoff `f = ψ((±s - a) / (b - a))` of the
signed longitudinal coordinate `±s` of the end `q`, for the smooth transition function `ψ`, rising
from `0` to `1` on a neck `[a, b]`. The only error is `D^*(f η) - f D^* η`, where the adjoint
differentiates the cutoff (`TauCeti.SymplecticForm.floerLinearizationAdjoint_fun_smul`). Read at
`φ'_q(ζ)`, the derivative of `f` is `β' (a', b') / (a'² + b'²)` for the complex derivative
`a' + i b'` of `φ'_q` and the derivative `β'` of the cutoff in `s`, so the error is
`-(β' / det dφ'_q) η'_q(ζ)`. In `∫ ρ⁻¹ ‖·‖²` one Jacobian is absorbed by the change of variables
along `φ'_q`, and the other by `ρ⁻¹ ≤ |z - c_q|² ≤ det dφ'_q` for the center `c_q` of the end
(`TauCeti.Floer.inv_norm_sub_endCenter_sq_le_cylindricalWeight`). So the error is at most
`(M / (b - a))²` times the energy of `η`, where `M` is the supremum of `ψ'`, and a long neck
absorbs it.

## Main results

The energy `TauCeti.SymplecticForm.adjointEnergy` of a covector field, read in a family of end
charts with the truncation `S_T` as core, its splitting along a cutoff, the absorption of the error
of the cutoff at a long neck and the transfer of an estimate to a map that agrees near the support
are shared with the other domains in `TauCeti.Geometry.Symplectic.Floer.SemiFredholm.Patching`.
Here:

* `adjointEnergy_eq_setIntegral_of_tsupport_subset`: a covector field supported beyond a height of
  one end has the energy of its pullback to that end, when the other charts are positive end charts.

For the energy read in a family `φ` of end charts which is the positive end chart on the end `q`
and whose other charts reach out along their own ends, such as the positive end charts themselves
or, for the input-exchange family, the recentred chart of the output end:

* `sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`:
  if `w` agrees with `u` near the part `±s ≤ b` of `S`, `D^*_u` satisfies the injectivity estimate
  with constant `C₀`, `D^*_w` controls with constant `C₁` the end energy of covector fields
  supported in `±s > r`, and `8 (C₀ + C₁) M² ≤ (b - a)²` with `T ≤ r < a`, then `D^*_w` satisfies
  the injectivity estimate with constant `8 (C₀ + C₁)`.
* `eventually_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_preglueEnd`:
  for the pre-glued pair of pants, eventually in `R`, the estimate on the far part `±s > R / 2`
  with constant `C₁` gives the injectivity estimate along `w_R` with the constant `8 (C₀ + C₁)`,
  which does not depend on `R`.

The target is a symplectic vector space. The estimate on the far part, the Sobolev completion and
the right inverse along `w_R` are not treated here.

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
-/

public section

open Filter Function Set MeasureTheory TauCeti.ThricePuncturedSphere
open scoped Topology ENNReal

namespace TauCeti.SymplecticForm

open Floer

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-! ### The cutoff along the neck -/

/-- The cutoff `ψ((±s - a) / (b - a))` of the end `q`, for the smooth transition function `ψ` and
the signed longitudinal coordinate `±s` of the end: it is `0` where `±s ≤ a` and `1` where
`±s ≥ b`. -/
private noncomputable def gluingCutoff (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) : ℝ :=
  Real.smoothTransition (((positiveEndCoord q z).1 - a) / (b - a))

private theorem hasFDerivAt_gluingCutoff (q : Puncture) (a b : ℝ) {z : ℝ × ℝ}
    (hz : z ∈ thricePuncturedSphereReal) :
    HasFDerivAt (gluingCutoff q a b)
      (deriv Real.smoothTransition (((positiveEndCoord q z).1 - a) / (b - a)) •
        (b - a)⁻¹ • fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z) z := by
  have hs : HasFDerivAt (fun w ↦ (positiveEndCoord q w).1)
      (fderiv ℝ (fun w ↦ (positiveEndCoord q w).1) z) z :=
    ((contDiffAt_fst_positiveEndCoord_of_mem q hz (n := 1)).differentiableAt
      one_ne_zero).hasFDerivAt
  convert ((hs.sub_const a).mul_const (b - a)⁻¹).smoothTransition using 1
  · funext y
    simp only [gluingCutoff, div_eq_mul_inv]
  · simp only [div_eq_mul_inv]

private theorem contDiffOn_gluingCutoff (q : Puncture) (a b : ℝ) {n : ℕ∞} :
    ContDiffOn ℝ n (gluingCutoff q a b) thricePuncturedSphereReal := fun z hz ↦
  (Real.smoothTransition.contDiff.contDiffAt.comp z (((contDiffAt_fst_positiveEndCoord_of_mem q
    hz).sub contDiffAt_const).div_const _)).contDiffWithinAt

private theorem gluingCutoff_mem_Icc (q : Puncture) (a b : ℝ) (z : ℝ × ℝ) :
    gluingCutoff q a b z ∈ Icc 0 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private theorem gluingCutoff_eq_zero {q : Puncture} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : (positiveEndCoord q z).1 ≤ a) : gluingCutoff q a b z = 0 :=
  Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))

private theorem gluingCutoff_eq_one {q : Puncture} {a b : ℝ} (hab : a < b) {z : ℝ × ℝ}
    (h : b ≤ (positiveEndCoord q z).1) : gluingCutoff q a b z = 1 :=
  Real.smoothTransition.one_of_one_le ((one_le_div (by linarith)).2 (by linarith))

/-- Off the neck `a < ±s < b` of the end `q`, the cutoff has derivative zero on `S`. -/
private theorem fderiv_gluingCutoff_eq_zero {q : Puncture} {a b : ℝ} (hab : a < b)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (h : (positiveEndCoord q z).1 ∉ Ioo a b) : fderiv ℝ (gluingCutoff q a b) z = 0 := by
  rw [(hasFDerivAt_gluingCutoff q a b hz).fderiv]
  rw [mem_Ioo, not_and_or, not_lt, not_lt] at h
  rcases h with h | h
  · rw [Real.smoothTransition.deriv_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)), zero_smul]
  · rw [Real.smoothTransition.deriv_of_one_le
      ((one_le_div (sub_pos.2 hab)).2 (sub_le_sub_right h a)), zero_smul]

/-- Off the image of the neck `[a, b] × [0, 1)` under the positive end chart of `q`, the cutoff has
derivative zero on `S`. -/
private theorem fderiv_gluingCutoff_eq_zero_of_notMem_image {q : Puncture} {a b : ℝ} (hab : a < b)
    {z : ℝ × ℝ} (hz : z ∈ thricePuncturedSphereReal)
    (hz' : z ∉ positiveEndChart q '' (Icc a b ×ˢ Ico 0 1)) :
    fderiv ℝ (gluingCutoff q a b) z = 0 :=
  fderiv_gluingCutoff_eq_zero hab hz fun h ↦ hz'
    ⟨endBandCoord q z, ⟨by rw [endBandCoord_apply]; exact ⟨h.1.le, h.2.le⟩,
      (endBandCoord_mem q z).2⟩,
      positiveEndChart_endBandCoord q
        (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q)⟩

/-- The cutoff read in the positive end chart of `q` is a function of `s` alone. -/
private theorem gluingCutoff_comp_positiveEndChart (q : Puncture) (a b : ℝ) :
    gluingCutoff q a b ∘ positiveEndChart q =
      fun ζ ↦ Real.smoothTransition ((ζ.1 - a) / (b - a)) := by
  funext ζ
  simp [gluingCutoff, fst_positiveEndCoord_positiveEndChart]

/-! ### The error of the cutoff -/

/-- In the positive end chart of `q`, the inverse of the cylindrical weight is at most the Jacobian
of the chart: `ρ⁻¹ ≤ |z - c_q|²` for the center `c_q` of the end, and
`det dφ'_q = 4π² |z - c_q|²`. -/
private theorem inv_cylindricalWeight_le_det_fderiv_positiveEndChart (q : Puncture)
    (ζ : ℝ × ℝ) :
    (cylindricalWeight (positiveEndChart q ζ))⁻¹ ≤ (fderiv ℝ (positiveEndChart q) ζ).det := by
  set c := ‖Complex.equivRealProdCLM.symm (positiveEndChart q ζ) - q.endCenter‖
  have hc : 0 < c :=
    norm_pos_iff.2 (sub_ne_zero.2 (equivRealProdCLM_symm_positiveEndChart_ne_endCenter q ζ))
  refine (inv_le_of_inv_le₀ (by positivity)
    (inv_norm_sub_endCenter_sq_le_cylindricalWeight q _)).trans ?_
  rw [det_fderiv_positiveEndChart q ζ]
  exact le_mul_of_one_le_left (sq_nonneg c) (by nlinarith [Real.two_le_pi])

/-! ### The patched estimate -/

omit [FiniteDimensional ℝ V] in
/-- **A field beyond a height of one end only sees that end.** Let `φ` be a family of end charts
that is the positive end chart on every end other than `q`. A covector field supported beyond the
height `T ≥ 0` of the end `q` vanishes on the truncation `S_T` and, read in `φ`, on the other ends
beyond the height `0`, so its energy is that of its pullback to the chart `φ q` beyond the
height `T`. -/
theorem adjointEnergy_eq_setIntegral_of_tsupport_subset {φ : Puncture → ℝ × ℝ → ℝ × ℝ}
    {q : Puncture} (hφ : ∀ q' ≠ q, φ q' = positiveEndChart q') (J : ℝ × ℝ → V → V →L[ℝ] V)
    (w : ℝ × ℝ → V) {T : ℝ} (hT : 0 ≤ T) {θ : ℝ × ℝ → V →L[ℝ] ℝ}
    (hθS : ∀ z ∈ tsupport θ, T < (positiveEndCoord q z).1) :
    adjointEnergy φ (Complex.equivRealProdCLM.symm ⁻¹' truncation T) J w T θ =
      ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity (covectorPullback (φ q) J w θ) ζ :=
  adjointEnergy_eq_setIntegral_of_forall_notMem_tsupport (φ := φ) J w hT q
    (fun z hz h ↦ by linarith [hθS z h, (mem_preimage_truncation_iff.1 hz).2 q])
    fun q' hq' ζ hζ h ↦ by
      rw [hφ q' hq'] at h
      have := fst_positiveEndCoord_nonpos_of_ne hq' (z := positiveEndChart q' ζ)
        (by rwa [fst_positiveEndCoord_positiveEndChart])
      linarith [hθS _ h]

omit [FiniteDimensional ℝ V] in
/-- **The far piece only sees one end.** Let `φ` be a family of end charts which is the positive
end chart `φ'_q` on the end `q` and whose other charts reach, at `ζ` with `ζ.1 > 0`, at least the
height `ζ.1` of their own ends. A covector field supported in the part `±s > r` of the end `q`, with
`0 ≤ T ≤ r`, has at most the energy of its pullback to the end `q` beyond the height `0`. -/
private theorem adjointEnergy_le_of_tsupport_subset {φ : Puncture → ℝ × ℝ → ℝ × ℝ}
    {J : ℝ × ℝ → V → V →L[ℝ] V} {w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (q : Puncture)
    (hφe : ∀ p, ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ζ.1 ≤ (positiveEndCoord p (φ p ζ)).1)
    (hφq : φ q = positiveEndChart q) {T r : ℝ}
    (hT : 0 ≤ T) (hTr : T ≤ r) {θ : ℝ × ℝ → V →L[ℝ] ℝ} (hθ : ContDiff ℝ 1 θ)
    (hθc : HasCompactSupport θ)
    (hθS : tsupport θ ⊆ {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1}) :
    adjointEnergy φ (Complex.equivRealProdCLM.symm ⁻¹' truncation T) J w T θ ≤
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
      sobolevDensity (covectorPullback (positiveEndChart q) J w θ) ζ := by
  -- The other charts land beyond the height `0` of their own ends, where the end `q` is below `0`.
  rw [adjointEnergy_eq_setIntegral_of_forall_notMem_tsupport (φ := φ) J w hT q
    (fun z hz h ↦ by linarith [(hθS h).2, (mem_preimage_truncation_iff.1 hz).2 q])
    (fun p hp ζ hζ h ↦ by
      linarith [(hθS h).2, fst_positiveEndCoord_nonpos_of_ne hp (hζ.trans_le (hφe p ζ hζ))]),
    hφq]
  exact setIntegral_mono_set
    (integrableOn_sobolevDensity_covectorPullback_of_le_fst_positiveEndCoord hJ hw hθ hθc
      (fun z hz ↦ (hθS hz).1) (contDiff_positiveEndChart q 2)
      (fun ζ _ ↦ (fst_positiveEndCoord_positiveEndChart q ζ).ge) 0)
    (ae_of_all _ fun _ ↦ sobolevDensity_nonneg _ _)
    (ae_of_all _ fun _ hx ↦ prod_mono (Ioi_subset_Ioi hT) subset_rfl hx)

omit [FiniteDimensional ℝ V] in
/-- The far piece `f η` is supported where `±s > r` on the end `q`, for `r < a`. -/
private theorem tsupport_gluingCutoff_smul_subset {q : Puncture} {r a b : ℝ} (hra : r < a)
    (hab : a < b) {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    tsupport (fun z ↦ gluingCutoff q a b z • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, lt_of_not_ge fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord_of_mem q hzS (n := 0)).continuousAt.eventually
    (Iio_mem_nhds (h.trans_lt hra))] with y hy
  simp [gluingCutoff_eq_zero hab (le_of_lt hy)]

omit [FiniteDimensional ℝ V] in
/-- The near piece `(1 - f) η` is supported where `±s ≤ b` on the end `q`. -/
private theorem tsupport_one_sub_gluingCutoff_smul_subset {q : Puncture} {a b : ℝ} (hab : a < b)
    {η : ℝ × ℝ → V →L[ℝ] ℝ} (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    tsupport (fun z ↦ (1 - gluingCutoff q a b z) • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ (positiveEndCoord q z).1 ≤ b} := by
  intro z hz
  have hzS := hηS (tsupport_smul_subset_right _ _ hz)
  refine ⟨hzS, le_of_not_gt fun h ↦ notMem_tsupport_iff_eventuallyEq.2 ?_ hz⟩
  filter_upwards [(contDiffAt_fst_positiveEndCoord_of_mem q hzS (n := 0)).continuousAt.eventually
    (Ioi_mem_nhds h)] with y hy
  simp [gluingCutoff_eq_one hab (le_of_lt hy)]

/-- **Patching the estimate of the formal adjoint at a long neck.** Let `(J, K_s, K_t)` be data on
`S = ℂ ∖ {0, 1}` with `J` `C¹` and `K_s`, `K_t` `C²` along a map `w` that is `C¹` on `S`, and let
`u` be a map that agrees with `w` near every point of `S` whose signed longitudinal coordinate
`±s` on the end `q` is at most `b`. Let `φ` be a family of `C²` end charts in which the energy is
read: the positive end chart `φ'_q` on the end `q`, and on every end `p` a chart reaching, at `ζ`
with `ζ.1 > 0`, at least the height `ζ.1` of the end `p`, such as the positive end charts
themselves or the recentred charts of the output end of the input-exchange family. Suppose that

* **along `u`** the formal adjoint satisfies the injectivity estimate
  `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` for every `C²` covector field `η` with compact support in `S`,
  where `E_u(η)` is the energy of `η` read in the charts `φ p` beyond the height `T` as the
  `(0, 1)`-forms `η' = η (φ p ·) ∘ (a' + b' J)` (`TauCeti.Floer.covectorPullback`), plus the energy
  of `η` on the truncation `S_T`, and `ρ` is the cylindrical weight;
* **along `w`, far out on the end `q`**, every such `η` supported in the part `±s > r` of the end
  satisfies `∫_{(0, ∞) × [0, 1]} (‖∂s η'‖² + ‖∂t η'‖² + ‖η'‖²) ≤ C₁ ∫ ρ⁻¹ ‖D^*_w η‖²`.

If `0 ≤ T ≤ r < a < b` and the neck `[a, b]` is long, `8 (C₀ + C₁) M² ≤ (b - a)²` for the
supremum `M` of the derivative of the smooth transition function, then `D^*_w` satisfies the
injectivity estimate `E_w(η) ≤ 8 (C₀ + C₁) ∫ ρ⁻¹ ‖D^*_w η‖²` on all of `S`. -/
theorem sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    {u w : ℝ × ℝ → V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 (uncurry J) (z, w z))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Ks) (z, w z))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 2 (uncurry Kt) (z, w z))
    (hw : ∀ z ∈ thricePuncturedSphereReal, ContDiffAt ℝ 1 w z) (q : Puncture)
    {φ : Puncture → ℝ × ℝ → ℝ × ℝ} (hφ : ∀ p, ContDiff ℝ 2 (φ p))
    (hφe : ∀ p, ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ζ.1 ≤ (positiveEndCoord p (φ p ζ)).1)
    (hφq : φ q = positiveEndChart q)
    {T r a b C₀ C₁ : ℝ} (hT : 0 ≤ T) (hTr : T ≤ r) (hra : r < a) (hab : a < b)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁)
    (hneck : 8 * (C₀ + C₁) * (⨆ s, deriv Real.smoothTransition s) ^ 2 ≤ (b - a) ^ 2)
    (hwu : ∀ z ∈ thricePuncturedSphereReal, (positiveEndCoord q z).1 ≤ b → w =ᶠ[𝓝 z] u)
    (hu : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (φ p) J u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2)
    (hfar : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1} →
      ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (positiveEndChart q) J w η) ζ ≤
        C₁ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2)
    ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄ (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η)
    (hηS : tsupport η ⊆ thricePuncturedSphereReal) :
    (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
        sobolevDensity (covectorPullback (φ p) J w η) ζ) +
      ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
    8 * (C₀ + C₁) *
      ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt w η z‖ ^ 2 := by
  -- The left side is the energy `TauCeti.SymplecticForm.adjointEnergy` of `η` by definition.
  rw [← adjointEnergy_def]
  have ha : 0 < a := hT.trans_lt (hTr.trans_lt hra)
  set f := gluingCutoff q a b
  have hf : ContDiffOn ℝ 2 f thricePuncturedSphereReal := contDiffOn_gluingCutoff q a b
  have hc (g : ℝ × ℝ → ℝ) : HasCompactSupport (fun z ↦ g z • η z) :=
    hηc.mono' ((subset_tsupport _).trans (tsupport_smul_subset_right _ _))
  -- The far piece `f η` only sees the end `q` beyond the height `r`.
  have hfarS : tsupport (fun z ↦ f z • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ r < (positiveEndCoord q z).1} :=
    tsupport_gluingCutoff_smul_subset hra hab hηS
  have h₁ : ContDiff ℝ 2 fun z ↦ f z • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right hf hη.contDiffOn
      isOpen_thricePuncturedSphereReal hηS
  -- The near piece `(1 - f) η` lives where `±s ≤ b`, where `w = u`.
  have hnearS : tsupport (fun z ↦ (1 - f z) • η z) ⊆
      {z | z ∈ thricePuncturedSphereReal ∧ (positiveEndCoord q z).1 ≤ b} :=
    tsupport_one_sub_gluingCutoff_smul_subset hab hηS
  have h₂ : ContDiff ℝ 2 fun z ↦ (1 - f z) • η z :=
    (ContinuousLinearMap.lsmul ℝ ℝ).contDiff_of_tsupport_subset_right
      (contDiffOn_const.sub hf) hη.contDiffOn isOpen_thricePuncturedSphereReal hηS
  have hnear := adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    φ (Complex.equivRealProdCLM.symm ⁻¹' truncation T) J Ks Kt
    (fun z ↦ (cylindricalWeight z)⁻¹) T C₀ (fun z hz ↦ hwu z (hnearS hz).1 (hnearS hz).2)
    ((adjointEnergy_def ..).trans_le (hu h₂ (hc _) fun z hz ↦ (hnearS hz).1))
  have hψS (ζ : ℝ × ℝ) (hζ : ζ ∈ Icc a b ×ˢ Ico (0 : ℝ) 1) :
      positiveEndChart q ζ ∈ thricePuncturedSphereReal :=
    positiveEndChart_mem_thricePuncturedSphereReal (ha.trans_le hζ.1.1)
  exact adjointEnergy_le_mul_integral_floerLinearizationAdjoint_of_cutoff ω
    isOpen_thricePuncturedSphereReal hJ hKs hKt hw continuousOn_inv_cylindricalWeight
    (fun z ↦ inv_nonneg.2 (cylindricalWeight_nonneg z)) hφ
    (isCompact_preimage_truncation T)
    (fun p _ hθ hθc hθS ↦ integrableOn_sobolevDensity_covectorPullback_of_le_fst_positiveEndCoord
      hJ hw hθ hθc hθS (hφ p) (hφe p) T)
    hφq (hTr.trans_lt hra) hab hC₀
    hC₁ hneck ((injOn_positiveEndChart q 0).mono (prod_mono (subset_univ _) (by norm_num))) hψS
    (fun ζ _ ↦ isComplexLinearMap_fderiv_positiveEndChart q ζ)
    (fun ζ hζ ↦ inv_pos.2 (isWeight_cylindricalWeight.pos _ (hψS ζ hζ)))
    (fun ζ _ ↦ inv_cylindricalWeight_le_det_fderiv_positiveEndChart q ζ) (hf.of_le one_le_two)
    (fun z _ ↦ gluingCutoff_mem_Icc q a b z) (gluingCutoff_comp_positiveEndChart q a b)
    (fun z hz hz' ↦ fderiv_gluingCutoff_eq_zero_of_notMem_image hab hz hz') (hη.of_le one_le_two)
    hηc hηS
    ((adjointEnergy_le_of_tsupport_subset hJ hw q hφe hφq hT hTr (h₁.of_le one_le_two) (hc f)
      hfarS).trans (hfar h₁ (hc f) hfarS)) hnear

/-- **The estimate of the formal adjoint along the pre-glued pair of pants, from its far part.**
Let `(J, K_s, K_t)` be data on `S = ℂ ∖ {0, 1}` with `J` `C¹` and `K_s`, `K_t` `C²` on `S × V`.
Let `u` be `C¹` on `S`, and let `x` and `v` be a `C¹` loop and a `C¹` cylinder of period one in
`t`, so that the pre-glued pair of pants `w_R = preglueEnd q x u v R` (`TauCeti.Floer.preglueEnd`)
is `u` up to the height `R - 1` of the end `q` and the translate of `v` beyond `R + 1`. Suppose that
the formal adjoint `D^*_u` satisfies the injectivity estimate `E_u(η) ≤ C₀ ∫ ρ⁻¹ ‖D^*_u η‖²` of
`sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq`, the
regularity of `u`, with its energy read in a family `φ` of end charts as there. Then for every
`C₁ ≥ 0` and every large gluing parameter `R`: if `D^*_{w_R}` controls, with the constant `C₁`, the
energy in the end chart of covector fields supported in the part `±s > R / 2` of the end `q`, then
`D^*_{w_R}` satisfies the injectivity estimate on all of `S` with the constant `8 (C₀ + C₁)`, which
does not depend on `R`.

The neck of the cutoff is `[R / 2 + 1, R - 2]`, below the height `R - 1` up to which `w_R = u`. -/
theorem
  eventually_sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_preglueEnd
    (ω : SymplecticForm V) {J : ℝ × ℝ → V → V →L[ℝ] V} {Ks Kt : ℝ × ℝ → V → ℝ}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (q : Puncture) {φ : Puncture → ℝ × ℝ → ℝ × ℝ} (hφ : ∀ p, ContDiff ℝ 2 (φ p))
    (hφe : ∀ p, ∀ ζ : ℝ × ℝ, 0 < ζ.1 → ζ.1 ≤ (positiveEndCoord p (φ p ζ)).1)
    (hφq : φ q = positiveEndChart q) {x : ℝ → V} {u v : ℝ × ℝ → V} (hx : ContDiff ℝ 1 x)
    (hxp : Periodic x 1) (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {T C₀ C₁ : ℝ} (hT : 0 ≤ T) (hC₀ : 0 ≤ C₀)
    (hC₁ : 0 ≤ C₁)
    (hest : ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
      tsupport η ⊆ thricePuncturedSphereReal →
      (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1,
          sobolevDensity (covectorPullback (φ p) J u η) ζ) +
        ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
      C₀ * ∫ z, (cylindricalWeight z)⁻¹ * ‖ω.floerLinearizationAdjoint J Ks Kt u η z‖ ^ 2) :
    ∀ᶠ R in atTop,
      (∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
        tsupport η ⊆ {z | z ∈ thricePuncturedSphereReal ∧ R / 2 < (positiveEndCoord q z).1} →
        ∫ ζ in Ioi 0 ×ˢ Icc (0 : ℝ) 1, sobolevDensity
            (covectorPullback (positiveEndChart q) J (preglueEnd q x u v R) η) ζ ≤
          C₁ * ∫ z, (cylindricalWeight z)⁻¹ *
            ‖ω.floerLinearizationAdjoint J Ks Kt (preglueEnd q x u v R) η z‖ ^ 2) →
      ∀ ⦃η : ℝ × ℝ → V →L[ℝ] ℝ⦄, ContDiff ℝ 2 η → HasCompactSupport η →
        tsupport η ⊆ thricePuncturedSphereReal →
        (∑ p, ∫ ζ in Ioi T ×ˢ Icc (0 : ℝ) 1, sobolevDensity
            (covectorPullback (φ p) J (preglueEnd q x u v R) η) ζ) +
          ∫ z in Complex.equivRealProdCLM.symm ⁻¹' truncation T, sobolevDensity η z ≤
        8 * (C₀ + C₁) * ∫ z, (cylindricalWeight z)⁻¹ *
          ‖ω.floerLinearizationAdjoint J Ks Kt (preglueEnd q x u v R) η z‖ ^ 2 := by
  set M := ⨆ s, deriv Real.smoothTransition s
  have hM : 0 ≤ M := Real.smoothTransition.iSup_deriv_nonneg
  filter_upwards [eventually_ge_atTop (max (max (2 * T) 7) (2 * (√(8 * (C₀ + C₁)) * M) + 6))]
    with R hR hfar η hη hηc hηS
  have hRT : 2 * T ≤ R := ((le_max_left _ _).trans (le_max_left _ _)).trans hR
  have hR7 : 7 ≤ R := ((le_max_right _ _).trans (le_max_left _ _)).trans hR
  have hRM : 2 * (√(8 * (C₀ + C₁)) * M) + 6 ≤ R := (le_max_right _ _).trans hR
  have hw := contDiffOn_preglueEnd (n := 1) (q := q) (R := R) hx hxp hu hv hvp (by linarith)
  -- The neck `[R / 2 + 1, R - 2]` of length `R / 2 - 3` is long enough.
  have hneck : 8 * (C₀ + C₁) * M ^ 2 ≤ (R - 2 - (R / 2 + 1)) ^ 2 :=
    calc 8 * (C₀ + C₁) * M ^ 2 = (√(8 * (C₀ + C₁)) * M) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ (R - 2 - (R / 2 + 1)) ^ 2 := pow_le_pow_left₀ (by positivity) (by linarith) 2
  exact sum_setIntegral_add_setIntegral_le_mul_integral_floerLinearizationAdjoint_of_eventuallyEq ω
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _)
    (fun z hz ↦ hw.contDiffAt (isOpen_thricePuncturedSphereReal.mem_nhds hz)) q hφ hφe hφq hT
    (by linarith) (by linarith) (by linarith) hC₀ hC₁ hneck
    (fun z hz h ↦ preglueEnd_eventuallyEq_of_lt
      (Puncture.ne_endCenter (mem_thricePuncturedSphereReal_iff.1 hz) q) (by linarith))
    hest hfar hη hηc hηS

end TauCeti.SymplecticForm

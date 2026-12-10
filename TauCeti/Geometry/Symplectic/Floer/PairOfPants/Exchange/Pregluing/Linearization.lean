/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal.BandChart.Translate
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Pregluing.Affine
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Pregluing.Linearization
import TauCeti.Analysis.Fredholm.Criteria
import TauCeti.Analysis.Normed.Operator.Surjective
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.End.Chart.Output
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Energy.Recentring
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.Sobolev.Restriction
import TauCeti.MeasureTheory.Group.Measure

/-!
# Linear gluing along the pair of pants pre-glued at a recentred output end

Graded commutativity of the pair-of-pants product counts the members of the input-exchange family
`K_c = TauCeti.Floer.exchangePerturbation H c`, `0 ≤ c ≤ 1`, on `S = ℂ ∖ {0, 1}`, in the real
coordinates `ℝ × ℝ ≃ ℂ`. Far out on the output end, `K_c` is `H_∞(t) dt` in the end chart
`φ_c(ζ) = φ'_∞(ζ) + (c, 0)` recentred at `c`. Let `u` solve the Floer equation there and converge
along the recentred output end to an orbit `x`, and let `v` be a Floer cylinder breaking off there.
Gluing the broken configuration starts from the map `w_R = preglueAffineEnd c 1 ∞ x u v R`
pre-glued at the recentred output end (`TauCeti.Floer.preglueAffineEnd`), which is `u` up to the
height `R - 1` of the recentred end and the translate `v(s - 2R, t)` beyond `R + 1`. The Newton
iteration that corrects `w_R` to a solution needs a right inverse of the linearized operator
`D_{w_R} : W^{1,2}_0(S) → L²(S)` of the cylindrical weight whose norm does not depend on `R`.

This file proves that if `D_u` and the linearized operator `D_v` of the end datum along `v` have
bounded right inverses, then so does `D_{w_R}` for every large `R`, with a bound independent of `R`
(`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd` in the
namespace `TauCeti.SymplecticForm`). It also proves that the Fredholm index is additive: if `D_u`
and `D_v` are Fredholm, then so is `D_{w_R}` for every large `R`, and
`ind D_{w_R} = ind D_u + ind D_v`
(`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd` in the same
namespace). When `D_u` and `D_v` have bounded right inverses and finite-dimensional kernels,
`dim ker D_{w_R} = dim ker D_u + dim ker D_v`
(`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueAffineEnd` in
the same namespace), the kernel count that the nonlinear gluing at this end needs. These are the
counterparts for a recentred output end of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueEnd`,
`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd` and
`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`, in the same
namespace. They are derived from the gluing estimates behind them,
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued` in the same namespace, and
the linear gluing estimate and index additivity for a cylinder glued into an end with a band chart,
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing` and
`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`.

* **The recentred band chart.** The recentred end chart is the conformal band chart of the
  standard output end moved by `(c, 0)` (`TauCeti.ConformalBandChart.translate`). The linear gluing
  estimate and the index additivity for a cylinder glued into an end with a band chart apply to it,
  with the transfer along it cut off below the height `1` of the recentred end
  (`TauCeti.Floer.recentredFarEndTransfer`). The index additivity also needs that the chart leaves
  every compact set and that its conformal scale times the square root of the weight is at least
  `1` far out; both follow from the standard output end, where `‖φ'_∞(s, t)‖ = 2 e^{2πs}` and that
  product is at least `2π`, since the weight and its translate by `(c, 0)` have a ratio tending to
  `1`. The kernel of the linearized operator along `w_R` is identified in
  `TauCeti.Geometry.Symplectic.Floer.PairOfPants.Exchange.Pregluing.Kernel`.
* **Reading the data in the standard chart.** The cut-off translation `ψ = Φ_c`
  (`TauCeti.Floer.exchangeMap`) maps `S` to itself, is the identity near the punctures `0`, `1` and
  the translation by `(c, 0)` far out on the output end. The data, `u` and the pre-glued map read
  through `ψ` are therefore pair-of-pants data, a solution far out on the standard output end and
  the pre-glued pair of pants of `u ∘ ψ` there, to which the gluing estimates of the pre-glued pair
  of pants apply
  (`TauCeti.SymplecticForm.exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued`).
* **The weight.** The weight `ρ` enters the coefficient field on conformal jets only through the
  factor `ρ^(-1/2)` of its zeroth-order part, and the jet coefficient of the transfer only through
  the factor `√ρ` of the value of a jet, so the coefficient field read along a chart does not depend
  on the weight
  (`firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq` in the namespace
  `TauCeti.ConformalBandChart`). Read in the recentred chart, the data are thus exactly the data
  read through `ψ` in the standard chart. Off the chart, translating the data changes their
  coefficient field only through the ratio of the weights
  (`norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le` in the namespace
  `TauCeti.SymplecticForm`), which tends to `1` far out
  (`TauCeti.Floer.tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add`).

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Chapter 10,
  on the uniformly bounded right inverses of glued Cauchy–Riemann operators.
* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on gluing Floer cylinders to the ends of a pair of pants and the family
  behind the commutativity of the product.
-/

public section

open Set Function Filter Topology MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open TauCeti.Complex (realChart realChart_ofReal_add_one_mul)
open scoped ENNReal NNReal

namespace TauCeti

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

namespace Floer

/-! ### The cylindrical weight far out -/

/-- Far out on the output end, the cylindrical weight and its translate by `(c, 0)` have a ratio
within `ε` of `1`. -/
private theorem exists_forall_abs_one_sub_sqrt_cylindricalWeight_div_le (c : ℝ) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ T : ℝ, ∀ z : ℝ × ℝ, Complex.equivRealProdCLM.symm z ≠ 0 → T < (positiveEndCoord inf z).1 →
      |1 - √(cylindricalWeight z) / √(cylindricalWeight (z + (c, 0)))| ≤ ε := by
  have hev := Metric.tendsto_nhds.1
    (tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add (c, 0)) ε hε
  obtain ⟨K, hK, hKs⟩ := (Filter.hasBasis_cocompact.eventually_iff).1 hev
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn
    (Complex.equivRealProdCLM.symm.continuous.continuousOn (s := K))
  refine ⟨r, fun z hz0 hz ↦ ?_⟩
  have hrz : r < ‖Complex.equivRealProdCLM.symm z‖ := by
    have h := (lt_fst_positiveEndCoord_inf_iff hz0).1 hz
    rcases le_or_gt r 0 with hr0 | hr0
    · linarith [Real.exp_pos (2 * Real.pi * r)]
    · nlinarith [Real.add_one_le_exp (2 * Real.pi * r), Real.two_le_pi]
  have hz := hKs fun hzK ↦ (hr z hzK).not_gt hrz
  rw [Real.dist_eq, abs_sub_comm] at hz
  exact hz.le

/-- An almost everywhere statement on `S` holds almost everywhere on `S` at the translates
`z - (c, 0)` that lie in `S`. -/
private theorem ae_restrict_sub_of_ae_restrict {P : ℝ × ℝ → Prop} (c : ℝ)
    (h : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, P z) :
    ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      z - (c, 0) ∈ thricePuncturedSphereReal → P (z - (c, 0)) := by
  have h₁ := (ae_restrict_iff' isOpen_thricePuncturedSphereReal.measurableSet).1 h
  exact ae_restrict_of_ae
    ((measurePreserving_sub_right (volume : Measure (ℝ × ℝ)) (c, 0)).quasiMeasurePreserving.ae h₁)


/-! ### Reading data through the cut-off translation -/

section Data

variable [FiniteDimensional ℝ V]

/-- Data and a map read through the cut-off translation `ψ = Φ_c`, `|c| ≤ 1`, have a coefficient
field on conformal jets continuous on `S` when the data are smooth on `S` and the map is `C¹`. -/
private theorem continuousOn_floerConformalJetCoeff_comp_exchangeMap (ω : SymplecticForm V)
    {c : ℝ} (hc : |c| ≤ 1) {J : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) :
    ContinuousOn (ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
      (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c))
      thricePuncturedSphereReal := by
  have hψS (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      exchangeMap c z ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hc z).2 hz
  exact ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (fun z hz ↦ contDiffAt_comp_exchangeMap_prod (hJ _ (hψS z hz) _))
    (fun z hz ↦ contDiffAt_comp_exchangeMap_prod (hKs _ (hψS z hz) _))
    (fun z hz ↦ contDiffAt_comp_exchangeMap_prod (hKt _ (hψS z hz) _))
    (hu.comp (contDiff_exchangeMap c).contDiffOn hψS)

/-- Off the disc `|z| ≤ 8`, where the cut-off translation `ψ = Φ_c`, `0 ≤ c ≤ 1`, is the translation
by `(c, 0)`, the point `z + (c, 0)` lies in `S`, and wherever the ratio `√ρ(z + (c, 0)) / √ρ(z)` is
within `1` of `1` the coefficient field of the data read through `ψ` at `z` is at most twice that
of the data at `z + (c, 0)`. -/
private theorem norm_floerConformalJetCoeff_comp_exchangeMap_le_two_mul (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) (u : ℝ × ℝ → V) {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) {z : ℝ × ℝ} (h8 : 8 < ‖Complex.equivRealProdCLM.symm z‖)
    (hr : |1 - √(cylindricalWeight (z + (c, 0))) / √(cylindricalWeight z)| ≤ 1) :
    z + (c, 0) ∈ thricePuncturedSphereReal ∧
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
        2 * ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u (z + (c, 0))‖ := by
  have hzc : z + (c, 0) ∈ thricePuncturedSphereReal := by
    refine mem_thricePuncturedSphereReal_of_two_le_norm ?_
    have h := norm_sub_norm_le (Complex.equivRealProdCLM.symm z) (-(c : ℂ))
    rw [sub_neg_eq_add, norm_neg, Complex.norm_real, Real.norm_of_nonneg hc₀] at h
    rw [TauCeti.Complex.equivRealProdCLM_symm_add_prodMk_zero]
    linarith
  refine ⟨hzc, ?_⟩
  have hψ := exchangeMap_eventuallyEq_add (c := c) h8
  rw [ω.floerConformalJetCoeff_comp_congr_of_eventuallyEq cylindricalWeight J Ks Kt
    (g := (· + (c, 0))) hψ.eq_of_nhds (hψ.fun_comp u)]
  exact ω.norm_floerConformalJetCoeff_comp_add_le_two_mul cylindricalWeight J Ks Kt u rfl
    (Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ hzc)) hr

/-- **Data read through the cut-off translation have an essentially bounded coefficient field.**
If the coefficient field on conformal jets of data `(J, K_s, K_t)` smooth on `S` along a map `u`
which is `C¹` on `S` is essentially bounded on `S`, then so is that of the data and the map read
through the cut-off translation `ψ = Φ_c`, `0 ≤ c ≤ 1`: near the punctures `0`, `1` they are the
data and the map themselves, over a compact part of `S` the field is continuous, and far out on the
output end they are the translates by `(c, 0)`, whose field is at most twice the original one. -/
private theorem memLp_floerConformalJetCoeff_comp_exchangeMap (ω : SymplecticForm V) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {J : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    {u : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u) ∞
      (volume.restrict thricePuncturedSphereReal)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
      (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c)) ∞
        (volume.restrict thricePuncturedSphereReal) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hM'c := continuousOn_floerConformalJetCoeff_comp_exchangeMap ω hc hJ hKs hKt hu
  obtain ⟨BM, hBM⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  -- Off a compact set `K` the ratio `√ρ(z + (c, 0)) / √ρ(z)` is within `1` of `1`.
  have hev := Metric.tendsto_nhds.1 ((tendsto_sqrt_cylindricalWeight_div_sqrt_cylindricalWeight_add
    (c, 0)).inv₀ one_ne_zero) 1 one_pos
  rw [inv_one] at hev
  obtain ⟨K, hK, hKr⟩ := Filter.hasBasis_cocompact.eventually_iff.1 hev
  -- The compact part `C` of `S` between the radii `3` and `max 8 K`.
  set C := (K ∪ Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 8) ∩
    {z | 3 ≤ ‖Complex.equivRealProdCLM.symm z‖}
  have hC : IsCompact C := (hK.union
    (Complex.equivRealProdCLM.symm.toHomeomorph.isCompact_preimage.2
      (isCompact_closedBall 0 8))).inter_right
      (isClosed_le continuous_const (continuous_norm.comp Complex.equivRealProdCLM.symm.continuous))
  have hCS : C ⊆ thricePuncturedSphereReal := fun z hz ↦
    mem_thricePuncturedSphereReal_of_two_le_norm ((by norm_num : (2 : ℝ) ≤ 3).trans hz.2)
  obtain ⟨BC, hBC⟩ := hC.exists_bound_of_continuousOn (hM'c.mono hCS)
  refine memLp_top_of_bound
    (hM'c.aestronglyMeasurable isOpen_thricePuncturedSphereReal.measurableSet)
    (max (max BM BC) (2 * BM)) ?_
  filter_upwards [hBM, ae_restrict_sub_of_ae_restrict (-c) hBM] with z hzM hzM'
  have hzc : z - (-c, 0) = z + (c, 0) := by ext <;> simp
  rw [hzc] at hzM'
  rcases lt_or_ge ‖Complex.equivRealProdCLM.symm z‖ 3 with h3 | h3
  · -- Near the punctures `ψ` is the identity.
    have hψ := exchangeMap_eventuallyEq_id (c := c) h3
    have h := ω.floerConformalJetCoeff_comp_congr_of_eventuallyEq cylindricalWeight J Ks Kt
      hψ.eq_of_nhds (hψ.fun_comp u)
    simp only [id_eq, comp_id] at h
    rw [h]
    exact le_max_of_le_left (le_max_of_le_left hzM)
  by_cases hzC : z ∈ C
  · exact le_max_of_le_left (le_max_of_le_right (hBC z hzC))
  -- Far out `ψ` is the translation by `(c, 0)`.
  have hzK : z ∉ K := fun h ↦ hzC ⟨Or.inl h, h3⟩
  have h8 : 8 < ‖Complex.equivRealProdCLM.symm z‖ := by
    by_contra h8
    exact hzC ⟨Or.inr (by simpa using not_lt.1 h8), h3⟩
  have hr := hKr hzK
  rw [Real.dist_eq, inv_div, abs_sub_comm] at hr
  obtain ⟨hzc', h⟩ := norm_floerConformalJetCoeff_comp_exchangeMap_le_two_mul ω J Ks Kt u hc₀ hc₁
    h8 hr.le
  exact le_max_of_le_right (h.trans (by linarith [hzM' hzc']))

/-- **Reading the data in the recentred chart is reading them through `ψ` in the standard chart.**
Let `ζ.1 > 1`, so that the cut-off translation `ψ = Φ_c` is the translation by `(c, 0)` near
`φ'_∞(ζ)`, and let `w` agree near `φ'_∞(ζ)` with `y ↦ u(y + (c, 0))`. Then the coefficient field on
conformal jets of the data read through `ψ` along `w`, read in the standard output end chart with
the cutoff `1`, is the coefficient field of the data along `u` read in the output end chart moved by
`(c, 0)`: the weight does not matter once read along a chart. -/
private theorem floerConformalJetCoeff_comp_exchangeMap_comp_transferCoeff (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {u w : ℝ × ℝ → V} {c : ℝ}
    {ζ : ℝ × ℝ} (hζ : 1 < ζ.1) (hw : w =ᶠ[𝓝 (positiveEndChart inf ζ)] fun y ↦ u (y + (c, 0)))
    (hρ : 0 < cylindricalWeight (positiveEndChart inf ζ + (c, 0))) :
    (ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) w
        (positiveEndChart inf ζ)).comp
      ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) =
    (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
        (((positiveEndBandChart inf).translate (c, 0)).chart ζ)).comp
      (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
        (fun _ ↦ 1) ζ) := by
  rw [ω.floerConformalJetCoeff_comp_congr_of_eventuallyEq _ _ _ _ (g := (· + (c, 0)))
      (exchangeMap_eventuallyEq_add_of_one_lt
        (by rwa [fst_positiveEndCoord_positiveEndChart])).eq_of_nhds hw,
    SymplecticForm.floerConformalJetCoeff_comp_add_right,
    ConformalBandChart.transferCoeff_translate, ConformalBandChart.translate_chart,
    positiveEndBandChart_chart,
    SymplecticForm.floerConformalJetCoeff_def]
  refine (positiveEndBandChart inf).firstOrderJetCoeff_smul_comp_transferCoeff_of_mul_sqrt_eq _ _
    ?_
  rw [positiveEndBandChart_chart,
    inv_mul_cancel₀ (sqrt_cylindricalWeight_positiveEndChart_pos inf ζ).ne',
    inv_mul_cancel₀ (Real.sqrt_pos.2 hρ).ne']

end Data

/-- **Far out on the output end, the pre-glued pair of pants of a map read through `ψ` is the
translate of the map pre-glued at the recentred output end.** Beyond the height `1` of the output
end, where the cut-off translation `ψ = Φ_c` is the translation by `(c, 0)`, the pre-glued pair of
pants `preglueEnd ∞ x (u ∘ ψ) v R` agrees with `y ↦ w_R(y + (c, 0))` for the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the output end recentred at `c`. -/
private theorem preglueEnd_comp_exchangeMap_eventuallyEq {c R : ℝ} {x : ℝ → V} {u v : ℝ × ℝ → V}
    {y : ℝ × ℝ} (hy : 1 < (positiveEndCoord inf y).1) :
    preglueEnd inf x (u ∘ exchangeMap c) v R =ᶠ[𝓝 y]
      fun y' ↦ preglueAffineEnd c 1 inf x u v R (y' + (c, 0)) := by
  have hA : (fun y' ↦ preglueAffineEnd c 1 inf x u v R (y' + (c, 0))) =
      preglueEnd inf x (u ∘ (· + (c, 0))) v R := by
    have h := preglueAffineEnd_comp_realChart_add_mul (c := (c : ℂ)) (q := inf) (x := x) (u := u)
      (v := v) (R := R) one_ne_zero
    rw [show realChart (fun w : ℂ ↦ (c : ℂ) + 1 * w) = (· + (c, 0)) from
      funext (realChart_ofReal_add_one_mul c)] at h
    exact h
  rw [hA]
  have hy0 : Complex.equivRealProdCLM.symm y ≠ inf.endCenter := fun h0 ↦ by
    rw [fst_positiveEndCoord, h0, re_endCoord_endCenter, mul_zero] at hy
    linarith
  filter_upwards [continuousAt_const.eventually_lt (continuousAt_fst_positiveEndCoord inf hy0) hy]
    with y' hy'
  have hpos : 0 < inf.endSign * (inf.endCoord (Complex.equivRealProdCLM.symm y')).re := by
    rw [← fst_positiveEndCoord]
    linarith
  simp only [preglueEnd_def, hpos, ↓reduceIte]
  refine preglue_congr_left ?_
  simp only [comp_apply]
  rw [(exchangeMap_eventuallyEq_add_of_one_lt (c := c) ?_).eq_of_nhds]
  rw [fst_positiveEndCoord_positiveEndChart, Prod.fst_add, sub_add_cancel, ← fst_positiveEndCoord]
  exact hy'

/-! ### The transfer along the recentred output end -/

/-- The end cutoff of the output end at the height `2`, moved by `(c, 0)` with `0 ≤ c ≤ 1`, is
supported in `S` away from the moved center `(c, 0)`. -/
theorem mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff_two_sub {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {z : ℝ × ℝ}
    (hz : z ∈ tsupport fun z ↦ endCutoff inf 2 (z - (c, 0)))
    (hzc : z ≠ ((positiveEndBandChart inf).translate (c, 0)).center) :
    z ∈ thricePuncturedSphereReal := by
  have hw : z - (c, 0) ∈ tsupport (endCutoff inf 2) :=
    tsupport_comp_subset_preimage (endCutoff inf 2) (continuous_sub_right ((c, 0) : ℝ × ℝ)) hz
  rw [ConformalBandChart.translate_center, positiveEndBandChart_center, endCenter_inf, map_zero,
    zero_add] at hzc
  have h0 : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ 0 := by
    rw [ne_eq, map_eq_zero_iff _ Complex.equivRealProdCLM.symm.injective, sub_eq_zero]
    exact hzc
  have hc : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ inf.endCenter := by rwa [endCenter_inf]
  exact (mem_thricePuncturedSphereReal_and_pos_of_one_lt (abs_le.2 ⟨by linarith, hc₁⟩)
    (by linarith [sub_one_lt_fst_positiveEndCoord_of_mem_tsupport inf hw hc])).1

/-- The band coordinates of the output end chart moved by `(c, 0)` read every `C²` section of the
cylinder of period one in the angular coordinate as a map that is `C²` away from the moved
center `(c, 0)`. -/
theorem contDiffAt_comp_positiveEndBandChart_translate_bandCoord {c : ℝ} {ξ : ℝ × ℝ → V}
    (hξ : ContDiff ℝ 2 ξ) (hξp : ∀ s t, ξ (s, t + 1) = ξ (s, t)) {z : ℝ × ℝ}
    (hz : z ≠ ((positiveEndBandChart inf).translate (c, 0)).center) :
    ContDiffAt ℝ 2 (ξ ∘ ((positiveEndBandChart inf).translate (c, 0)).bandCoord) z := by
  have hz' : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ inf.endCenter :=
    ne_positiveEndBandChart_center_iff.1 fun h ↦ hz (by
      rw [ConformalBandChart.translate_center, ← h, sub_add_cancel])
  refine ((contDiffAt_comp_endBandCoord inf hξ hξp hz').comp z
    (contDiffAt_id.sub contDiffAt_const)).congr_of_eventuallyEq (.of_forall fun y ↦ ?_)
  simp only [comp_apply, ConformalBandChart.translate_bandCoord, positiveEndBandChart_bandCoord,
    id_eq]

/-- Beyond the height `3` of the output end chart moved by `(c, 0)`, the jet coefficient of the
transfer with the end cutoff at the height `2` moved by `(c, 0)` is that of the cutoff `1`. -/
theorem transferCoeff_translate_endCutoff_of_three_le {c : ℝ} {ζ : ℝ × ℝ} (hζ : 3 ≤ ζ.1) :
    ((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V) cylindricalWeight
        (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ =
      ((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
        (fun _ ↦ 1) ζ := by
  rw [ConformalBandChart.transferCoeff_translate, ConformalBandChart.transferCoeff_translate]
  simp only [add_sub_cancel_right]
  refine (positiveEndBandChart inf).transferCoeff_eq_of_eq_one ?_ ?_
  · rw [positiveEndBandChart_chart]
    exact endCutoff_positiveEndChart_eq_one inf (by linarith)
  · rw [positiveEndBandChart_chart]
    exact fderiv_endCutoff_positiveEndChart_eq_zero inf (Or.inr (by linarith))

/-- **The transfer along the recentred output end is bounded.** The jet coefficient of the transfer
along the output end chart moved by `(c, 0)`, `0 ≤ c ≤ 1`, for the cylindrical weight and the end
cutoff at the height `2` moved by `(c, 0)`, is bounded. -/
theorem exists_forall_norm_transferCoeff_translate_endCutoff_le {c : ℝ} (hc₀ : 0 ≤ c)
    (hc₁ : c ≤ 1) :
    ∃ τ : ℝ, ∀ ζ, ‖((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V)
      cylindricalWeight (fun z ↦ endCutoff inf 2 (z - (c, 0))) ζ‖ ≤ τ := by
  obtain ⟨B, -, hB⟩ := exists_endCutoff_bound inf
  refine ⟨14 * Real.pi + 2 * Real.pi * B + 2 * B, fun ζ ↦ ?_⟩
  rw [ConformalBandChart.transferCoeff_translate]
  simp only [add_sub_cancel_right]
  refine ((positiveEndBandChart inf).norm_transferCoeff_le _ _ ζ).trans ?_
  rw [positiveEndBandChart_chart, positiveEndBandChart_scale, positiveEndChartScale_apply,
    endCenter_inf, sub_zero]
  obtain ⟨h₁, -, h₃⟩ :=
    hB 2 one_le_two _ (equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ)
  rw [endCenter_inf, sub_zero] at h₃
  set Z := Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)
  -- The value term: `2π |Z| √ρ(φ(ζ) + (c, 0)) |β| ≤ 14π`, as `β` vanishes for `|Z| ≤ 2` and
  -- `2π |Z| √ρ(φ(ζ) + (c, 0)) ≤ 13π` beyond.
  have hval : 2 * Real.pi * ‖Z‖ * (√(cylindricalWeight (positiveEndChart inf ζ + (c, 0))) *
      |endCutoff inf 2 (positiveEndChart inf ζ)|) ≤ 14 * Real.pi := by
    rcases le_or_gt ζ.1 1 with hζ | hζ
    · rw [endCutoff_positiveEndChart_eq_zero inf (by linarith), abs_zero, mul_zero, mul_zero]
      positivity
    · have h13 := positiveEndBandChart_translate_scale_mul_sqrt_cylindricalWeight_le_thirteen_mul_pi
        hc₀ hc₁ (ζ := ζ) (by linarith)
      rw [ConformalBandChart.translate_scale, positiveEndBandChart_scale,
        positiveEndBandChart_translate_chart, positiveEndChartScale_apply, endCenter_inf,
        sub_zero] at h13
      have hβ1 : |endCutoff inf 2 (positiveEndChart inf ζ)| ≤ 1 := by
        rw [abs_of_nonneg (endCutoff_nonneg _ _ _)]
        exact endCutoff_le_one _ _ _
      calc _ = 2 * Real.pi * ‖Z‖ * √(cylindricalWeight (positiveEndChart inf ζ + (c, 0))) *
            |endCutoff inf 2 (positiveEndChart inf ζ)| := by ring
        _ ≤ 13 * Real.pi * 1 := mul_le_mul h13 hβ1 (abs_nonneg _) (by positivity)
        _ ≤ 14 * Real.pi := by linarith [Real.pi_pos]
  have hder : 2 * Real.pi * ‖Z‖ * ‖fderiv ℝ (endCutoff inf 2) (positiveEndChart inf ζ)‖ ≤
      2 * Real.pi * B := by
    rw [mul_assoc]
    gcongr
  linarith

/-- Far out on the output end recentred at `c`, the conformal scale of its chart times the square
root of the cylindrical weight is at least `1`, as it is on the standard output end, where it is
at least `2π`. -/
theorem exists_forall_one_le_translate_scale_mul_sqrt_cylindricalWeight (c : ℝ) :
    ∃ a : ℝ, ∀ ζ : ℝ × ℝ, a ≤ ζ.1 →
      1 ≤ ((positiveEndBandChart inf).translate (c, 0)).scale ζ *
        √(cylindricalWeight (((positiveEndBandChart inf).translate (c, 0)).chart ζ)) := by
  obtain ⟨T, hT⟩ := exists_forall_abs_one_sub_sqrt_cylindricalWeight_div_le c
    (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨T + 1, fun ζ hζ ↦ ?_⟩
  have h2π := two_mul_pi_le_positiveEndBandChart_scale_mul_sqrt_cylindricalWeight inf ζ
  have h0 : Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) ≠ 0 := by
    simpa only [endCenter_inf] using equivRealProdCLM_symm_positiveEndChart_ne_endCenter inf ζ
  have h := hT (positiveEndChart inf ζ) h0 (by
    rw [fst_positiveEndCoord_positiveEndChart]
    linarith)
  rw [ConformalBandChart.translate_scale, ConformalBandChart.translate_chart]
  rw [positiveEndBandChart_chart] at h2π ⊢
  set a := √(cylindricalWeight (positiveEndChart inf ζ))
  set b := √(cylindricalWeight (positiveEndChart inf ζ + (c, 0)))
  -- The ratio `a / b` is within `1 / 2` of `1`, so `b ≠ 0` and `a ≤ 3 b / 2`.
  have hb : 0 < b := by
    refine (Real.sqrt_nonneg _).lt_of_ne fun hb ↦ ?_
    rw [show b = 0 from hb.symm, div_zero, sub_zero, abs_one] at h
    norm_num at h
  have hab : a ≤ 3 / 2 * b := by
    have h' := (abs_le.1 h).1
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', div_le_iff₀ hb] at h'
    linarith
  have hs := (positiveEndBandChart inf).scale_pos ζ
  nlinarith [Real.two_le_pi]

/-- The output end chart recentred at `c` leaves every compact set of the plane. -/
theorem exists_forall_le_fst_translate_positiveEndBandChart_chart_notMem (c : ℝ)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) :
    ∃ N, ∀ ζ : ℝ × ℝ, N ≤ ζ.1 → ((positiveEndBandChart inf).translate (c, 0)).chart ζ ∉ K := by
  obtain ⟨r, hr⟩ := hK.exists_bound_of_continuousOn
    (Complex.equivRealProdCLM.symm.continuous.continuousOn (s := K))
  set k := ‖Complex.equivRealProdCLM.symm ((c, 0) : ℝ × ℝ)‖
  refine ⟨max (r + k + 1) 0, fun ζ hs hK ↦ ?_⟩
  have h := hr _ hK
  rw [ConformalBandChart.translate_chart, positiveEndBandChart_chart, map_add] at h
  -- `‖φ'_∞(ζ)‖` is at least `r + k + 1` for `ζ.1 ≥ max (r + k + 1) 0`.
  have hR := le_norm_equivRealProdCLM_symm_positiveEndChart_inf (R := r + k + 1) hs
  have htri := norm_sub_le
    (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ) +
      Complex.equivRealProdCLM.symm ((c, 0) : ℝ × ℝ))
    (Complex.equivRealProdCLM.symm ((c, 0) : ℝ × ℝ))
  rw [add_sub_cancel_right] at htri
  linarith

/-- The jet coefficient of the transfer along the output end chart moved by `(c, 0)`,
`0 ≤ c ≤ 1`, for the cylindrical weight and the end cutoff at the height `2` moved by `(c, 0)`, is
essentially bounded. -/
theorem memLp_transferCoeff_translate_endCutoff {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    MemLp (((positiveEndBandChart inf).translate (c, 0)).transferCoeff (V := V) cylindricalWeight
      fun z ↦ endCutoff inf 2 (z - (c, 0))) ∞ StripSobolev.stripMeasure := by
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  have hβ : ContDiff ℝ 2 fun z ↦ endCutoff inf 2 (z - (c, 0)) :=
    (contDiff_endCutoff inf 2).comp (contDiff_id.sub contDiff_const)
  exact memLp_top_of_bound ((((positiveEndBandChart inf).translate (c, 0)).continuous_transferCoeff
    (hβ.of_le one_le_two) (continuous_sqrt_cylindricalWeight_chart_mul _ hβ.continuous
      fun _ hz hzc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff_two_sub hc₀ hc₁ hz
        hzc)).aestronglyMeasurable) τ (.of_forall hτ)

/-- **The far-end transfer along the recentred output end.** For `0 ≤ c ≤ 1`, the transfer
`W^{1,2}(ℝ × S¹) → W^{1,2}_0(S)` for the cylindrical weight along the output end chart moved by
`(c, 0)`, `ζ ↦ φ'_∞(ζ) + (c, 0)`, with the end cutoff of the output end at the height `2` moved by
`(c, 0)`, which vanishes below the height `1` of the recentred end and is `1` beyond its height
`3` (`TauCeti.Floer.transferCoeff_translate_endCutoff_of_three_le`). It is the counterpart for the
recentred output end of the far-end transfer `TauCeti.Floer.farEndTransfer` of an end of the pair of
pants: sections of the cylinder are moved by it into the recentred output end when a Floer cylinder
is glued there. -/
noncomputable def recentredFarEndTransfer {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) :
    CylinderSobolev.H1 V →L[ℝ] ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight :=
  ((positiveEndBandChart inf).translate (c, 0)).transferH1
    (fun _ hξ hξp _ hz ↦ contDiffAt_comp_positiveEndBandChart_translate_bandCoord hξ hξp hz)
    ((contDiff_endCutoff inf 2).comp (contDiff_id.sub contDiff_const))
    (fun _ hz hzc ↦ mem_thricePuncturedSphereReal_of_mem_tsupport_endCutoff_two_sub hc₀ hc₁ hz hzc)
    (memLp_transferCoeff_translate_endCutoff hc₀ hc₁)

/-- As an `L²` jet, the far-end transfer along the recentred output end is the transfer along the
output end chart moved by `(c, 0)` with the end cutoff at the height `2` moved by `(c, 0)`. -/
@[simp]
theorem coe_recentredFarEndTransfer {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    (x : CylinderSobolev.H1 V) :
    (recentredFarEndTransfer hc₀ hc₁ x :
        Lp (V × V × V) 2 (volume.restrict thricePuncturedSphereReal)) =
      ((positiveEndBandChart inf).translate (c, 0)).transfer cylindricalWeight
        (fun z ↦ endCutoff inf 2 (z - (c, 0))) (x : Lp (V × V × V) 2 StripSobolev.stripMeasure) :=
  ConformalBandChart.coe_transferH1 _ _ _ _ _ x

end Floer

namespace SymplecticForm

open Floer ContinuousLinearMap

variable [FiniteDimensional ℝ V]

/-- **Comparing a map with its reading through `ψ`.** Let `z' = z - (c, 0)` be a point near which
the cut-off translation `ψ = Φ_c` is the translation by `(c, 0)`, and let `w'` agree near `z'` with
`y ↦ w(y + (c, 0))`. Then the coefficient field on conformal jets at `z'` of the data read through
`ψ` along `w'` and that at `z` of the data along `w` differ by at most `|1 - √ρ(z') / √ρ(z)|` times
the norm of the former: only the weight is read at a different point. -/
private theorem norm_floerConformalJetCoeff_comp_exchangeMap_sub_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {w w' : ℝ × ℝ → V} {c : ℝ}
    {z : ℝ × ℝ} (hψ : exchangeMap c =ᶠ[𝓝 (z - (c, 0))] (· + (c, 0)))
    (hw : w' =ᶠ[𝓝 (z - (c, 0))] fun y ↦ w (y + (c, 0)))
    (hρ : 0 < √(cylindricalWeight (z - (c, 0)))) :
    ‖ω.floerConformalJetCoeff cylindricalWeight (fun y ↦ J (exchangeMap c y))
        (fun y ↦ Ks (exchangeMap c y)) (fun y ↦ Kt (exchangeMap c y)) w' (z - (c, 0)) -
      ω.floerConformalJetCoeff cylindricalWeight J Ks Kt w z‖ ≤
    |1 - √(cylindricalWeight (z - (c, 0))) / √(cylindricalWeight z)| *
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun y ↦ J (exchangeMap c y))
        (fun y ↦ Ks (exchangeMap c y)) (fun y ↦ Kt (exchangeMap c y)) w' (z - (c, 0))‖ := by
  rw [ω.floerConformalJetCoeff_comp_congr_of_eventuallyEq _ _ _ _ (g := (· + (c, 0)))
    hψ.eq_of_nhds hw]
  have h := ω.norm_floerConformalJetCoeff_sub_floerConformalJetCoeff_comp_add_le cylindricalWeight
    (fun y ↦ J (y + (c, 0))) (fun y ↦ Ks (y + (c, 0))) (fun y ↦ Kt (y + (c, 0)))
    (fun y ↦ w (y + (c, 0))) (v := -(c, 0)) (w := z) (sub_eq_add_neg z (c, 0)).symm hρ
  simp only [neg_add_cancel_right] at h
  exact h

/-- **Comparing the pre-glued map with its reading through `ψ`, almost everywhere.** Let `R` be
beyond `max T 1 + 2`, where `T` is a height of the output end beyond which the weights at `z'`
and `z' + (c, 0)` have a ratio within `η ≤ 1/2` of `1`. Suppose that, read through the cut-off
translation `ψ = Φ_c`, the coefficient field along the pre-glued pair of pants
`preglueEnd ∞ x (u ∘ ψ) v R` is essentially bounded by `B`, the one along `u ∘ ψ` by `B'`, and the
two are within `δ / 3` of each other below the height `R`, with `η B, η B' ≤ δ / 3`, and that
the coefficient field along `u` is essentially bounded by `B_u`. Then the coefficient field along
the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end is
essentially bounded by `max B_u (2 B)`, and within `δ` of the one along `u` below the height `R`
of the recentred end. -/
private theorem ae_norm_floerConformalJetCoeff_preglueAffineEnd_le (ω : SymplecticForm V)
    (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {c : ℝ} {x : ℝ → V}
    {u v : ℝ × ℝ → V} {R T η B Bu B' δ : ℝ} (hR : max T 1 + 2 ≤ R) (hη : 0 < η)
    (hη1 : η ≤ 1 / 2) (hηB : η * B ≤ δ / 3) (hηB' : η * B' ≤ δ / 3) (hδ : 0 ≤ δ)
    (hT : ∀ z : ℝ × ℝ, Complex.equivRealProdCLM.symm z ≠ 0 → T < (positiveEndCoord inf z).1 →
      |1 - √(cylindricalWeight z) / √(cylindricalWeight (z + (c, 0)))| ≤ η)
    (hBu : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ Bu)
    (hBR : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
        (preglueEnd inf x (u ∘ exchangeMap c) v R) z‖ ≤ B)
    (hB' : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤ B')
    (hcore : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord inf z).1 < R →
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) z -
        ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
        δ / 3) :
    ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z‖ ≤
        max Bu (2 * B) ∧
      ((((positiveEndBandChart inf).translate (c, 0)).bandCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ δ) := by
  have hR1 : 1 ≤ R := by linarith [le_max_right T 1]
  filter_upwards [hBu, ae_restrict_sub_of_ae_restrict c hBR, ae_restrict_sub_of_ae_restrict c hB',
    ae_restrict_sub_of_ae_restrict c hcore] with z hzM hzBR hzB' hzcore
  rcases lt_or_ge (positiveEndCoord inf (z - (c, 0))).1 (R - 1) with h | h
  · -- Below the neck `w_R = u` near `z`.
    rw [ω.floerConformalJetCoeff_congr_of_eventuallyEq _ _ _ _
      (preglueAffineEnd_eventuallyEq_of_fst_positiveEndCoord_sub_lt hR1 h), sub_self, norm_zero]
    exact ⟨le_max_of_le_left hzM, fun _ ↦ hδ⟩
  -- Beyond it, `z - (c, 0)` lies far out on the output end, where `ψ` is the translation.
  have h1 : 1 < (positiveEndCoord inf (z - (c, 0))).1 := by linarith [le_max_right T 1]
  have hz0 : Complex.equivRealProdCLM.symm (z - (c, 0)) ≠ 0 := fun h0 ↦ by
    rw [fst_positiveEndCoord, h0, ← endCenter_inf, re_endCoord_endCenter, mul_zero] at h1
    linarith
  have hzS : z - (c, 0) ∈ thricePuncturedSphereReal := by
    rw [← positiveEndChart_positiveEndCoord inf (z := z - (c, 0)) (by rwa [endCenter_inf])]
    exact positiveEndChart_mem_thricePuncturedSphereReal (by linarith)
  have hψz := exchangeMap_eventuallyEq_add_of_one_lt (c := c) h1
  have hρz := Real.sqrt_pos.2 (isWeight_cylindricalWeight.pos _ hzS)
  have hr := hT _ hz0 (by linarith [le_max_left T 1])
  rw [sub_add_cancel] at hr
  -- The fields along `w_R` and along `u` are close to those read through `ψ` at `z - (c, 0)`.
  have hRz := norm_floerConformalJetCoeff_comp_exchangeMap_sub_le ω J Ks Kt hψz
    (preglueEnd_comp_exchangeMap_eventuallyEq h1) hρz (w := preglueAffineEnd c 1 inf x u v R)
  have hUz := norm_floerConformalJetCoeff_comp_exchangeMap_sub_le ω J Ks Kt hψz
    (hψz.fun_comp u) hρz
  have hBRz := hzBR hzS
  have e₁ := mul_le_mul hr hBRz (norm_nonneg _) hη.le
  have e₂ := mul_le_mul hr (hzB' hzS) (norm_nonneg _) hη.le
  set X := ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z
  set X' := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
    (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
    (preglueEnd inf x (u ∘ exchangeMap c) v R) (z - (c, 0))
  set Y' := ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
    (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) (z - (c, 0))
  have t₃ := norm_sub_rev X X'
  refine ⟨le_max_of_le_right ?_, fun hzR ↦ ?_⟩
  · have hB0 : 0 ≤ B := (norm_nonneg _).trans hBRz
    linarith [norm_le_norm_add_norm_sub' X X', mul_le_mul_of_nonneg_right hη1 hB0]
  · have hzR' : (positiveEndCoord inf (z - (c, 0))).1 < R := by
      simpa [ConformalBandChart.translate_bandCoord, positiveEndBandChart_bandCoord,
        endBandCoord_apply] using hzR
    linarith [hzcore hzS hzR', norm_sub_le_norm_sub_add_norm_sub X X'
      (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z),
      norm_sub_le_norm_sub_add_norm_sub X' Y'
        (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z)]

/-- **The comparison for every long neck.** If, read through the cut-off translation `ψ = Φ_c`, the
coefficient field along `u ∘ ψ` is essentially bounded by `B'`, and for every `δ > 0` and every
large `R` the coefficient field along the pre-glued pair of pants `preglueEnd ∞ x (u ∘ ψ) v R` is
essentially bounded by `B` and within `δ` of the one along `u ∘ ψ` below the height `R`, then for
every `δ > 0` and every large `R` the conclusions of
`ae_norm_floerConformalJetCoeff_preglueAffineEnd_le` hold for the map pre-glued at the recentred
output end. -/
private theorem eventually_ae_norm_floerConformalJetCoeff_preglueAffineEnd_le
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {c : ℝ}
    {x : ℝ → V} {u v : ℝ × ℝ → V} {B Bu B' : ℝ}
    (hBu : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ Bu)
    (hB' : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤ B')
    (hglued : ∀ δ > 0, ∀ᶠ R in atTop,
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord inf z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
            (preglueEnd inf x (u ∘ exchangeMap c) v R) z -
          ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
          δ))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ R in atTop, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z‖ ≤
        max Bu (2 * B) ∧
      ((((positiveEndBandChart inf).translate (c, 0)).bandCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u z‖ ≤ δ) := by
  -- Far out the weights at `z` and `z - (c, 0)` have a ratio within `η` of `1`.
  set Bp := max B 0 + max B' 0 + 1
  have hBp : 0 < Bp := by positivity
  set η := min (1 / 2) (δ / (3 * Bp))
  have hη : 0 < η := lt_min (by norm_num) (by positivity)
  have hηB : η * Bp ≤ δ / 3 := by
    rw [← le_div_iff₀ hBp, div_div]
    exact min_le_right _ _
  obtain ⟨T, hT⟩ := exists_forall_abs_one_sub_sqrt_cylindricalWeight_div_le c hη
  filter_upwards [hglued (δ / 3) (by positivity), eventually_ge_atTop (max T 1 + 2)]
    with R hR hRT
  exact ae_norm_floerConformalJetCoeff_preglueAffineEnd_le ω J Ks Kt hRT hη (min_le_left _ _)
    (by linarith [mul_le_mul_of_nonneg_left (show B ≤ Bp by
      linarith [le_max_left B 0, le_max_right B' 0]) hη.le])
    (by linarith [mul_le_mul_of_nonneg_left (show B' ≤ Bp by
      linarith [le_max_left B' 0, le_max_right B 0]) hη.le])
    hδ.le hT hBu hR.1 hB' hR.2

/-- The coefficient field on conformal jets along the map pre-glued at the recentred output end is
continuous on `S`, so it is essentially bounded once it is bounded almost everywhere. -/
private theorem memLp_floerConformalJetCoeff_preglueAffineEnd_of_ae_le (ω : SymplecticForm V)
    {J : ℝ × ℝ → V → V →L[ℝ] V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1 (uncurry J) (z, y))
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y)) {c : ℝ}
    {x : ℝ → V} (hx : ContDiff ℝ 1 x) (hxp : Periodic x 1) {u v : ℝ × ℝ → V}
    (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal) (hv : ContDiff ℝ 1 v)
    (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1) {R B : ℝ} (hR : 1 ≤ R)
    (hB : ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R) z‖ ≤
        B) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R))
      ∞ (volume.restrict thricePuncturedSphereReal) :=
  memLp_top_of_bound ((ω.continuousOn_floerConformalJetCoeff isWeight_cylindricalWeight
    (fun z hz ↦ hJ z hz _) (fun z hz ↦ hKs z hz _) (fun z hz ↦ hKt z hz _)
    (contDiffOn_preglueAffineEnd_inf one_ne_zero hx hxp hv hvp hR
      isOpen_thricePuncturedSphereReal hu)).aestronglyMeasurable
        isOpen_thricePuncturedSphereReal.measurableSet) _ hB

/-- **The data read in the recentred chart converge to the end model** if the data read through
`ψ = Φ_c`, `0 ≤ c ≤ 1`, converge to it in the standard chart. -/
private theorem tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff_translate
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ)
    {u : ℝ × ℝ → V} {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {G : ℝ → V × V × V →L[ℝ] V}
    (hMG : TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z ↦ J (exchangeMap c z)) (fun z ↦ Ks (exchangeMap c z))
        (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) (positiveEndChart inf (s, t))).comp
          ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight J Ks Kt u
        (((positiveEndBandChart inf).translate (c, 0)).chart (s, t))).comp
          (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
            (fun _ ↦ 1) (s, t)))
      G atTop (Icc 0 1) :=
  hMG.congr (by
    filter_upwards [eventually_gt_atTop 1] with s hs t _
    exact floerConformalJetCoeff_comp_exchangeMap_comp_transferCoeff ω J Ks Kt hs
      ((exchangeMap_eventuallyEq_add_of_one_lt
        (by rwa [fst_positiveEndCoord_positiveEndChart])).fun_comp u)
      (isWeight_cylindricalWeight.pos _
        (positiveEndChart_inf_add_mem_thricePuncturedSphereReal
          (abs_le.2 ⟨by linarith, hc₁⟩) (by linarith))))

/-- **Far out on the recentred end, the pre-glued map is the pre-glued pair of pants read through
`ψ`.** For `R ≥ 2`, if beyond the height `R` of the standard output end the coefficient field along
`preglueEnd ∞ x (u ∘ ψ) v R` of the data read through `ψ = Φ_c`, read in the standard chart, is
within `δ` of `N(s - 2R, t)`, then so is the coefficient field along the map
`preglueAffineEnd c 1 ∞ x u v R` read in the recentred chart. -/
private theorem ae_norm_floerConformalJetCoeff_preglueAffineEnd_comp_transferCoeff_sub_le
    (ω : SymplecticForm V) (J : ℝ × ℝ → V → V →L[ℝ] V) (Ks Kt : ℝ × ℝ → V → ℝ) {c : ℝ}
    (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1) {x : ℝ → V} {u v : ℝ × ℝ → V}
    (N : ℝ × ℝ → V × V × V →L[ℝ] V) {R δ : ℝ} (hR : 2 ≤ R)
    (hend : ∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight (fun z ↦ J (exchangeMap c z))
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) (positiveEndChart inf ζ)).comp
            ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ) :
    ∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
      ‖(ω.floerConformalJetCoeff cylindricalWeight J Ks Kt (preglueAffineEnd c 1 inf x u v R)
          (((positiveEndBandChart inf).translate (c, 0)).chart ζ)).comp
            (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
              (fun _ ↦ 1) ζ) -
        N (ζ.1 - 2 * R, ζ.2)‖ ≤ δ := by
  filter_upwards [hend] with ζ hζ hRζ
  have hζ1 : 1 < ζ.1 := by linarith
  rw [← floerConformalJetCoeff_comp_exchangeMap_comp_transferCoeff ω J Ks Kt hζ1
    (preglueEnd_comp_exchangeMap_eventuallyEq (by rwa [fst_positiveEndCoord_positiveEndChart]))
    (isWeight_cylindricalWeight.pos _
      (positiveEndChart_inf_add_mem_thricePuncturedSphereReal
        (abs_le.2 ⟨by linarith, hc₁⟩) (by linarith)))]
  exact hζ hRζ

/-- **The data read through `ψ` satisfy the gluing hypotheses at the standard output end.** Under
the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`, without its
right inverses, the data, `u` and the pre-glued pair of pants read through the cut-off translation
`ψ = Φ_c` satisfy the conclusions of
`exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued` at the output end, and the
coefficient field along `u ∘ ψ` is essentially bounded. -/
private theorem exists_forall_pos_eventually_floerConformalJetCoeff_comp_exchangeMap_glued
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal)) :
    MemLp (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
    MemLp (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c)
        (positiveEndChart inf (s, t))).comp
          ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
          (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
          (preglueEnd inf x (u ∘ exchangeMap c) v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal, (positiveEndCoord inf z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
            (preglueEnd inf x (u ∘ exchangeMap c) v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
          δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
            (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z))
            (preglueEnd inf x (u ∘ exchangeMap c) v R) (positiveEndChart inf ζ)).comp
              ((positiveEndBandChart inf).transferCoeff cylindricalWeight (fun _ ↦ 1) ζ) -
          (endModelRotation inf (fun t ↦ Je t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤
            δ) := by
  have hc : |c| ≤ 1 := abs_le.2 ⟨by linarith, hc₁⟩
  have hψS (z : ℝ × ℝ) (hz : z ∈ thricePuncturedSphereReal) :
      exchangeMap c z ∈ thricePuncturedSphereReal :=
    (exchangeMap_mem_thricePuncturedSphereReal_iff hc z).2 hz
  have hψζ (ζ : ℝ × ℝ) (hζ : 1 < ζ.1) :
      exchangeMap c =ᶠ[𝓝 (positiveEndChart inf ζ)] (· + (c, 0)) :=
    exchangeMap_eventuallyEq_add_of_one_lt (by rwa [fst_positiveEndCoord_positiveEndChart])
  -- Read through `ψ`, the data and `u` are pair-of-pants data and a solution far out on the
  -- standard output end, and the gluing estimates of the pre-glued pair of pants apply.
  have hM' := memLp_floerConformalJetCoeff_comp_exchangeMap ω hc₀ hc₁
    (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hJ hKs hKt hu hM
  refine ⟨hM', ?_⟩
  exact exists_forall_pos_eventually_floerConformalJetCoeff_preglueEnd_glued ω hH inf hHs hJe hJep
      (J := fun z ↦ J (exchangeMap c z)) (Ks := fun z ↦ Ks (exchangeMap c z))
      (Kt := fun z ↦ Kt (exchangeMap c z)) (u := u ∘ exchangeMap c)
      (fun z hz y ↦ contDiffAt_comp_exchangeMap_prod (hJ _ (hψS z hz) y)) hT₀
      (fun ζ hζ ↦ by rw [(hψζ ζ (by linarith)).eq_of_nhds]; exact hJeq ζ hζ)
      (fun z hz y ↦ contDiffAt_comp_exchangeMap_prod (hKs _ (hψS z hz) y))
      (fun z hz y ↦ contDiffAt_comp_exchangeMap_prod (hKt _ (hψS z hz) y))
      (fun ζ hζ ↦ by simp only [(hψζ ζ (by linarith)).eq_of_nhds]; exact hK ζ hζ) hx hxp
      (hu.comp (contDiff_exchangeMap c).contDiffOn hψS)
      (fun ζ hζ ↦ by
        have h := hψζ ζ (by linarith)
        rw [ω.perturbedFDeriv_congr_of_eventuallyEq _ _ (u' := fun w ↦ u (w + (c, 0)))
            (h.fun_comp u),
          ω.perturbedFDeriv_congr (Ks := fun z ↦ Ks (exchangeMap c z))
            (Kt := fun z ↦ Kt (exchangeMap c z)) (Ks' := fun w ↦ Ks (w + (c, 0)))
            (Kt' := fun w ↦ Kt (w + (c, 0))) _ (congrArg Ks h.eq_of_nhds)
            (congrArg Kt h.eq_of_nhds),
          ω.perturbedFDeriv_comp_add_right, comp_apply, h.eq_of_nhds]
        exact hF ζ hζ)
      hv hvp hvF hvB hκ
      (by
        filter_upwards [hux', eventually_gt_atTop 1] with s hs hs1 t ht
        rw [comp_apply, comp_apply, (hψζ (s, t) hs1).eq_of_nhds]
        exact hs t ht)
      (by
        filter_upwards [hdux', eventually_gt_atTop 1] with s hs hs1 t ht
        have he : (u ∘ exchangeMap c) ∘ positiveEndChart inf =ᶠ[𝓝 (s, t)]
            fun ζ ↦ u (positiveEndChart inf ζ + (c, 0)) := by
          filter_upwards [(continuous_fst.tendsto (s, t)).eventually (lt_mem_nhds hs1)] with ζ hζ
          exact congrArg u (hψζ ζ hζ).eq_of_nhds
        rw [he.fderiv_eq]
        exact hs t ht)
      hvx' hdvx' hM'

/-- **The coefficient field along the map pre-glued at the recentred output end is glued.** Under
the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`, without its
right inverses, the coefficient fields of `D_u` and of the rotated operator `N` of `D_v` satisfy
the hypotheses of the linear gluing estimates along the band chart of the recentred output end,
`TauCeti.ConformalBandChart.exists_forall_ge_exists_rightInverse_jetOperator_endGluing` and
`TauCeti.ConformalBandChart.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq`: `N` is
essentially bounded, the two fields converge to the same end model, and for every `δ > 0` and every
large `R` the coefficient field along `w_R = preglueAffineEnd c 1 ∞ x u v R` is glued from them
along the neck `R`, with a bound independent of `R`. -/
theorem exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal)) :
    MemLp (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
        (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
          (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) ∞ StripSobolev.stripMeasure ∧
    TendstoUniformlyOn (fun s t ↦ (ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u
        (((positiveEndBandChart inf).translate (c, 0)).chart (s, t))).comp
          (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
            (fun _ ↦ 1) (s, t)))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (Function.curry fun ζ ↦
        (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
          (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
            (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ))
      (fun t ↦ endModelCoeff inf (fun t ↦ Je t (x t))
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t)) (x t))
          (0, t)) atBot (Icc 0 1) ∧
    ∃ B, ∀ δ > 0, ∀ᶠ R in atTop,
      MemLp (ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)) ∞
        (volume.restrict thricePuncturedSphereReal) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        ‖ω.floerConformalJetCoeff cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R) z‖ ≤ B) ∧
      (∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
        (((positiveEndBandChart inf).translate (c, 0)).bandCoord z).1 < R →
        ‖ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R) z -
          ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ δ) ∧
      (∀ᵐ ζ ∂StripSobolev.stripMeasure, R ≤ ζ.1 →
        ‖(ω.floerConformalJetCoeff cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R)
            (((positiveEndBandChart inf).translate (c, 0)).chart ζ)).comp
              (((positiveEndBandChart inf).translate (c, 0)).transferCoeff cylindricalWeight
                (fun _ ↦ 1) ζ) -
          (endModelRotation inf (fun t ↦ Je t (v (ζ.1 - 2 * R, t))) (ζ.1 - 2 * R, ζ.2)).comp
            (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v (ζ.1 - 2 * R, ζ.2))‖ ≤
            δ) := by
  -- Read through `ψ`, the data and `u` are pair-of-pants data and a solution far out on the
  -- standard output end, and the gluing estimates of the pre-glued pair of pants apply.
  obtain ⟨hM', hN, hMG, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_comp_exchangeMap_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  obtain ⟨BM, hBM⟩ : ∃ BM, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u z‖ ≤ BM :=
    ⟨_, ae_le_lpNorm_exponent_top hM⟩
  obtain ⟨BM', hBM'⟩ : ∃ BM' : ℝ, ∀ᵐ z ∂volume.restrict thricePuncturedSphereReal,
      ‖ω.floerConformalJetCoeff cylindricalWeight
        (fun z y ↦ (J (exchangeMap c z) y).toLinearMap.toContinuousLinearMap)
        (fun z ↦ Ks (exchangeMap c z)) (fun z ↦ Kt (exchangeMap c z)) (u ∘ exchangeMap c) z‖ ≤
          BM' :=
    ⟨_, ae_le_lpNorm_exponent_top hM'⟩
  -- The coefficient field of `D_u`, read in the recentred chart, converges to the end model.
  refine ⟨hN, tendstoUniformlyOn_floerConformalJetCoeff_comp_transferCoeff_translate ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt hc₀ hc₁ hMG, hNG,
    max BM (2 * B), fun δ hδ ↦ ?_⟩
  -- For every long neck, the coefficient field along `w_R` is glued from those along `u` and `v`.
  filter_upwards [eventually_ae_norm_floerConformalJetCoeff_preglueAffineEnd_le ω
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt hBM hBM'
      (fun δ hδ ↦ (hglued δ hδ).mono fun _ h ↦ ⟨h.2.1, h.2.2.1⟩) hδ,
    hglued δ hδ, eventually_ge_atTop 2] with R hcb hgR hR2
  refine ⟨memLp_floerConformalJetCoeff_preglueAffineEnd_of_ae_le ω
      (J := fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) hJ hKs hKt
      (ω.contDiff_one_of_hasDerivAt_hamiltonianVectorField
        ((contDiff_uncurry_positiveEndHamiltonian hHs).of_le one_le_two) hx) hxp hu hv hvp
      (by linarith) (hcb.mono fun _ h ↦ h.1),
    hcb.mono fun _ h ↦ h.1, hcb.mono fun _ h ↦ h.2, ?_⟩
  -- Far out, the field along `w_R` read in the recentred chart is the one read through `ψ`.
  exact ae_norm_floerConformalJetCoeff_preglueAffineEnd_comp_transferCoeff_sub_le ω
    (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt hc₀ hc₁
    (fun ζ ↦ (endModelRotation inf (fun t ↦ Je t (v (ζ.1, t))) ζ).comp
      (ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ)) hR2 hgR.2.2.2

/-- **Uniformly bounded right inverses along the pair of pants pre-glued at a recentred output
end.** Let `0 ≤ c ≤ 1`, and let `u` be a map of the pair of pants `S = ℂ ∖ {0, 1}`, `C¹` on `S`,
whose linearized coefficient field on conformal jets for the cylindrical weight is essentially
bounded on `S`, and which beyond the height `T₀ ≥ 2` of the output end recentred at `c`, in the
chart `ζ ↦ φ'_∞(ζ) + (c, 0)`, solves the Floer equation for structures `J_∞(t)` and the translate by
`(c, 0)` of the pair-of-pants perturbation of period-one `C²` Hamiltonians `H_q`. Let `v` be a `C¹`
Floer cylinder of the end datum `H'_∞(t) dt`, of period one in `t`, with bounded coefficients.
Suppose that `u` read in the recentred chart converges to an orbit `x` in `C¹` at the exponential
rate `κ > 0` as `s → ∞`, and `v` as `s → -∞`. If the linearized operators
`D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight and `D_v : W^{1,2}(ℝ × S¹) → L²` have
bounded right inverses, then there is a constant `C₁` such that for every large gluing parameter
`R` the linearized operator along the map `w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the
recentred output end has a right inverse of norm at most `C₁`. The perturbation of the member `c`
of the input-exchange family has such components far out on the output end
(`TauCeti.Floer.exchangePerturbation_add_components_eq_of_one_lt_fst_positiveEndCoord`). -/
theorem exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _) :
    ∃ C₁, ∀ᶠ R in atTop, ∃ Q : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
        ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
        (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
          (preglueAffineEnd c 1 inf x u v R)).comp Q = ContinuousLinearMap.id ℝ _ ∧
        ‖Q‖ ≤ C₁ := by
  obtain ⟨hN, hMGc, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  -- The bound on the transfer along the recentred output end.
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  -- The linear gluing estimate along the recentred chart.
  set Φc := (positiveEndBandChart inf).translate (c, 0)
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  obtain ⟨δ, hδ, R₀, Cg, hglue⟩ := Φc.exists_forall_ge_exists_rightInverse_jetOperator_endGluing
    (Tr := recentredFarEndTransfer hc₀ hc₁) (coe_recentredFarEndTransfer hc₀ hc₁)
    (memLp_transferCoeff_translate_endCutoff hc₀ hc₁) hτ
    (fun _ hζ ↦ transferCoeff_translate_endCutoff_of_three_le hζ) hM hN hMGc hNG (Q₁ := Qu)
    (by rwa [floerConformalSobolevOperator_def] at hQu)
    (jetOperator_comp_comp_operatorMultiplication_eq_id hRot hRot' hFv
      (.of_forall fun ζ ↦ endModelRotation_comp_endModelRotation_neg inf _ ζ)
      (by rwa [floerSobolevOperator_def] at hQv)) B
  refine ⟨Cg, ?_⟩
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  obtain ⟨Q, hQ, hQn⟩ := hglue R hR _ hM' hMB hcore hend
  exact ⟨Q, by rwa [floerConformalSobolevOperator_def], hQn⟩

/-- **The index along the pair of pants pre-glued at a recentred output end is additive.** Under
the hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`, with the
linearized operators `D_u : W^{1,2}_0(S) → L²(S)` of the cylindrical weight and
`D_v : W^{1,2}(ℝ × S¹) → L²` Fredholm instead of having bounded right inverses, for every large
gluing parameter `R` the linearized operator `D_{w_R}` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end is Fredholm, and
`ind D_{w_R} = ind D_u + ind D_v`. This is the counterpart for a recentred output end of
`eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueEnd`. -/
theorem eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    (hDu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).IsFredholm)
    (hDv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).IsFredholm) :
    ∀ᶠ R in atTop,
      (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
          (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R)).IsFredholm ∧
        (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueAffineEnd c 1 inf x u v R)).index =
          (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
            (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).index +
            (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
              (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).index := by
  obtain ⟨hN, hMGc, hNG, B, hglued⟩ :=
    exists_forall_pos_eventually_floerConformalJetCoeff_preglueAffineEnd_glued ω hH hHs hc₀ hc₁
      hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx' hM
  -- The bound on the transfer along the recentred output end, and the lower bound on its scale
  -- far out.
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_translate_endCutoff_le (V := V) hc₀ hc₁
  obtain ⟨a, hρ⟩ := exists_forall_one_le_translate_scale_mul_sqrt_cylindricalWeight c
  obtain ⟨hRot, hRot', hFv⟩ := memLp_endModelRotation_and_floerJetCoeff ω hHs hJe hv hvB
  rw [floerConformalSobolevOperator_def] at hDu
  rw [floerSobolevOperator_def] at hDv
  -- The rotation `a' + b' J_t(v)` is invertible, so rotating `D_v` keeps it Fredholm of the same
  -- index.
  obtain ⟨hDv', hindv⟩ :=
    isFredholm_and_index_jetOperator_endModelRotation_comp inf hRot hRot' hFv hDv
  -- The index additivity of the linear gluing along the recentred chart, whose chart is `C²`.
  set Φc := (positiveEndBandChart inf).translate (c, 0)
  have hφ : ContDiff ℝ 2 Φc.chart :=
    (positiveEndBandChart inf).contDiff_translate_chart (contDiff_positiveEndBandChart_chart inf) _
  obtain ⟨δ, hδ, R₀, hglue⟩ := Φc.exists_forall_ge_isFredholm_and_index_jetOperator_endGluing_eq
    (Tr := recentredFarEndTransfer hc₀ hc₁) (a := max 3 a) measurable_cylindricalWeight hφ
    (fun _ _ hK ↦ exists_forall_le_fst_translate_positiveEndBandChart_chart_notMem c hK)
    (coe_recentredFarEndTransfer hc₀ hc₁) (memLp_transferCoeff_translate_endCutoff hc₀ hc₁) hτ
    (fun _ hζ ↦ transferCoeff_translate_endCutoff_of_three_le (le_of_max_le_left hζ))
    (fun ζ hζ ↦ hρ ζ (le_of_max_le_right hζ)) hM
    hN hMGc hNG hDu hDv' B
  filter_upwards [hglued δ hδ, eventually_ge_atTop R₀] with R ⟨hM', hMB, hcore, hend⟩ hR
  obtain ⟨hF, hind⟩ := hglue R hR _ hM' hMB hcore hend
  rw [hindv] at hind
  simp only [floerConformalSobolevOperator_def, floerSobolevOperator_def]
  exact ⟨hF, hind⟩

/-- **The kernel along the pair of pants pre-glued at a recentred output end.** Under the
hypotheses of
`exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd`, suppose
moreover that the kernels of `D_u` and `D_v` are finite-dimensional, as they are along regular
Floer pairs of pants and cylinders between nondegenerate orbits. Then for every large gluing
parameter `R` the kernel of the linearized operator `D_{w_R}` along the map
`w_R = preglueAffineEnd c 1 ∞ x u v R` pre-glued at the recentred output end is
finite-dimensional, and `dim ker D_{w_R} = dim ker D_u + dim ker D_v`. This is the counterpart for
a recentred output end of
`eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueEnd`. -/
theorem eventually_finiteDimensional_and_finrank_ker_floerConformalSobolevOperator_preglueAffineEnd
    (ω : SymplecticForm V) {H : Puncture → ℝ → V → ℝ} (hH : ∀ q, Periodic (H q) 1)
    (hHs : ContDiff ℝ 2 (uncurry (H inf))) {c : ℝ} (hc₀ : 0 ≤ c) (hc₁ : c ≤ 1)
    {Je : ℝ → V → AlmostComplexStructure V}
    (hJe : ContDiff ℝ 1 fun p : ℝ × V ↦ (Je p.1 p.2).toLinearMap.toContinuousLinearMap)
    (hJep : Periodic Je 1) {J : ℝ × ℝ → V → AlmostComplexStructure V}
    (hJ : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 1
      (fun p : (ℝ × ℝ) × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap) (z, y))
    {T₀ : ℝ} (hT₀ : 2 ≤ T₀)
    (hJeq : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → J (positiveEndChart inf ζ + (c, 0)) = Je ζ.2)
    {Ks Kt : ℝ × ℝ → V → ℝ}
    (hKs : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Ks) (z, y))
    (hKt : ∀ z ∈ thricePuncturedSphereReal, ∀ y, ContDiffAt ℝ 2 (uncurry Kt) (z, y))
    (hK : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 →
      Ks (positiveEndChart inf ζ + (c, 0)) = (fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y 1) ∧
      Kt (positiveEndChart inf ζ + (c, 0)) = fun y ↦ pairOfPantsPerturbation H
        (Complex.equivRealProdCLM.symm (positiveEndChart inf ζ)) y Complex.I)
    {x : ℝ → V}
    (hx : ∀ t, HasDerivAt x (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t)) t)
    (hxp : Periodic x 1) {u v : ℝ × ℝ → V} (hu : ContDiffOn ℝ 1 u thricePuncturedSphereReal)
    (hF : ∀ ζ : ℝ × ℝ, T₀ ≤ ζ.1 → IsComplexLinearMap (AlmostComplexStructure.product ℝ)
      (J (positiveEndChart inf ζ + (c, 0)) (u (positiveEndChart inf ζ + (c, 0))))
      (ω.perturbedFDeriv Ks Kt u (positiveEndChart inf ζ + (c, 0)) : ℝ × ℝ →ₗ[ℝ] V))
    (hv : ContDiff ℝ 1 v) (hvp : ∀ s, Periodic (fun t ↦ v (s, t)) 1)
    (hvF : ∀ z, ω.floerOperator (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v z = 0)
    {Bv : ℝ} (hvB : ∀ ζ, ‖ω.floerJetCoeff (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v ζ‖ ≤ Bv)
    {C κ : ℝ} (hκ : 0 < κ)
    (hux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (positiveEndChart inf (s, t) + (c, 0)) - x t‖ ≤ C * Real.exp (-(κ * s)))
    (hdux' : ∀ᶠ s in atTop, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ (fun ζ ↦ u (positiveEndChart inf ζ + (c, 0))) (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤
          C * Real.exp (-(κ * s)))
    (hvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1, ‖v (s, t) - x t‖ ≤ C * Real.exp (κ * s))
    (hdvx' : ∀ᶠ s in atBot, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖fderiv ℝ v (s, t) - (snd ℝ ℝ ℝ).smulRight
        (ω.hamiltonianVectorField (positiveEndHamiltonian H inf t) (x t))‖ ≤ C * Real.exp (κ * s))
    (hM : MemLp (ω.floerConformalJetCoeff cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u) ∞
        (volume.restrict thricePuncturedSphereReal))
    {Qu : Lp V 2 (volume.restrict thricePuncturedSphereReal) →L[ℝ]
      ConformalSobolev.H1 V thricePuncturedSphereReal cylindricalWeight}
    (hQu : (ω.floerConformalSobolevOperator thricePuncturedSphereReal cylindricalWeight
      (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).comp Qu =
        ContinuousLinearMap.id ℝ _)
    {Qv : Lp V 2 StripSobolev.stripMeasure →L[ℝ] CylinderSobolev.W1p V 2}
    (hQv : (ω.floerSobolevOperator 2 (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun p ↦ positiveEndHamiltonian H inf p.2) v).comp Qv =
        ContinuousLinearMap.id ℝ _)
    [FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
      cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker]
    [FiniteDimensional ℝ (ω.floerSobolevOperator 2
      (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker] :
    ∀ᶠ R in atTop,
      FiniteDimensional ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
          cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
            (preglueAffineEnd c 1 inf x u v R)).ker ∧
        Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
            cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt
              (preglueAffineEnd c 1 inf x u v R)).ker =
          Module.finrank ℝ (ω.floerConformalSobolevOperator thricePuncturedSphereReal
              cylindricalWeight (fun z y ↦ (J z y).toLinearMap.toContinuousLinearMap) Ks Kt u).ker +
            Module.finrank ℝ (ω.floerSobolevOperator 2
              (fun p y ↦ (Je p.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
                (fun p ↦ positiveEndHamiltonian H inf p.2) v).ker := by
  -- A right inverse makes each piece onto, hence Fredholm of index the dimension of its kernel.
  have hsu := surjective_of_comp_eq_id hQu
  have hsv := surjective_of_comp_eq_id hQv
  obtain ⟨C₁, hQ⟩ :=
    exists_eventually_exists_rightInverse_floerConformalSobolevOperator_preglueAffineEnd ω hH hHs
      hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux' hvx' hdvx'
      hM hQu hQv
  filter_upwards [eventually_isFredholm_and_index_floerConformalSobolevOperator_preglueAffineEnd
    ω hH hHs hc₀ hc₁ hJe hJep hJ hT₀ hJeq hKs hKt hK hx hxp hu hF hv hvp hvF hvB hκ hux' hdux'
    hvx' hdvx' hM (IsFredholm.of_surjective hsu) (IsFredholm.of_surjective hsv), hQ]
    with R ⟨hFw, hind⟩ ⟨Q, hQR, _⟩
  -- The index of the onto operator along `w_R` is the dimension of its kernel.
  have := hFw.finite_ker
  refine ⟨this, ?_⟩
  rw [index_of_surjective _ (surjective_of_comp_eq_id hQR), index_of_surjective _ hsu,
    index_of_surjective _ hsv] at hind
  exact_mod_cast hind

end SymplecticForm

end TauCeti

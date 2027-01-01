/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.MeasureTheory.Group.QuotientMeasure.Height
public import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.RapidDecay
public import TauCeti.RepresentationTheory.Automorphic.CuspidalSpectrum.Basic
public import TauCeti.RepresentationTheory.Automorphic.RightTranslation
public import TauCeti.RepresentationTheory.Automorphic.Smoothing.LocallyIntegrable
import TauCeti.RepresentationTheory.Automorphic.ConstantTerm.LocallyIntegrable

/-!
# Convolution bounds on the cuspidal spectrum from reduction theory

Let `G` be a real Lie group, `D` a locally profinite group, `Γ` a closed subgroup of `G × D`, and
`ν` a right invariant measure on `Γ \ (G × D)`. For a class `u` in `Lᵖ(Γ \ (G × D))` and an adelic
test function `F`, the function `R(F) u` is smooth on `G × D` and left invariant under `Γ`. All its
derivatives are of the form `R(F') u`. If `u` is cuspidal for a family `N` of subgroups, then so is
`R(F) u`.

Let `H` be a height on `G × D` whose restriction to `G` has an integrable negative power. As long as
the component of `x` in `D` remains in a compact set, `R(F) u (x)` is bounded by a constant times
`H x ^ n * ‖u‖`, with an exponent `n` that depends on neither `F` nor `u`. Suppose now that at every
point `x` of a subset `S` of `G × D`, with relatively compact projection to `D`, one of the
subgroups `N i` is contracted into `H x ^ (-ε) • B`, for a compact subset `B` of the Lie algebra and
some `ε > 0`. By reduction theory this is so near infinity in a Siegel set, for the unipotent
radicals of the maximal parabolic subgroups. Then for cuspidal `u` the bound for `R(F) u` on `S`
improves to `H x ^ k * |R(F) u (x)| ≤ C * ‖u‖` for every `k`. If moreover `S` covers the complement
of a compact subset of `Γ \ (G × D)`, this gives the convolution bounds from which Gelfand and
Piatetski-Shapiro deduce that the cuspidal spectrum is discrete.

## Main results

* `Subgroup.exists_forall_norm_smoothing_coeFn_Lp_le`: the growth of `R(F) u`, uniformly in `u`, for
  components in `D` in a compact set.
* `Subgroup.smoothing_coeFn_Lp_mem_cuspidalFunctions`: `R(F) u` is cuspidal if `u` is.
* `Subgroup.exists_forall_pow_mul_norm_smoothing_coeFn_Lp_le`: rapid decay of `R(F) u` on `S`, for
  `u` cuspidal, with constants proportional to `‖u‖`.
* `Subgroup.hasConvolutionBounds_cuspidalLp_of_isContractedAt`: the convolution bounds.

## References

* R. Godement, *The spectral decomposition of cusp-forms*, Proc. Sympos. Pure Math. 9 (1966),
  225–234.
* A. Borel and H. Jacquet, *Automorphic forms and automorphic representations*, Proc. Sympos. Pure
  Math. 33, Part 1 (1979), 189–202, §4.6.
* C. Mœglin and J.-L. Waldspurger, *Spectral decomposition and Eisenstein series*, Cambridge Tracts
  in Mathematics 113 (1995), §I.2.
-/

public section

noncomputable section

open MeasureTheory Measure MulAction Set TauCeti
open TauCeti.AdelicTestFunction (smoothing smoothing_apply toFunction)
open scoped ContDiff ENNReal Manifold NNReal Pointwise TensorProduct Topology

namespace Subgroup

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] {I : ModelWithCorners ℝ E M} [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [ChartedSpace M G] [Group G] [LieGroup I ∞ G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G]
  {D : Type*} [Group D] [TopologicalSpace D] [NonarchimedeanGroup D] [LocallyCompactSpace D]
  [SecondCountableTopology D] [T2Space D] [MeasurableSpace D] [BorelSpace D]
  (Γ : Subgroup (G × D)) [IsClosed (Γ : Set (G × D))]
  {ν : Measure (orbitRel.Quotient Γ (G × D))} [IsFiniteMeasureOnCompacts ν] [NeZero ν]
  [SMulInvariantMeasure (G × D)ᵐᵒᵖ (orbitRel.Quotient Γ (G × D)) ν]
  {μ : Measure G} [μ.IsHaarMeasure] {m : Measure D} [m.IsHaarMeasure] {p : ℝ≥0∞} [Fact (1 ≤ p)]
  {H : GroupHeight (G × D)}

/-- **Uniform moderate growth of smoothed classes.** For a height `H` on `G × D` whose restriction
to `G` has an integrable negative power there is an exponent `N` such that, for every adelic test
function `F`, the function `R(F) u` is bounded by a constant times `H y ^ N * ‖u‖` for all classes
`u` in `Lᵖ(Γ \ (G × D))`, as long as the component of `y` in `D` remains in a compact set. -/
theorem exists_forall_norm_smoothing_coeFn_Lp_le (hH : H.restrictFst.HasIntegrableInvPow μ) :
    ∃ N : ℕ, ∀ (F : AdelicTestFunction I G D) {L : Set D}, IsCompact L →
      ∃ C : ℝ≥0, ∀ (u : Lp ℂ p ν) (y : G × D), y.2 ∈ L →
        ‖(smoothing (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u) F).val y‖ ≤
          C * H y ^ N * ‖u‖ := by
  obtain ⟨N, hN⟩ :=
    Γ.exists_forall_setLIntegral_eNorm_coeFn_Lp_comp_mk_mul_le (ν := ν) (p := p) (m := m)
      (V := ℂ) hH
  refine ⟨N, fun F L hL ↦ ?_⟩
  obtain ⟨C, hC⟩ := hN F.hasCompactSupport_toFunction hL
  obtain ⟨B, hB⟩ :=
    F.hasCompactSupport_toFunction.exists_bound_of_continuous F.continuous_toFunction
  refine ⟨B.toNNReal * C, fun u y hy ↦ ?_⟩
  have key : ‖(smoothing (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u) F).val y‖ₑ ≤
      B.toNNReal * (C * ENNReal.ofReal (H y ^ N) * ‖u‖ₑ) :=
    calc ‖(smoothing (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u) F).val y‖ₑ
        = ‖∫ x in tsupport (toFunction I G D F),
            toFunction I G D F x * u (Quotient.mk (orbitRel Γ (G × D)) (y * x)) ∂μ.prod m‖ₑ := by
          rw [smoothing_apply, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by
            rw [image_eq_zero_of_notMem_tsupport hx, zero_mul]]
      _ ≤ ∫⁻ x in tsupport (toFunction I G D F),
            B.toNNReal * ‖u (Quotient.mk (orbitRel Γ (G × D)) (y * x))‖ₑ ∂μ.prod m := by
          refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun x ↦ ?_)
          rw [eNorm_mul]
          gcongr
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (hB x)
      _ ≤ B.toNNReal * (C * ENNReal.ofReal (H y ^ N) * ‖u‖ₑ) := by
          rw [lintegral_const_mul' _ _ ENNReal.coe_ne_top]
          gcongr
          exact hC u y hy
  rw [← toReal_eNorm]
  refine (ENNReal.toReal_mono (by finiteness) key).trans_eq ?_
  simp [ENNReal.toReal_ofReal (pow_nonneg (H.nonneg y) N), mul_assoc]

/-- The function `R(F) u`, for a class `u` in `Lᵖ(Γ \ (G × D))`, is left invariant under `Γ`. -/
theorem smoothing_coeFn_Lp_mem_leftInvariant (u : Lp ℂ p ν) (F : AdelicTestFunction I G D) :
    smoothing (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u) F ∈
      adelicSmoothFunctions.leftInvariant I Γ :=
  AdelicTestFunction.smoothing_mem_leftInvariant _ F fun γ hγ x ↦ by
    rw [Γ.orbitRel_mk_mul_of_mem hγ]

/-- **The smooth representative of `R(F) u`.** The integral `∫ x, F x • R(x) u` in
`Lᵖ(Γ \ (G × D))`, `p < ∞`, is the class of the smooth function
`R(F) u : y ↦ ∫ x, F x * u (y * x)`: for almost every coset `q`, the two agree at all
representatives of `q`. -/
theorem coeFn_integral_toFunction_smul_lpRightTranslation_ae_eq_smoothing (hp : p ≠ ⊤)
    (u : Lp ℂ p ν) (F : AdelicTestFunction I G D) :
    ∀ᵐ q ∂ν, ∀ y, Quotient.mk (orbitRel Γ (G × D)) y = q →
      (∫ x, toFunction I G D F x • lpRightTranslation (G × D) ℂ ℂ p ν x u ∂μ.prod m : Lp ℂ p ν) q =
        (smoothing (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u) F).val y := by
  have : LocallyCompactSpace (orbitRel.Quotient Γ (G × D)) :=
    isOpenQuotientMap_quotientMk.locallyCompactSpace
  have : SecondCountableTopology (orbitRel.Quotient Γ (G × D)) :=
    ContinuousConstSMul.secondCountableTopology
  filter_upwards [coeFn_integral_smul_lpRightTranslation_ae_eq_integral_smul (μ := μ.prod m) hp
    F.continuous_toFunction F.hasCompactSupport_toFunction u] with q hq y hy
  subst hy
  simpa only [orbitRel.Quotient.smul_mk, op_smul_eq_mul, smoothing_apply, smul_eq_mul] using hq

section Cuspidal

variable {ι : Type*} {N : ι → Subgroup (G × D)} [∀ i, LocallyCompactSpace (N i)]
  [∀ i, DiscreteTopology (Γ.subgroupOf (N i))] [∀ i, CompactSpace (N i ⧸ Γ.subgroupOf (N i))]

/-- **Smoothing preserves cuspidality.** If the class `u` in `Lᵖ(Γ \ (G × D))` is cuspidal for the
family `N`, then all constant terms of the smooth function `R(F) u` along the subgroups `N i` vanish
identically. -/
theorem smoothing_coeFn_Lp_mem_cuspidalFunctions {u : Lp ℂ p ν} (hu : u ∈ Γ.cuspidalLp ℂ p ν N ℂ)
    (F : AdelicTestFunction I G D) :
    (⟨_, Γ.smoothing_coeFn_Lp_mem_leftInvariant (μ := μ) (m := m) u F⟩ :
      adelicSmoothFunctions.leftInvariant I Γ) ∈ adelicSmoothFunctions.cuspidalFunctions I Γ N := by
  refine adelicSmoothFunctions.mem_cuspidalFunctions_iff_forall_apply.2 fun i g ↦ ?_
  have h := Γ.constantTerm_integral_smul_comp_mul (N i) F.continuous_toFunction
    F.hasCompactSupport_toFunction (Γ.stronglyMeasurable_coeFn_Lp_comp_mk u)
    (fun γ hγ x ↦ by rw [Γ.orbitRel_mk_mul_of_mem hγ.1])
    (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u) g
  simp only [smul_eq_mul,
    ← smoothing_apply (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u)] at h
  refine h.trans (integral_eq_zero_of_ae ?_)
  filter_upwards [(measurePreserving_mul_left (μ.prod m) g).quasiMeasurePreserving.ae
    ((Γ.mem_cuspidalLp_iff (μ.prod m)).1 hu i)] with y hy
  simpa using .inr hy

variable {S : Set (G × D)} {L : Set D} {ε : ℝ}

/-- **Rapid decay of smoothed cuspidal classes, uniformly in the class.** Let `H` be a height on
`G × D` whose restriction to `G` has an integrable negative power, and `S` a subset of `G × D` whose
projection to `D` lies in a compact set. Suppose that for every open subgroup `J` of `D` there is a
compact subset `B` of the Lie algebra such that at every point `x` of `S` one of the subgroups `N i`
is contracted into `H x ^ (-ε) • B`, where `ε > 0`. Then for every adelic test function `F` and
every `k` there is a constant `C` with `H x ^ k * |R(F) u (x)| ≤ C * ‖u‖` for all cuspidal classes
`u` in `Lᵖ(Γ \ (G × D))` and all `x ∈ S`. -/
theorem exists_forall_pow_mul_norm_smoothing_coeFn_Lp_le
    (hH : H.restrictFst.HasIntegrableInvPow μ) (hL : IsCompact L) (hSL : ∀ x ∈ S, x.2 ∈ L)
    (hε : 0 < ε)
    (hS : ∀ J : Subgroup D, IsOpen (J : Set D) → ∃ B : Set (GroupLieAlgebra I G), IsCompact B ∧
      ∀ x ∈ S, ∃ i, IsContractedAt I Γ (N i) J (H x ^ (-ε) • B) x)
    (F : AdelicTestFunction I G D) (k : ℕ) :
    ∃ C : ℝ≥0, ∀ u ∈ Γ.cuspidalLp ℂ p ν N ℂ, ∀ x ∈ S,
      H x ^ k * ‖(smoothing (Γ.locallyIntegrable_coeFn_Lp_comp_mk (μ.prod m) u) F).val x‖ ≤
        C * ‖u‖ := by
  classical
  obtain ⟨J, hJ⟩ := F.exists_openSubgroup_forall_toFunction_eq
  obtain ⟨B, hB, hSB⟩ := hS J.toSubgroup J.isOpen
  obtain ⟨n, hn⟩ := Γ.exists_forall_norm_smoothing_coeFn_Lp_le (ν := ν) (p := p) (m := m)
    (I := I) hH
  obtain ⟨a, ha⟩ := exists_nat_ge ((n + k) / ε)
  rw [div_le_iff₀ hε] at ha
  obtain ⟨T, Ω, C₀, hΩ, hC₀, h⟩ :=
    adelicSmoothFunctions.exists_forall_norm_apply_mul_le_of_isContractedAt Γ J.toSubgroup hB 1 a
      (isCompact_singleton (x := (1 : G)))
  -- The derivatives of `R(F) u` occurring in the estimate are smoothings of `u` as well.
  choose F' hF' using
    AdelicTestFunction.exists_forall_representation_smoothing_eq (μ := μ) (m := m) F
  choose C hC using fun v ↦ hn (F' v) hL
  obtain ⟨c, hc0, hc⟩ :=
    H.exists_forall_mem_mul_le (hΩ.prod (isCompact_singleton (x := (1 : D))))
  refine ⟨C₀.toNNReal * ((∑ v ∈ T, C v) * c.toNNReal ^ n), fun u hu x hx ↦ ?_⟩
  obtain ⟨i, hi⟩ := hSB x hx
  have hHx := H.pos x
  have hr : |H x ^ (-ε)| = H x ^ (-ε) := abs_of_nonneg (by positivity)
  have key := h (N i) ⟨_, Γ.smoothing_coeFn_Lp_mem_leftInvariant (μ := μ) (m := m) u F⟩
    (AdelicTestFunction.smoothing_mem_level _ F fun w hw g t ↦ (hJ w hw g t).1)
    (adelicSmoothFunctions.mem_cuspidalFunctions_iff.1
      (Γ.smoothing_coeFn_Lp_mem_cuspidalFunctions hu F) i)
    (H x ^ (-ε)) x (hr.trans_le (Real.rpow_le_one_of_one_le_of_nonpos (H.one_le x) (by linarith)))
    hi ((∑ v ∈ T, C v : ℝ≥0) * (c * H x) ^ n * ‖u‖) (by positivity) (fun v hv y hy ↦ ?_) 1 rfl
  · rw [Prod.mk_one_one, mul_one, hr, ← Real.rpow_mul_natCast hHx.le] at key
    have hexp : H x ^ (k + (-ε * a + n) : ℝ) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (H.one_le x) (by linarith)
    rw [Real.rpow_add hHx, Real.rpow_add hHx, Real.rpow_natCast, Real.rpow_natCast] at hexp
    calc _ ≤ H x ^ k * (C₀ * H x ^ (-ε * a) * ((∑ v ∈ T, C v : ℝ≥0) * (c * H x) ^ n * ‖u‖)) := by
          gcongr
      _ = C₀ * ((∑ v ∈ T, C v : ℝ≥0) * c ^ n) * ‖u‖ *
            (H x ^ k * (H x ^ (-ε * a) * H x ^ n)) := by ring
      _ ≤ C₀ * ((∑ v ∈ T, C v : ℝ≥0) * c ^ n) * ‖u‖ := mul_le_of_le_one_right (by positivity) hexp
      _ = _ := by simp [hC₀, hc0.le]
  · rw [hF' v]
    refine (hC v u _ (by simpa using hSL x hx)).trans ?_
    have hCv : C v ≤ ∑ v ∈ T, C v := Finset.single_le_sum (fun _ _ ↦ zero_le) hv
    have hy' := (hc (y, 1) ⟨hy, rfl⟩ x).2.1
    have := H.nonneg (x * (y, 1))
    gcongr

/-- **Convolution bounds on the cuspidal spectrum from reduction theory.** Let `H` be a height on
`G × D` whose restriction to `G` has an integrable negative power, and `S` a subset of `G × D` whose
projection to `D` lies in a compact set, and which covers the complement of a compact subset `Ω` of
`Γ \ (G × D)`. Suppose that for every open subgroup `J` of `D` there is a compact subset `B` of the
Lie algebra such that at every point `x` of `S` one of the subgroups `N i` is contracted into
`H x ^ (-ε) • B`, where `ε > 0`. Then the cuspidal subspace of `L²(Γ \ (G × D))` has convolution
bounds. If `ν` is finite, it therefore decomposes discretely with finite multiplicities, by
`Subgroup.HasConvolutionBounds.isDiscretelyDecomposable_cuspidalLpRightTranslation` and
`Subgroup.HasConvolutionBounds.finiteDimensional_contIntertwiningMap_cuspidalLpRightTranslation`. -/
theorem hasConvolutionBounds_cuspidalLp_of_isContractedAt
    (hH : H.restrictFst.HasIntegrableInvPow μ) (hL : IsCompact L) (hSL : ∀ x ∈ S, x.2 ∈ L)
    {Ω : Set (orbitRel.Quotient Γ (G × D))} (hΩ : IsCompact Ω)
    (hSΩ : Ωᶜ ⊆ Quotient.mk (orbitRel Γ (G × D)) '' S) (hε : 0 < ε)
    (hS : ∀ J : Subgroup D, IsOpen (J : Set D) → ∃ B : Set (GroupLieAlgebra I G), IsCompact B ∧
      ∀ x ∈ S, ∃ i, IsContractedAt I Γ (N i) J (H x ^ (-ε) • B) x) :
    Γ.HasConvolutionBounds (μ.prod m) (Γ.cuspidalLp ℂ 2 ν N ℂ) := by
  refine (Γ.hasConvolutionBounds_iff _ _).2 fun U hU ↦ ?_
  obtain ⟨F, f, hFf, hf0, hf1, hfU⟩ :=
    AdelicTestFunction.exists_toFunction_eq_ofReal_support_subset (I := I) hU
  have hre : f = fun x ↦ (toFunction I G D F x).re := funext fun x ↦ by rw [hFf, Complex.ofReal_re]
  obtain ⟨C, hC⟩ := Γ.exists_forall_pow_mul_norm_smoothing_coeFn_Lp_le (ν := ν) (p := 2) (m := m)
    hH hL hSL hε hS F 0
  refine ⟨f, hre ▸ Complex.continuous_re.comp F.continuous_toFunction,
    hre ▸ F.hasCompactSupport_toFunction.comp_left Complex.zero_re, hf0,
    fun h ↦ hf1 (congrFun h _), hfU, Ω, hΩ, C, fun u hu ↦ ?_⟩
  filter_upwards [Γ.coeFn_integral_toFunction_smul_lpRightTranslation_ae_eq_smoothing (μ := μ)
    (m := m) ENNReal.ofNat_ne_top u F] with q hq hqΩ
  obtain ⟨x, hx, rfl⟩ := hSΩ hqΩ
  simp only [← hFf, hq x rfl]
  simpa using hC u hu x hx

end Cuspidal

end Subgroup

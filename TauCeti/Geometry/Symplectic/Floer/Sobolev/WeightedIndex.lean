/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.DegenerateEnd
public import TauCeti.Geometry.Symplectic.Floer.Sobolev.Parametrix
import TauCeti.Analysis.Normed.Group.Basic
import TauCeti.Analysis.Normed.Operator.LinearPMap.CommonDomain.Spectrum
import TauCeti.Analysis.SpecialFunctions.SmoothSegmentPath
import TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.Cylinder
import TauCeti.Geometry.Symplectic.Floer.Sobolev.PathOfLoops
import TauCeti.MeasureTheory.Function.LpSeminorm.ContinuousOn
import TauCeti.Topology.Algebra.Module.ComplexSmulI

/-!
# The index of the weighted linearized Floer operator at possibly degenerate ends

Let `F` be a finite-dimensional complex inner product space with symplectic form
`ω = Im ⟪·, ·⟫`, and let `D_u - c(s) : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` be the linearized
Floer operator along a continuous map `u` of the cylinder, conjugated by an exponential weight
`e^{κ(s)}` of slope `c = κ'` (`TauCeti.SymplecticForm.floerWeightedSobolevOperator`), for Floer data
`(i, K_s, K_t)` cylindrical near the ends with end Hamiltonians `H₋` and `H₊`, and a continuous
slope equal to `δ₋` near `-∞` and to `δ₊` near `∞`. Let the loops of `u` converge uniformly to
one-periodic loops `x₋` at `-∞` and `x₊` at `∞`, and write `S±_t = dX_{H±_t}(x±(t))`. When the
shifted fields `S±_t - δ± i` have nondegenerate return maps, that is when `δ±` are not
eigenvalues of the asymptotic operators `A± = i (d/dt - S±)`, the operator is Fredholm
(`TauCeti.SymplecticForm.isFredholm_floerWeightedSobolevOperator_of_cylindrical`). This file
computes its index. The ends need not be nondegenerate: only the shifted ends need to be.

* **The trajectory operator.** The index of `D_u - c(s)` is that of the trajectory operator
  `v ↦ (ι ∘ v)' + (i (d/dt - S(s)) - λ(s) ι) v` for every continuous path of loops `S` from `S₋`
  to `S₊` and every continuous slope `λ` from `δ₋` to `δ₊`
  (`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_familyDomainTrajectoryOperator`).
* **The Conley–Zehnder formula.** Hence the index is `CZ(Ψ₊) - CZ(Ψ₋)`, where `Ψ±` are the
  propagators on `[0, 1]` of `ζ' = (S±_t - δ± i) ζ`
  (`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_conleyZehnderIndex_sub`). Writing
  `CZ(A - δ)` for `CZ(Ψ_δ)`, the index is `CZ(A₊ - δ₊) - CZ(A₋ - δ₋)`: the decay weight
  `e^{δ |s|}` shifts the asymptotic operator to `A₊ - δ` at the positive end and to `A₋ + δ` at
  the negative end, and the Conley–Zehnder indices are read at these shifted operators.
* **Crossing eigenvalues.** Moving the end weights from `δ±` to `δ±'` changes the index by the
  signed numbers of eigenvalues of `A₋` from `δ₋` to `δ₋'` and of `A₊` from `δ₊'` to `δ₊`,
  counted with multiplicity
  (`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_add_finsum_sub_finsum`). In
  particular, as a decay weight increases through one exceptional value `e` at either end, the
  index decreases by the dimension of the eigenspace `ker (A± - e)` crossed
  (`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_sub_finrank_atTop`,
  `TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_sub_finrank_atBot`).

The proof compares `D_u - c(s)` with the cylinder operator `∂s + i (∂t - (S(s) - λ(s) i))` of the
path of loops `S - λ i`, whose index is that of the trajectory operator by slicing
(`TauCeti.CylinderSobolev.index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator`). The
two operators have the same principal part `∂s + i ∂t`, and far out on the ends their zeroth-order
parts both approach `-i (S±_t - δ± i)`: for `D_u - c(s)` because `u(s, ·) → x±` uniformly, for the
model because `S - λ i → S± - δ± i`. So their difference acts on values only and vanishes at
infinity, which makes it compact from `W^{1,2}` to `L²` and leaves the index unchanged
(`TauCeti.CylinderSobolev.isFredholm_and_index_eq_of_tendsto_zero`). The index of the trajectory
operator is computed in `TauCeti.Geometry.Symplectic.Floer.AsymptoticOperator.DegenerateEnd`.

## References

* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), 143–229, Lecture 2 (exponential weights at the ends).
* R. B. Lockhart and R. C. McOwen, *Elliptic differential operators on noncompact manifolds*,
  Ann. Scuola Norm. Sup. Pisa Cl. Sci. (4) 12 (1985), 409–447 (the index on weighted spaces
  changes only at the exceptional weights, by the dimension of the crossed asymptotic
  eigenspace).
-/

public section

noncomputable section

open Complex Filter Function MeasureTheory Module Set Topology TopologicalSpace
open scoped NNReal ENNReal InnerProductSpace

namespace TauCeti.SymplecticForm

open CylinderSobolev
open StripSobolev (stripMeasure)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private local instance : CompleteSpace F := FiniteDimensional.completeSpace ℂ F

local notation "μ₀" => (volume.restrict ((⊤ : Opens ℝ) : Set ℝ))

/-- The inclusion `H¹(S¹, F) → H⁰(S¹, F)` as a real-linear map. -/
local notation "ι" =>
  ContinuousLinearMap.restrictScalars ℝ (CircleSobolev.inclusion (E := F) zero_le_one)

/-- The complex structure `i` of `F` as a continuous real-linear map. -/
local notation "J₀" =>
  LinearMap.toContinuousLinearMap
    (AlmostComplexStructure.toLinearMap (AlmostComplexStructure.ofComplexModule F))

/-- The constant loop `i • id`. -/
local notation "K₀" =>
  ContinuousMap.const (AddCircle (1 : ℝ)) (I • ContinuousLinearMap.id ℝ F)

/-- The coefficient fields of the stationary cylinder operators `∂s + i (∂t - A_t)` and
`∂s + i (∂t - B_t)` are within `‖A_t - B_t‖` of each other at `(s, t)`. -/
private theorem norm_stationaryJetCoeff_sub_le (A B : ℝ → F →L[ℝ] F) (z : ℝ × ℝ) :
    ‖Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) A z -
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) B z‖ ≤
        ‖A z.2 - B z.2‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  have hv : (Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) A z -
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F) B z) v =
        I • ((B z.2 - A z.2) v.1) := by
    simp only [sub_apply, Floer.stationaryJetCoeff_apply,
      AlmostComplexStructure.ofComplexModule_apply, smul_sub]
    abel
  rw [hv, norm_smul, norm_I, one_mul, norm_sub_rev (A z.2)]
  exact ((B z.2 - A z.2).le_opNorm v.1).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le v) (norm_nonneg _))

/-- A shift `A - δ ι` of the asymptotic operator `A = i (d/dt - S)` of a loop `S` is invertible
exactly when the return map of `ζ' = (S_t - δ i) ζ` has no nonzero fixed vector. -/
private theorem isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero
    (S : C(AddCircle (1 : ℝ), F →L[ℝ] F)) (δ : ℝ) :
    (I • CircleSobolev.loopOperator 1 S - δ • ι).IsInvertible ↔
      LinearMap.det ((1 - dysonSeriesLeft (fun r : ℝ ↦ S r - δ • J₀) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) ≠ 0 := by
  rw [← CircleSobolev.I_smul_loopOperator_sub_smul_const_I,
    ContinuousLinearMap.isInvertible_I_smul_iff,
    CircleSobolev.isInvertible_loopOperator_iff_det_ne_zero, Floer.coe_sub_smul_const_I]
  simp

/-- Far out on an end where the data are `(i, 0, H_t)`, the slope is `δ`, the loops of `u`
converge uniformly to a loop `x`, and the path of loops `S'` approaches `S_x - δ i` for the
linearized fields `S_x(t) = dX_{H_t}(x(t))`, the coefficient field of `D_u - c(s)` is uniformly
close to that of the cylinder operator `∂s + i (∂t - S'(s, t))`. -/
private theorem eventually_norm_floerJetCoeff_sub_smul_fst_sub_le (ω : SymplecticForm F)
    {Ks Kt : ℝ × ℝ → F → ℝ} {u : ℝ × ℝ → F} {H : ℝ → F → ℝ} (hH : ContDiff ℝ 2 (uncurry H))
    {x : ℝ → F} (hx : Continuous x) {Sx : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSx : ∀ t : ℝ, Sx t = fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) {c : ℝ → ℝ} {δ : ℝ}
    {S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} {l : Filter ℝ}
    (hux : TendstoUniformlyOn (fun s t ↦ u (s, t)) x l (Icc 0 1))
    (hl : ∀ᶠ s in l, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = H t) (hcl : ∀ᶠ s in l, c s = δ)
    (hS'l : Tendsto S' l (𝓝 (Sx - δ • K₀))) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ s in l, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u (s, t) - c s • ContinuousLinearMap.fst ℝ F (F × F) -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ S' s t) (s, t)‖ ≤ ε := by
  filter_upwards [eventually_norm_floerJetCoeff_sub_lt ω J₀ hH hx hux hl (half_pos hε),
    (Metric.tendsto_nhds (α := C(AddCircle (1 : ℝ), F →L[ℝ] F))).1 hS'l (ε / 2) (half_pos hε),
    hcl] with s h₁ h₂ h₃ t ht
  -- Compare both with the stationary operator `∂s + i (∂t - (S_x(t) - δ i))` of the end.
  have hSt : fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) - δ • J₀ - S' s t =
      (Sx - δ • K₀ - S' s) t := by
    ext v
    simp [hSx, AlmostComplexStructure.ofComplexModule_apply]
  have h₄ : ‖Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) - δ • J₀) (s, t) -
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ S' s t) (s, t)‖ ≤ ε / 2 := by
    refine (norm_stationaryJetCoeff_sub_le _ _ (s, t)).trans ?_
    dsimp only
    rw [hSt]
    refine ((ContinuousMap.norm_coe_le_norm _ _).trans_eq (norm_sub_rev _ _)).trans ?_
    rw [← dist_eq_norm]
    exact h₂.le
  have hsplit : ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u (s, t) -
      c s • ContinuousLinearMap.fst ℝ F (F × F) -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ S' s t) (s, t) =
      (ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u (s, t) -
        ω.floerJetCoeff (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) (s, t)) +
      (ω.floerJetCoeff (fun _ _ ↦ J₀) (fun _ _ ↦ 0) (fun w ↦ H w.2) (fun w ↦ x w.2) (s, t) -
          δ • ContinuousLinearMap.fst ℝ F (F × F) -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ S' s t) (s, t)) := by
    rw [h₃]
    abel
  rw [hsplit, floerJetCoeff_sub_smul_fst_eq_stationaryJetCoeff]
  refine le_trans (norm_add_le (E := F × F × F →L[ℝ] F) _ _) ?_
  linarith [(h₁ t ht).le]

/-- Far out on both ends, the coefficient field of `D_u - c(s)` is uniformly close to that of the
cylinder operator `∂s + i (∂t - S'(s, t))` of a path of loops `S'` from `S₋ - δ₋ i` to
`S₊ - δ₊ i`, where `S±_t = dX_{H±_t}(x±(t))`. -/
private theorem exists_forall_ae_norm_floerJetCoeff_sub_smul_fst_sub_le (ω : SymplecticForm F)
    {Ks Kt : ℝ × ℝ → F → ℝ} {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u : ℝ × ℝ → F}
    (hcyl : Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Ks
      Kt (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
      (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Hm Hp R u)
    (hHm : ContDiff ℝ 2 (uncurry Hm)) {xm : ℝ → F} (hxm : Continuous xm)
    (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
    (hHp : ContDiff ℝ 2 (uncurry Hp)) {xp : ℝ → F} (hxp : Continuous xp)
    (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1)) {c : ℝ → ℝ}
    {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    {S' : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hbot : Tendsto S' atBot (𝓝 (Sm - δm • K₀)))
    (htop : Tendsto S' atTop (𝓝 (Sp - δp • K₀))) {ε : ℝ} (hε : 0 < ε) :
    ∃ T, ∀ᵐ z ∂stripMeasure, T < |z.1| →
      ‖ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u z - c z.1 • ContinuousLinearMap.fst ℝ F (F × F) -
        Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
          (fun t : ℝ ↦ S' z.1 t) z‖ ≤ ε := by
  obtain ⟨a, ha⟩ := eventually_atBot.1 (eventually_norm_floerJetCoeff_sub_smul_fst_sub_le ω hHm
    hxm hSm huxm (hcyl.eventually_atBot.mono fun s hs t ↦ ((hs t).self_of_nhds).2)
    (eventually_atBot.2 ⟨-R, hcm⟩) hbot hε)
  obtain ⟨b, hb⟩ := eventually_atTop.1 (eventually_norm_floerJetCoeff_sub_smul_fst_sub_le ω hHp
    hxp hSp huxp (hcyl.eventually_atTop.mono fun s hs t ↦ ((hs t).self_of_nhds).2)
    (eventually_atTop.2 ⟨R, hcp⟩) htop hε)
  refine ⟨max (-a) b, ?_⟩
  filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc)] with z hz hzT
  rcases lt_abs.1 hzT with h | h
  · exact hb z.1 (by linarith [le_max_right (-a) b]) z.2 hz.2
  · exact ha z.1 (by linarith [le_max_left (-a) b]) z.2 hz.2

variable (ω : SymplecticForm F) (hω : ∀ v w, ω v w = (inner ℂ v w).im) {Ks Kt : ℝ × ℝ → F → ℝ}
  {Hm Hp : ℝ → F → ℝ} {R : ℝ} {u : ℝ × ℝ → F}
  (hcyl : Floer.IsCylindricalNearEnds (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Ks Kt
    (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F)
    (fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) Hm Hp R u)
  (hu : Continuous u)
  (hHm : ContDiff ℝ 3 (uncurry Hm)) (hHmper : Periodic Hm 1) {xm : ℝ → F}
  (hxm : ContDiff ℝ 1 xm) (hxmper : Periodic xm 1)
  (huxm : TendstoUniformlyOn (fun s t ↦ u (s, t)) xm atBot (Icc 0 1))
  (hHp : ContDiff ℝ 3 (uncurry Hp)) (hHpper : Periodic Hp 1) {xp : ℝ → F}
  (hxp : ContDiff ℝ 1 xp) (hxpper : Periodic xp 1)
  (huxp : TendstoUniformlyOn (fun s t ↦ u (s, t)) xp atTop (Icc 0 1))

include hω hcyl hu hHm hHmper hxm hxmper huxm hHp hHpper hxp hxpper huxp

/-- **The index of the weighted linearized Floer operator is the index of a trajectory
operator.** Let `F` be a finite-dimensional complex inner product space whose symplectic form `ω`
is `Im ⟪·, ·⟫`, and let the Floer data `(i, K_s, K_t)` be cylindrical near the ends, equal to
`(i, 0, H₋_t)` for `s ≤ -R` and to `(i, 0, H₊_t)` for `s ≥ R`, with one-periodic, jointly `C³` end
Hamiltonians `H±`. Let the loops of the continuous map `u` converge uniformly on `[0, 1]` to
one-periodic `C¹` loops `x±` at `±∞`, let the slope `c` be continuous and equal to `δ₋` for
`s ≤ -R` and to `δ₊` for `s ≥ R`, and let the shifted fields `S±_t - δ± i` have nondegenerate
return maps, where `S±_t = dX_{H±_t}(x±(t))`. Then for every continuous path of loops `S` from
`S₋` to `S₊` and every continuous slope `λ` from `δ₋` to `δ₊`, the realization
`D_u - c(s) : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the weighted linearized Floer operator has the
index of the trajectory operator `v ↦ (ι ∘ v)' + (i (d/dt - S(s)) - λ(s) ι) v` from
`L²(ℝ, H¹(S¹, F)) ∩ W^{1,2}(ℝ, H⁰(S¹, F))` to `L²(ℝ, H⁰(S¹, F))`. -/
theorem index_floerWeightedSobolevOperator_eq_familyDomainTrajectoryOperator {c : ℝ → ℝ}
    (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) - δm • J₀) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) ≠ 0)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) - δp • J₀) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) ≠ 0)
    {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    {S : ℝ → C(AddCircle (1 : ℝ), F →L[ℝ] F)} (hS : Continuous S)
    (hbot : Tendsto S atBot (𝓝 Sm)) (htop : Tendsto S atTop (𝓝 Sp))
    {lam : ℝ → ℝ} (hlam : Continuous lam) (hlbot : Tendsto lam atBot (𝓝 δm))
    (hltop : Tendsto lam atTop (𝓝 δp))
    {AL : Lp (CircleSobolev 1 F →L[ℝ] CircleSobolev 0 F) ∞ μ₀}
    (hAL : AL =ᵐ[μ₀] fun s ↦ I • CircleSobolev.loopOperator 1 (S s) - lam s • ι) :
    (ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c).index =
      (WeakDerivStep.familyDomainTrajectoryOperator (p := 2) ι AL).index := by
  -- The model is the cylinder operator `∂s + i (∂t - S'(s, t))` of the path `S' = S - λ i`.
  have hS'c : Continuous fun s ↦ S s - lam s • K₀ := hS.sub (hlam.smul continuous_const)
  obtain ⟨B, hB⟩ := exists_forall_norm_le_of_tendsto (F := C(AddCircle (1 : ℝ), F →L[ℝ] F)) hS'c
    (hbot.sub (hlbot.smul_const K₀)) (htop.sub (hltop.smul_const K₀))
  obtain ⟨M₀, hM₀def⟩ : ∃ M₀ : ℝ × ℝ → F × F × F →L[ℝ] F, M₀ = fun z ↦
      Floer.stationaryJetCoeff (fun _ ↦ AlmostComplexStructure.ofComplexModule F)
        (fun t : ℝ ↦ (S z.1 - lam z.1 • K₀) t) z := ⟨_, rfl⟩
  have hM₀ : ∀ᵐ z ∂stripMeasure, ∀ v,
      M₀ z v = v.2.1 + I • (v.2.2 - (S z.1 - lam z.1 • K₀) z.2 v.1) :=
    ae_of_all _ fun z v ↦ by
      simp only [hM₀def, Floer.stationaryJetCoeff_apply,
        AlmostComplexStructure.ofComplexModule_apply]
  have hM₀b : MemLp M₀ ∞ stripMeasure := memLp_of_ae_apply_eq hS'c
    ⟨B, fun s t ↦ ((S s - lam s • K₀).norm_coe_le_norm t).trans (hB s)⟩ hM₀
  -- The coefficient field `M` of `D_u - c(s)` is essentially bounded.
  obtain ⟨M, hMdef⟩ : ∃ M : ℝ × ℝ → F × F × F →L[ℝ] F, M = fun z ↦
      ω.floerJetCoeff (fun _ _ ↦ J₀) Ks Kt u z - c z.1 • ContinuousLinearMap.fst ℝ F (F × F) :=
    ⟨_, rfl⟩
  have hm : ∀ᶠ s in atBot, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = Hm t :=
    hcyl.eventually_atBot.mono fun s hs t ↦ ((hs t).self_of_nhds).2
  have hp : ∀ᶠ s in atTop, ∀ t, Ks (s, t) = 0 ∧ Kt (s, t) = Hp t :=
    hcyl.eventually_atTop.mono fun s hs t ↦ ((hs t).self_of_nhds).2
  obtain ⟨Bc, hBc⟩ := exists_forall_norm_le_of_eventually_eq hc
    (eventually_atBot.2 ⟨-R, hcm⟩) (eventually_atTop.2 ⟨R, hcp⟩)
  have hMb : MemLp M ∞ stripMeasure := by
    rw [hMdef]
    exact memLp_floerJetCoeff_sub_smul_fst ω (memLp_floerJetCoeff_const ω J₀ hu
      hcyl.contDiffAt_hamiltonianS hcyl.contDiffAt_hamiltonianT (hHm.of_le (by norm_num))
      hxm.continuous huxm hm (hHp.of_le (by norm_num)) hxp.continuous huxp hp) hc.measurable hBc
  -- `M` and `M₀` agree on the derivatives, and far out on the ends they are close. So the
  -- model differs from `D_u - c(s)` by a compact operator, and has its index.
  have hval : ∀ᵐ z ∂stripMeasure, ∀ a b : F, M z (0, a, b) = M₀ z (0, a, b) :=
    ae_of_all _ fun z a b ↦ by
      rw [hMdef, hM₀def]
      simp [floerJetCoeff_apply, Floer.stationaryJetCoeff_apply,
        AlmostComplexStructure.ofComplexModule_apply]
  have hlim : ∀ ε > 0, ∃ T, ∀ᵐ z ∂stripMeasure, T < |z.1| → ‖M z - M₀ z‖ ≤ ε := fun ε hε ↦ by
    rw [hMdef, hM₀def]
    exact exists_forall_ae_norm_floerJetCoeff_sub_smul_fst_sub_le ω hcyl
      (hHm.of_le (by norm_num)) hxm.continuous huxm (hHp.of_le (by norm_num)) hxp.continuous
      huxp hcm hcp hSm hSp (hbot.sub (hlbot.smul_const K₀)) (htop.sub (hltop.smul_const K₀)) hε
  have hFu := ω.isFredholm_floerWeightedSobolevOperator_of_cylindrical hω hcyl hu hc hcm hcp hHm
    hHmper hxm hxmper hdetm huxm hHp hHpper hxp hxpper hdetp huxp
  rw [floerWeightedSobolevOperator_def, ← hMdef] at hFu ⊢
  rw [← (isFredholm_and_index_eq_of_tendsto_zero ENNReal.ofNat_ne_top hMb hM₀b hval hlim
    hFu).2]
  -- The model has the index of the trajectory operator of its path of loops.
  exact index_jetOperator_comp_subtypeL_eq_familyDomainTrajectoryOperator
    (S := fun s ↦ S s - lam s • K₀) hM₀b hM₀
    (hAL.mono fun s hs ↦ hs.trans (CircleSobolev.I_smul_loopOperator_sub_smul_const_I 1 _ _).symm)

/-- **The index of the weighted linearized Floer operator is the Conley–Zehnder difference of the
shifted ends.** Let `F` be a finite-dimensional complex inner product space whose symplectic form
`ω` is `Im ⟪·, ·⟫`, and let the Floer data `(i, K_s, K_t)` be cylindrical near the ends, equal to
`(i, 0, H₋_t)` for `s ≤ -R` and to `(i, 0, H₊_t)` for `s ≥ R`, with one-periodic, jointly `C³` end
Hamiltonians `H±`. Let the loops of the continuous map `u` converge uniformly on `[0, 1]` to
one-periodic `C¹` loops `x±` at `±∞`, and let the slope `c` be continuous and equal to `δ₋` for
`s ≤ -R` and to `δ₊` for `s ≥ R`. Let `Ψ±` be the propagators on `[0, 1]` of
`ζ' = (dX_{H±_t}(x±(t)) - δ± i) ζ`, and suppose that their return maps `Ψ±(1)` have no nonzero
fixed vector. Then the realization `D_u - c(s) : W^{1,2}(ℝ × S¹, F) → L²(ℝ × S¹, F)` of the
linearized Floer operator conjugated by the weight `e^{κ(s)}`, `κ' = c`, has index
`CZ(Ψ₊) - CZ(Ψ₋)`. The return maps of `ζ' = dX_{H±_t}(x±(t)) ζ` themselves may have fixed
vectors: this is the index at degenerate ends. -/
theorem index_floerWeightedSobolevOperator_eq_conleyZehnderIndex_sub {c : ℝ → ℝ}
    (hc : Continuous c) {δm δp : ℝ} (hcm : ∀ s ≤ -R, c s = δm) (hcp : ∀ s, R ≤ s → c s = δp)
    (hdetm : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) - δm • J₀) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) ≠ 0)
    (hdetp : LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) - δp • J₀) 1 : F →L[ℝ] F) :
        F →ₗ[ℝ] F) ≠ 0)
    {Bm Bp : F →L[ℝ] F} (Ψm : Path 1 Bm) (Ψp : Path 1 Bp)
    (hΨm : ∀ t v w, imInnerSymplecticForm F (Ψm t v) (Ψm t w) = imInnerSymplecticForm F v w)
    (hΨp : ∀ t v w, imInnerSymplecticForm F (Ψp t v) (Ψp t w) = imInnerSymplecticForm F v w)
    (hΨmf : ∀ t : unitInterval, Ψm t = dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) - δm • J₀) t)
    (hΨpf : ∀ t : unitInterval, Ψp t = dysonSeriesLeft (fun t ↦
      fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) - δp • J₀) t) :
    ((ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c).index : ℝ) =
      (imInnerSymplecticForm F).conleyZehnderIndex Ψp hΨp -
        (imInnerSymplecticForm F).conleyZehnderIndex Ψm hΨm := by
  -- The linearized fields `S±_t = dX_{H±_t}(x±(t))` as loops of infinitesimally symplectic maps.
  obtain ⟨Sm, hSm, -, hSmω⟩ :=
    ω.exists_loop_eq_fderiv_hamiltonianVectorField_of_forall_eq_im_inner hω hHm hHmper hxm hxmper
  obtain ⟨Sp, hSp, -, hSpω⟩ :=
    ω.exists_loop_eq_fderiv_hamiltonianVectorField_of_forall_eq_im_inner hω hHp hHpper hxp hxpper
  have hfm : (fun r : ℝ ↦ Sm r - δm • J₀) =
      fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t) - δm • J₀ := by
    simp only [hSm]
  have hfp : (fun r : ℝ ↦ Sp r - δp • J₀) =
      fun t ↦ fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t) - δp • J₀ := by
    simp only [hSp]
  -- Read the index along the smooth segments from `S₋` to `S₊` and from `δ₋` to `δ₊`.
  have hSc := continuous_smoothSegmentPath Sm Sp
  have hlam := continuous_smoothSegmentPath δm δp
  have hAc : Continuous fun s ↦ I • CircleSobolev.loopOperator 1 (smoothSegmentPath Sm Sp s) -
      smoothSegmentPath δm δp s • ι :=
    (CircleSobolev.continuous_I_smul_loopOperator 1 hSc).sub (hlam.smul continuous_const)
  have hAL := hAc.memLp_top_of_tendsto
    ((CircleSobolev.tendsto_I_smul_loopOperator 1 (tendsto_smoothSegmentPath_atBot Sm Sp)).sub
      ((tendsto_smoothSegmentPath_atBot δm δp).smul_const ι))
    ((CircleSobolev.tendsto_I_smul_loopOperator 1 (tendsto_smoothSegmentPath_atTop Sm Sp)).sub
      ((tendsto_smoothSegmentPath_atTop δm δp).smul_const ι)) μ₀
  rw [index_floerWeightedSobolevOperator_eq_familyDomainTrajectoryOperator ω hω hcyl hu hHm hHmper
    hxm hxmper huxm hHp hHpper hxp hxpper huxp hc hcm hcp hdetm hdetp hSm hSp hSc
    (tendsto_smoothSegmentPath_atBot Sm Sp) (tendsto_smoothSegmentPath_atTop Sm Sp) hlam
    (tendsto_smoothSegmentPath_atBot δm δp) (tendsto_smoothSegmentPath_atTop δm δp)
    hAL.coeFn_toLp]
  open Floer in
  exact index_familyDomainTrajectoryOperator_I_smul_loopOperator_sub_smul_eq_conleyZehnderIndex_sub
    hSc (tendsto_smoothSegmentPath_atBot Sm Sp) (tendsto_smoothSegmentPath_atTop Sm Sp) hSmω hSpω
    hlam (tendsto_smoothSegmentPath_atBot δm δp) (tendsto_smoothSegmentPath_atTop δm δp)
    ((isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero Sm δm).2 (hfm ▸ hdetm))
    ((isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero Sp δp).2 (hfp ▸ hdetp))
    hAL.coeFn_toLp Ψm Ψp hΨm hΨp (fun t ↦ by rw [hΨmf, hfm]) (fun t ↦ by rw [hΨpf, hfp])

/-- **Moving the weights across the spectra of the ends.** In the setting of
`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_familyDomainTrajectoryOperator`, let
`c` and `c'` be continuous slopes equal to `δ₋` and `δ₋'` for `s ≤ -R` and to `δ₊` and `δ₊'` for
`s ≥ R`, and let `A± = i (d/dt - S±)` be the asymptotic operators of the loops
`S±_t = dX_{H±_t}(x±(t))`, with `A₋ - δ₋ ι`, `A₋ - δ₋' ι`, `A₊ - δ₊ ι` and `A₊ - δ₊' ι` invertible.
Then the index of `D_u - c'(s)` is that of `D_u - c(s)` plus the signed number of eigenvalues of
`A₋` crossed from `δ₋` to `δ₋'` and the signed number of eigenvalues of `A₊` crossed from `δ₊'` to
`δ₊`, counted with multiplicity. The ends may be degenerate and the crossed eigenvalues need not
be `0`. -/
theorem index_floerWeightedSobolevOperator_eq_add_finsum_sub_finsum {c c' : ℝ → ℝ}
    (hc : Continuous c) (hc' : Continuous c') {δm δp δm' δp' : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) (hcm' : ∀ s ≤ -R, c' s = δm')
    (hcp' : ∀ s, R ≤ s → c' s = δp') {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    (hm : (I • CircleSobolev.loopOperator 1 Sm - δm • ι).IsInvertible)
    (hm' : (I • CircleSobolev.loopOperator 1 Sm - δm' • ι).IsInvertible)
    (hp : (I • CircleSobolev.loopOperator 1 Sp - δp • ι).IsInvertible)
    (hp' : (I • CircleSobolev.loopOperator 1 Sp - δp' • ι).IsInvertible) :
    (ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c').index =
      (ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c).index +
        (∑ᶠ e ∈ Ioo δm δm',
            (Module.finrank ℝ (I • CircleSobolev.loopOperator 1 Sm - e • ι).ker : ℤ) -
          ∑ᶠ e ∈ Ioo δm' δm,
            (Module.finrank ℝ (I • CircleSobolev.loopOperator 1 Sm - e • ι).ker : ℤ)) +
        (∑ᶠ e ∈ Ioo δp' δp,
            (Module.finrank ℝ (I • CircleSobolev.loopOperator 1 Sp - e • ι).ker : ℤ) -
          ∑ᶠ e ∈ Ioo δp δp',
            (Module.finrank ℝ (I • CircleSobolev.loopOperator 1 Sp - e • ι).ker : ℤ)) := by
  -- Read both indices along the smooth segment from `S₋` to `S₊`, with the smooth segments
  -- between the end weights as slopes.
  have hSc := continuous_smoothSegmentPath Sm Sp
  have hbot := tendsto_smoothSegmentPath_atBot Sm Sp
  have htop := tendsto_smoothSegmentPath_atTop Sm Sp
  have hAL {a b : ℝ} := ((CircleSobolev.continuous_I_smul_loopOperator 1 hSc).sub
    ((continuous_smoothSegmentPath a b).smul continuous_const)).memLp_top_of_tendsto
    ((CircleSobolev.tendsto_I_smul_loopOperator 1 hbot).sub
      ((tendsto_smoothSegmentPath_atBot a b).smul_const ι))
    ((CircleSobolev.tendsto_I_smul_loopOperator 1 htop).sub
      ((tendsto_smoothSegmentPath_atTop a b).smul_const ι)) μ₀
  have hdet {Sx : C(AddCircle (1 : ℝ), F →L[ℝ] F)} {H : ℝ → F → ℝ} {x : ℝ → F}
      (hSx : ∀ t : ℝ, Sx t = fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t)) {δ : ℝ}
      (h : (I • CircleSobolev.loopOperator 1 Sx - δ • ι).IsInvertible) :
      LinearMap.det ((1 - dysonSeriesLeft (fun t ↦
        fderiv ℝ (ω.hamiltonianVectorField (H t)) (x t) - δ • J₀) 1 : F →L[ℝ] F) :
          F →ₗ[ℝ] F) ≠ 0 := by
    rw [isInvertible_I_smul_loopOperator_sub_smul_iff_det_ne_zero] at h
    simpa only [hSx] using h
  rw [index_floerWeightedSobolevOperator_eq_familyDomainTrajectoryOperator ω hω hcyl hu hHm
      hHmper hxm hxmper huxm hHp hHpper hxp hxpper huxp hc' hcm' hcp' (hdet hSm hm')
      (hdet hSp hp') hSm hSp hSc hbot htop (continuous_smoothSegmentPath δm' δp')
      (tendsto_smoothSegmentPath_atBot δm' δp') (tendsto_smoothSegmentPath_atTop δm' δp')
      hAL.coeFn_toLp,
    index_floerWeightedSobolevOperator_eq_familyDomainTrajectoryOperator ω hω hcyl hu hHm
      hHmper hxm hxmper huxm hHp hHpper hxp hxpper huxp hc hcm hcp (hdet hSm hm)
      (hdet hSp hp) hSm hSp hSc hbot htop (continuous_smoothSegmentPath δm δp)
      (tendsto_smoothSegmentPath_atBot δm δp) (tendsto_smoothSegmentPath_atTop δm δp)
      hAL.coeFn_toLp]
  exact Floer.index_familyDomainTrajectoryOperator_sub_smul_eq_add_finsum_sub_finsum hSc hbot htop
    (ω.im_inner_apply_add_eq_zero_of_fderiv_hamiltonianVectorField hω
      (fun t ↦ ((hHm.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSm)
    (ω.im_inner_apply_add_eq_zero_of_fderiv_hamiltonianVectorField hω
      (fun t ↦ ((hHp.of_le (by norm_num)).comp (contDiff_prodMk_right t)).contDiffAt) hSp)
    (continuous_smoothSegmentPath δm δp) (continuous_smoothSegmentPath δm' δp')
    (tendsto_smoothSegmentPath_atBot δm δp) (tendsto_smoothSegmentPath_atBot δm' δp')
    (tendsto_smoothSegmentPath_atTop δm δp) (tendsto_smoothSegmentPath_atTop δm' δp') hm hm' hp
    hp' hAL.coeFn_toLp hAL.coeFn_toLp

/-- **Raising a decay weight at `+∞` through an eigenvalue lowers the index by its
multiplicity.** In the setting of
`TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_add_finsum_sub_finsum`, let the
slopes `c` and `c'` both equal `δ₋` for `s ≤ -R`, with `A₋ - δ₋ ι` invertible, and equal `δ₊` and
`δ₊' > δ₊` for `s ≥ R`. If `e ∈ (δ₊, δ₊')` is the only possible eigenvalue of `A₊` in `[δ₊, δ₊']`,
then the index of `D_u - c'(s)` is that of `D_u - c(s)` minus the dimension of the eigenspace
`ker (A₊ - e ι)`. Since `e^{κ(s)}` with `κ' = δ₊ > 0` is a decay weight on the positive tail, this
says that the index drops by the crossed multiplicity as the decay weight there increases. -/
theorem index_floerWeightedSobolevOperator_eq_sub_finrank_atTop {c c' : ℝ → ℝ}
    (hc : Continuous c) (hc' : Continuous c') {δm δp δp' e : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) (hcm' : ∀ s ≤ -R, c' s = δm)
    (hcp' : ∀ s, R ≤ s → c' s = δp') {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    (hm : (I • CircleSobolev.loopOperator 1 Sm - δm • ι).IsInvertible) (he : e ∈ Ioo δp δp')
    (hgap : ∀ e' ∈ Icc δp δp', e' ≠ e →
      (I • CircleSobolev.loopOperator 1 Sp - e' • ι).IsInvertible) :
    (ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c').index =
      (ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c).index -
        Module.finrank ℝ (I • CircleSobolev.loopOperator 1 Sp - e • ι).ker := by
  have hδ : δp < δp' := he.1.trans he.2
  rw [index_floerWeightedSobolevOperator_eq_add_finsum_sub_finsum ω hω hcyl hu hHm hHmper hxm
      hxmper huxm hHp hHpper hxp hxpper huxp hc hc' hcm hcp hcm' hcp' hSm hSp hm hm
      (hgap δp ⟨le_rfl, hδ.le⟩ he.1.ne) (hgap δp' ⟨hδ.le, le_rfl⟩ he.2.ne'),
    Ioo_self, Ioo_eq_empty (not_lt.2 hδ.le),
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank he fun e' he' hne ↦
      LinearMap.ker_eq_bot.2 (hgap e' (Ioo_subset_Icc_self he') hne).injective]
  simp [sub_eq_add_neg]

/-- **Lowering the slope at `-∞` through an eigenvalue lowers the index by its multiplicity.** In
the setting of `TauCeti.SymplecticForm.index_floerWeightedSobolevOperator_eq_add_finsum_sub_finsum`,
let the slopes `c` and `c'` both equal `δ₊` for `s ≥ R`, with `A₊ - δ₊ ι` invertible, and equal
`δ₋` and `δ₋' < δ₋` for `s ≤ -R`. If `e ∈ (δ₋', δ₋)` is the only possible eigenvalue of `A₋` in
`[δ₋', δ₋]`, then the index of `D_u - c'(s)` is that of `D_u - c(s)` minus the dimension of the
eigenspace `ker (A₋ - e ι)`. Since `e^{κ(s)}` with `κ' = δ₋ < 0` is a decay weight on the negative
tail, this says that the index drops by the crossed multiplicity as the decay weight there
increases. -/
theorem index_floerWeightedSobolevOperator_eq_sub_finrank_atBot {c c' : ℝ → ℝ}
    (hc : Continuous c) (hc' : Continuous c') {δm δm' δp e : ℝ} (hcm : ∀ s ≤ -R, c s = δm)
    (hcp : ∀ s, R ≤ s → c s = δp) (hcm' : ∀ s ≤ -R, c' s = δm')
    (hcp' : ∀ s, R ≤ s → c' s = δp) {Sm Sp : C(AddCircle (1 : ℝ), F →L[ℝ] F)}
    (hSm : ∀ t : ℝ, Sm t = fderiv ℝ (ω.hamiltonianVectorField (Hm t)) (xm t))
    (hSp : ∀ t : ℝ, Sp t = fderiv ℝ (ω.hamiltonianVectorField (Hp t)) (xp t))
    (hp : (I • CircleSobolev.loopOperator 1 Sp - δp • ι).IsInvertible) (he : e ∈ Ioo δm' δm)
    (hgap : ∀ e' ∈ Icc δm' δm, e' ≠ e →
      (I • CircleSobolev.loopOperator 1 Sm - e' • ι).IsInvertible) :
    (ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c').index =
      (ω.floerWeightedSobolevOperator (fun _ _ ↦ J₀) Ks Kt u c).index -
        Module.finrank ℝ (I • CircleSobolev.loopOperator 1 Sm - e • ι).ker := by
  have hδ : δm' < δm := he.1.trans he.2
  rw [index_floerWeightedSobolevOperator_eq_add_finsum_sub_finsum ω hω hcyl hu hHm hHmper hxm
      hxmper huxm hHp hHpper hxp hxpper huxp hc hc' hcm hcp hcm' hcp' hSm hSp
      (hgap δm ⟨hδ.le, le_rfl⟩ he.2.ne') (hgap δm' ⟨le_rfl, hδ.le⟩ he.1.ne) hp hp,
    Ioo_self, Ioo_eq_empty (not_lt.2 hδ.le),
    ContinuousLinearMap.finsum_mem_Ioo_finrank_ker_sub_smul_eq_finrank he fun e' he' hne ↦
      LinearMap.ker_eq_bot.2 (hgap e' (Ioo_subset_Icc_self he') hne).injective]
  simp [sub_eq_add_neg]

end TauCeti.SymplecticForm

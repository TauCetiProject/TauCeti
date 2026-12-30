/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.JHolomorphic.RiemannSurface
import TauCeti.Geometry.Symplectic.ExistsCompatible
import TauCeti.Geometry.Symplectic.Floer.Compactness.UniformLimit
import TauCeti.Topology.Compactness.LocallyCompact
import TauCeti.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.InnerProductSpace.EuclideanDist
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# Uniform convergence of pseudoholomorphic curves is convergence in `C¹`

Let `u_n` be smooth pseudoholomorphic curves converging locally uniformly. Then their first
derivatives converge locally uniformly too, and the limit is a `C¹` pseudoholomorphic curve. No
bound on the derivatives or on the energy is assumed: where the derivatives blow up a sphere bubbles
off, and the maps do not converge uniformly.

For the coordinate equation `∂ₜu = A(u) ∂ₛu` on an open subset of `ℂ`, with `A` a `C¹` field of
complex structures on an open subset of a finite-dimensional vector space, this is
`TauCeti.tendstoLocallyUniformlyOn_fderiv_of_cauchyRiemann`. It is the unperturbed case of the
theorem for Floer solutions in a symplectic vector space
(`TauCeti.SymplecticForm.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn`): the
statement is local in the target, where `A` can be replaced by a field defined on the whole vector
space.

For maps of a Riemann surface `S` into an almost complex manifold `N` it says that on the set of
smooth pseudoholomorphic curves the compact-open topology of `C(S, N)` controls the first
derivatives: read in charts, the derivative at `z` of a curve `v` is jointly continuous in `v` and
`z` (`TauCeti.tendsto_fderiv_extChartAt_comp_of_isPseudoholomorphic`). So a condition on
pseudoholomorphic curves that is stable under `C¹`-small perturbations, such as transversality to a
submanifold at a point, is open among pseudoholomorphic curves in the compact-open topology.

## Main results

* `TauCeti.tendstoLocallyUniformlyOn_fderiv_of_cauchyRiemann`: a locally uniform limit of solutions
  of the Cauchy–Riemann equation for a `C¹` almost complex structure is a `C¹` solution, and the
  derivatives converge locally uniformly.
* `TauCeti.tendsto_fderiv_extChartAt_comp_of_isPseudoholomorphic`: the derivative in charts of a
  smooth pseudoholomorphic curve is continuous in the curve, for the compact-open topology, and in
  the point.

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Section 4.2 (rescaling where the derivatives blow up) and
  Appendix B.4 (elliptic bootstrapping).
-/

public section

open Filter Metric Set Topology
open scoped ContDiff Manifold TauCeti.ComplexManifold

namespace TauCeti

section VectorSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {A : E → E →L[ℝ] E} {u : ℕ → ℂ → E} {v : ℂ → E} {U : Set ℂ}

/-- A `C¹` field of complex structures on a neighbourhood of `x₀` agrees near `x₀` with one that is
defined on the whole vector space: compose it with a map into the neighbourhood that is the identity
near `x₀`. -/
private theorem exists_contDiff_comp_self_eventuallyEq {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ 1 A W) (hA2 : ∀ x ∈ W, A x ∘L A x = -.id ℝ E) {x₀ : E} (hx₀ : x₀ ∈ W) :
    ∃ B : E → E →L[ℝ] E, ContDiff ℝ 1 B ∧ (∀ x, B x ∘L B x = -.id ℝ E) ∧ B =ᶠ[𝓝 x₀] A := by
  obtain ⟨R, hR, hRW⟩ := nhds_basis_closedBall.mem_iff.1 (hW.mem_nhds hx₀)
  let χ : ContDiffBump x₀ := ⟨R / 2, R, half_pos hR, half_lt_self hR⟩
  have hρ (x : E) : x₀ + χ x • (x - x₀) ∈ W := by
    refine hRW ?_
    rw [mem_closedBall_iff_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg χ.nonneg]
    rcases le_or_gt R (dist x x₀) with h | h
    · simpa [χ.zero_of_le_dist h] using hR.le
    · rw [dist_eq_norm] at h
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans h.le
  refine ⟨fun x ↦ A (x₀ + χ x • (x - x₀)), hA.comp_contDiff
    (contDiff_const.add (χ.contDiff.smul (contDiff_id.sub contDiff_const))) hρ,
    fun x ↦ hA2 _ (hρ x), ?_⟩
  filter_upwards [χ.eventuallyEq_one] with x hx
  simp [hx]

omit [FiniteDimensional ℝ E] in
/-- The Cauchy–Riemann equation for `w : ℂ → E`, written in linear coordinates `T` of the target and
in the coordinates `ℝ × ℝ` of the domain, is the Floer equation without perturbation, for any
symplectic form. -/
private theorem isComplexLinearMap_perturbedFDeriv_zero_comp_iff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [FiniteDimensional ℝ V] (σ : SymplecticForm V) (T : E ≃L[ℝ] V)
    {B : E →L[ℝ] E} {J : AlmostComplexStructure V} (hJ : ∀ w, J w = T (B (T.symm w))) (w : ℂ → E)
    (y : ℝ × ℝ) :
    IsComplexLinearMap (AlmostComplexStructure.product ℝ) J (σ.perturbedFDeriv (fun _ _ ↦ 0)
        (fun _ _ ↦ 0) (T ∘ w ∘ Complex.equivRealProdCLM.symm) y : ℝ × ℝ →ₗ[ℝ] V) ↔
      fderiv ℝ w (Complex.equivRealProdCLM.symm y) Complex.I =
        B (fderiv ℝ w (Complex.equivRealProdCLM.symm y) 1) := by
  have h1 : Complex.equivRealProdCLM.symm stdComplexLineReal = 1 := by
    simp [stdComplexLineReal, Complex.ext_iff]
  have hI : Complex.equivRealProdCLM.symm stdComplexLineImag = Complex.I := by
    simp [stdComplexLineImag, Complex.ext_iff]
  rw [isComplexLinearMap_stdComplexLine_iff]
  simp [T.comp_fderiv, Complex.equivRealProdCLM.symm.comp_right_fderiv, hJ, h1, hI]

/-- The theorem `TauCeti.tendstoLocallyUniformlyOn_fderiv_of_cauchyRiemann` for a field of complex
structures defined on the whole vector space. -/
private theorem tendstoLocallyUniformlyOn_fderiv_of_forall_comp_self (hA : ContDiff ℝ 1 A)
    (hA2 : ∀ x, A x ∘L A x = -.id ℝ E) (hU : IsOpen U)
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) U)
    (hCR : ∀ᶠ n in atTop, ∀ z ∈ U, fderiv ℝ (u n) z Complex.I = A (u n z) (fderiv ℝ (u n) z 1))
    (hlim : TendstoLocallyUniformlyOn u v atTop U) :
    ContDiffOn ℝ 1 v U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop U ∧
      ∀ z ∈ U, fderiv ℝ v z Complex.I = A (v z) (fderiv ℝ v z 1) := by
  -- Linear coordinates `T` of the target on a Euclidean space, and `e` of the domain on `ℝ × ℝ`.
  let T : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) := toEuclidean
  let e : ℂ ≃L[ℝ] ℝ × ℝ := Complex.equivRealProdCLM
  let J (x : EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) : AlmostComplexStructure
      (EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) :=
    .ofLinearMap ((T : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∘L A (T.symm x) ∘L
      (T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E)) fun w ↦ by
        simpa using congrArg T (DFunLike.congr_fun (hA2 (T.symm x)) (T.symm w))
  have hJ (x w) : J x w = T (A (T.symm x) (T.symm w)) :=
    AlmostComplexStructure.ofLinearMap_apply _ _ w
  obtain ⟨σ, -⟩ := (J 0).exists_tames
  -- In these coordinates the equation is the Floer equation without perturbation.
  have hfl (w : ℂ → E) (y : ℝ × ℝ) := isComplexLinearMap_perturbedFDeriv_zero_comp_iff σ T
    (B := A (w (e.symm y))) (J := J ((T ∘ w ∘ e.symm) y)) (fun a ↦ by simp [hJ]) w y
  have hJA : ContDiff ℝ 1 fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
      (J p.2).toLinearMap.toContinuousLinearMap := by
    have h : ContDiff ℝ 1 fun p : (ℝ × ℝ) × EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) ↦
        (T : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))) ∘L A (T.symm p.2) ∘L
          (T.symm : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) →L[ℝ] E) :=
      contDiff_const.clm_comp
        ((hA.comp (T.symm.contDiff.comp contDiff_snd)).clm_comp contDiff_const)
    convert h using 2 with p
    exact ContinuousLinearMap.ext (hJ p.2)
  have hlim' : TendstoLocallyUniformlyOn (fun n ↦ T ∘ u n ∘ e.symm) (T ∘ v ∘ e.symm) atTop
      (e.symm ⁻¹' U) :=
    (T : E →L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E))).uniformContinuous
      |>.comp_tendstoLocallyUniformlyOn
      (hlim.comp e.symm (mapsTo_preimage _ _) e.symm.continuous.continuousOn)
  obtain ⟨hv, hd, heq⟩ := σ.tendstoLocallyUniformlyOn_fderiv_of_tendstoLocallyUniformlyOn
    (Ks := fun _ _ ↦ 0) (Kt := fun _ _ ↦ 0) (J := fun _ ↦ J) (hU.preimage e.symm.continuous)
    contDiffOn_const contDiffOn_const hJA.contDiffOn
    (hu.mono fun n hn ↦ T.contDiff.comp_contDiffOn
      (hn.comp e.symm.contDiff.contDiffOn (mapsTo_preimage _ _)))
    (hCR.mono fun n hn y hy ↦ (hfl _ y).2 (hn _ hy)) hlim'
  -- Undo the changes of coordinates.
  have hback (w : ℂ → E) : w = T.symm ∘ (T ∘ w ∘ e.symm) ∘ e := by ext; simp
  have hmaps : MapsTo e U (e.symm ⁻¹' U) := fun z hz ↦ by simpa using hz
  have hfd' (w : ℂ → E) (z : ℂ) : fderiv ℝ w z = (T.symm : _ →L[ℝ] E) ∘L
      fderiv ℝ (T ∘ w ∘ e.symm) (e z) ∘L (e : ℂ →L[ℝ] ℝ × ℝ) := by
    rw [T.comp_fderiv, e.symm.comp_right_fderiv]
    ext
    simp
  refine ⟨?_, ?_, fun z hz ↦ by
    have hz' : Complex.equivRealProdCLM.symm (e z) = z := e.symm_apply_apply z
    simpa only [e.symm_apply_apply, hz'] using (hfl v (e z)).1 (heq _ (hmaps hz))⟩
  · rw [hback v]
    exact T.symm.contDiff.comp_contDiffOn (hv.comp e.contDiff.contDiffOn hmaps)
  · simp only [funext (hfd' v), funext (hfd' (u _))]
    exact (((e.symm.arrowCongr T.symm : _ ≃L[ℝ] _) : _ →L[ℝ] ℂ →L[ℝ] E).uniformContinuous
      ).comp_tendstoLocallyUniformlyOn (hd.comp e hmaps e.continuous.continuousOn)

/-- **Uniform convergence of solutions of the Cauchy–Riemann equation is convergence in `C¹`.** Let
`A` be a `C¹` field of complex structures on an open subset `W` of a finite-dimensional vector
space, and let `u n` be smooth solutions of `∂ₜu = A(u) ∂ₛu` on an open set `U ⊆ ℂ`, wherever their
values lie in `W`. If `u n` converges to `v` locally uniformly on `U` and `v` maps `U` into `W`,
then `v` is a `C¹` solution and the derivatives of `u n` converge to that of `v` locally uniformly
on `U`. -/
theorem tendstoLocallyUniformlyOn_fderiv_of_cauchyRiemann {W : Set E} (hW : IsOpen W)
    (hA : ContDiffOn ℝ 1 A W) (hA2 : ∀ x ∈ W, A x ∘L A x = -.id ℝ E) (hU : IsOpen U)
    (hu : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (u n) U)
    (hCR : ∀ᶠ n in atTop, ∀ z ∈ U, u n z ∈ W →
      fderiv ℝ (u n) z Complex.I = A (u n z) (fderiv ℝ (u n) z 1))
    (hlim : TendstoLocallyUniformlyOn u v atTop U) (hv : MapsTo v U W) :
    ContDiffOn ℝ 1 v U ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop U ∧
      ∀ z ∈ U, fderiv ℝ v z Complex.I = A (v z) (fderiv ℝ v z 1) := by
  have hvc : ContinuousOn v U := hlim.continuousOn (hu.mono fun _ h ↦ h.continuousOn).frequently
  -- The statement holds near each point, where `A` agrees with a field defined everywhere.
  have hloc (z₀ : ℂ) (hz₀ : z₀ ∈ U) : ∃ O, IsOpen O ∧ z₀ ∈ O ∧ O ⊆ U ∧ ContDiffOn ℝ 1 v O ∧
      TendstoLocallyUniformlyOn (fun n ↦ fderiv ℝ (u n)) (fderiv ℝ v) atTop O ∧
      ∀ z ∈ O, fderiv ℝ v z Complex.I = A (v z) (fderiv ℝ v z 1) := by
    obtain ⟨B, hB, hB2, hBA⟩ := exists_contDiff_comp_self_eventuallyEq hW hA hA2 (hv hz₀)
    have hBW : {x | B x = A x ∧ x ∈ W} ∈ 𝓝 (v z₀) := hBA.and (hW.mem_nhds (hv hz₀))
    obtain ⟨O, hO, hzO, hOB⟩ := Filter.Tendsto.exists_isOpen_eventually_mapsTo
      ((hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn hvc).1 hlim z₀ hz₀) hBW
    obtain ⟨O', hO'O, hO', hzO'⟩ := _root_.mem_nhds_iff.1 (inter_mem (inter_mem (hO.mem_nhds hzO)
      (hU.mem_nhds hz₀)) ((hvc.continuousAt (hU.mem_nhds hz₀)).preimage_mem_nhds hBW))
    have hO'U : O' ⊆ U := fun z hz ↦ (hO'O hz).1.2
    obtain ⟨h₁, h₂, h₃⟩ := tendstoLocallyUniformlyOn_fderiv_of_forall_comp_self hB hB2 hO'
      (hu.mono fun n hn ↦ hn.mono hO'U) (by
        filter_upwards [hCR, hOB] with n hn hnB z hz
        rw [(hnB (hO'O hz).1.1).1]
        exact hn z (hO'U hz) (hnB (hO'O hz).1.1).2) (hlim.mono hO'U)
    exact ⟨O', hO', hzO', hO'U, h₁, h₂, fun z hz ↦ (hO'O hz).2.1 ▸ h₃ z hz⟩
  refine ⟨fun z hz ↦ ?_, fun s hs z hz ↦ ?_, fun z hz ↦ ?_⟩ <;>
    obtain ⟨O, hO, hzO, -, h₁, h₂, h₃⟩ := hloc z hz
  · exact ((h₁ z hzO).contDiffAt (hO.mem_nhds hzO)).contDiffWithinAt
  · obtain ⟨t, ht, hts⟩ := h₂ s hs z hzO
    rw [hO.nhdsWithin_eq hzO] at ht
    exact ⟨t, mem_nhdsWithin_of_mem_nhds ht, hts⟩
  · exact h₃ z hzO

end VectorSpace

section Manifold

open SmoothAlmostComplexStructure

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℂ) ∞ S]
  [SigmaCompactSpace S] {E H N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace N] [TopologicalSpace.MetrizableSpace N] [ChartedSpace H N] [IsManifold I ∞ N]
  {J : SmoothAlmostComplexStructure I N}

/-- **The derivative of a pseudoholomorphic curve depends continuously on the curve in the
compact-open topology.** Let `u : S → N` be a continuous map from a Riemann surface to an almost
complex manifold, let `z₀` be a point of the target of the chart of `S` at `x`, and suppose that `u`
maps the point with coordinate `z₀` into the chart of `N` at `y`. As smooth pseudoholomorphic curves
`v` converge to `u` in the compact-open topology and `z` converges to `z₀`, the derivatives at `z`
of the coordinate expressions of `v` converge to the derivative at `z₀` of that of `u`. -/
theorem tendsto_fderiv_extChartAt_comp_of_isPseudoholomorphic (J : SmoothAlmostComplexStructure I N)
    (u : C(S, N)) {x : S} {y : N} {z₀ : ℂ} (hz₀ : z₀ ∈ (extChartAt 𝓘(ℝ, ℂ) x).target)
    (hu : u ((extChartAt 𝓘(ℝ, ℂ) x).symm z₀) ∈ (extChartAt I y).source) :
    Tendsto (fun p : C(S, N) × ℂ ↦
        fderiv ℝ (extChartAt I y ∘ p.1 ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) p.2)
      (𝓝[{v | ContMDiff 𝓘(ℝ, ℂ) I ∞ v ∧ IsPseudoholomorphic (ofComplexManifold ℂ S) J v}] u ×ˢ 𝓝 z₀)
      (𝓝 (fderiv ℝ (extChartAt I y ∘ u ∘ (extChartAt 𝓘(ℝ, ℂ) x).symm) z₀)) := by
  have : LocallyCompactSpace S := ChartedSpace.locallyCompactSpace ℂ S
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := inferInstance
  set φ := extChartAt 𝓘(ℝ, ℂ) x
  set ψ := extChartAt I y
  -- The value `v (φ⁻¹ z)` is jointly continuous, so it lies in the chart for `(v, z)` near
  -- `(u, z₀)`.
  have hφ {z : ℂ} (hz : z ∈ φ.target) : ContinuousAt φ.symm z := continuousAt_extChartAt_symm'' hz
  have hev {z : ℂ} (hz : z ∈ φ.target) :
      Tendsto (fun p : C(S, N) × ℂ ↦ p.1 (φ.symm p.2)) (𝓝 u ×ˢ 𝓝 z) (𝓝 (u (φ.symm z))) :=
    (ContinuousEval.continuous_eval.tendsto (u, φ.symm z)).comp
      (tendsto_fst.prodMk_nhds ((hφ hz).tendsto.comp tendsto_snd))
  obtain ⟨𝒱, h𝒱, O, hO, h𝒱O⟩ := mem_prod_iff.1
    ((hev hz₀).eventually_mem ((isOpen_extChartAt_source y).mem_nhds hu))
  obtain ⟨U, hUO, hU, hzU⟩ :=
    _root_.mem_nhds_iff.1 (inter_mem hO ((isOpen_extChartAt_target (I := 𝓘(ℝ, ℂ)) x).mem_nhds hz₀))
  have hUs {v : C(S, N)} (hv : v ∈ 𝒱) {z : ℂ} (hz : z ∈ U) : v (φ.symm z) ∈ ψ.source :=
    h𝒱O (mk_mem_prod hv (hUO hz).1)
  have huU {z : ℂ} (hz : z ∈ U) := hUs (mem_of_mem_nhds h𝒱) hz
  -- Both filters are countably generated, so it is enough to consider sequences.
  refine tendsto_of_seq_tendsto fun q hq ↦ ?_
  have hq₁ : Tendsto (fun n ↦ (q n).1) atTop (𝓝 u) :=
    (tendsto_fst.comp hq).mono_right nhdsWithin_le_nhds
  have hqA := (tendsto_fst.comp hq).eventually self_mem_nhdsWithin
  have hlim :
      TendstoLocallyUniformlyOn (fun n ↦ ψ ∘ (q n).1 ∘ φ.symm) (ψ ∘ u ∘ φ.symm) atTop U := by
    refine (hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn fun z hz ↦ ?_).2
      fun z hz ↦ ?_
    · have huφ : ContinuousAt (u ∘ φ.symm) z := (map_continuousAt u _).comp (hφ (hUO hz).2)
      exact (ContinuousAt.comp (f := u ∘ φ.symm) (continuousAt_extChartAt' (huU hz))
        huφ).continuousWithinAt
    · exact (continuousAt_extChartAt' (huU hz)).tendsto.comp
        ((hev (hUO hz).2).comp (hq₁.prodMap tendsto_id))
  have hsm : ∀ᶠ n in atTop, ContDiffOn ℝ ∞ (ψ ∘ (q n).1 ∘ φ.symm) U := by
    filter_upwards [hqA, hq₁.eventually_mem h𝒱] with n hn hn𝒱
    exact ((contMDiff_iff.1 hn.1).2 x y).mono fun z hz ↦ ⟨(hUO hz).2, hUs hn𝒱 hz⟩
  obtain ⟨hv, hd, -⟩ := tendstoLocallyUniformlyOn_fderiv_of_cauchyRiemann
    (isOpen_extChartAt_target y) ((J.contDiffOn_inChart y).of_le (by simp))
    (fun z hz ↦ J.inChart_comp_inChart y hz) hU hsm (by
      filter_upwards [hqA, hq₁.eventually_mem h𝒱] with n hn hn𝒱 z hz _
      exact hn.2.fderiv_extChartAt_comp_extChartAt_symm_I (hUO hz).2 (hUs hn𝒱 hz))
    hlim fun z hz ↦ ψ.map_source (huU hz)
  exact ((hU.tendstoLocallyUniformlyOn_iff_forall_tendsto_of_continuousOn
    (hv.continuousOn_fderiv_of_isOpen hU le_rfl)).1 hd z₀ hzU).comp
      (tendsto_id.prodMk (tendsto_snd.comp hq))

end Manifold

end TauCeti

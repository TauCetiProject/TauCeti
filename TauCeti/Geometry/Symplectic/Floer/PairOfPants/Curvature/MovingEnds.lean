/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Symplectic.Floer.Curvature.CompactSupport
import TauCeti.Topology.Instances.Real.Periodic

/-!
# The curvature of families of perturbations on spheres with moving input ends

Let `K_p` be Hamiltonian perturbations on spheres with moving input ends, the plane minus the
centers `c p i` of the input ends, with values in the functions on a closed manifold `M` with a
nondegenerate two-form `ω`. The parameter `p` runs through an open set `O` of a normed space, the
centers and the scales `a p i` of the ends move with `p`, and `K_p` is `C¹` jointly in `p`, in the
point of the sphere of `p` and in the point of `M`. Suppose that for `p` in a compact set `A ⊆ O`
the perturbation `K_p` is `H_i(t) dt` beyond one height `T₀` on the input end `i` and `Hout(t) dt`
on the output end. Then the integral over the sphere of the curvature of `K_p` along a map into `M`
is bounded by a constant which depends neither on `p ∈ A` nor on the map. With the energy identity
this bounds the energies of the solutions of the Floer equation with given ends and of bounded
area, uniformly over the family. No other condition is imposed on `K_p` over the core of the
sphere, where it may carry the data of a neck and a perturbation chosen for transversality.

Beyond the height `max T₀ 2` the perturbation `K_p` is the datum
`TauCeti.Floer.puncturedSpherePerturbation` of the moving ends, whose integrated curvature is
bounded by the Hamiltonians. The truncations of the spheres at this height, for `p ∈ A`, form a
compact set, over which the curvature is bounded because it is continuous in all variables.

The corresponding bounds for the fixed domain `ℂ ∖ {0, 1}` are in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Cylindrical`, for one perturbation, and in
`TauCeti.Geometry.Symplectic.Floer.PairOfPants.Curvature.Family`, for a family of perturbations with
values in the functions on a symplectic vector space.

## Main results

In the namespace `TauCeti.SmoothTwoForm.IsNondegenerate`:

* `continuousOn_hamiltonianCurvature_family`: the curvature of a family of perturbations which is
  `C¹` over an open set of pairs of a parameter and a point of the domain is continuous there.
* `exists_abs_setIntegral_hamiltonianCurvature_le_of_cylindricalEndLift_of_isCompact`: the uniform
  bound on the integrated curvature.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, Section 8.1, on the
  curvature of Hamiltonian perturbations and the resulting energy bounds.
-/

public section

open Function MeasureTheory Real Set Topology TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open scoped Manifold

namespace TauCeti.SmoothTwoForm.IsNondegenerate

open Floer

variable {E G M P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace G] {I : ModelWithCorners ℝ E G} [TopologicalSpace M] [ChartedSpace G M]
  [IsManifold I (⊤ : ℕ∞) M] {ω : SmoothTwoForm I M}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

/-- For a nondegenerate two-form on a finite-dimensional manifold and an open set `W` of pairs
`(p, z)` of a parameter and a point of the domain, the curvature of a family of Hamiltonian
one-forms which is `C¹` jointly at the points of `W × M` is continuous on `W × M`. -/
theorem continuousOn_hamiltonianCurvature_family (hω : ω.IsNondegenerate)
    {Ks Kt : P → ℝ × ℝ → M → ℝ} {W : Set (P × (ℝ × ℝ))} (hW : IsOpen W)
    (hKs : ∀ q ∈ W, ∀ x, ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (P × (ℝ × ℝ)) × M ↦ Ks r.1.1 r.1.2 r.2) (q, x))
    (hKt : ∀ q ∈ W, ∀ x, ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
      (fun r : (P × (ℝ × ℝ)) × M ↦ Kt r.1.1 r.1.2 r.2) (q, x)) :
    ContinuousOn (fun r : (P × (ℝ × ℝ)) × M ↦
      ω.hamiltonianCurvature (Ks r.1.1) (Kt r.1.1) r.1.2 r.2) (W ×ˢ univ) := by
  rintro ⟨q₀, x₀⟩ ⟨hq₀, -⟩
  -- Multiply the family by a bump function which is `1` near `q₀` and supported in `W`. The
  -- product is `C¹` everywhere, so its curvature is continuous, and near `q₀` this is `R_K`.
  obtain ⟨r, hr, hrW⟩ := Metric.isOpen_iff.1 hW q₀ hq₀
  let χ : ContDiffBump q₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hχW : tsupport χ ⊆ W := by
    rw [χ.tsupport_eq]
    exact (Metric.closedBall_subset_ball (show r / 2 < r by linarith)).trans hrW
  have hcut (K : P → ℝ × ℝ → M → ℝ)
      (hK : ∀ q ∈ W, ∀ x, ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 r.1.2 r.2) (q, x)) :
      ContMDiff ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (P × (ℝ × ℝ)) × M ↦ χ (r.1.1, r.1.2) * K r.1.1 r.1.2 r.2) :=
    ContMDiffOn.contMDiff_smul_fst_of_tsupport_subset (ψ := χ)
      (fun r hr ↦ (hK r.1 hr.1 r.2).contMDiffWithinAt) hW
      (χ.contDiff.contMDiff.comp (contMDiff_fst.prodMk_space contMDiff_snd)).contMDiffOn hχW
  have hc := (hω.contMDiff_hamiltonianCurvature_family (J := 𝓘(ℝ, P)) (n := 0) (by simp)
    (Ks := fun p z x ↦ χ (p, z) * Ks p z x) (Kt := fun p z x ↦ χ (p, z) * Kt p z x)
    (by simpa only [zero_add] using hcut Ks hKs)
    (by simpa only [zero_add] using hcut Kt hKt)).continuous
  refine (hc.continuousAt.congr ?_).continuousWithinAt
  filter_upwards [continuousAt_fst.preimage_mem_nhds
    (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self χ.rIn_pos))] with q hq
  have hone : ∀ᶠ w in 𝓝 q.1.2, χ (q.1.1, w) = 1 :=
    (Continuous.prodMk_right q.1.1).continuousAt.eventually
      (Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds hq) fun w hw ↦
        χ.one_of_mem_closedBall (Metric.ball_subset_closedBall hw))
  exact congrFun (ω.hamiltonianCurvature_congr_of_eventuallyEq
    (hone.mono fun w hw ↦ by simp [hw]) (hone.mono fun w hw ↦ by simp [hw])) q.2

variable {ι : Type*} [Finite ι] {O A : Set P} {c a : P → ι → ℂ} {K : P → ℂ → M → ℂ →L[ℝ] ℝ}
  {H : ι → ℝ → M → ℝ} {Hout : ℝ → M → ℝ} {T₀ : ℝ}

omit [NormedSpace ℝ P] [FiniteDimensional ℝ P] in
/-- The pairs of a parameter `p ∈ O` and a point off the centers `c p i` form an open set, for
centers which are continuous on the open set `O`. -/
private theorem isOpen_setOf_mem_movingEndsDomain (hO : IsOpen O) (hc : ContinuousOn c O) :
    IsOpen {q : P × (ℝ × ℝ) | q.1 ∈ O ∧ q.2 ∈ movingEndsDomain (c q.1)} := by
  refine isOpen_iff_mem_nhds.2 fun q ⟨hq, hz⟩ ↦ ?_
  have hc' : ContinuousAt (fun q : P × (ℝ × ℝ) ↦ c q.1) q :=
    (hc.continuousAt (hO.mem_nhds hq)).comp continuousAt_fst
  filter_upwards [continuousAt_fst.preimage_mem_nhds (hO.mem_nhds hq),
    Filter.eventually_all.2 fun i ↦ ((Complex.equivRealProdCLM.symm.continuous.comp
      continuous_snd).continuousAt.sub ((continuous_apply i).continuousAt.comp hc')).eventually_ne
        (sub_ne_zero.2 (hz i))] with q' h h'
  exact ⟨h, fun i ↦ sub_ne_zero.1 (h' i)⟩

omit [FiniteDimensional ℝ E] in
/-- Off the truncation at the height `max T₀ 2`, a perturbation which is `H_i(t) dt` and
`Hout(t) dt` beyond the height `T₀` of the ends is the datum of the moving ends, so its curvature
along a map has integral at most the sum of the bounds of the Hamiltonians. -/
private theorem setLIntegral_enorm_hamiltonianCurvature_sdiff_le [Fintype ι]
    {c a : ι → ℂ} {K : ℂ → M → ℂ →L[ℝ] ℝ} (ha₀ : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hKin : ∀ i z x v, T₀ ≤ z.re → K (c i + a i * zero.cylindricalEndLift z) x
      (a i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ z x v, z.re ≤ -T₀ → K (inf.cylindricalEndLift z) x
      (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout))
    {B : ι → ℝ} {Bout : ℝ} (hB : ∀ i t x, ‖H i t x‖ ≤ B i) (hBout : ∀ t x, ‖Hout t x‖ ≤ Bout)
    (u : ℝ × ℝ → M) :
    ∫⁻ z in movingEndsDomain c \ Complex.equivRealProdCLM.symm ⁻¹'
        puncturedSphereTruncation c a (max T₀ 2),
      ‖ω.hamiltonianCurvature (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)‖ₑ ≤
      ∑ i, ENNReal.ofReal (B i) + ENNReal.ofReal Bout := by
  have hS := isCompact_preimage_puncturedSphereTruncation c a (max T₀ 2)
  have hexp (i : ι) : ‖a i‖ * Real.exp (-(2 * π)) / 2 ≤ ‖a i‖ / 2 := by
    have := mul_le_of_le_one_right (norm_nonneg (a i))
      (Real.exp_le_one_iff.2 (neg_nonpos.2 two_pi_pos.le))
    linarith
  refine (setLIntegral_congr_fun ((isOpen_movingEndsDomain _).measurableSet.diff hS.measurableSet)
    fun z hz ↦ ?_).trans_le ((setLIntegral_le_lintegral _ _).trans
      (ω.lintegral_enorm_hamiltonianCurvature_puncturedSpherePerturbation_le (c := c) hH hHs hHout
        hHouts ha₀ (fun i j hij ↦ by linarith [hsep hij, hexp i, hexp j])
        (fun i ↦ by linarith [hout i, hexp i]) hB hBout u))
  have hev : ∀ᶠ w in 𝓝 z, K (Complex.equivRealProdCLM.symm w) =
      puncturedSpherePerturbation c a H Hout (Complex.equivRealProdCLM.symm w) := by
    filter_upwards [((isOpen_movingEndsDomain _).sdiff hS.isClosed).mem_nhds hz] with w hw
    exact eq_puncturedSpherePerturbation_of_notMem_puncturedSphereTruncation hKin hKout hH hHout
      ha₀ hsep hout le_rfl hw.1 hw.2
  exact congrArg (‖·‖ₑ) (congrFun (ω.hamiltonianCurvature_congr_of_eventuallyEq
    (hev.mono fun w hw ↦ funext fun x ↦ by rw [hw])
    (hev.mono fun w hw ↦ funext fun x ↦ by rw [hw])) (u z))

/-- **The integrated curvature of a compact family on spheres with moving input ends is uniformly
bounded.** Let `ω` be a nondegenerate two-form on a closed manifold `M`. For `p` in an open set `O`
let `c p i` be the centers of finitely many input ends, continuous in `p`, and let `K_p` be
perturbations which are `C¹` jointly in `p`, in the point of the plane minus the centers `c p i`
and in the point of `M`. Let `A ⊆ O` be compact, and for `p ∈ A` let the scales `a p i ≠ 0` be
continuous in `p`, such that the discs `‖w - c p i‖ < ‖a p i‖ / 2` are pairwise disjoint and lie in
the disc `‖w‖ ≤ 2 exp (2π)`. Suppose that for `p ∈ A` the perturbation `K_p` is, beyond the height
`T₀`, `H_i(t) dt` on the input end `i` and `Hout(t) dt` on the output end, for `C¹` Hamiltonians of
period one. Then the integral over the sphere of the curvature of `K_p` along a map into `M` is
bounded by a constant which depends neither on `p ∈ A` nor on the map. -/
theorem exists_abs_setIntegral_hamiltonianCurvature_le_of_cylindricalEndLift_of_isCompact
    [CompactSpace M] (hω : ω.IsNondegenerate) (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O)
    (hc : ContinuousOn c O) (ha : ContinuousOn a A)
    (hK : ∀ p ∈ O, ∀ z ∈ movingEndsDomain (c p), ∀ (x : M) (v : ℂ),
      ContMDiffAt ((𝓘(ℝ, P).prod 𝓘(ℝ, ℝ × ℝ)).prod I) 𝓘(ℝ) 1
        (fun r : (P × (ℝ × ℝ)) × M ↦ K r.1.1 (Complex.equivRealProdCLM.symm r.1.2) r.2 v)
        ((p, z), x))
    (ha₀ : ∀ p ∈ A, ∀ i, a p i ≠ 0)
    (hsep : ∀ p ∈ A, Pairwise fun i j ↦ ‖a p i‖ / 2 + ‖a p j‖ / 2 ≤ ‖c p i - c p j‖)
    (hout : ∀ p ∈ A, ∀ i, ‖c p i‖ + ‖a p i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hKin : ∀ p ∈ A, ∀ i z x v, T₀ ≤ z.re → K p (c p i + a p i * zero.cylindricalEndLift z) x
      (a p i * (deriv zero.cylindricalEndLift z * v)) = v.im * H i z.im x)
    (hKout : ∀ p ∈ A, ∀ z x v, z.re ≤ -T₀ → K p (inf.cylindricalEndLift z) x
      (deriv inf.cylindricalEndLift z * v) = v.im * Hout z.im x)
    (hH : ∀ i, Periodic (H i) 1) (hHs : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry (H i)))
    (hHout : Periodic Hout 1) (hHouts : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) 1 (uncurry Hout)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p ∈ A, ∀ u : ℝ × ℝ → M,
      |∫ z in movingEndsDomain (c p), ω.hamiltonianCurvature
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
        (fun z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I) z (u z)| ≤ C := by
  have := Fintype.ofFinite ι
  set T := max T₀ 2
  let S (p : P) : Set (ℝ × ℝ) :=
    Complex.equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation (c p) (a p) T
  -- The pairs of a parameter in `A` and a point of the truncation of its sphere are compact in the
  -- open set over which the family is `C¹`, so the curvature is bounded over them.
  have hD : IsCompact {q : P × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈ S q.1} :=
    isCompact_setOf_mem_preimage_puncturedSphereTruncation hA (hc.mono hAO) ha T
  obtain ⟨B, hB⟩ := (hD.prod (isCompact_univ (X := M))).exists_bound_of_continuousOn
    ((hω.continuousOn_hamiltonianCurvature_family
      (isOpen_setOf_mem_movingEndsDomain hO hc)
      (Ks := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x 1)
      (Kt := fun p z x ↦ K p (Complex.equivRealProdCLM.symm z) x Complex.I)
      (fun q hq x ↦ hK q.1 hq.1 q.2 hq.2 x 1)
      (fun q hq x ↦ hK q.1 hq.1 q.2 hq.2 x Complex.I)).mono
        (prod_mono_left fun q hq ↦ ⟨hAO hq.1,
          preimage_puncturedSphereTruncation_subset (ha₀ _ hq.1) T hq.2⟩))
  -- The truncations lie in one set of finite measure.
  set V := volume (Prod.snd '' {q : P × (ℝ × ℝ) | q.1 ∈ A ∧ q.2 ∈ S q.1})
  have hV : V ≠ ⊤ := (hD.image continuous_snd).measure_lt_top.ne
  choose BH hBH using fun i ↦
    (hH i).exists_bound_of_continuous_uncurry one_ne_zero (hHs i).continuous
  obtain ⟨Bout, hBout⟩ := hHout.exists_bound_of_continuous_uncurry one_ne_zero hHouts.continuous
  refine ⟨(ENNReal.ofReal B * V + (∑ i, ENNReal.ofReal (BH i) + ENNReal.ofReal Bout)).toReal,
    ENNReal.toReal_nonneg, fun p hp u ↦ ?_⟩
  have hS : S p ⊆ movingEndsDomain (c p) := preimage_puncturedSphereTruncation_subset (ha₀ p hp) T
  have hSc : IsCompact (S p) := isCompact_preimage_puncturedSphereTruncation _ _ _
  rw [← Real.norm_eq_abs, ← toReal_eNorm]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨by finiteness, by simp⟩)
    ((eNorm_integral_le_lintegral_eNorm _).trans ?_)
  rw [← lintegral_inter_add_sdiff _ (movingEndsDomain (c p)) hSc.measurableSet,
    inter_eq_right.2 hS]
  refine add_le_add ?_ (setLIntegral_enorm_hamiltonianCurvature_sdiff_le (ha₀ p hp) (hsep p hp)
    (hout p hp) (hKin p hp) (hKout p hp) hH hHs hHout hHouts hBH hBout u)
  -- Over the truncation the curvature is at most `B`.
  have hSV : volume (S p) ≤ V := measure_mono fun z hz ↦ ⟨(p, z), ⟨hp, hz⟩, rfl⟩
  refine (setLIntegral_mono' hSc.measurableSet fun z hz ↦ ?_).trans
    ((setLIntegral_const _ _).trans_le (mul_le_mul_right hSV _))
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (hB ((p, z), u z) ⟨⟨hp, hz⟩, mem_univ _⟩)

end TauCeti.SmoothTwoForm.IsNondegenerate

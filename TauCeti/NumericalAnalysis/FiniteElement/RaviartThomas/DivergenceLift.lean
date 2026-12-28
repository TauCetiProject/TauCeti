/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Average
public import TauCeti.NumericalAnalysis.FiniteElement.AffineScaling
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.CommutingProjection
public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Interpolation
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.Analysis.BoundedVariation.Simplex
import TauCeti.Analysis.Calculus.FDeriv.Equiv
import TauCeti.Analysis.MvPolynomial.RaviartThomas.Affine
import TauCeti.Analysis.MvPolynomial.Divergence
import TauCeti.Analysis.Normed.Module.FiniteDimension.EquivalentNorms
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Divergence of Raviart–Thomas bubbles

The fields in `RT_k` with zero normal trace have as their divergences exactly the
polynomials in `P_k` of mean zero. Thus the variation of a broken pressure about its
cell averages can be tested by fluxes supported on individual cells. Such tests are
used to bound the gradient of a pressure reconstruction for commuting projections.

The reference cell lift is transported by the cell Jacobian. The determinant in the
squared L² norm cancels against that of the pressure, leaving only the upper bound
on the Jacobian. This gives a bound proportional to the local diameter even on thin
cells. Testing with a lift of the fluctuation divided by the squared cell diameter
gives `TauCeti.SimplicialMesh.exists_sum_inv_cellDiam_sq_mul_sub_average_sq_le`.

The key observation is that the interior moments of a bubble can be prescribed freely.
A pressure annihilating the divergences can therefore be tested against a bubble whose
interior moments match its gradient.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Definition 14.10 and Proposition 14.15 (degrees of freedom),
  Theorem 23.12 (bounded commuting projections).
-/

public section

noncomputable section

open MeasureTheory Module MvPolynomial Set TauCeti

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d k : ℕ} [NeZero d]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

local notation "E" => EuclideanSpace ℝ ι
local notation "P" => MvPolynomial ι ℝ

/-- The subspace of Raviart–Thomas fields whose normal trace vanishes on every facet. -/
def raviartThomasBubble (k : ℕ) : Submodule ℝ (ι → P) where
  carrier := {v | v ∈ raviartThomas ι ℝ k ∧ ∀ i,
    EqOn (normalComp v (K.facetNormal i)) 0 (K.faceOpposite i).closedInterior}
  zero_mem' := ⟨zero_mem _, fun _ _ _ ↦ normalComp_zero _ _⟩
  add_mem' := by
    rintro v w ⟨hv, hvn⟩ ⟨hw, hwn⟩
    exact ⟨add_mem hv hw, fun i x hx ↦ by simp [hvn i hx, hwn i hx]⟩
  smul_mem' := by
    rintro c v ⟨hv, hvn⟩
    exact ⟨Submodule.smul_mem _ c hv, fun i x hx ↦ by simp [hvn i hx]⟩

/-- Membership is the shape condition together with zero normal trace. -/
@[simp] theorem mem_raviartThomasBubble {v : ι → P} :
    v ∈ K.raviartThomasBubble k ↔ v ∈ raviartThomas ι ℝ k ∧ ∀ i,
      EqOn (normalComp v (K.facetNormal i)) 0 (K.faceOpposite i).closedInterior := Iff.rfl

/-- Forgetting the trace condition gives a local Raviart–Thomas field. -/
theorem raviartThomasBubble_le (k : ℕ) : K.raviartThomasBubble k ≤ raviartThomas ι ℝ k :=
  fun _ hv ↦ (K.mem_raviartThomasBubble.mp hv).1

instance (k : ℕ) : Module.Finite ℝ (K.raviartThomasBubble k) :=
  Submodule.finiteDimensional_of_le (K.raviartThomasBubble_le k)

/-- Against a field of zero normal trace, testing the divergence is the negative of
testing the field against the gradient. -/
theorem polynomialL2_polyDivergence_of_normalComp_eq_zero (hE : finrank ℝ E = d)
    {v : ι → P} (hv : ∀ i, EqOn (normalComp v (K.facetNormal i)) 0
      (K.faceOpposite i).closedInterior) (q : P) :
    K.polynomialL2 (polyDivergence v) q =
      -(∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x *
        polynomialEvalₗ ι (pderiv l q) x) := by
  have hμ : (μHE[d] : Measure E) = volume := by
    rw [← hE, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have hc : ContDiff ℝ 1 (fun x ↦ WithLp.toLp 2 fun l ↦ polynomialEvalₗ ι (v l) x) :=
    contDiff_piLp' 2 fun l ↦ (v l).contDiff_polynomialEvalₗ
  have hg := K.setIntegral_trace_fderiv_mul_eq_sum_sub hE (fun _ _ ↦ hc.contDiffAt)
    (fun _ _ ↦ q.contDiff_polynomialEvalₗ.contDiffAt)
  simp only [trace_fderiv_toLp_polynomialEvalₗ, ← normalComp_eq_inner,
    fderiv_polynomialEvalₗ_apply] at hg
  rw [polynomialL2_apply, hμ, hg,
    Finset.sum_eq_zero (fun i _ ↦ setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
      simp [hv i hx]), zero_sub]
  simp_rw [mul_comm (polynomialEvalₗ ι (pderiv _ q) _)]

private theorem eq_C_of_forall_polynomialL2_polyDivergence_eq_zero
    (hE : finrank ℝ E = d) {q : P} (hq : q.totalDegree ≤ k)
    (h : ∀ v ∈ K.raviartThomasBubble k, K.polynomialL2 (polyDivergence v) q = 0) :
    q = C (constantCoeff q) := by
  have hμ : (μHE[d] : Measure E) = volume := by
    rw [← hE, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  obtain rfl | hk := Nat.eq_zero_or_pos k
  · exact totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hq)
  have hK := K.affineSpan_eq_top hE
  let f (l : ι) := polynomialEvalₗ ι (pderiv l q)
  have hf (l : ι) : IntegrableOn (f l) K.closedInterior volume :=
    ((pderiv l q).contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn.integrableOn_compact
      K.isCompact_closedInterior
  obtain ⟨v, ⟨hF, hcell⟩, -⟩ := K.existsUnique_raviartThomas_of_moments hK k
    (g := 0) (fun _ ↦ integrable_zero _ _ _) hf
  have hn := fun i ↦ K.eqOn_normalComp_zero_of_raviartThomas_moments v.property i
    (fun r hr ↦ by simpa using hF i r hr)
  have hz := h v.val (K.mem_raviartThomasBubble.mpr ⟨v.property, hn⟩)
  rw [K.polynomialL2_polyDivergence_of_normalComp_eq_zero hE hn,
    hcell _ (fun l ↦ (totalDegree_pderiv_le l q).trans_lt (by omega)), neg_eq_zero] at hz
  have hs : ∑ l, K.polynomialL2 (pderiv l q) (pderiv l q) = 0 := by
    simp only [polynomialL2_apply, hμ]
    rwa [integral_finsetSum _ (fun l _ ↦ (hf l).mul_polynomialEvalₗ (pderiv l q))] at hz
  exact eq_C_constantCoeff_of_forall_pderiv_eq_zero fun l ↦
    (K.polynomialL2_self_eq_zero_iff hK).mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ K.polynomialL2_self_nonneg _)).mp hs l
        (Finset.mem_univ l))

/-- **Local exactness with zero normal trace.** A polynomial is the divergence of a
Raviart–Thomas bubble of degree `k` exactly when it has degree at most `k` and mean zero. -/
theorem mem_map_polyDivergence_raviartThomasBubble_iff (hE : finrank ℝ E = d) {q : P} :
    q ∈ (K.raviartThomasBubble k).map polyDivergence ↔
      q.totalDegree ≤ k ∧ (∫ x in K.closedInterior, polynomialEvalₗ ι q x) = 0 := by
  have hμ : (μHE[d] : Measure E) = volume := by
    rw [← hE, InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  have deg {v} (hv : v ∈ K.raviartThomasBubble k) :
      polyDivergence v ∈ restrictTotalDegree ι ℝ k :=
    map_polyDivergence_raviartThomas_le k ⟨v, K.raviartThomasBubble_le k hv, rfl⟩
  constructor
  · rintro ⟨v, hv, rfl⟩
    refine ⟨(mem_restrictTotalDegree _ _ _).mp (deg hv), ?_⟩
    have h := K.polynomialL2_polyDivergence_of_normalComp_eq_zero hE
      (K.mem_raviartThomasBubble.mp hv).2 1
    rw [polynomialL2_apply, hμ] at h
    simpa [polynomialEvalₗ_apply] using h
  rintro ⟨hq, hzero⟩
  let S := restrictTotalDegree ι ℝ k
  -- The range of the divergence pairing annihilates precisely the constant tests.
  let B := K.polynomialL2.compl₁₂ (polyDivergence.comp (K.raviartThomasBubble k).subtype) S.subtype
  have hm : (K.polynomialL2 q).domRestrict S ∈ LinearMap.range B := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range B),
      Submodule.mem_dualAnnihilator]
    intro p hp
    have hc := K.eq_C_of_forall_polynomialL2_polyDivergence_eq_zero hE
      ((mem_restrictTotalDegree _ _ _).mp p.property) fun v hv ↦
        (Submodule.mem_dualCoannihilator p).mp hp _ (LinearMap.mem_range_self B ⟨v, hv⟩)
    rw [LinearMap.domRestrict_apply, hc, polynomialL2_apply, hμ]
    rw [polynomialEvalₗ_C, integral_mul_const, hzero, zero_mul]
  obtain ⟨v, hv⟩ := hm
  refine ⟨v.val, v.property, sub_eq_zero.mp
    ((K.polynomialL2_self_eq_zero_iff (K.affineSpan_eq_top hE)).mp ?_)⟩
  have hmem := S.sub_mem (deg v.property) ((mem_restrictTotalDegree _ _ _).mpr hq)
  rw [map_sub K.polynomialL2, LinearMap.sub_apply, sub_eq_zero]
  exact LinearMap.congr_fun hv ⟨_, hmem⟩

-- On a fixed cell any linear section on the range of divergence is bounded.
private theorem exists_bubble_section_bound (hE : finrank ℝ E = d) (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ q ∈ (K.raviartThomasBubble k).map polyDivergence,
      ∃ v ∈ K.raviartThomasBubble k, polyDivergence v = q ∧
        (∑ l, K.polynomialL2 (v l) (v l)) ≤ A * K.polynomialL2 q q := by
  let D := polyDivergence.domRestrict (K.raviartThomasBubble k)
  obtain ⟨L, hL⟩ := D.rangeRestrict.exists_rightInverse_of_surjective D.range_rangeRestrict
  let μ := (μHE[d] : Measure E).restrict K.closedInterior
  have hm (q : P) := K.memLp_euclideanHausdorffMeasure_polynomialEvalₗ q 2
  let J : P →ₗ[ℝ] Lp ℝ 2 μ :=
    { toFun := fun q ↦ (hm q).toLp _
      map_add' := fun p q ↦ by
        rw [← MemLp.toLp_add]
        exact MemLp.toLp_congr _ _ (.of_eq (map_add _ _ _))
      map_smul' := fun c q ↦ by
        rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (.of_eq (map_smul _ _ _)) }
  have hJ (q : P) : ‖J q‖ ^ 2 = K.polynomialL2 q q := by
    simp only [J, LinearMap.coe_mk, AddHom.coe_mk, MemLp.norm_toLp_sq, Real.norm_eq_abs,
      sq_abs, polynomialL2_apply]
    simp only [sq]
  let F := (WithLp.linearEquiv 2 ℝ (ι → Lp ℝ 2 μ)).symm.toLinearMap.comp
    ((J.compLeft ι).comp ((K.raviartThomasBubble k).subtype.comp L))
  have hker : (⊤ : Submodule ℝ (LinearMap.range D)) ⊓
      LinearMap.ker (J.domRestrict (LinearMap.range D)) ≤ LinearMap.ker F := by
    intro q hq
    have hz : J q.val = 0 := LinearMap.mem_ker.mp hq.2
    have he : q = 0 := Subtype.ext ((K.polynomialL2_self_eq_zero_iff (K.affineSpan_eq_top hE)).mp
      (by rw [← hJ, hz, norm_zero, zero_pow (by decide : 2 ≠ 0)]))
    simp [he]
  obtain ⟨A, hA⟩ := F.exists_norm_le_mul_norm_of_inf_ker_le hker
  refine ⟨A ^ 2, sq_nonneg _, ?_⟩
  rintro _ ⟨v, hv, rfl⟩
  let q := D.rangeRestrict ⟨v, hv⟩
  refine ⟨(L q).val, (L q).property, congrArg Subtype.val (LinearMap.congr_fun hL q), ?_⟩
  have h := pow_le_pow_left₀ (norm_nonneg _) (hA q Submodule.mem_top) 2
  rw [PiLp.norm_sq_eq_of_L2, mul_pow, LinearMap.domRestrict_apply, hJ] at h
  have hF (l : ι) : F q l = J ((L q).val l) := by simp [F]
  simp only [hF, hJ] at h
  exact h

end Affine.Simplex

namespace Affine.Simplex

variable {d k : ℕ} [NeZero d] (K : Simplex ℝ (EuclideanSpace ℝ (Fin d)) d)

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

-- Transport by the Jacobian alone, without a determinant factor. The divergence is
-- then transported by ordinary composition.
private theorem exists_bubble_pushforward {v : Fin d → P}
    (hv : v ∈ (refSimplex d).raviartThomasBubble k) :
    ∃ w ∈ K.raviartThomasBubble k, (∀ x,
      WithLp.toLp 2 (fun l ↦ polynomialEvalₗ (Fin d) (w l) (K.cellMap x)) =
        K.cellJacobian (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x)) ∧
      polynomialEvalₗ (Fin d) (polyDivergence w) ∘ K.cellMap =
        polynomialEvalₗ (Fin d) (polyDivergence v) := by
  let e := AffineEquiv.ofBijective (K.cellMap_bijective
    (K.affineSpan_eq_top finrank_euclideanSpace_fin))
  obtain ⟨hvRT, hn⟩ := (refSimplex d).mem_raviartThomasBubble.mp hv
  obtain ⟨w, hw, hwe⟩ := e.symm.exists_raviartThomas_pullback hvRT
  let V (x : E) : E := WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x
  let W (x : E) : E := WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (w l) x
  have he (x : E) : W (K.cellMap x) = K.cellJacobian (V x) := by
    rw [cellJacobian_apply]
    have h := hwe (e x)
    rw [AffineEquiv.symm_apply_apply, AffineEquiv.linear_symm, LinearEquiv.symm_symm] at h
    -- The bundled equivalence retains the cell map and its linear part by construction.
    exact h
  refine ⟨w, K.mem_raviartThomasBubble.mpr ⟨hw, ?_⟩, he, ?_⟩
  · intro i y hy
    rw [← K.cellMap_image_closedInterior_faceOpposite] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    have hm : V x ∈ vectorSpan ℝ (range (refSimplex d).points) := by
      rw [AffineSubspace.vectorSpan_eq_top_of_affineSpan_eq_top ℝ E E
        ((refSimplex d).affineSpan_eq_top finrank_euclideanSpace_fin)]
      exact Submodule.mem_top
    have h := (refSimplex d).inner_linear_facetNormal_div_height K K.cellMap
      K.cellMap_refSimplex_points i hm
    dsimp only [W] at he
    dsimp only [V] at h
    rw [normalComp_eq_inner, he, cellJacobian_apply, Pi.zero_apply]
    rw [← normalComp_eq_inner, hn i hx, Pi.zero_apply, zero_div,
      div_eq_zero_iff] at h
    exact h.resolve_right (K.height_pos i).ne'
  · have hW : W = fun y ↦ K.cellJacobian (V (K.cellJacobian.symm (y - K.points 0))) := by
      funext y
      rw [← he, cellMap_cellJacobian_symm_sub]
    dsimp only [W] at hW
    funext x
    rw [Function.comp_apply, ← trace_fderiv_toLp_polynomialEvalₗ,
      ← trace_fderiv_toLp_polynomialEvalₗ, hW, K.cellMap_eq_cellJacobian_add]
    exact K.cellJacobian.trace_fderiv_comp_comp_symm_sub V (K.points 0) x

omit [NeZero d] in
private theorem sum_polynomialL2_le_of_pushforward {v w : Fin d → P}
    (he : ∀ x, WithLp.toLp 2 (fun l ↦ polynomialEvalₗ (Fin d) (w l) (K.cellMap x)) =
      K.cellJacobian (WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x)) :
    (∑ l, K.polynomialL2 (w l) (w l)) ≤
      |K.cellJacobian.toContinuousLinearMap.det| * (d * K.cellDiam) ^ 2 *
        ∑ l, (refSimplex d).polynomialL2 (v l) (v l) := by
  rw [sum_polynomialL2_eq_setIntegral_norm_sq, sum_polynomialL2_eq_setIntegral_norm_sq,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, K.setIntegral_closedInterior_eq,
    closedInterior_refSimplex, smul_eq_mul, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  rw [← integral_const_mul]
  let V (x : E) : E := WithLp.toLp 2 fun l ↦ polynomialEvalₗ (Fin d) (v l) x
  have hV : Continuous V := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun l ↦
    ((v l).contDiff_polynomialEvalₗ (n := 0)).continuous)
  have hc := (refSimplex d).isCompact_closedInterior
  rw [closedInterior_refSimplex] at hc
  simp_rw [he]
  refine integral_mono
    (((K.cellJacobian.continuous.comp hV).norm.pow 2).continuousOn.integrableOn_compact
      (μ := volume) hc)
    (((hV.norm.pow 2).continuousOn.integrableOn_compact (μ := volume) hc).const_mul _) fun x ↦ ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((K.cellJacobian.toContinuousLinearMap.le_opNorm
    (V x)).trans (mul_le_mul_of_nonneg_right K.norm_cellJacobian_le (norm_nonneg _))) 2

/-- **Diameter-scaled divergence lifting.** Every mean-zero polynomial of degree at most
`k` has a Raviart–Thomas lift with vanishing normal trace and squared L² norm bounded by
`A h_K²` times the squared L² norm of the polynomial. No shape bound is needed. -/
theorem exists_raviartThomasBubble_polyDivergence_eq (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ K : Simplex ℝ E d, ∀ q : P, q.totalDegree ≤ k →
      (∫ x in K.closedInterior, polynomialEvalₗ (Fin d) q x) = 0 →
      ∃ w ∈ K.raviartThomasBubble k, polyDivergence w = q ∧
        (∑ l, K.polynomialL2 (w l) (w l)) ≤ A * K.cellDiam ^ 2 * K.polynomialL2 q q := by
  obtain ⟨A, hA, hlift⟩ := (refSimplex d).exists_bubble_section_bound finrank_euclideanSpace_fin k
  refine ⟨d ^ 2 * A, by positivity, fun K q hq hzero ↦ ?_⟩
  obtain ⟨r, hr, her⟩ := (mem_polynomialsDegLE_iff (Fin d)).mp
    (comp_affineMap_mem_polynomialsDegLE
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff (Fin d) k q).mpr hq) K.cellMap)
  have hz : (∫ x in (refSimplex d).closedInterior, polynomialEvalₗ (Fin d) r x) = 0 := by
    rw [closedInterior_refSimplex, her]
    rw [K.setIntegral_closedInterior_eq, smul_eq_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left K.abs_det_cellJacobian_pos.ne'
  obtain ⟨v, hv, hdiv, hbound⟩ := hlift r
    (((refSimplex d).mem_map_polyDivergence_raviartThomasBubble_iff
      finrank_euclideanSpace_fin).mpr ⟨hr, hz⟩)
  obtain ⟨w, hw, he, hd⟩ := K.exists_bubble_pushforward hv
  refine ⟨w, hw, ?_, (K.sum_polynomialL2_le_of_pushforward he).trans ?_⟩
  · rw [hdiv, her] at hd
    exact polynomialEvalₗ_injective _ (Function.Surjective.injective_comp_right
      (K.cellMap_bijective (K.affineSpan_eq_top finrank_euclideanSpace_fin)).2 hd)
  · refine (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq ?_
    rw [polynomialL2_apply, polynomialL2_apply, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
      K.setIntegral_closedInterior_eq, her, closedInterior_refSimplex, smul_eq_mul]
    simp only [Function.comp_apply]
    ring

end Affine.Simplex

namespace TauCeti.SimplicialMesh

open scoped RealInnerProductSpace

variable {d k : ℕ} [NeZero d]

local notation "E" => EuclideanSpace ℝ (Fin d)
local notation "P" => MvPolynomial (Fin d) ℝ

/-- Independently chosen cell bubbles form a conforming flux. -/
theorem mem_rtFamilies_of_mem_raviartThomasBubble (M : SimplicialMesh d)
    {v : Fin M.numCells → Fin d → P} (hv : ∀ i, v i ∈ (M.cell i).raviartThomasBubble k) :
    v ∈ M.rtFamilies k := by
  have hn (i) := ((M.cell i).mem_raviartThomasBubble.mp (hv i)).2
  refine M.mem_rtFamilies.mpr ⟨fun i ↦ (M.cell i).raviartThomasBubble_le k (hv i), ?_⟩
  intro i a j hj x hx
  rw [M.neighbor_def, Option.map_eq_some_iff] at hj
  obtain ⟨⟨j, b⟩, hb, rfl⟩ := hj
  have hx' : x ∈ ((M.cell j).faceOpposite b).closedInterior := by
    rwa [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hb]
  have hz := hn j b hx'
  rw [M.facetNormal_eq_neg_of_neighborFacet_eq_some hb, normalComp_neg_dir, Pi.zero_apply,
    neg_eq_zero] at hz
  rw [hn i a hx, hz, Pi.zero_apply]

/-- Lift any broken polynomial with zero average on each cell into the discrete
divergence graph. The bound retains the local diameter inside the sum. -/
theorem exists_mem_rtDivergenceGraph_of_cellIntegral_eq_zero (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : SimplicialMesh d) (q : Fin M.numCells → P),
      q ∈ M.brokenPoly k →
      (∀ i, (∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (q i) x) = 0) →
      ∃ u, (u, M.brokenPolyToLp 2 q) ∈ M.rtDivergenceGraph k ∧
        ‖u‖ ^ 2 ≤ A * ∑ i, (M.cell i).cellDiam ^ 2 * (M.cell i).polynomialL2 (q i) (q i) := by
  obtain ⟨A, hA, h⟩ := Affine.Simplex.exists_raviartThomasBubble_polyDivergence_eq (d := d) k
  refine ⟨A, hA, fun M q hq hz ↦ ?_⟩
  choose v hv he hbound using fun i ↦ h (M.cell i) (q i) (M.mem_brokenPoly.mp hq i) (hz i)
  refine ⟨M.brokenPolyFieldToL2 v, M.brokenPolyFieldToL2_mem_rtDivergenceGraph.mpr
    ⟨M.mem_rtFamilies_of_mem_raviartThomasBubble hv, congrArg _ (funext he)⟩, ?_⟩
  rw [M.norm_brokenPolyFieldToL2_sq, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hi := hbound i
  rw [Affine.Simplex.sum_polynomialL2_eq_setIntegral_norm_sq,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, mul_assoc] at hi
  simpa only [PiLp.norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs] using hi

/-- **Control of pressure oscillation by the discrete adjoint divergence.**
If pairing a broken pressure `q` with the divergence of a conforming flux costs at
most `R` times the L² norm of the flux, then the squared L² error of replacing
`q` by its cell averages, weighted by inverse squared diameters, is at most `A R²`.
The constant is uniform over all meshes of the given dimension and degree. -/
theorem exists_sum_inv_cellDiam_sq_mul_sub_average_sq_le (k : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ (M : SimplicialMesh d) (q : Fin M.numCells → P),
      q ∈ M.brokenPoly k → ∀ R : ℝ,
      (∀ u g, (u, g) ∈ M.rtDivergenceGraph k → ⟪g, M.brokenPolyToLp 2 q⟫ ≤ R * ‖u‖) →
      (∑ i, ((M.cell i).cellDiam ^ 2)⁻¹ *
        ∫ x in (M.cell i).closedInterior, (polynomialEvalₗ (Fin d) (q i) x -
          ⨍ y in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (q i) y) ^ 2) ≤ A * R ^ 2 := by
  obtain ⟨A, hA, hlift⟩ := exists_mem_rtDivergenceGraph_of_cellIntegral_eq_zero (d := d) k
  refine ⟨A, hA, fun M q hq R hR ↦ ?_⟩
  let c i := ⨍ y in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (q i) y
  let p i := q i - C (c i)
  let t i := ((M.cell i).cellDiam ^ 2)⁻¹
  -- The diameter in the lifting estimate cancels one power of the weight.
  let r i := t i • p i
  have hp (i) : (∫ x in (M.cell i).closedInterior, polynomialEvalₗ (Fin d) (p i) x) = 0 := by
    simp only [p, map_sub, polynomialEvalₗ_C, Pi.sub_apply]
    exact setAverage_sub_setAverage (M.cell i).isCompact_closedInterior.measure_lt_top.ne _
  have hr : r ∈ M.brokenPoly k := M.mem_brokenPoly.mpr fun i ↦
    (totalDegree_smul_le _ _).trans ((totalDegree_sub_C_le _ _).trans (M.mem_brokenPoly.mp hq i))
  obtain ⟨u, hu, hub⟩ := hlift M r hr (fun i ↦ by
    simp only [r, map_smul, Pi.smul_apply, smul_eq_mul, integral_const_mul, hp, mul_zero])
  let S := ∑ i, t i * (M.cell i).polynomialL2 (p i) (p i)
  have hs : S = ⟪M.brokenPolyToLp 2 r, M.brokenPolyToLp 2 q⟫ := by
    rw [M.inner_eq_sum_setIntegral_mul (M.coeFn_brokenPolyToLp 2 r) (M.coeFn_brokenPolyToLp 2 q)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hz : (M.cell i).polynomialL2 (p i) (C (c i)) = 0 := by
      rw [Affine.Simplex.polynomialL2_apply, EuclideanSpace.euclideanHausdorffMeasure_eq_volume,
        polynomialEvalₗ_C, integral_mul_const, hp, zero_mul]
    have he := map_sub ((M.cell i).polynomialL2 (p i)) (q i) (C (c i))
    rw [hz, sub_zero] at he
    rw [he, Affine.Simplex.polynomialL2_apply, EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
    simp only [r, map_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  have hn : ‖u‖ ^ 2 ≤ A * S := by
    refine hub.trans_eq (congrArg (A * ·) (Finset.sum_congr rfl fun i _ ↦ ?_))
    simp only [r, map_smul, LinearMap.smul_apply, smul_eq_mul, t]
    field_simp [(M.cell i).cellDiam_pos.ne']
  have hle : S ≤ A * R ^ 2 := by
    by_cases hpos : 0 < S
    · have h := pow_le_pow_left₀ hpos.le (hs.le.trans (hR _ _ hu)) 2
      rw [mul_pow] at h
      apply le_of_mul_le_mul_right _ hpos
      calc S * S = S ^ 2 := (sq S).symm
        _ ≤ R ^ 2 * (A * S) := h.trans (mul_le_mul_of_nonneg_left hn (sq_nonneg R))
        _ = _ := by ring
    exact (le_of_not_gt hpos).trans (by positivity)
  simpa only [S, t, Affine.Simplex.polynomialL2_apply,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume, p, c, map_sub (polynomialEvalₗ (Fin d)),
    Pi.sub_apply, polynomialEvalₗ_C, sq] using hle

end TauCeti.SimplicialMesh

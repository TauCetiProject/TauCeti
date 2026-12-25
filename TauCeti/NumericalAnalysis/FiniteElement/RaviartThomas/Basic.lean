/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.MvPolynomial.RaviartThomas.Trace
public import TauCeti.Geometry.Euclidean.Altitude
public import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.Moments.Basic
import TauCeti.Analysis.Convex.Topology
import TauCeti.NumericalAnalysis.FiniteElement.Lagrange.FacetFactor

/-!
# Unisolvence of the Raviart–Thomas element

The normal moments on each facet determine the normal trace there. Together with the cell
moments against vector polynomials of degree strictly below `k`, they determine a field in
`RT_k` uniquely. These are the degrees of freedom used for the canonical interpolant.

We give a direct barycentric argument. Write `v = p + x q`, let `λᵢ` be the barycentric
coordinates and write `Fᵢ = ∇λᵢ · v`. If the normal traces vanish, `Fᵢ - λᵢ q` has degree at
most `k` and vanishes on the opposite facet, hence equals `λᵢ tᵢ` with `tᵢ` of degree below
`k` or zero. The cell moments annihilate `∑ᵢ Fᵢ tᵢ`. Since `∑ᵢ Fᵢ = 0`, this is the nonnegative
sum `∑ᵢ λᵢ (tᵢ + q)²`, which detects every component of `v` on the cell.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Definition 14.10 and Proposition 14.15, pp. 164–166.
-/

public section

open MeasureTheory MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d k : ℕ} [NeZero d]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) d) {v : ι → MvPolynomial ι ℝ}

/-- The normal moments of an `RT_k` field against polynomials of degree at most `k` on
one facet detect its normal component everywhere on that closed facet. -/
theorem eqOn_normalComp_zero_of_raviartThomas_moments (hv : v ∈ raviartThomas ι ℝ k)
    (i : Fin (d + 1)) (h : ∀ r ∈ restrictTotalDegree ι ℝ k,
      ∫ x in (K.faceOpposite i).closedInterior,
        normalComp v (K.facetNormal i) x * polynomialEvalₗ ι r x ∂μHE[d - 1] = 0) :
    Set.EqOn (normalComp v (K.facetNormal i)) 0 (K.faceOpposite i).closedInterior := by
  obtain ⟨r, hr, htrace⟩ := exists_normalComp_eq_of_mem_raviartThomas hv (K.facetNormal i)
    ⟪K.facetNormal i, K.altitudeFoot i⟫
  have he : Set.EqOn (normalComp v (K.facetNormal i)) (polynomialEvalₗ ι r)
      (K.faceOpposite i).closedInterior := by
    intro x hx
    apply htrace
    have hx' := (K.faceOpposite i).closedInterior_subset_affineSpan hx
    rw [range_faceOpposite_points] at hx'
    have hn := K.inner_vsub_facetNormal_eq_zero hx' (K.altitudeFoot_mem_affineSpan_image_compl i)
    rw [real_inner_comm x, real_inner_comm (K.altitudeFoot i)]
    rwa [vsub_eq_sub, inner_sub_left, sub_eq_zero] at hn
  intro a ha
  obtain ⟨g, hg, heval⟩ :=
    (K.faceOpposite i).exists_polynomial_integral_mul_eq_eval_euclideanHausdorffMeasure k ha
  obtain ⟨s, hs, rfl⟩ := (mem_polynomialsDegLE_iff ι).1 hg
  rw [he ha, ← heval _ ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k r).2
    ((mem_restrictTotalDegree _ _ _).1 hr))]
  refine Eq.trans ?_ (h s ((mem_restrictTotalDegree _ _ _).2 hs))
  apply setIntegral_congr_fun (K.faceOpposite i).isCompact_closedInterior.measurableSet
  intro x hx
  simp only [he hx, mul_comm]

/-- Two Raviart–Thomas fields have the same normal trace on a facet if and only if
their normal moments through degree `k` agree there. -/
theorem eqOn_normalComp_iff_integral_eq {w : ι → MvPolynomial ι ℝ}
    (hv : v ∈ raviartThomas ι ℝ k) (hw : w ∈ raviartThomas ι ℝ k) (i : Fin (d + 1)) :
    Set.EqOn (normalComp v (K.facetNormal i)) (normalComp w (K.facetNormal i))
        (K.faceOpposite i).closedInterior ↔
      ∀ q ∈ restrictTotalDegree ι ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior,
          normalComp w (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1] := by
  constructor
  · intro h q _
    exact setIntegral_congr_fun (K.faceOpposite i).isCompact_closedInterior.measurableSet
      fun x hx ↦ congrArg (· * polynomialEvalₗ ι q x) (h hx)
  intro h x hx
  rw [← sub_eq_zero, ← normalComp_sub]
  refine K.eqOn_normalComp_zero_of_raviartThomas_moments (Submodule.sub_mem _ hv hw) i ?_ hx
  intro q hq
  have hi (u : ι → MvPolynomial ι ℝ) :
      IntegrableOn (fun x ↦ normalComp u (K.facetNormal i) x * polynomialEvalₗ ι q x)
        (K.faceOpposite i).closedInterior μHE[d - 1] :=
    (K.faceOpposite i).integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      ((continuous_normalComp u (K.facetNormal i)).mul
        (q.contDiff_polynomialEvalₗ (n := 0)).continuous).continuousOn
  simp only [normalComp_sub, sub_mul]
  rw [integral_sub (hi v) (hi w), h q hq, sub_self]

-- The scaled normal components are the linear parts of the barycentric coordinates on v.
private noncomputable def fluxCoord (v : ι → MvPolynomial ι ℝ) (i : Fin (d + 1))
    (x : EuclideanSpace ℝ ι) : ℝ :=
  -(K.height i)⁻¹ * normalComp v (K.facetNormal i) x

variable (hK : affineSpan ℝ (Set.range K.points) = ⊤)

private theorem fluxCoord_eq (i : Fin (d + 1)) (x : EuclideanSpace ℝ ι) :
    K.fluxCoord v i x = (K.affineBasis hK).coord i (WithLp.toLp 2 fun l ↦
      polynomialEvalₗ ι (v l) x) - (K.affineBasis hK).coord i 0 := by
  rw [fluxCoord, K.coord_affineBasis_eq_inner hK, K.coord_affineBasis_eq_inner hK]
  simp only [vsub_eq_sub, sub_zero, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply',
    conj_trivial, normalComp_def, div_eq_mul_inv, mul_comm]
  ring

private theorem fluxCoord_mem_polynomialsDegLE (hp : v ∈ polyFieldsTotalDegreeLE ι ℝ k)
    (i : Fin (d + 1)) : K.fluxCoord v i ∈ polynomialsDegLE ι k := by
  have h := (polynomialsDegLE ι k).smul_mem (-(K.height i)⁻¹)
    (Submodule.sum_mem _ (t := Finset.univ) fun l _ ↦
      (polynomialsDegLE ι k).smul_mem (K.facetNormal i l)
        ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k (v l)).2
          (mem_polyFieldsTotalDegreeLE.1 hp l)))
  convert h using 1
  ext x
  simp [fluxCoord, normalComp_def, Finset.sum_apply]

private theorem fluxCoord_xMul (q : MvPolynomial ι ℝ) (i : Fin (d + 1)) (x : EuclideanSpace ℝ ι) :
    K.fluxCoord (xMul q) i x =
      ((K.affineBasis hK).coord i x - (K.affineBasis hK).coord i 0) * polynomialEvalₗ ι q x := by
  have hX : WithLp.toLp 2 (fun l ↦ polynomialEvalₗ ι (X l) x) = x := by
    ext l
    simp
  have he := K.fluxCoord_eq hK (v := X) i x
  rw [hX] at he
  rw [← he]
  simp [fluxCoord, normalComp_def, Finset.sum_mul, mul_assoc]

private theorem exists_fluxCoord_factor {p : ι → MvPolynomial ι ℝ}
    (hp : p ∈ polyFieldsTotalDegreeLE ι ℝ k) {q : MvPolynomial ι ℝ} (hq : q.totalDegree ≤ k)
    (i : Fin (d + 1)) (hz : Set.EqOn (normalComp (p + xMul q) (K.facetNormal i)) 0
      (K.faceOpposite i).closedInterior) :
    ∃ t : MvPolynomial ι ℝ, (t ≠ 0 → t.totalDegree < k) ∧ ∀ x,
      K.fluxCoord (p + xMul q) i x = (K.affineBasis hK).coord i x *
        (polynomialEvalₗ ι t x + polynomialEvalₗ ι q x) := by
  let b := K.affineBasis hK
  let f := K.fluxCoord p i - b.coord i 0 • polynomialEvalₗ ι q
  have hf : f ∈ polynomialsDegLE ι k := sub_mem (K.fluxCoord_mem_polynomialsDegLE hp i)
    (Submodule.smul_mem _ _ ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k q).2 hq))
  have he (x) : K.fluxCoord (p + xMul q) i x = f x + b.coord i x * polynomialEvalₗ ι q x := by
    have hadd : K.fluxCoord (p + xMul q) i x = K.fluxCoord p i x + K.fluxCoord (xMul q) i x := by
      simp [fluxCoord, mul_add]
    rw [hadd, K.fluxCoord_xMul hK]
    simp only [f, b, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hf0 : Set.EqOn f 0 (K.faceOpposite i).closedInterior := by
    intro x hx
    have hx' : b.coord i x = 0 :=
      K.coord_affineBasis_eq_zero_of_mem_closedInterior_faceOpposite hK hx
    simpa [fluxCoord, hz hx, hx'] using (he x).symm
  obtain ⟨t, ht, hfac⟩ := K.exists_eq_coord_mul_of_eqOn_faceOpposite hK i hf hf0
  exact ⟨t, ht, fun x ↦ by rw [he, hfac, mul_add]⟩

variable {μ : Measure (EuclideanSpace ℝ ι)}

-- The cell test in direction ∇λᵢ has one common polynomial factor in all components.
private theorem integral_fluxCoord_mul_eq_zero (hcell : ∀ w : ι → MvPolynomial ι ℝ,
    (∀ l, (w l).totalDegree < k) →
      ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x * polynomialEvalₗ ι (w l) x ∂μ = 0)
    (i : Fin (d + 1)) {t : MvPolynomial ι ℝ} (ht : t ≠ 0 → t.totalDegree < k) :
    ∫ x in K.closedInterior, K.fluxCoord v i x * polynomialEvalₗ ι t x ∂μ = 0 := by
  by_cases ht0 : t = 0
  · simp [ht0]
  let w (l : ι) := (-(K.height i)⁻¹ * K.facetNormal i l) • t
  refine Eq.trans ?_ (hcell w fun l ↦ (totalDegree_smul_le _ t).trans_lt (ht ht0))
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  simp only [fluxCoord, normalComp_def, Finset.mul_sum, Finset.sum_mul, w, map_smul,
    Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun l _ ↦ by ring

-- The common top-degree term q drops out since the linear parts of the coordinates sum to zero.
private theorem sum_fluxCoord_mul_eq {q : MvPolynomial ι ℝ} {t : Fin (d + 1) → MvPolynomial ι ℝ}
    (ht : ∀ i x, K.fluxCoord v i x = (K.affineBasis hK).coord i x *
      (polynomialEvalₗ ι (t i) x + polynomialEvalₗ ι q x)) (x : EuclideanSpace ℝ ι) :
    ∑ i, K.fluxCoord v i x * polynomialEvalₗ ι (t i) x =
      ∑ i, (K.affineBasis hK).coord i x *
        (polynomialEvalₗ ι (t i) x + polynomialEvalₗ ι q x) ^ 2 := by
  have hs : ∑ i, K.fluxCoord v i x = 0 := by
    simp only [K.fluxCoord_eq hK, Finset.sum_sub_distrib, AffineBasis.sum_coord_apply_eq_one,
      sub_self]
  calc
    _ = ∑ i, K.fluxCoord v i x * (polynomialEvalₗ ι (t i) x + polynomialEvalₗ ι q x) := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hs, zero_mul, add_zero]
    _ = _ := Finset.sum_congr rfl fun i _ ↦ by rw [ht, mul_assoc, sq]

variable [IsLocallyFiniteMeasure μ]

private theorem ae_eq_zero_of_fluxCoord_moments
    {q : MvPolynomial ι ℝ} {t : Fin (d + 1) → MvPolynomial ι ℝ}
    (ht : ∀ i x, K.fluxCoord v i x = (K.affineBasis hK).coord i x *
      (polynomialEvalₗ ι (t i) x + polynomialEvalₗ ι q x))
    (hint : ∀ i, ∫ x in K.closedInterior, K.fluxCoord v i x * polynomialEvalₗ ι (t i) x ∂μ = 0) :
    ∀ᵐ x ∂μ.restrict K.closedInterior, ∀ i, K.fluxCoord v i x = 0 := by
  let f (i : Fin (d + 1)) (x : EuclideanSpace ℝ ι) := K.fluxCoord v i x * polynomialEvalₗ ι (t i) x
  have hi (i) (_ : i ∈ Finset.univ) : Integrable (f i) (μ.restrict K.closedInterior) := by
    have hc : Continuous (K.fluxCoord v i) := by
      unfold fluxCoord
      simp only [normalComp_def]
      exact continuous_const.mul (continuous_finsetSum _ fun l _ ↦
        continuous_const.mul ((v l).contDiff_polynomialEvalₗ (n := 0)).continuous)
    exact (hc.mul ((t i).contDiff_polynomialEvalₗ (n := 0)).continuous).continuousOn
      |>.integrableOn_compact K.isCompact_closedInterior
  have hsum : ∫ x in K.closedInterior, ∑ i, f i x ∂μ = 0 := by
    rw [integral_finsetSum _ hi]
    exact Finset.sum_eq_zero fun i _ ↦ hint i
  have he (x) : ∑ i, f i x = ∑ i, (K.affineBasis hK).coord i x *
      (polynomialEvalₗ ι (t i) x + polynomialEvalₗ ι q x) ^ 2 := K.sum_fluxCoord_mul_eq hK ht x
  have hn {x} (hx : x ∈ K.closedInterior) (i : Fin (d + 1)) (_ : i ∈ Finset.univ) :=
    mul_nonneg ((K.mem_closedInterior_iff_coord_nonneg hK).1 hx i)
      (sq_nonneg (polynomialEvalₗ ι (t i) x + polynomialEvalₗ ι q x))
  have hm := ae_restrict_mem (μ := μ) K.isCompact_closedInterior.measurableSet
  have hnonneg : 0 ≤ᵐ[μ.restrict K.closedInterior] fun x ↦ ∑ i, f i x := by
    filter_upwards [hm] with x hx
    rw [Pi.zero_apply, he]
    exact Finset.sum_nonneg (hn hx)
  filter_upwards [hm, (integral_eq_zero_iff_of_nonneg_ae hnonneg
    (integrable_finsetSum _ hi)).1 hsum] with x hx hz i
  rw [he, Pi.zero_apply] at hz
  have hz' := (Finset.sum_eq_zero_iff_of_nonneg (hn hx)).1 hz i (Finset.mem_univ _)
  rw [ht]
  simpa using hz'

include hK in
/-- **Unisolvence of the Raviart–Thomas degrees of freedom** (Ern–Guermond, Proposition 14.15).
On a spanning simplex, vanishing normal moments through degree `k` and cell moments of degree
strictly below `k` force an `RT_k` field to be zero. The cell measure can be volume or any
locally finite measure positive on nonempty open sets. At `k = 0` no cell tests are required. -/
theorem eq_zero_of_raviartThomas_moments [μ.IsOpenPosMeasure] (hv : v ∈ raviartThomas ι ℝ k)
    (hF : ∀ i, ∀ r ∈ restrictTotalDegree ι ℝ k, ∫ x in (K.faceOpposite i).closedInterior,
      normalComp v (K.facetNormal i) x * polynomialEvalₗ ι r x ∂μHE[d - 1] = 0)
    (hcell : ∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
      ∫ x in K.closedInterior, ∑ l, polynomialEvalₗ ι (v l) x * polynomialEvalₗ ι (w l) x ∂μ = 0) :
    v = 0 := by
  have hz := fun i ↦ K.eqOn_normalComp_zero_of_raviartThomas_moments hv i (hF i)
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_raviartThomas.1 hv
  choose t ht he using fun i ↦ K.exists_fluxCoord_factor hK hp hq.totalDegree_le i (hz i)
  have hae := K.ae_eq_zero_of_fluxCoord_moments hK he fun i ↦
    K.integral_fluxCoord_mul_eq_zero hcell i (ht i)
  funext l
  apply polynomialEvalₗ_injective ι
  rw [Pi.zero_apply, map_zero]
  refine eq_of_mem_polynomialsDegLE_of_ae_eq_isOpen (mu := μ)
    ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι _ _).2 le_rfl)
    ((polynomialsDegLE ι 0).zero_mem) isOpen_interior
    (K.interior_closedInterior_nonempty_iff_affineSpan_eq_top.2 hK) ?_
  filter_upwards [ae_restrict_of_ae_restrict_of_subset interior_subset hae] with x hx
  have hvx : WithLp.toLp 2 (fun j ↦ polynomialEvalₗ ι ((p + xMul q) j) x) =
      (0 : EuclideanSpace ℝ ι) := by
    apply (K.affineBasis hK).ext_elem
    intro i
    exact sub_eq_zero.1 ((K.fluxCoord_eq hK i x).symm.trans (hx i))
  simpa using congrArg (fun y : EuclideanSpace ℝ ι ↦ y l) hvx

end Affine.Simplex

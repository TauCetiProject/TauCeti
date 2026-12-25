/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Basic
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Existence of the Raviart–Thomas interpolant

On a full-dimensional simplex, arbitrary integrable normal data on the facets and component
data on the cell determine a unique field in `RT_k` by moment matching. In particular,
`Affine.Simplex.existsUnique_raviartThomas_interpolant` gives the canonical interpolant of a field
continuous on the closed cell. For continuous maps, `Affine.Simplex.raviartThomasInterpolant`
bundles this construction as a linear map. Pass `(μ := volume)` for the standard cell moments.
The cell measure may be any locally finite measure positive on nonempty open sets.

The facet tests are ambient polynomials, so counting all their coefficients would overcount
the degrees of freedom. A facet moment annihilates the kernel of pullback to the reference
facet. Rank-nullity therefore bounds its number of independent coordinates by the dimension
of polynomials in one fewer variable. Unisolvence forces equality in this bound.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 14, Definition 14.10 and Proposition 14.15, pp. 164–166.
-/

public section

noncomputable section

open MeasureTheory Module MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d k : ℕ}

private def tracePullback (S : Simplex ℝ (EuclideanSpace ℝ ι) d) (k : ℕ) :
    restrictTotalDegree ι ℝ k →ₗ[ℝ] polynomialsDegLE (Fin d) k :=
  ((LinearMap.funLeft ℝ ℝ S.cellMap).comp
    (polynomialEvalₗ ι ∘ₗ (restrictTotalDegree ι ℝ k).subtype)).codRestrict _ fun q ↦
      comp_affineMap_mem_polynomialsDegLE
        ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι k q).2
          ((mem_restrictTotalDegree _ _ _).1 q.property)) S.cellMap

private theorem facet_dimension_le (S : Simplex ℝ (EuclideanSpace ℝ ι) d) (k : ℕ) :
    finrank ℝ (LinearMap.ker (S.tracePullback k)).dualAnnihilator ≤ (k + d).choose d := by
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker,
    LinearMap.finrank_range_dualMap_eq_finrank_range]
  have hr := (LinearMap.range (S.tracePullback k)).finrank_le
  rwa [finrank_polynomialsDegLE, Fintype.card_fin] at hr

variable (K : Simplex ℝ (EuclideanSpace ℝ ι) d) [NeZero d]

private abbrev MomentData (k : ℕ) :=
  ((i : Fin (d + 1)) → (LinearMap.ker ((K.faceOpposite i).tracePullback k)).dualAnnihilator) ×
    (ι → Dual ℝ (totalDegreeLT ι ℝ k))

private theorem momentData_finrank_le (hK : affineSpan ℝ (Set.range K.points) = ⊤) (k : ℕ) :
    finrank ℝ (K.MomentData k) ≤ finrank ℝ (raviartThomas ι ℝ k) := by
  have hd := (K.affineBasis hK).card_eq_finrank_add_one
  rw [Fintype.card_fin, finrank_euclideanSpace, Nat.add_right_cancel_iff] at hd
  have : Nonempty ι := Fintype.card_pos_iff.mp (hd ▸ NeZero.pos d)
  unfold MomentData
  -- Supply freeness for the dependent family of facet annihilators.
  have (i : Fin (d + 1)) : Free ℝ (LinearMap.ker
      ((K.faceOpposite i).tracePullback k)).dualAnnihilator :=
    Free.of_divisionRing ℝ (LinearMap.ker ((K.faceOpposite i).tracePullback k)).dualAnnihilator
  rw [finrank_prod, finrank_pi_fintype, finrank_pi_fintype, finrank_raviartThomas]
  refine le_trans (Nat.add_le_add_right
    (Finset.sum_le_sum fun i _ ↦ (K.faceOpposite i).facet_dimension_le k) _) ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Subspace.dual_finrank_eq, ← hd]
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne d)
  cases k with
  | zero =>
    rw [totalDegreeLT_zero]
    simp only [zero_add, Nat.choose_self, mul_one, add_le_iff_nonpos_right,
      nonpos_iff_eq_zero, mul_eq_zero]
    exact Or.inr (finrank_bot _ _)
  | succ k =>
    rw [totalDegreeLT_succ, finrank_restrictTotalDegree, ← hd, hn]
    simp only [Nat.succ_sub_one, Nat.succ_add, Nat.add_succ]
    rw [Nat.choose_succ_succ (k + n + 1) n]
    simp only [Nat.succ_eq_add_one]
    exact le_of_eq (by ring)

private def facetMoment {S : Simplex ℝ (EuclideanSpace ℝ ι) d}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IntegrableOn f S.closedInterior μHE[d]) (k : ℕ) :
    (LinearMap.ker (S.tracePullback k)).dualAnnihilator := by
  refine ⟨(S.polynomialMoment hf).domRestrict _,
    (Submodule.mem_dualAnnihilator _).2 fun q hq ↦ ?_⟩
  have he := LinearMap.mem_ker.mp hq
  have hz : Set.EqOn (polynomialEvalₗ ι q) 0 S.closedInterior := by
    intro x hx
    have hm : x ∈ Set.range S.cellMap := by
      rw [S.range_cellMap]
      exact S.closedInterior_subset_affineSpan hx
    obtain ⟨y, rfl⟩ := hm
    -- The subtype coercion of the codomain restriction evaluates the pullback.
    exact congrFun (congrArg Subtype.val he) y
  simp only [LinearMap.domRestrict_apply, polynomialMoment_apply]
  exact setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by simp [hz hx]

omit [NeZero d] in
private theorem facetMoment_apply {S : Simplex ℝ (EuclideanSpace ℝ ι) d}
    {f : EuclideanSpace ℝ ι → ℝ} (hf : IntegrableOn f S.closedInterior μHE[d]) (k : ℕ)
    (q : restrictTotalDegree ι ℝ k) :
    (facetMoment hf k).val q = ∫ x in S.closedInterior, f x * polynomialEvalₗ ι q x ∂μHE[d] :=
  S.polynomialMoment_apply hf q

private theorem integrable_normalComp (v : ι → MvPolynomial ι ℝ) (i : Fin (d + 1)) :
    IntegrableOn (normalComp v (K.facetNormal i)) (K.faceOpposite i).closedInterior
      μHE[d - 1] := by
  simp only [IntegrableOn, funext (normalComp_def v (K.facetNormal i))]
  refine integrable_finsetSum _ fun l _ ↦ Integrable.const_mul ?_ _
  exact memLp_one_iff_integrable.mp
    ((K.faceOpposite i).memLp_euclideanHausdorffMeasure_of_mem_polynomialsDegLE
      ((polynomialEvalₗ_mem_polynomialsDegLE_iff ι _ (v l)).2 le_rfl) 1)

variable (μ : Measure (EuclideanSpace ℝ ι)) [IsLocallyFiniteMeasure μ]

omit [NeZero d] in
private theorem integrable_component (q : MvPolynomial ι ℝ) :
    IntegrableOn (polynomialEvalₗ ι q) K.closedInterior μ :=
  (q.contDiff_polynomialEvalₗ (n := 0)).continuous.continuousOn.integrableOn_compact
    K.isCompact_closedInterior

private def momentMap (k : ℕ) : raviartThomas ι ℝ k →ₗ[ℝ] K.MomentData k where
  toFun v := (fun i ↦ facetMoment (K.integrable_normalComp v i) k,
    fun l ↦ (K.polynomialMoment (K.integrable_component μ (v.val l))).domRestrict _)
  map_add' v w := by
    refine Prod.ext (funext fun i ↦ Subtype.ext (LinearMap.ext fun q ↦ ?_))
      (funext fun l ↦ LinearMap.ext fun q ↦ ?_)
    · simp only [facetMoment_apply, Prod.fst_add, Pi.add_apply, Submodule.coe_add,
        LinearMap.add_apply, normalComp_add, add_mul]
      exact integral_add
        ((K.integrable_normalComp v i).mul_polynomialEvalₗ q)
        ((K.integrable_normalComp w i).mul_polynomialEvalₗ q)
    · simp only [LinearMap.domRestrict_apply, polynomialMoment_apply, Prod.snd_add, Pi.add_apply,
        Submodule.coe_add, map_add, LinearMap.add_apply, add_mul]
      exact integral_add
        ((K.integrable_component μ (v.val l)).mul_polynomialEvalₗ q)
        ((K.integrable_component μ (w.val l)).mul_polynomialEvalₗ q)
  map_smul' a v := by
    refine Prod.ext (funext fun i ↦ Subtype.ext (LinearMap.ext fun q ↦ ?_))
      (funext fun l ↦ LinearMap.ext fun q ↦ ?_) <;>
      simp [facetMoment_apply, polynomialMoment_apply, mul_assoc, integral_const_mul]

private theorem momentMap_fst_apply (v : raviartThomas ι ℝ k) (i : Fin (d + 1))
    (q : restrictTotalDegree ι ℝ k) :
    ((K.momentMap μ k v).1 i).val q = ∫ x in (K.faceOpposite i).closedInterior,
      normalComp v (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1] :=
  facetMoment_apply (K.integrable_normalComp v i) k q

private theorem momentMap_snd_apply (v : raviartThomas ι ℝ k) (l : ι) (q : totalDegreeLT ι ℝ k) :
    (K.momentMap μ k v).2 l q = ∫ x in K.closedInterior,
      polynomialEvalₗ ι (v.val l) x * polynomialEvalₗ ι q x ∂μ :=
  K.polynomialMoment_apply (K.integrable_component μ (v.val l)) q

variable [μ.IsOpenPosMeasure]

private theorem momentMap_injective (hK : affineSpan ℝ (Set.range K.points) = ⊤) (k : ℕ) :
    Function.Injective (K.momentMap μ k) := by
  refine (injective_iff_map_eq_zero (K.momentMap μ k)).mpr fun v hv ↦ ?_
  apply Subtype.ext
  apply K.eq_zero_of_raviartThomas_moments hK (μ := μ) v.property
  · intro i q hq
    exact (K.momentMap_fst_apply μ v i ⟨q, hq⟩).symm.trans
      (congrArg (fun z : K.MomentData k ↦ (z.1 i).val ⟨q, hq⟩) hv)
  · intro w hw
    rw [integral_finsetSum _ fun l _ ↦
      (K.integrable_component μ (v.val l)).mul_polynomialEvalₗ (w l)]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    let q : totalDegreeLT ι ℝ k := ⟨w l, mem_totalDegreeLT.mpr (Or.inr (hw l))⟩
    exact (K.momentMap_snd_apply μ v l q).symm.trans
      (congrArg (fun z : K.MomentData k ↦ z.2 l q) hv)

private theorem momentMap_bijective (hK : affineSpan ℝ (Set.range K.points) = ⊤) (k : ℕ) :
    Function.Bijective (K.momentMap μ k) := by
  -- The upper bound on the number of moments now forces surjectivity.
  have hi := K.momentMap_injective μ hK k
  have he := (LinearMap.finrank_le_finrank_of_injective hi).antisymm
    (K.momentData_finrank_le hK k)
  exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V := raviartThomas ι ℝ k) (V₂ := K.MomentData k) (f := K.momentMap μ k) he).mp hi⟩

/-- Every linear functional on the Raviart–Thomas space is a sum of one normal moment
per facet and a cell moment. The tests depend only on the functional, and the cell test
vanishes at degree zero. -/
theorem exists_dual_eq_sum_raviartThomas_moments
    (hK : affineSpan ℝ (Set.range K.points) = ⊤) {k : ℕ} (φ : Dual ℝ (raviartThomas ι ℝ k)) :
    ∃ (q : Fin (d + 1) → restrictTotalDegree ι ℝ k) (w : ι → totalDegreeLT ι ℝ k),
      ∀ v : raviartThomas ι ℝ k, φ v =
        (∑ i, ∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ ι (q i) x ∂μHE[d - 1]) +
        ∫ x in K.closedInterior,
          ∑ l, polynomialEvalₗ ι (v.val l) x * polynomialEvalₗ ι (w l) x ∂μ := by
  classical
  let e := LinearEquiv.ofBijective _ (K.momentMap_bijective μ hK k)
  let ψ := φ.comp e.symm.toLinearMap
  let A (i : Fin (d + 1)) := (LinearMap.ker ((K.faceOpposite i).tracePullback k)).dualAnnihilator
  let B (_ : ι) := Dual ℝ (totalDegreeLT ι ℝ k)
  let F := ψ.comp (LinearMap.inl ℝ (∀ i, A i) (∀ l, B l))
  let G := ψ.comp (LinearMap.inr ℝ (∀ i, A i) (∀ l, B l))
  -- Extend from the annihilator to the whole facet dual before taking its representing test.
  let q i := (Module.evalEquiv ℝ (restrictTotalDegree ι ℝ k)).symm
    (Subspace.dualLift (A i) (F.comp (LinearMap.single ℝ (fun j ↦ ↥(A j)) i)))
  let w l := (Module.evalEquiv ℝ (totalDegreeLT ι ℝ k)).symm
    (G.comp (LinearMap.single ℝ B l))
  have hψ (z : K.MomentData k) :
      ψ z = (∑ i, (z.1 i).val (q i)) + ∑ l, z.2 l (w l) := by
    simp only [q, w, Module.apply_evalEquiv_symm_apply, Subspace.dualLift_of_subtype,
      LinearMap.comp_apply, LinearMap.single_apply, ← map_sum, Finset.univ_sum_single]
    simp [F, G, ← map_add]
  refine ⟨q, w, fun v ↦ ?_⟩
  have he : φ v = ψ (K.momentMap μ k v) := by
    simp only [ψ, e, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.ofBijective_symm_apply_apply]
  rw [he, hψ, integral_finsetSum _ fun l _ ↦
    (K.integrable_component μ (v.val l)).mul_polynomialEvalₗ (w l)]
  simp only [momentMap_fst_apply, momentMap_snd_apply]

variable {μ}

/-- Independent integrable normal data on the facets and component data on the cell
determine exactly one Raviart–Thomas field by their polynomial moments. At degree zero
only the facet integrals are prescribed. -/
theorem existsUnique_raviartThomas_of_moments (hK : affineSpan ℝ (Set.range K.points) = ⊤)
    (k : ℕ) {g : Fin (d + 1) → EuclideanSpace ℝ ι → ℝ} {f : ι → EuclideanSpace ℝ ι → ℝ}
    (hg : ∀ i, IntegrableOn (g i) (K.faceOpposite i).closedInterior μHE[d - 1])
    (hf : ∀ l, IntegrableOn (f l) K.closedInterior μ) :
    ∃! v : raviartThomas ι ℝ k,
      (∀ i, ∀ q ∈ restrictTotalDegree ι ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior, g i x * polynomialEvalₗ ι q x ∂μHE[d - 1]) ∧
      ∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior,
          ∑ l, polynomialEvalₗ ι (v.val l) x * polynomialEvalₗ ι (w l) x ∂μ) =
        ∫ x in K.closedInterior, ∑ l, f l x * polynomialEvalₗ ι (w l) x ∂μ := by
  let b : K.MomentData k :=
    (fun i ↦ facetMoment (hg i) k, fun l ↦ (K.polynomialMoment (hf l)).domRestrict _)
  -- Each projection of the product evaluates to the corresponding defining integral.
  have hb₁ (i : Fin (d + 1)) (q : restrictTotalDegree ι ℝ k) : (b.1 i).val q =
      ∫ x in (K.faceOpposite i).closedInterior, g i x * polynomialEvalₗ ι q x ∂μHE[d - 1] :=
    facetMoment_apply (hg i) k q
  have hb₂ (l : ι) (q : totalDegreeLT ι ℝ k) :
      b.2 l q = ∫ x in K.closedInterior, f l x * polynomialEvalₗ ι q x ∂μ :=
    K.polynomialMoment_apply (hf l) q
  refine (existsUnique_congr ?_).mp ((K.momentMap_bijective μ hK k).existsUnique b)
  intro v
  constructor
  · intro h
    refine ⟨fun i q hq ↦ ?_, fun w hw ↦ ?_⟩
    · rw [← K.momentMap_fst_apply μ v i ⟨q, hq⟩, h, hb₁]
    rw [integral_finsetSum _ fun l _ ↦
        (K.integrable_component μ (v.val l)).mul_polynomialEvalₗ (w l),
      integral_finsetSum _ fun l _ ↦ (hf l).mul_polynomialEvalₗ (w l)]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [← K.momentMap_snd_apply μ v l ⟨w l, mem_totalDegreeLT.mpr (Or.inr (hw l))⟩, h, hb₂]
  · rintro ⟨hF, hC⟩
    refine Prod.ext (funext fun i ↦ Subtype.ext (LinearMap.ext fun q ↦ ?_))
      (funext fun l ↦ LinearMap.ext fun q ↦ ?_)
    · rw [momentMap_fst_apply, hb₁]
      exact hF i q q.property
    -- Recover scalar moments by testing a single component at a time.
    classical
    rcases mem_totalDegreeLT.mp q.property with hq | hdeg
    · have hzero : q = 0 := Subtype.ext hq
      simp [hzero]
    let w : ι → MvPolynomial ι ℝ := Pi.single l q.val
    have hw (j : ι) : (w j).totalDegree < k := by
      by_cases hj : j = l
      · simpa [w, hj] using hdeg
      · simpa [w, Pi.single_eq_of_ne hj] using (Nat.zero_le _).trans_lt hdeg
    have hs (a : ι → ℝ) (x : EuclideanSpace ℝ ι) :
        ∑ j, a j * polynomialEvalₗ ι (w j) x =
          a l * polynomialEvalₗ ι q x := by
      rw [Finset.sum_eq_single l]
      · simp [w]
      · intro j _ hj
        simp [w, Pi.single_eq_of_ne hj]
      · simp
    simpa only [hs, momentMap_snd_apply, hb₂] using hC _ hw

/-- The canonical Raviart–Thomas interpolant of a field continuous on the closed simplex
exists and is unique. It preserves all normal moments through degree `k` on each facet
and all vector moments of degree strictly below `k` in the cell. -/
theorem existsUnique_raviartThomas_interpolant (hK : affineSpan ℝ (Set.range K.points) = ⊤)
    (k : ℕ) {u : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} (hu : ContinuousOn u K.closedInterior) :
    ∃! v : raviartThomas ι ℝ k,
      (∀ i, ∀ q ∈ restrictTotalDegree ι ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior,
          ⟪u x, K.facetNormal i⟫ * polynomialEvalₗ ι q x ∂μHE[d - 1]) ∧
      ∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior,
          ∑ l, polynomialEvalₗ ι (v.val l) x * polynomialEvalₗ ι (w l) x ∂μ) =
        ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (w l) x ∂μ := by
  refine K.existsUnique_raviartThomas_of_moments hK k
    (g := fun i x ↦ ⟪u x, K.facetNormal i⟫) (f := fun l x ↦ u x l) ?_ ?_
  · intro i
    have hc := (hu.mono (K.closedInterior_faceOpposite_subset_closedInterior i)).inner
      (𝕜 := ℝ) (continuousOn_const (c := K.facetNormal i))
    rw [IntegrableOn, Measure.euclideanHausdorffMeasure_def, Measure.restrict_smul]
    exact ((K.faceOpposite i).memLp_hausdorffMeasure_of_continuousOn_closedInterior
      hc 1) |> memLp_one_iff_integrable.mp |>.smul_measure_nnreal
  · intro l
    exact ((PiLp.continuous_apply 2 _ l).comp_continuousOn hu).integrableOn_compact
      K.isCompact_closedInterior

variable (μ) (hK : affineSpan ℝ (Set.range K.points) = ⊤) (k : ℕ)

private theorem interpolant_add (u v : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)) :
    (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
      (u + v).continuous.continuousOn).exists.choose =
    (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
      u.continuous.continuousOn).exists.choose +
    (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
      v.continuous.continuousOn).exists.choose := by
  let p (f : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)) :=
    (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
      f.continuous.continuousOn).exists.choose
  have hp (f : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)) :=
    (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
      f.continuous.continuousOn).exists.choose_spec
  apply (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
    (u + v).continuous.continuousOn).unique (hp (u + v))
  constructor
  · intro i q hq
    have hi {f : EuclideanSpace ℝ ι → ℝ} (hf : Continuous f) :
        IntegrableOn (fun x ↦ f x * polynomialEvalₗ ι q x)
          (K.faceOpposite i).closedInterior μHE[d - 1] :=
      (K.faceOpposite i).integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior
        (hf.mul (q.contDiff_polynomialEvalₗ (n := 0)).continuous).continuousOn
    simp only [Submodule.coe_add, normalComp_add, add_apply, inner_add_left, add_mul]
    rw [integral_add (hi (continuous_normalComp (p u) _)) (hi (continuous_normalComp (p v) _)),
      integral_add (hi (u.continuous.inner continuous_const))
        (hi (v.continuous.inner continuous_const)), (hp u).1 i q hq, (hp v).1 i q hq]
  · intro w hw
    have hi {f : ι → EuclideanSpace ℝ ι → ℝ} (hf : ∀ l, Continuous (f l)) :
        IntegrableOn (fun x ↦ ∑ l, f l x * polynomialEvalₗ ι (w l) x) K.closedInterior μ :=
      (continuous_finsetSum Finset.univ fun l _ ↦
        (hf l).mul ((w l).contDiff_polynomialEvalₗ (n := 0)).continuous).continuousOn
          |>.integrableOn_compact (μ := μ) K.isCompact_closedInterior
    have hv (f : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)) :=
      hi (f := fun l x ↦ f x l) (fun l ↦ (PiLp.continuous_apply 2 _ l).comp f.continuous)
    have ht (f : raviartThomas ι ℝ k) :=
      hi (fun l ↦ ((f.val l).contDiff_polynomialEvalₗ (n := 0)).continuous)
    simp only [Submodule.coe_add, Pi.add_apply, map_add, add_apply,
      PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    rw [integral_add (ht (p u)) (ht (p v)), integral_add (hv u) (hv v),
      (hp u).2 w hw, (hp v).2 w hw]

/-- Canonical Raviart–Thomas interpolation on a full-dimensional simplex, linear in
the input field. Use `μ = volume` for the standard cell moments. -/
def raviartThomasInterpolant :
    C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι) →ₗ[ℝ] raviartThomas ι ℝ k where
  toFun u := (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
    u.continuous.continuousOn).exists.choose
  map_add' := K.interpolant_add μ hK k
  map_smul' a u := by
    have h := (K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
      u.continuous.continuousOn).exists.choose_spec
    have hs := K.existsUnique_raviartThomas_interpolant (μ := μ) hK k
      (a • u).continuous.continuousOn
    apply hs.unique hs.exists.choose_spec
    constructor
    · intro i q hq
      simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, normalComp_smul, smul_apply,
        real_inner_smul_left, mul_assoc, integral_const_mul, h.1 i q hq]
    · intro w hw
      simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Pi.smul_apply, map_smul,
        smul_apply, PiLp.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum,
        integral_const_mul, h.2 w hw]

/-- The defining moments characterize the canonical interpolant, including at degree
zero where there are no cell tests. -/
theorem raviartThomasInterpolant_eq_iff (u : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι))
    (v : raviartThomas ι ℝ k) :
    K.raviartThomasInterpolant μ hK k u = v ↔
      (∀ i, ∀ q ∈ restrictTotalDegree ι ℝ k,
        (∫ x in (K.faceOpposite i).closedInterior,
          normalComp v (K.facetNormal i) x * polynomialEvalₗ ι q x ∂μHE[d - 1]) =
        ∫ x in (K.faceOpposite i).closedInterior,
          ⟪u x, K.facetNormal i⟫ * polynomialEvalₗ ι q x ∂μHE[d - 1]) ∧
      ∀ w : ι → MvPolynomial ι ℝ, (∀ l, (w l).totalDegree < k) →
        (∫ x in K.closedInterior,
          ∑ l, polynomialEvalₗ ι (v.val l) x * polynomialEvalₗ ι (w l) x ∂μ) =
        ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (w l) x ∂μ := by
  have h := K.existsUnique_raviartThomas_interpolant (μ := μ) hK k u.continuous.continuousOn
  exact ⟨fun he ↦ he ▸ h.exists.choose_spec, h.unique h.exists.choose_spec⟩

/-- Canonical interpolation preserves the facet normal moments through degree `k`. -/
theorem integral_normalComp_raviartThomasInterpolant
    (u : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)) (i : Fin (d + 1))
    (q : MvPolynomial ι ℝ) (hq : q ∈ restrictTotalDegree ι ℝ k) :
    (∫ x in (K.faceOpposite i).closedInterior,
      normalComp (K.raviartThomasInterpolant μ hK k u) (K.facetNormal i) x *
        polynomialEvalₗ ι q x ∂μHE[d - 1]) =
    ∫ x in (K.faceOpposite i).closedInterior,
      ⟪u x, K.facetNormal i⟫ * polynomialEvalₗ ι q x ∂μHE[d - 1] :=
  ((K.raviartThomasInterpolant_eq_iff μ hK k u _).1 rfl).1 i q hq

/-- Canonical interpolation preserves the cell moments against vector polynomials of
degree strictly below `k`. -/
theorem integral_raviartThomasInterpolant_mul
    (u : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)) (w : ι → MvPolynomial ι ℝ)
    (hw : ∀ l, (w l).totalDegree < k) :
    (∫ x in K.closedInterior,
      ∑ l, polynomialEvalₗ ι ((K.raviartThomasInterpolant μ hK k u).val l) x *
        polynomialEvalₗ ι (w l) x ∂μ) =
    ∫ x in K.closedInterior, ∑ l, u x l * polynomialEvalₗ ι (w l) x ∂μ :=
  ((K.raviartThomasInterpolant_eq_iff μ hK k u _).1 rfl).2 w hw

/-- The interpolant depends only on the restriction of its input to the closed cell. -/
theorem raviartThomasInterpolant_congr {u v : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)}
    (h : Set.EqOn u v K.closedInterior) :
    K.raviartThomasInterpolant μ hK k u = K.raviartThomasInterpolant μ hK k v := by
  apply (K.raviartThomasInterpolant_eq_iff μ hK k u _).2
  constructor
  · intro i q hq
    rw [K.integral_normalComp_raviartThomasInterpolant μ hK k v i q hq]
    apply setIntegral_congr_fun (K.faceOpposite i).isCompact_closedInterior.measurableSet
    intro x hx
    simp only [h (K.closedInterior_faceOpposite_subset_closedInterior i hx)]
  · intro w hw
    rw [K.integral_raviartThomasInterpolant_mul μ hK k v w hw]
    apply setIntegral_congr_fun K.isCompact_closedInterior.measurableSet
    intro x hx
    simp only [h hx]

/-- Interpolation reproduces any field represented on the cell by a member of `RT_k`. -/
theorem raviartThomasInterpolant_eq_of_eqOn (u : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι))
    (v : raviartThomas ι ℝ k)
    (h : ∀ x ∈ K.closedInterior, ∀ l, u x l = polynomialEvalₗ ι (v.val l) x) :
    K.raviartThomasInterpolant μ hK k u = v := by
  apply (K.raviartThomasInterpolant_eq_iff μ hK k u v).2
  constructor
  · intro i q _
    apply setIntegral_congr_fun (K.faceOpposite i).isCompact_closedInterior.measurableSet
    intro x hx
    simp only [normalComp_def, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      h x (K.closedInterior_faceOpposite_subset_closedInterior i hx)]
  · intro w _
    apply setIntegral_congr_fun K.isCompact_closedInterior.measurableSet
    intro x hx
    simp only [h x hx]

end Affine.Simplex

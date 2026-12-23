/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumericalAnalysis.FiniteElement.RaviartThomas.Interpolation
public import TauCeti.NumericalAnalysis.FiniteElement.Neighbor
public import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Assembly of the canonical Raviart–Thomas interpolant

The canonical interpolant is a linear operator on continuous fields. On a common facet,
two cell interpolants have the same normal component precisely when the input fields
have the same normal moments through degree `k`, measured with a common normal. In
particular, interpolation of one continuous field on the whole mesh yields a conforming
family even though the tangential components need not agree.

This is the interpolation step used after smoothing in the construction of commuting
projections. Canonical interpolation itself requires traces and is not an operator on
arbitrary square-integrable fields.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*,
  Springer, 2021, Definition 14.10, Proposition 14.15, Chapters 18 and 23.
-/

public section

noncomputable section

open MeasureTheory MvPolynomial TauCeti
open scoped RealInnerProductSpace

namespace Affine.Simplex

variable {ι : Type*} [Fintype ι] {d k : ℕ} [NeZero d]
  (K : Simplex ℝ (EuclideanSpace ℝ ι) d)

/-- Two Raviart–Thomas fields have the same normal trace on a facet if and only if
their normal moments through degree `k` agree there. -/
theorem eqOn_normalComp_iff_integral_eq {v w : ι → MvPolynomial ι ℝ}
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
  intro h
  have hsub (x : EuclideanSpace ℝ ι) :
      normalComp (v - w) (K.facetNormal i) x =
        normalComp v (K.facetNormal i) x - normalComp w (K.facetNormal i) x := by
    simp [normalComp_def, mul_sub, Finset.sum_sub_distrib]
  intro x hx
  rw [← sub_eq_zero, ← hsub]
  refine K.eqOn_normalComp_zero_of_raviartThomas_moments (Submodule.sub_mem _ hv hw) i ?_ hx
  intro q hq
  have hi (u : ι → MvPolynomial ι ℝ) :
      IntegrableOn (fun x ↦ normalComp u (K.facetNormal i) x * polynomialEvalₗ ι q x)
        (K.faceOpposite i).closedInterior μHE[d - 1] :=
    (K.faceOpposite i).integrableOn_euclideanHausdorffMeasure_of_continuousOn_closedInterior
      ((continuous_normalComp u (K.facetNormal i)).mul
        (q.contDiff_polynomialEvalₗ (n := 0)).continuous).continuousOn
  simp only [hsub, sub_mul]
  rw [integral_sub (hi v) (hi w), h q hq, sub_self]

variable (μ : Measure (EuclideanSpace ℝ ι)) [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
  (hK : affineSpan ℝ (Set.range K.points) = ⊤) (k : ℕ)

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

/-- The interpolant depends only on the restriction of its input to the closed cell. -/
theorem raviartThomasInterpolant_congr {u v : C(EuclideanSpace ℝ ι, EuclideanSpace ℝ ι)}
    (h : Set.EqOn u v K.closedInterior) :
    K.raviartThomasInterpolant μ hK k u = K.raviartThomasInterpolant μ hK k v := by
  apply (K.raviartThomasInterpolant_eq_iff μ hK k u _).2
  obtain ⟨hF, hC⟩ := (K.raviartThomasInterpolant_eq_iff μ hK k v _).1 rfl
  constructor
  · intro i q hq
    rw [hF i q hq]
    apply setIntegral_congr_fun (K.faceOpposite i).isCompact_closedInterior.measurableSet
    intro x hx
    simp only [h (K.closedInterior_faceOpposite_subset_closedInterior i hx)]
  · intro w hw
    rw [hC w hw]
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

namespace TauCeti.SimplicialMesh

variable {d : ℕ} [NeZero d] (M : SimplicialMesh d) (k : ℕ)

/-- The canonical Raviart–Thomas interpolant of a continuous field on a mesh,
with the local polynomial coefficients retained on each cell. -/
def raviartThomasInterpolant :
    C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)) →ₗ[ℝ]
      Fin M.numCells → raviartThomas (Fin d) ℝ k :=
  LinearMap.pi fun i ↦
    (M.cell i).raviartThomasInterpolant volume (M.affineSpan_cell_eq_top i) k

/-- Each component of the mesh interpolant is the canonical cell interpolant. -/
@[simp]
theorem raviartThomasInterpolant_apply
    (u : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) (i : Fin M.numCells) :
    M.raviartThomasInterpolant k u i =
      (M.cell i).raviartThomasInterpolant volume (M.affineSpan_cell_eq_top i) k u :=
  (rfl)

/-- Across a shared facet, the normal traces of the two local interpolants agree
exactly when the inputs have matching normal moments there. Both sides use the
outward normal of the first cell. -/
theorem eqOn_normalComp_raviartThomasInterpolant_iff
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j)
    (u v : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d))) :
    Set.EqOn (normalComp (M.raviartThomasInterpolant k u i) ((M.cell i).facetNormal a))
        (normalComp (M.raviartThomasInterpolant k v j) ((M.cell i).facetNormal a))
        ((M.cell i).faceOpposite a).closedInterior ↔
      ∀ q ∈ restrictTotalDegree (Fin d) ℝ k,
        (∫ x in ((M.cell i).faceOpposite a).closedInterior,
          ⟪u x, (M.cell i).facetNormal a⟫ * polynomialEvalₗ (Fin d) q x ∂μHE[d - 1]) =
        ∫ x in ((M.cell i).faceOpposite a).closedInterior,
          ⟪v x, (M.cell i).facetNormal a⟫ * polynomialEvalₗ (Fin d) q x ∂μHE[d - 1] := by
  rw [M.neighbor_def, Option.map_eq_some_iff] at h
  obtain ⟨⟨j, b⟩, hb, rfl⟩ := h
  rw [(M.cell i).eqOn_normalComp_iff_integral_eq
    (M.raviartThomasInterpolant k u i).property (M.raviartThomasInterpolant k v j).property]
  have hi := ((M.cell i).raviartThomasInterpolant_eq_iff volume
    (M.affineSpan_cell_eq_top i) k u _).1 rfl
  have hj := ((M.cell j).raviartThomasInterpolant_eq_iff volume
    (M.affineSpan_cell_eq_top j) k v _).1 rfl
  -- Transfer the second moment to the first orientation before comparing the inputs.
  refine forall_congr' fun q ↦ forall_congr' fun hq ↦ ?_
  have he := hj.1 b q hq
  rw [M.closedInterior_faceOpposite_eq_of_neighborFacet_eq_some hb,
    M.facetNormal_eq_neg_of_neighborFacet_eq_some hb] at he
  simp only [normalComp_neg_dir, inner_neg_right, neg_mul, integral_neg, neg_inj] at he
  rw [raviartThomasInterpolant_apply, raviartThomasInterpolant_apply, hi.1 a q hq, he]

/-- **Normal continuity of the canonical interpolant.** The cell polynomials
have matching normal components at every point of each closed interior facet. -/
theorem eqOn_normalComp_raviartThomasInterpolant
    (u : C(EuclideanSpace ℝ (Fin d), EuclideanSpace ℝ (Fin d)))
    {i j : Fin M.numCells} {a : Fin (d + 1)} (h : M.neighbor i a = some j) :
    Set.EqOn (normalComp (M.raviartThomasInterpolant k u i) ((M.cell i).facetNormal a))
      (normalComp (M.raviartThomasInterpolant k u j) ((M.cell i).facetNormal a))
      ((M.cell i).faceOpposite a).closedInterior :=
  (M.eqOn_normalComp_raviartThomasInterpolant_iff k h u u).2 fun _ _ ↦ rfl

end TauCeti.SimplicialMesh

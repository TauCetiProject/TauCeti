/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Boundary
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.Metric
import TauCeti.Geometry.Manifold.Boundary.SmoothMap
import TauCeti.Geometry.Manifold.Riemannian.Gradient.RegularValue
import TauCeti.Geometry.Manifold.Riemannian.Gradient.Unit
import TauCeti.Geometry.Manifold.Riemannian.Immersion.LevelSet
import TauCeti.Topology.VectorBundle.Smul

/-!
# The metric in boundary normal coordinates

Let `D = {f ≤ a}` be a regular sublevel of a boundaryless Riemannian manifold `N`, with the metric
pulled back along its inclusion `j`. The inward unit normal of `D` at `q ∈ ∂D`, pushed forward to
`N`, is `ν = -grad f / |grad f|` (`TauCeti.mfderiv_inwardUnitNormal_scalarRegularSublevel`), and the
**boundary normal coordinates** are given by `E (q, r) = exp_q (r ν q)` on `∂D × ℝ`
(`TauCeti.Manifold.riemannianExpAlong`). Let `h_r` be the form induced on `∂D` by the parallel map
`q ↦ E (q, r)` (`TauCeti.Manifold.fermiCoordinateForm`). Then:

* `ν` is a smooth unit normal field along `∂D → N`
  (`TauCeti.contMDiff_neg_normalize_mgradient_boundary`,
  `TauCeti.neg_normalize_mgradient_mem_orthogonalNormalSpace_boundary`), so that
  `E* g = dr² + h_r` on the domain of `E`
  (`TauCeti.inner_mfderiv_riemannianExpAlong_boundary`);
* `h_0 = h`, the induced metric of `∂D` (`TauCeti.fermiCoordinateForm_boundary_zero`);
* `II = -½ ∂_r h_r` at `r = 0` (`TauCeti.hasDerivAt_fermiCoordinateForm_boundary_zero`,
  `TauCeti.boundarySecondFundamentalForm_eq_neg_half_deriv`).

The smoothness of `h_r` in `(q, r)`, and its positivity where `dE` is injective, are
`TauCeti.Manifold.contMDiffOn_fermiCoordinateForm` and
`TauCeti.Manifold.fermiCoordinateForm_self_pos`.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Proposition 11.2.2.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (tubular neighbourhoods and Fermi coordinates).
-/

public section

noncomputable section

open Bundle Filter Manifold Module Set
open scoped ContDiff InnerProductSpace Manifold Topology

namespace TauCeti

open TauCeti.Manifold

variable {n : ℕ} {V G N : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [J.Boundaryless] [TopologicalSpace N]
  [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {f : N → ℝ} {a : ℝ} (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hreg : IsRegularValue J 𝓘(ℝ) f a)
  (hn : finrank ℝ V = n + 1)

omit [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- The inclusion `∂D → N` of the boundary of a regular sublevel `D = {f ≤ a}` is smooth. -/
theorem contMDiff_subtypeVal_subtypeVal_boundary_scalarRegularSublevel :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J ∞
      fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : N) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  exact (contMDiff_subtypeVal_scalarRegularSublevel hreg hn ENat.LEInfty.out hf).comp
    contMDiff_subtypeVal_boundary

omit [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- The differential of the inclusion `∂D → N` is the composite of those of `∂D → D` and `D → N`. -/
private theorem mfderiv_subtypeVal_subtypeVal_boundary_scalarRegularSublevel_apply
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
        (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : N)) q u =
      mfderiv (𝓡∂ (n + 1)) J (Subtype.val : {x | f x ≤ a} → N) q
        (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡∂ (n + 1))
          (Subtype.val : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → {x | f x ≤ a}) q u) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  exact DFunLike.congr_fun (mfderiv_comp q
    ((contMDiff_subtypeVal_scalarRegularSublevel hreg hn ENat.LEInfty.out hf).mdifferentiableAt
      (by simp) (x := (q : {x | f x ≤ a})))
    ((contMDiff_subtypeVal_boundary (n := n) (M := {x | f x ≤ a}) (k := ∞)).mdifferentiableAt
      (by simp) (x := q))) u

omit [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- On the boundary of a regular sublevel `D = {f ≤ a}` the function `f` is equal to `a`. -/
private theorem apply_boundary_scalarRegularSublevel
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) : f ((q : {x | f x ≤ a}) : N) = a := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  exact (boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hf).subset q.property

omit [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- The function `f` is constant on the boundary of a regular sublevel `D = {f ≤ a}`. -/
private theorem eventually_apply_boundary_scalarRegularSublevel_eq
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    ∀ᶠ p : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} in 𝓝 q,
      f ((p : {x | f x ≤ a}) : N) = f ((q : {x | f x ≤ a}) : N) :=
  .of_forall fun p ↦ (apply_boundary_scalarRegularSublevel hf hreg hn p).trans
    (apply_boundary_scalarRegularSublevel hf hreg hn q).symm

/-- The inward unit normal `-grad f / |grad f|` of a regular sublevel `D = {f ≤ a}` is a smooth
vector field along the inclusion `∂D → N`. -/
theorem contMDiff_neg_normalize_mgradient_boundary :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J.tangent ∞
      fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦
        (⟨((q : {x | f x ≤ a}) : N), -NormedSpace.normalize (mgradient J f (q : {x | f x ≤ a}))⟩ :
          TangentBundle J N) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  have : IsManifold J (∞ + 1) N := by simpa using (inferInstance : IsManifold J ∞ N)
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  have h := contMDiff_normalize_mgradient_of_forall_eq
    (contMDiff_subtypeVal_subtypeVal_boundary_scalarRegularSublevel hf hreg hn)
    (by simpa using hf) hreg (apply_boundary_scalarRegularSublevel hf hreg hn)
  simpa only [neg_one_smul] using (contMDiff_const (c := (-1 : ℝ))).smul_totalSpace h

omit [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- The inward unit normal `-grad f / |grad f|` of a regular sublevel `D = {f ≤ a}` has norm one. -/
theorem norm_neg_normalize_mgradient_boundary
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :
    ‖-NormedSpace.normalize (mgradient J f ((q : {x | f x ≤ a}) : N))‖ = 1 := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  rw [norm_neg, hreg.norm_normalize_mgradient (apply_boundary_scalarRegularSublevel hf hreg hn q)]

omit [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- The inward unit normal `-grad f / |grad f|` of a regular sublevel `D = {f ≤ a}` is orthogonal to
the boundary. -/
theorem neg_normalize_mgradient_mem_orthogonalNormalSpace_boundary
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    (-NormedSpace.normalize (mgradient J f ((q : {x | f x ≤ a}) : N))) ∈
      orthogonalNormalSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
        (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : N)) q := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  exact neg_mem (eventually_normalize_mgradient_mem_orthogonalNormalSpace
    (eventually_apply_boundary_scalarRegularSublevel_eq hf hreg hn q)).self_of_nhds

variable [T2Space N]

/-- **The metric in boundary normal coordinates.** For a regular sublevel `D = {f ≤ a}` and
`E (q, r) = exp_q (r ν q)` with the inward unit normal `ν = -grad f / |grad f|`, the pullback of the
metric of `N` along `E` is `dr² + h_r` at every point of the domain of `E`. -/
theorem inner_mfderiv_riemannianExpAlong_boundary :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    let ι : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} → N := fun q ↦ (q : {x | f x ≤ a})
    let ν : (q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a}) → TangentSpace J (ι q) :=
      fun q ↦ -NormedSpace.normalize (mgradient J f (ι q))
    ∀ p ∈ riemannianExpAlongDomain J ι ν,
      ∀ (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) p.1) (s t : ℝ),
      ⟪mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ)) J (riemannianExpAlong J ι ν) p (u, s),
        mfderiv (𝓘(ℝ, EuclideanSpace ℝ (Fin n)).prod 𝓘(ℝ)) J (riemannianExpAlong J ι ν) p
          (w, t)⟫_ℝ =
        s * t + fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J ι ν p u w := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  exact fun p hp u w s t ↦ inner_mfderiv_riemannianExpAlong_eq_mul_add
    BoundarylessManifold.isInteriorPoint
    ((contMDiff_neg_normalize_mgradient_boundary hf hreg hn).of_le (by simp))
    (.of_forall (norm_neg_normalize_mgradient_boundary hf hreg hn))
    (neg_normalize_mgradient_mem_orthogonalNormalSpace_boundary hf hreg hn p.1) hp u w s t

/-- The metric in boundary normal coordinates at `r = 0` is the induced metric of the boundary:
`h_0 = h`. -/
theorem fermiCoordinateForm_boundary_zero
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
      (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : N))
      (fun q ↦ -NormedSpace.normalize (mgradient J f (q : {x | f x ≤ a}))) (q, 0) u w =
      boundaryInducedForm q u w := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  rw [fermiCoordinateForm_zero, boundaryInducedForm_scalarRegularSublevel_apply hf hreg hn,
    mfderiv_subtypeVal_subtypeVal_boundary_scalarRegularSublevel_apply hf hreg hn,
    mfderiv_subtypeVal_subtypeVal_boundary_scalarRegularSublevel_apply hf hreg hn]

/-- **The second fundamental form in boundary normal coordinates.** For a regular sublevel
`D = {f ≤ a}` the derivative at `r = 0` of the metric `h_r` in boundary normal coordinates is
`-2 II`. -/
theorem hasDerivAt_fermiCoordinateForm_boundary_zero
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    HasDerivAt (fun r ↦ fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
      (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : N))
      (fun q ↦ -NormedSpace.normalize (mgradient J f (q : {x | f x ≤ a}))) (q, r) u w)
      (-2 * boundarySecondFundamentalForm q u w) 0 := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  have : IsManifold J 2 N := .of_le (n := ∞) (by simp)
  have : IsManifold 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) 2 ((𝓡∂ (n + 1)).boundary {x | f x ≤ a}) :=
    isManifold_boundary _
  -- The field `-grad f / |grad f|` is the unit gradient of `a - f`.
  have hν (y : N) : NormedSpace.normalize (mgradient J (fun y ↦ a - f y) y) =
      -NormedSpace.normalize (mgradient J f y) := by
    rw [mgradient_const_sub, NormedSpace.normalize_neg]
  have hfq : ContMDiffAt J 𝓘(ℝ) 2 f ((q : {x | f x ≤ a}) : N) := (hf.of_le (by simp)) _
  have h := hasDerivAt_fermiCoordinateForm_zero_normalize_mgradient (ρ := fun y ↦ a - f y)
    (f := fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : N)) (x := q)
    BoundarylessManifold.isInteriorPoint
    (by simpa only [hν] using
      (contMDiff_neg_normalize_mgradient_boundary hf hreg hn).of_le (by simp))
    (contMDiffAt_const.sub hfq)
    ((eventually_apply_boundary_scalarRegularSublevel_eq hf hreg hn q).mono fun _ hp ↦ by rw [hp])
    u w
  simp only [hν] at h
  refine h.congr_deriv ?_
  rw [boundarySecondFundamentalForm_scalarRegularSublevel_apply hf hreg hn,
    hessian_const_sub a hfq, mgradient_const_sub, norm_neg,
    mfderiv_subtypeVal_subtypeVal_boundary_scalarRegularSublevel_apply hf hreg hn,
    mfderiv_subtypeVal_subtypeVal_boundary_scalarRegularSublevel_apply hf hreg hn]
  ring

/-- **The second fundamental form in boundary normal coordinates**: `II = -½ ∂_r h_r` at
`r = 0`. -/
theorem boundarySecondFundamentalForm_eq_neg_half_deriv
    (q : letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
      (𝓡∂ (n + 1)).boundary {x | f x ≤ a})
    (u w : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) q) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    haveI := isContMDiffRiemannianBundle_scalarRegularSublevel hf hreg hn
    boundarySecondFundamentalForm q u w =
      -(1 / 2) * deriv (fun r ↦ fermiCoordinateForm 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) J
        (fun q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a} ↦ ((q : {x | f x ≤ a}) : N))
        (fun q ↦ -NormedSpace.normalize (mgradient J f (q : {x | f x ≤ a}))) (q, r) u w) 0 := by
  rw [(hasDerivAt_fermiCoordinateForm_boundary_zero hf hreg hn q u w).deriv]
  ring

end TauCeti

end

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Boundary.DefiningFunction.Sublevel
public import TauCeti.Geometry.Manifold.Riemannian.InwardUnitNormal
public import TauCeti.Geometry.Manifold.Riemannian.RegularDomain.Basic
public import TauCeti.Geometry.Manifold.TubularNeighborhood.Riemannian.NormalCollar.SignedDistance
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Length
import TauCeti.Geometry.Manifold.Riemannian.Gradient.RegularValue

/-!
# The signed distance of the boundary of a regular domain

Let `D = {f ≤ a}` be a regular sublevel of a boundaryless Riemannian manifold `N`, with the metric
pulled back along its inclusion, and let `c` be a normal tube (`TauCeti.Manifold.IsNormalTube`)
around the hypersurface `f⁻¹(a)`, parametrized by `i : M → N`, for a unit normal `ν` along which `f`
decreases, that is, a normal pointing into `D`. Then the signed distance `r` of the tube
(`TauCeti.NormalCollar.coordinate`) is positive inside `D` and negative outside, and:

* where `|r|` is the distance of `N` to the hypersurface, `r` is on `D` also the distance to `∂D`
  of the Riemannian manifold `D` itself
  (`TauCeti.Manifold.IsNormalTube.ofReal_coordinate_eq_iInf_riemannianEDist_boundary`), since
  the normal segment from the boundary to a point of `D` lies in `D`;
* `r` is a boundary defining function of `D` near `∂D`
  (`TauCeti.Manifold.IsNormalTube.isBoundaryDefiningFunctionOn_coordinate`), and its gradient
  on `∂D` is the inward unit normal of `D`
  (`TauCeti.Manifold.IsNormalTube.mgradient_coordinate_comp_subtypeVal_boundary`).

Such a tube exists by `TauCeti.Manifold.exists_isNormalTube_neg_normalize_mgradient`, and
`TauCeti.Manifold.exists_isNormalTube_coordinate_eq_boundary` combines the statements.

## References

* G. P. Paternain, M. Salo, G. Uhlmann, *Geometric Inverse Problems, with Emphasis on Two
  Dimensions*, Cambridge University Press (2023), Lemma 3.1.10.
* J. M. Lee, *Introduction to Riemannian Manifolds*, 2nd ed., Graduate Texts in Mathematics 176,
  Springer, 2018, Chapter 5 (tubular neighbourhoods and Fermi coordinates).
-/

public section

noncomputable section

open Bundle Function Manifold Module Set
open scoped ContDiff ENNReal Manifold Topology

namespace TauCeti.Manifold

open NormalCollar (coordinate contMDiffAt_coordinate contMDiffOn_coordinate)

variable {E H M V G N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [TopologicalSpace G] {J : ModelWithCorners ℝ V G} [J.Boundaryless]
  [TopologicalSpace N] [T2Space N] [ChartedSpace G N] [IsManifold J ∞ N]
  [RiemannianBundle (fun y : N ↦ TangentSpace J y)]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)]
  {i : M → N} {ν : (x : M) → TangentSpace J (i x)} {ε : M → ℝ}
  {c : PartialDiffeomorph (I.prod 𝓘(ℝ, ℝ)) J (M × ℝ) N ∞} {f : N → ℝ} {a : ℝ}

namespace IsNormalTube

/-- If `f` decreases along the normal field `ν` of the hypersurface `f⁻¹(a)`, then `a - f` has the
sign of the signed distance on the tube. -/
theorem sign_sub_eq_sign_coordinate (h : IsNormalTube i ν ε c)
    (hf : MDifferentiable J 𝓘(ℝ) f) (hi : range i = f ⁻¹' {a})
    (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N} (hy : y ∈ c.target) :
    SignType.sign (a - f y) = SignType.sign (coordinate c.toOpenPartialHomeomorph y) := by
  obtain ⟨p, hp, rfl⟩ := h.exists_eq_riemannianExpAlong hy
  rw [h.sign_sub_of_neg hf hi hν hp, h.coordinate_riemannianExpAlong hp]

/-- On the tube, `f ≤ a` exactly where the signed distance is nonnegative, if `f` decreases along
the normal field `ν`. -/
theorem coordinate_nonneg_iff (h : IsNormalTube i ν ε c) (hf : MDifferentiable J 𝓘(ℝ) f)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N}
    (hy : y ∈ c.target) : 0 ≤ coordinate c.toOpenPartialHomeomorph y ↔ f y ≤ a := by
  rw [← sign_nonneg_iff, ← h.sign_sub_eq_sign_coordinate hf hi hν hy, sign_nonneg_iff,
    sub_nonneg]

/-- On the tube, `f < a` exactly where the signed distance is positive, if `f` decreases along the
normal field `ν`. -/
theorem coordinate_pos_iff (h : IsNormalTube i ν ε c) (hf : MDifferentiable J 𝓘(ℝ) f)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) {y : N}
    (hy : y ∈ c.target) : 0 < coordinate c.toOpenPartialHomeomorph y ↔ f y < a := by
  rw [← sign_eq_one_iff, ← h.sign_sub_eq_sign_coordinate hf hi hν hy, sign_eq_one_iff, sub_pos]

variable {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f) (hreg : IsRegularValue J 𝓘(ℝ) f a)
  (hn : finrank ℝ V = n + 1)

/-- In the tube, the distance of the regular domain `D = {f ≤ a}` from `y ∈ D` to `∂D` is at most
the signed distance of `y`: the normal segment to `y` lies in `D`. -/
theorem iInf_riemannianEDist_boundary_le (h : IsNormalTube i ν ε c)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) (y : {y | f y ≤ a})
    (hy : (y : N) ∈ c.target) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ⨅ q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a}, riemannianEDist (𝓡∂ (n + 1)) y q ≤
      ENNReal.ofReal (coordinate c.toOpenPartialHomeomorph y) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have hfd : MDifferentiable J 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  have hr0 : 0 ≤ coordinate c.toOpenPartialHomeomorph y :=
    (h.coordinate_nonneg_iff hfd hi hν hy).2 y.property
  obtain ⟨⟨x, r⟩, hp, hpy⟩ := h.exists_eq_riemannianExpAlong hy
  have hr : coordinate c.toOpenPartialHomeomorph y = r := hpy ▸ h.coordinate_riemannianExpAlong hp
  rw [hr] at hr0 ⊢
  -- The normal segment `t ↦ E (x, t)`, `0 ≤ t ≤ r`, is a curve in `D`.
  have hseg (t : ℝ) (ht : t ∈ Icc 0 r) : f (riemannianExpAlong J i ν (x, t)) ≤ a := by
    have hpt : (x, t) ∈ c.source := by
      rw [h.mem_source_iff] at hp ⊢
      exact (abs_le_abs_of_nonneg ht.1 ht.2).trans_lt hp
    rw [← h.coordinate_nonneg_iff hfd hi hν (h.riemannianExpAlong_mem_target hpt),
      h.coordinate_riemannianExpAlong hpt]
    exact ht.1
  classical
  let γ : ℝ → {x | f x ≤ a} := fun t ↦
    if ht : f (riemannianExpAlong J i ν (x, t)) ≤ a then ⟨_, ht⟩ else y
  have hγ : EqOn (Subtype.val ∘ γ) (fun t ↦ riemannianExp J N (i x) (t • ν x)) (Icc 0 r) :=
    fun t ht ↦ (congrArg Subtype.val (dite_eq_left (hseg t ht))).trans
      (riemannianExpAlong_def (x, t))
  have hrI : r ∈ geodesicInterval J N (i x) (ν x) :=
    mk_mem_riemannianExpAlongDomain_iff.1 (h.source_subset hp)
  have h0I : (0 : ℝ) ∈ geodesicInterval J N (i x) (ν x) := zero_mem_geodesicInterval
  have hsmooth : ContMDiffOn 𝓘(ℝ) J 1 (fun t : ℝ ↦ riemannianExp J N (i x) (t • ν x)) (Icc 0 r) :=
    ((isGeodesicCurveOnFrom_riemannianExp_smul (i x) (ν x)).isGeodesicCurveOn.contMDiffOn.mono
      (ordConnected_geodesicInterval.out h0I hrI)).of_le (by norm_num)
  have hγs : ContMDiffOn 𝓘(ℝ) (𝓡∂ (n + 1)) 1 γ (Icc 0 r) :=
    (contMDiffOn_subtypeVal_comp_scalarRegularSublevel_iff hreg hn ENat.LEInfty.out hf
      (by simp)).1 (hsmooth.congr hγ)
  have hγ0 : (γ 0 : N) = i x := by simpa using hγ (left_mem_Icc.2 hr0)
  have hγr : γ r = y := Subtype.ext <| (hγ (right_mem_Icc.2 hr0)).trans <| by
    rw [← hpy, riemannianExpAlong_def]
  have hq : γ 0 ∈ (𝓡∂ (n + 1)).boundary {x | f x ≤ a} := by
    rw [boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hf, mem_ofPred_eq, hγ0]
    exact hi.subset (mem_range_self x)
  refine (iInf_le _ ⟨γ 0, hq⟩).trans ?_
  rw [riemannianEDist_comm]
  refine (riemannianEDist_le_pathELength hγs rfl hγr hr0).trans_eq ?_
  rw [← pathELength_subtypeVal_comp_scalarRegularSublevel hf hreg hn hγs, pathELength_congr hγ,
    pathELength_riemannianExp_smul_of_mem_geodesicInterval h0I hrI, ← ofReal_norm, h.norm_eq_one,
    ENNReal.ofReal_one, one_mul, sub_zero]

/-- **The signed distance is the distance to the boundary of the domain.** Let `D = {f ≤ a}` be a
regular domain and `c` a normal tube of `f⁻¹(a)` for a normal pointing into `D`. At a point `y` of
`D` in the tube where `|r y|` is the distance of `N` to `f⁻¹(a)`
(`TauCeti.Manifold.IsNormalTube.exists_isOpen_ofReal_abs_coordinate_eq`), the signed distance
`r y` is the distance from `y` to `∂D` of the Riemannian manifold `D`. -/
theorem ofReal_coordinate_eq_iInf_riemannianEDist_boundary (h : IsNormalTube i ν ε c)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) (y : {y | f y ≤ a})
    (hy : (y : N) ∈ c.target)
    (hdist : ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| =
      ⨅ x, riemannianEDist J (y : N) (i x)) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ENNReal.ofReal (coordinate c.toOpenPartialHomeomorph y) =
      ⨅ q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a}, riemannianEDist (𝓡∂ (n + 1)) y q := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  refine le_antisymm (le_iInf fun q ↦ ?_)
    (h.iInf_riemannianEDist_boundary_le hf hreg hn hi hν y hy)
  have hq : f q.val = a :=
    (boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hf).subset q.property
  obtain ⟨x, hx⟩ := hi.superset hq
  calc ENNReal.ofReal (coordinate c.toOpenPartialHomeomorph y) ≤
          ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| :=
        ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ riemannianEDist J (y : N) (i x) := hdist.trans_le (iInf_le _ x)
    _ ≤ riemannianEDist (𝓡∂ (n + 1)) y q := by
      rw [hx]
      exact riemannianEDist_le_scalarRegularSublevel hf hreg hn y q

variable [BoundarylessManifold I M]

/-- **The signed distance is a boundary defining function.** Let `D = {f ≤ a}` be a regular domain
and `c` a normal tube of `f⁻¹(a)` for a normal pointing into `D`. The restriction to `D` of the
signed distance is a boundary defining function on the part of `D` in the tube, which contains
`∂D`. -/
theorem isBoundaryDefiningFunctionOn_coordinate (h : IsNormalTube i ν ε c)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    IsBoundaryDefiningFunctionOn n
      (coordinate c.toOpenPartialHomeomorph ∘ (Subtype.val : {x | f x ≤ a} → N))
      (Subtype.val ⁻¹' c.target) := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  have hj := contMDiff_subtypeVal_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  have hfd : MDifferentiable J 𝓘(ℝ) f := hf.mdifferentiable (by simp)
  refine ⟨c.open_target.preimage continuous_subtypeVal,
    (contMDiffOn_coordinate (c := c)).comp hj.contMDiffOn (mapsTo_preimage _ _),
    fun x hxc hx ↦ ?_, fun x hxc hx ↦ ?_, fun x hxc _ h0 ↦ ?_⟩
  · rw [interior_scalarRegularSublevel hreg hn ENat.LEInfty.out hf] at hx
    exact (h.coordinate_pos_iff hfd hi hν hxc).2 hx
  · rw [boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hf] at hx
    exact (h.coordinate_eq_zero_iff hxc).2 (hi.superset hx)
  · -- The differential of the inclusion is onto, so `dr` would vanish at `x`, but `|grad r| = 1`.
    have h1 := h.norm_mgradient_coordinate hxc
    rw [mgradient_eq_zero_iff.2, norm_zero] at h1
    · exact zero_ne_one h1
    · ext w
      obtain ⟨v, rfl⟩ := (isInvertible_mfderiv_subtypeVal_scalarRegularSublevel
        (hf.of_le ENat.LEInfty.out) hreg hn x).surjective w
      rw [← mvfderiv_comp_apply x
        ((contMDiffAt_coordinate (c := c) hxc).mdifferentiableAt (by simp))
        (hj.mdifferentiableAt (by simp)), h0]
      rfl

/-- The gradient on the regular domain `D = {f ≤ a}` of the signed distance of its boundary is, at
the points of `∂D`, the inward unit normal of `D`. -/
theorem mgradient_coordinate_comp_subtypeVal_boundary (h : IsNormalTube i ν ε c)
    (hi : range i = f ⁻¹' {a}) (hν : ∀ x, mvfderiv J f (i x) (ν x) < 0) :
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ∀ q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a},
      mgradient (𝓡∂ (n + 1))
          (coordinate c.toOpenPartialHomeomorph ∘ (Subtype.val : {x | f x ≤ a} → N)) q =
        inwardUnitNormal q := by
  let := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
  have := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
  let : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
    ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
  have : IsManifold (𝓡∂ (n + 1)) 1 {x | f x ≤ a} := .of_le (n := ∞) (by simp)
  intro q
  have hq : f q.val = a :=
    (boundary_scalarRegularSublevel hreg hn ENat.LEInfty.out hf).subset q.property
  have hqc : (q.val : N) ∈ c.target := by
    obtain ⟨x, hx⟩ := hi.superset hq
    exact hx ▸ h.mem_target x
  have hgrad := mfderiv_mgradient_comp_subtypeVal_scalarRegularSublevel hf hreg hn q.val
    ((contMDiffAt_coordinate (c := c) hqc).mdifferentiableAt (by simp))
  have hnorm := (isLocalRiemannianIsometry_subtypeVal_scalarRegularSublevel hf hreg hn).norm_mfderiv
    q.val (mgradient (𝓡∂ (n + 1)) (coordinate c.toOpenPartialHomeomorph ∘ Subtype.val) q.val)
  rw [hgrad, h.norm_mgradient_coordinate hqc] at hnorm
  rw [(h.isBoundaryDefiningFunctionOn_coordinate hf hreg hn hi
    hν).mgradient_eq_norm_smul_inwardUnitNormal hqc, ← norm_mgradient_eq_norm_mvfderiv, ← hnorm,
    one_smul]

end IsNormalTube

omit [J.Boundaryless] [T2Space N]
  [IsContMDiffRiemannianBundle J ∞ V (fun y : N ↦ TangentSpace J y)] in
/-- The unit normal `-grad f / |grad f|` of the regular level set `f⁻¹(a)` points into the sublevel:
`f` decreases along it. -/
theorem mvfderiv_neg_normalize_mgradient_neg (hreg : IsRegularValue J 𝓘(ℝ) f a)
    (q : {y : N // f y = a}) :
    mvfderiv J f (q : N) (-NormedSpace.normalize (mgradient J f q)) < 0 := by
  have : IsManifold J 1 N := .of_le (n := ∞) (by simp)
  rw [map_neg, mvfderiv_normalize_mgradient, neg_lt_zero, norm_pos_iff]
  exact (hreg.isRegularPoint q.property).mgradient_ne_zero

/-- **The distance to the boundary of a regular domain.** Let `D = {f ≤ a}` be a regular domain of a
boundaryless second countable Riemannian manifold `N`, with nonempty boundary. The level set
`f⁻¹(a)` has a normal tube of smooth radius for its unit normal `-grad f / |grad f|` pointing into
`D`, inside any prescribed open neighbourhood `O` of `f⁻¹(a)`, and an open neighbourhood `W'` inside
the tube, such that for `y ∈ W'` the signed distance `r` satisfies `|r y| = d_N(y, f⁻¹(a))` and, if
`y ∈ D`, also `r y = d_D(y, ∂D)`. -/
theorem exists_isNormalTube_coordinate_eq_boundary [SecondCountableTopology N]
    [Nonempty {y : N // f y = a}] {n : ℕ} (hf : ContMDiff J 𝓘(ℝ) ∞ f)
    (hreg : IsRegularValue J 𝓘(ℝ) f a) (hn : finrank ℝ V = n + 1) {O : Set N} (hO : IsOpen O)
    (hfO : f ⁻¹' {a} ⊆ O) :
    letI := regularLevelChartedSpace (n := n) (fun x _ ↦ (hf x).of_le (by simp)) hreg (by simp [hn])
    letI := scalarRegularSublevelChartedSpace (hf.of_le ENat.LEInfty.out) hreg hn
    haveI := isManifold_scalarRegularSublevel hreg hn ENat.LEInfty.out hf
    letI : RiemannianBundle (fun x : {x | f x ≤ a} ↦ TangentSpace (𝓡∂ (n + 1)) x) :=
      ⟨(scalarRegularSublevelMetric hf hreg hn).toRiemannianMetric⟩
    ∃ (ε : C^∞⟮𝓘(ℝ, Fin n → ℝ), {y : N // f y = a}; 𝓘(ℝ), ℝ⟯)
      (c : PartialDiffeomorph (𝓘(ℝ, Fin n → ℝ).prod 𝓘(ℝ, ℝ)) J ({y : N // f y = a} × ℝ) N ∞)
      (W' : Set N),
      IsNormalTube (Subtype.val : {y : N // f y = a} → N)
        (fun q ↦ -NormedSpace.normalize (mgradient J f q)) ε c ∧
      IsOpen W' ∧ f ⁻¹' {a} ⊆ W' ∧ W' ⊆ c.target ∧ c.target ⊆ O ∧
      (∀ y ∈ W', ENNReal.ofReal |coordinate c.toOpenPartialHomeomorph y| =
        ⨅ q : {y : N // f y = a}, riemannianEDist J y q) ∧
      ∀ y : {y | f y ≤ a}, (y : N) ∈ W' → ENNReal.ofReal (coordinate c.toOpenPartialHomeomorph y) =
        ⨅ q : (𝓡∂ (n + 1)).boundary {x | f x ≤ a}, riemannianEDist (𝓡∂ (n + 1)) y q := by
  let := regularLevelChartedSpace (n := n) (fun x _ ↦ (hf x).of_le (by simp)) hreg (by simp [hn])
  have : LocallyCompactSpace G := J.locallyCompactSpace
  have : LocallyCompactSpace N := ChartedSpace.locallyCompactSpace G N
  obtain ⟨ε, c, h, hcO⟩ := exists_isNormalTube_neg_normalize_mgradient hf hreg (n := n)
    (by simp [hn]) hO hfO
  obtain ⟨W', hW', hrange, hW'c, hdist⟩ := h.exists_isOpen_ofReal_abs_coordinate_eq
  have hi : range (Subtype.val : {y : N // f y = a} → N) = f ⁻¹' {a} := by ext; simp
  exact ⟨ε, c, W', h, hW', hi ▸ hrange, hW'c, hcO, hdist, fun y hy ↦
    h.ofReal_coordinate_eq_iInf_riemannianEDist_boundary hf hreg hn hi
      (mvfderiv_neg_normalize_mgradient_neg hreg) y (hW'c hy) (hdist y hy)⟩

end TauCeti.Manifold

end

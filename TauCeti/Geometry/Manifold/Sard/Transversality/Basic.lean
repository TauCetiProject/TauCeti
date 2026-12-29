/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.FiberProduct.Submersion
public import TauCeti.Geometry.Manifold.Sard.Basic
import Mathlib.Topology.Category.TopCat.Limits.Pullbacks
import TauCeti.Geometry.Manifold.ChartedSpace
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Composition
import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.MFDeriv.Prod
import TauCeti.LinearAlgebra.Dimension.LinearMap
import TauCeti.LinearAlgebra.Submodule.FiberProduct

/-!
# Parametric transversality

Let `M`, `S`, `N` and `Z` be manifolds without boundary, let `F : M × S → N` be a smooth family
of maps `F (·, s) : M → N` parametrized by `S`, and let `g : Z → N` be a smooth map that is a
topological embedding. If `F` is transverse to `g`, then for all parameters `s` outside a null set
of `S` (`TauCeti.IsNullSet`), the slice `F (·, s)` is transverse to `g`; in particular such
parameters are dense. This is the parametric transversality theorem, in the boundaryless case.
Transversality of maps `f : X → N` and `g : Z → N` is written, as for the transverse fibre
products of `TauCeti.transverseFiberProductChartedSpace`, as the equation
`range (df) ⊔ range (dg) = ⊤` at every pair of points with `f x = g z`.

The bad parameters are critical values of the projection to `S` of the transverse fibre product
`{((x, s), z) // F (x, s) = g z}`: at a point of the fibre product, the slice `F (·, s)` is
transverse to `g` exactly when the point is a regular point of this projection
(`TauCeti.isRegularPoint_snd_fst_transverseFiberProduct_iff`). Sard's theorem for the projection,
whose source has dimension `dim M + dim S + dim Z - dim N`, then shows that the bad parameters are
null. No relation between this dimension and `dim S` is needed, so the unequal-dimensional Sard
theorem `ContMDiff.isNullSet_image_criticalPoints` is used, with regularity `k > dim M + dim Z -
dim N`, `k ≥ 1`.

Since `g` is an embedding, the fibre product is a subspace of `M × S`. The source `M` is assumed
Lindelöf, and no countability assumption is put on `S` or `Z`: nullity in `S` is local, and over
a chart domain of `S` the fibre product is second countable. An injective immersion `g` does not
suffice: for the discrete line `Z = ℝ_δ` with the identity map to `N = ℝ`, the point `M` and
`F (x, s) = s`, the family `F` is a submersion, but no slice is transverse to `g`. Neither can the
Lindelöf hypothesis on `M` be dropped: for the discrete line `M = ℝ_δ`, `S = N = ℝ`, the point `Z`
mapping to `0` and `F (m, s) = s - m`, every parameter is bad.

All four manifolds `M`, `S`, `N` and `Z` are assumed boundaryless. Lee's version of the theorem
also allows `M` to have boundary; that case, and sources modelled on the quadrant, are deduced from
this one stratum by stratum in `TauCeti.Geometry.Manifold.Sard.Transversality.Strata`.

For maps between normed spaces, the corresponding statement is
`TauCeti.addHaar_setOf_not_isRegularIncidenceParameter_eq_zero`.

**Transversality to an arbitrary map.** When `M` and `Z` are second countable, the embedding
hypothesis on `g` can be dropped
(`ContMDiff.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology`). The pair
`(F (x, s), g z)` is a family of maps `M × Z → N × N`, transverse to the diagonal of `N × N`,
which is an embedding, wherever `F` is transverse to `g`, and its slices are transverse to the
diagonal exactly where the slices of `F` are transverse to `g`. Two consequences: when
`dim M + dim Z < dim N`, generic slices miss `g` altogether
(`ContMDiff.isNullSet_setOf_exists_eq_of_finrank_add_lt`), and in general the incidence set
`{(x, z) | F (x, s) = g z}` of a generic slice is an embedded manifold of dimension
`dim M + dim Z - dim N` (`ContMDiff.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding`).

## Main results

* `TauCeti.isRegularPoint_snd_fst_transverseFiberProduct_iff`: a point of the fibre product is a
  regular point of its projection to `S` exactly when the slice through it is transverse.
* `ContMDiff.isNullSet_setOf_exists_not_transverse`: the parameters whose slice is not transverse
  to `g` form a null set.
* `ContMDiff.dense_setOf_forall_transverse`: the parameters whose slice is transverse to `g` are
  dense.
* `ContMDiff.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology`: the same null set
  against any map `g`, for second countable `M` and `Z`.
* `ContMDiff.exists_mem_forall_sup_range_mfderiv_eq_top`: if the derivative of `F` in the
  parameter is onto over a product of open sets `U × Ω`, some slice with parameter in `Ω` is
  transverse to `g` at the points of `U`.
* `ContMDiff.isNullSet_setOf_exists_eq_of_finrank_add_lt`: generic slices miss a map whose
  dimension is too small.
* `ContMDiff.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding`: generic incidence sets are
  embedded manifolds of the expected dimension.

## References

* J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Graduate Texts in Mathematics 218,
  Springer, 2013, Theorem 6.35 (the parametric transversality theorem).
-/

public section

open Function Module Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {EM HM M ES HS S EN HN N EZ HZ Z : Type*}
  [NormedAddCommGroup EM] [NormedSpace ℝ EM] [TopologicalSpace HM]
  [NormedAddCommGroup ES] [NormedSpace ℝ ES] [TopologicalSpace HS]
  [NormedAddCommGroup EN] [NormedSpace ℝ EN] [TopologicalSpace HN]
  [NormedAddCommGroup EZ] [NormedSpace ℝ EZ] [TopologicalSpace HZ]
  {IM : ModelWithCorners ℝ EM HM} {IS : ModelWithCorners ℝ ES HS}
  {IN : ModelWithCorners ℝ EN HN} {IZ : ModelWithCorners ℝ EZ HZ}
  [TopologicalSpace M] [ChartedSpace HM M] [TopologicalSpace S] [ChartedSpace HS S]
  [TopologicalSpace N] [ChartedSpace HN N] [TopologicalSpace Z] [ChartedSpace HZ Z]
  [IM.Boundaryless] [IS.Boundaryless] [IN.Boundaryless] [IZ.Boundaryless]
  [FiniteDimensional ℝ EM] [FiniteDimensional ℝ ES] [FiniteDimensional ℝ EN]
  [FiniteDimensional ℝ EZ]
  {n : ℕ∞ω} [IsManifold IM n M] [IsManifold IS n S] [IsManifold IN n N] [IsManifold IZ n Z]
  {F : M × S → N} {g : Z → N}

/-- **Slices of a transverse family.** Let `F : M × S → N` be transverse to `g : Z → N`. A point
`((x, s), z)` of their transverse fibre product is a regular point of the projection to `S`
exactly when the slice `F (·, s)` is transverse to `g` at `(x, z)`. -/
theorem isRegularPoint_snd_fst_transverseFiberProduct_iff (hn : 1 ≤ n)
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (htrans : ∀ p : (M × S) × Z, F p.1 = g p.2 →
      (mfderiv (IM.prod IS) IN F p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤)
    (p : {p : (M × S) × Z // F p.1 = g p.2}) :
    letI := transverseFiberProductChartedSpace hn hF hg htrans
    IsRegularPoint 𝓘(ℝ, Fin (finrank ℝ (EM × ES) + finrank ℝ EZ - finrank ℝ EN) → ℝ) IS
        (fun q : {p : (M × S) × Z // F p.1 = g p.2} ↦ q.val.1.2) p ↔
      (mfderiv IM IN (fun x ↦ F (x, p.val.1.2)) p.val.1.1).range ⊔
        (((tangentSpaceCast IN (g p.val.2) (F (p.val.1.1, p.val.1.2))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.val.2)).range = ⊤ := by
  let := transverseFiberProductChartedSpace hn hF hg htrans
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  obtain ⟨⟨⟨x, s⟩, z⟩, hp⟩ := p
  -- The projection to `S` is the second component of the projection to `M × S`.
  have hd : mfderiv 𝓘(ℝ, Fin (finrank ℝ (EM × ES) + finrank ℝ EZ - finrank ℝ EN) → ℝ) IS
      (fun q : {p : (M × S) × Z // F p.1 = g p.2} ↦ q.val.1.2) ⟨((x, s), z), hp⟩ =
      (ContinuousLinearMap.snd ℝ (TangentSpace IM x) (TangentSpace IS s)).comp
        (mfderiv 𝓘(ℝ, Fin (finrank ℝ (EM × ES) + finrank ℝ EZ - finrank ℝ EN) → ℝ) (IM.prod IS)
          (fun q : {p : (M × S) × Z // F p.1 = g p.2} ↦ q.val.1) ⟨((x, s), z), hp⟩) := by
    have hfst := ((isSmoothEmbedding_coe_transverseFiberProduct hn hF hg htrans).contMDiff.fst
      ⟨((x, s), z), hp⟩).mdifferentiableAt hn0
    have h := mfderiv_comp (⟨((x, s), z), hp⟩ : {p : (M × S) × Z // F p.1 = g p.2})
      mdifferentiableAt_snd hfst
    simp only [Function.comp_def, mfderiv_snd] at h
    exact h
  -- The differential of the slice is the differential of `F` on the first factor.
  have hslice : mfderiv IM IN (fun x' ↦ F (x', s)) x = (mfderiv (IM.prod IS) IN F (x, s)).comp
      (ContinuousLinearMap.inl ℝ (TangentSpace IM x) (TangentSpace IS s)) := by
    have h := mfderiv_comp x ((hF (x, s)).mdifferentiableAt hn0)
      (mdifferentiableAt_id.prodMk (mdifferentiableAt_const (c := s)))
    simp only [Function.comp_def, id_eq, mfderiv_prod_left] at h
    exact h
  have hrange := range_mfderiv_fst_transverseFiberProduct hn hF hg htrans ⟨((x, s), z), hp⟩
  -- Both conditions are transversality conditions of the iterated linear fibre product of
  -- `dg`, `dF`, the second projection `T M × T S → T S` and `0`, in its two groupings.
  -- `A` is `dF` with its source written as a product, so that it composes with `snd`.
  let A : TangentSpace IM x × TangentSpace IS s →L[ℝ] TangentSpace IN (F (x, s)) :=
    mfderiv (IM.prod IS) IN F (x, s)
  have key := LinearMap.map_comap_range_sup_range_eq_top_iff (R := ℝ)
    (a := (((tangentSpaceCast IN (g z) (F (x, s))).toContinuousLinearMap).comp
      (mfderiv IZ IN g z) : TangentSpace IZ z →ₗ[ℝ] TangentSpace IN (F (x, s))))
    (b := (A : TangentSpace IM x × TangentSpace IS s →ₗ[ℝ] TangentSpace IN (F (x, s))))
    (c := LinearMap.snd ℝ (TangentSpace IM x) (TangentSpace IS s))
    (d := (0 : TangentSpace IS s →ₗ[ℝ] TangentSpace IS s))
    (by rw [sup_comm]; exact htrans ((x, s), z) hp) (by rw [Submodule.range_snd, top_sup_eq])
  rw [LinearMap.range_zero, sup_bot_eq, Submodule.comap_bot, LinearMap.ker_snd,
    ← LinearMap.range_inl, ← LinearMap.range_comp, sup_comm] at key
  dsimp only at hrange ⊢
  rw [isRegularPoint_iff, hd, hslice]
  refine Iff.trans ?_ key
  -- The tangent image of the projection to `M × S` is `dF⁻¹(range dg)`.
  rw [← ContinuousLinearMap.coe_coe, ← LinearMap.range_eq_top]
  exact Eq.congr_left ((LinearMap.range_comp _ _).trans (congrArg _ hrange))

/-- **The parametric transversality theorem.** Let `M`, `S`, `N` and `Z` be manifolds without
boundary, and let `F : M × S → N` be a `C^n` family of maps, transverse to a `C^n` map
`g : Z → N` that is a topological embedding, where `M` is Lindelöf and
`n > dim M + dim Z - dim N`, `n ≥ 1`. Then the parameters `s` for which the slice `F (·, s)`
is not transverse to `g` form a null set of `S`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse [LindelofSpace M]
    [MeasurableSpace ES] [BorelSpace ES]
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g) (hgi : IsEmbedding g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ p : (M × S) × Z, F p.1 = g p.2 →
      (mfderiv (IM.prod IS) IN F p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    IsNullSet IS {s | ∃ p : M × Z, F (p.1, s) = g p.2 ∧
      (mfderiv IM IN (fun x ↦ F (x, s)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range ≠ ⊤} := by
  have hn : 1 ≤ n := le_trans (by exact_mod_cast Nat.le_add_left 1 _) hk
  let := transverseFiberProductChartedSpace hn hF hg htrans
  have := isManifold_transverseFiberProduct hn hF hg htrans
  have hemb := isSmoothEmbedding_coe_transverseFiberProduct hn hF hg htrans
  have := IM.secondCountableTopology
  have := IS.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelof HM M
  -- Since `g` is an embedding, the fibre product is a subspace of `M × S`.
  have hP : IsEmbedding fun p : {p : (M × S) × Z // F p.1 = g p.2} ↦ p.val.1 :=
    IsEmbedding.subtypeVal.comp (TopCat.pullbackHomeoPreimage F hF.continuous g hgi).isEmbedding
  rw [isNullSet_iff_forall_exists_nhds]
  rintro s₀ -
  refine ⟨(chartAt HS s₀).source, chart_source_mem_nhds HS s₀, ?_⟩
  -- Over the chart domain `U` at `s₀`, the fibre product is second countable.
  have : SecondCountableTopology (chartAt HS s₀).source :=
    (chartAt HS s₀).secondCountableTopology_source
  let V : Opens {p : (M × S) × Z // F p.1 = g p.2} :=
    ⟨{p | p.val.1.2 ∈ (chartAt HS s₀).source}, (chartAt HS s₀).open_source.preimage
      (continuous_snd.comp hP.continuous)⟩
  have : SecondCountableTopology V := by
    have hV : IsEmbedding fun q : V ↦ ((q.val.val.1.1, ⟨q.val.val.1.2, q.property⟩) :
        M × (chartAt HS s₀).source) :=
      IsEmbedding.of_comp (by fun_prop) (continuous_id.prodMap continuous_subtypeVal)
        (hP.comp IsEmbedding.subtypeVal)
    exact hV.secondCountableTopology
  -- Sard's theorem for the projection of this open piece of the fibre product to `S`.
  have hπ : ContMDiff _ IS n fun q : V ↦ q.val.val.1.2 :=
    hemb.contMDiff.fst.snd.comp contMDiff_subtypeVal
  have hdim : ((finrank ℝ (Fin (finrank ℝ (EM × ES) + finrank ℝ EZ - finrank ℝ EN) → ℝ) -
      finrank ℝ ES + 1 : ℕ) : ℕ∞ω) ≤ n := by
    refine le_trans (le_of_eq ?_) hk
    simp only [finrank_fin_fun, finrank_prod]
    congr 1
    omega
  have hnull := hπ.isNullSet_image_criticalPoints hdim
  refine hnull.mono ?_
  rintro s ⟨⟨⟨x, z⟩, hxz, hnt⟩, hsU⟩
  refine ⟨⟨⟨((x, s), z), hxz⟩, hsU⟩, fun hreg ↦ hnt ?_, rfl⟩
  have hn0 : n ≠ 0 := ne_of_gt (zero_lt_one.trans_le hn)
  have hreg' := IsRegularPoint.of_comp (g := Subtype.val)
    (f := fun q : {p : (M × S) × Z // F p.1 = g p.2} ↦ q.val.1.2) hreg
    ((hemb.contMDiff.fst.snd _).mdifferentiableAt hn0)
    ((contMDiff_subtypeVal _).mdifferentiableAt hn0)
  exact (isRegularPoint_snd_fst_transverseFiberProduct_iff hn hF hg htrans
    ⟨((x, s), z), hxz⟩).1 hreg'

/-- **Generic slices are transverse.** Let `M`, `S`, `N` and `Z` be manifolds without boundary,
and let `F : M × S → N` be a `C^n` family of maps, transverse to a `C^n` map `g : Z → N` that
is a topological embedding, where `M` is Lindelöf and `n > dim M + dim Z - dim N`, `n ≥ 1`.
Then the parameters `s` for which the slice `F (·, s)` is transverse to `g` are dense in `S`. -/
theorem _root_.ContMDiff.dense_setOf_forall_transverse [LindelofSpace M]
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g) (hgi : IsEmbedding g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ p : (M × S) × Z, F p.1 = g p.2 →
      (mfderiv (IM.prod IS) IN F p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    Dense {s | ∀ p : M × Z, F (p.1, s) = g p.2 →
      (mfderiv IM IN (fun x ↦ F (x, s)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤} := by
  borelize ES
  convert (hF.isNullSet_setOf_exists_not_transverse hg hgi hk htrans).dense_compl using 1
  ext s
  simp only [mem_ofPred_eq, mem_compl_iff, not_exists, not_and, not_not]

omit [IM.Boundaryless] [IS.Boundaryless] [IZ.Boundaryless] [FiniteDimensional ℝ EM]
  [FiniteDimensional ℝ ES] [FiniteDimensional ℝ EZ] [IsManifold IM n M] [IsManifold IS n S]
  [IsManifold IN n N] [IsManifold IZ n Z] [IN.Boundaryless] [FiniteDimensional ℝ EN] in
/-- If `F` is transverse to `g` at `((x, s), z)`, the family `(F (x, s), g z)` of maps
`M × Z → N × N` is transverse to the diagonal at `((x, z), s)`: writing `a - b = dF w + dg u`,
the vector `(a, b)` is `(dF w, dg u) + (c, c)` with `c = b - dg u`. The point `y` of the diagonal
enters only through the identification of tangent spaces. -/
private theorem sup_range_mfderiv_prodMk_eq_top (hn0 : n ≠ 0)
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g) {x : M} {z : Z} {s : S}
    (y : N) (htrans : (mfderiv (IM.prod IS) IN F (x, s)).range ⊔
      (((tangentSpaceCast IN (g z) (F (x, s))).toContinuousLinearMap).comp
        (mfderiv IZ IN g z)).range = ⊤) :
    (mfderiv ((IM.prod IZ).prod IS) (IN.prod IN)
        (fun q : (M × Z) × S ↦ (F (q.1.1, q.2), g q.1.2)) ((x, z), s)).range ⊔
      (((tangentSpaceCast (IN.prod IN) (y, y) (F (x, s), g z)).toContinuousLinearMap).comp
        (mfderiv IN (IN.prod IN) (fun y : N ↦ (y, y)) y)).range = ⊤ := by
  -- The two components of the family have differentials `((u₁, u₂), w) ↦ dF (u₁, w)` and
  -- `((u₁, u₂), w) ↦ dg u₂`.
  have hF' : HasMFDerivAt ((IM.prod IZ).prod IS) IN (fun q : (M × Z) × S ↦ F (q.1.1, q.2))
      ((x, z), s) ((mfderiv (IM.prod IS) IN F (x, s)).comp
        (((ContinuousLinearMap.fst ℝ (TangentSpace IM x) (TangentSpace IZ z)).comp
          (ContinuousLinearMap.fst ℝ (TangentSpace IM x × TangentSpace IZ z)
            (TangentSpace IS s))).prod
          (ContinuousLinearMap.snd ℝ (TangentSpace IM x × TangentSpace IZ z)
            (TangentSpace IS s)))) :=
    ((hF (x, s)).mdifferentiableAt hn0).hasMFDerivAt.comp ((x, z), s)
      (((hasMFDerivAt_fst (x, z)).comp ((x, z), s) (hasMFDerivAt_fst ((x, z), s))).prodMk
        (hasMFDerivAt_snd ((x, z), s)))
  have hg' : HasMFDerivAt ((IM.prod IZ).prod IS) IN (fun q : (M × Z) × S ↦ g q.1.2) ((x, z), s)
      ((mfderiv IZ IN g z).comp
        ((ContinuousLinearMap.snd ℝ (TangentSpace IM x) (TangentSpace IZ z)).comp
          (ContinuousLinearMap.fst ℝ (TangentSpace IM x × TangentSpace IZ z)
            (TangentSpace IS s)))) :=
    ((hg z).mdifferentiableAt hn0).hasMFDerivAt.comp ((x, z), s)
      ((hasMFDerivAt_snd (x, z)).comp ((x, z), s) (hasMFDerivAt_fst ((x, z), s)))
  refine eq_top_iff.2 fun (v : TangentSpace IN (F (x, s)) × TangentSpace IN (g z)) _ ↦ ?_
  obtain ⟨_, ⟨w, rfl⟩, _, ⟨u, rfl⟩, hw⟩ := Submodule.mem_sup.1
    (Submodule.eq_top_iff'.1 htrans (v.1 - tangentSpaceCast IN (g z) (F (x, s)) v.2))
  have e : mfderiv ((IM.prod IZ).prod IS) (IN.prod IN)
      (fun q : (M × Z) × S ↦ (F (q.1.1, q.2), g q.1.2)) ((x, z), s) ((w.1, -u), w.2) =
        (mfderiv (IM.prod IS) IN F (x, s) w, mfderiv IZ IN g z (-u)) := by
    refine (hF'.mdifferentiableAt.mfderiv_prodMk_apply hg'.mdifferentiableAt _).trans ?_
    rw [hF'.mfderiv, hg'.mfderiv]
    -- As in `TauCeti.mfderiv_fst_apply`, the tangent space of a product is the product of the
    -- tangent spaces only by definition, so the projections and their pairing evaluate on the
    -- tangent vector `((w.1, -u), w.2)` by definition.
    rfl
  refine Submodule.mem_sup.2 ⟨_, ⟨((w.1, -u), w.2), rfl⟩, _,
    ⟨tangentSpaceCast IN (g z) y (v.2 + mfderiv IZ IN g z u), rfl⟩, ?_⟩
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at hw ⊢
  rw [mfderiv_diag_apply, e]
  -- Mathlib defines `tangentSpaceCast` with `toFun v := v`, so the casts between the tangent
  -- spaces over `(y, y)` and `(F (x, s), g z)` are the identity by definition.
  refine Prod.ext ?_ ?_
  · change mfderiv (IM.prod IS) IN F (x, s) w +
        tangentSpaceCast IN (g z) (F (x, s)) (v.2 + mfderiv IZ IN g z u) = v.1
    rw [map_add, add_left_comm, add_comm, hw, sub_add_cancel]
  · change mfderiv IZ IN g z (-u) + (v.2 + mfderiv IZ IN g z u) = v.2
    rw [map_neg, add_comm v.2, neg_add_cancel_left]

omit [IM.Boundaryless] [IS.Boundaryless] [IZ.Boundaryless] [FiniteDimensional ℝ EM]
  [FiniteDimensional ℝ ES] [FiniteDimensional ℝ EZ] [IsManifold IM n M] [IsManifold IS n S]
  [IsManifold IN n N] [IsManifold IZ n Z] [IN.Boundaryless] [FiniteDimensional ℝ EN] in
/-- If the slice `(x, z) ↦ (F (x, s), g z)` is transverse to the diagonal of `N × N` at a point
`(x, z)` with `F (x, s) = g z`, then the slice `F (·, s)` is transverse to `g` there: a vector `a`
is `dF u₁ + dg (-u₂)` when `(a, 0) = (dF u₁, dg u₂) + (c, c)`. -/
private theorem sup_range_mfderiv_eq_top_of_sup_range_mfderiv_prodMk_eq_top (hn0 : n ≠ 0)
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g) {x : M} {z : Z} {s : S}
    (hsl : (mfderiv (IM.prod IZ) (IN.prod IN) (fun q : M × Z ↦ (F (q.1, s), g q.2)) (x, z)).range ⊔
      (((tangentSpaceCast (IN.prod IN) (F (x, s), F (x, s)) (F (x, s), g z)).toContinuousLinearMap
        ).comp (mfderiv IN (IN.prod IN) (fun y : N ↦ (y, y)) (F (x, s)))).range = ⊤) :
    (mfderiv IM IN (fun x ↦ F (x, s)) x).range ⊔
      (((tangentSpaceCast IN (g z) (F (x, s))).toContinuousLinearMap).comp
        (mfderiv IZ IN g z)).range = ⊤ := by
  have hFx : MDifferentiableAt IM IN (fun x ↦ F (x, s)) x :=
    ((hF.comp (contMDiff_id.prodMk contMDiff_const)) x).mdifferentiableAt hn0
  have hgz : MDifferentiableAt IZ IN g z := (hg z).mdifferentiableAt hn0
  -- The slice has differential `(u₁, u₂) ↦ (dF u₁, dg u₂)`.
  have hslice (u : TangentSpace (IM.prod IZ) (x, z)) :
      mfderiv (IM.prod IZ) (IN.prod IN) (fun q : M × Z ↦ (F (q.1, s), g q.2)) (x, z) u =
        (mfderiv IM IN (fun x ↦ F (x, s)) x u.1, mfderiv IZ IN g z u.2) := by
    refine ((hFx.comp (x, z) mdifferentiableAt_fst).mfderiv_prodMk_apply
      (hgz.comp (x, z) mdifferentiableAt_snd) u).trans ?_
    rw [mfderiv_comp_apply (x, z) hFx mdifferentiableAt_fst,
      mfderiv_comp_apply (x, z) hgz mdifferentiableAt_snd, mfderiv_fst_apply, mfderiv_snd_apply]
  refine eq_top_iff.2 fun a _ ↦ ?_
  obtain ⟨_, ⟨u, rfl⟩, _, ⟨c, rfl⟩, hsum⟩ :=
    Submodule.mem_sup.1 (Submodule.eq_top_iff'.1 hsl (a, 0))
  simp only [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply,
    ContinuousLinearEquiv.coe_coe] at hsum
  rw [hslice, mfderiv_diag_apply] at hsum
  -- The tangent space of `N × N` is the product of the tangent spaces of `N` by definition, so the
  -- components of `hsum` are sums in the factors; the cast over `N × N` is the identity there.
  have h₁ : mfderiv IM IN (fun x ↦ F (x, s)) x u.1 + c = a := (Prod.ext_iff.1 hsum).1
  have h₂ : tangentSpaceCast IN (g z) (F (x, s)) (mfderiv IZ IN g z u.2) + c = 0 :=
    (Prod.ext_iff.1 hsum).2
  refine Submodule.mem_sup.2 ⟨_, ⟨u.1, rfl⟩, _, ⟨-u.2, rfl⟩, ?_⟩
  rw [← h₁, eq_neg_of_add_eq_zero_right h₂]
  congr 1
  exact (map_neg _ u.2).trans (congrArg Neg.neg (ContinuousLinearMap.comp_apply _ _ u.2))

/-- **Parametric transversality to an arbitrary map.** Let `M`, `S`, `N` and `Z` be manifolds
without boundary, with `M` and `Z` second countable, let `F : M × S → N` be a `C^n` family of
maps and `g : Z → N` a `C^n` map, where `n > dim M + dim Z - dim N`, `n ≥ 1`. If `F` is
transverse to `g`, then the parameters `s` for which the slice `F (·, s)` is not transverse to `g`
form a null set of `S`.

Here `g` need not be an embedding, unlike in `ContMDiff.isNullSet_setOf_exists_not_transverse`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology
    [SecondCountableTopology M] [SecondCountableTopology Z] [MeasurableSpace ES] [BorelSpace ES]
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ p : (M × S) × Z, F p.1 = g p.2 →
      (mfderiv (IM.prod IS) IN F p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    IsNullSet IS {s | ∃ p : M × Z, F (p.1, s) = g p.2 ∧
      (mfderiv IM IN (fun x ↦ F (x, s)) p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F (p.1, s))).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range ≠ ⊤} := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hk (by norm_num)
  have hk' : ((finrank ℝ (EM × EZ) + finrank ℝ EN - finrank ℝ (EN × EN) + 1 : ℕ) : ℕ∞ω) ≤ n := by
    refine le_trans (le_of_eq ?_) hk
    simp only [finrank_prod]
    congr 2
    omega
  -- Apply the embedded theorem to the family `(F, g)` and the diagonal of `N × N`.
  refine (ContMDiff.isNullSet_setOf_exists_not_transverse
    ((hF.comp (contMDiff_fst.fst.prodMk contMDiff_snd)).prodMk (hg.comp contMDiff_fst.snd))
    (contMDiff_id.prodMk contMDiff_id) (isEmbedding_graph continuous_id) hk'
    fun p hp ↦ sup_range_mfderiv_prodMk_eq_top hn0 hF hg p.2
      (htrans ((p.1.1.1, p.1.2), p.1.1.2)
        ((Prod.mk.inj hp).1.trans (Prod.mk.inj hp).2.symm))).mono ?_
  rintro s ⟨⟨x, z⟩, hxz, hne⟩
  refine ⟨((x, z), F (x, s)), by simp [hxz], fun hsl ↦ hne ?_⟩
  dsimp only at hxz hsl ⊢
  exact sup_range_mfderiv_eq_top_of_sup_range_mfderiv_prodMk_eq_top hn0 hF hg hsl

/-- **Parametric transversality over open sets.** Let `F : M × S → N` be a `C^n` family of maps
and `g : Z → N` a `C^n` map, with `M` and `Z` second countable and `n > dim M + dim Z - dim N`. If
the derivative of `F` in the parameter is onto over `U × Ω`, for open sets `U` of `M` and `Ω` of
`S` with `Ω` nonempty, then some slice `F (·, s)` with `s ∈ Ω` is transverse to `g` at the points
of `U`. -/
theorem _root_.ContMDiff.exists_mem_forall_sup_range_mfderiv_eq_top
    [SecondCountableTopology M] [SecondCountableTopology Z]
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n) {U : Set M}
    (hU : IsOpen U) {Ω : Set S} (hΩ : IsOpen Ω) (hne : Ω.Nonempty)
    (hsurj : ∀ x ∈ U, ∀ s ∈ Ω, Surjective (mfderiv IS IN (fun s ↦ F (x, s)) s)) :
    ∃ s ∈ Ω, ∀ x ∈ U, ∀ z, F (x, s) = g z →
      LinearMap.range ((mfderiv IM IN (fun x ↦ F (x, s)) x).toLinearMap : EM →ₗ[ℝ] EN) ⊔
        LinearMap.range ((mfderiv IZ IN g z).toLinearMap : EZ →ₗ[ℝ] EN) = ⊤ := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact absurd hk (by norm_num)
  borelize ES
  -- Restrict the family to the open sets `U` and `Ω`, which are manifolds.
  let U' : Opens M := ⟨U, hU⟩
  let Ω' : Opens S := ⟨Ω, hΩ⟩
  have : Nonempty Ω' := hne.to_subtype
  let G : U' × Ω' → N := fun z ↦ F (z.1, z.2)
  have hG : ContMDiff (IM.prod IS) IN n G :=
    hF.comp (contMDiff_subtypeVal.prodMap contMDiff_subtypeVal)
  have hslice (z : U' × Ω') : Surjective (mfderiv IS IN (fun s ↦ G (z.1, s)) z.2) := by
    have h := mfderiv_comp (I' := IS) z.2 (g := fun s ↦ F ((z.1 : M), s)) (f := Subtype.val)
      (((hF.comp (contMDiff_const.prodMk contMDiff_id)) _).mdifferentiableAt hn0)
      ((contMDiff_subtypeVal (n := n) z.2).mdifferentiableAt hn0)
    refine (congrArg (fun L : ES →L[ℝ] EN ↦ Surjective L) h).mpr ?_
    exact (hsurj z.1 z.1.property z.2 z.2.property).comp
      (((isLocalDiffeomorph_subtype_val (n := n) z.2).mfderivToContinuousLinearEquiv
        hn0).surjective)
  -- The restricted family is transverse to `g`, so almost every slice is.
  have hnull := hG.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology hg hk
    fun z _ ↦ by
      refine top_unique (le_trans ?_ le_sup_left)
      intro v _
      obtain ⟨w, rfl⟩ := hslice z.1 v
      exact ⟨(0, w), ((hG z.1).mdifferentiableAt hn0).mfderiv_uncurry_apply_zero_mk
        (f := fun u s ↦ G (u, s)) w⟩
  obtain ⟨s, hs⟩ := hnull.dense_compl.nonempty
  refine ⟨s, s.property, fun x hx z hxz ↦ ?_⟩
  by_contra hne
  refine hs ⟨(⟨x, hx⟩, z), hxz, fun htop ↦ hne (top_unique (htop.ge.trans (sup_le_sup_right ?_ _)))⟩
  exact ((isLocalDiffeomorph_subtype_val (I := IM) (U := U') (n := n)
    ⟨x, hx⟩).range_mfderiv_comp (g := fun x ↦ F (x, s)) hn0).le

/-- **Generic slices miss a map of small dimension.** Let `F : M × S → N` be a `C^n` family of
maps, `n ≥ 1`, and `g : Z → N` a `C^n` map, with `M` and `Z` second countable and
`dim M + dim Z < dim N`. If `F` is transverse to `g`, then the parameters `s` for which the slice
`F (·, s)` meets `g` form a null set of `S`. -/
theorem _root_.ContMDiff.isNullSet_setOf_exists_eq_of_finrank_add_lt
    [SecondCountableTopology M] [SecondCountableTopology Z] [MeasurableSpace ES] [BorelSpace ES]
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g) (hn : 1 ≤ n)
    (hdim : finrank ℝ EM + finrank ℝ EZ < finrank ℝ EN)
    (htrans : ∀ p : (M × S) × Z, F p.1 = g p.2 →
      (mfderiv (IM.prod IS) IN F p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    IsNullSet IS {s | ∃ p : M × Z, F (p.1, s) = g p.2} := by
  have hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n := by
    rwa [Nat.sub_eq_zero_of_le hdim.le, zero_add, Nat.cast_one]
  refine (hF.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology hg hk htrans).mono ?_
  rintro s ⟨p, hp⟩
  refine ⟨p, hp, fun htop ↦ hdim.not_ge ?_⟩
  -- The two images span a space of dimension at most `dim M + dim Z`.
  exact LinearMap.finrank_le_add_of_range_sup_range_eq_top (M₀ := EM) (M₁ := EZ) (N := EN) htop

/-- **Generic incidence sets are manifolds of the expected dimension.** Let `F : M × S → N` be a
`C^n` family of maps and `g : Z → N` a `C^n` map, with `M` and `Z` second countable and
`n > dim M + dim Z - dim N`, `n ≥ 1`. If `F` is transverse to `g`, then for all parameters `s`
outside a null set of `S` the incidence set `{(x, z) | F (x, s) = g z}` is a `C^n` manifold of
dimension `dim M + dim Z - dim N`, embedded in `M × Z`: its atlas is the transverse fibre product
atlas of the slice `F (·, s)` and `g`
(`TauCeti.exists_isManifold_transverseFiberProduct_isSmoothEmbedding`). -/
theorem _root_.ContMDiff.isNullSet_setOf_not_exists_isManifold_isSmoothEmbedding
    [SecondCountableTopology M] [SecondCountableTopology Z] [MeasurableSpace ES] [BorelSpace ES]
    (hF : ContMDiff (IM.prod IS) IN n F) (hg : ContMDiff IZ IN n g)
    (hk : ((finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN + 1 : ℕ) : ℕ∞ω) ≤ n)
    (htrans : ∀ p : (M × S) × Z, F p.1 = g p.2 →
      (mfderiv (IM.prod IS) IN F p.1).range ⊔
        (((tangentSpaceCast IN (g p.2) (F p.1)).toContinuousLinearMap).comp
          (mfderiv IZ IN g p.2)).range = ⊤) :
    IsNullSet IS {s | ¬ ∃ cs : ChartedSpace (Fin (finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN) → ℝ)
        {p : M × Z // F (p.1, s) = g p.2},
      letI := cs
      IsManifold 𝓘(ℝ, Fin (finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN) → ℝ) n
        {p : M × Z // F (p.1, s) = g p.2} ∧
      Manifold.IsSmoothEmbedding 𝓘(ℝ, Fin (finrank ℝ EM + finrank ℝ EZ - finrank ℝ EN) → ℝ)
        (IM.prod IZ) n (Subtype.val : {p : M × Z // F (p.1, s) = g p.2} → M × Z)} := by
  have hn : 1 ≤ n := le_trans (by exact_mod_cast Nat.le_add_left 1 _) hk
  refine (hF.isNullSet_setOf_exists_not_transverse_of_secondCountableTopology hg hk
    htrans).mono fun s hs ↦ ?_
  by_contra hgood
  refine hs ?_
  obtain ⟨cs, hman, hemb, -⟩ := exists_isManifold_transverseFiberProduct_isSmoothEmbedding hn
    (hF.comp (contMDiff_id.prodMk contMDiff_const)) hg fun p hp ↦ by
      by_contra hne
      exact hgood ⟨p, hp, hne⟩
  exact ⟨cs, hman, hemb⟩

end TauCeti

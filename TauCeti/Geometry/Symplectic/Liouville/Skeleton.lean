/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.VectorBundle.Euler
public import TauCeti.Geometry.Symplectic.Liouville.Completion
import TauCeti.Dynamics.Flow.OmegaLimit
import TauCeti.Geometry.Manifold.Flow.LeastPeriod
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.Flow.RestPoint
import TauCeti.Geometry.Symplectic.Liouville.LinearAtInfinity
import TauCeti.Topology.Order.Compact

/-!
# The skeleton of a Liouville manifold

A Liouville manifold is the completion `M` of a compact Liouville domain `W ⊆ M`
(`TauCeti.IsLiouvilleCompletion`): the Liouville field `Z`, defined by `ι_Z ω = α`, is complete,
and its flow `ψ` carries every point into `W`. Its **skeleton** (or core) is the set of points
whose forward trajectory stays in `W`,
`𝔠 = ⋂_{t > 0} ψ_{-t}(W)`. It is a compact, `Z`-invariant set, and the Liouville flow moves every
other point off to infinity: its complement is the cylindrical end over the ideal contact boundary,
and for a Weinstein manifold the skeleton is the union of the stable manifolds of the zeros of `Z`.
The first description is not treated here; for the second, with stable sets, see
`TauCeti.IsWeinstein.liouvilleSkeleton_eq_biUnion`.

Here the skeleton is defined directly from the vector field, with no reference to a domain:
`TauCeti.liouvilleSkeleton Z` is the set of points whose forward trajectory under the flow of `Z`
stays in some compact set. For a `C¹` field, complete or not, on a Hausdorff boundaryless manifold
modelled on a complete space, the forward trajectory of such a point is defined for all `t ≥ 0`
(`TauCeti.mem_flowDomain_of_mem_liouvilleSkeleton`); in general the condition may be read through
the junk values of `TauCeti.flowOf`. On a completion of `W` it is the set of points whose forward
trajectory stays in `W` (`TauCeti.IsLiouvilleCompletion.mem_liouvilleSkeleton_iff`), that is
`⋂_{t > 0} ψ_{-t}(W)` (`TauCeti.IsLiouvilleCompletion.liouvilleSkeleton_eq_iInter_image`). Since the
left-hand side does not mention `W`, this intersection is the same for every Liouville domain whose
completion is `M`. A point off the skeleton escapes to infinity: its forward trajectory leaves every
compact set for good (`TauCeti.IsLiouvilleCompletion.notMem_liouvilleSkeleton_iff`). The key input
is that every compact subset of a completion lies in the forward flow image `ψ_T(W)` for all large
`T` (`TauCeti.IsLiouvilleCompletion.eventually_subset_image_flowOf`); applied to a second Liouville
domain with the same completion, it says that two such domains each lie in a forward flow image of
the other.

## Main definitions

* `TauCeti.liouvilleSkeleton`: the points whose forward trajectory under the flow of a vector field
  stays in a compact set.
* `TauCeti.liouvilleSkeletonCompl`: the open submanifold off the skeleton.

## Main results

* `TauCeti.notMem_liouvilleSkeleton_of_tendsto_atTop`: a point along whose forward trajectory a
  continuous function tends to `+∞` lies off the skeleton.
* `ContMDiffAt.mem_liouvilleSkeleton_of_eq_zero`: a zero lies in the skeleton if the field is `C¹`
  there.
* `TauCeti.mem_liouvilleSkeleton_of_flowOf_eq`: the periodic points of a `C¹` vector field lie in
  its skeleton.
* `ContinuousOn.mem_liouvilleSkeleton_of_tendsto`: a point whose forward trajectory is continuous
  and converges lies in the skeleton.
* `TauCeti.mem_flowDomain_of_mem_liouvilleSkeleton`: the forward trajectory of a point of the
  skeleton of a `C¹` vector field, complete or not, is defined for all `t ≥ 0`.
* `MDifferentiable.mapsTo_liouvilleSkeleton`: a differentiable map relating two `C¹` vector fields
  maps the skeleton of the first into the skeleton of the second.
* `TauCeti.liouvilleSkeleton_vectorBundleEulerField`: the skeleton of the Euler vector field
  `v ↦ v` of a vector bundle is the zero section.
* `TauCeti.flowOf_mem_liouvilleSkeleton_iff`: for any `C¹` field on a Hausdorff manifold,
  `flowOf` preserves and reflects skeleton membership even when the field is incomplete.
* `TauCeti.isInvariant_liouvilleSkeleton`,
  `TauCeti.image_flowOf_liouvilleSkeleton`: the skeleton of a complete `C¹` vector field is
  invariant under its flow.
* `TauCeti.liouvilleSkeleton_dilation`: the skeleton of the dilation field `x ↦ c • x`, `c > 0`,
  of a normed space is the origin.
* `TauCeti.IsLiouvilleCompletion.eventually_subset_image_flowOf`: a compact subset of a completion
  of `W` lies in `ψ_T(W)` for all large `T`.
* `TauCeti.IsLiouvilleCompletion.exists_subset_interior`: a compact subset of a completion lies in
  the interior of a Liouville domain with the same completion.
* `TauCeti.IsLiouvilleCompletion.mem_liouvilleSkeleton_iff`,
  `TauCeti.IsLiouvilleCompletion.liouvilleSkeleton_eq_iInter_image`: on a completion of `W`, the
  skeleton is `⋂_{t > 0} ψ_{-t}(W)`.
* `TauCeti.IsLiouvilleCompletion.notMem_liouvilleSkeleton_iff`: a point lies off the skeleton of a
  completion exactly when its forward trajectory tends to infinity.
* `TauCeti.IsLiouvilleCompletion.isCompact_liouvilleSkeleton`,
  `TauCeti.IsLiouvilleCompletion.liouvilleSkeleton_subset_interior`: the skeleton of a completion
  of `W` is compact and lies in the interior of `W`.
* `TauCeti.IsLiouvilleCompletion.frequently_exists_flowOf_eq`: on a completion, the trajectory of a
  point off the skeleton has points off the skeleton outside every compact set.
* `TauCeti.IsLiouvilleCompletion.notMem_liouvilleSkeleton_of_notMem_interior`,
  `TauCeti.IsLiouvilleCompletion.notMem_liouvilleSkeleton_of_mem_frontier`: points outside the
  interior of `W`, in particular its boundary points, lie off the skeleton of a completion.

## References

* S. Ganatra, J. Pardon, V. Shende, *Covariantly functorial wrapped Floer theory on Liouville
  sectors*, Publ. Math. IHÉS 131 (2020), Section 2.2.
* J. Hedicke, E. Shelukhin, *Non-orderability and the contact Hofer norm*, Duke Math. J. 175
  (2026), Section 2.3.
* Y. Eliashberg, *Weinstein manifolds revisited*, Proc. Sympos. Pure Math. 99 (2018), Section 1.
-/

public section

open Bundle Filter Set Topology
open scoped Manifold

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The **skeleton** of a vector field `Z`: the points whose forward trajectory under the flow of
`Z` stays in some compact set. For the Liouville field of a completion `M` of a Liouville domain
`W` it is the skeleton `⋂_{t > 0} ψ_{-t}(W)` of the Liouville manifold `M`, where `ψ` is the flow of
`Z` (`TauCeti.IsLiouvilleCompletion.liouvilleSkeleton_eq_iInter_image`). For a `C¹` field
on a Hausdorff boundaryless manifold modelled on a complete space, the forward trajectory of a point
of the skeleton is defined for all `t ≥ 0`, even if the field is not complete
(`TauCeti.mem_flowDomain_of_mem_liouvilleSkeleton`). In general the condition may be read through
the junk values that `TauCeti.flowOf` takes outside the maximal domain of the flow. -/
def liouvilleSkeleton (Z : (x : M) → TangentSpace I x) : Set M :=
  {x | ∃ K : Set M, IsCompact K ∧ ∀ t : ℝ, 0 ≤ t → flowOf Z t x ∈ K}

variable {Z : (x : M) → TangentSpace I x} {x : M}

/-- A point lies in the skeleton of `Z` when its forward trajectory stays in some compact set. -/
theorem mem_liouvilleSkeleton :
    x ∈ liouvilleSkeleton Z ↔ ∃ K : Set M, IsCompact K ∧ ∀ t : ℝ, 0 ≤ t → flowOf Z t x ∈ K :=
  Iff.rfl

variable (Z) in
/-- The **open submanifold off the skeleton**: the interior of the complement of the skeleton. It is
the whole complement when the skeleton is closed
(`TauCeti.mem_liouvilleSkeletonCompl_iff_notMem`), as on a completion of a Liouville domain. -/
def liouvilleSkeletonCompl : TopologicalSpace.Opens M :=
  ⟨interior (liouvilleSkeleton Z)ᶜ, isOpen_interior⟩

/-- The underlying set of the open submanifold off the skeleton. -/
@[simp]
theorem coe_liouvilleSkeletonCompl :
    (liouvilleSkeletonCompl Z : Set M) = interior (liouvilleSkeleton Z)ᶜ :=
  (rfl)

/-- The points of the open submanifold off the skeleton are the interior points of the complement of
the skeleton. -/
@[simp]
theorem mem_liouvilleSkeletonCompl :
    x ∈ liouvilleSkeletonCompl Z ↔ x ∈ interior (liouvilleSkeleton Z)ᶜ := by
  rw [← SetLike.mem_coe, coe_liouvilleSkeletonCompl]

/-- The points of the open submanifold off the skeleton do not lie in the skeleton. -/
theorem notMem_liouvilleSkeleton_of_mem_liouvilleSkeletonCompl
    (hx : x ∈ liouvilleSkeletonCompl Z) : x ∉ liouvilleSkeleton Z :=
  interior_subset (mem_liouvilleSkeletonCompl.1 hx)

/-- If the skeleton is closed, the open submanifold off the skeleton consists of all points off the
skeleton. -/
theorem mem_liouvilleSkeletonCompl_iff_notMem (h : IsClosed (liouvilleSkeleton Z)) :
    x ∈ liouvilleSkeletonCompl Z ↔ x ∉ liouvilleSkeleton Z := by
  rw [mem_liouvilleSkeletonCompl, h.isOpen_compl.interior_eq, mem_compl_iff]

/-- If the trajectory of a point off the skeleton is continuous on `[0, b]`, then for each
compact set there is a time `t ≥ b` at which the trajectory lies outside that set. -/
theorem _root_.ContinuousOn.exists_flowOf_notMem_of_notMem_liouvilleSkeleton (b : ℝ)
    (hcont : ContinuousOn (fun t ↦ flowOf Z t x) (Icc 0 b))
    (hx : x ∉ liouvilleSkeleton Z) {K : Set M} (hk : IsCompact K) :
    ∃ t ≥ b, flowOf Z t x ∉ K := by
  by_contra! h
  apply hx
  refine mem_liouvilleSkeleton.mpr
    ⟨K ∪ (fun t ↦ flowOf Z t x) '' Icc 0 b, hk.union (isCompact_Icc.image_of_continuousOn hcont),
      fun t ht ↦ ?_⟩
  rcases le_total b t with hb | hb
  · exact Or.inl (h t hb)
  · exact Or.inr ⟨t, ⟨ht, hb⟩, rfl⟩

/-- A point whose forward trajectory tends to infinity, leaving every compact set for good, lies
off the skeleton. -/
theorem notMem_liouvilleSkeleton_of_tendsto
    (hx : Tendsto (fun t ↦ flowOf Z t x) atTop (cocompact M)) : x ∉ liouvilleSkeleton Z := by
  rintro ⟨K, hK, hxK⟩
  obtain ⟨t, htK, ht⟩ :=
    ((hx.eventually_mem hK.compl_mem_cocompact).and (eventually_ge_atTop 0)).exists
  exact htK (hxK t ht)

/-- A point lies off the skeleton when some continuous function tends to `+∞` along its forward
trajectory. -/
theorem notMem_liouvilleSkeleton_of_tendsto_atTop {g : M → ℝ} (hg : Continuous g)
    (hx : Tendsto (fun t ↦ g (flowOf Z t x)) atTop atTop) : x ∉ liouvilleSkeleton Z :=
  notMem_liouvilleSkeleton_of_tendsto
    ((hx.mono_right atTop_le_cocompact).of_tendsto_comp (comap_cocompact_le hg))

/-- A point lies in the skeleton if its forward trajectory is continuous and converges.
The trajectory together with its limit is compact. -/
theorem _root_.ContinuousOn.mem_liouvilleSkeleton_of_tendsto
    (hc : ContinuousOn (fun t ↦ flowOf Z t x) (Ici 0)) {p : M}
    (hx : Tendsto (fun t ↦ flowOf Z t x) atTop (𝓝 p)) : x ∈ liouvilleSkeleton Z :=
  ⟨_, hc.isCompact_insert_image_Ici hx, fun t ht ↦ .inr ⟨t, ht, rfl⟩⟩

section Flow

variable [T2Space M] [IsManifold I 1 M]

omit [T2Space M] in
/-- A zero of a vector field lies in its skeleton if the field is `C¹` there. -/
theorem _root_.ContMDiffAt.mem_liouvilleSkeleton_of_eq_zero
    (hZ : ContMDiffAt I I.tangent 1 (T% Z) x) (hx : Z x = 0) : x ∈ liouvilleSkeleton Z :=
  ⟨{x}, isCompact_singleton, fun t _ ↦ hZ.flowOf_eq_self_of_eq_zero hx t⟩

/-- **The periodic points of a vector field lie in its skeleton**: the trajectory of a point which
returns to itself at a nonzero time is compact. -/
theorem mem_liouvilleSkeleton_of_flowOf_eq (hZ : ContMDiff I I.tangent 1 (T% Z)) {t : ℝ}
    (ht : (t, x) ∈ flowDomain Z) (hx : flowOf Z t x = x) (ht₀ : t ≠ 0) :
    x ∈ liouvilleSkeleton Z :=
  ⟨range fun s ↦ flowOf Z s x, (periodic_flowOf_of_flowOf_eq hZ ht hx).compact_of_continuous ht₀
    (continuous_flowOf_of_flowOf_eq hZ ht hx ht₀), fun s _ ↦ mem_range_self s⟩

/-- For a `C¹` field on a Hausdorff `C¹` manifold, skeleton membership is invariant under
`flowOf`, including at times outside the maximal flow domain. -/
theorem flowOf_mem_liouvilleSkeleton_iff (hZ : ContMDiff I I.tangent 1 (T% Z)) (s : ℝ) :
    flowOf Z s x ∈ liouvilleSkeleton Z ↔ x ∈ liouvilleSkeleton Z := by
  by_cases hs : (s, x) ∈ flowDomain Z
  · have back {y : M} {r : ℝ} (hr : (r, y) ∈ flowDomain Z)
        (hy : flowOf Z r y ∈ liouvilleSkeleton Z) : y ∈ liouvilleSkeleton Z := by
      by_contra hn
      obtain ⟨K, hK, htrap⟩ := mem_liouvilleSkeleton.mp hy
      have hcont := (isMIntegralCurveOn_flowOf hZ y).continuousOn.mono
        (Icc_subset_uIcc.trans (uIcc_subset_setOf_mem_flowDomain hr))
      obtain ⟨t, ht, hnot⟩ :=
        hcont.exists_flowOf_notMem_of_notMem_liouvilleSkeleton r hn (hK.insert y)
      apply hnot
      by_cases ht' : (t, y) ∈ flowDomain Z
      · have he := (mem_flowDomain_flowOf_and_flowOf_eq_add hZ ht' hr right_mem_uIcc).2
        rw [add_sub_cancel] at he
        exact Or.inr (he ▸ htrap (t - r) (sub_nonneg.mpr ht))
      · rw [flowOf_of_notMem ht']
        exact mem_insert _ _
    refine ⟨back hs, fun hx ↦ back (neg_mem_flowDomain_flowOf hZ hs) ?_⟩
    rwa [flowOf_neg_flowOf hZ hs]
  · rw [flowOf_of_notMem hs]

/-- The flow of a complete `C¹` vector field maps its skeleton onto itself. -/
theorem image_flowOf_liouvilleSkeleton (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) (s : ℝ) :
    flowOf Z s '' liouvilleSkeleton Z = liouvilleSkeleton Z := by
  have h : flowOf Z s ⁻¹' liouvilleSkeleton Z = liouvilleSkeleton Z :=
    Set.ext fun _ ↦ flowOf_mem_liouvilleSkeleton_iff hZ s
  simpa only [h] using Set.image_preimage_eq (liouvilleSkeleton Z) (flowOf_surjective hZ hc s)

variable [CompleteSpace E] [BoundarylessManifold I M]

/-- **The forward trajectory of a point of the skeleton is defined for all `t ≥ 0`.** A trajectory
of a `C¹` field that stays in a compact set cannot end at a finite time. No completeness of the
field is needed. -/
theorem mem_flowDomain_of_mem_liouvilleSkeleton (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hx : x ∈ liouvilleSkeleton Z) {t : ℝ} (ht : 0 ≤ t) : (t, x) ∈ flowDomain Z :=
  let ⟨_, hK, hxK⟩ := mem_liouvilleSkeleton.1 hx
  mem_flowDomain_of_mapsTo hZ hK ht fun s hs ↦ hxK s hs.1

/-- **A map relating two vector fields maps skeleton to skeleton.** If `f` is differentiable and
carries the `C¹` field `Z` to the `C¹` field `Y`, that is `df_x (Z x) = Y (f x)` for all `x`, then
`f` maps the skeleton of `Z` into the skeleton of `Y`. -/
theorem _root_.MDifferentiable.mapsTo_liouvilleSkeleton {E' H' M' : Type*} [NormedAddCommGroup E']
    [NormedSpace ℝ E'] [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M']
    [ChartedSpace H' M'] [T2Space M'] [IsManifold I' 1 M'] {f : M → M'}
    {Y : (y : M') → TangentSpace I' y} (hf : MDifferentiable I I' f)
    (hZ : ContMDiff I I.tangent 1 (T% Z)) (hY : ContMDiff I' I'.tangent 1 (T% Y))
    (hZY : ∀ x, mfderiv I I' f x (Z x) = Y (f x)) :
    MapsTo f (liouvilleSkeleton Z) (liouvilleSkeleton Y) := by
  intro x hx
  obtain ⟨K, hK, hxK⟩ := mem_liouvilleSkeleton.1 hx
  -- `f` maps the forward trajectory of `x`, which stays in `K`, onto that of `f x`.
  refine ⟨f '' K, hK.image hf.continuous, fun t ht ↦ ?_⟩
  rw [← hf.apply_flowOf hY hZY (mem_flowDomain_of_mem_liouvilleSkeleton hZ hx ht)]
  exact mem_image_of_mem f (hxK t ht)

omit [IsManifold I 1 M] [T2Space M] [CompleteSpace E] [BoundarylessManifold I M] in
/-- **The skeleton of the Euler vector field of a vector bundle is the zero section.** The total
space is assumed to be Hausdorff; the fibres and the base may have infinite dimension. -/
@[simp]
theorem liouvilleSkeleton_vectorBundleEulerField {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {V : M → Type*} [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)]
    [∀ b, TopologicalSpace (V b)] [TopologicalSpace (TotalSpace F V)] [FiberBundle F V]
    [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I] [IsManifold I 1 M]
    [T2Space (TotalSpace F V)] :
    (liouvilleSkeleton (vectorBundleEulerField I) : Set (TotalSpace F V)) = {z | z.snd = 0} := by
  ext ⟨b, v⟩
  simp only [mem_liouvilleSkeleton, flowOf_vectorBundleEulerField, mem_ofPred_eq]
  refine ⟨fun ⟨K, hK, hKv⟩ ↦ ?_, fun hv ↦ ⟨{⟨b, v⟩}, isCompact_singleton, by simp [hv]⟩⟩
  by_contra hv
  -- The trajectory `e^t v` stays in the fibre of `v`, which is closed, and is unbounded there.
  have : T2Space M := .of_injective_continuous (f := zeroSection F V)
    (fun _ _ h ↦ congrArg TotalSpace.proj h) (Trivialization.continuous_zeroSection ℝ)
  -- The norm in a trivialization is bounded on the part of `K` in the fibre of `b`.
  let e := (trivializationAt F V b).continuousLinearEquivAt ℝ b (mem_baseSet_trivializationAt F V b)
  obtain ⟨C, hC⟩ := (((FiberBundle.totalSpaceMk_isClosedEmbedding F V b).isCompact_preimage
    hK).image (f := fun w ↦ ‖e w‖) (by fun_prop)).bddAbove
  have hlim : Tendsto (fun t ↦ Real.exp t * ‖e v‖) atTop atTop :=
    Real.tendsto_exp_atTop.atTop_mul_const (norm_pos_iff.2 (e.map_ne_zero_iff.2 hv))
  obtain ⟨t, ht, htC⟩ := ((eventually_ge_atTop 0).and (hlim.eventually_gt_atTop C)).exists
  refine htC.not_ge ((le_of_eq ?_).trans (hC ⟨Real.exp t • v, hKv t ht, rfl⟩))
  simp only [map_smul, norm_smul, Real.norm_eq_abs, Real.abs_exp]

/-- The skeleton of a complete `C¹` vector field is invariant under its global flow. -/
theorem isInvariant_liouvilleSkeleton (hZ : ContMDiff I I.tangent 1 (T% Z))
    (hc : IsCompleteVectorField Z) : IsInvariant (globalFlow Z hZ hc) (liouvilleSkeleton Z) := by
  rw [← flowOf_eq_globalFlow hZ hc]
  exact fun s _ hx ↦ (flowOf_mem_liouvilleSkeleton_iff hZ s).2 hx

end Flow

section Dilation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The skeleton of a dilation field is the origin.** For `c > 0`, the flow of the field
`x ↦ c • x` on a normed space is `x ↦ e^(c t) • x`, so every trajectory other than the constant one
at `0` is unbounded. With `c = 1 / 2` this is the Liouville field of the radial primitive of a
symplectic vector space, of which the space is a completion
(`TauCeti.SymplecticForm.isLiouvilleCompletion_closedBall`): its skeleton is the origin. -/
theorem liouvilleSkeleton_dilation {c : ℝ} (hc : 0 < c) :
    liouvilleSkeleton (I := 𝓘(ℝ, E)) (fun y : E ↦ c • y) = {0} := by
  ext x
  rw [mem_singleton_iff]
  refine ⟨fun hx' ↦ ?_, fun hx ↦ ⟨{0}, isCompact_singleton, fun t _ ↦ by simp [hx]⟩⟩
  by_contra hx
  -- The norm `e^(c t) ‖x‖` of the trajectory tends to infinity.
  refine notMem_liouvilleSkeleton_of_tendsto_atTop continuous_norm ?_ hx'
  simp only [flowOf_dilation, norm_smul, Real.norm_eq_abs, Real.abs_exp]
  exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hc)).atTop_mul_const
    (norm_pos_iff.2 hx)

end Dilation

namespace IsLiouvilleCompletion

variable [IsManifold I (⊤ : ℕ∞) M] [T2Space M] [I.Boundaryless]
  {ω : SmoothTwoForm I M} {α : SmoothForm I M ℝ 1} {W : Set M}

/-- **Compact sets are absorbed by the forward flow images of the domain.** Let `M` be a completion
of the Liouville domain `W`, with Liouville flow `ψ`. Every compact set `K ⊆ M` lies in `ψ_T(W)` for
all large `T`. In particular, if `W'` is a second Liouville domain whose completion is `M`, then
`W' ⊆ ψ_T(W)` for all large `T`. -/
theorem eventually_subset_image_flowOf (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {K : Set M} (hK : IsCompact K) :
    ∀ᶠ T in atTop, K ⊆ flowOf Z T '' W := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp
  have := h.finiteDimensional x
  -- The radial coordinate `r` is continuous, so it is bounded on `K` by some `c`, and
  -- `{r ≤ e^T} = ψ_T(W)` for `T ≥ 0`.
  obtain ⟨c, hc⟩ := (hK.image (h.continuous_liouvilleRadialCoordinate hZ)).bddAbove
  filter_upwards [eventually_ge_atTop 0, Real.tendsto_exp_atTop.eventually_ge_atTop c]
    with T hT hcT y hy
  refine ⟨flowOf Z (-T) y, (h.liouvilleRadialCoordinate_le_exp_iff hZ hT).1
    ((hc ⟨y, hy, rfl⟩).trans hcT), ?_⟩
  rw [h.flowOf_flowOf hZ, add_neg_cancel, flowOf_zero Z]

/-- **Every compact set lies in the interior of a Liouville domain with the same completion.** Let
`M` be a completion of the Liouville domain `W`. The forward images of `W` under the Liouville flow
are Liouville domains with completion `M`, and their interiors exhaust `M`: every compact set
`K ⊆ M` lies in one of them. -/
theorem exists_subset_interior (h : IsLiouvilleCompletion ω α W) {K : Set M} (hK : IsCompact K) :
    ∃ V, IsLiouvilleCompletion ω α V ∧ K ⊆ interior V := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · exact ⟨W, h, empty_subset _⟩
  have := h.finiteDimensional x
  obtain ⟨Z, hZ, hc, -⟩ := h.exists_isCompleteVectorField
  obtain ⟨T, hT⟩ := (h.eventually_subset_image_flowOf hZ hK).exists
  -- `K ⊆ ψ_T(W)`, and `ψ_T(W)` lies in the interior of `ψ_{T + 1}(W)`.
  refine ⟨_, h.preimage_flowOf hZ (-(T + 1)), hT.trans <| image_subset_iff.2 fun y hy ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := h.exists_flow_eq hZ
  refine preimage_interior_subset_interior_preimage
    (by rw [funext (hψ _)]; exact ψ.continuous continuous_const continuous_id) ?_
  rw [mem_preimage, h.flowOf_flowOf hZ, show -(T + 1) + T = -1 by ring]
  exact h.flowOf_neg_mem_interior hZ hc hy one_pos

/-- A point whose forward trajectory leaves the Liouville domain of a completion tends to infinity
under the forward Liouville flow. -/
private theorem tendsto_flowOf_cocompact (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {t₀ : ℝ} (hx : flowOf Z t₀ x ∉ W) :
    Tendsto (fun t ↦ flowOf Z t x) atTop (cocompact M) := by
  have := h.finiteDimensional x
  -- From time `t₀` on, the radial coordinate of the trajectory is `e^(t - t₀) r(ψ_{t₀} x)` with
  -- `r(ψ_{t₀} x) > 1`, so it tends to `+∞`, and `r` is continuous.
  have h1 := (h.one_lt_liouvilleRadialCoordinate_iff hZ).2 hx
  refine Tendsto.of_tendsto_comp (f := fun t ↦ flowOf Z t x) (Tendsto.mono_right ?_
    atTop_le_cocompact) (comap_cocompact_le (h.continuous_liouvilleRadialCoordinate hZ))
  refine Tendsto.congr' ?_ ((Real.tendsto_exp_atTop.comp
    (tendsto_atTop_add_const_right _ (-t₀) tendsto_id)).atTop_mul_const (zero_lt_one.trans h1))
  filter_upwards [eventually_ge_atTop t₀] with t ht
  simp only [Function.comp_apply, id_eq, ← sub_eq_add_neg]
  rw [← h.liouvilleRadialCoordinate_flowOf_of_notMem_interior hZ
    (fun hi ↦ hx (interior_subset hi)) (sub_nonneg.2 ht), h.flowOf_flowOf hZ, sub_add_cancel]

/-- **The skeleton of a completion.** Let `M` be a completion of the Liouville domain `W`, with
Liouville flow `ψ`. A point lies in the skeleton exactly when its forward trajectory stays in
`W`. -/
theorem mem_liouvilleSkeleton_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    x ∈ liouvilleSkeleton Z ↔ ∀ t : ℝ, 0 ≤ t → flowOf Z t x ∈ W := by
  refine ⟨fun hx t _ ↦ ?_, fun hx ↦ ⟨W, h.isCompact, hx⟩⟩
  by_contra ht
  exact notMem_liouvilleSkeleton_of_tendsto (h.tendsto_flowOf_cocompact hZ ht) hx

/-- **The skeleton of a completion is `⋂_{t > 0} ψ_{-t}(W)`.** Let `M` be a completion of the
Liouville domain `W`, with Liouville flow `ψ`. Its skeleton is the intersection of the backward
flow images of `W`. The left-hand side does not depend on `W`, so neither does the intersection,
among the Liouville domains whose completion is `M`. -/
theorem liouvilleSkeleton_eq_iInter_image (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    liouvilleSkeleton Z = ⋂ t > (0 : ℝ), flowOf Z (-t) '' W := by
  ext x
  have := h.finiteDimensional x
  obtain ⟨ψ, hψ⟩ := h.exists_flow_eq hZ
  simp only [mem_iInter₂, h.mem_liouvilleSkeleton_iff hZ, funext (hψ _),
    ψ.image_eq_preimage_symm, neg_neg, mem_preimage]
  refine ⟨fun hx t ht ↦ hx t ht.le, fun hx t ht ↦ ?_⟩
  rcases ht.lt_or_eq with ht | rfl
  · exact hx t ht
  -- At time `0`: `x = ψ_{-1}(ψ_1 x)` and the backward flow preserves `W`.
  have := h.flowOf_neg_mem hZ (h.isCompleteVectorField hZ) (hx 1 one_pos) zero_le_one
  rwa [hψ, ← ψ.map_add, neg_add_cancel] at this

/-- **A point lies off the skeleton of a completion exactly when it escapes to infinity**: its
forward trajectory under the Liouville flow eventually leaves every compact set. -/
theorem notMem_liouvilleSkeleton_iff (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) :
    x ∉ liouvilleSkeleton Z ↔ Tendsto (fun t ↦ flowOf Z t x) atTop (cocompact M) := by
  refine ⟨fun hx ↦ ?_, notMem_liouvilleSkeleton_of_tendsto⟩
  rw [h.mem_liouvilleSkeleton_iff hZ] at hx
  obtain ⟨t, -, ht⟩ := not_forall₂.1 hx
  exact h.tendsto_flowOf_cocompact hZ ht

/-- **The skeleton of a completion is compact.** -/
theorem isCompact_liouvilleSkeleton (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : IsCompact (liouvilleSkeleton Z) := by
  rcases (liouvilleSkeleton Z).eq_empty_or_nonempty with h0 | ⟨x, -⟩
  · exact h0 ▸ isCompact_empty
  have := h.finiteDimensional x
  obtain ⟨ψ, hψ⟩ := h.exists_flow_eq hZ
  have hsk : liouvilleSkeleton Z = ⋂ t ∈ Ici (0 : ℝ), flowOf Z t ⁻¹' W := by
    ext x
    simp [h.mem_liouvilleSkeleton_iff hZ]
  refine h.isCompact.of_isClosed_subset ?_ ?_
  · rw [hsk]
    refine isClosed_biInter fun t _ ↦ h.isClosed.preimage ?_
    rw [funext (hψ t)]
    exact ψ.continuous_toFun t
  · intro x hx
    simpa only [flowOf_zero] using (h.mem_liouvilleSkeleton_iff hZ).1 hx 0 le_rfl

/-- On a completion, the trajectory of a point off the skeleton has points outside every compact
set, and these lie in the open submanifold off the skeleton. -/
theorem frequently_exists_flowOf_eq (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ liouvilleSkeleton Z) :
    ∃ᶠ y in cocompact M, y ∈ liouvilleSkeletonCompl Z ∧ ∃ t, flowOf Z t x = y :=
  ((h.notMem_liouvilleSkeleton_iff hZ).1 hx).frequently <| .of_forall fun t ↦
    ⟨(mem_liouvilleSkeletonCompl_iff_notMem (h.isCompact_liouvilleSkeleton hZ).isClosed).2
      ((flowOf_mem_liouvilleSkeleton_iff
        ((h.contMDiff_of_interior_eq hZ).of_le (by simp)) t).not.2 hx), t, rfl⟩

/-- **The skeleton of a completion lies in the interior of the Liouville domain.** -/
theorem liouvilleSkeleton_subset_interior (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : liouvilleSkeleton Z ⊆ interior W := by
  intro x hx
  -- `x = ψ_{-1}(ψ_1 x)`, and the backward flow carries `W` into its interior.
  have := h.flowOf_neg_mem_interior hZ (h.isCompleteVectorField hZ)
    ((h.mem_liouvilleSkeleton_iff hZ).1 hx 1 zero_le_one) one_pos
  rwa [h.flowOf_flowOf hZ, neg_add_cancel, flowOf_zero Z] at this

/-- Points outside the interior of the Liouville domain of a completion, in particular its
boundary points, lie off the skeleton. -/
theorem notMem_liouvilleSkeleton_of_notMem_interior (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∉ interior W) :
    x ∉ liouvilleSkeleton Z :=
  fun hx' ↦ hx (h.liouvilleSkeleton_subset_interior hZ hx')

/-- The boundary points of the Liouville domain of a completion lie off the skeleton. -/
theorem notMem_liouvilleSkeleton_of_mem_frontier (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) (hx : x ∈ frontier W) :
    x ∉ liouvilleSkeleton Z :=
  h.notMem_liouvilleSkeleton_of_notMem_interior hZ (disjoint_right.1 disjoint_interior_frontier hx)

/-- The backward Liouville flow carries any compact set into any neighborhood of the
skeleton for all sufficiently large times, uniformly over the compact set. -/
theorem eventually_image_flowOf_neg_subset (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) {K U : Set M} (hK : IsCompact K)
    (hU : U ∈ 𝓝ˢ (liouvilleSkeleton Z)) :
    ∀ᶠ T in atTop, flowOf Z (-T) '' K ⊆ U := by
  rcases K.eq_empty_or_nonempty with rfl | ⟨x, -⟩
  · simp
  have := h.finiteDimensional x
  obtain ⟨ψ, hψ⟩ := h.exists_flow_eq hZ
  have hW : ∀ᶠ t in atTop, MapsTo (ψ.reverse t) K W := by
    filter_upwards [h.eventually_subset_image_flowOf hZ hK] with t ht
    rw [funext (hψ t), ψ.image_eq_preimage_symm] at ht
    rw [funext (ψ.reverse_apply t), mapsTo_iff_subset_preimage]
    exact ht
  have hInv : {y | ∀ t, ψ.reverse t y ∈ W} ⊆ interior U := by
    intro y hy
    apply subset_interior_iff_mem_nhdsSet.mpr hU
    refine (h.mem_liouvilleSkeleton_iff hZ).mpr fun t _ ↦ ?_
    rw [hψ]
    simpa only [Flow.reverse_apply, neg_neg] using hy (-t)
  filter_upwards [Flow.eventually_mapsTo_of_isCompact_of_isOpen
    (fun t ↦ tendsto_atTop_add_const_left _ t tendsto_id) h.isCompact hW isOpen_interior hInv]
    with t ht
  rw [funext (hψ (-t)), ← funext (ψ.reverse_apply t)]
  exact ht.image_subset.trans interior_subset

/-- A nonempty Liouville completion has nonempty skeleton. -/
theorem liouvilleSkeleton_nonempty [Nonempty M] (h : IsLiouvilleCompletion ω α W)
    (hZ : RoughForm.interior Z ω.val = α.val) : (liouvilleSkeleton Z).Nonempty := by
  obtain ⟨x⟩ := ‹Nonempty M›
  by_contra! he
  have hu : ∅ ∈ 𝓝ˢ (liouvilleSkeleton Z) := by simp [he]
  obtain ⟨T, hT⟩ := (h.eventually_image_flowOf_neg_subset hZ
    (isCompact_singleton (x := x)) hu).exists
  exact hT (mem_image_of_mem _ (mem_singleton x))

end IsLiouvilleCompletion

end TauCeti

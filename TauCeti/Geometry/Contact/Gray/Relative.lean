/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Contact.Gray.Distribution
public import TauCeti.Geometry.Manifold.Flow.TimeDependent.Opens
import TauCeti.Geometry.Contact.Gray.Stationary
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Complete
import TauCeti.Geometry.Manifold.Flow.TimeDependent.LocalDiffeomorph
import TauCeti.Geometry.Manifold.Flow.TimeDependent.MFDeriv

/-!
# Relative Gray stability for families of contact structures

Let `ξ_t` be a smooth family of contact structures on a boundaryless manifold `M`
(`TauCeti.IsContactDistributionFamily`): near every time and point the hyperplanes are the kernels
of a smooth family of contact forms, but no global defining form and no coorientation is chosen.
Gray's stability theorem says that the flow `φ_{s,t}` of its Gray vector field
(`TauCeti.distributionGrayVectorField`) carries the contact structures into each other:

`dφ_{s,t}(ξ_s) = ξ_t`

wherever the flow is defined
(`TauCeti.IsContactDistributionFamily.map_mfderiv_timeDependentFlowOf`). No compactness is needed.
The flow fixes the points at which the hyperplane does not move, so near any set `K` of such points
it gives a partial diffeomorphism fixing `K` and carrying `ξ_s` to `ξ_t`
(`TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq`): Gray's partial
isotopy, the time map of the flow (`TauCeti.IsContactDistributionFamily.grayPartialDiffeomorph`).
On a compact manifold the flow is a global isotopy of diffeomorphisms
(`TauCeti.IsContactDistributionFamily.grayDiffeomorph`), jointly smooth in both times and the point,
carrying `ξ_s` onto `ξ_t` (`TauCeti.IsContactDistributionFamily.map_mfderiv_grayDiffeomorph`,
`TauCeti.IsContactDistributionFamily.exists_diffeomorph_map_mfderiv_eq`).

Only the times of `[0, 1]` matter for the isotopy from `ξ_0` to `ξ_1`. Let `ξ_t`, `t ∈ ℝ`, be
hyperplane fields which are jointly smooth, the subspaces `0 × ξ_t(x)` forming a smooth
distribution on `ℝ × M`, and which are contact structures for `t ∈ [0, 1]`, but perhaps not at
other times; let `K` be a set of points at which `ξ_t` agrees with `ξ_0` for `t ∈ [0, 1]`.
**Relative Gray stability** (`TauCeti.exists_relative_isotopy_map_mfderiv_eq`) gives an open set
`V ⊇ K` and a smooth map `φ : [0, 1] × V → M` with `φ_0 = id`, fixing `K` at the times of
`[0, 1]`, each `φ_t` an injective local diffeomorphism on `V`, with `dφ_t(ξ_0) = ξ_t` on `V`.
Neither second countability nor paracompactness of `M` is used. Near every time of `[0, 1]` and
every point, `ξ` has local defining families, so its Gray vector field is smooth on an open set
`Ω ⊇ [0, 1] × M` (`TauCeti.IsLocalContactFormFamily.contMDiffAt_distributionGrayVectorField`).
Without a partition of unity it cannot be cut off to a smooth field on all of `ℝ × M` agreeing
with it near `[0, 1] × M`, so `φ` is glued from local pieces. Near a point `x₀`, the Gray vector
field multiplied by `a(t) b(x)`, for a smooth function `a` which is `1` near `[0, 1]` and a
smooth bump function `b` at `x₀`, is a smooth time-dependent vector field on `M` which agrees with
the Gray vector field near `[0, 1] × B` for an open set `B ∋ x₀`. Along its trajectories from
time `0` which stay in `B`, its flow carries the hyperplanes along between times of `[0, 1]`
(`TauCeti.map_mfderiv_timeDependentFlowOf_eq_of_eventually_of_mem`); it fixes the points of `K`
in `B`, where the field vanishes at the times of `[0, 1]`, and by compactness of `[0, 1]` such
trajectories start from an open set. Wherever the trajectories of two such pieces meet, both
fields are the Gray vector field nearby, so the trajectories agree at all times of `[0, 1]`
(`TauCeti.timeDependentFlowOf_eq_timeDependentFlowOf_of_eventuallyEq`). Hence the pieces glue to
one map `φ`, and two of its trajectories meeting at a time of `[0, 1]` start at the same point,
which makes each `φ_t` injective. As throughout this file, the model `I` is assumed boundaryless
(`[I.Boundaryless]`), which is stronger than `M` having no boundary
(`BoundarylessManifold I M`).

At a fixed point `x` the differential of Gray's partial isotopy preserves `ξ_s x`, and so acts on
the contact line `T_x M ⧸ ξ_s x`. If near `x` the hyperplanes are, at all times, the kernels of one
local defining family whose value at `x` does not move, this action is the identity
(`TauCeti.IsContactDistributionFamily.mkQ_mfderiv_grayPartialDiffeomorph`): on that open set the
Gray vector field is the one of the family, whose flow pulls the family back exactly at `x`
(`TauCeti.SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq`). This
is how relative Gray stability fixes the contact line along the set where two contact structures
agree to first order.

The proof is local in time and space. Near a time `u₀` and a point `y₀`, the contact structures
are the kernels of a local defining family `α_t` on an open set `U`, contact for the times of an
interval `T` around `u₀`. On `U` the Gray vector field is that of `α_t`, so Gray's equation
`L_{Y_t} α_t + ∂_t α_t = μ_t α_t` holds there at the times of `T`, and along the flow it integrates
to `φ_{s,t}^* α_t = exp (∫ₛᵗ μ_u ∘ φ_{s,u} du) α_s` for `s, t ∈ T`
(`TauCeti.SmoothForm.mpullback_timeDependentFlowOf_apply_eq_exp_integral_grayRate_smul`). Hence
the flow maps `ker α_s` into `ker α_t` for nearby times. The flow on `U` is the flow on `M`
(`TauCeti.timeDependentFlowOf_restrict_opens`), and the two-time composition law propagates the
local statement along a whole trajectory, by connectedness of its interval of times
(`TauCeti.map_mfderiv_timeDependentFlowOf_eq_of_eventually`).

## Main definitions

* `TauCeti.IsContactDistributionFamily.grayPartialDiffeomorph`: the flow of the Gray vector field
  from time `s` to time `t`, as a partial diffeomorphism.
* `TauCeti.IsContactDistributionFamily.grayDiffeomorph`: on a compact manifold, the same flow as a
  diffeomorphism.

## Main results

* `TauCeti.IsContactDistributionFamily.map_mfderiv_timeDependentFlowOf`: the flow of the Gray
  vector field carries `ξ_s` to `ξ_t`.
* `TauCeti.IsContactDistributionFamily.exists_partialDiffeomorph_map_mfderiv_eq`: relative Gray
  stability near a set of points with stationary contact hyperplanes.
* `TauCeti.exists_relative_isotopy_map_mfderiv_eq`: relative Gray stability for jointly smooth
  hyperplane fields which are contact structures for `t ∈ [0, 1]`, by one isotopy on an open
  neighbourhood of `K`, jointly smooth in time and point.
* `TauCeti.IsContactDistributionFamily.mkQ_mfderiv_grayPartialDiffeomorph`: Gray's partial isotopy
  induces the identity on the contact line at a point where a local defining family does not move.
* `TauCeti.IsContactDistributionFamily.map_mfderiv_grayDiffeomorph`,
  `TauCeti.IsContactDistributionFamily.exists_diffeomorph_map_mfderiv_eq`: Gray's stability
  theorem for contact structures on a compact manifold.
* `TauCeti.IsContactDistributionFamily.contMDiff_grayDiffeomorph`: Gray's isotopy depends smoothly
  on both times and the point.

## References

* H. Geiges, *An Introduction to Contact Topology*, Cambridge University Press, 2008,
  Theorem 2.2.2 (Gray stability) and its proof, which works with local defining forms.
* S. Courte and S. Guillermou, *Introduction to symplectic and contact geometry*, lecture notes,
  Theorem 3.9 (relative Gray stability near a compact set).
* J. W. Gray, *Some global properties of contact structures*, Ann. of Math. 69 (1959), 421–450.
-/

public section

noncomputable section

open Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

namespace TauCeti

/-! ### The flow of the Gray vector field of a family of contact structures -/

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless] [TopologicalSpace M]
  [ChartedSpace H M] [T2Space M] [IsManifold I ∞ M]
  {ξ : ℝ → (x : M) → Submodule ℝ (TangentSpace I x)}

/-- **The local step of Gray's theorem.** Let `X` be a smooth time-dependent vector field which,
near `(u₀, y₀)`, is the Gray vector field of a family of hyperplane fields `ξ` having a local
defining family near `u₀` on an open set containing `y₀`. For all times `u` near `u₀`, the flow of
`X` from `(u₀, y₀)` to time `u` and its differentials map `ξ_{u₀}` into `ξ_u` and `ξ_u` back into
`ξ_{u₀}`. The field `X` must be smooth everywhere, but it is required to agree with the Gray vector
field of `ξ` only near `(u₀, y₀)`. -/
private theorem eventually_mfderiv_timeDependentFlowOf_mem_of_eventuallyEq
    {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {u₀ : ℝ} {y₀ : M} {U : Opens M} (hy₀ : y₀ ∈ U) {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1}
    (hα : IsLocalContactFormFamily ξ U α u₀)
    (hXeq : ∀ᶠ p : ℝ × M in 𝓝 (u₀, y₀), X p.1 p.2 = distributionGrayVectorField ξ p.1 p.2) :
    ∀ᶠ u in 𝓝 u₀,
      (∀ v ∈ ξ u₀ y₀, mfderiv I I (timeDependentFlowOf X u₀ u) y₀ v ∈
        ξ u (timeDependentFlowOf X u₀ u y₀)) ∧
      ∀ v ∈ ξ u (timeDependentFlowOf X u₀ u y₀),
        mfderiv I I (timeDependentFlowOf X u u₀) (timeDependentFlowOf X u₀ u y₀) v ∈ ξ u₀ y₀ := by
  have hX₁ := hX.of_le (m := 1) (by simp)
  -- Shrink to a product `s × u` on which `X` is the Gray vector field, and restrict `α` to
  -- `U' = U ∩ u`.
  obtain ⟨s, u, hs, hu₀, hu, hyu, hsu⟩ := mem_nhds_prod_iff'.1 hXeq
  let U' : Opens M := U ⊓ ⟨u, hu⟩
  have hU' : U' ≤ U := inf_le_left
  set α' := SmoothForm.mpullback (Prod.map id (Opens.inclusion hU'))
    (contMDiff_id.prodMap (contMDiff_inclusion hU')) α
  have hα' := hα.mpullback_inclusion hU'
  lift y₀ to U' using ⟨hy₀, hyu⟩
  obtain ⟨T₀, hT₀, hT₀o, hu₀T⟩ := eventually_nhds_iff.1 (isLocalContactFormFamily_iff.1 hα')
  obtain ⟨ε, hε, hεT⟩ := Metric.isOpen_iff.1 (hT₀o.inter hs) u₀ ⟨hu₀T, hu₀⟩
  set T := Metric.ball u₀ ε
  have hTα (t : ℝ) (ht : t ∈ T) : IsLocalContactFormFamily ξ U' α' t :=
    isLocalContactFormFamily_iff.2
      (Filter.eventually_of_mem (hT₀o.mem_nhds (hεT ht).1) hT₀)
  -- On `U'`, the restriction `Z` of `X` is the Gray vector field of `α'` on `T`.
  set Z : ℝ → (z : U') → TangentSpace I z := fun t z ↦ X t z
  have hZ := contMDiff_timeDependentField_opens (U := U') hX
  have hZα (t : ℝ) (ht : t ∈ T) : Z t = α'.grayVectorField t :=
    funext fun z ↦ (hsu (⟨(hεT ht).2, z.property.2⟩ : ((t, (z : M)) : ℝ × M) ∈ s ×ˢ u)).trans
      ((hTα t ht).grayVectorField_eq_distributionGrayVectorField z).symm
  have hc (t : ℝ) (ht : t ∈ T) := (hTα t ht).isContactForm
  have hT : IsOpen T := Metric.isOpen_ball
  have hTc : T.OrdConnected := (convex_ball u₀ ε).ordConnected
  have hu₀T' : u₀ ∈ T := Metric.mem_ball_self hε
  -- For `u` near `u₀`, the flow of `Z` from `(u₀, y₀)` is defined up to time `u`.
  have hdom : ∀ᶠ u in 𝓝 u₀, ((u₀, u), y₀) ∈ timeDependentFlowDomain Z :=
    ((isOpen_timeDependentFlowDomain (hZ.of_le (by simp))).preimage
      (by fun_prop : Continuous fun u : ℝ ↦ ((u₀, u), y₀))).mem_nhds
      (mem_timeDependentFlowDomain_self (hZ.of_le (by simp)) u₀ y₀)
  filter_upwards [hdom, Metric.ball_mem_nhds u₀ hε] with u hu huT
  have hφ := (timeDependentFlowOf_restrict_opens hX₁ hu).2
  obtain ⟨hback, hback'⟩ := timeDependentFlowOf_symm_of_mem (hZ.of_le (by simp)) hu
  refine ⟨fun v hv ↦ ?_, fun v hv ↦ ?_⟩
  · -- Forward: `dφ_{u₀,u}` maps `ker α'_{u₀}` into `ker α'_u` on `U'`.
    have key := (hTα u huT).mem_kerDistribution_iff.1
      ((SmoothForm.mfderiv_timeDependentFlowOf_mem_kerDistribution_iff hT hTc hc
        (hZ.of_le (by simp)) hZα hu₀T' huT hu).2 ((hTα u₀ hu₀T').mem_kerDistribution_iff.2 hv))
    rwa [hφ, ← mfderiv_timeDependentFlowOf_restrict_opens_apply hX₁ hu v] at key
  · -- Backward: `dφ_{u,u₀}` maps `ker α'_u` back into `ker α'_{u₀}` on `U'`.
    rw [← hφ] at hv
    have key := (hTα u₀ hu₀T').mem_kerDistribution_iff.1
      ((SmoothForm.mfderiv_timeDependentFlowOf_mem_kerDistribution_iff hT hTc hc
        (hZ.of_le (by simp)) hZα huT hu₀T' hback).2 ((hTα u huT).mem_kerDistribution_iff.2 hv))
    rw [hback'] at key
    rw [← hφ, mfderiv_timeDependentFlowOf_restrict_opens_apply hX₁ hback v]
    exact key

namespace IsContactDistributionFamily

variable (hξ : IsContactDistributionFamily ξ)
include hξ

/-- **The local step of Gray's theorem.** For all times `u` near `u₀`, the flow of the Gray vector
field of a smooth family of contact structures `ξ` from `(u₀, y₀)` to time `u` and its
differentials map `ξ_{u₀}` into `ξ_u` and `ξ_u` back into `ξ_{u₀}`. -/
private theorem eventually_mfderiv_timeDependentFlowOf_mem (u₀ : ℝ) (y₀ : M) :
    ∀ᶠ u in 𝓝 u₀,
      (∀ v ∈ ξ u₀ y₀, mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) u₀ u) y₀ v ∈
        ξ u (timeDependentFlowOf (distributionGrayVectorField ξ) u₀ u y₀)) ∧
      ∀ v ∈ ξ u (timeDependentFlowOf (distributionGrayVectorField ξ) u₀ u y₀),
        mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) u u₀)
          (timeDependentFlowOf (distributionGrayVectorField ξ) u₀ u y₀) v ∈ ξ u₀ y₀ := by
  obtain ⟨U, hy₀, α, hα⟩ := isContactDistributionFamily_iff.1 hξ u₀ y₀
  exact eventually_mfderiv_timeDependentFlowOf_mem_of_eventuallyEq
    hξ.contMDiff_distributionGrayVectorField hy₀ hα (.of_forall fun _ ↦ rfl)

/-- **The flow of the Gray vector field carries the contact structures into each other.** If the
flow `φ` of the Gray vector field of a smooth family of contact structures `ξ` on a boundaryless
manifold runs from `(s, x)` up to time `t`, then its differential at `x` maps the hyperplane `ξ_s`
at `x` onto the hyperplane `ξ_t` at `φ_{s,t} x`. No compactness, global defining form or
coorientation is needed. -/
theorem map_mfderiv_timeDependentFlowOf {s t : ℝ} {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain (distributionGrayVectorField ξ)) :
    (ξ s x).map
        (mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) s t) x).toLinearMap =
      ξ t (timeDependentFlowOf (distributionGrayVectorField ξ) s t x) :=
  map_mfderiv_timeDependentFlowOf_eq_of_eventually
    (hξ.contMDiff_distributionGrayVectorField.of_le (by simp))
    (eventually_mfderiv_timeDependentFlowOf_mem hξ) h

/-- **The flow of the Gray vector field preserves the contact structures.** If the flow of the
Gray vector field of a smooth family of contact structures is defined from `(s, x)` up to time
`t`, its differential at `x` maps every vector of `ξ_s` at `x` to a vector of `ξ_t` at the image
point. -/
theorem mfderiv_timeDependentFlowOf_mem {s t : ℝ} {x : M}
    (h : ((s, t), x) ∈ timeDependentFlowDomain (distributionGrayVectorField ξ))
    {v : TangentSpace I x} (hv : v ∈ ξ s x) :
    mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) s t) x v ∈
      ξ t (timeDependentFlowOf (distributionGrayVectorField ξ) s t x) :=
  hξ.map_mfderiv_timeDependentFlowOf h ▸ Submodule.mem_map_of_mem hv

/-! ### Gray's partial isotopy and relative Gray stability -/

/-- **Gray's partial isotopy** of a smooth family of contact structures: the time-dependent flow
of its Gray vector field from time `s` to time `t`, as a smooth partial diffeomorphism of `M`. It
carries `ξ_s` to `ξ_t` on its source
(`TauCeti.IsContactDistributionFamily.map_mfderiv_grayPartialDiffeomorph`), whose points are those
from which the flow is defined up to time `t`. -/
def grayPartialDiffeomorph (s t : ℝ) : PartialDiffeomorph I I M M ∞ :=
  timeDependentFlowPartialDiffeomorph le_top hξ.contMDiff_distributionGrayVectorField s t

/-- Gray's partial isotopy is the time-dependent flow of the Gray vector field. -/
@[simp]
theorem grayPartialDiffeomorph_apply (s t : ℝ) (x : M) :
    hξ.grayPartialDiffeomorph s t x = timeDependentFlowOf (distributionGrayVectorField ξ) s t x :=
  timeDependentFlowPartialDiffeomorph_apply _ _ s t x

/-- As a function, Gray's partial isotopy is the time-dependent flow of the Gray vector field. -/
theorem coe_grayPartialDiffeomorph (s t : ℝ) :
    ⇑(hξ.grayPartialDiffeomorph s t) = timeDependentFlowOf (distributionGrayVectorField ξ) s t :=
  funext (hξ.grayPartialDiffeomorph_apply s t)

/-- The inverse of Gray's partial isotopy from `s` to `t` is the time-dependent flow of the Gray
vector field from `t` to `s`. -/
@[simp]
theorem grayPartialDiffeomorph_symm_apply (s t : ℝ) (x : M) :
    (hξ.grayPartialDiffeomorph s t).toPartialEquiv.symm x =
      timeDependentFlowOf (distributionGrayVectorField ξ) t s x :=
  timeDependentFlowPartialDiffeomorph_symm_apply _ _ s t x

/-- A point lies in the source of Gray's partial isotopy from `s` to `t` exactly when the flow of
the Gray vector field from `(s, x)` is defined up to time `t`. -/
@[simp]
theorem mem_grayPartialDiffeomorph_source_iff {s t : ℝ} {x : M} :
    x ∈ (hξ.grayPartialDiffeomorph s t).source ↔
      ((s, t), x) ∈ timeDependentFlowDomain (distributionGrayVectorField ξ) :=
  mem_timeDependentFlowPartialDiffeomorph_source_iff _ _

/-- A point lies in the target of Gray's partial isotopy from `s` to `t` exactly when the flow of
the Gray vector field from `(t, x)` is defined back to time `s`. -/
@[simp]
theorem mem_grayPartialDiffeomorph_target_iff {s t : ℝ} {x : M} :
    x ∈ (hξ.grayPartialDiffeomorph s t).target ↔
      ((t, s), x) ∈ timeDependentFlowDomain (distributionGrayVectorField ξ) :=
  mem_timeDependentFlowPartialDiffeomorph_target_iff _ _

/-- Gray's partial isotopy depends smoothly on the final time and the point, on the open set of
pairs `(t, x)` for which the flow from `(s, x)` is defined up to time `t`. -/
theorem contMDiffOn_grayPartialDiffeomorph (s : ℝ) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × M ↦ hξ.grayPartialDiffeomorph s p.1 p.2)
      {p | ((s, p.1), p.2) ∈ timeDependentFlowDomain (distributionGrayVectorField ξ)} := by
  simp only [grayPartialDiffeomorph_apply]
  exact (contMDiffOn_timeDependentFlowOf le_top hξ.contMDiff_distributionGrayVectorField).comp
    (((contMDiff_const (c := s)).prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
    fun _ hp ↦ hp

/-- **Gray's stability theorem on the source of the partial isotopy.** Gray's partial isotopy from
`s` to `t` carries `ξ_s` onto `ξ_t` at every point of its source. -/
theorem map_mfderiv_grayPartialDiffeomorph {s t : ℝ} {x : M}
    (hx : x ∈ (hξ.grayPartialDiffeomorph s t).source) :
    (ξ s x).map (mfderiv I I (hξ.grayPartialDiffeomorph s t) x).toLinearMap =
      ξ t (hξ.grayPartialDiffeomorph s t x) := by
  rw [coe_grayPartialDiffeomorph]
  exact hξ.map_mfderiv_timeDependentFlowOf ((hξ.mem_grayPartialDiffeomorph_source_iff).1 hx)

/-- A point at which the contact hyperplane `ξ_u` is the same for all times lies in the source of
Gray's partial isotopy between any two times. -/
theorem mem_grayPartialDiffeomorph_source {x : M} (hx : ∀ u, ξ u x = ξ 0 x) (s t : ℝ) :
    x ∈ (hξ.grayPartialDiffeomorph s t).source :=
  (hξ.mem_grayPartialDiffeomorph_source_iff).2 (mem_timeDependentFlowDomain_of_forall_eq_zero
    (hξ.distributionGrayVectorField_eq_zero_of_forall_eq hx) s t)

/-- A point at which the contact hyperplane `ξ_u` is the same for all times lies in the target of
Gray's partial isotopy between any two times. -/
theorem mem_grayPartialDiffeomorph_target {x : M} (hx : ∀ u, ξ u x = ξ 0 x) (s t : ℝ) :
    x ∈ (hξ.grayPartialDiffeomorph s t).target :=
  (hξ.mem_grayPartialDiffeomorph_target_iff).2 (mem_timeDependentFlowDomain_of_forall_eq_zero
    (hξ.distributionGrayVectorField_eq_zero_of_forall_eq hx) t s)

/-- Gray's partial isotopy fixes every point at which the contact hyperplane `ξ_u` is the same for
all times. -/
theorem grayPartialDiffeomorph_apply_eq_self {x : M} (hx : ∀ u, ξ u x = ξ 0 x) (s t : ℝ) :
    hξ.grayPartialDiffeomorph s t x = x := by
  rw [grayPartialDiffeomorph_apply]
  exact timeDependentFlowOf_eq_self_of_forall_eq_zero
    (hξ.contMDiff_distributionGrayVectorField.of_le (by simp))
    (hξ.distributionGrayVectorField_eq_zero_of_forall_eq hx) s t

/-- **Gray's partial isotopy induces the identity on the contact line where a defining family does
not move.** Let `α` be a local defining family of `ξ` near every time, on an open set `U ∋ x`, whose
value at `x` does not depend on the time. Then Gray's partial isotopy from `s` to `t`, which fixes
`x`, has a differential at `x` inducing the identity on the contact line `T_x M ⧸ ξ_s x`: it
preserves the value of `α_s` at `x`. -/
theorem mkQ_mfderiv_grayPartialDiffeomorph {U : Opens M} {x : M} (hxU : x ∈ U)
    {α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1} (hα : ∀ t, IsLocalContactFormFamily ξ U α t)
    (hx : ∀ u, (SmoothForm.mpullback (Prod.mk u) (contMDiff_const.prodMk contMDiff_id) α).val
        ⟨x, hxU⟩ =
      (SmoothForm.mpullback (Prod.mk 0) (contMDiff_const.prodMk contMDiff_id) α).val ⟨x, hxU⟩)
    (s t : ℝ) (v : TangentSpace I x) :
    (ξ s x).mkQ (mfderiv I I (hξ.grayPartialDiffeomorph s t) x v) = (ξ s x).mkQ v := by
  set y : U := ⟨x, hxU⟩
  have hc (u : ℝ) := (hα u).isContactForm
  -- On `U`, the Gray vector field of `ξ` is the Gray vector field of `α`, at all times.
  have hZ : (fun u (z : U) ↦ distributionGrayVectorField ξ u z) = α.grayVectorField :=
    funext fun u ↦ funext fun z ↦ ((hα u).grayVectorField_eq_distributionGrayVectorField z).symm
  -- The flow of the Gray vector field of `α` is defined at `y` from `s` up to `t`.
  have hdom : ((s, t), y) ∈ timeDependentFlowDomain (I := I) (M := U)
      (fun u (z : U) ↦ distributionGrayVectorField ξ u z) := by
    rw [hZ]
    exact (SmoothForm.mem_grayPartialDiffeomorph_source_iff hc).1
      (SmoothForm.mem_grayPartialDiffeomorph_source hc
        (SmoothForm.kerDistribution_eq_of_forall_apply_eq hx) s t)
  -- So the differential at `x` of the flow on `M` is that of the flow of `α` on `U`, which
  -- preserves the value of `α_0` at `x`.
  have hd : mfderiv I I (timeDependentFlowOf (distributionGrayVectorField ξ) s t) x v =
      mfderiv I I (timeDependentFlowOf α.grayVectorField s t) y v := by
    have h := mfderiv_timeDependentFlowOf_restrict_opens_apply
      (hξ.contMDiff_distributionGrayVectorField.of_le (by simp)) hdom v
    rwa [hZ] at h
  have hpres :=
    SmoothForm.apply_mfderiv_timeDependentFlowOf_grayVectorField_of_forall_apply_eq hc hx s t v
  refine (Submodule.Quotient.eq (ξ s x)).2 (((hα s).mem_kerDistribution_iff (z := y)).1
    (SmoothForm.mem_kerDistribution.2 ?_))
  rw [coe_grayPartialDiffeomorph, hx s, hd]
  -- A one-form is linear in its argument. The tangent spaces of `U` at `y` and of `M` at `x` are
  -- both the model space `E`, which is how `hpres`, stated in `U`, closes the goal in `M`.
  exact (ContinuousAlternatingMap.map_vecCons_sub _ _ _ ![]).trans (sub_eq_zero.2 hpres)

/-- **Relative Gray stability for contact structures.** Let `ξ_t` be a smooth family of contact
structures on a boundaryless manifold, and let `K` be a set of points at each of which the contact
hyperplane `ξ_t` is the same for all times. Then for all times `s` and `t` there is a smooth partial
diffeomorphism `φ` of `M`, whose source and target are open neighbourhoods of `K`, which fixes
every point of `K` and whose differential carries `ξ_s` onto `ξ_t` at every point of its source.
It is Gray's partial isotopy `TauCeti.IsContactDistributionFamily.grayPartialDiffeomorph`.
Neither `K` nor `M` need be compact, `K` need not be closed, and no global defining form or
coorientation of `ξ` is needed. -/
theorem exists_partialDiffeomorph_map_mfderiv_eq {K : Set M} (hK : ∀ x ∈ K, ∀ u, ξ u x = ξ 0 x)
    (s t : ℝ) :
    ∃ φ : PartialDiffeomorph I I M M ∞, K ⊆ φ.source ∧ K ⊆ φ.target ∧ (∀ x ∈ K, φ x = x) ∧
      ∀ x ∈ φ.source, (ξ s x).map (mfderiv I I φ x).toLinearMap = ξ t (φ x) :=
  ⟨hξ.grayPartialDiffeomorph s t, fun x hx ↦ hξ.mem_grayPartialDiffeomorph_source (hK x hx) s t,
    fun x hx ↦ hξ.mem_grayPartialDiffeomorph_target (hK x hx) s t,
    fun x hx ↦ hξ.grayPartialDiffeomorph_apply_eq_self (hK x hx) s t,
    fun _ hx ↦ hξ.map_mfderiv_grayPartialDiffeomorph hx⟩

/-! ### Gray's isotopy on a compact manifold -/

variable [CompactSpace M]

/-- On a compact manifold, the Gray vector field of a smooth family of contact structures has a
complete suspension: its time-dependent flow is defined for all times. -/
theorem isCompleteVectorField_timeDependentSuspensionField_distributionGrayVectorField :
    IsCompleteVectorField (timeDependentSuspensionField (distributionGrayVectorField ξ)) :=
  isCompleteVectorField_timeDependentSuspensionField
    (hξ.contMDiff_distributionGrayVectorField.of_le (by simp)) isCompact_univ (by simp)

/-- **Gray's isotopy** of a smooth family of contact structures on a compact manifold without
boundary: the time-dependent flow of its Gray vector field from time `s` to time `t`, as a
diffeomorphism. It carries `ξ_s` onto `ξ_t`
(`TauCeti.IsContactDistributionFamily.map_mfderiv_grayDiffeomorph`). -/
def grayDiffeomorph (s t : ℝ) : M ≃ₘ⟮I, I⟯ M :=
  timeDependentFlowDiffeomorph
    hξ.isCompleteVectorField_timeDependentSuspensionField_distributionGrayVectorField le_top
    hξ.contMDiff_distributionGrayVectorField s t

/-- Gray's isotopy is the time-dependent flow of the Gray vector field. -/
theorem grayDiffeomorph_apply (s t : ℝ) (x : M) :
    hξ.grayDiffeomorph s t x = timeDependentFlowOf (distributionGrayVectorField ξ) s t x :=
  timeDependentFlowDiffeomorph_apply _ _ _ s t x

/-- As a function, Gray's isotopy is the time-dependent flow of the Gray vector field. -/
theorem coe_grayDiffeomorph (s t : ℝ) :
    ⇑(hξ.grayDiffeomorph s t) = timeDependentFlowOf (distributionGrayVectorField ξ) s t :=
  funext (hξ.grayDiffeomorph_apply s t)

/-- The inverse of Gray's isotopy from `s` to `t` is Gray's isotopy from `t` to `s`. -/
@[simp]
theorem grayDiffeomorph_symm_apply (s t : ℝ) (x : M) :
    (hξ.grayDiffeomorph s t).symm x = hξ.grayDiffeomorph t s x :=
  (timeDependentFlowDiffeomorph_symm_apply _ _ _ s t x).trans (hξ.grayDiffeomorph_apply t s x).symm

/-- Gray's isotopy from a time to itself is the identity. -/
@[simp]
theorem grayDiffeomorph_self (s : ℝ) (x : M) : hξ.grayDiffeomorph s s x = x := by
  rw [grayDiffeomorph_apply, timeDependentFlowOf_self]

/-- Gray's isotopy composes: flowing from `r` to `s` and then from `s` to `t` is flowing from `r`
to `t`. -/
@[simp]
theorem grayDiffeomorph_grayDiffeomorph (r s t : ℝ) (x : M) :
    hξ.grayDiffeomorph s t (hξ.grayDiffeomorph r s x) = hξ.grayDiffeomorph r t x := by
  simp only [grayDiffeomorph_apply]
  exact timeDependentFlowOf_trans
    hξ.isCompleteVectorField_timeDependentSuspensionField_distributionGrayVectorField
    (hξ.contMDiff_distributionGrayVectorField.of_le (by simp)) r s t x

/-- Gray's isotopy depends smoothly on the initial time, the final time and the point. -/
theorem contMDiff_grayDiffeomorph :
    ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞
      (fun p : (ℝ × ℝ) × M ↦ hξ.grayDiffeomorph p.1.1 p.1.2 p.2) := by
  simp only [grayDiffeomorph_apply]
  exact contMDiff_timeDependentFlowOf
    hξ.isCompleteVectorField_timeDependentSuspensionField_distributionGrayVectorField le_top
    hξ.contMDiff_distributionGrayVectorField

/-- **Gray's stability theorem on a compact manifold.** On a compact manifold without boundary,
Gray's isotopy of a smooth family of contact structures carries `ξ_s` onto `ξ_t` at every point:
it is a contactomorphism from `ξ_s` to `ξ_t`. -/
theorem map_mfderiv_grayDiffeomorph (s t : ℝ) (x : M) :
    (ξ s x).map (mfderiv I I (hξ.grayDiffeomorph s t) x).toLinearMap =
      ξ t (hξ.grayDiffeomorph s t x) := by
  rw [coe_grayDiffeomorph]
  exact hξ.map_mfderiv_timeDependentFlowOf ((timeDependentFlowDomain_eq_univ
    hξ.isCompleteVectorField_timeDependentSuspensionField_distributionGrayVectorField).symm ▸
      mem_univ _)

/-- Gray's isotopy fixes every point at which the contact hyperplane `ξ_u` is the same for all
times. -/
theorem grayDiffeomorph_apply_eq_self {x : M} (hx : ∀ u, ξ u x = ξ 0 x) (s t : ℝ) :
    hξ.grayDiffeomorph s t x = x := by
  rw [grayDiffeomorph_apply]
  exact timeDependentFlowOf_eq_self_of_forall_eq_zero
    (hξ.contMDiff_distributionGrayVectorField.of_le (by simp))
    (hξ.distributionGrayVectorField_eq_zero_of_forall_eq hx) s t

/-- **Gray's stability theorem for contact structures.** On a compact boundaryless manifold, a
smooth family of contact structures `ξ_t` is carried along by an isotopy: there are diffeomorphisms
`φ_{s,t}`, jointly smooth in both times and the point, with `φ_{s,s} = id`, whose differentials
carry `ξ_s` onto `ξ_t`. It is Gray's isotopy `TauCeti.IsContactDistributionFamily.grayDiffeomorph`.
No global defining form or coorientation of `ξ` is needed. -/
theorem exists_diffeomorph_map_mfderiv_eq :
    ∃ φ : ℝ → ℝ → M ≃ₘ⟮I, I⟯ M,
      ContMDiff ((𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)).prod I) I ∞ (fun p : (ℝ × ℝ) × M ↦ φ p.1.1 p.1.2 p.2) ∧
        (∀ s x, φ s s x = x) ∧
        ∀ s t x, (ξ s x).map (mfderiv I I (φ s t) x).toLinearMap = ξ t (φ s t x) :=
  ⟨hξ.grayDiffeomorph, hξ.contMDiff_grayDiffeomorph, hξ.grayDiffeomorph_self,
    hξ.map_mfderiv_grayDiffeomorph⟩

end IsContactDistributionFamily

/-! ### Relative Gray stability for families which are contact on `[0, 1]` -/

section Interval

variable {X Y : ℝ → (x : M) → TangentSpace I x} {B B' : Set M}

/-- **The flow of a field which is the Gray vector field along a trajectory.** Let `X` be a smooth
time-dependent vector field which, near every time `t ∈ [0, 1]` and every point of a set `B`, is
the Gray vector field of `ξ`, where `ξ` has local defining families. Along a trajectory of `X` from
time `0` which stays in `B` at the times of `[0, 1]`, the flow of `X` carries `ξ_0` onto `ξ_t`. -/
private theorem map_mfderiv_timeDependentFlowOf_of_eventuallyEq
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hXB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ B,
      (∃ U : Opens M, x ∈ U ∧
        ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1, IsLocalContactFormFamily ξ U α t) ∧
      ∀ᶠ q : ℝ × M in 𝓝 (t, x), X q.1 q.2 = distributionGrayVectorField ξ q.1 q.2)
    {x : M} (hx : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((0, t), x) ∈ timeDependentFlowDomain X ∧
      timeDependentFlowOf X 0 t x ∈ B)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (ξ 0 x).map (mfderiv I I (timeDependentFlowOf X 0 t) x).toLinearMap =
      ξ t (timeDependentFlowOf X 0 t x) :=
  map_mfderiv_timeDependentFlowOf_eq_of_eventually_of_mem (hX.of_le (by simp))
    Set.ordConnected_Icc (A := (Set.univ : Set ℝ) ×ˢ B)
    (fun u₀ hu₀ y₀ hy₀ ↦ by
      obtain ⟨⟨U, hy₀U, α, hα⟩, hXu⟩ := hXB u₀ hu₀ y₀ hy₀.2
      exact eventually_mfderiv_timeDependentFlowOf_mem_of_eventuallyEq hX hy₀U hα hXu)
    ⟨le_rfl, zero_le_one⟩ ht (fun u hu _ ↦ ⟨trivial, (hx u hu).2⟩) (hx t ht).1

omit [T2Space M] in
/-- **A field which is the Gray vector field vanishes where the hyperplanes do not move.** If `X`
is, near the times of `[0, 1]` and the points of `B`, the Gray vector field of `ξ`, then `X`
vanishes at the times of `[0, 1]` at every point of `B` at which `ξ_t` agrees with `ξ_0` for
`t ∈ [0, 1]`. -/
private theorem eq_zero_of_eventuallyEq_distributionGrayVectorField {x : M}
    (hXB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ B,
      (∃ U : Opens M, x ∈ U ∧
        ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1, IsLocalContactFormFamily ξ U α t) ∧
      ∀ᶠ q : ℝ × M in 𝓝 (t, x), X q.1 q.2 = distributionGrayVectorField ξ q.1 q.2)
    (hxB : x ∈ B) (hagree : ∀ t ∈ Set.Icc (0 : ℝ) 1, ξ t x = ξ 0 x) {u : ℝ}
    (hu : u ∈ Set.Icc (0 : ℝ) 1) : X u x = 0 := by
  obtain ⟨⟨U, hxU, α, hα⟩, hXu⟩ := hXB u hu x hxB
  rw [hXu.self_of_nhds]
  refine hα.distributionGrayVectorField_eq_zero_of_nhdsWithin hxU
    (uniqueDiffOn_Icc_zero_one u hu) ?_
  filter_upwards [self_mem_nhdsWithin] with v hv
  rw [hagree v hv, hagree u hu]

/-- **Two fields which are the Gray vector field have the same trajectories.** Let `X` and `Y` be
smooth time-dependent vector fields which are the Gray vector field of `ξ` near the times of
`[0, 1]` and the points of `B`, respectively `B'`. If a trajectory of `X` from time `0` staying in
`B` and a trajectory of `Y` from time `0` staying in `B'` meet at one time of `[0, 1]`, they agree
at all times of `[0, 1]`. -/
private theorem timeDependentFlowOf_eq_of_eventuallyEq_distributionGrayVectorField
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I M)))
    (hXB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ B,
      ∀ᶠ q : ℝ × M in 𝓝 (t, x), X q.1 q.2 = distributionGrayVectorField ξ q.1 q.2)
    (hYB : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ B',
      ∀ᶠ q : ℝ × M in 𝓝 (t, x), Y q.1 q.2 = distributionGrayVectorField ξ q.1 q.2)
    {z w : M} (hz : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((0, t), z) ∈ timeDependentFlowDomain X ∧
      timeDependentFlowOf X 0 t z ∈ B)
    (hw : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((0, t), w) ∈ timeDependentFlowDomain Y ∧
      timeDependentFlowOf Y 0 t w ∈ B')
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc (0 : ℝ) 1)
    (h₀ : timeDependentFlowOf X 0 t₀ z = timeDependentFlowOf Y 0 t₀ w) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    timeDependentFlowOf X 0 t z = timeDependentFlowOf Y 0 t w := by
  refine timeDependentFlowOf_eq_timeDependentFlowOf_of_eventuallyEq (hX.of_le (by simp))
    (hY.of_le (by simp)) isPreconnected_Icc (fun u hu ↦ (hz u hu).1) (fun u hu ↦ (hw u hu).1)
    (fun u hu he ↦ ?_) ht₀ h₀ t ht
  -- Where the trajectories meet, both fields are the Gray vector field.
  filter_upwards [hXB u hu _ (hz u hu).2, hYB u hu _ (he ▸ (hw u hu).2)] with q hq hq'
  rw [hq, hq']

/-- **Gluing time maps of flows with common trajectories.** Let `X x₀`, for `x₀` in a set `K`, be
smooth time-dependent vector fields, and let `W x₀` be open sets from which the flow of `X x₀` from
time `0` is defined at all times of `[0, 1]`. Suppose that a trajectory of `X x₀` from `W x₀` and a
trajectory of `X y₀` from `W y₀` which meet at one time of `[0, 1]` agree at all times of `[0, 1]`.
Then the time maps of these flows glue to a smooth map `φ` on `[0, 1] × ⋃_{x₀ ∈ K} W x₀` with
`φ_0 = id`, whose time maps are injective local diffeomorphisms there, and which near each point of
`W x₀` is the time map of the flow of `X x₀`. -/
private theorem exists_eventuallyEq_timeDependentFlowOf_of_forall_eq {K : Set M}
    {X : M → ℝ → (x : M) → TangentSpace I x}
    (hX : ∀ x₀, ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
      (fun p : ℝ × M ↦ (⟨p.2, X x₀ p.1 p.2⟩ : TangentBundle I M)))
    {W : M → Set M} (hWo : ∀ x₀, IsOpen (W x₀))
    (hW : ∀ x₀, ∀ z ∈ W x₀, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ((0, t), z) ∈ timeDependentFlowDomain (X x₀))
    (hagr : ∀ x₀ ∈ K, ∀ y₀ ∈ K, ∀ z ∈ W x₀, ∀ w ∈ W y₀, ∀ t₀ ∈ Set.Icc (0 : ℝ) 1,
      timeDependentFlowOf (X x₀) 0 t₀ z = timeDependentFlowOf (X y₀) 0 t₀ w →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        timeDependentFlowOf (X x₀) 0 t z = timeDependentFlowOf (X y₀) 0 t w) :
    ∃ φ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry φ)
        (Set.Icc 0 1 ×ˢ ⋃ x₀ ∈ K, W x₀) ∧
      (∀ x ∈ ⋃ x₀ ∈ K, W x₀, φ 0 x = x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLocalDiffeomorphOn I I ∞ (φ t) (⋃ x₀ ∈ K, W x₀) ∧
        Set.InjOn (φ t) (⋃ x₀ ∈ K, W x₀)) ∧
      ∀ x₀ ∈ K, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ W x₀,
        φ t =ᶠ[𝓝 z] timeDependentFlowOf (X x₀) 0 t := by
  classical
  -- At a point `z` of `⋃_{x₀ ∈ K} W x₀`, flow along the field of a chosen `x₀` with `z ∈ W x₀`.
  set c : M → M := fun z ↦ if h : ∃ x₀ ∈ K, z ∈ W x₀ then h.choose else z
  have hc (z : M) (hz : z ∈ ⋃ x₀ ∈ K, W x₀) : c z ∈ K ∧ z ∈ W (c z) := by
    have h : ∃ x₀ ∈ K, z ∈ W x₀ := by simpa using hz
    have hcz : c z = h.choose := by simp only [c, h, ↓reduceDIte]
    rw [hcz]
    exact h.choose_spec
  set φ : ℝ → M → M := fun t z ↦ timeDependentFlowOf (X (c z)) 0 t z
  have hφ (x₀ : M) (hx₀ : x₀ ∈ K) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : M) (hz : z ∈ W x₀) :
      φ t z = timeDependentFlowOf (X x₀) 0 t z :=
    hagr _ (hc z (Set.mem_biUnion hx₀ hz)).1 x₀ hx₀ z (hc z (Set.mem_biUnion hx₀ hz)).2 z hz 0
      ⟨le_rfl, zero_le_one⟩ (by rw [timeDependentFlowOf_self, timeDependentFlowOf_self]) t ht
  have hφe (x₀ : M) (hx₀ : x₀ ∈ K) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) (z : M)
      (hz : z ∈ W x₀) : φ t =ᶠ[𝓝 z] timeDependentFlowOf (X x₀) 0 t :=
    Filter.eventually_of_mem ((hWo x₀).mem_nhds hz) (hφ x₀ hx₀ t ht)
  refine ⟨φ, contMDiffOn_of_locally_contMDiffOn fun p hp ↦ ?_,
    fun z _ ↦ timeDependentFlowOf_self _ 0 z, fun t ht ↦ ⟨fun z ↦ ?_, ?_⟩, hφe⟩
  · -- Smoothness, from the joint smoothness of the flow of each `X x₀` on its domain.
    obtain ⟨x₀, hx₀, hpW⟩ := Set.mem_iUnion₂.1 hp.2
    refine ⟨Set.univ ×ˢ W x₀, isOpen_univ.prod (hWo x₀), ⟨trivial, hpW⟩, ?_⟩
    have hs := (contMDiffOn_timeDependentFlowOf le_top (hX x₀)).comp
      ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd).contMDiffOn
      (s := (Set.Icc 0 1 ×ˢ ⋃ x₀ ∈ K, W x₀) ∩ Set.univ ×ˢ W x₀)
      fun q hq ↦ hW x₀ q.2 hq.2.2 q.1 hq.1.1
    exact hs.congr fun q hq ↦ hφ x₀ hx₀ q.1 hq.1.1 q.2 hq.2.2
  · -- Local diffeomorphism: near `z`, `φ_t` is a time map of the flow of one field.
    obtain ⟨x₀, hx₀, hzW⟩ := Set.mem_iUnion₂.1 z.property
    exact (isLocalDiffeomorphAt_timeDependentFlowOf le_top (hX x₀) (hW x₀ z hzW t ht))
      |>.congr_of_eventuallyEq (hφe x₀ hx₀ t ht z hzW)
  · -- Injectivity: two trajectories meeting at time `t` agree at time `0`.
    intro z hz w hw hzw
    obtain ⟨x₀, hx₀, hzW⟩ := Set.mem_iUnion₂.1 hz
    obtain ⟨y₀, hy₀, hwW⟩ := Set.mem_iUnion₂.1 hw
    rw [hφ x₀ hx₀ t ht z hzW, hφ y₀ hy₀ t ht w hwW] at hzw
    simpa only [timeDependentFlowOf_self] using
      hagr x₀ hx₀ y₀ hy₀ z hzW w hwW t ht hzw 0 ⟨le_rfl, zero_le_one⟩

variable (hsmooth : IsContMDiffDistribution (𝓘(ℝ, ℝ).prod I) ∞ (Module.finrank ℝ E - 1)
    (fun p : ℝ × M ↦ (ξ p.1 p.2).map (LinearMap.inr ℝ ℝ E)))
  (hcontact : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsContactDistribution I ∞ (ξ t))
include hsmooth hcontact

/-- **A Gray vector field cut off near a point.** For jointly smooth hyperplane fields `ξ_t` which
are contact structures for `t ∈ [0, 1]`, and a point `x₀`, there are a smooth time-dependent vector
field `X` on `M` and an open set `B ∋ x₀` such that near every time `t ∈ [0, 1]` and every point
`x ∈ B`, `X` is the Gray vector field of `ξ`, and `ξ` has a local defining family near `t` on an
open set containing `x`. It is the Gray vector field multiplied by `a(t) b(x)`, for a smooth
function `a` which is `1` near `[0, 1]` and a smooth bump function `b` at `x₀`, supported where `ξ`
has local defining families. -/
private theorem exists_contMDiff_eventuallyEq_distributionGrayVectorField (x₀ : M) :
    ∃ X : ℝ → (x : M) → TangentSpace I x,
      ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent ∞
        (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) ∧
      ∃ B : Set M, IsOpen B ∧ x₀ ∈ B ∧ ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ B,
        (∃ U : Opens M, x ∈ U ∧
          ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1, IsLocalContactFormFamily ξ U α t) ∧
        ∀ᶠ q : ℝ × M in 𝓝 (t, x), X q.1 q.2 = distributionGrayVectorField ξ q.1 q.2 := by
  -- `Ω`: the open set of times and points near which `ξ` has a local defining family.
  set Ω : Set (ℝ × M) := {p | ∃ U : Opens M, p.2 ∈ U ∧
    ∃ α : SmoothForm (𝓘(ℝ, ℝ).prod I) (ℝ × U) ℝ 1, IsLocalContactFormFamily ξ U α p.1}
  have hΩo : IsOpen Ω := by
    refine isOpen_iff_mem_nhds.2 fun p ⟨U, hpU, α, hα⟩ ↦ ?_
    filter_upwards [prod_mem_nhds (isLocalContactFormFamily_iff.1 hα).eventually_nhds
      (U.isOpen.mem_nhds hpU)] with q hq
    exact ⟨U, hq.2, α, isLocalContactFormFamily_iff.2 hq.1⟩
  have hCΩ (p : ℝ × M) (hp : p.1 ∈ Set.Icc (0 : ℝ) 1) : p ∈ Ω := by
    obtain ⟨U, hpU, α, hα⟩ := hsmooth.exists_isLocalContactFormFamily (hcontact p.1 hp) p.2
    exact ⟨U, hpU, α, hα.self_of_nhds⟩
  -- A product neighbourhood `u × v` of `[0, 1] × {x₀}` inside `Ω`.
  obtain ⟨u, v, hu, hv, hIu, hx₀v, huvΩ⟩ := generalized_tube_lemma isCompact_Icc
    isCompact_singleton hΩo fun p hp ↦ hCΩ p hp.1
  -- A smooth cutoff `a` in time, equal to `1` on an open `W ⊇ [0, 1]` and supported in `u`.
  obtain ⟨W, hWo, hIW, hWu⟩ := normal_exists_closure_subset isClosed_Icc hu hIu
  obtain ⟨a, ha, -, hau, ha1⟩ :=
    isClosed_closure.exists_contMDiff_tsupport_subset_eq_one_iff (I := 𝓘(ℝ, ℝ)) hu hWu
  -- A smooth bump function `b` at `x₀`, supported in `v` and equal to `1` on an open `B ∋ x₀`.
  obtain ⟨b, -, hbv⟩ :=
    (SmoothBumpFunction.nhds_basis_tsupport (I := I) x₀).mem_iff.1 (hv.mem_nhds (hx₀v rfl))
  set ρ : ℝ × M → ℝ := fun p ↦ a p.1 * b p.2
  have hρ : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ) ∞ ρ :=
    (ha.comp contMDiff_fst).mul (b.contMDiff.comp contMDiff_snd)
  have hsupp : Function.support ρ ⊆ tsupport a ×ˢ tsupport b := fun p hp ↦
    ⟨subset_tsupport _ (left_ne_zero_of_mul hp), subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have hρΩ : tsupport ρ ⊆ Ω :=
    (closure_minimal hsupp ((isClosed_tsupport _).prod (isClosed_tsupport _))).trans
      ((Set.prod_mono hau hbv).trans huvΩ)
  refine ⟨fun t x ↦ ρ (t, x) • distributionGrayVectorField ξ t x, fun p ↦ ?_,
    interior {x | b x = 1}, isOpen_interior, mem_interior_iff_mem_nhds.2 b.eventuallyEq_one,
    fun t ht x hx ↦ ⟨hCΩ (t, x) ht, ?_⟩⟩
  · by_cases hp : p ∈ Ω
    · obtain ⟨U, hpU, α, hα⟩ := hp
      exact (hρ p).smul_totalSpace (hα.contMDiffAt_distributionGrayVectorField hpU)
    · -- Off `Ω`, `ρ` vanishes near `p`, and the field is the zero section there.
      refine ((Bundle.contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_snd p)
        |>.congr_of_eventuallyEq ?_
      filter_upwards [notMem_tsupport_iff_eventuallyEq.1 fun h ↦ hp (hρΩ h)] with q hq
      simp [hq, Bundle.zeroSection]
  · -- Near `(t, x)`, both cutoffs are `1`.
    filter_upwards [prod_mem_nhds (hWo.mem_nhds (hIW ht)) (isOpen_interior.mem_nhds hx)] with q hq
    have hb1 : b q.2 = 1 := interior_subset hq.2
    simp [ρ, (ha1 q.1).1 (subset_closure hq.1), hb1]

/-- **Relative Gray stability for jointly smooth hyperplane fields which are contact on
`[0, 1]`.** Let `ξ_t`, `t ∈ ℝ`, be hyperplane fields on a Hausdorff manifold `M` modelled on a
boundaryless model `I` (`[I.Boundaryless]`, stronger than `BoundarylessManifold I M`), jointly
smooth in the sense that the subspaces `0 × ξ_t(x)` form a smooth distribution on `ℝ × M` of
rank `dim M - 1`, such that `ξ_t` is a contact structure for every `t ∈ [0, 1]`, and let `K`
be a set of points at which `ξ_t` agrees with `ξ_0` for every `t ∈ [0, 1]`. Then there are an
open set `V ⊇ K` and a smooth map `φ : [0, 1] × V → M` with `φ_0 = id`, fixing `K` at all times
`t ∈ [0, 1]`, each `φ_t` an injective local diffeomorphism on `V` (so a diffeomorphism of `V` onto
an open subset of `M`), whose differentials carry `ξ_0` onto `ξ_t`.

Nothing is assumed at times outside `[0, 1]`, neither `K` nor `M` need be compact, `M` need not be
second countable or paracompact, `K` need not be closed, and no global defining form or
coorientation is needed. -/
theorem exists_relative_isotopy_map_mfderiv_eq {K : Set M}
    (hagree : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, ξ t x = ξ 0 x) :
    ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ ∃ φ : ℝ → M → M,
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) I ∞ (Function.uncurry φ) (Set.Icc 0 1 ×ˢ V) ∧
      (∀ x ∈ V, φ 0 x = x) ∧ (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ K, φ t x = x) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsLocalDiffeomorphOn I I ∞ (φ t) V ∧ Set.InjOn (φ t) V) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ V,
        ξ t (φ t x) = (ξ 0 x).map (mfderiv I I (φ t) x).toLinearMap := by
  -- Near each point `x₀`, a smooth field `X x₀` which is the Gray vector field on `[0, 1] × B x₀`.
  choose X hX B hBo hxB hXB using
    exists_contMDiff_eventuallyEq_distributionGrayVectorField hsmooth hcontact
  -- `W x₀`: the points whose trajectory under `X x₀` from time `0` is defined and stays in `B x₀`
  -- at the times of `[0, 1]`, open by compactness of `[0, 1]`. These sets cover `K`.
  set W : M → Set M := fun x₀ ↦ {x | ∀ t ∈ Set.Icc (0 : ℝ) 1,
    ((0, t), x) ∈ timeDependentFlowDomain (X x₀) ∧ timeDependentFlowOf (X x₀) 0 t x ∈ B x₀}
  have hWo (x₀ : M) : IsOpen (W x₀) := by
    simpa only [Set.mem_prod, Set.mem_univ, true_and] using
      isOpen_setOf_forall_timeDependentFlowOf_mem ((hX x₀).of_le (by simp)) isCompact_Icc
        (isOpen_univ.prod (hBo x₀)) 0
  have hK (x : M) (hx : x ∈ K) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      ((0, t), x) ∈ timeDependentFlowDomain (X x) ∧ timeDependentFlowOf (X x) 0 t x = x := by
    have h0 (u : ℝ) (hu : u ∈ Set.uIcc 0 t) : X x u x = 0 :=
      eq_zero_of_eventuallyEq_distributionGrayVectorField (hXB x) (hxB x)
        (fun s hs ↦ hagree s hs x hx) (Set.Icc_subset_Icc_right ht.2 (Set.uIcc_of_le ht.1 ▸ hu))
    exact ⟨mem_timeDependentFlowDomain_of_forall_mem_uIcc_eq_zero ((hX x).of_le (by simp)) 0 t h0,
      timeDependentFlowOf_eq_self_of_forall_mem_uIcc_eq_zero ((hX x).of_le (by simp)) 0 t h0⟩
  have hKW (x : M) (hx : x ∈ K) : x ∈ W x := fun t ht ↦ ⟨(hK x hx t ht).1, by
    rw [(hK x hx t ht).2]
    exact hxB x⟩
  -- Trajectories through `W x₀` and `W y₀` which meet once agree, so the flows glue.
  obtain ⟨φ, hφs, hφ0, hφd, hφe⟩ := exists_eventuallyEq_timeDependentFlowOf_of_forall_eq hX hWo
    (fun x₀ z hz t ht ↦ (hz t ht).1) fun x₀ _ y₀ _ z hz w hw t₀ ht₀ h₀ t ht ↦
      timeDependentFlowOf_eq_of_eventuallyEq_distributionGrayVectorField (hX x₀) (hX y₀)
        (fun s hs x hx ↦ (hXB x₀ s hs x hx).2) (fun s hs x hx ↦ (hXB y₀ s hs x hx).2) hz hw ht₀
        h₀ ht
  refine ⟨_, isOpen_biUnion fun x₀ _ ↦ hWo x₀, fun x hx ↦ Set.mem_biUnion hx (hKW x hx), φ, hφs,
    hφ0, fun t ht x hx ↦ ?_, hφd, fun t ht z hz ↦ ?_⟩
  · -- `φ` fixes `K`, where the fields vanish.
    rw [(hφe x hx t ht x (hKW x hx)).self_of_nhds, (hK x hx t ht).2]
  · -- The flow carries `ξ_0` onto `ξ_t`, since along these trajectories it is the flow of the
    -- Gray vector field.
    obtain ⟨x₀, hx₀, hzW⟩ := Set.mem_iUnion₂.1 hz
    have hm : mfderiv I I (φ t) z = mfderiv I I (timeDependentFlowOf (X x₀) 0 t) z :=
      ((mdifferentiableAt_timeDependentFlowOf ((hX x₀).of_le (by simp)) (hzW t ht).1).hasMFDerivAt
        |>.congr_of_eventuallyEq (hφe x₀ hx₀ t ht z hzW)).mfderiv
    rw [hm, (hφe x₀ hx₀ t ht z hzW).self_of_nhds]
    exact (map_mfderiv_timeDependentFlowOf_of_eventuallyEq (hX x₀) (hXB x₀) hzW ht).symm

end Interval

end TauCeti

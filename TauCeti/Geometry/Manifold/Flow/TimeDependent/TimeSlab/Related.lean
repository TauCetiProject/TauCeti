/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.TimeSlab
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.Flow.TimeDependent.Related
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic

/-!
# Naturality and restriction of time-dependent flows on open time slabs

Let `X` be a time-dependent vector field on `J × M` and `Y` one on `K × M'`, for open sets of
times `J ≤ K`, and let `f : M → M'` be a differentiable map relating them at every time of `J`:
`df_x (X u x) = Y u (f x)`. The map `(u, x) ↦ (u, f x)` then relates the suspensions of `X` and
`Y`. Thus the flow of `Y` is defined wherever that of `X` is defined, with no regularity
assumptions on either field (`MDifferentiable.mem_timeDependentFlowDomainOn_of_le`).

If `Y` is jointly `C¹` at the points `(u, f x)` with `u ∈ J`, and `M'` is a Hausdorff `C¹` manifold,
the flows agree on the source domain (`MDifferentiable.apply_timeDependentFlowOn_of_le`) and
outside both domains (`MDifferentiable.apply_timeDependentFlowOn_of_mem_imp`):

`f (φ^X_{t,s} x) = φ^Y_{t,s} (f x)`.

No inverse of `f` is needed. Three cases are recorded separately:

* **Naturality**, for `J = K` (`MDifferentiable.mem_timeDependentFlowDomainOn`,
  `MDifferentiable.apply_timeDependentFlowOn`): a map relating two fields intertwines their flows,
  so for instance a symmetry of the field commutes with every time map of its flow.
* **Restriction in time** (`TauCeti.timeDependentFlowOn_comp_inclusion_of_uIcc_subset`):
  the restricted field `X ∘ Opens.inclusion` on `J ≤ K` has the same flow as `X` for times joined
  by an interval in `J`. Its domain is exactly the part of the domain of `X` over such pairs of
  times (`TauCeti.mem_timeDependentFlowDomainOn_comp_inclusion_iff`), since the flow over `J`
  cannot cross a gap of `J`.
* **Restriction in space**, for the inclusion of an open set `U ⊆ M`
  (`TauCeti.timeDependentFlowOn_restrict_opens`): the flow of the restriction of `X` to `U` is the
  flow of `X`, as long as it is defined.

For any autonomous field `v`, the open-slab flow over `J` is defined at `(t, s, x)` exactly
when `(t - s, x)` lies in the flow domain of `v` and the time segment from `s` to `t` lies in `J`
(`TauCeti.mem_timeDependentFlowDomainOn_const_iff`).

If `v` is `C¹` on a Hausdorff `C¹` manifold, the open-slab flow agrees with `flowOf v (t - s) x`
whenever the segment lies in `J`, even outside both flow domains
(`ContMDiff.timeDependentFlowOn_const_eq_flowOf_of_uIcc_subset`). Hence the flows agree everywhere
when `J` is order-connected (`ContMDiff.timeDependentFlowOn_const_eq_flowOf_of_ordConnected`).

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Springer GTM 218 (2013),
  Proposition 9.6 (naturality of integral curves) and Theorem 9.48 (time-dependent flows).
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff Topology

namespace MDifferentiable

open TauCeti

variable {E H M E' H' M' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {J K : Opens ℝ} {X : J → (x : M) → TangentSpace I x} {f : M → M'} {t s : J} {x : M}

/-- If `f` relates `X` to `Y` at every time of `J ≤ K`, then `(u, x) ↦ (u, f x)` relates the
suspension of `X` on `J × M` to that of `Y` on `K × M'`. -/
theorem mfderiv_prodMap_timeDependentSuspensionFieldOn (hf : MDifferentiable I I' f)
    (hJK : J ≤ K) {Y : K → (y : M') → TangentSpace I' y}
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y (Opens.inclusion hJK u) (f x)) (p : J × M) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I') (Prod.map (Opens.inclusion hJK) f) p
        (timeDependentSuspensionFieldOn X p) =
      timeDependentSuspensionFieldOn Y (Prod.map (Opens.inclusion hJK) f p) := by
  rw [mfderiv_prodMap ((contMDiff_inclusion hJK).mdifferentiableAt one_ne_zero) (hf p.2)]
  -- `ContinuousLinearMap.prodMap` acts componentwise by definition, so each component is the
  -- differential of the corresponding factor applied to the corresponding component.
  refine Prod.ext ?_ ?_
  · rw [timeDependentSuspensionFieldOn_fst]
    exact (Manifold.mfderiv_inclusion_apply hJK p.1 _).trans
      (timeDependentSuspensionFieldOn_fst X p)
  · rw [timeDependentSuspensionFieldOn_snd]
    exact (congrArg (mfderiv I I' f p.2) (timeDependentSuspensionFieldOn_snd X p)).trans
      (hXY p.1 p.2)

/-- **Related maps preserve the domain of open-slab flows.** Let `J ≤ K` be open sets of times and
`f` a differentiable map whose differential carries `X u` to `Y u` at every time `u` of `J`.
Wherever the open-slab flow of `X` from time `s` to time `t` is defined at `x`, the flow of `Y`
from `s` to `t` is defined at `f x`. No regularity of `X` or `Y` is needed. -/
theorem mem_timeDependentFlowDomainOn_of_le (hf : MDifferentiable I I' f) (hJK : J ≤ K)
    {Y : K → (y : M') → TangentSpace I' y}
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y (Opens.inclusion hJK u) (f x))
    (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    (Opens.inclusion hJK t, Opens.inclusion hJK s, f x) ∈ timeDependentFlowDomainOn Y := by
  rw [mem_timeDependentFlowDomainOn_iff, mem_flowDomain] at h ⊢
  exact (((contMDiff_inclusion hJK).mdifferentiable one_ne_zero).prodMap hf
    |>.maximalIntegralCurveInterval_subset
      (mfderiv_prodMap_timeDependentSuspensionFieldOn hf hJK hXY) (s, x)) h

/-- **Related maps preserve the domain of open-slab flows.** If a differentiable map `f` carries
`X u` to `Y u` at every time `u` of `J`, then wherever the open-slab flow of `X` from time `s` to
time `t` is defined at `x`, the flow of `Y` from `s` to `t` is defined at `f x`. -/
theorem mem_timeDependentFlowDomainOn (hf : MDifferentiable I I' f)
    {Y : J → (y : M') → TangentSpace I' y} (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    (t, s, f x) ∈ timeDependentFlowDomainOn Y :=
  hf.mem_timeDependentFlowDomainOn_of_le le_rfl hXY h

variable [T2Space M'] [IsManifold I' 1 M']

section Inclusion

variable {Y : K → (y : M') → TangentSpace I' y} (hf : MDifferentiable I I' f) (hJK : J ≤ K)
  (hY : ∀ u z, ContMDiffAt (𝓘(ℝ, ℝ).prod I') I'.tangent 1
    (fun p : K × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')) (Opens.inclusion hJK u, f z))
  (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y (Opens.inclusion hJK u) (f x))
include hf hY hXY

/-- A related map intertwines open-slab flows whenever target membership implies source
membership. This covers the fallback values when neither flow is defined. -/
theorem apply_timeDependentFlowOn_of_mem_imp
    (h : (Opens.inclusion hJK t, Opens.inclusion hJK s, f x) ∈ timeDependentFlowDomainOn Y →
      (t, s, x) ∈ timeDependentFlowDomainOn X) :
    f (timeDependentFlowOn X t s x) =
      timeDependentFlowOn Y (Opens.inclusion hJK t) (Opens.inclusion hJK s) (f x) := by
  rw [mem_timeDependentFlowDomainOn_iff, mem_timeDependentFlowDomainOn_iff] at h
  rw [timeDependentFlowOn_eq_snd_flowOf, timeDependentFlowOn_eq_snd_flowOf]
  exact congrArg Prod.snd
    ((((contMDiff_inclusion hJK).mdifferentiable one_ne_zero).prodMap hf).apply_flowOf_of_mem_imp
      (fun p ↦ (hY p.1 p.2).timeDependentSuspensionFieldOn)
      (hf.mfderiv_prodMap_timeDependentSuspensionFieldOn hJK hXY) h)

/-- **Open-slab flows of related fields are intertwined.** For `J ≤ K`, it suffices that `Y` be
jointly `C¹` at points `(u, f x)` with `u ∈ J`. -/
theorem apply_timeDependentFlowOn_of_le (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    f (timeDependentFlowOn X t s x) =
      timeDependentFlowOn Y (Opens.inclusion hJK t) (Opens.inclusion hJK s) (f x) :=
  hf.apply_timeDependentFlowOn_of_mem_imp hJK hY hXY fun _ ↦ h

end Inclusion

/-- **Naturality of open-slab flows.** If a differentiable map `f` carries `X u` to `Y u` at every
time `u` of `J`, with `Y` jointly `C¹` at each `(u, f x)`, then wherever the open-slab flow of `X`
from time `s` to time `t` is defined at `x`, `f (φ^X_{t,s} x) = φ^Y_{t,s} (f x)`. -/
theorem apply_timeDependentFlowOn (hf : MDifferentiable I I' f)
    {Y : J → (y : M') → TangentSpace I' y}
    (hY : ∀ u z, ContMDiffAt (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : J × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')) (u, f z))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    f (timeDependentFlowOn X t s x) = timeDependentFlowOn Y t s (f x) :=
  hf.apply_timeDependentFlowOn_of_le le_rfl hY hXY h

end MDifferentiable

section

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M]
  {J K : Opens ℝ} {t s : J} {x : M}

namespace TauCeti

/-! ### Restriction in time -/

omit [T2Space M] [IsManifold I 1 M] in
/-- **The domain of the flow over a smaller time slab.** For `J ≤ K` and a field `X` on `K × M`,
the open-slab flow of the restriction `X ∘ Opens.inclusion` to `J × M` runs from `s` to `t` at `x`
exactly when the flow of `X` does and every time between `s` and `t` lies in `J`. No regularity of
`X` is needed. -/
@[simp]
theorem mem_timeDependentFlowDomainOn_comp_inclusion_iff {X : K → (x : M) → TangentSpace I x}
    (hJK : J ≤ K) :
    (t, s, x) ∈ timeDependentFlowDomainOn (X ∘ Opens.inclusion hJK) ↔
      (Opens.inclusion hJK t, Opens.inclusion hJK s, x) ∈ timeDependentFlowDomainOn X ∧
        uIcc (s : ℝ) t ⊆ J := by
  refine ⟨fun h ↦ ⟨mdifferentiable_id.mem_timeDependentFlowDomainOn_of_le hJK
    (fun _ _ ↦ by simp) h, uIcc_subset_of_mem_timeDependentFlowDomainOn h⟩,
    fun ⟨h, hJ⟩ ↦ ?_⟩
  obtain ⟨Γ, α, β, hΓ, hΓ0, h0, ht, -⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq
      (mem_flowDomain.1 (mem_timeDependentFlowDomainOn_iff.1 h))
  -- The spatial part of an integral curve of the suspension of `X` through `(s, x)` solves the
  -- equation of the restriction while its clock stays in `J`.
  rw [show x = (Γ 0).2 by rw [hΓ0]]
  refine mem_timeDependentFlowDomainOn_of_hasMFDerivAt_sub (X := X ∘ Opens.inclusion hJK)
    (c := fun τ ↦ (Γ τ).2) (fun u hu ↦ ?_) h0 ht hJ
  have hclock : (Γ ((u : ℝ) - s)).1 = Opens.inclusion hJK u :=
    Subtype.ext ((coe_fst_of_isMIntegralCurveOn_timeDependentSuspensionFieldOn hΓ h0 hΓ0 hu).trans
      (add_sub_cancel _ _))
  have hd := ((hΓ _ hu).hasMFDerivAt (Ioo_mem_nhds hu.1 hu.2)).snd_curve
  rwa [timeDependentSuspensionFieldOn_snd, hclock] at hd

/-- **The flow over a smaller time slab is the flow of the field.** This holds even outside
both domains if the time segment lies in `J`. Only regularity over `J` is needed. -/
theorem timeDependentFlowOn_comp_inclusion_of_uIcc_subset
    {X : K → (x : M) → TangentSpace I x} (hJK : J ≤ K)
    (hX : ∀ u z, ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : K × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (Opens.inclusion hJK u, z))
    (hJ : uIcc (s : ℝ) t ⊆ J) :
    timeDependentFlowOn (X ∘ Opens.inclusion hJK) t s x =
      timeDependentFlowOn X (Opens.inclusion hJK t) (Opens.inclusion hJK s) x :=
  mdifferentiable_id.apply_timeDependentFlowOn_of_mem_imp hJK hX (fun _ _ ↦ by simp)
    fun h ↦ (mem_timeDependentFlowDomainOn_comp_inclusion_iff hJK).2 ⟨h, hJ⟩

/-! ### Restriction in space -/

variable {X : J → (x : M) → TangentSpace I x} {U : Opens M} {y : U}

omit [T2Space M] [IsManifold I 1 M] in
/-- Restriction to an open submanifold can only shrink the open-slab flow domain. -/
theorem mem_timeDependentFlowDomainOn_of_restrict_opens
    (h : (t, s, y) ∈ timeDependentFlowDomainOn (I := I) (M := U) (fun u z ↦ X u z)) :
    (t, s, (y : M)) ∈ timeDependentFlowDomainOn X :=
  (contMDiff_subtypeVal.mdifferentiable one_ne_zero).mem_timeDependentFlowDomainOn
    (fun _ z ↦ Manifold.mfderiv_subtype_val_apply z _) h

/-- **The flow of a restriction to an open submanifold is the ambient flow** wherever the
restricted flow is defined. Only regularity over `U` is needed. -/
theorem timeDependentFlowOn_restrict_opens
    (hX : ContMDiffOn (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (univ ×ˢ (U : Set M)))
    (h : (t, s, y) ∈ timeDependentFlowDomainOn (I := I) (M := U) (fun u z ↦ X u z)) :
    (timeDependentFlowOn (I := I) (M := U) (fun u z ↦ X u z) t s y : M) =
      timeDependentFlowOn X t s y :=
  (contMDiff_subtypeVal.mdifferentiable one_ne_zero).apply_timeDependentFlowOn
    (fun _ z ↦ hX.contMDiffAt (prod_mem_nhds Filter.univ_mem (U.isOpen.mem_nhds z.property)))
    (fun _ z ↦ Manifold.mfderiv_subtype_val_apply z _) h

/-! ### Time-independent fields -/

omit [T2Space M] [IsManifold I 1 M] in
/-- **The domain of the open-slab flow of a time-independent field.** The open-slab flow of `v`
over `J` runs from `s` to `t` at `x` exactly when the maximal flow of `v` is defined at `x` at the
elapsed time `t - s` and every time between `s` and `t` lies in `J`. No regularity of `v` is
needed. -/
@[simp]
theorem mem_timeDependentFlowDomainOn_const_iff {v : (x : M) → TangentSpace I x} :
    (t, s, x) ∈ timeDependentFlowDomainOn (fun _ : J ↦ v) ↔
      ((t : ℝ) - s, x) ∈ flowDomain v ∧ uIcc (s : ℝ) t ⊆ J := by
  refine ⟨fun h ↦ ⟨?_, uIcc_subset_of_mem_timeDependentFlowDomainOn h⟩, fun ⟨h, hJ⟩ ↦ ?_⟩
  · have htop := ((mem_timeDependentFlowDomainOn_comp_inclusion_iff
      (X := fun _ : (⊤ : Opens ℝ) ↦ v) le_top).1 h).1
    have h2 := (mem_timeDependentFlowDomainOn_top_iff (X := fun _ ↦ v)).1 htop
    exact mem_flowDomain_of_mem_timeDependentFlowDomain_const h2
  -- An integral curve of `v` through `x`, read at the elapsed time, solves the equation of `v`.
  obtain ⟨γ, α, β, hγ, hγ0, h0, ht, -⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 h)
  simpa only [hγ0] using mem_timeDependentFlowDomainOn_of_hasMFDerivAt_sub
    (X := fun _ : J ↦ v) (fun u hu ↦ (hγ _ hu).hasMFDerivAt (Ioo_mem_nhds hu.1 hu.2)) h0 ht hJ

end TauCeti

namespace ContMDiff

open TauCeti

variable {v : (x : M) → TangentSpace I x}
  (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
include hv

/-- The suspension over an open slab projects to the flow of the autonomous field whenever
the slab contains the entire time segment, including times outside both flow domains. -/
theorem timeDependentFlowOn_const_eq_flowOf_of_uIcc_subset (hJ : uIcc (s : ℝ) t ⊆ J) :
    timeDependentFlowOn (fun _ : J ↦ v) t s x = flowOf v ((t : ℝ) - s) x := by
  rw [timeDependentFlowOn_eq_snd_flowOf]
  exact mdifferentiable_snd.apply_flowOf_of_mem_imp (fun _ ↦ hv.contMDiffAt)
    (fun p ↦ by rw [mfderiv_snd]; exact timeDependentSuspensionFieldOn_snd (fun _ : J ↦ v) p)
    fun ht ↦ mem_timeDependentFlowDomainOn_iff.mp
      (mem_timeDependentFlowDomainOn_const_iff.mpr ⟨ht, hJ⟩)

/-- **The open-slab flow of a time-independent field over an interval.** For a `C¹` field `v` and
an order-connected open set of times `J`, the open-slab flow of `v` over `J` from `s` to `t` is the
maximal flow of `v` at the elapsed time `t - s`, everywhere. Order-connectedness is needed: for
`v = 1` on `ℝ` and `J = (0, 1) ∪ (2, 3)`, the flow over `J` from `1/2` to `5/2` is undefined and
takes the junk value `x`, while `flowOf v 2 x = x + 2`. -/
theorem timeDependentFlowOn_const_eq_flowOf_of_ordConnected (hJ : (J : Set ℝ).OrdConnected) :
    timeDependentFlowOn (fun _ : J ↦ v) t s x = flowOf v ((t : ℝ) - s) x :=
  hv.timeDependentFlowOn_const_eq_flowOf_of_uIcc_subset (hJ.uIcc_subset s.property t.property)

end ContMDiff

end

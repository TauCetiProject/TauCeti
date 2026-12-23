/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.TimeSlab
import TauCeti.Geometry.Manifold.Flow.NormedSpace
import TauCeti.Geometry.Manifold.Flow.Related
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Basic
import TauCeti.Topology.Order.Interval.Basic

/-!
# Naturality and restriction of time-dependent flows on open time slabs

Let `X` be a time-dependent vector field on `J × M` and `Y` one on `K × M'`, for open sets of
times `J ≤ K`, and let `f : M → M'` be a differentiable map relating them at every time of `J`:
`df_x (X u x) = Y u (f x)`. The map `(u, x) ↦ (u, f x)` then relates the suspensions of `X` and
`Y`, so the theorems on related autonomous flows (`MDifferentiable.apply_flowOf`) show that `f`
intertwines the two open-slab flows,

`f (φ^X_{t,s} x) = φ^Y_{t,s} (f x)`,

wherever the flow of `X` is defined, and that the flow of `Y` is defined there
(`MDifferentiable.mem_timeDependentFlowDomainOn_of_le`,
`MDifferentiable.apply_timeDependentFlowOn_of_le`). Only the target field needs to be `C¹`, and
no inverse of `f` is needed. Three cases are recorded separately:

* **Naturality**, for `J = K` (`MDifferentiable.mem_timeDependentFlowDomainOn`,
  `MDifferentiable.apply_timeDependentFlowOn`): a map relating two fields intertwines their flows,
  so for instance a symmetry of the field commutes with every time map of its flow.
* **Restriction in time**, for `f = id` (`TauCeti.timeDependentFlowOn_comp_inclusion_of_mem`):
  on a smaller slab `J ≤ K` the flow of the restricted field `X ∘ Opens.inclusion` is the flow of
  `X`. Its domain is exactly the part of the domain of `X` over pairs of times joined by an interval
  in `J` (`TauCeti.mem_timeDependentFlowDomainOn_comp_inclusion_iff`), since the flow over `J`
  cannot cross a gap of `J`.
* **Restriction in space**, for the inclusion of an open set `U ⊆ M`
  (`TauCeti.timeDependentFlowOn_restrict_opens`): the flow of the restriction of `X` to `U` is the
  flow of `X`, as long as it is defined.

For a time-independent field `v`, restriction in time from the full time axis identifies the
open-slab flow over any `J` with the maximal flow of `v` at the elapsed time:
`(t, s, x)` lies in the two-time domain exactly when `(t - s, x)` lies in the flow domain of `v`
and every time between `s` and `t` lies in `J`, and then the flow is `flowOf v (t - s) x`
(`TauCeti.mem_timeDependentFlowDomainOn_const_iff`,
`TauCeti.timeDependentFlowOn_const_eq_flowOf_of_mem`). When `J` is order-connected the two flows
agree everywhere, junk values included
(`TauCeti.timeDependentFlowOn_const_eq_flowOf_of_ordConnected`); for a disconnected `J` they do
not, since the flow over `J` cannot cross a gap of `J`.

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
private theorem mfderiv_prodMap_timeDependentSuspensionFieldOn (hf : MDifferentiable I I' f)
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

variable [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M']

/-- **Open-slab flows of related fields are intertwined.** Let `J ≤ K` be open sets of times, `Y`
a jointly `C¹` field on `K × M'`, and `f` a differentiable map whose differential carries `X u` to
`Y u` at every time `u` of `J`. Wherever the open-slab flow of `X` from time `s` to time `t` is
defined at `x`, `f` carries it to that of `Y`: `f (φ^X_{t,s} x) = φ^Y_{t,s} (f x)`. -/
theorem apply_timeDependentFlowOn_of_le (hf : MDifferentiable I I' f) (hJK : J ≤ K)
    {Y : K → (y : M') → TangentSpace I' y}
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : K × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y (Opens.inclusion hJK u) (f x))
    (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    f (timeDependentFlowOn X t s x) =
      timeDependentFlowOn Y (Opens.inclusion hJK t) (Opens.inclusion hJK s) (f x) := by
  have heq := (((contMDiff_inclusion hJK).mdifferentiable one_ne_zero).prodMap hf).apply_flowOf
    (contMDiff_timeDependentSuspensionFieldOn hY)
    (mfderiv_prodMap_timeDependentSuspensionFieldOn hf hJK hXY)
    (mem_timeDependentFlowDomainOn_iff.mp h)
  rw [timeDependentFlowOn_eq_snd_flowOf, timeDependentFlowOn_eq_snd_flowOf]
  exact congrArg Prod.snd heq

omit [T2Space M'] [IsManifold I' 1 M'] [BoundarylessManifold I' M'] in
/-- **Related maps preserve the domain of open-slab flows.** If a differentiable map `f` carries
`X u` to `Y u` at every time `u` of `J`, then wherever the open-slab flow of `X` from time `s` to
time `t` is defined at `x`, the flow of `Y` from `s` to `t` is defined at `f x`. -/
theorem mem_timeDependentFlowDomainOn (hf : MDifferentiable I I' f)
    {Y : J → (y : M') → TangentSpace I' y} (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    (t, s, f x) ∈ timeDependentFlowDomainOn Y :=
  hf.mem_timeDependentFlowDomainOn_of_le le_rfl hXY h

/-- **Naturality of open-slab flows.** If a differentiable map `f` carries `X u` to `Y u` at every
time `u` of `J`, with `Y` jointly `C¹`, then wherever the open-slab flow of `X` from time `s` to
time `t` is defined at `x`, `f (φ^X_{t,s} x) = φ^Y_{t,s} (f x)`. -/
theorem apply_timeDependentFlowOn (hf : MDifferentiable I I' f)
    {Y : J → (y : M') → TangentSpace I' y}
    (hY : ContMDiff (𝓘(ℝ, ℝ).prod I') I'.tangent 1
      (fun p : J × M' ↦ (⟨p.2, Y p.1 p.2⟩ : TangentBundle I' M')))
    (hXY : ∀ u x, mfderiv I I' f x (X u x) = Y u (f x))
    (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    f (timeDependentFlowOn X t s x) = timeDependentFlowOn Y t s (f x) :=
  hf.apply_timeDependentFlowOn_of_le le_rfl hY hXY h

end MDifferentiable

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {J K : Opens ℝ} {t s : J} {x : M}

/-! ### Restriction in time -/

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- Along an integral curve of the suspension of `X` through `(s, x)`, the clock reads `s + τ` at
every time `τ` of the curve's open interval. -/
private theorem coe_fst_of_isMIntegralCurveOn {X : J → (x : M) → TangentSpace I x}
    {Γ : ℝ → J × M} {α β τ : ℝ}
    (hΓ : IsMIntegralCurveOn Γ (timeDependentSuspensionFieldOn X) (Ioo α β))
    (h0 : (0 : ℝ) ∈ Ioo α β) (hΓ0 : Γ 0 = (s, x)) (hτ : τ ∈ Ioo α β) :
    ((Γ τ).1 : ℝ) = s + τ := by
  have hf : MDifferentiable (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (Subtype.val ∘ (Prod.fst : J × M → J)) :=
    (contMDiff_subtypeVal.mdifferentiable one_ne_zero).comp mdifferentiable_fst
  have hXY (p : J × M) :
      mfderiv (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) (Subtype.val ∘ Prod.fst) p
        (timeDependentSuspensionFieldOn X p) = (1 : ℝ) := by
    rw [mfderiv_comp_apply _ (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
      mdifferentiableAt_fst, mfderiv_fst, Manifold.mfderiv_subtype_val_apply]
    exact timeDependentSuspensionFieldOn_fst X p
  -- The clock of `Γ` is an integral curve of the unit field on `ℝ` starting at `s`, so it is the
  -- translation `τ ↦ s + τ`.
  have hclock := (hΓ.map_of_mfderiv_eq (fun r _ ↦ hf (Γ r)) (fun r _ ↦ hXY (Γ r)))
    |>.eqOn_maximalIntegralCurve (x := (s : ℝ))
      (contMDiff_vectorSpace_iff_contDiff.mpr contDiff_const) h0 (by simp [hΓ0]) hτ
  have hconst := flowOf_const (1 : ℝ) τ (s : ℝ)
  rw [smul_eq_mul, mul_one] at hconst
  exact hclock.symm.trans ((flowOf_apply (I := 𝓘(ℝ, ℝ)) _ _ _).symm.trans hconst)

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- A curve `c` solving the time-dependent equation of `X`, read at the elapsed time `u - s`, on an
open interval of elapsed times containing `0` and `t - s` stays in the open-slab domain from `s`
to `t`, provided every time between `s` and `t` lies in `J`. -/
private theorem mem_timeDependentFlowDomainOn_of_hasMFDerivAt_sub
    {X : J → (x : M) → TangentSpace I x} {c : ℝ → M} {α β : ℝ}
    (hc : ∀ u : J, (u : ℝ) - s ∈ Ioo α β → HasMFDerivAt 𝓘(ℝ, ℝ) I c ((u : ℝ) - s)
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (c ((u : ℝ) - s)))))
    (h0 : (0 : ℝ) ∈ Ioo α β) (ht : (t : ℝ) - s ∈ Ioo α β) (hJ : uIcc (s : ℝ) t ⊆ J) :
    (t, s, c 0) ∈ timeDependentFlowDomainOn X := by
  -- The real times `r` of `J` whose elapsed time `r - s` lies in `(α, β)` form an open set `A`
  -- containing every time between `s` and `t`.
  set A : Set ℝ := J ∩ (· - (s : ℝ)) ⁻¹' Ioo α β
  have hA : IsOpen A := J.isOpen.inter (isOpen_Ioo.preimage (continuous_sub_right _))
  have hstA : uIcc (s : ℝ) t ⊆ A := fun r hr ↦ by
    have hτ := mem_image_of_mem (· - (s : ℝ)) hr
    rw [image_sub_const_uIcc, sub_self] at hτ
    exact ⟨hJ hr, ordConnected_Ioo.uIcc_subset h0 ht hτ⟩
  obtain ⟨a, b, hst, habA⟩ := hA.exists_Ioo_subset_of_uIcc_subset hstA
  have hγ (u : J) (hu : (u : ℝ) ∈ Ioo a b) : HasMFDerivAt 𝓘(ℝ, ℝ) I
      (fun u : J ↦ c ((u : ℝ) - s)) u
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (c ((u : ℝ) - s)))) := by
    have hval : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) u
        (ContinuousLinearMap.id ℝ ℝ) :=
      (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero).hasMFDerivAt.congr_mfderiv
        (ContinuousLinearMap.ext fun r ↦ Manifold.mfderiv_subtype_val_apply u r)
    have hsub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r - s) u
        (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (u : ℝ)).sub_const (s : ℝ))
    exact ((hc u (habA hu).2).comp u (hsub.comp u hval)).congr_mfderiv
      (ContinuousLinearMap.comp_id _)
  simpa only [sub_self] using mem_timeDependentFlowDomainOn_of_hasMFDerivAt
    (γ := fun u : J ↦ c ((u : ℝ) - s)) (fun r hr ↦ (habA hr).1) hγ (hst left_mem_uIcc)
    (hst right_mem_uIcc)

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **The domain of the flow over a smaller time slab.** For `J ≤ K` and a field `X` on `K × M`,
the open-slab flow of the restriction `X ∘ Opens.inclusion` to `J × M` runs from `s` to `t` at `x`
exactly when the flow of `X` does and every time between `s` and `t` lies in `J`. No regularity of
`X` is needed. -/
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
    Subtype.ext ((coe_fst_of_isMIntegralCurveOn hΓ h0 hΓ0 hu).trans (add_sub_cancel _ _))
  have hd := ((hΓ _ hu).hasMFDerivAt (Ioo_mem_nhds hu.1 hu.2)).snd_curve
  rwa [timeDependentSuspensionFieldOn_snd, hclock] at hd

section Time

variable {X : K → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : K × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
include hX

/-- **The flow over a smaller time slab is the flow of the field.** For `J ≤ K` and a jointly `C¹`
field `X` on `K × M`, wherever the open-slab flow of the restriction `X ∘ Opens.inclusion` to
`J × M` is defined, it is the flow of `X` between the same times. -/
theorem timeDependentFlowOn_comp_inclusion_of_mem (hJK : J ≤ K)
    (h : (t, s, x) ∈ timeDependentFlowDomainOn (X ∘ Opens.inclusion hJK)) :
    timeDependentFlowOn (X ∘ Opens.inclusion hJK) t s x =
      timeDependentFlowOn X (Opens.inclusion hJK t) (Opens.inclusion hJK s) x :=
  mdifferentiable_id.apply_timeDependentFlowOn_of_le hJK hX (fun _ _ ↦ by simp) h

end Time

/-! ### Restriction in space -/

/-- **The flow of a restriction to an open submanifold is the ambient flow.** If the open-slab flow
of the restriction of a jointly `C¹` field `X` to an open submanifold `U` runs from `(s, y)` up to
time `t`, then so does the flow of `X`, and the two flows agree at time `t`. -/
theorem timeDependentFlowOn_restrict_opens {X : J → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
    {U : Opens M} {y : U}
    (h : (t, s, y) ∈ timeDependentFlowDomainOn (I := I) (M := U) (fun u z ↦ X u z)) :
    (t, s, (y : M)) ∈ timeDependentFlowDomainOn X ∧
      (timeDependentFlowOn (I := I) (M := U) (fun u z ↦ X u z) t s y : M) =
        timeDependentFlowOn X t s y := by
  have hval : MDifferentiable I I (Subtype.val : U → M) :=
    contMDiff_subtypeVal.mdifferentiable one_ne_zero
  have hXY (u : J) (z : U) : mfderiv I I (Subtype.val : U → M) z (X u z) = X u z :=
    Manifold.mfderiv_subtype_val_apply z _
  exact ⟨hval.mem_timeDependentFlowDomainOn hXY h, hval.apply_timeDependentFlowOn hX hXY h⟩

/-! ### Time-independent fields -/

omit [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M] in
/-- **The domain of the open-slab flow of a time-independent field.** The open-slab flow of `v`
over `J` runs from `s` to `t` at `x` exactly when the maximal flow of `v` is defined at `x` at the
elapsed time `t - s` and every time between `s` and `t` lies in `J`. No regularity of `v` is
needed. -/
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

section Const

variable {v : (x : M) → TangentSpace I x}
  (hv : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, v x⟩ : TangentBundle I M)))
include hv

/-- **The open-slab flow of a time-independent field.** For a `C¹` field `v`, wherever the
open-slab flow of `v` over `J` runs from `s` to `t` at `x`, it is the maximal flow of `v` at the
elapsed time `t - s`. -/
theorem timeDependentFlowOn_const_eq_flowOf_of_mem
    (h : (t, s, x) ∈ timeDependentFlowDomainOn (fun _ : J ↦ v)) :
    timeDependentFlowOn (fun _ : J ↦ v) t s x = flowOf v ((t : ℝ) - s) x :=
  (timeDependentFlowOn_comp_inclusion_of_mem (X := fun _ : (⊤ : Opens ℝ) ↦ v)
    (hv.comp contMDiff_snd) le_top h).trans (timeDependentFlowOn_top_const_eq_flowOf hv)

/-- **The open-slab flow of a time-independent field over an interval.** For a `C¹` field `v` and
an order-connected open set of times `J`, the open-slab flow of `v` over `J` from `s` to `t` is the
maximal flow of `v` at the elapsed time `t - s`, everywhere. Order-connectedness is needed: for
`v = 1` on `ℝ` and `J = (0, 1) ∪ (2, 3)`, the flow over `J` from `1/2` to `5/2` is undefined and
takes the junk value `x`, while `flowOf v 2 x = x + 2`. -/
theorem timeDependentFlowOn_const_eq_flowOf_of_ordConnected (hJ : (J : Set ℝ).OrdConnected) :
    timeDependentFlowOn (fun _ : J ↦ v) t s x = flowOf v ((t : ℝ) - s) x := by
  by_cases h : (t, s, x) ∈ timeDependentFlowDomainOn (fun _ : J ↦ v)
  · exact timeDependentFlowOn_const_eq_flowOf_of_mem hv h
  rw [timeDependentFlowOn_of_notMem h, flowOf_of_notMem fun h' ↦
    h (mem_timeDependentFlowDomainOn_const_iff.2 ⟨h', hJ.uIcc_subset s.property t.property⟩)]

end Const

end TauCeti

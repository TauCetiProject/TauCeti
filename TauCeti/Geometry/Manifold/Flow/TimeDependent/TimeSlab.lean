/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent
public import TauCeti.Geometry.Manifold.Flow.Diffeomorph
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
public import TauCeti.Geometry.Manifold.LocalDiffeomorph.OpenSubset
import TauCeti.Geometry.Manifold.VectorBundle.Tangent.Restriction
import TauCeti.Geometry.Manifold.VectorField.Constant
import TauCeti.Topology.Order.Interval.Basic

/-!
# Time-dependent flows on an open time slab

For an open set of times `J`, `timeDependentSuspensionFieldOn` puts the clock and spatial velocities
on the product manifold `J × M`. Its maximal autonomous flow defines
`timeDependentFlowDomainOn` and `timeDependentFlowOn`, with target time first.
The lemma `flowOf_timeDependentSuspensionFieldOn` recovers the target time and the spatial
flow as a pair, since the clock of every integral curve of the suspension runs at unit speed
(`IsMIntegralCurveOn.coe_fst_timeDependentSuspensionFieldOn`). The identification
`topSlabProdDiffeomorph` with the full time axis recovers `timeDependentFlowOf`.

For a jointly `C¹` field `X` on `J × M`, with `M` Hausdorff, the suspension is a
`C¹` vector field (`contMDiff_timeDependentSuspensionFieldOn`), and the theorems on maximal flows
of autonomous fields give the fundamental theorem on time-dependent flows over `J`:

* the domain contains every triple `(t, t, x)` and is open, and the flow is jointly `C^n` on it
  for a `C^n` field on a boundaryless Banach manifold (`isOpen_timeDependentFlowDomainOn`,
  `contMDiffOn_timeDependentFlowOn`);
* the curves `u ↦ timeDependentFlowOn X u s x` solve the equation
  (`hasMFDerivAt_timeDependentFlowOn`), and every solution on an open interval of `J` stays in the
  domain and is such a curve (`mem_timeDependentFlowDomainOn_of_hasMFDerivAt`,
  `timeDependentFlowOn_eq_of_hasMFDerivAt`);
* the two-time composition law and the inverse law hold wherever their terms are defined
  (`timeDependentFlowOn_trans_of_mem`, `timeDependentFlowOn_symm_of_mem`).

Comparing with a prescribed solution only requires joint `C¹` regularity at its graph points
between the two times. This comparison allows manifolds with boundary.

For a jointly `C^n` field on `J × M`, where `1 ≤ n ≤ ∞` and `M` is a Hausdorff boundaryless
`C^n` Banach manifold, each time map is a `C^n` partial diffeomorphism between the corresponding
open slices of the two-time domain (`timeDependentFlowOnPartialDiffeomorph`). This is the open-slab
analogue of `TauCeti.timeDependentFlowPartialDiffeomorph`, with the target time first.

The flow never jumps over a gap of `J`: if it runs from `s` to `t`, every time between them lies
in `J` (`uIcc_subset_of_mem_timeDependentFlowDomainOn`). Conversely, if `M` has no boundary and its
model space is complete, a solution which stays in a fixed compact subset of `M` extends
across every time interval
contained in `J` (`mem_timeDependentFlowDomainOn_of_isCompact_of_mapsTo`). So on a compact
boundaryless manifold the flow is defined between any two times joined by an interval in `J`.
For an interval `J` the domain is all of `J × J × M` (`timeDependentFlowDomainOn_eq_univ`).

See J. M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Theorem 9.48 and Lemma 9.19.
-/

public section

noncomputable section

open Set TopologicalSpace
open scoped Manifold ContDiff

namespace TauCeti

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  {J : Opens ℝ}

/-- The suspension on `J × M` advances the clock at unit speed and follows `X` in space. -/
def timeDependentSuspensionFieldOn (X : J → (x : M) → TangentSpace I x) (p : J × M) :
    TangentSpace (𝓘(ℝ, ℝ).prod I) p :=
  (1, X p.1 p.2)

/-- The clock component of the open-slab suspension is `1`. -/
@[simp]
theorem timeDependentSuspensionFieldOn_fst (X : J → (x : M) → TangentSpace I x) (p : J × M) :
    (timeDependentSuspensionFieldOn X p).1 = 1 := by rfl

/-- The spatial component of the open-slab suspension is `X` at the given time and point. -/
@[simp]
theorem timeDependentSuspensionFieldOn_snd (X : J → (x : M) → TangentSpace I x) (p : J × M) :
    (timeDependentSuspensionFieldOn X p).2 = X p.1 p.2 := by rfl

section Related

variable {E' H' M' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} [TopologicalSpace M'] [ChartedSpace H' M']
  {K : Opens ℝ} {X : J → (x : M) → TangentSpace I x} {f : M → M'}

/-- If `f` relates `X` to `Y` at every time of `J ≤ K`, then `(u, x) ↦ (u, f x)` relates the
suspension of `X` on `J × M` to that of `Y` on `K × M'`. -/
theorem _root_.MDifferentiable.mfderiv_prodMap_timeDependentSuspensionFieldOn
    (hf : MDifferentiable I I' f)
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

end Related

/-- The maximal two-time domain in target-time, initial-time, initial-point order.
Membership of `(t, s, x)` means the suspension through `(s, x)` exists at elapsed time `t - s`. -/
def timeDependentFlowDomainOn (X : J → (x : M) → TangentSpace I x) : Set (J × J × M) :=
  {p | ((p.1 : ℝ) - (p.2.1 : ℝ), (p.2.1, p.2.2)) ∈ flowDomain (timeDependentSuspensionFieldOn X)}

/-- The spatial component of the maximal suspended flow from `s` to `t`.
Outside `timeDependentFlowDomainOn X` this returns the initial point `x`. -/
def timeDependentFlowOn (X : J → (x : M) → TangentSpace I x) (t s : J) (x : M) : M :=
  (flowOf (timeDependentSuspensionFieldOn X) ((t : ℝ) - (s : ℝ)) (s, x)).2

/-- The two-time domain is the preimage of the suspended flow domain under the map sending
`(t, s, x)` to `(t - s, s, x)`. This has low simp priority so the full-axis comparison
can rewrite first. -/
@[simp low]
theorem mem_timeDependentFlowDomainOn_iff {X : J → (x : M) → TangentSpace I x}
    {t s : J} {x : M} :
    (t, s, x) ∈ timeDependentFlowDomainOn X ↔
      ((t : ℝ) - (s : ℝ), (s, x)) ∈ flowDomain (timeDependentSuspensionFieldOn X) := Iff.rfl

/-- The value of `timeDependentFlowOn` is the spatial component of the suspended flow.
This is not `@[simp]` to keep the two-time flow in its own normal form. -/
theorem timeDependentFlowOn_eq_snd_flowOf {X : J → (x : M) → TangentSpace I x} {t s : J} {x : M} :
    timeDependentFlowOn X t s x =
      (flowOf (timeDependentSuspensionFieldOn X) ((t : ℝ) - (s : ℝ)) (s, x)).2 := by rfl

/-- At equal times, the open-slab flow returns the initial point. -/
@[simp]
theorem timeDependentFlowOn_self (X : J → (x : M) → TangentSpace I x) (t : J) (x : M) :
    timeDependentFlowOn X t t x = x := by
  rw [timeDependentFlowOn_eq_snd_flowOf, sub_self, flowOf_zero]

/-- Outside the two-time domain, `timeDependentFlowOn` returns the initial point. -/
@[simp]
theorem timeDependentFlowOn_of_notMem {X : J → (x : M) → TangentSpace I x} {t s : J} {x : M}
    (h : (t, s, x) ∉ timeDependentFlowDomainOn X) : timeDependentFlowOn X t s x = x := by
  rw [timeDependentFlowOn_eq_snd_flowOf,
    flowOf_of_notMem (mt mem_timeDependentFlowDomainOn_iff.mpr h)]

/-- **The clock of the suspension runs at unit speed.** Along an integral curve `Γ` of the
suspension of `X` through `(s, x)`, the clock reads `s + τ` at every time `τ` in its preconnected
parameter set containing zero. -/
theorem _root_.IsMIntegralCurveOn.coe_fst_timeDependentSuspensionFieldOn
    {X : J → (x : M) → TangentSpace I x} {Γ : ℝ → J × M} {s : J} {x : M} {S : Set ℝ} {τ : ℝ}
    (hΓ : IsMIntegralCurveOn Γ (timeDependentSuspensionFieldOn X) S)
    (hS : IsPreconnected S) (h0 : 0 ∈ S) (hΓ0 : Γ 0 = (s, x)) (hτ : τ ∈ S) :
    ((Γ τ).1 : ℝ) = s + τ := by
  have hf : MDifferentiable (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ)
      (Subtype.val ∘ (Prod.fst : J × M → J)) :=
    (contMDiff_subtypeVal.mdifferentiable one_ne_zero).comp mdifferentiable_fst
  have hXY (p : J × M) :
      mvfderiv (𝓘(ℝ, ℝ).prod I) (Subtype.val ∘ Prod.fst) p
        (timeDependentSuspensionFieldOn X p) = (1 : ℝ) := by
    rw [mvfderiv_apply_eq_fromTangentSpace_mfderiv_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_comp_apply _ (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
      mdifferentiableAt_fst, mfderiv_fst, Manifold.mfderiv_subtype_val_apply]
    exact timeDependentSuspensionFieldOn_fst X p
  simpa [hΓ0] using hΓ.apply_eq_add_smul_of_mvfderiv_apply_eq hS
    (fun r _ ↦ hf (Γ r)) (fun r _ ↦ hXY (Γ r)) h0 hτ

/-- The real clock coordinate of the suspended flow advances by the elapsed time `τ`. -/
theorem fst_flowOf_timeDependentSuspensionFieldOn {X : J → (x : M) → TangentSpace I x}
    {s : J} {x : M} {τ : ℝ} (h : (τ, (s, x)) ∈ flowDomain (timeDependentSuspensionFieldOn X)) :
    ((flowOf (timeDependentSuspensionFieldOn X) τ (s, x)).1 : ℝ) = (s : ℝ) + τ := by
  obtain ⟨Γ, α, β, hΓ, hΓ0, h0, hτ, heq⟩ :=
    exists_isMIntegralCurveOn_maximalIntegralCurve_eq (mem_flowDomain.1 h)
  rw [flowOf_apply, heq]
  exact hΓ.coe_fst_timeDependentSuspensionFieldOn isPreconnected_Ioo h0 hΓ0 hτ

/-- At elapsed time `t - s` the suspended flow reaches `(t, timeDependentFlowOn X t s x)`. -/
theorem flowOf_timeDependentSuspensionFieldOn {X : J → (x : M) → TangentSpace I x}
    {t s : J} {x : M} (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    flowOf (timeDependentSuspensionFieldOn X) ((t : ℝ) - (s : ℝ)) (s, x) =
      (t, timeDependentFlowOn X t s x) :=
  Prod.ext (Subtype.ext ((fst_flowOf_timeDependentSuspensionFieldOn
    (mem_timeDependentFlowDomainOn_iff.mp h)).trans (by ring))) rfl

/-! ### Regularity of the suspension -/

/-- The open-slab suspension is `C^n` at any point where the field is jointly `C^n`. -/
theorem _root_.ContMDiffAt.timeDependentSuspensionFieldOn [IsManifold I 1 M] {n : ℕ∞ω}
    {X : J → (x : M) → TangentSpace I x} {q : J × M}
    (hX : ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) q) :
    ContMDiffAt (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : J × M ↦ (⟨p, timeDependentSuspensionFieldOn X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (J × M))) q := by
  have hclock : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ).tangent n
      (fun p : J × M ↦ (⟨p.1, (1 : ℝ)⟩ : TangentBundle 𝓘(ℝ, ℝ) J)) q :=
    Manifold.contMDiffAt_tangentBundle_opens_iff.2
      ((contMDiff_tangentBundle_mk_const 1).comp (contMDiff_subtypeVal.comp contMDiff_fst) q)
  exact (contMDiff_equivTangentBundleProd_symm (I := 𝓘(ℝ, ℝ)) (M := J) (I' := I)
    (M' := M)).contMDiffAt.comp q (hclock.prodMk hX)

/-- The suspension on `J × M` of a jointly `C^n` time-dependent field is a `C^n` vector field. -/
theorem contMDiff_timeDependentSuspensionFieldOn [IsManifold I 1 M] {n : ℕ∞ω}
    {X : J → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I).tangent n
      (fun p : J × M ↦ (⟨p, timeDependentSuspensionFieldOn X p⟩ :
        TangentBundle (𝓘(ℝ, ℝ).prod I) (J × M))) :=
  fun q ↦ (hX q).timeDependentSuspensionFieldOn

/-- **The domain stays in the time component of the initial time.** If `(t, s, x)` lies in the
two-time domain, every time between `s` and `t` lies in `J`: the suspended flow cannot jump over
a gap of `J`. -/
theorem uIcc_subset_of_mem_timeDependentFlowDomainOn {X : J → (x : M) → TangentSpace I x}
    {t s : J} {x : M} (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    uIcc (s : ℝ) t ⊆ J := by
  intro y hy
  have hτ : y - s ∈ uIcc 0 ((t : ℝ) - s) := by
    rcases mem_uIcc.1 hy with hy | hy
    · exact mem_uIcc.2 (Or.inl ⟨by linarith [hy.1], by linarith [hy.2]⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith [hy.1], by linarith [hy.2]⟩)
  have hmem := uIcc_subset_setOf_mem_flowDomain (mem_timeDependentFlowDomainOn_iff.mp h) hτ
  have hfst := fst_flowOf_timeDependentSuspensionFieldOn hmem
  rw [add_sub_cancel] at hfst
  exact hfst ▸ (flowOf (timeDependentSuspensionFieldOn X) (y - s) (s, x)).1.property

/-- At flow time `τ` the suspended flow through `(s, x)` is at the point `(u, φ(u, s, x))` of
`J × M`, where `u` is the time `s + τ` and `(u, s, x)` lies in the two-time domain. -/
private theorem exists_flowOf_timeDependentSuspensionFieldOn_eq {X : J → (x : M) → TangentSpace I x}
    {s : J} {x : M} {τ : ℝ}
    (hτ : (τ, (s, x)) ∈ flowDomain (timeDependentSuspensionFieldOn X)) :
    ∃ u : J, (u : ℝ) = s + τ ∧ (u, s, x) ∈ timeDependentFlowDomainOn X ∧
      flowOf (timeDependentSuspensionFieldOn X) τ (s, x) = (u, timeDependentFlowOn X u s x) := by
  set u := (flowOf (timeDependentSuspensionFieldOn X) τ (s, x)).1
  have hu : (u : ℝ) = s + τ := fst_flowOf_timeDependentSuspensionFieldOn hτ
  have hus : (u : ℝ) - s = τ := by rw [hu]; ring
  have hmem : (u, s, x) ∈ timeDependentFlowDomainOn X := by
    rw [mem_timeDependentFlowDomainOn_iff, hus]
    exact hτ
  have hpt := flowOf_timeDependentSuspensionFieldOn hmem
  rw [hus] at hpt
  exact ⟨u, hu, hmem, hpt⟩

/-- A solution `γ : J → M` of the time-dependent equation on an open interval `(a, b) ⊆ J`, lifted
through its clock and started at time `s`, is an integral curve of the suspension on the elapsed
times `(a - s, b - s)`; at elapsed time `u - s` it is at `(u, γ u)`. -/
private theorem exists_isMIntegralCurveOn_timeDependentSuspensionFieldOn
    {X : J → (x : M) → TangentSpace I x} {γ : J → M} {a b : ℝ} {s : J} (hab : Ioo a b ⊆ J)
    (hγ : ∀ u : J, (u : ℝ) ∈ Ioo a b →
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u)))) :
    ∃ Γ : ℝ → J × M, IsMIntegralCurveOn Γ (timeDependentSuspensionFieldOn X) (Ioo (a - s) (b - s)) ∧
      ∀ u : J, Γ ((u : ℝ) - s) = (u, γ u) := by
  -- The inverse `e : ℝ → J` of the inclusion of `J` reads the real times of `J` in `J`, with the
  -- identity as derivative.
  set Φ := PartialDiffeomorph.subtypeVal 𝓘(ℝ, ℝ) 1 J ⟨s⟩
  set e : ℝ → J := ⇑Φ.toPartialEquiv.symm
  have he_apply (y : ℝ) (hy : y ∈ J) : e y = ⟨y, hy⟩ :=
    PartialDiffeomorph.subtypeVal_symm_apply J ⟨s⟩ hy
  have he (y : ℝ) (hy : y ∈ J) :
      HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e y (ContinuousLinearMap.id ℝ ℝ) := by
    have hd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) e y :=
      Φ.symm.mdifferentiableAt one_ne_zero (by simpa [Φ] using hy)
    have hev : Subtype.val ∘ e =ᶠ[nhds y] id :=
      Filter.eventuallyEq_of_mem (J.isOpen.mem_nhds hy) fun z hz ↦ by simp [he_apply z hz]
    refine hd.hasMFDerivAt.congr_mfderiv (ContinuousLinearMap.ext fun v ↦ ?_)
    rw [← Manifold.mfderiv_subtype_val_comp_apply, hev.mfderiv_eq, mfderiv_id]
    -- The base points `(Subtype.val ∘ e) y` and `id y` differ syntactically, so `mfderiv_eq`
    -- inserts a cast between their tangent spaces, which is the identity of `ℝ`.
    rfl
  -- The solution, lifted through its clock, is an integral curve of the suspension.
  refine ⟨fun r ↦ (e (s + r), γ (e (s + r))), fun r hr ↦ ?_, fun u ↦ ?_⟩
  · have hy : (s : ℝ) + r ∈ Ioo a b := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    have hclock : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r ↦ e (s + r)) r
        (ContinuousLinearMap.id ℝ ℝ) :=
      (he _ (hab hy)).comp r (hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id r).const_add (s : ℝ)))
    have hu : ((e (s + r) : J) : ℝ) ∈ Ioo a b := by
      rw [he_apply _ (hab hy)]
      exact hy
    -- Both derivatives send `r'` to `(r', r' • X u (γ u))`; the clock component on the right is
    -- `r' • 1 = r' * 1`.
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod I) (fun r ↦ (e (s + r), γ (e (s + r)))) r
        ((1 : ℝ →L[ℝ] ℝ).smulRight
          (timeDependentSuspensionFieldOn X (e (s + r), γ (e (s + r))))) :=
      (hclock.prodMk ((hγ _ hu).comp r hclock)).congr_mfderiv
        (ContinuousLinearMap.ext fun r' ↦ Prod.ext (mul_one (M := ℝ) r').symm rfl)
    exact hd.hasMFDerivWithinAt
  · simp only [add_sub_cancel, he_apply _ u.property]

/-- **Solutions stay in the domain.** Let `γ : J → M` solve the time-dependent equation at every
time of an open interval `(a, b) ⊆ J` containing `s` and `t`. Then the open-slab flow from `s` to
`t` is defined at `γ s`. -/
theorem mem_timeDependentFlowDomainOn_of_hasMFDerivAt {X : J → (x : M) → TangentSpace I x}
    {γ : J → M} {a b : ℝ} {t s : J} (hab : Ioo a b ⊆ J)
    (hγ : ∀ u : J, (u : ℝ) ∈ Ioo a b →
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hs : (s : ℝ) ∈ Ioo a b) (ht : (t : ℝ) ∈ Ioo a b) :
    (t, s, γ s) ∈ timeDependentFlowDomainOn X := by
  obtain ⟨Γ, hΓ, hΓu⟩ := exists_isMIntegralCurveOn_timeDependentSuspensionFieldOn (s := s) hab hγ
  rw [mem_timeDependentFlowDomainOn_iff, mem_flowDomain]
  exact hΓ.subset_maximalIntegralCurveInterval ⟨by linarith [hs.1], by linarith [hs.2]⟩
    (by simpa only [sub_self] using hΓu s) ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **Solutions in elapsed time stay in the domain.** A curve `c` solving the time-dependent
equation of `X`, read at the elapsed time `u - s`, on an open interval of elapsed times containing
`0` and `t - s` stays in the open-slab domain from `s` to `t`, provided every time between `s` and
`t` lies in `J`. -/
theorem mem_timeDependentFlowDomainOn_of_hasMFDerivAt_sub
    {X : J → (x : M) → TangentSpace I x} {c : ℝ → M} {α β : ℝ} {t s : J}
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
    have hsub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun r : ℝ ↦ r - s) u
        (ContinuousLinearMap.id ℝ ℝ) :=
      hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id (u : ℝ)).sub_const (s : ℝ))
    exact ((hc u (habA hu).2).comp u (hsub.comp u (Manifold.hasMFDerivAt_subtype_val u)))
      |>.congr_mfderiv (ContinuousLinearMap.comp_id _)
  simpa only [sub_self] using mem_timeDependentFlowDomainOn_of_hasMFDerivAt
    (γ := fun u : J ↦ c ((u : ℝ) - s)) (fun r hr ↦ (habA hr).1) hγ (hst left_mem_uIcc)
    (hst right_mem_uIcc)

/-! ### Openness, regularity and the flow laws -/

section Flow

variable [T2Space M] [IsManifold I 1 M] [BoundarylessManifold I M]

/-- On a complete normed model space, the two-time domain of the open-slab flow of a jointly `C¹`
field is open in `J × J × M`. -/
theorem isOpen_timeDependentFlowDomainOn [CompleteSpace E] {X : J → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    IsOpen (timeDependentFlowDomainOn X) :=
  (isOpen_flowDomain (contMDiff_timeDependentSuspensionFieldOn hX)).preimage (by fun_prop)

/-- **Joint smoothness.** On a complete normed model space, the open-slab flow of a jointly `C^n`
field, `1 ≤ n`, is jointly `C^n` in the target time, the initial time and the initial point on its
domain. -/
theorem contMDiffOn_timeDependentFlowOn [CompleteSpace E] {n : ℕ∞} (hn : 1 ≤ n)
    [IsManifold I n M] {X : J → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
      (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) I n
      (fun p : J × J × M ↦ timeDependentFlowOn X p.1 p.2.1 p.2.2)
      (timeDependentFlowDomainOn X) := by
  have hflow := contMDiffOn_flowOf hn (contMDiff_timeDependentSuspensionFieldOn hX)
  have hval : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) n (Subtype.val : J → ℝ) := contMDiff_subtypeVal
  have hg : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ).prod I)) n
      (fun p : J × J × M ↦ ((p.1 : ℝ) - (p.2.1 : ℝ), p.2)) :=
    ((hval.comp contMDiff_fst).sub (hval.comp (contMDiff_fst.comp contMDiff_snd))).prodMk
      contMDiff_snd
  exact contMDiff_snd.comp_contMDiffOn (hflow.comp hg.contMDiffOn fun _ hp ↦ hp)

variable {X : J → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
    (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))
  {t s : J} {x : M}
include hX

omit [T2Space M] in
/-- On a complete normed model space, every triple `(t, t, x)` lies in the two-time domain. -/
theorem mem_timeDependentFlowDomainOn_self [CompleteSpace E] (t : J) (x : M) :
    (t, t, x) ∈ timeDependentFlowDomainOn X := by
  rw [mem_timeDependentFlowDomainOn_iff, sub_self]
  exact mem_flowDomain_zero (contMDiff_timeDependentSuspensionFieldOn hX (t, x))

section Trajectories

omit [BoundarylessManifold I M]

/-- **The curves of the open-slab flow solve the equation.** At every target time `t` at which it
is defined, the curve `u ↦ timeDependentFlowOn X u s x` on `J` has velocity
`X t (timeDependentFlowOn X t s x)`. -/
theorem hasMFDerivAt_timeDependentFlowOn (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    HasMFDerivAt 𝓘(ℝ, ℝ) I (fun u : J ↦ timeDependentFlowOn X u s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (X t (timeDependentFlowOn X t s x))) := by
  have hW := contMDiff_timeDependentSuspensionFieldOn hX
  have hdom : {τ | (τ, (s, x)) ∈ flowDomain (timeDependentSuspensionFieldOn X)} =
      maximalIntegralCurveInterval (timeDependentSuspensionFieldOn X) (s, x) :=
    Set.ext fun _ ↦ mem_flowDomain
  have hc : IsMIntegralCurveAt (fun τ ↦ flowOf (timeDependentSuspensionFieldOn X) τ (s, x))
      (timeDependentSuspensionFieldOn X) ((t : ℝ) - s) :=
    (isMIntegralCurveOn_flowOf hW (s, x)).isMIntegralCurveAt
      (hdom ▸ isOpen_maximalIntegralCurveInterval.mem_nhds (mem_flowDomain.1 h))
  have hshift := (isMIntegralCurveAt_comp_sub (dt := (s : ℝ))).2 hc
  rw [sub_add_cancel] at hshift
  have hsnd := hshift.hasMFDerivAt.snd_curve
  simp only [Function.comp_apply, flowOf_timeDependentSuspensionFieldOn h,
    timeDependentSuspensionFieldOn_snd] at hsnd
  rw [← timeDependentFlowOn_eq_snd_flowOf] at hsnd
  -- Read the real curve along the inclusion `J → ℝ`, whose differential is the identity.
  exact (hsnd.comp t (Manifold.hasMFDerivAt_subtype_val t)).congr_mfderiv
    (ContinuousLinearMap.comp_id _)

omit hX in
/-- If `γ` solves the equation on an open interval in `J` containing `s` and `t`, the open-slab flow
from `s` to `t` carries `γ s` to `γ t`, provided `X` is jointly `C¹` at the graph points between
these times. -/
theorem timeDependentFlowOn_eq_of_hasMFDerivAt {γ : J → M} {a b : ℝ}
    (hX : ∀ u : J, (u : ℝ) ∈ uIcc (s : ℝ) t → ContMDiffAt (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)) (u, γ u))
    (hab : Ioo a b ⊆ J)
    (hγ : ∀ u : J, (u : ℝ) ∈ Ioo a b →
      HasMFDerivAt 𝓘(ℝ, ℝ) I γ u ((1 : ℝ →L[ℝ] ℝ).smulRight (X u (γ u))))
    (hs : (s : ℝ) ∈ Ioo a b) (ht : (t : ℝ) ∈ Ioo a b) :
    timeDependentFlowOn X t s (γ s) = γ t := by
  obtain ⟨Γ, hΓ, hΓu⟩ := exists_isMIntegralCurveOn_timeDependentSuspensionFieldOn (s := s) hab hγ
  have hΓ0 : Γ 0 = (s, γ s) := by simpa only [sub_self] using hΓu s
  rw [timeDependentFlowOn_eq_snd_flowOf, flowOf_apply,
    hΓ.maximalIntegralCurve_sub_eq hs ht hΓ0 ?_, hΓu t]
  intro r hu
  let u : J := ⟨s + r, hab (ordConnected_Ioo.uIcc_subset hs ht hu)⟩
  have heq : Γ r = (u, γ u) := by simpa only [u, add_sub_cancel_left] using hΓu u
  rw [heq]
  exact (hX u hu).timeDependentSuspensionFieldOn

/-- **The two-time composition law.** Flowing from time `r` to time `s` and then from `s` to `t`
is flowing from `r` to `t`, provided both steps are defined; the composite is then defined. -/
theorem timeDependentFlowOn_trans_of_mem {r : J} (hsr : (s, r, x) ∈ timeDependentFlowDomainOn X)
    (hts : (t, s, timeDependentFlowOn X s r x) ∈ timeDependentFlowDomainOn X) :
    (t, r, x) ∈ timeDependentFlowDomainOn X ∧
      timeDependentFlowOn X t s (timeDependentFlowOn X s r x) = timeDependentFlowOn X t r x := by
  have hpt := flowOf_timeDependentSuspensionFieldOn hsr
  have hts' : ((t : ℝ) - s, flowOf (timeDependentSuspensionFieldOn X) ((s : ℝ) - r) (r, x)) ∈
      flowDomain (timeDependentSuspensionFieldOn X) := by
    rw [hpt]
    exact mem_timeDependentFlowDomainOn_iff.mp hts
  obtain ⟨hmem, heq⟩ := flowOf_add (contMDiff_timeDependentSuspensionFieldOn hX)
    (mem_timeDependentFlowDomainOn_iff.mp hsr) hts'
  have htime : (s : ℝ) - r + ((t : ℝ) - s) = (t : ℝ) - r := by ring
  rw [htime] at hmem heq
  refine ⟨mem_timeDependentFlowDomainOn_iff.mpr hmem, ?_⟩
  rw [timeDependentFlowOn_eq_snd_flowOf (t := t) (s := r), ← heq, hpt,
    timeDependentFlowOn_eq_snd_flowOf]

/-- **Flowing back undoes the flow.** If the open-slab flow from time `s` to time `t` is defined
at `x`, then the flow from `t` back to `s` is defined at its endpoint and returns it to `x`. -/
theorem timeDependentFlowOn_symm_of_mem (h : (t, s, x) ∈ timeDependentFlowDomainOn X) :
    (s, t, timeDependentFlowOn X t s x) ∈ timeDependentFlowDomainOn X ∧
      timeDependentFlowOn X s t (timeDependentFlowOn X t s x) = x := by
  have hW := contMDiff_timeDependentSuspensionFieldOn hX
  have h' := mem_timeDependentFlowDomainOn_iff.mp h
  have hpt := flowOf_timeDependentSuspensionFieldOn h
  have hneg : -((t : ℝ) - s) = (s : ℝ) - t := neg_sub _ _
  have hback := neg_mem_flowDomain_flowOf hW h'
  have hval := flowOf_neg_flowOf hW h'
  rw [hpt, hneg] at hback hval
  exact ⟨mem_timeDependentFlowDomainOn_iff.mpr hback,
    (timeDependentFlowOn_eq_snd_flowOf).trans (congrArg Prod.snd hval)⟩

end Trajectories

/-! ### The escape criterion -/

variable [CompleteSpace E]

/-- **The escape criterion, forwards in time.** Let `[s, b] ⊆ J`. If the solution through `x` at
time `s` lies in a fixed compact set `K` at every time of `[s, b)` at which it is defined, then it
is defined at time `b`. -/
theorem mem_timeDependentFlowDomainOn_of_isCompact_of_mapsTo_Ico {K : Set M} (hK : IsCompact K)
    {b : J} (hsb : (s : ℝ) ≤ b) (hJ : Icc (s : ℝ) b ⊆ J)
    (hmaps : MapsTo (fun u : J ↦ timeDependentFlowOn X u s x)
      ({u | (u, s, x) ∈ timeDependentFlowDomainOn X} ∩ Subtype.val ⁻¹' Ico (s : ℝ) b) K) :
    (b, s, x) ∈ timeDependentFlowDomainOn X := by
  -- Apply the autonomous escape criterion to the suspension, confined to `[s, b] × K`.
  have hC : IsCompact (((Subtype.val : J → ℝ) ⁻¹' Icc (s : ℝ) b) ×ˢ K) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
      (by rwa [Subtype.range_coe])).prod hK
  rw [mem_timeDependentFlowDomainOn_iff, mem_flowDomain]
  refine mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ico
    (contMDiff_timeDependentSuspensionFieldOn hX) hC
    (sub_nonneg.2 hsb) fun τ hτ ↦ ?_
  obtain ⟨u, hu, hmem, hpt⟩ := exists_flowOf_timeDependentSuspensionFieldOn_eq
    (mem_flowDomain.2 hτ.1)
  rw [← flowOf_apply, hpt]
  exact ⟨⟨by linarith [hτ.2.1], by linarith [hτ.2.2]⟩,
    hmaps ⟨hmem, by simp only [mem_preimage, mem_Ico]; constructor <;> linarith [hτ.2.1, hτ.2.2]⟩⟩

/-- **The escape criterion, backwards in time.** Let `[a, s] ⊆ J`. If the solution through `x` at
time `s` lies in a fixed compact set `K` at every time of `(a, s]` at which it is defined, then it
is defined at time `a`. -/
theorem mem_timeDependentFlowDomainOn_of_isCompact_of_mapsTo_Ioc {K : Set M} (hK : IsCompact K)
    {a : J} (has : (a : ℝ) ≤ s) (hJ : Icc (a : ℝ) s ⊆ J)
    (hmaps : MapsTo (fun u : J ↦ timeDependentFlowOn X u s x)
      ({u | (u, s, x) ∈ timeDependentFlowDomainOn X} ∩ Subtype.val ⁻¹' Ioc (a : ℝ) s) K) :
    (a, s, x) ∈ timeDependentFlowDomainOn X := by
  -- Apply the autonomous escape criterion to the suspension, confined to `[a, s] × K`.
  have hC : IsCompact (((Subtype.val : J → ℝ) ⁻¹' Icc (a : ℝ) s) ×ˢ K) :=
    (Topology.IsInducing.subtypeVal.isCompact_preimage' isCompact_Icc
      (by rwa [Subtype.range_coe])).prod hK
  rw [mem_timeDependentFlowDomainOn_iff, mem_flowDomain]
  refine mem_maximalIntegralCurveInterval_of_isCompact_of_mapsTo_Ioc
    (contMDiff_timeDependentSuspensionFieldOn hX) hC
    (sub_nonpos.2 has) fun τ hτ ↦ ?_
  obtain ⟨u, hu, hmem, hpt⟩ := exists_flowOf_timeDependentSuspensionFieldOn_eq
    (mem_flowDomain.2 hτ.1)
  rw [← flowOf_apply, hpt]
  exact ⟨⟨by linarith [hτ.2.1], by linarith [hτ.2.2]⟩,
    hmaps ⟨hmem, by simp only [mem_preimage, mem_Ioc]; constructor <;> linarith [hτ.2.1, hτ.2.2]⟩⟩

/-- **Existence through a time interval by compact containment.** Let every time between `s` and
`t` lie in `J`. If the solution through `x` at time `s` lies in a fixed compact set at every time
between `s` and `t` at which it is defined, then it is defined at time `t`. -/
theorem mem_timeDependentFlowDomainOn_of_isCompact_of_mapsTo {K : Set M} (hK : IsCompact K)
    (hJ : uIcc (s : ℝ) t ⊆ J)
    (hmaps : MapsTo (fun u : J ↦ timeDependentFlowOn X u s x)
      ({u | (u, s, x) ∈ timeDependentFlowDomainOn X} ∩ Subtype.val ⁻¹' uIcc (s : ℝ) t) K) :
    (t, s, x) ∈ timeDependentFlowDomainOn X := by
  rcases le_total (s : ℝ) t with hst | hts
  · exact mem_timeDependentFlowDomainOn_of_isCompact_of_mapsTo_Ico hX hK hst
      (Icc_subset_uIcc.trans hJ) (hmaps.mono_left (inter_subset_inter_right _
        (preimage_mono (Ico_subset_Icc_self.trans Icc_subset_uIcc))))
  · exact mem_timeDependentFlowDomainOn_of_isCompact_of_mapsTo_Ioc hX hK hts
      (Icc_subset_uIcc'.trans hJ) (hmaps.mono_left (inter_subset_inter_right _
        (preimage_mono (Ioc_subset_Icc_self.trans Icc_subset_uIcc'))))

/-- **On a compact manifold the flow exists across every interval of `J`.** If every time between
`s` and `t` lies in `J`, the open-slab flow from `s` to `t` is defined at every point. -/
theorem mem_timeDependentFlowDomainOn_of_uIcc_subset [CompactSpace M]
    (hJ : uIcc (s : ℝ) t ⊆ J) : (t, s, x) ∈ timeDependentFlowDomainOn X :=
  mem_timeDependentFlowDomainOn_of_isCompact_of_mapsTo hX isCompact_univ hJ (mapsTo_univ _ _)

/-- **On a compact manifold the flow over an interval is global.** If `J` is an interval, the
two-time domain of the open-slab flow is all of `J × J × M`. -/
theorem timeDependentFlowDomainOn_eq_univ [CompactSpace M] (hJ : (J : Set ℝ).OrdConnected) :
    timeDependentFlowDomainOn X = univ :=
  eq_univ_of_forall fun p ↦
    mem_timeDependentFlowDomainOn_of_uIcc_subset hX (hJ.uIcc_subset p.2.1.property p.1.property)

end Flow

/-! ### Time maps as partial diffeomorphisms -/

section PartialDiffeomorph

variable [CompleteSpace E] [T2Space M] [BoundarylessManifold I M] [IsManifold I 1 M]
  {n : ℕ∞} (hn : 1 ≤ n) [IsManifold I n M]
  {X : J → (x : M) → TangentSpace I x}
  (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent n
    (fun p : J × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M)))

/-- On a Hausdorff boundaryless `C^n` Banach manifold, `1 ≤ n ≤ ∞`, the time map from `s` to `t`
of a jointly `C^n` field on `J × M` is a `C^n` partial diffeomorphism. Its source consists of
the points from which the flow starting at `s` reaches `t`. Its inverse runs the flow from
`t` to `s`. Both domains are empty if the times lie in different components of `J`. -/
def timeDependentFlowOnPartialDiffeomorph (t s : J) : PartialDiffeomorph I I M M n :=
  have hX₁ := hX.of_le (m := 1) (by exact_mod_cast hn)
  -- In both the domain and the flow, fix the target time first, then the initial time.
  have hopen (u v : J) := ((isOpen_timeDependentFlowDomainOn hX₁).preimage
    (.prodMk_right u)).preimage (.prodMk_right v)
  have hflow (u v : J) := ((contMDiffOn_timeDependentFlowOn hn hX).curry_right
    (f := fun r ↦ Function.uncurry (timeDependentFlowOn X r)) (x := u)).curry_right (x := v)
  { toFun := timeDependentFlowOn X t s
    invFun := timeDependentFlowOn X s t
    source := {x | (t, s, x) ∈ timeDependentFlowDomainOn X}
    target := {x | (s, t, x) ∈ timeDependentFlowDomainOn X}
    map_source' _ hx := (timeDependentFlowOn_symm_of_mem hX₁ hx).1
    map_target' _ hx := (timeDependentFlowOn_symm_of_mem hX₁ hx).1
    left_inv' _ hx := (timeDependentFlowOn_symm_of_mem hX₁ hx).2
    right_inv' _ hx := (timeDependentFlowOn_symm_of_mem hX₁ hx).2
    open_source := hopen t s
    open_target := hopen s t
    contMDiffOn_toFun := hflow t s
    contMDiffOn_invFun := hflow s t }

-- Expanding either map or set would prevent the inverse and mapping rules for
-- `PartialEquiv` from matching. Give those rules priority over the membership lemmas.

/-- The forward map is the open-slab flow from `s` to `t`. -/
theorem timeDependentFlowOnPartialDiffeomorph_apply (t s : J) (x : M) :
    timeDependentFlowOnPartialDiffeomorph hn hX t s x = timeDependentFlowOn X t s x :=
  (rfl)

/-- The inverse map is the open-slab flow from `t` to `s`. -/
theorem timeDependentFlowOnPartialDiffeomorph_symm_apply (t s : J) (x : M) :
    (timeDependentFlowOnPartialDiffeomorph hn hX t s).toPartialEquiv.symm x =
      timeDependentFlowOn X s t x :=
  (rfl)

/-- The point `x` lies in the source exactly when the flow from `(s, x)` reaches time `t`. -/
@[simp low]
theorem mem_timeDependentFlowOnPartialDiffeomorph_source_iff {t s : J} {x : M} :
    x ∈ (timeDependentFlowOnPartialDiffeomorph hn hX t s).source ↔
      (t, s, x) ∈ timeDependentFlowDomainOn X :=
  (Iff.rfl)

/-- The point `x` lies in the target exactly when the flow from `(t, x)` reaches time `s`. -/
@[simp low]
theorem mem_timeDependentFlowOnPartialDiffeomorph_target_iff {t s : J} {x : M} :
    x ∈ (timeDependentFlowOnPartialDiffeomorph hn hX t s).target ↔
      (s, t, x) ∈ timeDependentFlowDomainOn X :=
  (Iff.rfl)

/-- The source is the slice of the maximal domain for flow from `s` to `t`. -/
theorem timeDependentFlowOnPartialDiffeomorph_source (t s : J) :
    (timeDependentFlowOnPartialDiffeomorph hn hX t s).source =
      {x | (t, s, x) ∈ timeDependentFlowDomainOn X} :=
  Set.ext fun _ ↦ mem_timeDependentFlowOnPartialDiffeomorph_source_iff hn hX

/-- The target is the slice of the maximal domain for flow from `t` to `s`. -/
theorem timeDependentFlowOnPartialDiffeomorph_target (t s : J) :
    (timeDependentFlowOnPartialDiffeomorph hn hX t s).target =
      {x | (s, t, x) ∈ timeDependentFlowDomainOn X} :=
  Set.ext fun _ ↦ mem_timeDependentFlowOnPartialDiffeomorph_target_iff hn hX

end PartialDiffeomorph

/-- The full time slab is identified with `ℝ × M` by coercing the time coordinate. -/
def topSlabProdDiffeomorph : ((⊤ : Opens ℝ) × M) ≃ₘ^1⟮𝓘(ℝ, ℝ).prod I, 𝓘(ℝ, ℝ).prod I⟯ ℝ × M :=
  (Diffeomorph.ofTop (I := 𝓘(ℝ, ℝ)) (⊤ : Opens ℝ) rfl).prodCongr (Diffeomorph.refl I M 1)

/-- The identification `topSlabProdDiffeomorph` leaves the spatial coordinate unchanged. -/
@[simp]
theorem topSlabProdDiffeomorph_apply (p : (⊤ : Opens ℝ) × M) :
    topSlabProdDiffeomorph (I := I) p = ((p.1 : ℝ), p.2) := by
  -- Compute the forward map by evaluating each factor of the product diffeomorphism.
  rw [topSlabProdDiffeomorph, Diffeomorph.coe_prodCongr, Diffeomorph.coe_ofTop,
    Diffeomorph.coe_refl, Prod.map_apply', id_eq]

/-- The inverse identification inserts the unique point of `⊤` over its real coordinate. -/
@[simp]
theorem topSlabProdDiffeomorph_symm_apply (p : ℝ × M) :
    (topSlabProdDiffeomorph (I := I)).symm p = (⟨p.1, trivial⟩, p.2) := by
  simpa only [topSlabProdDiffeomorph_apply] using
    (topSlabProdDiffeomorph (I := I)).symm_apply_apply (⟨p.1, trivial⟩, p.2)

/-- The canonical identification of the full slab carries the suspended field to
`timeDependentSuspensionField`. -/
theorem mfderiv_topSlabProdDiffeomorph_timeDependentSuspensionFieldOn
    (X : ℝ → (x : M) → TangentSpace I x) (p : (⊤ : Opens ℝ) × M) :
    mfderiv (𝓘(ℝ, ℝ).prod I) (𝓘(ℝ, ℝ).prod I)
      (topSlabProdDiffeomorph (I := I)) p
        (timeDependentSuspensionFieldOn (fun u : (⊤ : Opens ℝ) ↦ X u) p) =
      timeDependentSuspensionField X (topSlabProdDiffeomorph (I := I) p) := by
  have hcoe : ⇑(topSlabProdDiffeomorph (I := I) (M := M)) = Prod.map Subtype.val id := by
    funext q
    rw [topSlabProdDiffeomorph_apply, Prod.map_apply', id_eq]
  rw [hcoe, mfderiv_prodMap (contMDiff_subtypeVal.mdifferentiableAt one_ne_zero)
    mdifferentiableAt_id]
  simp only [id_eq]
  have hd := Manifold.mfderiv_subtype_val_apply (I := 𝓘(ℝ, ℝ)) p.1
    (timeDependentSuspensionFieldOn (fun u : (⊤ : Opens ℝ) ↦ X u) p).1
  apply Prod.ext
  · rw [timeDependentSuspensionField_fst]
    exact hd.trans (timeDependentSuspensionFieldOn_fst (fun u : (⊤ : Opens ℝ) ↦ X u) p)
  · rw [mfderiv_id, timeDependentSuspensionField_snd]
    exact timeDependentSuspensionFieldOn_snd (fun u : (⊤ : Opens ℝ) ↦ X u) p

variable {t s : (⊤ : Opens ℝ)} {x : M}

/-- On the full time axis, the two-time domains agree without any regularity assumption on `X`. -/
@[simp]
theorem mem_timeDependentFlowDomainOn_top_iff {X : ℝ → (x : M) → TangentSpace I x} :
    (t, s, x) ∈ timeDependentFlowDomainOn (fun u : (⊤ : Opens ℝ) ↦ X u) ↔
      (((s : ℝ), (t : ℝ)), x) ∈ timeDependentFlowDomain X := by
  rw [mem_timeDependentFlowDomainOn_iff, mem_timeDependentFlowDomain]
  simpa only [topSlabProdDiffeomorph_apply] using
    (topSlabProdDiffeomorph.mem_flowDomain_apply_iff one_ne_zero
      (mfderiv_topSlabProdDiffeomorph_timeDependentSuspensionFieldOn X)
      (t := (t : ℝ) - (s : ℝ)) (x := (s, x))).symm

variable [T2Space M] [IsManifold I 1 M]

/-- On the full time axis, the slab flow of a jointly `C¹` field is `timeDependentFlowOf`. -/
theorem timeDependentFlowOn_top {X : ℝ → (x : M) → TangentSpace I x}
    (hX : ContMDiff (𝓘(ℝ, ℝ).prod I) I.tangent 1
      (fun p : ℝ × M ↦ (⟨p.2, X p.1 p.2⟩ : TangentBundle I M))) :
    timeDependentFlowOn (fun u : (⊤ : Opens ℝ) ↦ X u) t s x =
      timeDependentFlowOf X s t x := by
  have heq := topSlabProdDiffeomorph.apply_flowOf one_ne_zero
    (contMDiff_timeDependentSuspensionField hX)
    (mfderiv_topSlabProdDiffeomorph_timeDependentSuspensionFieldOn X)
    ((t : ℝ) - (s : ℝ)) (s, x)
  rw [timeDependentFlowOn_eq_snd_flowOf, timeDependentFlowOf_def]
  simpa only [topSlabProdDiffeomorph_apply] using congrArg Prod.snd heq

end TauCeti

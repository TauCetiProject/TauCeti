/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import TauCeti.Geometry.Manifold.Flow.TimeDependent.TimeSlab.Diffeomorph
public import TauCeti.Geometry.RicciFlow.DeTurck.Recovery.Basic
import TauCeti.Geometry.Manifold.ContMDiff.Subtype.Cutoff

/-!
# Ricci–DeTurck recovery on an open time interval

On a compact boundaryless manifold, a jointly smooth negative DeTurck field on an
open time interval generates a two-time family of diffeomorphisms. Pulling a smooth
solution of the Ricci–DeTurck equation back by this gauge gives a Ricci flow with
the original metric at the chosen interior initial time.

## References

* [LeanEval submissions](https://github.com/frenzymath/lean-eval-submissions)
* [Poincaré conjecture formalization](https://github.com/frenzymath/PoincareConjecture)
-/

public section

noncomputable section

open Bundle Filter Function Manifold Set TopologicalSpace TauCeti TauCeti.Manifold
open scoped ContDiff Manifold Topology

namespace Bundle.ContMDiffRiemannianMetric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)}
  {J : Opens ℝ}

/-- The negative DeTurck field at a time in the interval. -/
def negDeTurckFieldOn (gbar : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (g : ℝ → ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
    (t : J) (x : M) : TangentSpace I x :=
  -(g t).deTurckSection gbar x

/-- The generator on the interval is the negative intrinsic DeTurck section. -/
@[simp]
theorem negDeTurckFieldOn_apply
    (gbar : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _)) (t : J) (x : M) :
    gbar.negDeTurckFieldOn g t x = -(g t).deTurckSection gbar x :=
  (rfl)

variable [T2Space M] [CompactSpace M] [BoundarylessManifold I M]
variable (gbar : ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _))
  (hJ : (J : Set ℝ).OrdConnected)
  (hW : ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
    (fun p : J × M ↦ (⟨p.2, gbar.negDeTurckFieldOn g p.1 p.2⟩ : TangentBundle I M)))

include hJ hW in
private theorem negDeTurckFieldOn_fullDomain :
    timeDependentFlowDomainOn (gbar.negDeTurckFieldOn (J := J) g) = univ :=
  timeDependentFlowDomainOn_eq_univ (hW.of_le (m := 1) (by simp)) hJ

/-- On a compact boundaryless manifold, the jointly smooth negative DeTurck field
gives a diffeomorphism from initial time `s` to target time `t` in the interval. -/
def deTurckGaugeOn (t s : J) : M ≃ₘ⟮I, I⟯ M :=
  timeDependentFlowOnDiffeomorph (by simp) hW (negDeTurckFieldOn_fullDomain gbar hJ hW) t s

/-- The DeTurck gauge advances the spatial flow from `s` to `t`. -/
theorem deTurckGaugeOn_apply (t s : J) (x : M) :
    gbar.deTurckGaugeOn hJ hW t s x = timeDependentFlowOn (gbar.negDeTurckFieldOn g) t s x :=
  timeDependentFlowOnDiffeomorph_apply (by simp) hW (negDeTurckFieldOn_fullDomain gbar hJ hW) t s x

/-- A time map with equal initial and target times is the identity. -/
@[simp]
theorem deTurckGaugeOn_self (t : J) :
    gbar.deTurckGaugeOn hJ hW t t = Diffeomorph.refl I M ∞ :=
  timeDependentFlowOnDiffeomorph_self (by simp) hW (negDeTurckFieldOn_fullDomain gbar hJ hW) t

/-- Reversing the initial and target times inverts the gauge map. -/
@[simp]
theorem deTurckGaugeOn_symm (t s : J) :
    (gbar.deTurckGaugeOn hJ hW t s).symm = gbar.deTurckGaugeOn hJ hW s t :=
  timeDependentFlowOnDiffeomorph_symm (by simp) hW (negDeTurckFieldOn_fullDomain gbar hJ hW) t s

/-- Advancing the gauge through an intermediate time gives the same time map. -/
@[simp]
theorem deTurckGaugeOn_trans (r s t : J) :
    (gbar.deTurckGaugeOn hJ hW s r).trans (gbar.deTurckGaugeOn hJ hW t s) =
      gbar.deTurckGaugeOn hJ hW t r :=
  timeDependentFlowOnDiffeomorph_trans (by simp) hW (negDeTurckFieldOn_fullDomain gbar hJ hW) t s r

/-- At each point, successive gauge maps agree with the direct gauge map. -/
@[simp]
theorem deTurckGaugeOn_trans_apply (r s t : J) (x : M) :
    gbar.deTurckGaugeOn hJ hW t s (gbar.deTurckGaugeOn hJ hW s r x) =
      gbar.deTurckGaugeOn hJ hW t r x :=
  timeDependentFlowOnDiffeomorph_trans_apply (by simp) hW
    (negDeTurckFieldOn_fullDomain gbar hJ hW) t s r x

/-- The gauge map is jointly smooth in both its time arguments and the spatial argument. -/
theorem contMDiff_deTurckGaugeOn :
    ContMDiff (𝓘(ℝ).prod (𝓘(ℝ).prod I)) I ∞
      (fun p : J × J × M ↦ gbar.deTurckGaugeOn hJ hW p.1 p.2.1 p.2.2) :=
  contMDiff_timeDependentFlowOnDiffeomorph (by simp) hW (negDeTurckFieldOn_fullDomain gbar hJ hW)

/-- The target-time velocity of the gauge is the negative DeTurck field at its endpoint. -/
theorem hasMFDerivAt_deTurckGaugeOn (t s : J) (x : M) :
    HasMFDerivAt 𝓘(ℝ) I (fun u : J ↦ gbar.deTurckGaugeOn hJ hW u s x) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight (gbar.negDeTurckFieldOn g t (gbar.deTurckGaugeOn hJ hW t s x))) :=
  hasMFDerivAt_timeDependentFlowOnDiffeomorph (by simp) hW
    (negDeTurckFieldOn_fullDomain gbar hJ hW) t s x

/-- Pull back each metric in the interval along the DeTurck gauge starting at `s`.
Outside the interval this family is defined to be the original metric family. -/
def deTurckGaugePullback (s : J) (t : ℝ) :
    ContMDiffRiemannianMetric I ∞ E (TangentSpace I : M → Type _) := by
  classical
  exact if ht : t ∈ J then
    (g t).pullback (deTurckGaugeOn gbar hJ hW ⟨t, ht⟩ s)
      (deTurckGaugeOn gbar hJ hW ⟨t, ht⟩ s).contMDiff
      (fun x ↦ ((deTurckGaugeOn gbar hJ hW ⟨t, ht⟩ s).isInvertible_mfderiv (by simp)).injective)
  else g t

/-- At times in the interval the recovered metric is given by pullback along the gauge. -/
theorem deTurckGaugePullback_of_mem (s : J) {t : ℝ} (ht : t ∈ J) :
    deTurckGaugePullback gbar hJ hW s t =
      (g t).pullback (deTurckGaugeOn gbar hJ hW ⟨t, ht⟩ s)
        (deTurckGaugeOn gbar hJ hW ⟨t, ht⟩ s).contMDiff
        (fun x ↦ ((deTurckGaugeOn gbar hJ hW ⟨t, ht⟩ s).isInvertible_mfderiv
          (by simp)).injective) := by
  classical
  rw [deTurckGaugePullback, dite_eq_left ht]

/-- Outside the interval the pullback family agrees with the input family. -/
@[simp]
theorem deTurckGaugePullback_of_notMem (s : J) {t : ℝ} (ht : t ∉ J) :
    deTurckGaugePullback gbar hJ hW s t = g t := by
  classical
  rw [deTurckGaugePullback, dite_eq_right ht]

/-- Pullback by the gauge leaves the prescribed initial metric unchanged. -/
@[simp]
theorem deTurckGaugePullback_self (s : J) :
    deTurckGaugePullback gbar hJ hW s s = g s := by
  rw [deTurckGaugePullback_of_mem gbar hJ hW s s.property]
  have heq : ⇑(deTurckGaugeOn gbar hJ hW s s) = id := by
    rw [deTurckGaugeOn_self, Diffeomorph.coe_refl]
  have hi (x : M) : Function.Injective (mfderiv I I id x) := by
    rw [mfderiv_id]
    exact Function.injective_id
  exact ((g s).pullback_congr heq _ _ contMDiff_id hi).trans ((g s).pullback_id contMDiff_id hi)

/-- On a compact boundaryless manifold, pulling back a smooth solution of the Ricci–DeTurck
equation by the gauge gives a Ricci flow. The negative DeTurck field only needs to be jointly
smooth on the open time interval. -/
theorem isRicciFlowOn_deTurckGaugePullback (s : J)
    (hg : IsSmoothMetricFamilyOn g (J : Set ℝ))
    (hpde : ∀ t ∈ (J : Set ℝ), ∀ (x : M) (u v : TangentSpace I x),
      HasDerivWithinAt (fun r ↦ (g r).inner x u v)
        (((g t).ricciDeTurckTensor gbar x : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
          u v) (J : Set ℝ) t) :
    IsRicciFlowOn (deTurckGaugePullback gbar hJ hW s) (J : Set ℝ) := by
  classical
  -- Use the cancellation theorem in a neighborhood where the extended time is unchanged.
  have hlocal (t : ℝ) (ht : t ∈ J) : ∃ U : Set ℝ, IsOpen U ∧ t ∈ U ∧
      IsRicciFlowOn (deTurckGaugePullback gbar hJ hW s) U := by
    obtain ⟨c, hc, hcut⟩ := J.exists_contMDiff_eventuallyEq_id (convex_singleton t)
      isCompact_singleton (singleton_nonempty t) (singleton_subset_iff.mpr ht)
    obtain ⟨V, hVeq, hV, htV⟩ := eventually_nhds_iff.mp (hcut t (mem_singleton t))
    let U := V ∩ (J : Set ℝ)
    have hU : IsOpen U := hV.inter J.isOpen
    have htU : t ∈ U := ⟨htV, ht⟩
    have hUJ : U ⊆ J := inter_subset_right
    have hcU : EqOn (Subtype.val ∘ c) id U := fun q hq ↦ hVeq q hq.1
    let Φ (q : ℝ) := ⇑(deTurckGaugeOn gbar hJ hW (c q) s)
    have hΦ : ContMDiff (𝓘(ℝ).prod I) I ∞ (uncurry Φ) :=
      contMDiff_deTurckGaugeOn gbar hJ hW |>.comp
        ((hc.comp contMDiff_fst).prodMk (contMDiff_const.prodMk contMDiff_snd))
    have hi (q : ℝ) (x : M) : (mfderiv I I (Φ q) x).IsInvertible :=
      (deTurckGaugeOn gbar hJ hW (c q) s).isInvertible_mfderiv (by simp)
    have hgen (q : ℝ) (hq : q ∈ U) (x : M) : familyVariationField I Φ q x =
        (-(g q).deTurckSection gbar) (Φ q x) := by
      have hf : Subtype.val ∘ c =ᶠ[𝓝 q] (id : ℝ → ℝ) :=
        Filter.mem_of_superset (hU.mem_nhds hq) fun _ hq' ↦ hcU hq'
      have hderiv := (hasMFDerivAt_id (I := 𝓘(ℝ)) q).congr_of_eventuallyEq_abuse hf
      calc
        familyVariationField I Φ q x = gbar.negDeTurckFieldOn g (c q) (Φ q x) :=
          familyVariationField_timeDependentFlowOnDiffeomorph_comp (by simp) hW
            (negDeTurckFieldOn_fullDomain gbar hJ hW) s q hderiv x
        _ = (-(g q).deTurckSection gbar) (Φ q x) := by
          simp only [negDeTurckFieldOn_apply, ContMDiffSection.coe_neg, Pi.neg_apply]
          exact congrArg (fun r : ℝ ↦ -((g r).deTurckSection gbar (Φ q x))) (hcU hq)
    refine ⟨U, hU, htU, (isRicciFlowOn_pullback_of_ricciDeTurck gbar (hg.mono hUJ) hΦ hi
      (fun q hq x u v ↦ (hpde q (hUJ hq) x u v).mono hUJ) hgen).congr ?_⟩
    intro q hq
    have hqJ : q ∈ J := hUJ hq
    rw [deTurckGaugePullback_of_mem gbar hJ hW s hqJ]
    have heq : c q = ⟨q, hUJ hq⟩ := Subtype.ext (hcU hq)
    apply ContMDiffRiemannianMetric.pullback_congr
    simp only [Φ, heq]
  refine ⟨isSmoothMetricFamilyOn_iff_forall_exists_mem_nhdsWithin.mpr ?_, ?_⟩
  · intro t ht
    obtain ⟨U, hU, htU, hFlow⟩ := hlocal t ht
    exact ⟨U, nhdsWithin_le_nhds (hU.mem_nhds htU), hFlow.isSmoothMetricFamilyOn⟩
  · intro t ht x u v
    obtain ⟨U, hU, htU, hFlow⟩ := hlocal t ht
    exact ((hFlow.hasDerivWithinAt t htU x u v).hasDerivAt (hU.mem_nhds htU)).hasDerivWithinAt

end Bundle.ContMDiffRiemannianMetric

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Frobenius.Limit
public import TauCeti.Topology.Algebra.Group.Tower
import TauCeti.Topology.Algebra.ContinuousMulEquiv

/-!
# Coleman interpolation by compactness

Let the coefficients form a compact Hausdorff p-adically complete topological
ring in which p acts regularly. Fix an automorphism lifting Frobenius with continuous
inverse. For a tower of Hausdorff groups, suppose continuous evaluations intertwine the
corrected norm with the transitions. They give an interpolation equivalence if they
separate fixed points and their images contain the ranges of the limit projections.
This applies both to ordinary evaluation over the p-adic integers and to
Frobenius-twisted evaluation. For existence alone it suffices that singletons
in the level groups are closed.

For Coleman's interpolation theorem (*Division Values in Local Fields*, Theorem 16)
we follow Sharifi, *Iwasawa Theory*, Theorem 5.4.9. We lift each level separately.
A single cluster point in a product synchronizes the different numbers of
norm iterations at each level.
-/

public section

open PowerSeries Filter Function Topology
open scoped PowerSeries.WithPiTopology

namespace TauCeti.GroupTower

variable {G : ℕ → Type*} [∀ n, Group (G n)] (r : GroupTower G)
  {R : Type*} [CommRing R] (p : ℕ) (σ : R ≃+* R)
  (e : ∀ n, R⟦X⟧ˣ →* G n)
  (he : ∀ n u, r n (e (n + 1) u) = e n (correctedNorm p σ u))

variable (hinj : Injective fun u : twistedNormFixedUnits p σ ↦ fun n ↦ e n u)

include he in
private theorem transition_eval_fixed (n : ℕ) (u : twistedNormFixedUnits p σ) :
    r n (((e (n + 1)).comp (twistedNormFixedUnits p σ).subtype) u) =
      ((e n).comp (twistedNormFixedUnits p σ).subtype) u := by
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, he,
    (mem_twistedNormFixedUnits p σ).mp u.property]

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  (hc : Continuous σ.symm)

variable [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
  [∀ n, TopologicalSpace (G n)]
  (hcont : ∀ n, Continuous (e n))
  (hrange : ∀ n, Set.range (r.proj n) ⊆ Set.range (e n))

include he hp hσ hc hcont in
/-- A norm-compatible family whose coordinates lift individually can be interpolated by
a single fixed point of the corrected norm. -/
theorem exists_correctedNorm_eq_self [∀ n, T1Space (G n)] (x : r.lim)
    (hx : ∀ n, r.proj n x ∈ Set.range (e n)) :
    ∃ v : R⟦X⟧ˣ, correctedNorm p σ v = v ∧ ∀ k, e k v = r.proj k x := by
  choose u hu using hx
  let a := fun n k : ℕ ↦ (correctedNorm p σ)^[n - k] (u n)
  obtain ⟨v, hv⟩ := exists_clusterPt_of_compactSpace (Filter.map a atTop)
  have hv' (k : ℕ) : MapClusterPt (v k) atTop
      (fun n ↦ (correctedNorm p σ)^[n] (u (n + k))) := by
    have hk : MapClusterPt (v k) atTop (fun n ↦ a n k) :=
      mapClusterPt_comp.mpr ((continuous_apply k).continuousAt.mapClusterPt hv)
    rw [← map_add_atTop_eq_nat k, ← mapClusterPt_comp] at hk
    simpa only [comp_def, a, Nat.add_sub_cancel] using hk
  have hf (k : ℕ) := correctedNorm_eq_self_of_mapClusterPt p σ hp hσ hc
    (u := fun n ↦ u (n + k)) (hv' k)
  have heq (k : ℕ) : v k = v 0 := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have h : correctedNorm p σ (v (k + 1)) = v k := by
        apply (isClosed_eq ((continuous_correctedNorm p σ hc).comp
          (continuous_apply (k + 1))) (continuous_apply k)).mem_of_mapClusterPt
          (f := a) (b := atTop) hv
        filter_upwards [eventually_ge_atTop (k + 1)] with n hn
        simp only [comp_apply, a]
        exact (iterate_succ_apply' _ (n - (k + 1)) (u n)).symm.trans
          (congrArg (fun m ↦ (correctedNorm p σ)^[m] (u n)) (by omega))
      exact (hf _).symm.trans (h.trans ih)
  refine ⟨v 0, hf 0, fun k ↦ ?_⟩
  rw [← heq k]
  have hs := (isClosed_singleton (x := r.proj k x)).preimage (hcont k)
  simpa only [Set.mem_preimage, Set.mem_singleton_iff] using
    hs.mem_of_mapClusterPt (hv' k) (Eventually.of_forall fun n ↦
      r.apply_iterate_eq_proj (correctedNorm p σ) (fun n ↦ e n) he x k n (hu (n + k)))

include he hp hσ hc hcont hrange hinj in
private theorem bijective_lift_fixed [∀ n, T1Space (G n)] :
    Bijective (r.lift (fun n ↦ (e n).comp (twistedNormFixedUnits p σ).subtype)
      (r.transition_eval_fixed p σ e he)) := by
  refine ⟨fun u v h ↦ hinj (funext fun n ↦ ?_), fun x ↦ ?_⟩
  · simpa using congrArg (r.proj n) h
  obtain ⟨v, hv, h⟩ :=
    r.exists_correctedNorm_eq_self p σ e he hc hp hσ hcont x
      (fun n ↦ hrange n (Set.mem_range_self x))
  refine ⟨⟨v, (mem_twistedNormFixedUnits p σ).mpr hv⟩, r.lim_ext fun n ↦ ?_⟩
  simpa using h n

variable [∀ n, T2Space (G n)]

/-- The interpolation isomorphism for a separating family of finite-level evaluations. -/
noncomputable def colemanInterpolation
    (he : ∀ n u, r n (e (n + 1) u) = e n (correctedNorm p σ u))
    (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
    (hc : Continuous σ.symm)
    (hcont : ∀ n, Continuous (e n))
    (hrange : ∀ n, Set.range (r.proj n) ⊆ Set.range (e n))
    (hinj : Injective fun u : twistedNormFixedUnits p σ ↦ fun n ↦ e n u) :
    r.lim ≃ₜ* twistedNormFixedUnits p σ :=
  letI := compactSpace_twistedNormFixedUnits p σ hc
  (ContinuousMulEquiv.ofBijectiveOfCompact _
    (r.continuous_lift (fun n ↦ (e n).comp (twistedNormFixedUnits p σ).subtype)
      (r.transition_eval_fixed p σ e he) (fun n ↦ (hcont n).comp continuous_subtypeVal))
    (r.bijective_lift_fixed p σ e he hinj hc hp hσ hcont hrange)).symm

include he hp hσ hc hcont hrange hinj

/-- Inverse interpolation is evaluation at every level. -/
@[simp]
theorem coe_colemanInterpolation_symm (u : twistedNormFixedUnits p σ) (n : ℕ) :
    ((r.colemanInterpolation p σ e he hp hσ hc hcont hrange hinj).symm u).val n =
      e n u := by
  have := compactSpace_twistedNormFixedUnits p σ hc
  simp [colemanInterpolation]

/-- Evaluating the interpolant recovers the corresponding limit coordinate. -/
@[simp]
theorem eval_colemanInterpolation (x : r.lim) (n : ℕ) :
    e n (r.colemanInterpolation p σ e he hp hσ hc hcont hrange hinj x) = r.proj n x := by
  rw [← r.coe_colemanInterpolation_symm p σ e he hinj hc hp hσ hcont hrange,
    ContinuousMulEquiv.symm_apply_apply, proj_apply]

end TauCeti.GroupTower

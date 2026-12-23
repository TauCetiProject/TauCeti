/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.Frobenius.Limit
public import TauCeti.Topology.Algebra.Group.Tower
import TauCeti.Topology.Algebra.ContinuousMulEquiv
import TauCeti.Topology.MapClusterPt

/-!
# Coleman interpolation by compactness

For a prime p and a Frobenius lift with continuous inverse on compact Hausdorff
p-adically complete topological coefficients with regular p, continuous evaluations
intertwining the transitions identify a Hausdorff tower limit with the fixed units
if they separate fixed units and cover the projection ranges.

See Coleman, *Division Values in Local Fields*, Theorem 16 and Sharifi,
*Iwasawa Theory*, Theorem 5.4.9.
-/

public section

open PowerSeries Filter Function Topology
open scoped PowerSeries.WithPiTopology
namespace TauCeti.GroupTower
variable {G : ℕ → Type*} [∀ n, Group (G n)] (r : GroupTower G)
  {R : Type*} [CommRing R] (p : ℕ) (σ : R ≃+* R) (e : ∀ n, R⟦X⟧ˣ →* G n)
  (he : ∀ n u, r n (e (n + 1) u) = e n (correctedNorm p σ u))
  (hinj : Injective fun u : correctedNormFixedUnits p σ ↦ fun n ↦ e n u)
include he in
private theorem transition_eval_fixed (n : ℕ) (u : correctedNormFixedUnits p σ) :
    r n (((e (n + 1)).comp (correctedNormFixedUnits p σ).subtype) u) =
      ((e n).comp (correctedNormFixedUnits p σ).subtype) u := by
  simp only [MonoidHom.comp_apply, Subgroup.coe_subtype, he,
    (mem_correctedNormFixedUnits p σ).mp u.property]

variable [TopologicalSpace R] [IsTopologicalRing R] [CompactSpace R] [T2Space R]
  (hc : Continuous σ.symm) [Fact p.Prime] [IsAdicComplete (Ideal.span {(p : R)}) R]
  (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
  [∀ n, TopologicalSpace (G n)] (hcont : ∀ n, Continuous (e n))
  (hrange : ∀ n, Set.range (r.proj n) ⊆ Set.range (e n))
include hp hσ hc in
/-- Continuous functions intertwining the corrected norm with the transitions interpolate
any individually liftable family in a T1 limit by a single fixed unit. -/
theorem exists_correctedNorm_eq_self_and_eval_eq_proj [T1Space r.lim]
    (e : ∀ n, R⟦X⟧ˣ → G n) (he : ∀ n u, r n (e (n + 1) u) = e n (correctedNorm p σ u))
    (hcont : ∀ n, Continuous (e n)) (x : r.lim) (hx : ∀ n, r.proj n x ∈ Set.range (e n)) :
    ∃ v : R⟦X⟧ˣ, correctedNorm p σ v = v ∧ ∀ k, e k v = r.proj k x := by
  choose u hu using hx
  let M := correctedNorm p σ
  obtain ⟨v, -, hv⟩ := isCompact_univ.exists_mapClusterPt
    (u := fun n ↦ M^[n] (u n)) (f := atTop) (by simp)
  have hf := correctedNorm_eq_self_of_mapClusterPt p σ hp hσ hc tendsto_id (u := u) hv
  let y : r.lim := ⟨fun k ↦ e k v, (r.mem_lim).mpr fun k ↦ by rw [he, hf]⟩
  suffices h : x ⤳ y from ⟨v, hf, fun k ↦ by
    simpa only [proj_apply, y] using congrArg (r.proj k) h.eq.symm⟩
  rw [subtype_specializes_iff, specializes_pi]
  intro k
  let a := fun n ↦ M^[n] (u (n + k))
  have hk : MapClusterPt v atTop (M^[k] ∘ a) := by
    rw [← map_add_atTop_eq_nat k, ← mapClusterPt_comp] at hv
    simpa only [comp_def, a, Nat.add_comm _ k, iterate_add_apply] using hv
  obtain ⟨w, -, hw, hwv⟩ := isCompact_univ.exists_mapClusterPt_of_comp
    (u := a) (Eventually.of_forall fun _ ↦ Set.mem_univ _)
    ((continuous_correctedNorm p σ hc).iterate k).continuousOn hk
  have hfixed := correctedNorm_eq_self_of_mapClusterPt p σ hp hσ hc tendsto_id
    (u := fun n ↦ u (n + k)) hw
  rw [iterate_fixed hfixed] at hwv
  subst w
  apply specializes_iff_mem_closure.mpr
  refine (isClosed_closure.preimage (hcont k)).mem_of_mapClusterPt hw
    (Eventually.of_forall fun n ↦ subset_closure (Set.mem_singleton_iff.mpr ?_))
  simpa only [proj_apply, a] using r.apply_iterate_eq_proj M e x k n
    (fun i _ _ ↦ he i) (hu (n + k))

include he hp hσ hc hcont hrange hinj in
private theorem bijective_lift_fixed [T1Space r.lim] :
    Bijective (r.lift (fun n ↦ (e n).comp (correctedNormFixedUnits p σ).subtype)
      (r.transition_eval_fixed p σ e he)) := by
  refine ⟨fun u v h ↦ hinj (funext fun n ↦ ?_), fun x ↦ ?_⟩
  · simpa using congrArg (r.proj n) h
  obtain ⟨v, hv, h⟩ := r.exists_correctedNorm_eq_self_and_eval_eq_proj p σ hc hp hσ
    (fun n ↦ e n) he hcont x (fun n ↦ hrange n (Set.mem_range_self x))
  refine ⟨⟨v, (mem_correctedNormFixedUnits p σ).mpr hv⟩, r.lim_ext fun n ↦ ?_⟩
  simpa using h n

variable [T2Space r.lim]

/-- The interpolation isomorphism for continuous evaluations separating fixed units
and covering the projection ranges of a Hausdorff limit. -/
noncomputable def colemanInterpolation
    (he : ∀ n u, r n (e (n + 1) u) = e n (correctedNorm p σ u))
    (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
    (hc : Continuous σ.symm) (hcont : ∀ n, Continuous (e n))
    (hrange : ∀ n, Set.range (r.proj n) ⊆ Set.range (e n))
    (hinj : Injective fun u : correctedNormFixedUnits p σ ↦ fun n ↦ e n u) :
    r.lim ≃ₜ* correctedNormFixedUnits p σ :=
  letI := compactSpace_correctedNormFixedUnits p σ hc
  (ContinuousMulEquiv.ofBijectiveOfCompact _
    (r.continuous_lift (fun n ↦ (e n).comp (correctedNormFixedUnits p σ).subtype)
      (r.transition_eval_fixed p σ e he) (fun i ↦ (hcont i).comp continuous_subtypeVal))
    (r.bijective_lift_fixed p σ e he hinj hc hp hσ hcont hrange)).symm

/-- Inverse interpolation is evaluation at every level. -/
@[simp] theorem coe_colemanInterpolation_symm
    (he : ∀ n u, r n (e (n + 1) u) = e n (correctedNorm p σ u))
    (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
    (hc : Continuous σ.symm) (hcont : ∀ n, Continuous (e n))
    (hrange : ∀ n, Set.range (r.proj n) ⊆ Set.range (e n))
    (hinj : Injective fun u : correctedNormFixedUnits p σ ↦ fun n ↦ e n u)
    (u : correctedNormFixedUnits p σ) (n : ℕ) :
    ((r.colemanInterpolation p σ e he hp hσ hc hcont hrange hinj).symm u).val n = e n u := by
  have := compactSpace_correctedNormFixedUnits p σ hc
  simp [colemanInterpolation]

/-- Evaluating the interpolant recovers the corresponding limit coordinate. -/
@[simp] theorem eval_colemanInterpolation
    (he : ∀ n u, r n (e (n + 1) u) = e n (correctedNorm p σ u))
    (hp : IsSMulRegular R (p : R)) (hσ : TauCeti.DeltaRing.IsFrobeniusLift p σ.toRingHom)
    (hc : Continuous σ.symm) (hcont : ∀ n, Continuous (e n))
    (hrange : ∀ n, Set.range (r.proj n) ⊆ Set.range (e n))
    (hinj : Injective fun u : correctedNormFixedUnits p σ ↦ fun n ↦ e n u)
    (x : r.lim) (n : ℕ) :
    e n (r.colemanInterpolation p σ e he hp hσ hc hcont hrange hinj x) = r.proj n x := by
  rw [← r.coe_colemanInterpolation_symm p σ e he hp hσ hc hcont hrange hinj,
    ContinuousMulEquiv.symm_apply_apply, proj_apply]

end TauCeti.GroupTower

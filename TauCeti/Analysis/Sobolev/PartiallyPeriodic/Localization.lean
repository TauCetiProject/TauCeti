/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.WholeSpace
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import TauCeti.Analysis.Calculus.BumpFunction.LatticePartition
import TauCeti.Algebra.BigOperators.MultiIndexChoose
import TauCeti.Analysis.Normed.Group.HasSumSq
import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Analysis.Sobolev.Leibniz
import TauCeti.MeasureTheory.Function.Lp.LIntegralRpow
import TauCeti.MeasureTheory.Group.FundamentalDomain.Trivial
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete
import TauCeti.MeasureTheory.Group.FundamentalDomain.Invariant
import TauCeti.Topology.Algebra.Group.DiscreteSubgroup
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Localisation of partially periodic Sobolev functions

Let `Λ` be a discrete group of periods of `E = EuclideanSpace ℝ (Fin n)`, with real span `V`, and
let `π : E → V` be the orthogonal projection. Multiplication by `χ ∘ π`, for `χ` smooth with compact
support on `V`, maps the mixed Sobolev space `Hᵏ_Λ` boundedly to the Sobolev space `Hᵏ(E)`, which is
`Hᵏ_Λ` for `Λ = 0`. If the translates of `χ` by `Λ` sum to `1`, then a function `u` in `Hᵏ_Λ` is the
locally finite sum of the translates of `(χ ∘ π) u`, and the norm of `(χ ∘ π) u` in `Hᵏ(E)` is
equivalent to the norm of `u` in `Hᵏ_Λ`. In this way estimates on the whole space transfer to
partially periodic functions.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.localize χ`: the bounded operator `u ↦ (χ ∘ π) u` from `Hᵏ_Λ` to
  `Hᵏ(E)`.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.exists_hasSum_translates_eq_one`: there is a smooth function
  with compact support on `V` whose translates by `Λ` sum to `1`.
* `TauCeti.PartiallyPeriodicSobolev.locallyFinite_support_translate`: the translates of `χ ∘ π` by
  `Λ` have locally finite supports.
* `TauCeti.PartiallyPeriodicSobolev.hasSum_localize_sub`: `u = ∑ λ, τ_λ ((χ ∘ π) u)` almost
  everywhere.
* `TauCeti.PartiallyPeriodicSobolev.exists_norm_le_mul_norm_localize`: the bound of the norm of `u`
  by that of `(χ ∘ π) u`, which with the boundedness of `localize` gives the equivalence of norms.

## Proof

The weak derivatives of `(χ ∘ π) u` are built one derivative at a time from the Leibniz rule. Along
the way they are shown to vanish outside the tube `π ⁻¹' tsupport χ`, and their translates by `Λ`
are shown to sum to the derivatives of `u`: this holds because the translates of the derivatives of
`χ ∘ π` sum to zero. A point of `E` lies in at most `N` translates of the tube, so the square of the
sum is at most `N` times the sum of the squares, and unfolding the integral over `E` gives
`‖u‖² ≤ N ‖(χ ∘ π) u‖²`.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Pointwise Topology

namespace TauCeti.PartiallyPeriodicSobolev

variable {n : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} {k : ℕ}
  {F : Set (EuclideanSpace ℝ (Fin n))}

variable (Λ) in
/-- The orthogonal projection of the covering space to the real span of the periods. -/
noncomputable abbrev spanProjection :
    EuclideanSpace ℝ (Fin n) →L[ℝ] Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) :=
  (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n)))).orthogonalProjectionOnto

/-- A period, as an element of the span of the periods. -/
abbrev periodInSpan (a : Λ) : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) :=
  ⟨a, Submodule.subset_span a.property⟩

/-- The projection to the span of the periods fixes the periods. -/
theorem spanProjection_coe (a : Λ) :
    spanProjection Λ (a : EuclideanSpace ℝ (Fin n)) = periodInSpan a :=
  Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (periodInSpan a)

/-- Translating a point by a period translates its projection by the same period. -/
theorem spanProjection_sub (x : EuclideanSpace ℝ (Fin n)) (a : Λ) :
    spanProjection Λ (x - a) = spanProjection Λ x - periodInSpan a := by
  rw [map_sub, spanProjection_coe]

section Tube

variable [DiscreteTopology Λ]
  {K : Set (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))))}

/-- A point lies in boundedly many translates of the tube over a compact set. -/
private theorem exists_encard_le (hK : IsCompact K) : ∃ N : ℕ, ∀ x : EuclideanSpace ℝ (Fin n),
    {a : Λ | a +ᵥ x ∈ spanProjection Λ ⁻¹' K}.encard ≤ N := by
  obtain ⟨N, hN⟩ := Λ.exists_forall_encard_vadd_mem_le (hK.image continuous_subtypeVal)
  refine ⟨N, fun x ↦ (encard_le_encard fun a ha ↦ ?_).trans (hN (spanProjection Λ x))⟩
  refine ⟨spanProjection Λ (a +ᵥ x), ha, ?_⟩
  rw [AddSubgroup.vadd_def, vadd_eq_add, map_add, spanProjection_coe]
  rfl

/-- Only finitely many translates of the tube over a compact set meet a compact set. -/
private theorem finite_setOf_exists_mem (hK : IsCompact K) {B : Set (EuclideanSpace ℝ (Fin n))}
    (hB : IsCompact B) : {a : Λ | ∃ y ∈ B, spanProjection Λ (y - a) ∈ K}.Finite := by
  have hC : IsCompact ((fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ p.1 - p.2) ''
      (((fun y ↦ (spanProjection Λ y : EuclideanSpace ℝ (Fin n))) '' B) ×ˢ
        ((↑) '' K : Set (EuclideanSpace ℝ (Fin n))))) :=
    ((hB.image (continuous_subtypeVal.comp (spanProjection Λ).continuous)).prod
      (hK.image continuous_subtypeVal)).image continuous_sub
  refine (Λ.finite_preimage_coe_of_isCompact hC).subset ?_
  rintro a ⟨y, hy, hya⟩
  refine ⟨(_, _), ⟨⟨y, hy, rfl⟩, ⟨_, hya, rfl⟩⟩, ?_⟩
  rw [spanProjection_sub]
  simp

/-- **The translates by `Λ` of a function on the tube over a compact set are locally finite.** -/
theorem locallyFinite_support_translate
    {χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ} (hχc : HasCompactSupport χ) :
    LocallyFinite fun a : Λ ↦ support fun x ↦ χ (spanProjection Λ (x - a)) := fun x ↦ by
  refine ⟨Metric.closedBall x 1, Metric.closedBall_mem_nhds x one_pos,
    (finite_setOf_exists_mem hχc.isCompact (isCompact_closedBall x 1)).subset ?_⟩
  rintro a ⟨y, hy, hyB⟩
  exact ⟨y, hyB, subset_tsupport _ hy⟩

end Tube

/-! ### Derivatives of the cutoff function -/

section Cutoff

variable {χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ}
  {K : Set (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))))}

/-- The derivative of `χ` in the direction of the projection of the `i`-th coordinate vector. -/
private noncomputable def cutoffDeriv
    (χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ) (i : Fin n) :
    Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ :=
  fun v ↦ fderiv ℝ χ v (spanProjection Λ (EuclideanSpace.single i 1))

private theorem contDiff_cutoffDeriv (hχ : ContDiff ℝ ∞ χ) (i : Fin n) :
    ContDiff ℝ ∞ (cutoffDeriv χ i) :=
  (hχ.fderiv_right (by simp)).clm_apply contDiff_const

private theorem tsupport_cutoffDeriv_subset (hK : tsupport χ ⊆ K) (i : Fin n) :
    tsupport (cutoffDeriv χ i) ⊆ K :=
  (tsupport_fderiv_apply_subset ℝ _).trans hK

private theorem fderiv_comp_spanProjection (hχ : ContDiff ℝ ∞ χ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (fun y ↦ χ (spanProjection Λ y)) x (EuclideanSpace.single i 1) =
      cutoffDeriv χ i (spanProjection Λ x) := by
  have h := ((hχ.differentiable (by simp) (spanProjection Λ x)).hasFDerivAt.comp x
    (spanProjection Λ).hasFDerivAt).fderiv
  have h' : fderiv ℝ (fun y ↦ χ (spanProjection Λ y)) x =
      (fderiv ℝ χ (spanProjection Λ x)).comp (spanProjection Λ) := h
  rw [h', ContinuousLinearMap.comp_apply, cutoffDeriv]

/-- If the translates of a cutoff function sum to a constant, then the translates of its derivatives
sum to zero. -/
private theorem hasSum_cutoffDeriv [DiscreteTopology Λ] (hχ : ContDiff ℝ ∞ χ) (hKc : IsCompact K)
    (hK : tsupport χ ⊆ K) {c : ℝ}
    (hsum : ∀ x, HasSum (fun a : Λ ↦ χ (spanProjection Λ (x - a))) c) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    HasSum (fun a : Λ ↦ cutoffDeriv χ i (spanProjection Λ (x - a))) 0 := by
  classical
  set S := (finite_setOf_exists_mem hKc (isCompact_closedBall x 1)).toFinset
  have hnot {a : Λ} (ha : a ∉ S) {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ Metric.closedBall x 1) :
      spanProjection Λ (y - a) ∉ K := fun h ↦
    ha ((finite_setOf_exists_mem hKc (isCompact_closedBall x 1)).mem_toFinset.2 ⟨y, hy, h⟩)
  -- Near `x` the sum over all of `Λ` is the finite sum over `S`.
  have hconst : (fun y ↦ ∑ a ∈ S, χ (spanProjection Λ (y - a))) =ᶠ[𝓝 x] fun _ ↦ c := by
    filter_upwards [Metric.closedBall_mem_nhds x one_pos] with y hy
    exact (hasSum_sum_of_ne_finset_zero fun a ha ↦
      image_eq_zero_of_notMem_tsupport fun h ↦ hnot ha hy (hK h)).unique (hsum y)
  have hderiv (a : Λ) : HasFDerivAt (fun y ↦ χ (spanProjection Λ (y - a)))
      ((fderiv ℝ χ (spanProjection Λ (x - a))).comp (spanProjection Λ)) x :=
    (hχ.differentiable (by simp) _).hasFDerivAt.comp x
      ((spanProjection Λ).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const _))
  have hzero : ∑ a ∈ S, cutoffDeriv χ i (spanProjection Λ (x - a)) = 0 := by
    have h1 := (HasFDerivAt.fun_sum fun a (_ : a ∈ S) ↦ hderiv a).unique
      ((hasFDerivAt_const c x).congr_of_eventuallyEq hconst)
    have h2 := DFunLike.congr_fun h1 (EuclideanSpace.single i 1)
    simpa [cutoffDeriv] using h2
  rw [← hzero]
  exact hasSum_sum_of_ne_finset_zero fun a ha ↦ image_eq_zero_of_notMem_tsupport fun h ↦
    hnot ha (Metric.mem_closedBall_self zero_le_one) (tsupport_cutoffDeriv_subset hK i h)

end Cutoff

/-! ### Weak derivatives of the localised function -/

section Family

variable {χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ}
  {K : Set (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))))}

/-- What is proved about the weak derivatives `p` of `(χ ∘ π) u` in terms of the corresponding
derivatives `q` of `u`: square integrability, vanishing outside the tube over `K`, and the sum of
the translates. -/
private def IsPiece (χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ)
    (K : Set (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n)))))
    (q p : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemLp p 2 ∧ (∀ᵐ x, spanProjection Λ x ∉ K → p x = 0) ∧
    ∀ c : ℝ, (∀ x, HasSum (fun a : Λ ↦ χ (spanProjection Λ (x - a))) c) →
      ∀ᵐ x, HasSum (fun a : Λ ↦ p (x - a)) (c * q x)

variable [DiscreteTopology Λ]

/-- Multiplication by a cutoff function supported in the tube over a compact set is bounded from
`L²` over a fundamental domain to `L²` of the covering space. -/
private theorem exists_eLpNorm_cutoff_mul_le (hF : IsAddFundamentalDomain Λ F volume)
    (hχ : Continuous χ) (hKc : IsCompact K) (hK : tsupport χ ⊆ K) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ q : EuclideanSpace ℝ (Fin n) → ℝ, AEStronglyMeasurable q →
      (∀ a ∈ Λ, (fun x ↦ q (x + a)) =ᵐ[volume] q) →
      eLpNorm (fun x ↦ χ (spanProjection Λ x) * q x) 2 volume ≤
        C * eLpNorm q 2 (volume.restrict F) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨N, hN⟩ := exists_encard_le hKc
  have hT : MeasurableSet (spanProjection Λ ⁻¹' K) :=
    hKc.measurableSet.preimage (spanProjection Λ).continuous.measurable
  obtain ⟨M, hM⟩ := (HasCompactSupport.of_support_subset_isCompact hKc
    ((subset_tsupport χ).trans hK)).exists_bound_of_continuous hχ
  refine ⟨ENNReal.ofReal M * (N : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal), by finiteness,
    fun q hqm hq ↦ ?_⟩
  calc eLpNorm (fun x ↦ χ (spanProjection Λ x) * q x) 2 volume
      ≤ ENNReal.ofReal M * eLpNorm ((spanProjection Λ ⁻¹' K).indicator q) 2 volume := by
        refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul
          ((hχ.comp (spanProjection Λ).continuous).aestronglyMeasurable.mul hqm)
          (.of_forall fun x ↦ ?_) 2
        by_cases hx : spanProjection Λ x ∈ K
        · rw [indicator_of_mem (mem_preimage.2 hx), Pi.mul_apply, comp_apply, norm_mul]
          gcongr
          exact hM _
        · have hχx : χ (spanProjection Λ x) = 0 :=
            image_eq_zero_of_notMem_tsupport fun h ↦ hx (hK h)
          simp [hχx, hx]
    _ = ENNReal.ofReal M * eLpNorm q 2 (volume.restrict (spanProjection Λ ⁻¹' K)) := by
        rw [eLpNorm_indicator_eq_eLpNorm_restrict hT.nullMeasurableSet]
    _ ≤ ENNReal.ofReal M * ((N : ℝ≥0∞) ^ (1 / (2 : ℝ≥0∞).toReal) *
          eLpNorm q 2 (volume.restrict F)) := by
        gcongr
        exact hF.eLpNorm_restrict_le_of_encard_le (Λ.forall_vadd_ae_eq_iff.2 hq) hqm hT hN
          two_ne_zero ENNReal.ofNat_ne_top
    _ = _ := (mul_assoc ..).symm

private theorem isPiece_mul (hF : IsAddFundamentalDomain Λ F volume) (hχ : ContDiff ℝ ∞ χ)
    (hKc : IsCompact K) (hK : tsupport χ ⊆ K) {q : EuclideanSpace ℝ (Fin n) → ℝ}
    (hqm : AEStronglyMeasurable q) (hq : ∀ a ∈ Λ, (fun x ↦ q (x + a)) =ᵐ[volume] q)
    (hqF : MemLp q 2 (volume.restrict F)) :
    IsPiece χ K q fun x ↦ χ (spanProjection Λ x) * q x := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hzero {v} (hv : v ∉ K) : χ v = 0 := image_eq_zero_of_notMem_tsupport fun h ↦ hv (hK h)
  refine ⟨?_, .of_forall fun x hx ↦ mul_eq_zero_of_left (hzero hx) _, fun c hc ↦ ?_⟩
  · obtain ⟨C, hC, hle⟩ := exists_eLpNorm_cutoff_mul_le hF hχ.continuous hKc hK
    exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2
      ((hle q hqm hq).trans_lt (ENNReal.mul_lt_top hC.lt_top hqF.eLpNorm_lt_top))
  · have hall : ∀ᵐ x, ∀ a : Λ, q (x + -(a : EuclideanSpace ℝ (Fin n))) = q x :=
      ae_all_iff.2 fun a ↦ hq _ (Λ.neg_mem a.property)
    filter_upwards [hall] with x hx
    refine Eq.mpr (congrArg (HasSum · _) (funext fun a ↦ ?_)) ((hc x).mul_right (q x))
    simp only [sub_eq_add_neg, hx a]

private theorem IsPiece.congr {q p p' : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPiece χ K q p)
    (hp : p =ᵐ[volume] p') : IsPiece χ K q p' := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  refine ⟨h.1.ae_eq hp, ?_, fun c hc ↦ ?_⟩
  · filter_upwards [h.2.1, hp] with x hx hpx hxK using hpx ▸ hx hxK
  · have hall : ∀ᵐ x, ∀ a : Λ, p (x - a) = p' (x - a) := ae_all_iff.2 fun a ↦
      (measurePreserving_sub_right volume (a : EuclideanSpace ℝ (Fin n))).quasiMeasurePreserving.ae
        hp
    filter_upwards [h.2.2 c hc, hall] with x hx hpx
    simpa only [hpx] using hx

/-- The two terms of the Leibniz rule: the translates of the first sum to zero. -/
private theorem IsPiece.add_cutoffDeriv (hχ : ContDiff ℝ ∞ χ) (hKc : IsCompact K)
    (hK : tsupport χ ⊆ K) {i : Fin n} {q q' p p' : EuclideanSpace ℝ (Fin n) → ℝ}
    (h : IsPiece χ K q' p) (h' : IsPiece (cutoffDeriv χ i) K q p') : IsPiece χ K q' (p + p') := by
  refine ⟨h.1.add h'.1, ?_, fun c hc ↦ ?_⟩
  · filter_upwards [h.2.1, h'.2.1] with x hx hx' hxK
    rw [Pi.add_apply, hx hxK, hx' hxK, add_zero]
  · filter_upwards [h.2.2 c hc, h'.2.2 0 (hasSum_cutoffDeriv hχ hKc hK hc i)] with x hx hx'
    simpa only [Pi.add_apply, zero_mul, add_zero] using hx.add hx'

/-- The weak derivatives of `(χ ∘ π) u`. -/
private theorem exists_family_mul (hF : IsAddFundamentalDomain Λ F volume) (hKc : IsCompact K) (k)
    {χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hK : tsupport χ ⊆ K) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ} (hg : IsWeakDerivFamily k u g)
    (hum : AEStronglyMeasurable u) (hu : ∀ a ∈ Λ, (fun x ↦ u (x + a)) =ᵐ[volume] u)
    (hgF : ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → MemLp (g α) 2 (volume.restrict F)) :
    ∃ h, IsWeakDerivFamily k (fun x ↦ χ (spanProjection Λ x) * u x) h ∧
      ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → IsPiece χ K (g α) (h α) := by
  have hzero := isPiece_mul hF hχ hKc hK hum hu (hg.zero_eq ▸ hgF 0 (by simp))
  induction k generalizing χ u g with
  | zero =>
    refine ⟨fun _ x ↦ χ (spanProjection Λ x) * u x,
      .intro rfl fun _ _ h ↦ (Nat.not_lt_zero _ h).elim, fun α hα ↦ ?_⟩
    have hα0 : α = 0 := funext fun j ↦
      Finset.sum_eq_zero_iff.1 (Nat.le_zero.1 hα) j (Finset.mem_univ j)
    rwa [hα0, hg.zero_eq]
  | succ k ih =>
    have hsum1 (i : Fin n) (α : Fin n → ℕ) (hα : ∑ j, α j ≤ k) :
        ∑ j, (α + Pi.single i 1 : Fin n → ℕ) j ≤ k + 1 := by
      simpa [Finset.sum_add_distrib] using hα
    have hdm (i : Fin n) : AEStronglyMeasurable (g (Pi.single i 1)) :=
      hg.aestronglyMeasurable hum _ (by simp)
    have hdp (i : Fin n) : ∀ a ∈ Λ, (fun x ↦ g (Pi.single i 1) (x + a)) =ᵐ[volume]
        g (Pi.single i 1) := fun a ha ↦ hg.comp_add_right_ae_eq (hu a ha) (by simp)
    choose a ha hap using fun i ↦ ih hχ hK (hg.shift i) (hdm i) (hdp i)
      (fun α hα ↦ hgF _ (hsum1 i α hα))
      (isPiece_mul hF hχ hKc hK (hdm i) (hdp i) (hgF _ (by simp)))
    choose b hb hbp using fun i ↦ ih (contDiff_cutoffDeriv hχ i)
      (tsupport_cutoffDeriv_subset hK i) (hg.mono k.le_succ) hum hu
      (fun α hα ↦ hgF α (hα.trans k.le_succ))
      (isPiece_mul hF (contDiff_cutoffDeriv hχ i) hKc (tsupport_cutoffDeriv_subset hK i) hum hu
        (hg.zero_eq ▸ hgF 0 (by simp)))
    have hd (i : Fin n) : HasWeakLineDerivOn volume ⊤ (fun x ↦ χ (spanProjection Λ x) * u x)
        ((fun x ↦ χ (spanProjection Λ x) * g (Pi.single i 1) x) +
          fun x ↦ cutoffDeriv χ i (spanProjection Λ x) * u x) (EuclideanSpace.single i 1) := by
      have h := (hg.hasWeakLineDerivOn_single i).contDiff_smul
        (hχ.comp (spanProjection Λ).contDiff)
      simp only [comp_def, fderiv_comp_spanProjection hχ, smul_eq_mul] at h
      exact h
    obtain ⟨h, hh, hab⟩ := IsWeakDerivFamily.exists_succ hd fun i ↦ (ha i).add (hb i)
    refine ⟨h, hh, fun α hα ↦ ?_⟩
    rcases eq_or_ne α 0 with rfl | h0
    · rwa [hh.zero_eq, hg.zero_eq]
    · obtain ⟨β, i, rfl, hβ⟩ := exists_eq_add_single h0
      exact ((hap i β (by omega)).add_cutoffDeriv hχ hKc hK (hbp i β (by omega))).congr
        (hab i β (by omega)).symm

/-- Unfolding: a function whose translates have boundedly many nonzero values at each point, and
sum to `q`, has at least the norm of `q` over a fundamental domain, up to a constant. -/
private theorem IsPiece.setLIntegral_le (hF : IsAddFundamentalDomain Λ F volume) {N : ℕ}
    (hN : ∀ x : EuclideanSpace ℝ (Fin n),
      {a : Λ | a +ᵥ x ∈ spanProjection Λ ⁻¹' K}.encard ≤ N)
    (hsum : ∀ x, HasSum (fun a : Λ ↦ χ (spanProjection Λ (x - a))) 1)
    {q p : EuclideanSpace ℝ (Fin n) → ℝ} (h : IsPiece χ K q p) :
    ∫⁻ x in F, ‖q x‖ₑ ^ 2 ≤ N * ∫⁻ x, ‖p x‖ₑ ^ 2 := by
  classical
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have hvanish : ∀ᵐ x, ∀ a : Λ, spanProjection Λ (x - a) ∉ K → p (x - a) = 0 :=
    ae_all_iff.2 fun a ↦ (measurePreserving_sub_right volume
      (a : EuclideanSpace ℝ (Fin n))).quasiMeasurePreserving.ae h.2.1
  have hpt : ∀ᵐ x, ‖q x‖ₑ ^ 2 ≤ N * ∑' a : Λ, ‖p (x - a)‖ₑ ^ 2 := by
    filter_upwards [hvanish, h.2.2 1 hsum] with x hx hqx
    -- The indices of the translates of the tube that contain `x`.
    have hcard : {a : Λ | spanProjection Λ (x - a) ∈ K}.encard ≤ N := by
      have hset : {a : Λ | spanProjection Λ (x - a) ∈ K} =
          Neg.neg ⁻¹' {a : Λ | a +ᵥ x ∈ spanProjection Λ ⁻¹' K} := by
        ext a
        simp [AddSubgroup.vadd_def, sub_eq_neg_add]
      rw [hset, encard_preimage_of_injective_subset_range neg_injective (by simp)]
      exact hN x
    simpa only [one_mul] using hqx.eNorm_sq_le_of_encard_le hx hcard
  have hpm (a : Λ) : AEMeasurable (fun x ↦ ‖p (x - a)‖ₑ ^ 2) (volume.restrict F) :=
    ((h.1.aestronglyMeasurable.comp_quasiMeasurePreserving (measurePreserving_sub_right volume
      (a : EuclideanSpace ℝ (Fin n))).quasiMeasurePreserving).eNorm.pow_const 2).restrict
  calc ∫⁻ x in F, ‖q x‖ₑ ^ 2 ≤ ∫⁻ x in F, N * ∑' a : Λ, ‖p (x - a)‖ₑ ^ 2 :=
        lintegral_mono_ae (ae_restrict_of_ae hpt)
    _ = N * ∑' a : Λ, ∫⁻ x in F, ‖p (x - a)‖ₑ ^ 2 := by
        rw [lintegral_const_mul' _ _ (ENNReal.natCast_ne_top N), lintegral_tsum hpm]
    _ = N * ∫⁻ x, ‖p x‖ₑ ^ 2 := by
        rw [hF.lintegral_eq_tsum' fun x ↦ ‖p x‖ₑ ^ 2]
        simp only [AddSubgroup.vadd_def, vadd_eq_add, AddSubgroup.coe_neg, sub_eq_neg_add]

end Family

/-! ### The localisation operator -/

section Localize

variable [DiscreteTopology Λ] {χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ}

/-- The weak derivatives of the localised function of an element of `Hᵏ_Λ`. -/
private theorem exists_family_localize (hF : IsAddFundamentalDomain Λ F volume)
    (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (x : sobolevSpace Λ k)
    {g : (Fin n → ℕ) → EuclideanSpace ℝ (Fin n) → ℝ}
    (hg : IsWeakDerivFamily k (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) g) :
    ∃ h, IsWeakDerivFamily k (fun z ↦ χ (spanProjection Λ z) *
        (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z) h ∧
      ∀ α : Fin n → ℕ, ∑ j, α j ≤ k → IsPiece χ (tsupport χ) (g α) (h α) :=
  exists_family_mul hF hχc.isCompact k hχ .rfl hg (AEEqFun.aestronglyMeasurable _)
    (fun _ ha ↦ ae_periodic x ha) fun _ hα ↦ memLp_of_isWeakDerivFamily hF x hg hα

/-- Multiplication by `χ ∘ π` is a bounded operator, by the closed graph theorem. -/
private theorem exists_localize (k : ℕ) (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    ∃ T : sobolevSpace Λ k →L[ℝ] sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k,
      ∀ x, (T x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] fun z ↦
        χ (spanProjection Λ z) * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  have hm (x : sobolevSpace Λ k) : AEStronglyMeasurable fun z ↦
      χ (spanProjection Λ z) * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z :=
    (hχ.continuous.comp (spanProjection Λ).continuous).aestronglyMeasurable.mul
      (AEEqFun.aestronglyMeasurable _)
  have hmem (x : sobolevSpace Λ k) :
      AEEqFun.mk _ (hm x) ∈ sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k := by
    obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
    obtain ⟨h, hh, hp⟩ := exists_family_localize hF hχ hχc x hg
    rw [mem_sobolevSpace_bot_iff, sobolevNormSq_congr_ae (AEEqFun.coeFn_mk _ (hm x)),
      sobolevNormSq_univ_lt_top_iff (hm x)]
    exact ⟨h, hh, fun α hα ↦ (hp α hα).1⟩
  let T : sobolevSpace Λ k →ₗ[ℝ] sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k :=
    { toFun := fun x ↦ ⟨_, hmem x⟩
      map_add' := fun x y ↦ sobolevSpace.ext <| by
        refine (AEEqFun.coeFn_mk _ (hm (x + y))).trans <| .trans ?_ (AEEqFun.coeFn_add _ _).symm
        filter_upwards [AEEqFun.coeFn_mk _ (hm x), AEEqFun.coeFn_mk _ (hm y),
          AEEqFun.coeFn_add x.val y.val] with z hx hy hxy
        rw [Pi.add_apply, hx, hy, Submodule.coe_add, hxy, Pi.add_apply, mul_add]
      map_smul' := fun c x ↦ sobolevSpace.ext <| by
        refine (AEEqFun.coeFn_mk _ (hm (c • x))).trans <| .trans ?_ (AEEqFun.coeFn_smul _ _).symm
        filter_upwards [AEEqFun.coeFn_mk _ (hm x), AEEqFun.coeFn_smul c x.val] with z hx hcx
        rw [RingHom.id_apply, Pi.smul_apply, hx, Submodule.coe_smul, hcx, Pi.smul_apply,
          smul_eq_mul, smul_eq_mul, mul_left_comm] }
  have hT (x) : (T x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] fun z ↦
      χ (spanProjection Λ z) * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z :=
    AEEqFun.coeFn_mk _ (hm x)
  -- The operator is bounded into `L²`, so its graph is closed.
  have hbot : IsAddFundamentalDomain (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) univ
      (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
    .univ_of_subsingleton volume
  obtain ⟨C, hC, hle⟩ := exists_eLpNorm_cutoff_mul_le hF hχ.continuous hχc.isCompact
    (subset_refl (tsupport χ))
  have hbound (x : sobolevSpace Λ k) : ‖toLpRestrict hbot (T x)‖ ≤ C.toReal * ‖x‖ := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (norm_toLpRestrict_le hF x)
      ENNReal.toReal_nonneg)
    rw [← toReal_eNorm, ← toReal_eNorm, ← ENNReal.toReal_mul]
    refine ENNReal.toReal_mono (by finiteness) ?_
    rw [Lp.eNorm_def, Lp.eNorm_def, eLpNorm_congr_ae ((toLpRestrict_ae_eq hbot (T x)).trans
      (ae_restrict_of_ae (hT x))), eLpNorm_congr_ae (toLpRestrict_ae_eq hF x),
      Measure.restrict_univ]
    exact hle _ (AEEqFun.aestronglyMeasurable _) fun _ ha ↦ ae_periodic x ha
  have hcont : Continuous fun x ↦ toLpRestrict hbot (T x) :=
    AddMonoidHomClass.continuous_of_bound ((toLpRestrict hbot).toLinearMap ∘ₗ T) C.toReal hbound
  exact ⟨⟨T, T.continuous_of_injective_comp_eq hcont (toLpRestrict hbot).continuous
    (toLpRestrict_injective hbot) fun _ ↦ rfl⟩, hT⟩

variable (k) in
/-- **The localisation operator** `u ↦ (χ ∘ π) u` from `Hᵏ_Λ` to the Sobolev space `Hᵏ` of the whole
space, for a smooth function `χ` with compact support on the span of the periods, where `π` is the
orthogonal projection to that span. -/
noncomputable def localize (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) :
    sobolevSpace Λ k →L[ℝ] sobolevSpace (⊥ : AddSubgroup (EuclideanSpace ℝ (Fin n))) k :=
  (exists_localize k hχ hχc).choose

/-- `localize` multiplies by `χ ∘ π`. -/
theorem localize_ae_eq (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ) (x : sobolevSpace Λ k) :
    (localize k hχ hχc x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] fun z ↦
      χ (spanProjection Λ z) * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z :=
  (exists_localize k hχ hχc).choose_spec x

/-- **Reconstruction**: if the translates of `χ` by the periods sum to `1`, then almost everywhere a
function in `Hᵏ_Λ` is the sum of the translates of its localisation. The sum is locally finite by
`locallyFinite_support_translate`. -/
theorem hasSum_localize_sub (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsum : ∀ v, HasSum (fun a : Λ ↦ χ (v - periodInSpan a)) 1) (x : sobolevSpace Λ k) :
    ∀ᵐ z, HasSum
      (fun a : Λ ↦ (localize k hχ hχc x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z - a))
      ((x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  have h₁ : ∀ᵐ z, ∀ a : Λ, (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
      (z + -(a : EuclideanSpace ℝ (Fin n))) = (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z :=
    ae_all_iff.2 fun a ↦ ae_periodic x (Λ.neg_mem a.property)
  have h₂ : ∀ᵐ z, ∀ a : Λ, (localize k hχ hχc x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z - a) =
      χ (spanProjection Λ (z - a)) * (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) (z - a) :=
    ae_all_iff.2 fun a ↦ (measurePreserving_sub_right volume
      (a : EuclideanSpace ℝ (Fin n))).quasiMeasurePreserving.ae (localize_ae_eq hχ hχc x)
  filter_upwards [h₁, h₂] with z hz₁ hz₂
  have h := (hsum (spanProjection Λ z)).mul_right
    ((x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) z)
  rw [one_mul] at h
  refine Eq.mpr (congrArg (HasSum · _) (funext fun a ↦ ?_)) h
  rw [hz₂, sub_eq_add_neg z, hz₁, ← sub_eq_add_neg, spanProjection_sub]

/-- **The localisation is bounded below**: if the translates of `χ` by the periods sum to `1`, then
the norm of `u` in `Hᵏ_Λ` is at most a constant times the norm of `(χ ∘ π) u` in `Hᵏ` of the whole
space. The constant is the square root of a bound for the number of translates of the support of
`χ ∘ π` that contain a given point, and does not depend on `k`. -/
theorem exists_norm_le_mul_norm_localize (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    (hsum : ∀ v, HasSum (fun a : Λ ↦ χ (v - periodInSpan a)) 1) :
    ∃ C : ℝ, ∀ (k : ℕ) (x : sobolevSpace Λ k), ‖x‖ ≤ C * ‖localize k hχ hχc x‖ := by
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  obtain ⟨N, hN⟩ := exists_encard_le (Λ := Λ) hχc.isCompact
  refine ⟨√N, fun k x ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_isWeakDerivFamily x
  obtain ⟨h, hh, hp⟩ := exists_family_localize hF hχ hχc x hg
  have hsum' (z : EuclideanSpace ℝ (Fin n)) :
      HasSum (fun a : Λ ↦ χ (spanProjection Λ (z - a))) 1 := by
    simpa only [spanProjection_sub] using hsum (spanProjection Λ z)
  have hsq : ‖x‖ₑ ^ 2 ≤ N * ‖localize k hχ hχc x‖ₑ ^ 2 := by
    rw [eNorm_sq_eq_sobolevNormSq hF, eNorm_sq_eq_sobolevNormSq (.univ_of_subsingleton volume),
      sobolevNormSq_congr_ae (localize_ae_eq hχ hχc x), hg.sobolevNormSq_eq, hh.sobolevNormSq_eq,
      derivativeFamilyNormSq_def, derivativeFamilyNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun α hα ↦ ?_
    rw [Measure.restrict_univ]
    exact (hp α ((Finset.Nat.mem_antidiagonalTuple.1 hα).trans_le
      (Nat.le_of_lt_succ (Finset.mem_range.1 hm)))).setLIntegral_le hF hN hsum'
  have hreal : ‖x‖ ^ 2 ≤ N * ‖localize k hχ hχc x‖ ^ 2 := by
    have := ENNReal.toReal_mono (by finiteness) hsq
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm, ENNReal.toReal_natCast]
      using this
  rw [← Real.sqrt_sq (norm_nonneg x), ← Real.sqrt_sq (norm_nonneg (localize k hχ hχc x)),
    ← Real.sqrt_mul (Nat.cast_nonneg N)]
  exact Real.sqrt_le_sqrt hreal

end Localize

/-! ### Existence of the cutoff function -/

variable (Λ) in
/-- **A smooth partition of unity by the translates of one function**: there is a nonnegative smooth
function with compact support on the span of a discrete group of periods whose translates by the
periods sum to `1`. -/
theorem exists_hasSum_translates_eq_one [DiscreteTopology Λ] :
    ∃ χ : Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))) → ℝ, ContDiff ℝ ∞ χ ∧
      HasCompactSupport χ ∧ (∀ v, 0 ≤ χ v) ∧
        ∀ v, HasSum (fun a : Λ ↦ χ (v - periodInSpan a)) 1 := by
  -- Integral coordinates on the span turn `Λ` into the integer lattice.
  let L : Submodule ℤ (EuclideanSpace ℝ (Fin n)) := Λ.toIntSubmodule
  have : DiscreteTopology L := inferInstanceAs (DiscreteTopology Λ)
  let V := Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n)))
  let M := ZLattice.comap ℝ L V.subtype
  have : DiscreteTopology M :=
    ZLattice.comap_discreteTopology ℝ L continuous_subtypeVal Subtype.val_injective
  have : IsZLattice ℝ M := ⟨Submodule.span_span_coe_preimage⟩
  let b := Module.finBasis ℤ M
  let φ : V ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℤ M)) :=
    (b.ofZLatticeBasis ℝ M).equivFun.toContinuousLinearEquiv.trans (EuclideanSpace.equiv _ ℝ).symm
  let toM : Λ ≃ M :=
    { toFun := fun a ↦ ⟨⟨a, Submodule.subset_span a.property⟩, a.property⟩
      invFun := fun m ↦ ⟨m, m.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let σ : Λ ≃ (Fin (Module.finrank ℤ M) → ℤ) := toM.trans b.equivFun.toEquiv
  have hσ (a : Λ) : φ (toM a : V) = latticePoint (σ a) := by
    ext i
    have h : φ (toM a : V) i = (b.ofZLatticeBasis ℝ M).repr (toM a : V) i := rfl
    rw [h, Module.Basis.ofZLatticeBasis_repr_apply, latticePoint_apply]
    rfl
  refine ⟨fun v ↦ latticeBump _ (φ v), contDiff_latticeBump.comp φ.contDiff,
    hasCompactSupport_latticeBump.comp_homeomorph φ.toHomeomorph,
    fun v ↦ latticeBump_nonneg _, fun v ↦ ?_⟩
  refine Eq.mpr (congrArg (HasSum · _) (funext fun a ↦ ?_))
    (σ.hasSum_iff.2 (hasSum_latticeBump_sub (φ v)))
  exact congrArg (latticeBump _) ((map_sub φ v _).trans (congrArg (φ v - ·) (hσ a)))

end TauCeti.PartiallyPeriodicSobolev

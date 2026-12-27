/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Operators
public import TauCeti.Analysis.InnerProductSpace.Projection.DiscreteSubgroup
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
import TauCeti.Analysis.Sobolev.BesselPotential.Embedding
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Interpolation
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Localization
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Translation
import TauCeti.Analysis.Sobolev.WeakDeriv.Classical
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The Sobolev embedding for partially periodic functions

Let `Λ` be a discrete group of periods of `E = EuclideanSpace ℝ (Fin n)`, with real span `V`, and
let `π : E → V` be the orthogonal projection. If `n + 2 j < 2 k`, then every function in the mixed
Sobolev space `Hᵏ_Λ` has a representative of class `Cʲ`. Its derivatives of order at most `j` are
bounded by a constant times the norm of `Hᵏ_Λ`, are uniformly continuous, and tend to zero as the
distance to `V` tends to infinity.

## Main definition

* `TauCeti.PartiallyPeriodicSobolev.toBoundedContinuousFunction`: for `n < 2 k`, the bounded linear
  map from `Hᵏ_Λ` to the bounded continuous functions that sends a function to its continuous
  representative.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.contDiff_toBoundedContinuousFunction`: the representative is of
  class `Cʲ` for `n + 2 j < 2 k`.
* `TauCeti.PartiallyPeriodicSobolev.lineDeriv_toBoundedContinuousFunction`: its partial derivatives
  are the representatives of the weak partial derivatives.
* `TauCeti.PartiallyPeriodicSobolev.exists_norm_iteratedFDeriv_toBoundedContinuousFunction_le`,
  `TauCeti.PartiallyPeriodicSobolev.tendsto_iteratedFDeriv_toBoundedContinuousFunction_zero`,
  `TauCeti.PartiallyPeriodicSobolev.uniformContinuous_iteratedFDeriv_toBoundedContinuousFunction`:
  bounds, decay and uniform continuity of the derivatives.
* `TauCeti.PartiallyPeriodicSobolev.tendstoUniformly_iteratedFDeriv_of_eventually_norm_le`:
  functions bounded in `Hᵏ_Λ` that converge in `L²_Λ` converge uniformly with their derivatives of
  order at most `j`, for `n + 2 j < 2 l` and `l < k`.

## Proof

The localisation `(χ ∘ π) u` of a function `u` in `Hᵏ_Λ` is in `Hᵏ(E)`, so for `n < 2 k` it has a
continuous representative that vanishes at infinity. This representative vanishes outside a tube of
which every point lies in boundedly many translates, and `u` is the sum of its translates. The
derivatives are treated one at a time.
-/

public section

open AddSubgroup (spanProjection periodInSpan)
open Filter Function MeasureTheory Set TopologicalSpace
open scoped BoundedContinuousFunction Topology ZeroAtInfty

namespace TauCeti.PartiallyPeriodicSobolev

variable {n k l : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]

/-! ### The continuous representative -/

omit [DiscreteTopology Λ] in
/-- The distance of a point to the span of the periods is at most its distance to a period. -/
private theorem norm_sub_spanProjection_le (z : EuclideanSpace ℝ (Fin n)) (a : Λ) :
    ‖z - spanProjection Λ z‖ ≤ ‖z - a‖ := by
  rw [← Submodule.starProjection_apply, ← dist_eq_norm, Submodule.dist_starProjection_eq_infDist,
    ← dist_eq_norm]
  exact Metric.infDist_le_dist_of_mem (Submodule.subset_span a.property)

/-- A continuous function that vanishes at infinity and outside a tube over a compact set has a
continuous sum of translates, which is bounded and tends to zero away from the span of the
periods. -/
private theorem exists_boundedContinuousFunction_hasSum
    {K : Set (Submodule.span ℝ (Λ : Set (EuclideanSpace ℝ (Fin n))))} (hK : IsCompact K) :
    ∃ N : ℕ, ∀ w : C₀(EuclideanSpace ℝ (Fin n), ℝ), (∀ z, spanProjection Λ z ∉ K → w z = 0) →
      ∃ v : EuclideanSpace ℝ (Fin n) →ᵇ ℝ, (∀ z, HasSum (fun a : Λ ↦ w (z - a)) (v z)) ∧
        ‖v‖ ≤ N * ‖w‖ ∧ Tendsto v (comap (fun z ↦ ‖z - spanProjection Λ z‖) atTop) (𝓝 0) := by
  obtain ⟨N, hN⟩ := exists_encard_spanProjection_sub_mem_le hK
  refine ⟨N, fun w hw ↦ ?_⟩
  have hfin (z : EuclideanSpace ℝ (Fin n)) : (support fun a : Λ ↦ w (z - a)).Finite :=
    (finite_of_encard_le_coe (hN z)).subset fun a ha ↦ by_contra fun h ↦ ha (hw _ h)
  have hsum (z : EuclideanSpace ℝ (Fin n)) :
      HasSum (fun a : Λ ↦ w (z - a)) (∑ᶠ a : Λ, w (z - a)) := by
    rw [finsum_eq_sum_of_support_subset _ (hfin z).coe_toFinset.ge]
    exact hasSum_sum_of_ne_finset_zero fun a ha ↦ by simpa using ha
  -- At most `N` summands do not vanish.
  have hbound (z : EuclideanSpace ℝ (Fin n)) (c : ℝ) (hc : 0 ≤ c) (h : ∀ a : Λ, ‖w (z - a)‖ ≤ c) :
      ‖∑ᶠ a : Λ, w (z - a)‖ ≤ N * c := by
    rw [finsum_eq_sum_of_support_subset _ (hfin z).coe_toFinset.ge]
    refine (norm_sum_le_of_le _ fun a _ ↦ h a).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    gcongr
    have h' := (encard_le_encard (s := support fun a : Λ ↦ w (z - a))
      fun a ha ↦ by_contra fun h ↦ ha (hw _ h)).trans (hN z)
    rw [← (hfin z).coe_toFinset, encard_coe_eq_coe_finsetCard] at h'
    exact_mod_cast h'
  have hcont : Continuous fun z ↦ ∑ᶠ a : Λ, w (z - a) := by
    refine continuous_finsum (fun a ↦ w.continuous.comp (continuous_id.sub continuous_const))
      fun z ↦ ⟨Metric.closedBall z 1, Metric.closedBall_mem_nhds z one_pos,
        (Λ.finite_setOf_exists_spanProjection_sub_mem hK (isCompact_closedBall z 1)).subset ?_⟩
    rintro a ⟨y, hy, hyB⟩
    exact ⟨y, hyB, by_contra fun h ↦ hy (hw _ h)⟩
  have hle (z : EuclideanSpace ℝ (Fin n)) : ‖∑ᶠ a : Λ, w (z - a)‖ ≤ N * ‖w‖ :=
    hbound z _ (norm_nonneg _) fun a ↦ w.toBCF.norm_coe_le_norm (z - a)
  refine ⟨.ofNormedAddCommGroup _ hcont _ hle, hsum,
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ (by positivity) hle, ?_⟩
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hw0 := Metric.tendsto_nhds.1 w.zero_at_infty' (ε / (N + 1)) (by positivity)
  rw [← Metric.cobounded_eq_cocompact, ← comap_norm_atTop, eventually_comap] at hw0
  obtain ⟨R, hR⟩ := eventually_atTop.1 hw0
  refine eventually_comap.2 (eventually_atTop.2 ⟨R, ?_⟩)
  rintro r hr z rfl
  rw [dist_zero_right]
  refine (hbound z (ε / (N + 1)) (by positivity) fun a ↦ ?_).trans_lt ?_
  · simpa using (hR _ (hr.trans (norm_sub_spanProjection_le z a)) (z - a) rfl).le
  · rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith

variable (Λ) in
private theorem exists_representative (hk : n < 2 * k) :
    ∃ C : ℝ, ∀ x : sobolevSpace Λ k, ∃ v : EuclideanSpace ℝ (Fin n) →ᵇ ℝ,
      (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] v ∧ ‖v‖ ≤ C * ‖x‖ ∧
        Tendsto v (comap (fun z ↦ ‖z - spanProjection Λ z‖) atTop) (𝓝 0) := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨χ, hχ, hχc, -, hsum⟩ := Λ.exists_hasSum_translates_eq_one
  obtain ⟨N, hN⟩ := exists_boundedContinuousFunction_hasSum hχc.isCompact
  let T : sobolevSpace Λ k →L[ℝ] C₀(EuclideanSpace ℝ (Fin n), ℝ) :=
    (Wkp.toZeroAtInfty (by simpa using hk)).comp
      ((wkpEquiv n k).toContinuousLinearMap.comp (localize k hχ hχc))
  refine ⟨N * ‖T‖, fun x ↦ ?_⟩
  have hT : (localize k hχ hχc x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] T x :=
    (value_wkpEquiv_ae_eq _).symm.trans (Wkp.value_ae_eq_toZeroAtInfty _ _)
  -- The representative vanishes outside the tube, being continuous.
  have hU : IsOpen {z | spanProjection Λ z ∉ tsupport χ} :=
    (isClosed_tsupport χ).isOpen_compl.preimage (spanProjection Λ).continuous
  have hzero : EqOn (T x) 0 {z | spanProjection Λ z ∉ tsupport χ} := by
    refine Measure.eqOn_open_of_ae_eq (μ := volume) ?_ hU (T x).continuous.continuousOn
      continuousOn_const
    refine (ae_restrict_iff' hU.measurableSet).2 ?_
    filter_upwards [hT, localize_ae_eq hχ hχc x] with z h₁ h₂ hz
    rw [← h₁, h₂, image_eq_zero_of_notMem_tsupport hz, zero_mul, Pi.zero_apply]
  obtain ⟨v, hv, hvn, hv0⟩ := hN (T x) fun z hz ↦ hzero hz
  refine ⟨v, ?_, hvn.trans ?_, hv0⟩
  · have hall : ∀ᵐ z, ∀ a : Λ, (localize k hχ hχc x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
        (z - a) = T x (z - a) := ae_all_iff.2 fun a ↦ (measurePreserving_sub_right volume
      (a : EuclideanSpace ℝ (Fin n))).quasiMeasurePreserving.ae hT
    filter_upwards [hasSum_localize_sub hχ hχc hsum x, hall] with z h₁ h₂
    simp only [h₂] at h₁
    exact h₁.unique (hv z)
  · rw [mul_assoc]
    gcongr
    exact T.le_opNorm x

/-- **The Sobolev embedding `Hᵏ_Λ → C_b`** for `n < 2 k`: the bounded linear map that sends an
element of `Hᵏ_Λ` to its continuous representative, which is a bounded function on the covering
space. -/
noncomputable def toBoundedContinuousFunction (hk : n < 2 * k) :
    sobolevSpace Λ k →L[ℝ] EuclideanSpace ℝ (Fin n) →ᵇ ℝ :=
  have h := (exists_representative Λ hk).choose_spec
  have huniq {v w : EuclideanSpace ℝ (Fin n) →ᵇ ℝ} (hvw : v =ᵐ[volume] w) : v = w :=
    DFunLike.coe_injective ((v.continuous.ae_eq_iff_eq volume w.continuous).1 hvw)
  LinearMap.mkContinuous
    { toFun := fun x ↦ (h x).choose
      map_add' := fun x y ↦ huniq <| by
        filter_upwards [(h (x + y)).choose_spec.1, (h x).choose_spec.1, (h y).choose_spec.1,
          AEEqFun.coeFn_add x.val y.val] with z h₁ h₂ h₃ h₄
        rw [FunLike.coe_add, Pi.add_apply, ← h₁, ← h₂, ← h₃, Submodule.coe_add,
          h₄, Pi.add_apply]
      map_smul' := fun c x ↦ huniq <| by
        filter_upwards [(h (c • x)).choose_spec.1, (h x).choose_spec.1,
          AEEqFun.coeFn_smul c x.val] with z h₁ h₂ h₃
        rw [RingHom.id_apply, ← h₁, FunLike.coe_smul, Pi.smul_apply, ← h₂, Submodule.coe_smul,
          h₃, Pi.smul_apply] }
    (exists_representative Λ hk).choose fun x ↦ (h x).choose_spec.2.1

/-- `toBoundedContinuousFunction hk x` is a representative of `x`. -/
theorem ae_eq_toBoundedContinuousFunction (hk : n < 2 * k) (x : sobolevSpace Λ k) :
    (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] toBoundedContinuousFunction hk x :=
  ((exists_representative Λ hk).choose_spec x).choose_spec.1

/-- `toBoundedContinuousFunction hk x` is the only continuous representative of `x`. -/
theorem toBoundedContinuousFunction_eq_of_ae_eq (hk : n < 2 * k) {x : sobolevSpace Λ k}
    {v : EuclideanSpace ℝ (Fin n) → ℝ} (hv : Continuous v)
    (hxv : (x : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] v) :
    ⇑(toBoundedContinuousFunction hk x) = v :=
  ((toBoundedContinuousFunction hk x).continuous.ae_eq_iff_eq volume hv).1
    ((ae_eq_toBoundedContinuousFunction hk x).symm.trans hxv)

/-- The continuous representative determines the element of `Hᵏ_Λ`. -/
theorem toBoundedContinuousFunction_injective (hk : n < 2 * k) :
    Injective (toBoundedContinuousFunction (Λ := Λ) hk) := fun x y h ↦
  sobolevSpace.ext <| (ae_eq_toBoundedContinuousFunction hk x).trans <| by
    rw [h]
    exact (ae_eq_toBoundedContinuousFunction hk y).symm

/-- The continuous representative does not depend on the order. -/
@[simp]
theorem toBoundedContinuousFunction_inclusion (hl : n < 2 * l) (h : l ≤ k) (x : sobolevSpace Λ k) :
    toBoundedContinuousFunction hl (inclusion h x) =
      toBoundedContinuousFunction (hl.trans_le (Nat.mul_le_mul_left 2 h)) x :=
  DFunLike.coe_injective <| toBoundedContinuousFunction_eq_of_ae_eq hl
    (toBoundedContinuousFunction _ x).continuous <| by
      rw [coe_inclusion]
      exact ae_eq_toBoundedContinuousFunction _ x

/-- The continuous representative of a translate is the translate of the continuous
representative. -/
@[simp]
theorem toBoundedContinuousFunction_translate_apply (hk : n < 2 * k)
    (a z : EuclideanSpace ℝ (Fin n)) (x : sobolevSpace Λ k) :
    toBoundedContinuousFunction hk (translate a x) z = toBoundedContinuousFunction hk x (z + a) :=
  congrFun (toBoundedContinuousFunction_eq_of_ae_eq hk
    ((toBoundedContinuousFunction hk x).continuous.comp (continuous_id.add continuous_const))
    ((translate_ae_eq a x).trans ((measurePreserving_add_right volume a).quasiMeasurePreserving.ae
      (ae_eq_toBoundedContinuousFunction hk x)))) z

/-- The continuous representative is periodic at every point. -/
theorem periodic_toBoundedContinuousFunction (hk : n < 2 * k) (x : sobolevSpace Λ k)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ Λ) :
    Periodic (toBoundedContinuousFunction hk x) a := fun z ↦ by
  rw [← toBoundedContinuousFunction_translate_apply, translate_of_mem ha]

/-- **Decay transverse to the periods**: the continuous representative tends to zero as the distance
to the span of the periods tends to infinity. -/
theorem tendsto_toBoundedContinuousFunction_zero (hk : n < 2 * k) (x : sobolevSpace Λ k) :
    Tendsto (toBoundedContinuousFunction hk x)
      (comap (fun z ↦ ‖z - spanProjection Λ z‖) atTop) (𝓝 0) :=
  ((exists_representative Λ hk).choose_spec x).choose_spec.2.2

/-! ### Derivatives -/

private theorem hasWeakLineDerivOn_toBoundedContinuousFunction (hk : n < 2 * k) (i : Fin n)
    (x : sobolevSpace Λ (k + 1)) :
    HasWeakLineDerivOn volume ⊤ (toBoundedContinuousFunction (by omega) x)
      (toBoundedContinuousFunction hk (weakDeriv i x))
      (EuclideanSpace.basisFun (Fin n) ℝ i) := by
  rw [EuclideanSpace.basisFun_apply]
  exact ((hasWeakLineDerivOn_weakDeriv i x).congr_ae
    (ae_restrict_of_ae (ae_eq_toBoundedContinuousFunction _ x))).congr_ae_deriv
      (ae_restrict_of_ae (ae_eq_toBoundedContinuousFunction hk _))

/-- **The `Cʲ` representative**: for `n + 2 j < 2 k` the continuous representative of an element of
`Hᵏ_Λ` is of class `Cʲ`. -/
theorem contDiff_toBoundedContinuousFunction {j : ℕ} (h : n + 2 * j < 2 * k)
    (x : sobolevSpace Λ k) :
    ContDiff ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) x) := by
  induction j generalizing k with
  | zero => exact contDiff_zero.2 (toBoundedContinuousFunction _ x).continuous
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have hk : n < 2 * k := by omega
    have h' := contDiffOn_succ_of_forall_hasWeakLineDerivOn (Ω := ⊤) (n := j)
      (toBoundedContinuousFunction (by omega) x).continuous.continuousOn
      (fun i ↦ (ih (by omega : n + 2 * j < 2 * k) (weakDeriv i x)).contDiffOn)
      (hasWeakLineDerivOn_toBoundedContinuousFunction hk · x)
    exact contDiffOn_univ.1 (by simpa using h')

/-- For `n < 2 k`, the partial derivatives of the continuous representative of an element of
`Hᵏ⁺¹_Λ` are the continuous representatives of its weak partial derivatives. -/
theorem lineDeriv_toBoundedContinuousFunction (hk : n < 2 * k) (i : Fin n)
    (x : sobolevSpace Λ (k + 1)) (z : EuclideanSpace ℝ (Fin n)) :
    lineDeriv ℝ (toBoundedContinuousFunction (by omega : n < 2 * (k + 1)) x) z
      (EuclideanSpace.single i 1) = toBoundedContinuousFunction hk (weakDeriv i x) z := by
  have hk' : n < 2 * (k + 1) := by omega
  have hc : ContDiff ℝ 1 (toBoundedContinuousFunction hk' x) :=
    mod_cast contDiff_toBoundedContinuousFunction (j := 1) (by omega) x
  have hd : Continuous fun z ↦ lineDeriv ℝ (toBoundedContinuousFunction hk' x) z
      (EuclideanSpace.single i 1) := by
    simp only [((hc.differentiable one_ne_zero) _).lineDeriv_eq_fderiv]
    exact (hc.continuous_fderiv one_ne_zero).clm_apply continuous_const
  refine (congrFun (toBoundedContinuousFunction_eq_of_ae_eq hk hd (weakDeriv_ae_eq i ?_)) z).symm
  refine (hasWeakLineDerivOn_of_hasLineDerivAt
    ((toBoundedContinuousFunction hk' x).continuous.locallyIntegrable.locallyIntegrableOn _)
    (hd.locallyIntegrable.locallyIntegrableOn _) fun z _ ↦ ?_).congr_ae
      (ae_restrict_of_ae (ae_eq_toBoundedContinuousFunction hk' x).symm)
  exact ((hc.differentiable one_ne_zero) z).lineDifferentiableAt.hasLineDerivAt

private theorem norm_iteratedFDeriv_succ_le {j : ℕ} (h : n + 2 * j < 2 * k)
    (x : sobolevSpace Λ (k + 1)) (z : EuclideanSpace ℝ (Fin n)) :
    ‖iteratedFDeriv ℝ (j + 1) (toBoundedContinuousFunction (by omega : n < 2 * (k + 1)) x) z‖ ≤
      ∑ i, ‖iteratedFDeriv ℝ j
        (toBoundedContinuousFunction (by omega : n < 2 * k) (weakDeriv i x)) z‖ :=
  norm_iteratedFDeriv_succ_le_sum_of_forall_hasWeakLineDerivOn (Ω := ⊤) (n := j)
    (toBoundedContinuousFunction _ x).continuous.continuousOn
    (fun i ↦ (contDiff_toBoundedContinuousFunction h (weakDeriv i x)).contDiffOn)
    (hasWeakLineDerivOn_toBoundedContinuousFunction (by omega) · x) le_rfl (mem_univ z)

variable (Λ) in
/-- **The Sobolev embedding `Hᵏ_Λ → Cʲ_b`**: for `n + 2 j < 2 k` the `j`-th derivative of the
continuous representative is bounded by a constant times the norm of `Hᵏ_Λ`. Since the
condition also holds for smaller `j`, this bounds all derivatives of order at most `j`. -/
theorem exists_norm_iteratedFDeriv_toBoundedContinuousFunction_le {j : ℕ} (h : n + 2 * j < 2 * k) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : sobolevSpace Λ k) (z : EuclideanSpace ℝ (Fin n)),
      ‖iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) x) z‖ ≤
        C * ‖x‖ := by
  induction j generalizing k with
  | zero =>
    refine ⟨‖toBoundedContinuousFunction (Λ := Λ) h‖, ContinuousLinearMap.opNorm_nonneg _,
      fun x z ↦ ?_⟩
    rw [norm_iteratedFDeriv_zero]
    exact ((toBoundedContinuousFunction _ x).norm_coe_le_norm z).trans
      (ContinuousLinearMap.le_opNorm _ x)
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h' : n + 2 * j < 2 * k := by omega
    obtain ⟨C, hC0, hC⟩ := ih h'
    refine ⟨n * C, by positivity, fun x z ↦ (norm_iteratedFDeriv_succ_le h' x z).trans ?_⟩
    calc _ ≤ ∑ _i : Fin n, C * ‖x‖ := by
          gcongr with i
          exact (hC _ z).trans (by gcongr; exact norm_weakDeriv_le i x)
      _ = n * C * ‖x‖ := by simp [mul_assoc]

/-- **Decay of the derivatives transverse to the periods**: for `n + 2 j < 2 k` the `j`-th
derivative of the continuous representative tends to zero as the distance to the span of the periods
tends to infinity. -/
theorem tendsto_iteratedFDeriv_toBoundedContinuousFunction_zero {j : ℕ} (h : n + 2 * j < 2 * k)
    (x : sobolevSpace Λ k) :
    Tendsto (iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) x))
      (comap (fun z ↦ ‖z - spanProjection Λ z‖) atTop) (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  induction j generalizing k with
  | zero =>
    simp only [norm_iteratedFDeriv_zero]
    exact tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_toBoundedContinuousFunction_zero _ x)
  | succ j ih =>
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    have h' : n + 2 * j < 2 * k := by omega
    have hlim := tendsto_finsetSum Finset.univ fun i _ ↦ ih h' (weakDeriv i x)
    rw [Finset.sum_const_zero] at hlim
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (norm_iteratedFDeriv_succ_le h' x) hlim

private theorem iteratedFDeriv_toBoundedContinuousFunction_sub {j : ℕ} (h : n + 2 * j < 2 * k)
    (x y : sobolevSpace Λ k) (z : EuclideanSpace ℝ (Fin n)) :
    iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) (x - y)) z =
      iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) x) z -
        iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) y) z := by
  rw [map_sub, FunLike.coe_sub]
  exact iteratedFDeriv_sub_apply (contDiff_toBoundedContinuousFunction h x).contDiffAt
    (contDiff_toBoundedContinuousFunction h y).contDiffAt

/-- **Uniform continuity of the derivatives**: for `n + 2 j < 2 k` the `j`-th derivative of the
continuous representative is uniformly continuous. For `j = 0` and `j = 1` this is the uniform
continuity of the representative and of its first derivative. -/
theorem uniformContinuous_iteratedFDeriv_toBoundedContinuousFunction {j : ℕ}
    (h : n + 2 * j < 2 * k) (x : sobolevSpace Λ k) :
    UniformContinuous
      (iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) x)) := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_toBoundedContinuousFunction_le Λ h
  refine Metric.uniformContinuous_iff.2 fun ε hε ↦ ?_
  have hlim := (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_translate_zero x)).const_mul C
  rw [mul_zero] at hlim
  obtain ⟨δ, hδ, hδε⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually_lt_const hε)
  refine ⟨δ, hδ, fun {a b} hab ↦ ?_⟩
  have htr : ⇑(toBoundedContinuousFunction (by omega : n < 2 * k) (translate (a - b) x)) =
      fun z ↦ toBoundedContinuousFunction (by omega : n < 2 * k) x (z + (a - b)) :=
    funext fun z ↦ toBoundedContinuousFunction_translate_apply _ _ z x
  have key := hC (translate (a - b) x - x) b
  rw [iteratedFDeriv_toBoundedContinuousFunction_sub h, htr, iteratedFDeriv_comp_add_right,
    add_sub_cancel, ← dist_eq_norm] at key
  exact key.trans_lt (hδε (by rwa [dist_zero_right, ← dist_eq_norm]))

/-! ### Uniform convergence -/

section Tendsto

variable {ι : Type*} {f : Filter ι} {y : ι → sobolevSpace Λ k} {z : sobolevSpace Λ k}

/-- For `n + 2 j < 2 k`, convergence in `Hᵏ_Λ` implies uniform convergence of the `j`-th derivatives
of the continuous representatives. -/
theorem tendstoUniformly_iteratedFDeriv_toBoundedContinuousFunction {j : ℕ}
    (h : n + 2 * j < 2 * k) (hy : Tendsto y f (𝓝 z)) :
    TendstoUniformly
      (fun m ↦ iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) (y m)))
      (iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) z)) f := by
  obtain ⟨C, -, hC⟩ := exists_norm_iteratedFDeriv_toBoundedContinuousFunction_le Λ h
  refine Metric.tendstoUniformly_iff.2 fun ε hε ↦ ?_
  have hlim := (tendsto_iff_norm_sub_tendsto_zero.1 hy).const_mul C
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually_lt_const hε] with m hm a
  rw [dist_comm, dist_eq_norm, ← iteratedFDeriv_toBoundedContinuousFunction_sub h]
  exact (hC _ a).trans_lt hm

/-- **Uniform convergence from convergence in `L²_Λ`**: if functions bounded in `Hᵏ_Λ` converge in
`L²_Λ` to an element of `Hᵏ_Λ`, then for `l < k` and `n + 2 j < 2 l` the `j`-th derivatives of their
continuous representatives converge uniformly. -/
theorem tendstoUniformly_iteratedFDeriv_of_eventually_norm_le {j : ℕ} {M : ℝ} (hl : l < k)
    (h : n + 2 * j < 2 * l) (hy : ∀ᶠ m in f, ‖y m‖ ≤ M)
    (hz : Tendsto (fun m ↦ inclusion (Nat.zero_le k) (y m)) f (𝓝 (inclusion (Nat.zero_le k) z))) :
    TendstoUniformly
      (fun m ↦ iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) (y m)))
      (iteratedFDeriv ℝ j (toBoundedContinuousFunction (by omega : n < 2 * k) z)) f := by
  simpa only [toBoundedContinuousFunction_inclusion] using
    tendstoUniformly_iteratedFDeriv_toBoundedContinuousFunction h
      (tendsto_inclusion_of_eventually_norm_le hy hz hl)

end Tendsto

end TauCeti.PartiallyPeriodicSobolev

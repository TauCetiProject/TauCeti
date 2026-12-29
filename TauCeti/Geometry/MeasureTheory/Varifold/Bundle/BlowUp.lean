/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Normal.Basic
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Convergence
public import TauCeti.Geometry.MeasureTheory.Varifold.Bundle.Pushforward.Euclidean
import TauCeti.Geometry.Manifold.Riemannian.Geodesic.Gauss.Distance
import TauCeti.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Blow-ups of a varifold on a Riemannian manifold in normal coordinates

Let `M` be a Riemannian manifold, `x ∈ M` and `U ⊆ T_x M` a normal domain at `x`, so that `exp_x` is
a diffeomorphism from `U` onto the open set `exp_x U`, with inverse `log_x`. For `r > 0` the
**normal blow-up** of a varifold `V` on `M` is the push-forward

`V_{x,r} = (r⁻¹ log_x)_# (V⌞exp_x U)`,

a measure on `T_x M × G(T_x M, k)`, where `T_x M` has the inner product `g_x`. It is carried by the
pairs with base point in `r⁻¹ U` and finite on the compact subsets lying over `r⁻¹ U`, which exhaust
`T_x M` as `r ↓ 0`. When `U` is the ball of radius `R` about `0`, which is a normal ball, `exp_x U`
is the ball `B_R(x)` of `M` and `V_{x,r}` is a varifold on the ball of radius `R / r`.

* Integrals against `V_{x,r}` and its weight are integrals over the planes at the points of
  `exp_x U` (`TauCeti.grassmannBundle.lintegral_normalBlowUp`,
  `TauCeti.grassmannBundle.integral_normalBlowUp`,
  `TauCeti.grassmannBundle.weight_normalBlowUp_apply`).
* On a bounded set the choice of the normal domain does not matter once `r` is small
  (`TauCeti.grassmannBundle.eventually_restrict_normalBlowUp_eq`).
* **Asymptotic mass formula.** `‖V_{x,r}‖(B_ρ(0)) = (1 + o(1)) r⁻ᵏ ‖V‖(B_{rρ}(x))` as `r ρ ↓ 0`,
  uniformly in `V` (`TauCeti.grassmannBundle.exists_forall_weight_normalBlowUp_ball_mem_Icc`,
  `TauCeti.grassmannBundle.tendsto_weight_normalBlowUp_ball_div`). It holds because the Jacobian of
  `log_x` on `k`-planes tends to `1` at `x`, uniformly in the plane.
* `V ↦ V_{x,r}` is continuous for varifold convergence when tested against the compactly supported
  continuous functions whose support lies over `r⁻¹ U`
  (`TauCeti.grassmannBundle.tendsto_integral_normalBlowUp`), and it commutes with sums and with the
  restriction `V⌞A` (`TauCeti.grassmannBundle.normalBlowUp_add`,
  `TauCeti.grassmannBundle.normalBlowUp_restrict`).
* The further dilations of `V_{x,r}` in the Euclidean space `T_x M` are the normal blow-ups at the
  smaller scales (`TauCeti.grassmannBundle.blowUp_normalBlowUp`).

## References

* W. K. Allard, *On the first variation of a varifold*, Ann. of Math. 95 (1972), Section 3.
* L. Simon, *Lectures on Geometric Measure Theory*, §38 and §42.
-/

public section

noncomputable section

open Bundle Filter Manifold MeasureTheory Set TopologicalSpace Topology
open TauCeti.Manifold
open scoped CompactlySupported ContDiff ENNReal Pointwise

namespace TauCeti.grassmannBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  {k : ℕ} {x : M} {U U' : Set (TangentSpace I x)} {r ρ : ℝ}
  [MeasurableSpace (TangentSpace I x)]

omit [FiniteDimensional ℝ E] [MeasurableSpace (TangentSpace I x)] in
variable (I M) in
/-- A smooth Riemannian metric is continuous. -/
local instance isContinuousRiemannianBundle_tangentSpace :
    IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x) :=
  IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundle
    (IB := I) (n := ∞) (F := E) (V := fun x : M ↦ TangentSpace I x)

/-! ### Definition and algebraic properties -/

/-- The **normal blow-up** `V_{x,r} = (r⁻¹ log_x)_# (V⌞exp_x U)` of a varifold `V` on `M` at `x`, at
the scale `r`, in the normal coordinates given by a normal domain `U ⊆ T_x M`. It is meant for
`r > 0`. -/
def normalBlowUp (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) (x : M)
    [MeasurableSpace (TangentSpace I x)] (U : Set (TangentSpace I x)) (r : ℝ) :
    Measure ((⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k) :=
  euclideanPushforward I (fun y ↦ r⁻¹ • riemannianLog I M x U y) (riemannianExp I M x '' U) V

variable {V V₁ V₂ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}

/-- The defining formula of the normal blow-up. -/
theorem normalBlowUp_def (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k))
    (U : Set (TangentSpace I x)) (r : ℝ) :
    normalBlowUp V x U r = euclideanPushforward I (fun y ↦ r⁻¹ • riemannianLog I M x U y)
      (riemannianExp I M x '' U) V :=
  (rfl)

/-- The normal blow-up of the zero varifold is zero. -/
@[simp]
theorem normalBlowUp_zero (U : Set (TangentSpace I x)) (r : ℝ) :
    normalBlowUp (0 : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) x U r = 0 :=
  euclideanPushforward_zero ..

variable [T2Space M] [BorelSpace (TangentSpace I x)]

omit [T2Space M] [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)] in
/-- The rescaled logarithm is `C¹` on the normal neighbourhood. -/
private theorem contMDiffOn_smul_riemannianLog (h : IsNormalDomain I M x U) (r : ℝ) :
    ContMDiffOn I 𝓘(ℝ, TangentSpace I x) 1 (fun y ↦ r⁻¹ • riemannianLog I M x U y)
      (riemannianExp I M x '' U) :=
  (contDiff_const_smul (n := 1) r⁻¹).contMDiff.comp_contMDiffOn
    (h.contMDiffOn_riemannianLog.of_le (by simp))

/-- The normal blow-up is additive in the varifold. -/
@[simp]
theorem normalBlowUp_add (h : IsNormalDomain I M x U) (r : ℝ) :
    normalBlowUp (V₁ + V₂) x U r = normalBlowUp V₁ x U r + normalBlowUp V₂ x U r :=
  euclideanPushforward_add h.isOpen_image (contMDiffOn_smul_riemannianLog h r)

omit [T2Space M] in
/-- The normal blow-up commutes with multiplication by a constant. -/
@[simp]
theorem normalBlowUp_smul (h : IsNormalDomain I M x U) (c : ℝ≥0∞) (r : ℝ) :
    normalBlowUp (c • V) x U r = c • normalBlowUp V x U r :=
  euclideanPushforward_smul h.isOpen_image (contMDiffOn_smul_riemannianLog h r) c

/-- **Dilations of the normal blow-up**: `(V_{x,r})_{0,s} = V_{x,rs}`, the dilation on the left
being that of the Euclidean space `T_x M`. -/
theorem blowUp_normalBlowUp (h : IsNormalDomain I M x U) (r : ℝ) {s : ℝ} (hs : 0 < s) :
    Euclidean.blowUp (normalBlowUp V x U r) 0 s = normalBlowUp V x U (r * s) := by
  rw [normalBlowUp, blowUp_euclideanPushforward h.isOpen_image
    (contMDiffOn_smul_riemannianLog h r) 0 hs, normalBlowUp]
  simp only [sub_zero, smul_smul, mul_inv_rev]

/-- The normal blow-up at the scale `r > 0` is the image of the push-forward of `V` under `log_x` by
the dilation `w ↦ r⁻¹ • w` of `T_x M`. -/
theorem normalBlowUp_eq_blowUp (h : IsNormalDomain I M x U) (hr : 0 < r) :
    normalBlowUp V x U r = Euclidean.blowUp (normalBlowUp V x U 1) 0 r := by
  rw [blowUp_normalBlowUp h 1 hr, one_mul]

/-- **Restriction**: for a Borel set `A ⊆ M`, the normal blow-up of `V⌞A` is `V_{x,r}` restricted to
the pairs whose base point `w` satisfies `r w ∈ U` and `exp_x (r w) ∈ A`. -/
theorem normalBlowUp_restrict [MeasurableSpace M] [BorelSpace M] (h : IsNormalDomain I M x U)
    (hr : r ≠ 0) {A : Set M} (hA : MeasurableSet A) :
    normalBlowUp (V.restrict (proj ⁻¹' A)) x U r = (normalBlowUp V x U r).restrict
      {q | r • (q.1 : TangentSpace I x) ∈ U ∩ riemannianExp I M x ⁻¹' A} := by
  have hO := h.isOpen_image
  have hφ := contMDiffOn_smul_riemannianLog h r
  have hUA : MeasurableSet (U ∩ riemannianExp I M x ⁻¹' A) := by
    rw [inter_comm]
    exact h.isLocalDiffeomorphOn.contMDiffOn.continuousOn.measurableSet_preimage_inter
      h.isOpen.measurableSet hA
  have hs : MeasurableSet ((fun w : TangentSpace I x ↦ r • w) ⁻¹'
      (U ∩ riemannianExp I M x ⁻¹' A)) := (measurable_const_smul r) hUA
  have hset : riemannianExp I M x '' U ∩ A = riemannianExp I M x '' U ∩
      (fun y ↦ r⁻¹ • riemannianLog I M x U y) ⁻¹' ((fun w : TangentSpace I x ↦ r • w) ⁻¹'
        (U ∩ riemannianExp I M x ⁻¹' A)) := by
    ext y
    refine and_congr_right fun hy ↦ ?_
    simp [smul_smul, mul_inv_cancel₀ hr, riemannianLog_mem hy, riemannianExp_riemannianLog hy]
  -- The restricting set, as an iterated preimage under the first projection.
  have hpre : {q : (⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k |
        r • (q.1 : TangentSpace I x) ∈ U ∩ riemannianExp I M x ⁻¹' A} =
      Prod.fst ⁻¹' (Subtype.val ⁻¹' ((fun w : TangentSpace I x ↦ r • w) ⁻¹'
        (U ∩ riemannianExp I M x ⁻¹' A))) := by
    ext q
    simp only [mem_ofPred_eq, mem_preimage]
  have hOm : MeasurableSet (proj ⁻¹' (riemannianExp I M x '' U) :
      Set (grassmannBundle E (TangentSpace I : M → Type _) k)) :=
    (hO.preimage continuous_proj).measurableSet
  calc normalBlowUp (V.restrict (proj ⁻¹' A)) x U r
      = euclideanPushforward I (fun y ↦ r⁻¹ • riemannianLog I M x U y) (riemannianExp I M x '' U)
          (V.restrict (proj ⁻¹' ((fun y ↦ r⁻¹ • riemannianLog I M x U y) ⁻¹'
            ((fun w : TangentSpace I x ↦ r • w) ⁻¹' (U ∩ riemannianExp I M x ⁻¹' A))))) := by
        rw [normalBlowUp, euclideanPushforward_of_subset hO hφ hO subset_rfl,
          Measure.restrict_restrict hOm, ← preimage_inter, hset, preimage_inter,
          ← Measure.restrict_restrict hOm, ← euclideanPushforward_of_subset hO hφ hO subset_rfl]
    _ = _ := by
        rw [euclideanPushforward_restrict hO hφ hs, normalBlowUp, hpre]

/-! ### Integrals and weight -/

/-- **Integrals against the normal blow-up** of nonnegative functions: with `φ = r⁻¹ log_x`,
`∫ Φ dV_{x,r}` is the integral of `J_S φ(y) Φ(φ y, dφ_y S)` over the planes `(y, S)` at the points
`y ∈ exp_x U`, the integrand being `0` where `J_S φ(y) = 0`. -/
theorem lintegral_normalBlowUp (h : IsNormalDomain I M x U) (r : ℝ)
    {Φ : (⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k → ℝ≥0∞}
    (hΦ : AEMeasurable Φ (normalBlowUp V x U r)) :
    ∫⁻ q, Φ q ∂normalBlowUp V x U r = ∫⁻ p in proj ⁻¹' (riemannianExp I M x '' U),
      if hJ : euclideanJacobian I (fun y ↦ r⁻¹ • riemannianLog I M x U y) p ≠ 0 then
        ENNReal.ofReal (euclideanJacobian I (fun y ↦ r⁻¹ • riemannianLog I M x U y) p) *
          Φ (euclideanImage I (fun y ↦ r⁻¹ • riemannianLog I M x U y) ⟨p, hJ⟩) else 0 ∂V :=
  lintegral_euclideanPushforward h.isOpen_image (contMDiffOn_smul_riemannianLog h r) hΦ

/-- **Integrals against the normal blow-up** of vector-valued functions: with `φ = r⁻¹ log_x`,
`∫ Φ dV_{x,r}` is the integral of `J_S φ(y) Φ(φ y, dφ_y S)` over the planes `(y, S)` at the points
`y ∈ exp_x U`, the integrand being `0` where `J_S φ(y) = 0`. -/
theorem integral_normalBlowUp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    (h : IsNormalDomain I M x U) (r : ℝ)
    {Φ : (⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k → G}
    (hΦ : AEStronglyMeasurable Φ (normalBlowUp V x U r)) :
    ∫ q, Φ q ∂normalBlowUp V x U r = ∫ p in proj ⁻¹' (riemannianExp I M x '' U),
      if hJ : euclideanJacobian I (fun y ↦ r⁻¹ • riemannianLog I M x U y) p ≠ 0 then
        euclideanJacobian I (fun y ↦ r⁻¹ • riemannianLog I M x U y) p •
          Φ (euclideanImage I (fun y ↦ r⁻¹ • riemannianLog I M x U y) ⟨p, hJ⟩) else 0 ∂V :=
  integral_euclideanPushforward h.isOpen_image (contMDiffOn_smul_riemannianLog h r) hΦ

/-- **Weight formula**: `‖V_{x,r}‖(s)` is the integral of the Jacobian of `r⁻¹ log_x` over the
planes at the points `y ∈ exp_x U` with `r⁻¹ log_x y ∈ s`. For a ball about `0` see
`TauCeti.grassmannBundle.weight_normalBlowUp_ball`. -/
theorem weight_normalBlowUp_apply (h : IsNormalDomain I M x U) (r : ℝ)
    {s : Set (TangentSpace I x)} (hs : MeasurableSet s) :
    Euclidean.weight (normalBlowUp V x U r) s =
      ∫⁻ p in proj ⁻¹' (riemannianExp I M x '' U ∩
          (fun y ↦ r⁻¹ • riemannianLog I M x U y) ⁻¹' s),
        ENNReal.ofReal (euclideanJacobian I (fun y ↦ r⁻¹ • riemannianLog I M x U y) p) ∂V :=
  weight_euclideanPushforward_apply h.isOpen_image (contMDiffOn_smul_riemannianLog h r) hs

/-! ### Dependence on the normal domain -/

/-- The normal blow-up relative to a smaller normal domain `U'` is the restriction of the one
relative to `U` to the pairs with base point in `r⁻¹ U'`. -/
theorem normalBlowUp_of_subset (h : IsNormalDomain I M x U) (h' : IsNormalDomain I M x U')
    (hU : U' ⊆ U) (hr : r ≠ 0) :
    normalBlowUp V x U' r =
      (normalBlowUp V x U r).restrict {q | r • (q.1 : TangentSpace I x) ∈ U'} := by
  borelize M
  have hset : {q : (⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k |
      r • (q.1 : TangentSpace I x) ∈ U'} = {q | r • (q.1 : TangentSpace I x) ∈
        U ∩ riemannianExp I M x ⁻¹' (riemannianExp I M x '' U')} := by
    ext q
    refine ⟨fun hq ↦ ⟨hU hq, mem_image_of_mem _ hq⟩, fun ⟨hq, w, hw, hwq⟩ ↦ ?_⟩
    rw [mem_ofPred_eq, ← h.injOn (hU hw) hq hwq]
    exact hw
  rw [hset, ← normalBlowUp_restrict h hr h'.isOpen_image.measurableSet, normalBlowUp, normalBlowUp,
    ← euclideanPushforward_of_subset h.isOpen_image (contMDiffOn_smul_riemannianLog h r)
      h'.isOpen_image (image_mono hU)]
  refine euclideanPushforward_congr h'.isOpen_image (contMDiffOn_smul_riemannianLog h' r)
    fun y hy ↦ ?_
  simp only [h.riemannianLog_eq_of_subset hU hy]

omit [T2Space M] [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)] in
/-- A bounded set lies in `r⁻¹ U` for all small `r > 0`. -/
private theorem eventually_forall_smul_mem (h : IsNormalDomain I M x U)
    {K : Set (TangentSpace I x)} (hK : Bornology.IsBounded K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ w ∈ K, r • w ∈ U := by
  filter_upwards [(eventually_singleton_add_smul_subset hK
    (h.isOpen.mem_nhds h.zero_mem)).filter_mono nhdsWithin_le_nhds] with r hr w hw
  exact hr (by simpa using smul_mem_smul_set hw)

/-- **Independence of the normal domain**: over a bounded subset `K` of `T_x M`, the normal blow-ups
relative to two normal domains agree for all small `r > 0`. -/
theorem eventually_restrict_normalBlowUp_eq (h : IsNormalDomain I M x U)
    (h' : IsNormalDomain I M x U') {K : Set (TangentSpace I x)} (hK : Bornology.IsBounded K) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, ∀ V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k),
      (normalBlowUp V x U r).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' K)) =
        (normalBlowUp V x U' r).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' K)) := by
  have hi : IsNormalDomain I M x (U ∩ U') := h.mono inter_subset_left (h.isOpen.inter h'.isOpen)
    ⟨h.zero_mem, h'.zero_mem⟩ (h.starConvex.inter h'.starConvex)
  have key {W : Set (TangentSpace I x)} (hW : IsNormalDomain I M x W) (hWi : U ∩ U' ⊆ W) {r : ℝ}
      (hr : 0 < r) (hrK : ∀ w ∈ K, r • w ∈ U ∩ U')
      (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) :
      (normalBlowUp V x W r).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' K)) =
        (normalBlowUp V x (U ∩ U') r).restrict (Prod.fst ⁻¹' (Subtype.val ⁻¹' K)) := by
    rw [normalBlowUp_of_subset hW hi hWi hr.ne', Measure.restrict_restrict_of_subset]
    exact fun q hq ↦ hrK _ hq
  filter_upwards [eventually_forall_smul_mem hi hK, self_mem_nhdsWithin] with r hrK hr V
  rw [key h inter_subset_left hr hrK V, key h' inter_subset_right hr hrK V]

/-! ### Finiteness and continuity -/

omit [T2Space M] [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)] in
/-- The points of the normal neighbourhood that `r⁻¹ log_x` sends into a compact subset of `r⁻¹ U`
form a compact set. -/
private theorem isCompact_image_inter_preimage (h : IsNormalDomain I M x U) (hr : r ≠ 0)
    {K : Set (TangentSpace I x)} (hK : IsCompact K) (hKU : ∀ w ∈ K, r • w ∈ U) :
    IsCompact (riemannianExp I M x '' U ∩ (fun y ↦ r⁻¹ • riemannianLog I M x U y) ⁻¹' K) := by
  have hrK : r • K ⊆ U := smul_set_subset_iff.2 fun w hw ↦ hKU w hw
  have himage : riemannianExp I M x '' U ∩ (fun y ↦ r⁻¹ • riemannianLog I M x U y) ⁻¹' K =
      riemannianExp I M x '' (r • K) := by
    rw [h.image_riemannianExp_eq_inter_preimage hrK, ← preimage_smul_inv₀ hr, preimage_preimage]
  rw [himage]
  exact (hK.smul r).image_of_continuousOn
    (h.isLocalDiffeomorphOn.contMDiffOn.continuousOn.mono hrK)

/-- The normal blow-up `V_{x,r}` is finite on the compact sets of pairs with base point in
`r⁻¹ U`. -/
theorem normalBlowUp_lt_top_of_isCompact [IsFiniteMeasureOnCompacts V]
    (h : IsNormalDomain I M x U) (hr : r ≠ 0)
    {K : Set ((⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k)}
    (hK : IsCompact K) (hKU : ∀ q ∈ K, r • (q.1 : TangentSpace I x) ∈ U) :
    normalBlowUp V x U r K < ⊤ := by
  have := h.secondCountableTopology_image
  refine euclideanPushforward_lt_top_of_isCompact h.isOpen_image
    (contMDiffOn_smul_riemannianLog h r) hK (isCompact_image_inter_preimage h hr
      (hK.image (continuous_subtypeVal.comp continuous_fst)) ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact hKU q hq

/-- Every compact set has finite measure for the normal blow-ups at all small scales. -/
theorem eventually_normalBlowUp_lt_top_of_isCompact [IsFiniteMeasureOnCompacts V]
    (h : IsNormalDomain I M x U)
    {K : Set ((⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k)}
    (hK : IsCompact K) : ∀ᶠ r : ℝ in 𝓝[>] 0, normalBlowUp V x U r K < ⊤ := by
  filter_upwards [eventually_forall_smul_mem h
    (hK.image (continuous_subtypeVal.comp continuous_fst)).isBounded,
    self_mem_nhdsWithin] with r hrK hr
  exact normalBlowUp_lt_top_of_isCompact h (ne_of_gt hr) hK fun q hq ↦
    hrK _ (mem_image_of_mem _ hq)

/-- **Continuity of the normal blow-up under varifold convergence.** If `V_n → V` as varifolds on
`M`, then `∫ f d(V_n)_{x,r} → ∫ f dV_{x,r}` for every compactly supported continuous `f` on
`T_x M × G(T_x M, k)` supported over `r⁻¹ U`. -/
theorem tendsto_integral_normalBlowUp
    {V : ℕ → Measure (grassmannBundle E (TangentSpace I : M → Type _) k)}
    {V₀ : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)} (hV : VarifoldTendsto V V₀)
    (h : IsNormalDomain I M x U) (hr : r ≠ 0)
    (f : C_c((⊤ : Opens (TangentSpace I x)) × Euclidean.grassmannian ℝ (TangentSpace I x) k, ℝ))
    (hf : ∀ q ∈ tsupport f, r • (q.1 : TangentSpace I x) ∈ U) :
    Tendsto (fun n ↦ ∫ q, f q ∂normalBlowUp (V n) x U r) atTop
      (𝓝 (∫ q, f q ∂normalBlowUp V₀ x U r)) := by
  have := h.secondCountableTopology_image
  refine tendsto_integral_euclideanPushforward hV h.isOpen_image
    (contMDiffOn_smul_riemannianLog h r) f (isCompact_image_inter_preimage h hr
      (f.hasCompactSupport.isCompact.image (continuous_subtypeVal.comp continuous_fst)) ?_)
  rintro _ ⟨q, hq, rfl⟩
  exact hf q hq

/-! ### The asymptotic mass formula -/

section Mass

/-- The mass that the normal blow-up `V_{x,r}` gives to the ball `B_ρ(0)` is `r⁻ᵏ` times the
integral of the Jacobian of `log_x` over the planes at the points of `exp_x (B_{rρ}(0))`. -/
theorem weight_normalBlowUp_ball (h : IsNormalDomain I M x U) (hr : 0 < r)
    (hρ : Metric.ball 0 (r * ρ) ⊆ U) :
    Euclidean.weight (normalBlowUp V x U r) (Metric.ball 0 ρ) = (ENNReal.ofReal r)⁻¹ ^ k *
      ∫⁻ p in proj ⁻¹' (riemannianExp I M x '' Metric.ball 0 (r * ρ)),
        ENNReal.ofReal (euclideanJacobian I (riemannianLog I M x U) p) ∂V := by
  rw [normalBlowUp_eq_blowUp h hr, Euclidean.weight_blowUp, Measure.blowUp_apply_ball hr,
    normalBlowUp]
  simp only [inv_one, one_smul]
  rw [weight_euclideanPushforward_apply h.isOpen_image
    (h.contMDiffOn_riemannianLog.of_le (by simp)) measurableSet_ball,
    ← h.image_riemannianExp_eq_inter_preimage hρ]

variable [I.Boundaryless]

omit [MeasurableSpace (TangentSpace I x)] [BorelSpace (TangentSpace I x)] in
/-- **The Jacobian of the inverse exponential map tends to `1`**: `J_S log_x(y) → 1` as `y → x`,
uniformly in the `k`-planes `S` at `y`. -/
theorem eventually_abs_euclideanJacobian_riemannianLog_sub_one_lt (h : IsNormalDomain I M x U)
    (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x, ∀ p : grassmannBundle E (TangentSpace I : M → Type _) k, proj p = y →
      |euclideanJacobian I (riemannianLog I M x U) p - 1| < ε := by
  refine eventually_abs_euclideanJacobian_sub_one_lt
    ((h.contMDiffOn_riemannianLog.of_le (by simp)).contMDiffAt h.image_mem_nhds) ?_ k hε
  rw [h.mvfderiv_riemannianLog_self]
  exact isometry_id

variable [MeasurableSpace M] [BorelSpace M]

/-- **Asymptotic mass formula, uniform form.** For every `ε > 0` there is `δ > 0` such that, for
every varifold `V` on `M` and all `r > 0` and `ρ` with `r ρ < δ`,

`(1 - ε) r⁻ᵏ ‖V‖(exp_x B_{rρ}(0)) ≤ ‖V_{x,r}‖(B_ρ(0)) ≤ (1 + ε) r⁻ᵏ ‖V‖(exp_x B_{rρ}(0))`. -/
theorem exists_forall_weight_normalBlowUp_ball_mem_Icc_image (h : IsNormalDomain I M x U)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
      ∀ (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) (r ρ : ℝ), 0 < r →
        r * ρ < δ → Euclidean.weight (normalBlowUp V x U r) (Metric.ball 0 ρ) ∈
          Icc (ENNReal.ofReal (1 - ε) * ((ENNReal.ofReal r)⁻¹ ^ k *
              weight V (riemannianExp I M x '' Metric.ball 0 (r * ρ))))
            (ENNReal.ofReal (1 + ε) * ((ENNReal.ofReal r)⁻¹ ^ k *
              weight V (riemannianExp I M x '' Metric.ball 0 (r * ρ)))) := by
  have hexp : ContinuousAt (riemannianExp I M x) 0 :=
    (contMDiffAt_riemannianExp (zero_mem_expDomain x)).continuousAt
  have hJ := eventually_abs_euclideanJacobian_riemannianLog_sub_one_lt h k hε
  obtain ⟨δ, hδ, hδU⟩ := Metric.eventually_nhds_iff_ball.1
    ((hexp.eventually (by rwa [riemannianExp_zero])).and (h.isOpen.mem_nhds h.zero_mem))
  refine ⟨δ, hδ, fun V r ρ hr hrρ ↦ ?_⟩
  have hsub : Metric.ball (0 : TangentSpace I x) (r * ρ) ⊆ Metric.ball 0 δ :=
    Metric.ball_subset_ball hrρ.le
  have hO : MeasurableSet (riemannianExp I M x '' Metric.ball 0 (r * ρ)) :=
    ((h.isLocalDiffeomorphOn.isLocalHomeomorphOn.mono
      fun w hw ↦ (hδU w (hsub hw)).2).isOpen_image Metric.isOpen_ball).measurableSet
  have hOm : MeasurableSet (proj ⁻¹' (riemannianExp I M x '' Metric.ball 0 (r * ρ)) :
    Set (grassmannBundle E (TangentSpace I : M → Type _) k)) := measurable_proj hO
  have hJp (p : grassmannBundle E (TangentSpace I : M → Type _) k)
      (hp : p ∈ proj ⁻¹' (riemannianExp I M x '' Metric.ball 0 (r * ρ))) :
      |euclideanJacobian I (riemannianLog I M x U) p - 1| < ε := by
    obtain ⟨w, hw, hwp⟩ := hp
    exact (hδU w (hsub hw)).1 p hwp.symm
  rw [weight_normalBlowUp_ball h hr fun w hw ↦ (hδU w (hsub hw)).2, weight_apply hO,
    mul_left_comm (ENNReal.ofReal (1 - ε)), mul_left_comm (ENNReal.ofReal (1 + ε)),
    ← setLIntegral_const, ← setLIntegral_const]
  constructor
  · refine mul_le_mul_right ?_ _
    refine setLIntegral_mono' hOm fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_lt.1 (hJp p hp)).1]
  · refine mul_le_mul_right ?_ _
    refine setLIntegral_mono' hOm fun p hp ↦ ENNReal.ofReal_le_ofReal ?_
    linarith [(abs_lt.1 (hJp p hp)).2]

end Mass

/-! ### Metric balls -/

section Metric

variable {M : Type*} [MetricSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)] [IsManifold I ∞ M]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [IsRiemannianManifold I M] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M]
  {x : M} {U : Set (TangentSpace I x)} [MeasurableSpace (TangentSpace I x)]
  [BorelSpace (TangentSpace I x)]

/-- **Asymptotic mass formula, uniform form.** For every `ε > 0` there is `δ > 0` such that, for
every varifold `V` on `M` and all `r > 0` and `ρ` with `r ρ < δ`,

`(1 - ε) r⁻ᵏ ‖V‖(B_{rρ}(x)) ≤ ‖V_{x,r}‖(B_ρ(0)) ≤ (1 + ε) r⁻ᵏ ‖V‖(B_{rρ}(x))`. -/
theorem exists_forall_weight_normalBlowUp_ball_mem_Icc (h : IsNormalDomain I M x U)
    {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0,
      ∀ (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k)) (r ρ : ℝ), 0 < r →
        r * ρ < δ → Euclidean.weight (normalBlowUp V x U r) (Metric.ball 0 ρ) ∈
          Icc (ENNReal.ofReal (1 - ε) * ((ENNReal.ofReal r)⁻¹ ^ k *
              weight V (Metric.ball x (r * ρ))))
            (ENNReal.ofReal (1 + ε) * ((ENNReal.ofReal r)⁻¹ ^ k *
              weight V (Metric.ball x (r * ρ)))) := by
  obtain ⟨δ₁, hδ₁, hδU⟩ := Metric.isOpen_iff.1 h.isOpen 0 h.zero_mem
  obtain ⟨δ₂, hδ₂, H⟩ := exists_forall_weight_normalBlowUp_ball_mem_Icc_image (k := k) h hε
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun V r ρ hr hrρ ↦ ?_⟩
  rw [← h.image_riemannianExp_ball_eq_ball
    ((Metric.ball_subset_ball (hrρ.le.trans (min_le_left _ _))).trans hδU)]
  exact H V r ρ hr (hrρ.trans_le (min_le_right _ _))

/-- **Asymptotic mass formula**: at a point `x` of the support of `‖V‖` and for fixed `ρ > 0`,
`‖V_{x,r}‖(B_ρ(0)) = (1 + o(1)) r⁻ᵏ ‖V‖(B_{rρ}(x))` as `r ↓ 0`, that is, the ratio of the two sides
tends to `1`. -/
theorem tendsto_weight_normalBlowUp_ball_div (h : IsNormalDomain I M x U)
    (V : Measure (grassmannBundle E (TangentSpace I : M → Type _) k))
    [IsFiniteMeasureOnCompacts V] (hx : x ∈ (weight V).support) (hρ : 0 < ρ) :
    Tendsto (fun r : ℝ ↦ Euclidean.weight (normalBlowUp V x U r) (Metric.ball 0 ρ) /
      ((ENNReal.ofReal r)⁻¹ ^ k * weight V (Metric.ball x (r * ρ)))) (𝓝[>] 0) (𝓝 1) := by
  obtain ⟨δ, hδ, hδU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (h.isOpen.mem_nhds h.zero_mem)
  refine (ENNReal.tendsto_nhds ENNReal.one_ne_top).2 fun ε hε ↦ ?_
  obtain ⟨e, he, heε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hε
  have he' : (0 : ℝ) < e := by exact_mod_cast he
  obtain ⟨δ', hδ', H⟩ := exists_forall_weight_normalBlowUp_ball_mem_Icc (k := k) h he'
  filter_upwards [Ioo_mem_nhdsGT (div_pos (lt_min hδ hδ') hρ)] with r hr
  have hrρ : r * ρ < min δ δ' := (lt_div_iff₀ hρ).1 hr.2
  have hpos : weight V (Metric.ball x (r * ρ)) ≠ 0 :=
    ((Measure.mem_support_iff_forall x).1 hx _ (Metric.ball_mem_nhds x (mul_pos hr.1 hρ))).ne'
  have hfin : weight V (Metric.ball x (r * ρ)) ≠ ⊤ :=
    ((measure_mono ((Metric.ball_subset_ball (hrρ.le.trans (min_le_left _ _))).trans
      Metric.ball_subset_closedBall)).trans_lt (h.isCompact_closedBall hδU).measure_lt_top).ne
  have hc₀ : (ENNReal.ofReal r)⁻¹ ^ k * weight V (Metric.ball x (r * ρ)) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (by simp)) hpos
  have hc : (ENNReal.ofReal r)⁻¹ ^ k * weight V (Metric.ball x (r * ρ)) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp [hr.1]) hfin
  obtain ⟨h₁, h₂⟩ := H V r ρ hr.1 (hrρ.trans_le (min_le_right _ _))
  constructor
  · rw [ENNReal.le_div_iff_mul_le (.inl hc₀) (.inl hc)]
    refine le_trans ?_ h₁
    gcongr
    rw [ENNReal.ofReal_sub _ he'.le, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
    exact tsub_le_tsub_left heε.le _
  · refine ENNReal.div_le_of_le_mul (h₂.trans ?_)
    gcongr
    rw [ENNReal.ofReal_add zero_le_one he'.le, ENNReal.ofReal_one, ENNReal.ofReal_coe_nnreal]
    exact add_le_add_right heε.le _

end Metric

end TauCeti.grassmannBundle

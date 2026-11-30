/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Complex.BorderedHolomorphic.ClosedDisc.HalfTwist.SectionIndex
import TauCeti.Analysis.Complex.Conformal.LocalIndex

/-!
# Maslov normalization on the disc

In a doubled Cayley chart centered at the point over `-1`, an odd half twist has a simple
zero. Its scalar coordinate is a continuous nonvanishing factor times the coordinate
`w` for a positive twist and times `conj w` for a negative twist. Its local index is
therefore the sign of the twist, and an even twist has no zero there
(`halfTwistSectionIndex_inl_neg_one`).

The Maslov index is the sum of the indices at this seam point and the two sheet centres.
The interior indices give the signed integer quotient of the absolute twist by two on each
sheet. Adding the seam contribution gives the disc normalization `μ(ℂ, e^{ikθ/2} ℝ) = k`
(`maslovIndex_halfTwistCore`).

## References

* D. McDuff and D. Salamon, *J-holomorphic Curves and Symplectic Topology*, second edition,
  Theorem C.3.5 (normalization of the boundary Maslov index).
-/

public section

noncomputable section

open Bundle CategoryTheory Complex ComplexConjugate Filter Module Set
open TauCeti TauCeti.FiniteRankBundleCore TauCeti.VectorBundleOrientation
open scoped Complex.UnitDisc Manifold Topology

namespace Complex.UnitClosedDisc

local notation "A" => (borderedInterior 𝕔𝔻 : Set 𝕔𝔻)ᶜ
local notation "D" => SchottkyDouble 𝕔𝔻
local notation "B" k => doubleAlong (halfTwistCore k) (isRealAlong_halfTwistCore k)
local notation "G" k => (Fin (FiniteRankBundleCore.rank (B k)) → ℂ)
local notation "V" => (Fin 1 → ℂ)
local notation "σ" k => doubleAlongSection (isRealAlong_halfTwistCore k)
  (halfTwistSection k) (halfTwistSection_real k)

private def seamPoint : 𝕔𝔻 := ⟨-1, by simp⟩

private theorem coe_seamPoint : (seamPoint : ℂ) = -1 := rfl

private theorem seamPoint_norm : ‖(seamPoint : ℂ)‖ = 1 := by
  rw [coe_seamPoint, norm_neg, norm_one]

private def seamHalfChart : OpenPartialHomeomorph 𝕔𝔻 ClosedUpperHalfPlane :=
  cayleyChart (-1) (by simp)

private theorem seamHalfChart_mem_borderedAtlas :
    seamHalfChart ∈ borderedHolomorphicGroupoid.maximalAtlas 𝕔𝔻 :=
  borderedHolomorphicGroupoid.subset_maximalAtlas (cayleyChart_mem_atlas _ _)

private def seamChart : OpenPartialHomeomorph D ℂ :=
  SchottkyDouble.doubleChart seamHalfChart
    (borderedHolomorphicGroupoid_maximalAtlas_subset ENat.LEInfty.out
      seamHalfChart_mem_borderedAtlas)

private theorem seamChart_mem_atlas : seamChart ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 D :=
  SchottkyDouble.doubleChart_mem_maximalAtlas seamHalfChart_mem_borderedAtlas

private theorem seamPoint_mem_seamChart : DoubleAlong.inl A seamPoint ∈ seamChart.source := by
  rw [seamChart, SchottkyDouble.doubleChart_source, mem_preimage, DoubleAlong.fold_inl,
    seamHalfChart, cayleyChart_source]
  change (seamPoint : ℂ) ≠ -(-1 : ℂ)
  norm_num [coe_seamPoint]

private theorem seamChart_seamPoint : seamChart (DoubleAlong.inl A seamPoint) = 0 := by
  rw [seamChart, SchottkyDouble.doubleChart_inl]
  simp [seamHalfChart, coe_seamPoint]

private def inverseCayley (w : ℂ) : ℂ := (-1 : ℂ) * (I - w) / (w + I)

private theorem inverseCayley_zero : inverseCayley 0 = -1 := by
  simp [inverseCayley]

private theorem continuousAt_inverseCayley : ContinuousAt inverseCayley 0 := by
  unfold inverseCayley
  fun_prop (disch := simp)

private theorem one_add_inverseCayley {w : ℂ} (hw : w + I ≠ 0) :
    1 + inverseCayley w = (2 / (w + I)) * w := by
  unfold inverseCayley
  field_simp
  ring

private def signedValue (k : ℤ) (z : ℂ) : ℂ := if 0 ≤ k then z else conj z

private theorem signedValue_conj (k : ℤ) (z : ℂ) :
    signedValue k (conj z) = conj (signedValue k z) := by
  unfold signedValue
  split_ifs <;> rfl

private theorem signedValue_mul (k : ℤ) (z w : ℂ) :
    signedValue k (z * w) = signedValue k z * signedValue k w := by
  unfold signedValue
  split_ifs <;> simp

private theorem continuous_signedValue (k : ℤ) : Continuous (signedValue k) := by
  unfold signedValue
  split_ifs
  · exact continuous_id
  · exact continuous_conj

private def seamFrame (k : ℤ) (z : ℂ) : ℂ :=
  exp ((k / 2 : ℂ) * (log (-1) + log (z / (-1))))

private theorem seamFrame_eq (k : ℤ) (z : 𝕔𝔻) :
    seamFrame k z = exp (halfTwistExponent k seamPoint z) := by
  rw [halfTwistExponent_of_norm_eq_one k seamPoint_norm, coe_seamPoint, seamFrame]

private theorem continuousAt_seamFrame (k : ℤ) : ContinuousAt (seamFrame k) (-1) := by
  unfold seamFrame
  have hlog : ContinuousAt log ((-1 : ℂ) / (-1)) :=
    continuousAt_clog (Or.inl (by norm_num))
  have hz : ContinuousAt (fun z : ℂ ↦ z / (-1)) (-1) := by fun_prop (disch := norm_num)
  have hc : ContinuousAt (fun z : ℂ ↦ log (z / (-1))) (-1) :=
    ContinuousAt.comp' (f := fun z : ℂ ↦ z / (-1)) hlog hz
  exact continuous_exp.continuousAt.comp
    (continuousAt_const.mul (continuousAt_const.add hc))

private theorem seamFrame_neg_one (k : ℤ) (hk : Odd k) :
    seamFrame k (-1) = I ∨ seamFrame k (-1) = -I := by
  rw [← sq_eq_sq_iff_eq_or_eq_neg, I_sq]
  have h := sq_exp_halfTwistExponent k (i := seamPoint) (z := seamPoint) seamPoint_norm
    (by rw [coe_seamPoint]; exact neg_ne_zero.2 one_ne_zero)
  rwa [← seamFrame_eq, coe_seamPoint, hk.neg_one_zpow] at h

private def upperFactor (k : ℤ) (w : ℂ) : ℂ :=
  (seamFrame k (inverseCayley w))⁻¹ *
    signedValue k ((inverseCayley w) ^ (k.natAbs / 2) * (2 / (w + I)))

private theorem continuousAt_upperFactor (k : ℤ) : ContinuousAt (upperFactor k) 0 := by
  unfold upperFactor
  have hframe : ContinuousAt (seamFrame k) (inverseCayley 0) := by
    rw [inverseCayley_zero]
    exact continuousAt_seamFrame k
  have hfrac : ContinuousAt (fun w : ℂ ↦ 2 / (w + I)) 0 := by fun_prop (disch := simp)
  exact ((hframe.comp continuousAt_inverseCayley).inv₀ (exp_ne_zero _)).mul
    ((continuous_signedValue k).continuousAt.comp
      ((continuousAt_inverseCayley.pow _).mul hfrac))

private theorem upperFactor_zero_ne (k : ℤ) : upperFactor k 0 ≠ 0 := by
  unfold upperFactor signedValue
  rw [inverseCayley_zero, zero_add]
  have h : ((-1 : ℂ) ^ (k.natAbs / 2) * (2 / I)) ≠ 0 := by
    exact mul_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero))
      (div_ne_zero two_ne_zero I_ne_zero)
  split_ifs
  · exact mul_ne_zero (inv_ne_zero (exp_ne_zero _)) h
  · exact mul_ne_zero (inv_ne_zero (exp_ne_zero _)) ((map_ne_zero _).2 h)

private theorem conj_upperFactor_zero (k : ℤ) (hk : Odd k) :
    conj (upperFactor k 0) = upperFactor k 0 := by
  rw [upperFactor, inverseCayley_zero, zero_add]
  rcases seamFrame_neg_one k hk with h | h <;>
    rw [h] <;>
    unfold signedValue <;> split_ifs <;>
    simp [map_mul, map_neg, conj_I, map_pow, map_one, map_ofNat, inv_neg, neg_neg, neg_mul, mul_neg]

private def seamFactor (k : ℤ) (w : ℂ) : ℂ :=
  if 0 ≤ w.im then upperFactor k w else conj (upperFactor k (conj w))

private theorem seamFactor_zero (k : ℤ) :
    seamFactor k 0 = upperFactor k 0 := by
  simp [seamFactor]

private theorem continuousAt_seamFactor (k : ℤ) (hk : Odd k) :
    ContinuousAt (seamFactor k) 0 := by
  have hu := continuousAt_upperFactor k
  have hl : Tendsto (fun w ↦ conj (upperFactor k (conj w))) (𝓝 0) (𝓝 (upperFactor k 0)) := by
    have hin : ContinuousAt (starRingEnd ℂ : ℂ → ℂ) 0 := continuous_conj.continuousAt
    have hc₁ : ContinuousAt (fun w ↦ upperFactor k (conj w)) 0 :=
      hu.comp_of_eq hin (map_zero _)
    have hc : ContinuousAt (fun w ↦ conj (upperFactor k (conj w))) 0 :=
      continuous_conj.continuousAt.comp' hc₁
    simpa only [ContinuousAt, map_zero, conj_upperFactor_zero k hk] using hc
  change Tendsto (seamFactor k) (𝓝 0) (𝓝 (seamFactor k 0))
  rw [seamFactor_zero]
  refine tendsto_iff_eventually.2 fun s hs ↦ ?_
  filter_upwards [hu.eventually hs, hl.eventually hs] with w hwu hwl
  unfold seamFactor
  split_ifs <;> assumption

private theorem upperFactor_mul_signedValue (k : ℤ) (hk : k.natAbs % 2 = 1) {w : ℂ}
    (hw : w + I ≠ 0) :
    upperFactor k w * signedValue k w =
      (seamFrame k (inverseCayley w))⁻¹ * halfTwistProfile k (inverseCayley w) := by
  have hprofile (z : ℂ) :
      halfTwistProfile k z = signedValue k (z ^ (k.natAbs / 2) * (1 + z)) := by
    rcases le_or_gt 0 k with h | h
    · simp only [halfTwistProfile_of_nonneg h, signedValue, h, hk, pow_one, ↓reduceIte]
    · simp only [halfTwistProfile_of_neg h, signedValue, h.not_ge, hk, pow_one, ↓reduceIte]
  rw [upperFactor, mul_assoc, ← signedValue_mul, hprofile, one_add_inverseCayley hw, mul_assoc]

private theorem section_transition_to_seam (k : ℤ) {x : 𝕔𝔻} (hx : x ∈ halfTwistDomain seamPoint)
    (j : Fin 1) :
    (halfTwistCore k).core.coordChange x seamPoint x
        ((halfTwistSection k).fiberMap x (fun _ ↦ 1)) j =
      (seamFrame k x)⁻¹ * halfTwistProfile k x := by
  let v : V := (halfTwistSection k).fiberMap x (fun _ ↦ 1)
  change (halfTwistFrames k).core.core.coordChange x seamPoint x v j = _
  have hxx : x ∈ (halfTwistFrames k).domain x := by
    rw [halfTwistFrames_domain]
    exact mem_halfTwistDomain_self x
  have hi : x ∈ (halfTwistFrames k).domain seamPoint := by
    rwa [halfTwistFrames_domain]
  have hv : v = ((exp (halfTwistExponent k x x))⁻¹ * halfTwistProfile k x) •
      (fun _ : Fin 1 ↦ (1 : ℂ)) := by
    rw [show v = (halfTwistSection k).fiberMap x (fun _ ↦ 1) from rfl, fiberMap_halfTwistSection]
    rfl
  rw [LocalFrames.coordChange_core_apply, LocalFrames.frameAt_of_mem _ hxx,
    LocalFrames.frameAt_of_mem _ hi, halfTwistFrames_frame_symm_apply, halfTwistFrames_frame_apply,
    seamFrame_eq, hv]
  simp only [Pi.smul_apply, smul_eq_mul, mul_one]
  field_simp [exp_ne_zero]

private theorem seam_frame_read_inl (k : ℤ) {x : 𝕔𝔻} (hx : x ∈ halfTwistDomain seamPoint)
    (j : Fin 1) :
    ((B k).core.localTriv (DoubleAlong.inl A seamPoint) (TotalSpace.mk' (G k)
      (DoubleAlong.inl A x) (halfTwistDoubledSection k (DoubleAlong.inl A x)))).2 j =
      (seamFrame k x)⁻¹ * halfTwistProfile k x := by
  rw [VectorBundleCore.localTriv_apply]
  let v : Fin (halfTwistCore k).rank → ℂ := halfTwistDoubledSection k (DoubleAlong.inl A x)
  let j' : Fin (halfTwistCore k).rank := j
  change doubleAlongCoordChange (halfTwistCore k) A (DoubleAlong.inl A x)
    (DoubleAlong.inl A seamPoint) (DoubleAlong.inl A x) v j' = _
  rw [doubleAlongCoordChange_inl, DoubleAlong.fold_inl, DoubleAlong.fold_inl]
  have hv : v = (halfTwistSection k).fiberMap x (fun _ ↦ 1) := by
    unfold v halfTwistDoubledSection
    rw [fiberMap_doubleAlongSection_inl]
    rfl
  rw [hv]
  exact section_transition_to_seam k hx j

private theorem seam_frame_read_inr (k : ℤ) {x : 𝕔𝔻} (hx : x ∈ halfTwistDomain seamPoint)
    (j : Fin 1) :
    ((B k).core.localTriv (DoubleAlong.inl A seamPoint) (TotalSpace.mk' (G k)
      (DoubleAlong.inr A x) (halfTwistDoubledSection k (DoubleAlong.inr A x)))).2 j =
      conj ((seamFrame k x)⁻¹ * halfTwistProfile k x) := by
  rw [VectorBundleCore.localTriv_apply]
  let v : Fin (halfTwistCore k).rank → ℂ := halfTwistDoubledSection k (DoubleAlong.inr A x)
  let j' : Fin (halfTwistCore k).rank := j
  change doubleAlongCoordChange (halfTwistCore k) A (DoubleAlong.inr A x)
    (DoubleAlong.inl A seamPoint) (DoubleAlong.inr A x) v j' = _
  have h₁ : x ∈ (halfTwistCore k).core.baseSet (DoubleAlong.fold A (DoubleAlong.inr A x)) := by
    rw [DoubleAlong.fold_inr]
    exact (halfTwistCore k).core.mem_baseSet_at x
  have h₂ : x ∈ (halfTwistCore k).core.baseSet
      (DoubleAlong.fold A (DoubleAlong.inl A seamPoint)) := by
    rw [DoubleAlong.fold_inl]
    change x ∈ (halfTwistFrames k).domain seamPoint
    rwa [halfTwistFrames_domain]
  rw [doubleAlongCoordChange_inr (isRealAlong_halfTwistCore k) h₁ h₂,
    DoubleAlong.fold_inr, DoubleAlong.fold_inl]
  let f : V →L[ℂ] V := (halfTwistCore k).core.coordChange x seamPoint x
  let g : V →L[ℂ] V := (halfTwistSection k).fiberMap x
  have hv : v = (star (WithConv.toConv g)).ofConv (fun _ ↦ 1) := by
    unfold v halfTwistDoubledSection
    rw [fiberMap_doubleAlongSection_inr]
    rfl
  rw [hv]
  have hstar : star (fun _ : Fin 1 ↦ (1 : ℂ)) = (fun _ : Fin 1 ↦ (1 : ℂ)) := by ext; simp
  have hconj : (star (WithConv.toConv f)).ofConv
      ((star (WithConv.toConv g)).ofConv (fun _ ↦ 1)) j =
      conj (f (g (fun _ ↦ 1)) j) := by
    rw [ContinuousLinearMap.intrinsicStar_apply, ContinuousLinearMap.intrinsicStar_apply,
      hstar, star_star, Pi.star_apply]
    rfl
  exact hconj.trans (congrArg (starRingEnd ℂ) (section_transition_to_seam k hx j))

private theorem eventually_seam_domain :
    ∀ᶠ w in 𝓝 (0 : ℂ), DoubleAlong.fold A (seamChart.symm w) ∈ halfTwistDomain seamPoint := by
  have htarget : (0 : ℂ) ∈ seamChart.target := by
    rw [← seamChart_seamPoint]
    exact seamChart.map_source seamPoint_mem_seamChart
  have hsymm : seamChart.symm 0 = DoubleAlong.inl A seamPoint := by
    rw [← seamChart_seamPoint, seamChart.left_inv seamPoint_mem_seamChart]
  have hcont := (DoubleAlong.fold A).continuous.continuousAt.comp
    (seamChart.continuousOn_symm.continuousAt (seamChart.open_target.mem_nhds htarget))
  apply hcont.eventually
  rw [Function.comp_apply, hsymm, DoubleAlong.fold_inl]
  exact (isOpen_halfTwistDomain _).mem_nhds (mem_halfTwistDomain_self _)

private theorem eventually_seam_frame_read (k : ℤ) (hk : k.natAbs % 2 = 1) :
    ∀ᶠ w in 𝓝 (0 : ℂ), ∀ j : Fin 1,
      ((B k).core.localTriv (DoubleAlong.inl A seamPoint)
        (TotalSpace.mk' (G k) (seamChart.symm w)
          (halfTwistDoubledSection k (seamChart.symm w)))).2 j =
        seamFactor k w * signedValue k w := by
  filter_upwards [eventually_seam_domain] with w hw
  intro j
  by_cases him : 0 ≤ w.im
  · let x := seamHalfChart.symm (ClosedUpperHalfPlane.fold w)
    have h₁ : seamChart.symm w = DoubleAlong.inl A x :=
      SchottkyDouble.doubleChart_symm_apply_of_im_nonneg (e := seamHalfChart) _ him
    have hx : (x : ℂ) = inverseCayley w := by
      simp [x, seamHalfChart, inverseCayley, ClosedUpperHalfPlane.coe_fold_of_im_nonneg him]
    rw [h₁, DoubleAlong.fold_inl] at hw
    rw [h₁, seam_frame_read_inl k hw j, hx, seamFactor, ite_eq_left him,
      upperFactor_mul_signedValue k hk (add_I_ne_zero_of_im_nonneg him)]
  · have him' : w.im < 0 := lt_of_not_ge him
    let x := seamHalfChart.symm (ClosedUpperHalfPlane.fold w)
    have h₁ : seamChart.symm w = DoubleAlong.inr A x :=
      SchottkyDouble.doubleChart_symm_apply_of_im_neg (e := seamHalfChart) _ him'
    have hx : (x : ℂ) = inverseCayley (conj w) := by
      simp [x, seamHalfChart, inverseCayley, ClosedUpperHalfPlane.coe_fold_of_im_nonpos him'.le]
    rw [h₁, DoubleAlong.fold_inr] at hw
    rw [h₁, seam_frame_read_inr k hw j, hx, seamFactor, ite_eq_right him,
      ← upperFactor_mul_signedValue k hk (add_I_ne_zero_of_im_nonneg (by simpa using him'.le)),
      map_mul, signedValue_conj, conj_conj]

private theorem localIndex_seam_germ (k : ℤ) (hk : Odd k) {g : C(ℂ, ℂ)}
    (hg : g =ᶠ[𝓝 0] fun w ↦ seamFactor k w * signedValue k w) :
    (complexHomologicalOrientation ℂ).localIndex (complexHomologicalOrientation ℂ) g 0 =
      if 0 ≤ k then 1 else -1 := by
  let O := complexHomologicalOrientation ℂ
  have hv := continuousAt_seamFactor k hk
  have hv₀ : seamFactor k 0 ≠ 0 := seamFactor_zero k ▸ upperFactor_zero_ne k
  rcases le_or_gt 0 k with hn | hn
  · rw [ite_eq_left hn]
    have h := O.localIndex_eq_of_eventually_eq_mul_pow (m := 1) one_ne_zero hv hv₀
      (f := g) (hg.mono fun w hw ↦ by simpa [signedValue, hn] using hw)
    exact h
  · rw [ite_eq_right hn.not_ge]
    let c : C(ℂ, ℂ) := ⟨starRingEnd ℂ, continuous_conj⟩
    have hc : ∀ᶠ w in 𝓝 (0 : ℂ), (c.comp g) w = conj (seamFactor k w) * (w - 0) ^ 1 := by
      filter_upwards [hg] with w hw
      simp [c, hw, signedValue, hn.not_ge]
    have h := O.localIndex_eq_of_eventually_eq_mul_pow (m := 1) one_ne_zero
      (continuous_conj.continuousAt.comp' hv) ((map_ne_zero _).2 hv₀) (f := c.comp g) hc
    have hc' : O.localIndex O (c.comp g) 0 = -O.localIndex O g 0 :=
      O.localIndex_conj_comp 0
    rw [hc'] at h
    change O.localIndex O g 0 = -1
    omega

local instance (k : ℤ) : VectorBundle ℝ (G k) (B k).core.Fiber :=
  VectorBundle.restrictScalars ℝ ℂ (G k) (B k).core.Fiber

/-- At the point over `-1`, the doubled half-twist section has index zero for an even twist
and has index the sign of the twist for an odd twist. -/
theorem halfTwistSectionIndex_inl_neg_one (k : ℤ) :
    halfTwistSectionIndex k (DoubleAlong.inl A ⟨-1, by simp⟩) =
      if k.natAbs % 2 = 1 then (if 0 ≤ k then 1 else -1) else 0 := by
  change halfTwistSectionIndex k (DoubleAlong.inl A seamPoint) = _
  have hz : halfTwistDoubledSection k (DoubleAlong.inl A seamPoint) = 0 ↔ k.natAbs % 2 = 1 := by
    rw [halfTwistDoubledSection_eq_zero_iff, DoubleAlong.fold_inl, halfTwistProfile_eq_zero_iff]
    simp [coe_seamPoint]
  by_cases hk : k.natAbs % 2 = 1
  swap
  · rw [ite_eq_right hk]
    exact halfTwistSectionIndex_of_ne_zero k (fun h ↦ hk (hz.1 h))
  rw [ite_eq_left hk]
  let p := DoubleAlong.inl A seamPoint
  let e := trivializationAt (G k) (B k).core.Fiber p
  have he : e = (B k).core.localTriv p := (B k).trivializationAt_core p
  have hpe : p ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt' p
  have hcont := seamChart.continuousOn.continuousAt (seamChart.open_source.mem_nhds
    seamPoint_mem_seamChart)
  have ht : Tendsto seamChart (𝓝 p) (𝓝 (0 : ℂ)) := by
    rw [← seamChart_seamPoint]
    exact hcont
  have hread := ht.eventually (eventually_seam_frame_read k hk)
  have hread' : ∀ᶠ x in 𝓝 p, seamFactor k (seamChart x) * signedValue k (seamChart x) =
      ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ
        (e (TotalSpace.mk' (G k) x (halfTwistDoubledSection k x))).2 := by
    filter_upwards [hread, seamChart.open_source.mem_nhds seamPoint_mem_seamChart] with x hx hxs
    have hh := hx (default : Fin 1)
    change ((B k).core.localTriv p (TotalSpace.mk' (G k) (seamChart.symm (seamChart x))
      (halfTwistDoubledSection k (seamChart.symm (seamChart x))))).2 (default : Fin 1) =
      seamFactor k (seamChart x) * signedValue k (seamChart x) at hh
    rw [seamChart.left_inv hxs] at hh
    rw [he]
    exact hh.symm
  obtain ⟨g, hg, hindex⟩ := exists_eventuallyEq_and_sectionIndex_complex_eq_localIndex
    (continuous_halfTwistDoubledSection k) (hz.2 hk) hpe seamChart_mem_atlas seamPoint_mem_seamChart
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ) (by simp)
    (g := fun w ↦ seamFactor k w * signedValue k w) hread'
  rw [seamChart_seamPoint] at hg hindex
  exact hindex.trans (localIndex_seam_germ k (Int.natAbs_odd.1 (Nat.odd_iff.2 hk)) hg)

open scoped Classical in
private theorem maslovIndex_eq_sum_halfTwistSectionIndex (k : ℤ) :
    (halfTwistCore k).maslovIndex (isRealAlong_halfTwistCore k) =
      ∑ z ∈ (finite_setOf_halfTwistDoubledSection_eq_zero k).toFinset,
        halfTwistSectionIndex k z := by
  rw [maslovIndex_def, SchottkyDouble.doubledBundleCore_eq,
    FiniteRankBundleCore.firstChernClass_def,
    TauCeti.firstChernClass_eq_lineFirstChernClass (by simp), lineFirstChernClass_def,
    complexEulerClass_def]
  exact evalFundamentalClass_eulerClass_eq_sum_sectionIndex _ _ _
    (continuous_halfTwistDoubledSection k) finrank_real_complex
    (finite_setOf_halfTwistDoubledSection_eq_zero k)

private theorem halfTwistDoubledSection_eq_zero_imp (k : ℤ) {z : D}
    (hz : halfTwistDoubledSection k z = 0) :
    z = DoubleAlong.inl A 0 ∨ z = DoubleAlong.inr A 0 ∨ z = DoubleAlong.inl A seamPoint := by
  rw [halfTwistDoubledSection_eq_zero_iff, halfTwistProfile_eq_zero_iff] at hz
  have hseam : seamPoint ∈ A := notMem_borderedInterior_iff.2 seamPoint_norm
  induction z using DoubleAlong.induction_on with
  | hl x =>
    rw [DoubleAlong.fold_inl] at hz
    rcases hz with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact Or.inl (congrArg (DoubleAlong.inl A) (coe_injective (hx.trans (by simp))))
    · exact Or.inr (Or.inr (congrArg (DoubleAlong.inl A) (coe_injective
        (hx.trans coe_seamPoint.symm))))
  | hr x =>
    rw [DoubleAlong.fold_inr] at hz
    rcases hz with ⟨hx, _⟩ | ⟨hx, _⟩
    · exact Or.inr (Or.inl (congrArg (DoubleAlong.inr A) (coe_injective (hx.trans (by simp)))))
    · have he : x = seamPoint := coe_injective (hx.trans coe_seamPoint.symm)
      exact Or.inr (Or.inr ((congrArg (DoubleAlong.inr A) he).trans
        ((DoubleAlong.inl_eq_inr_iff A).2 ⟨rfl, hseam⟩).symm))

private theorem inl_zero_ne_inr_zero : DoubleAlong.inl A 0 ≠ DoubleAlong.inr A 0 := by
  intro h
  have hs := congrArg schottkyDoubleDiffeomorph h
  simp at hs

private theorem inl_zero_ne_seam : DoubleAlong.inl A 0 ≠ DoubleAlong.inl A seamPoint := by
  intro h
  have hs := congrArg (fun z ↦ (DoubleAlong.fold A z : ℂ)) h
  simp [coe_seamPoint] at hs

private theorem inr_zero_ne_seam : DoubleAlong.inr A 0 ≠ DoubleAlong.inl A seamPoint := by
  intro h
  have hs := congrArg (fun z ↦ (DoubleAlong.fold A z : ℂ)) h
  simp [coe_seamPoint] at hs

open scoped Classical in
private theorem sum_halfTwistSectionIndex (k : ℤ) :
    (∑ z ∈ (finite_setOf_halfTwistDoubledSection_eq_zero k).toFinset, halfTwistSectionIndex k z) =
      halfTwistSectionIndex k (DoubleAlong.inl A 0) +
      halfTwistSectionIndex k (DoubleAlong.inr A 0) +
      halfTwistSectionIndex k (DoubleAlong.inl A seamPoint) := by
  let T : Finset D := {DoubleAlong.inl A 0, DoubleAlong.inr A 0, DoubleAlong.inl A seamPoint}
  have hsub : (finite_setOf_halfTwistDoubledSection_eq_zero k).toFinset ⊆ T := by
    intro z hz
    simpa only [T, Finset.mem_insert, Finset.mem_singleton] using
      halfTwistDoubledSection_eq_zero_imp k
        ((finite_setOf_halfTwistDoubledSection_eq_zero k).mem_toFinset.1 hz)
  have h₁ : DoubleAlong.inl A 0 ∉ ({DoubleAlong.inr A 0, DoubleAlong.inl A seamPoint} :
      Finset D) := by
    intro h
    rcases Finset.mem_insert.1 h with h | h
    · exact inl_zero_ne_inr_zero h
    · exact inl_zero_ne_seam (Finset.mem_singleton.1 h)
  have h₂ : DoubleAlong.inr A 0 ∉ ({DoubleAlong.inl A seamPoint} : Finset D) :=
    fun h ↦ inr_zero_ne_seam (Finset.mem_singleton.1 h)
  calc
    _ = ∑ z ∈ T, halfTwistSectionIndex k z :=
      Finset.sum_subset hsub fun z _ hz ↦
        halfTwistSectionIndex_of_ne_zero k fun hs ↦
          hz ((finite_setOf_halfTwistDoubledSection_eq_zero k).mem_toFinset.2 hs)
    _ = _ := by
      unfold T
      rw [Finset.sum_insert h₁, Finset.sum_insert h₂, Finset.sum_singleton, add_assoc]

/-- **Disc normalization.** The Maslov index of the half-twisted bundle pair
`(ℂ, e^{ikθ/2} ℝ)` on the closed disc is `k` for every integer twist. -/
theorem maslovIndex_halfTwistCore (k : ℤ) :
    (halfTwistCore k).maslovIndex (isRealAlong_halfTwistCore k) = k := by
  rw [maslovIndex_eq_sum_halfTwistSectionIndex, sum_halfTwistSectionIndex,
    halfTwistSectionIndex_inl_zero, halfTwistSectionIndex_inr_zero]
  rw [show seamPoint = ⟨-1, by simp⟩ from rfl, halfTwistSectionIndex_inl_neg_one]
  have hpar := Nat.mod_two_eq_zero_or_one k.natAbs
  rcases le_or_gt 0 k with hk | hk
  · have hcast : (k.natAbs : ℤ) = k := Int.natAbs_of_nonneg hk
    rcases hpar with h | h <;> simp only [hk, h, ↓reduceIte] <;> omega
  · have hcast : (k.natAbs : ℤ) = -k := Int.ofNat_natAbs_of_nonpos hk.le
    rcases hpar with h | h <;> simp only [hk.not_ge, h, ↓reduceIte] <;> omega

end Complex.UnitClosedDisc

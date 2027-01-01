/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Normalize
public import Mathlib.Analysis.Quaternion
public import TauCeti.Algebra.Quaternion.ComplexMatrix
public import TauCeti.Analysis.Normed.Module.Ball.Opens
public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.HomotopyClass
public import TauCeti.Geometry.Lie.Subgroup.Unitary.Examples
import TauCeti.AlgebraicTopology.Sphere.Contractible
import TauCeti.Analysis.InnerProductSpace.Normalize
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.BallExtension
import TauCeti.Analysis.PDE.YangMills.SobolevGauge.ExteriorDomain
import TauCeti.Topology.Algebra.Quaternion.Unitary

/-!
# Checks for the homotopy class of a critical gauge transformation

* The constant map `-1` with values in `{1, -1}` extends to every ball, but its class is not `1`.
* On an exterior domain a constant map has derivative zero and the class of a constant map.
* Regard `ℝ⁴` as the quaternions. The map `x ↦ x / ‖x‖` from the nonzero quaternions to the unit
  quaternions, which are `SU(2)`, is smooth. Its class is that of a homeomorphism `S³ → SU(2)`,
  and is not that of a constant map. So it has no extension of critical regularity from an
  annulus to the ball, in `G^{1,4}_loc` or in `G^{2,2}`, and its derivative is not in `L⁴` outside a
  ball.
* In dimension one, the sign function on the nonzero real numbers has derivative zero, and its class
  with values in `{1, -1}` is not that of a constant map. So the result on exterior domains needs
  the dimension to be different from one.
-/

public section

noncomputable section

open ClosedSubgroup MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Matrix.Norms.Frobenius Quaternion

namespace TauCeti.Examples.SphereClass

/-! ### Constant maps -/

section PmOne

open TauCeti.Lie (pmOneSubgroup mem_pmOneSubgroup_iff finite_pmOneSubgroup)

/-- The element `-1` of `{1, -1}`. -/
def negOne : pmOneSubgroup := ⟨-1, mem_pmOneSubgroup_iff.2 (.inr (Unitary.coe_neg 1))⟩

@[simp]
theorem coe_negOne : ((negOne : Matrix.unitaryGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) = -1 :=
  Unitary.coe_neg 1

/-- `-1` is not in the identity component of `{1, -1}`. -/
theorem negOne_notMem_pathComponentOne : negOne ∉ Subgroup.pathComponentOne pmOneSubgroup := by
  have : Finite pmOneSubgroup := finite_pmOneSubgroup.to_subtype
  intro h
  have h1 : negOne = (1 : pmOneSubgroup) := by
    simpa using pathComponent_subset_component _ h
  have h2 := congrArg (fun g : pmOneSubgroup ↦
    ((g : Matrix.unitaryGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ) 0 0) h1
  norm_num at h2

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

/-- The class of the constant map `-1` with values in `{1, -1}` is not that of the constant `1`. -/
theorem sphereClass_neg_one_ne_one [Nontrivial E] {a b : ℝ} (hab : a < b) :
    pmOneSubgroup.sphereClass a b (fun _ : E ↦ (-1 : Matrix (Fin 1) (Fin 1) ℂ)) μ ≠ 1 := by
  have h := (sphereClass_const_eq_one_iff (E := E) (μ := μ) hab negOne).not.2
    negOne_notMem_pathComponentOne
  rwa [coe_negOne] at h

/-- On an exterior domain, a constant map has weak derivative zero and the class of a constant. -/
example {n 𝕜 : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜]
    {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)} (hd : finrank ℝ E ≠ 1) {a : ℝ} (ha : 0 ≤ a)
    (g : G) :
    ∃ g' : G, ∀ b > a, G.sphereClass a b
      (fun _ : E ↦ ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)) μ =
        HomotopyClassGroup.mk _ G (ContinuousMap.const _ g') := by
  have hD := TauCeti.hasWeakFDerivOn_const (μ := μ) (Ω := (⊤ : Opens E))
    ((g : Matrix.unitaryGroup n 𝕜) : Matrix n n 𝕜)
  refine (memWkpLoc_const (Ω := ⊤) g).exists_forall_sphereClass_eq_mk_const_of_memLp hd ha
    (subset_univ _) hD ?_
  -- The codomain of the derivative carries the topology of the norm on matrices.
  exact MemLp.zero' (ε := @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) E _ _ (Matrix n n 𝕜)
    PseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _)

end PmOne

/-! ### The degree-one map in dimension four -/

section Quaternion

/-- The four-dimensional Euclidean space, identified with the quaternions. -/
local notation "ℝ⁴" => EuclideanSpace ℝ (Fin 4)

/-- The map `x ↦ x / ‖x‖` from the nonzero vectors of `ℝ⁴`, regarded as quaternions, to `SU(2)`. -/
def unitQuaternionMatrix (x : ℝ⁴) : Matrix (Fin 2) (Fin 2) ℂ :=
  Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm (NormedSpace.normalize x))

/-- The matrix of the normalized quaternion `x / ‖x‖`. -/
theorem unitQuaternionMatrix_apply (x : ℝ⁴) : unitQuaternionMatrix x =
    Quaternion.toComplexMatrix
      (Quaternion.linearIsometryEquivTuple.symm (NormedSpace.normalize x)) :=
  (rfl)

/-- The continuous map underlying the homeomorphism from the unit sphere of `ℝ⁴` to `SU(2)`. -/
def sphereToSU2 : C(sphere (0 : ℝ⁴) 1, ClosedSubgroup.specialUnitary (Fin 2) ℂ) where
  toFun θ :=
    let U := Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup
      (Quaternion.unitaryHomeomorphEuclideanSphere.symm θ)
    ⟨⟨U, U.property.1⟩, ClosedSubgroup.mem_specialUnitary_iff _ _ |>.2 U.property.2⟩
  continuous_toFun := by fun_prop

@[simp]
theorem coe_sphereToSU2 (θ : sphere (0 : ℝ⁴) 1) :
    ((sphereToSU2 θ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) =
      Quaternion.toComplexMatrix (Quaternion.linearIsometryEquivTuple.symm (θ : ℝ⁴)) := by
  simp [sphereToSU2, -Quaternion.linearIsometryEquivTuple_symm_apply]

/-- On a vector whose normalization lies on the unit sphere, `x ↦ x / ‖x‖` is `sphereToSU2`. -/
private theorem unitQuaternionMatrix_eq_coe_sphereToSU2 {x : ℝ⁴}
    (hx : NormedSpace.normalize x ∈ sphere (0 : ℝ⁴) 1) :
    unitQuaternionMatrix x = ((sphereToSU2 ⟨NormedSpace.normalize x, hx⟩ :
      Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
  rw [coe_sphereToSU2, unitQuaternionMatrix_apply]

/-- The value of `sphereToSU2`, as an element of Mathlib's special unitary group. -/
private theorem mk_coe_sphereToSU2 (θ : sphere (0 : ℝ⁴) 1)
    (h : ((sphereToSU2 θ : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) ∈
      Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (⟨_, h⟩ : Matrix.specialUnitaryGroup (Fin 2) ℂ) =
      Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup
        (Quaternion.unitaryHomeomorphEuclideanSphere.symm θ) :=
  Subtype.ext <| by simp [-Quaternion.linearIsometryEquivTuple_symm_apply]

/-- The homeomorphism from `S³` to `SU(2)` is not homotopic to a constant map. -/
theorem not_homotopic_sphereToSU2_const (g : ClosedSubgroup.specialUnitary (Fin 2) ℂ) :
    ¬ sphereToSU2.Homotopic (ContinuousMap.const _ g) := by
  intro h
  -- A continuous left inverse of the map.
  let r : C(ClosedSubgroup.specialUnitary (Fin 2) ℂ, sphere (0 : ℝ⁴) 1) :=
    { toFun U := Quaternion.unitaryHomeomorphEuclideanSphere
        (Quaternion.unitaryContinuousMulEquivSpecialUnitaryGroup.symm
          ⟨((U : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ),
            Matrix.mem_specialUnitaryGroup_iff.2 ⟨U.val.property,
              ClosedSubgroup.mem_specialUnitary_iff _ _ |>.1 U.property⟩⟩)
      continuous_toFun := by fun_prop }
  have hr : r.comp sphereToSU2 = ContinuousMap.id _ := by
    ext1 θ
    simp only [r, ContinuousMap.comp_apply, ContinuousMap.coe_mk, ContinuousMap.id_apply]
    rw [mk_coe_sphereToSU2, ContinuousMulEquiv.symm_apply_apply, Homeomorph.apply_symm_apply]
  refine not_contractibleSpace_sphere (E := ℝ⁴) ((contractible_iff_id_nullhomotopic _).2
    ⟨r g, ?_⟩)
  have := (ContinuousMap.Homotopic.refl r).comp h
  rwa [hr] at this

/-- The map `x ↦ x / ‖x‖` lies in every class `G^{k,p}_loc` of the nonzero quaternions, for
`G = SU(2)`. -/
theorem memWkpLoc_unitQuaternionMatrix {k : ℕ} {p : ℝ≥0∞} :
    (ClosedSubgroup.specialUnitary (Fin 2) ℂ).MemWkpLoc k p (puncturedSpace ℝ⁴)
      unitQuaternionMatrix volume := by
  have hcomp : unitQuaternionMatrix = Quaternion.toComplexMatrix.toLinearMap.toContinuousLinearMap ∘
      Quaternion.linearIsometryEquivTuple.symm ∘ NormedSpace.normalize := by
    ext1 x
    simp only [unitQuaternionMatrix_apply, Function.comp_apply,
      LinearMap.coe_toContinuousLinearMap', StarAlgHom.coe_toAlgHom, AlgHom.toLinearMap_apply]
  refine memWkpLoc_of_contDiffOn ?_ fun x hx ↦ ?_
  · rw [hcomp]
    exact (Quaternion.toComplexMatrix.toLinearMap.toContinuousLinearMap.contDiff
      (n := k)).comp_contDiffOn
        (Quaternion.linearIsometryEquivTuple.symm.contDiff.comp_contDiffOn
          (NormedSpace.contDiffOn_normalize.mono fun _ hx ↦ mem_puncturedSpace.1 hx))
  · have hθ : NormedSpace.normalize x ∈ sphere (0 : ℝ⁴) 1 := by
      simpa using NormedSpace.norm_normalize (mem_puncturedSpace.1 hx)
    rw [unitQuaternionMatrix_eq_coe_sphereToSU2 hθ]
    exact mem_image_of_mem _ (sphereToSU2 ⟨_, hθ⟩).property

variable {a b : ℝ}

/-- The class of `x ↦ x / ‖x‖` is that of the homeomorphism `S³ → SU(2)`. -/
theorem sphereClass_unitQuaternionMatrix (ha : 0 ≤ a) (hab : a < b) :
    (ClosedSubgroup.specialUnitary (Fin 2) ℂ).sphereClass a b unitQuaternionMatrix =
      HomotopyClassGroup.mk _ _ sphereToSU2 := by
  refine HasSphereClass.sphereClass_eq (hasSphereClass_iff.2 ?_) hab
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  refine ⟨sphereToSU2, rfl, ae_of_all _ fun θ ↦ ?_⟩
  have hr0 : 0 < r := ha.trans_lt hr.1
  rw [coe_sphereToSU2, unitQuaternionMatrix_apply, NormedSpace.normalize_smul_of_pos hr0,
    NormedSpace.normalize_eq_self_of_norm_eq_one (norm_eq_of_mem_sphere θ)]

/-- The class of `x ↦ x / ‖x‖` is not that of a constant map. -/
theorem sphereClass_unitQuaternionMatrix_ne_mk_const (ha : 0 ≤ a) (hab : a < b)
    (g : ClosedSubgroup.specialUnitary (Fin 2) ℂ) :
    (ClosedSubgroup.specialUnitary (Fin 2) ℂ).sphereClass a b unitQuaternionMatrix ≠
      HomotopyClassGroup.mk _ _ (ContinuousMap.const _ g) := by
  rw [sphereClass_unitQuaternionMatrix ha hab, Ne, HomotopyClassGroup.mk_eq_mk_iff]
  exact not_homotopic_sphereToSU2_const g

/-- The map `x ↦ x / ‖x‖` has no extension of critical regularity from an annulus to the ball. -/
theorem not_memWkpLoc_of_ae_eq_unitQuaternionMatrix (ha : 0 ≤ a) (hab : a < b) {Ω : Opens ℝ⁴}
    (hΩ : ball 0 b ⊆ (Ω : Set ℝ⁴)) {O : ℝ⁴ → Matrix (Fin 2) (Fin 2) ℂ}
    (hO : O =ᵐ[volume.restrict ((fun x : ℝ⁴ ↦ ‖x‖) ⁻¹' Ioo a b)] unitQuaternionMatrix) :
    ¬ (ClosedSubgroup.specialUnitary (Fin 2) ℂ).MemWkpLoc 1 4 Ω O volume := by
  intro h
  obtain ⟨g, hg⟩ := MemWkpLoc.exists_sphereClass_eq_mk_const
    (by simpa using h) ha hΩ
  exact sphereClass_unitQuaternionMatrix_ne_mk_const ha hab g
    ((sphereClass_congr_ae ha hO).symm.trans hg)

/-- The map `x ↦ x / ‖x‖` lies in `G^{2,2}` of the annulus `a < ‖x‖ < b`, for `0 < a`. -/
theorem memWkp_normShell_unitQuaternionMatrix (ha : 0 < a) :
    (ClosedSubgroup.specialUnitary (Fin 2) ℂ).MemWkp 2 2 (normShell ℝ⁴ a b)
      unitQuaternionMatrix volume :=
  memWkpLoc_unitQuaternionMatrix.memWkp_of_isCompact_closure isCompact_closure_normShell
    fun _ hx ↦ mem_puncturedSpace.2 (norm_pos_iff.1 (ha.trans_le (closure_normShell_subset hx).1))

/-- No element of `G^{2,2}` of the ball `‖x‖ < b` is equal to `x ↦ x / ‖x‖` on an annulus
`a < ‖x‖ < b`, `0 ≤ a`, by the extension criterion
`ClosedSubgroup.MemWkp.exists_memWkp_ballOpens_iff` in dimension four. -/
theorem not_exists_memWkp_ballOpens_ae_eq_unitQuaternionMatrix (ha : 0 ≤ a) (hab : a < b) :
    ¬ ∃ O, (ClosedSubgroup.specialUnitary (Fin 2) ℂ).MemWkp 2 2 (ballOpens ℝ⁴ b) O volume ∧
      O =ᵐ[volume.restrict (normShell ℝ⁴ a b)] unitQuaternionMatrix := by
  rintro ⟨O, hO, hOeq⟩
  -- The map is in `G^{2,2}` only away from the origin, so shrink the annulus.
  obtain ⟨a', haa', hab'⟩ := exists_between hab
  have ha' : 0 < a' := ha.trans_lt haa'
  have hp : ((finrank ℝ ℝ⁴ : ℝ≥0∞) / (2 : ℕ)) = 2 := by
    rw [finrank_euclideanSpace_fin, eq_comm, ENNReal.eq_div_iff (by simp) (by simp)]
    norm_num
  have hiff := MemWkp.exists_memWkp_ballOpens_iff (k := 2) (O := unitQuaternionMatrix)
    (G := ClosedSubgroup.specialUnitary (Fin 2) ℂ) (μ := (volume : Measure ℝ⁴)) one_le_two
    (by simp) (by rw [hp]; exact memWkp_normShell_unitQuaternionMatrix (half_pos ha'))
    (half_pos ha').le (half_lt_self ha') hab'
  rw [hp] at hiff
  obtain ⟨g, hg⟩ := hiff.1 ⟨O, hO, ae_restrict_of_ae_restrict_of_subset
    (normShell_mono haa'.le le_rfl) hOeq⟩
  exact sphereClass_unitQuaternionMatrix_ne_mk_const (half_pos ha').le
    ((half_lt_self ha').trans hab') g hg

/-- The derivative of `x ↦ x / ‖x‖` is not in `L⁴` outside a ball. -/
theorem not_memLp_of_hasWeakFDerivOn_unitQuaternionMatrix (ha : 0 ≤ a) {D}
    (hD : TauCeti.HasWeakFDerivOn volume (puncturedSpace ℝ⁴) unitQuaternionMatrix D) :
    ¬ MemLp D 4 (volume.restrict ((fun x : ℝ⁴ ↦ ‖x‖) ⁻¹' Ioi a)) := by
  intro h
  obtain ⟨g, hg⟩ := memWkpLoc_unitQuaternionMatrix.exists_forall_sphereClass_eq_mk_const_of_memLp
    (by simp) ha
    (fun x hx ↦ mem_puncturedSpace.2 (norm_pos_iff.1 (ha.trans_lt (mem_preimage.1 hx)))) hD
    (by simpa using h)
  exact sphereClass_unitQuaternionMatrix_ne_mk_const ha (lt_add_one a) g (hg _ (lt_add_one a))

end Quaternion

/-! ### Dimension one -/

section Sign

open TauCeti.Lie (pmOneSubgroup)

/-- The sign function on the real line, with values in the subgroup `{1, -1}`. -/
def signElement (x : ℝ) : pmOneSubgroup := if 0 < x then 1 else negOne

/-- The sign of a positive number is `1`. -/
theorem signElement_of_pos {x : ℝ} (hx : 0 < x) : signElement x = 1 := by
  rw [signElement, ite_eq_left hx]

/-- The sign of a nonpositive number is `-1`. -/
theorem signElement_of_nonpos {x : ℝ} (hx : x ≤ 0) : signElement x = negOne := by
  rw [signElement, ite_eq_right hx.not_gt]

/-- The sign function on the real line, as a matrix. -/
def signMap (x : ℝ) : Matrix (Fin 1) (Fin 1) ℂ :=
  ((signElement x : Matrix.unitaryGroup (Fin 1) ℂ) : Matrix (Fin 1) (Fin 1) ℂ)

/-- The sign of a positive number is the matrix `1`. -/
theorem signMap_of_pos {x : ℝ} (hx : 0 < x) : signMap x = 1 := by
  simp [signMap, signElement_of_pos hx]

/-- The sign of a nonpositive number is the matrix `-1`. -/
theorem signMap_of_nonpos {x : ℝ} (hx : x ≤ 0) : signMap x = -1 := by
  rw [signMap, signElement_of_nonpos hx, coe_negOne]

private theorem eventually_signElement_eq {x : ℝ} (hx : x ≠ 0) :
    ∀ᶠ y in nhds x, signElement y = signElement x := by
  rcases hx.lt_or_gt with h | h
  · filter_upwards [gt_mem_nhds h] with y hy
    rw [signElement_of_nonpos h.le, signElement_of_nonpos hy.le]
  · filter_upwards [lt_mem_nhds h] with y hy
    rw [signElement_of_pos h, signElement_of_pos hy]

private theorem eventuallyEq_signMap {x : ℝ} (hx : x ≠ 0) :
    signMap =ᶠ[nhds x] fun _ ↦ signMap x :=
  (eventually_signElement_eq hx).mono fun y hy ↦ by simp only [signMap, hy]

private theorem contDiffOn_signMap {k : WithTop ℕ∞} : ContDiffOn ℝ k signMap (puncturedSpace ℝ) :=
  fun _ hx ↦ (contDiffAt_const.congr_of_eventuallyEq
    (eventuallyEq_signMap (mem_puncturedSpace.1 hx))).contDiffWithinAt

/-- The sign function lies in every class `G^{k,p}_loc` of the nonzero real numbers. -/
theorem memWkpLoc_signMap {k : ℕ} {p : ℝ≥0∞} :
    pmOneSubgroup.MemWkpLoc k p (puncturedSpace ℝ) signMap volume :=
  memWkpLoc_of_contDiffOn contDiffOn_signMap fun x _ ↦ mem_image_of_mem _ (signElement x).property

/-- The weak derivative of the sign function on the nonzero real numbers is zero. -/
theorem hasWeakFDerivOn_signMap : TauCeti.HasWeakFDerivOn volume (puncturedSpace ℝ) signMap 0 := by
  refine contDiffOn_signMap.hasWeakFDerivOn_fderiv.congr_ae_deriv ?_
  filter_upwards [ae_restrict_mem (puncturedSpace ℝ).isOpen.measurableSet] with x hx
  exact ((eventuallyEq_signMap (mem_puncturedSpace.1 hx)).fderiv_eq (𝕜 := ℝ)).trans
    (hasFDerivAt_const _ _).fderiv

/-- The class of the sign function is not that of a constant map, although its derivative is zero:
`ClosedSubgroup.MemWkpLoc.exists_forall_sphereClass_eq_mk_const_of_memLp` fails in dimension one. -/
theorem sphereClass_signMap_ne_mk_const {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (g : pmOneSubgroup) :
    pmOneSubgroup.sphereClass a b signMap ≠
      HomotopyClassGroup.mk _ _ (ContinuousMap.const _ g) := by
  let f : C(sphere (0 : ℝ) 1, pmOneSubgroup) :=
    { toFun θ := signElement θ
      continuous_toFun := continuous_iff_continuousAt.2 fun θ ↦
        (continuousAt_const.congr (Filter.EventuallyEq.symm
          (eventually_signElement_eq (ne_zero_of_mem_unit_sphere θ)))).comp
            continuousAt_subtypeVal }
  have hf : pmOneSubgroup.HasSphereClass a b signMap (HomotopyClassGroup.mk _ _ f) := by
    refine hasSphereClass_iff.2 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
    refine ⟨f, rfl, ae_of_all _ fun θ ↦ ?_⟩
    have hr0 : 0 < r := ha.trans_lt hr.1
    simp [signMap, f, signElement, hr0]
  rw [hf.sphereClass_eq hab]
  intro h
  -- Evaluate the two classes at the two points of the sphere.
  have h1 := congrArg (HomotopyClassGroup.eval pmOneSubgroup ⟨1, by simp⟩) h
  have h2 := congrArg (HomotopyClassGroup.eval pmOneSubgroup ⟨-1, by simp⟩) h
  rw [HomotopyClassGroup.eval_mk, HomotopyClassGroup.eval_mk] at h1 h2
  have h3 := h2.trans h1.symm
  simp only [f, signElement, ContinuousMap.coe_mk] at h3
  norm_num [QuotientGroup.eq_one_iff] at h3
  exact negOne_notMem_pathComponentOne (Subgroup.mem_pathComponentOne_iff.2 h3)

end Sign

end TauCeti.Examples.SphereClass

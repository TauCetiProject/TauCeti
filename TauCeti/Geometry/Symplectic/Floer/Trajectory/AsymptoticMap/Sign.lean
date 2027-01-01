/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Cylinder.W1p
public import TauCeti.Geometry.Symplectic.Floer.Trajectory.AsymptoticMap.Orientation
public import TauCeti.LinearAlgebra.Determinant.Surjective
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.Fredholm.DeterminantLine.KernelVector
import TauCeti.Analysis.Sobolev.Strip.Glued.Basic
import TauCeti.LinearAlgebra.Ray

/-!
# The sign of a rigid Floer trajectory

Let `D_u : W^{1,p}(ℝ × S¹) → Lᵖ(ℝ × S¹)` be the linearized Floer operator along a map `u` of the
cylinder with fixed asymptotics, for Floer data that do not depend on `s`. A solution `u` of the
Floer equation can be translated in `s`, so its infinitesimal translation `∂s u` lies in the kernel
of `D_u`. When `D_u` is surjective and `∂s u` spans its kernel, `u` is an isolated point of the
space of trajectories modulo translation, and `∂s u` orients the determinant line of `D_u`
(`TauCeti.SymplecticForm.AsymptoticMap.IsRigid.translationOrientation`). The **sign** of `u`, for a
continuous orientation `o` of the operators along all maps with the same ends, is `1` if `o` agrees
at `u` with the orientation given by `∂s u`, and `-1` if it does not
(`TauCeti.SymplecticForm.AsymptoticMap.floerSign`).

The sign does not change when `u` is translated
(`TauCeti.SymplecticForm.AsymptoticMap.floerSign_comp_add_right`), so it is a function on
trajectories modulo translation. Translation in `s` intertwines `D_u` with the operator of the
translate, so translates of rigid maps are rigid; along the translates of `u` both the orientation
`o` and the one given by `∂s u` are continuous, so they agree for all translates if they agree for
one. The opposite orientation gives the opposite sign
(`TauCeti.SymplecticForm.AsymptoticMap.floerSign_neg`).

## Main definitions

* `TauCeti.SymplecticForm.AsymptoticMap.IsRigid J p u`: `D_u` is surjective on `W^{1,p}` and its
  kernel is spanned by `∂s u ≠ 0`.
* `TauCeti.SymplecticForm.AsymptoticMap.floerSign o v`: the sign of the map `v`.

## References

* A. Floer and H. Hofer, *Coherent orientations for periodic orbit problems in symplectic
  geometry*, Math. Z. 212 (1993), 13–38.
* D. Salamon, *Lectures on Floer homology*, in *Symplectic geometry and topology*, IAS/Park City
  Math. Ser. 7 (1999), Section 3.2, on counting trajectories with signs.
-/

public section

noncomputable section

open Filter Function Set Topology MeasureTheory Module
open scoped ENNReal NNReal Manifold

namespace TauCeti.SymplecticForm.AsymptoticMap

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {ω : SymplecticForm V} {H : ℝ → V → ℝ} {J : ℝ → V → AlmostComplexStructure V} {x₀ x₁ : ℝ → V}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] {u : AsymptoticMap ω H H x₀ x₁}

variable (J p u) in
/-- An asymptotic map `u` is **rigid** (and regular) if the linearized Floer operator `D_u` is
surjective on `W^{1,p}` and its kernel is the line spanned by the infinitesimal translation `∂s u`,
which is not zero. Elements of `W^{1,p}` are read through their continuous representatives, which
exist for `2 < p < ∞`; for `p ≤ 2` no map is rigid, by the convention of
`TauCeti.CylinderSobolev.continuousValue`. -/
structure IsRigid : Prop where
  /-- The linearized operator is surjective. -/
  surjective : Surjective (ω.floerSobolevOperator p
    (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u)
  /-- The kernel of the linearized operator is a line. -/
  finrank_ker : finrank ℝ (ω.floerSobolevOperator p
    (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker = 1
  /-- The infinitesimal translation `∂s u` lies in the kernel. -/
  exists_mem_ker : ∃ ξ ∈ (ω.floerSobolevOperator p
    (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker,
      ∀ z, CylinderSobolev.continuousValue p ξ z = fderiv ℝ u z (1, 0)
  /-- The infinitesimal translation is not zero. -/
  exists_fderiv_ne_zero : ∃ z, fderiv ℝ u z (1, 0) ≠ 0

namespace IsRigid

/-- The infinitesimal translation `∂s u` of a rigid map, as an element of the kernel of the
linearized operator. -/
def infinitesimalTranslation (h : u.IsRigid J p) : (ω.floerSobolevOperator p
    (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker :=
  ⟨h.exists_mem_ker.choose, h.exists_mem_ker.choose_spec.1⟩

/-- The continuous representative of the infinitesimal translation is `∂s u`. -/
@[simp]
theorem continuousValue_infinitesimalTranslation (h : u.IsRigid J p) (z : ℝ × ℝ) :
    CylinderSobolev.continuousValue p (h.infinitesimalTranslation : CylinderSobolev.W1p V p) z =
      fderiv ℝ u z (1, 0) :=
  h.exists_mem_ker.choose_spec.2 z

/-- The infinitesimal translation of a rigid map is not zero. -/
theorem infinitesimalTranslation_ne_zero (h : u.IsRigid J p) : h.infinitesimalTranslation ≠ 0 := by
  obtain ⟨z, hz⟩ := h.exists_fderiv_ne_zero
  intro h0
  rw [← h.continuousValue_infinitesimalTranslation, h0] at hz
  simp at hz

/-- The orientation of the determinant line of `D_u` given by the infinitesimal translation `∂s u`
of a rigid map `u`, which spans the kernel of the surjective operator `D_u`. -/
def translationOrientation (h : u.IsRigid J p) : (ω.floerSobolevOperator p
    (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
      (fun w ↦ H w.2) u).DetLineOrientation :=
  rayOfNeZero ℝ (LinearMap.kerEquivDetLine h.surjective h.finrank_ker h.infinitesimalTranslation)
    ((LinearEquiv.map_ne_zero_iff _).2 h.infinitesimalTranslation_ne_zero)

/-- The orientation given by the infinitesimal translation is the ray of the element of the
determinant line that `LinearMap.kerEquivDetLine` attaches to it. -/
theorem translationOrientation_def (h : u.IsRigid J p) :
    h.translationOrientation =
      rayOfNeZero ℝ
        (LinearMap.kerEquivDetLine h.surjective h.finrank_ker h.infinitesimalTranslation)
        ((LinearEquiv.map_ne_zero_iff _).2 h.infinitesimalTranslation_ne_zero) :=
  (rfl)

end IsRigid

/-- **The linearized Floer operator commutes with translation**: the operator along the translate of
`u`, applied to the translate of `ξ`, is the translate of `D_u ξ`. -/
theorem floerSobolevOperator_translate
    (u : AsymptoticMap ω H H x₀ x₁) (c : ℝ) (ξ : CylinderSobolev.W1p V p) :
    ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) (u.translate c)
        (StripSobolev.translate p (CylinderSobolev.testSection V) c ξ) =
      StripSobolev.translateLp c (ω.floerSobolevOperator p
        (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u
          ξ) := by
  have hM : (fun z ↦ ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u (z + (c, 0))) =
      ω.floerJetCoeff (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) (u.translate c) := by
    funext z
    have h := ω.floerJetCoeff_comp_add_right (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
      (fun _ _ ↦ 0) (fun w ↦ H w.2) u (c, 0) z
    simpa only [Prod.snd_add, add_zero, coe_translate] using h.symm
  rw [floerSobolevOperator_def, floerSobolevOperator_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, StripSobolev.translateLp_jetOperator, hM,
    Submodule.subtypeL_apply, Submodule.subtypeL_apply, StripSobolev.coe_translate]

/-- Translates of rigid maps are rigid. -/
theorem IsRigid.translate (hp : 2 < p) (hpt : p ≠ ∞) (h : u.IsRigid J p) (c : ℝ) :
    (u.translate c).IsRigid J p := by
  have hD := floerSobolevOperator_translate (J := J) (p := p) u c
  obtain ⟨ξ, hξ, hξu⟩ := h.exists_mem_ker
  obtain ⟨z, hz⟩ := h.exists_fderiv_ne_zero
  let e : CylinderSobolev.W1p V p ≃ₗ[ℝ] CylinderSobolev.W1p V p :=
    (StripSobolev.translate p (CylinderSobolev.testSection V) c).toLinearEquiv
  have hker : (ω.floerSobolevOperator p
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2) u).ker =
      (ω.floerSobolevOperator p (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap)
        (fun _ _ ↦ 0) (fun w ↦ H w.2) (u.translate c)).ker.comap (e : _ →ₗ[ℝ] _) := by
    ext η
    rw [Submodule.mem_comap, LinearMap.mem_ker, LinearMap.mem_ker, LinearEquiv.coe_toLinearMap,
      LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearMap.coe_coe,
      ContinuousLinearMap.coe_coe, hD η]
    exact (map_eq_zero_iff _ (StripSobolev.translateLp c).injective).symm
  refine ⟨fun y ↦ ?_, ?_, ⟨StripSobolev.translate p (CylinderSobolev.testSection V) c ξ, ?_,
    fun z ↦ ?_⟩, z - (c, 0), ?_⟩
  · obtain ⟨η, hη⟩ := h.surjective ((StripSobolev.translateLp c).symm y)
    exact ⟨_, (hD η).trans (by rw [hη, LinearIsometryEquiv.apply_symm_apply])⟩
  · rw [← h.finrank_ker, hker, Submodule.comap_equiv_eq_map_symm]
    exact (LinearEquiv.finrank_map_eq e.symm _).symm
  · exact Submodule.mem_comap.1 (hker ▸ hξ)
  · rw [CylinderSobolev.continuousValue_translate hp hpt, hξu, fderiv_translate]
  · rwa [fderiv_translate, sub_add_cancel]

/-- **Agreement with the infinitesimal translation is invariant under translation.** If a
continuous orientation agrees at a rigid map `u` with the orientation given by `∂s u`, then it does
so at every translate of `u`. -/
theorem IsRigid.apply_translate_eq_translationOrientation (hp : 2 < p) (hpt : p ≠ ∞)
    (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (h : u.IsRigid J p) {o : FloerOrientation ω H J x₀ x₁ p}
    (ho : o u = h.translationOrientation) (c : ℝ) :
    o (u.translate c) = (h.translate hp hpt c).translationOrientation := by
  have htr := u.continuous_translate hH hH
  have hT := (continuous_floerSobolevOperator (x₀ := x₀) (x₁ := x₁) p hH hJ).comp htr
  obtain ⟨v, hv, hov⟩ := (o.comp htr).exists_isDetLineCoherentOn
  have hr (c : ℝ) := h.translate hp hpt c
  -- The vectors `∂s u(· + c, ·)` orient the operators along the translates coherently in `c`.
  have hw : IsDetLineCoherentOn (fun c ↦ ω.floerSobolevOperator p
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0) (fun w ↦ H w.2)
        (u.translate c))
      (fun c ↦ LinearMap.kerEquivDetLine (hr c).surjective (hr c).finrank_ker
        (hr c).infinitesimalTranslation)
      univ := by
    refine isDetLineCoherentOn_iff.2 fun c₀ _ ↦ ?_
    obtain ⟨z, hz⟩ := (hr c₀).exists_fderiv_ne_zero
    obtain ⟨g, -, hg⟩ := exists_dual_vector ℝ _ (norm_ne_zero_iff.2 hz)
    have hval (c : ℝ) : CylinderSobolev.pointConstraint p z g
        ((hr c).infinitesimalTranslation : CylinderSobolev.W1p V p) =
          g (fderiv ℝ u (z + (c, 0)) (1, 0)) := by
      rw [CylinderSobolev.pointConstraint_apply, (hr c).continuousValue_infinitesimalTranslation,
        fderiv_translate]
    have h₀ : 0 < g (fderiv ℝ u (z + (c₀, 0)) (1, 0)) := by
      rw [← fderiv_translate, hg]
      simpa using hz
    have hcont : Continuous fun c : ℝ ↦ g (fderiv ℝ u (z + (c, 0)) (1, 0)) :=
      g.continuous.comp ((u.continuous_fderiv_apply _).comp (by fun_prop))
    refine isDetLineCoherentWithinAt_kerEquivDetLine (l := CylinderSobolev.pointConstraint p z g)
      hT.continuousWithinAt (fun c ↦ (hr c).surjective) (fun c ↦ (hr c).finrank_ker) ?_ ?_
    · rwa [hval]
    · simp only [hval]
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_const_lt h₀)
  -- The two coherent families agree at `c = 0`, so they agree everywhere.
  have h0 (u' : AsymptoticMap ω H H x₀ x₁) (h' : u'.IsRigid J p) (hu : u' = u) :
      o u' = h'.translationOrientation := by
    subst hu
    exact ho
  have hov' (c : ℝ) := (o.comp_apply htr c).symm.trans (hov c)
  have h0' := (hov' 0).symm.trans (h0 _ (hr 0) u.translate_zero)
  rw [IsRigid.translationOrientation_def, ray_eq_iff] at h0'
  rw [hov', IsRigid.translationOrientation_def, ray_eq_iff]
  exact hv.sameRay hT.continuousOn isPreconnected_univ hw (mem_univ 0) (mem_univ c) h0'

open Classical in
/-- The **sign** of a map `v` of the cylinder for a continuous orientation `o` of the linearized
Floer operators: `1` if `v` is a rigid asymptotic map at which `o` is the orientation given by
`∂s v`, and `-1` otherwise. It is meant for rigid maps; for other maps it takes the junk value `-1`.
-/
def floerSign (o : FloerOrientation ω H J x₀ x₁ p) (v : ℝ × ℝ → V) : ℤˣ :=
  if ∃ (u : AsymptoticMap ω H H x₀ x₁) (h : u.IsRigid J p), ⇑u = v ∧ o u = h.translationOrientation
    then 1 else -1

/-- The sign of a rigid map compares the orientation with the one given by `∂s u`. -/
theorem floerSign_coe (o : FloerOrientation ω H J x₀ x₁ p) (h : u.IsRigid J p)
    [Decidable (o u = h.translationOrientation)] :
    floerSign o u = if o u = h.translationOrientation then 1 else -1 := by
  classical
  rw [floerSign]
  refine if_congr ⟨?_, fun ho ↦ ⟨u, h, rfl, ho⟩⟩ rfl rfl
  rintro ⟨u', h', hu, ho⟩
  obtain rfl := DFunLike.coe_injective hu
  exact ho

/-- The sign of a rigid map is `1` exactly when the orientation is the one given by `∂s u`. -/
theorem floerSign_eq_one_iff (o : FloerOrientation ω H J x₀ x₁ p) (h : u.IsRigid J p) :
    floerSign o u = 1 ↔ o u = h.translationOrientation := by
  classical
  rw [floerSign_coe o h]
  split_ifs with ho <;> simp [ho]

/-- The opposite orientation gives rigid maps the opposite sign. -/
theorem floerSign_neg (o : FloerOrientation ω H J x₀ x₁ p) (h : u.IsRigid J p) :
    floerSign (-o) u = -floerSign o u := by
  classical
  have hiff : (-o) u = h.translationOrientation ↔ o u ≠ h.translationOrientation := by
    rw [DetLineFamilyOrientation.neg_apply, neg_eq_iff_eq_neg]
    -- Negation of orientations of determinant lines is `Module.Ray`'s negation for the additive
    -- group structure of the tensor product (`LinearMap.instNegRayDetLine`).
    let : AddCommGroup (ω.floerSobolevOperator p
      (fun w y ↦ (J w.2 y).toLinearMap.toContinuousLinearMap) (fun _ _ ↦ 0)
        (fun w ↦ H w.2) u).toLinearMap.detLine := TensorProduct.addCommGroup
    exact Module.Ray.eq_neg_iff_ne (LinearMap.finrank_detLine _)
  rw [floerSign_coe (-o) h, floerSign_coe o h, if_congr hiff rfl rfl, ite_not]
  split_ifs <;> simp

/-- **The sign is invariant under translation**: a map and its translate `v(· + c, ·)` have the same
sign. -/
theorem floerSign_comp_add_right (hp : 2 < p) (hpt : p ≠ ∞) (hH : ContDiff ℝ 2 (uncurry H))
    (hJ : ContDiff ℝ 1 (fun p : ℝ × V ↦ (J p.1 p.2).toLinearMap.toContinuousLinearMap))
    (o : FloerOrientation ω H J x₀ x₁ p) (v : ℝ × ℝ → V) (c : ℝ) :
    floerSign o (fun z ↦ v (z + (c, 0))) = floerSign o v := by
  have key {v : ℝ × ℝ → V} (c : ℝ) (hv : ∃ (u : AsymptoticMap ω H H x₀ x₁) (h : u.IsRigid J p),
      ⇑u = v ∧ o u = h.translationOrientation) :
      ∃ (u : AsymptoticMap ω H H x₀ x₁) (h : u.IsRigid J p),
        ⇑u = (fun z ↦ v (z + (c, 0))) ∧ o u = h.translationOrientation := by
    obtain ⟨u, h, rfl, ho⟩ := hv
    exact ⟨u.translate c, h.translate hp hpt c, u.coe_translate c,
      h.apply_translate_eq_translationOrientation hp hpt hH hJ ho c⟩
  classical
  rw [floerSign, floerSign]
  refine if_congr ⟨fun hv ↦ ?_, key c⟩ rfl rfl
  have hback : (fun z : ℝ × ℝ ↦ v (z + (-c, 0) + (c, 0))) = v :=
    funext fun z ↦ congrArg v (Prod.ext (by simp) (by simp))
  exact hback ▸ key (-c) hv

end TauCeti.SymplecticForm.AsymptoticMap

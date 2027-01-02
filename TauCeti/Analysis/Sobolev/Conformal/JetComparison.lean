/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Sobolev.Conformal
public import TauCeti.Analysis.Sobolev.Conformal.W1p
public import TauCeti.Analysis.Sobolev.JetOperator
import TauCeti.LinearAlgebra.LinearEquiv.Basic
import TauCeti.MeasureTheory.Function.Lp.CastMeasure
import TauCeti.MeasureTheory.Function.LpSeminorm.AbsolutelyContinuous
import TauCeti.MeasureTheory.Function.WeightL2Isometry

/-!
# The conformal jet and the orthonormal jet in `L²`

Let `ρ > 0` be a weight on an open set `U` of the plane. The Sobolev space `W^{1,2}_0(U, V)` of the
conformal metric `ρ (ds² + dt²)` is realized in two ways: as the closure
`TauCeti.ConformalSobolev.H1` of the conformal jets `(√ρ ξ, ∂s ξ, ∂t ξ)` of test sections in `L²` of
Lebesgue measure, and as the case `p = 2` of the closure `TauCeti.ConformalSobolev.W1p` of their
orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)` in `Lᵖ(U, ρ ds dt)`. On `U` the conformal jet
is `√ρ` times the orthonormal jet, so the two have the same `L²` norm. This file records that
comparison for maps that need not be test sections, and shows that multiplication by `√ρ` is an
isometry between the two realizations, which conjugates the first-order operators of a coefficient
field on them.

## Main definitions

* `TauCeti.ConformalSobolev.sqrtWeightL2Equiv`: multiplication by `√ρ`, from `L²(U, ρ ds dt)` onto
  `L²(U)`.
* `TauCeti.ConformalSobolev.W1p.equivH1`: the isometry between the two realizations of
  `W^{1,2}_0(U, V)`.

## Main results

* `TauCeti.ConformalSobolev.eLpNorm_jet_eq_eLpNorm_orthonormalJet`: the `L²(U)` norm of the
  conformal jet is the `L²(U, ρ ds dt)` norm of the orthonormal jet.
* `TauCeti.ConformalSobolev.toLp_jet_mem_H1_of_toLp_orthonormalJet_mem_W1p`: a map whose orthonormal
  jet lies in `W1p` for `p = 2` has its conformal jet in `H1`.
* `TauCeti.ConformalSobolev.eqOn_zero_of_ae_jet_eq_zero`: a continuous map whose conformal jet
  vanishes almost everywhere is zero.
* `TauCeti.ConformalSobolev.map_W1p_two_eq_H1`: multiplication by `√ρ` carries `W1p` for `p = 2`
  onto `H1`.
* `TauCeti.ConformalSobolev.isFredholm_jetOperator_W1p_two_iff_H1`,
  `TauCeti.ConformalSobolev.index_jetOperator_W1p_two_eq_H1`: a first-order operator is Fredholm on
  one realization of `W^{1,2}_0(U, V)` if and only if it is on the other, with the same index.
* `TauCeti.ConformalSobolev.finrank_ker_jetOperator_W1p_two_eq_H1`,
  `TauCeti.ConformalSobolev.finrank_coker_jetOperator_W1p_two_eq_H1`: its kernels on the two
  realizations have the same dimension, and so do its cokernels.
* `TauCeti.ConformalSobolev.surjective_coprod_jetOperator_W1p_two_iff_H1`: with a space of
  parameters added to the domain, it is onto on one realization if and only if it is on the other.

## References

* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., Section 3.1
  and Appendix B, on Sobolev spaces on surfaces with cylindrical ends.
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal

namespace TauCeti.ConformalSobolev

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {U : Set (ℝ × ℝ)} {ρ : ℝ × ℝ → ℝ} {ξ : ℝ × ℝ → V}

/-- Where the weight is positive, the conformal jet `(√ρ ξ, ∂s ξ, ∂t ξ)` is `√ρ` times the
orthonormal jet. -/
theorem jet_eq_sqrt_smul_orthonormalJet {z : ℝ × ℝ} (hz : 0 < ρ z) (ξ : ℝ × ℝ → V) :
    jet ρ ξ z = √(ρ z) • orthonormalJet ρ ξ z := by
  rw [orthonormalJet_eq_inv_sqrt_smul_jet hz, smul_inv_smul₀ (Real.sqrt_pos.2 hz).ne']

/-- **The conformal and the orthonormal jet have the same `L²` norm**, the first for Lebesgue
measure and the second for the area measure `ρ ds dt`. -/
theorem eLpNorm_jet_eq_eLpNorm_orthonormalJet (hρ : IsWeight U ρ)
    (hξ : AEStronglyMeasurable (orthonormalJet ρ ξ) (areaMeasure U ρ)) :
    eLpNorm (jet ρ ξ) 2 (volume.restrict U) =
      eLpNorm (orthonormalJet ρ ξ) 2 (areaMeasure U ρ) :=
  eLpNorm_eq_of_eqOn_sqrt_smul hρ hξ fun z hz ↦ jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz) ξ

/-- If the orthonormal jet of a map lies in `L²(U, ρ ds dt)`, its conformal jet lies in `L²(U)`. -/
theorem memLp_jet_of_memLp_orthonormalJet (hρ : IsWeight U ρ)
    (hξ : MemLp (orthonormalJet ρ ξ) 2 (areaMeasure U ρ)) :
    MemLp (jet ρ ξ) 2 (volume.restrict U) := by
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero,
    eLpNorm_jet_eq_eLpNorm_orthonormalJet hρ hξ.aestronglyMeasurable]
  exact hξ.eLpNorm_lt_top

/-- **Maps in the orthonormal realization of `W^{1,2}_0(U, V)` lie in the conformal one.** If the
class of the orthonormal jet of a map lies in the closure `TauCeti.ConformalSobolev.W1p` of the jets
of test sections in `L²(U, ρ ds dt)`, then the class of its conformal jet lies in the closure
`TauCeti.ConformalSobolev.H1` of the jets of test sections in `L²(U)`. -/
theorem toLp_jet_mem_H1_of_toLp_orthonormalJet_mem_W1p (hρ : IsWeight U ρ)
    (hξ : MemLp (orthonormalJet ρ ξ) 2 (areaMeasure U ρ))
    (h : hξ.toLp (orthonormalJet ρ ξ) ∈ W1p V U ρ 2) :
    (memLp_jet_of_memLp_orthonormalJet hρ hξ).toLp (jet ρ ξ) ∈ H1 V U ρ := by
  rw [← SetLike.mem_coe, coe_W1p 2 hρ, EMetric.mem_closure_iff] at h
  rw [H1_def, ← SetLike.mem_coe, Submodule.topologicalClosure_coe, EMetric.mem_closure_iff]
  intro ε hε
  obtain ⟨_, ⟨η, rfl⟩, hη⟩ := h ε hε
  refine ⟨_, toLp_jet_mem_jetSubmodule hρ η.property, ?_⟩
  have hηm := memLp_orthonormalJet hρ η.property 2
  have hj : jetLp 2 hρ η = hηm.toLp _ := Lp.ext ((coeFn_jetLp 2 hρ η).trans hηm.coeFn_toLp.symm)
  rw [hj, Lp.edist_toLp_toLp] at hη
  -- The distance of the conformal jets is that of the orthonormal jets.
  rwa [Lp.edist_toLp_toLp, eLpNorm_eq_of_eqOn_sqrt_smul hρ
    (hξ.sub hηm).aestronglyMeasurable fun z hz ↦ ?_]
  rw [Pi.sub_apply, Pi.sub_apply, jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz),
    jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz), smul_sub]

/-- A map that is continuous on `U`, and whose conformal jet vanishes almost everywhere on `U`,
vanishes on `U`. -/
theorem eqOn_zero_of_ae_jet_eq_zero (hρ : IsWeight U ρ) (hξ : ContinuousOn ξ U)
    (h : jet ρ ξ =ᵐ[volume.restrict U] 0) : EqOn ξ 0 U := by
  refine eqOn_zero_of_ae_orthonormalJet_eq_zero hρ hξ (areaMeasure_absolutelyContinuous.ae_le ?_)
  filter_upwards [h, ae_restrict_mem hρ.isOpen.measurableSet] with z hz hzU
  rw [orthonormalJet_eq_inv_sqrt_smul_jet (hρ.pos z hzU), hz, Pi.zero_apply, smul_zero]

/-! ### The isometry between the two realizations -/

section Isometry

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Multiplication by `√ρ`** as a linear isometric equivalence from `L²(U, ρ ds dt)` onto `L²(U)`
for Lebesgue measure. -/
def sqrtWeightL2Equiv (hρ : IsWeight U ρ) :
    Lp E 2 (areaMeasure U ρ) ≃ₗᵢ[ℝ] Lp E 2 (volume.restrict U) :=
  (castLpₗᵢ areaMeasure_def).trans (weightL2Isometry ℝ (volume.restrict U) ρ
    ((ae_restrict_mem hρ.isOpen.measurableSet).mono hρ.pos)
    (hρ.continuousOn.aemeasurable hρ.isOpen.measurableSet))

variable {E} in
/-- The isometry `TauCeti.ConformalSobolev.sqrtWeightL2Equiv` is multiplication by `√ρ`. -/
theorem coeFn_sqrtWeightL2Equiv (hρ : IsWeight U ρ) (f : Lp E 2 (areaMeasure U ρ)) :
    sqrtWeightL2Equiv E hρ f =ᵐ[volume.restrict U] fun z ↦ √(ρ z) • f z := by
  filter_upwards [coeFn_weightL2Isometry ℝ (volume.restrict U) ρ _ _
    (castLpₗᵢ (𝕜 := ℝ) areaMeasure_def f)] with z hz
  rw [sqrtWeightL2Equiv, LinearIsometryEquiv.trans_apply, hz, coeFn_castLpₗᵢ]

/-- Multiplication by `√ρ` carries the closure `TauCeti.ConformalSobolev.W1p` of the orthonormal
jets in `L²(U, ρ ds dt)` onto the closure `TauCeti.ConformalSobolev.H1` of the conformal jets in
`L²(U)`. -/
theorem map_W1p_two_eq_H1 (hρ : IsWeight U ρ) :
    (W1p V U ρ 2).map ((sqrtWeightL2Equiv (V × V × V) hρ).toLinearEquiv : _ →ₗ[ℝ] _) =
      H1 V U ρ := by
  set e := sqrtWeightL2Equiv (V × V × V) hρ
  refine SetLike.coe_injective ?_
  rw [Submodule.map_coe, coe_W1p 2 hρ, H1_def, Submodule.topologicalClosure_coe]
  refine (e.toHomeomorph.image_closure _).trans (congrArg _ ?_)
  have h (ξ : testSection V U) : e (jetLp 2 hρ ξ) =ᵐ[volume.restrict U] jet ρ (ξ : ℝ × ℝ → V) := by
    filter_upwards [coeFn_sqrtWeightL2Equiv hρ (jetLp 2 hρ ξ),
      hρ.volume_restrict_absolutelyContinuous.ae_eq (coeFn_jetLp 2 hρ ξ),
      ae_restrict_mem hρ.isOpen.measurableSet] with z h₁ h₂ hz
    rw [h₁, h₂, jet_eq_sqrt_smul_orthonormalJet (hρ.pos z hz)]
  ext f
  constructor
  · rintro ⟨_, ⟨ξ, rfl⟩, rfl⟩
    exact mem_jetSubmodule_iff.2 ⟨ξ, ξ.property, h ξ⟩
  · intro hf
    obtain ⟨ξ, hξ, hfξ⟩ := mem_jetSubmodule_iff.1 hf
    exact ⟨_, ⟨⟨ξ, hξ⟩, rfl⟩, Lp.ext ((h ⟨ξ, hξ⟩).trans hfξ.symm)⟩

variable (V) in
/-- **The two realizations of `W^{1,2}_0(U, V)` are isometric.** Multiplication by `√ρ` carries the
closure `TauCeti.ConformalSobolev.W1p` of the orthonormal jets `(ξ, ρ^(-1/2) ∂s ξ, ρ^(-1/2) ∂t ξ)`
in `L²(U, ρ ds dt)` onto the closure `TauCeti.ConformalSobolev.H1` of the conformal jets
`(√ρ ξ, ∂s ξ, ∂t ξ)` in `L²(U)`. -/
def W1p.equivH1 (hρ : IsWeight U ρ) : W1p V U ρ 2 ≃ₗᵢ[ℝ] H1 V U ρ :=
  ((sqrtWeightL2Equiv (V × V × V) hρ).submoduleMap (W1p V U ρ 2)).trans
    (LinearIsometryEquiv.ofEq _ _ (map_W1p_two_eq_H1 hρ))

/-- The isometry `TauCeti.ConformalSobolev.W1p.equivH1` is multiplication by `√ρ`. -/
theorem W1p.coeFn_equivH1 (hρ : IsWeight U ρ) (x : W1p V U ρ 2) :
    ((W1p.equivH1 V hρ x : H1 V U ρ) : Lp (V × V × V) 2 (volume.restrict U))
      =ᵐ[volume.restrict U] fun z ↦ √(ρ z) • (x : Lp (V × V × V) 2 (areaMeasure U ρ)) z :=
  coeFn_sqrtWeightL2Equiv hρ _

end Isometry

/-! ### Fredholm operators on the two realizations -/

section Fredholm

open ContinuousLinearMap

variable {M : ℝ × ℝ → V × V × V →L[ℝ] V}

/-- Multiplication by `√ρ` conjugates the first-order operator of a coefficient field on the
orthonormal realization of `W^{1,2}_0(U, V)` to that on the conformal one. -/
private theorem sqrtWeightL2Equiv_comp_jetOperator (hρ : IsWeight U ρ) :
    ((sqrtWeightL2Equiv V hρ).toContinuousLinearEquiv : _ →L[ℝ] _).comp
      ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL) =
        ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).comp
          ((W1p.equivH1 V hρ).toContinuousLinearEquiv : W1p V U ρ 2 →L[ℝ] H1 V U ρ) := by
  by_cases hM : MemLp M ∞ (areaMeasure U ρ)
  swap
  · -- Both operators are `0` by convention: the two measures have the same null sets.
    have hM' : ¬ MemLp M ∞ (volume.restrict U) := fun h ↦
      hM (h.mono_ac_top areaMeasure_absolutelyContinuous)
    rw [jetOperator_of_not_memLp hM, jetOperator_of_not_memLp hM', zero_comp, zero_comp,
      comp_zero, zero_comp]
  have hM' : MemLp M ∞ (volume.restrict U) :=
    hM.mono_ac_top hρ.volume_restrict_absolutelyContinuous
  refine ContinuousLinearMap.ext fun x ↦ Lp.ext ?_
  filter_upwards [coeFn_sqrtWeightL2Equiv hρ (jetOperator 2 (areaMeasure U ρ) M
      (x : Lp (V × V × V) 2 (areaMeasure U ρ))),
    hρ.volume_restrict_absolutelyContinuous.ae_eq (coeFn_jetOperator hM
      (x : Lp (V × V × V) 2 (areaMeasure U ρ))),
    coeFn_jetOperator hM'
      ((W1p.equivH1 V hρ x : H1 V U ρ) : Lp (V × V × V) 2 (volume.restrict U)),
    W1p.coeFn_equivH1 hρ x] with z h₁ h₂ h₃ h₄
  refine h₁.trans (Eq.trans ?_ h₃.symm)
  rw [h₂, h₄, map_smul]

/-- **The two realizations of the operator on `W^{1,2}`.** A first-order operator is Fredholm on the
closure `TauCeti.ConformalSobolev.H1` of the conformal jets if and only if it is on the closure
`TauCeti.ConformalSobolev.W1p` of the orthonormal jets. -/
theorem isFredholm_jetOperator_W1p_two_iff_H1 (hρ : IsWeight U ρ) :
    IsFredholm ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL) ↔
      IsFredholm ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL) :=
  isFredholm_iff_of_comp_eq _ _ (sqrtWeightL2Equiv_comp_jetOperator hρ)

/-- A first-order operator has the same index on the closure `TauCeti.ConformalSobolev.W1p` of the
orthonormal jets as on the closure `TauCeti.ConformalSobolev.H1` of the conformal jets. -/
theorem index_jetOperator_W1p_two_eq_H1 (hρ : IsWeight U ρ) :
    ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).index =
      ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).index := by
  have hi := congrArg ContinuousLinearMap.index (sqrtWeightL2Equiv_comp_jetOperator (M := M) hρ)
  rwa [ContinuousLinearMap.index_equiv_comp, ContinuousLinearMap.index_comp_equiv] at hi

/-- The conjugation identity `TauCeti.ConformalSobolev.sqrtWeightL2Equiv_comp_jetOperator` as an
identity of linear maps, the form taken by `LinearMap.kerEquivOfComp` and
`LinearMap.cokerEquivOfComp`. -/
private theorem sqrtWeightL2Equiv_comp_jetOperator_toLinearMap (hρ : IsWeight U ρ) :
    (sqrtWeightL2Equiv V hρ).toContinuousLinearEquiv.toLinearEquiv.toLinearMap ∘ₗ
        ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).toLinearMap =
      ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).toLinearMap ∘ₗ
        (W1p.equivH1 V hρ).toContinuousLinearEquiv.toLinearEquiv.toLinearMap := by
  simpa only [toLinearMap_comp, ContinuousLinearEquiv.toLinearMap_toContinuousLinearMap] using
    congrArg ContinuousLinearMap.toLinearMap (sqrtWeightL2Equiv_comp_jetOperator (M := M) hρ)

/-- The kernels of a first-order operator on the two realizations of `W^{1,2}` have the same
dimension: the isometry `TauCeti.ConformalSobolev.W1p.equivH1` carries one onto the other. -/
theorem finrank_ker_jetOperator_W1p_two_eq_H1 (hρ : IsWeight U ρ) :
    Module.finrank ℝ ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).ker =
      Module.finrank ℝ ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).ker :=
  (LinearMap.kerEquivOfComp _ _ (sqrtWeightL2Equiv_comp_jetOperator_toLinearMap hρ)).finrank_eq

/-- The cokernels of a first-order operator on the two realizations of `W^{1,2}` have the same
dimension: the isometry `TauCeti.ConformalSobolev.sqrtWeightL2Equiv` carries one onto the other. -/
theorem finrank_coker_jetOperator_W1p_two_eq_H1 (hρ : IsWeight U ρ) :
    Module.finrank ℝ (Lp V 2 (areaMeasure U ρ) ⧸
        ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).range) =
      Module.finrank ℝ (Lp V 2 (volume.restrict U) ⧸
        ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).range) :=
  (LinearMap.cokerEquivOfComp _ _ (sqrtWeightL2Equiv_comp_jetOperator_toLinearMap hρ)).finrank_eq

/-- **Extended first-order operators on the two realizations of `W^{1,2}`.** Let `D` be the
first-order operator of a coefficient field, and let `S₁ : P → L²(U, ρ ds dt)` and
`S₂ : P → L²(U)` satisfy `S₂ μ = √ρ S₁ μ`. Then `(ξ, μ) ↦ D ξ + S₁ μ` is onto from the closure
`TauCeti.ConformalSobolev.W1p` of the orthonormal jets and `P` if and only if
`(ξ, μ) ↦ D ξ + S₂ μ` is onto from the closure `TauCeti.ConformalSobolev.H1` of the conformal jets
and `P`. -/
theorem surjective_coprod_jetOperator_W1p_two_iff_H1 {P : Type*} [TopologicalSpace P]
    [AddCommGroup P] [Module ℝ P] (hρ : IsWeight U ρ) {S₁ : P →L[ℝ] Lp V 2 (areaMeasure U ρ)}
    {S₂ : P →L[ℝ] Lp V 2 (volume.restrict U)}
    (hS : ∀ μ, S₂ μ =ᵐ[volume.restrict U] fun z ↦ √(ρ z) • S₁ μ z) :
    Function.Surjective
        (((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).coprod S₁) ↔
      Function.Surjective
        (((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).coprod S₂) := by
  have h : sqrtWeightL2Equiv V hρ ∘
      ((jetOperator 2 (areaMeasure U ρ) M).comp (W1p V U ρ 2).subtypeL).coprod S₁ =
      ((jetOperator 2 (volume.restrict U) M).comp (H1 V U ρ).subtypeL).coprod S₂ ∘
        (W1p.equivH1 V hρ).toEquiv.prodCongr (Equiv.refl P) := by
    funext x
    have h₁ := congr($(sqrtWeightL2Equiv_comp_jetOperator (M := M) hρ) x.1)
    have h₂ : sqrtWeightL2Equiv V hρ (S₁ x.2) = S₂ x.2 :=
      Lp.ext ((coeFn_sqrtWeightL2Equiv hρ _).trans (hS x.2).symm)
    simpa [h₂] using h₁
  rw [← EquivLike.comp_surjective _ (sqrtWeightL2Equiv V hρ), h, EquivLike.surjective_comp]

end Fredholm

end TauCeti.ConformalSobolev

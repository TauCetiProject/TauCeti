/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.Global.Adeles.AdeleTensor.Basic
public import TauCeti.NumberTheory.NumberField.Global.Adeles.SelfDualHaar

import TauCeti.LinearAlgebra.TensorProduct.Basis
import TauCeti.MeasureTheory.Group.FundamentalDomain
import TauCeti.MeasureTheory.Measure.Haar.Unique
import TauCeti.NumberTheory.NumberField.Countable

/-!
# The self-dual measure on an adelic vector space

Let `K` be a number field with adele ring `𝔸` and let `V` be a finite-dimensional `K`-vector space,
with `V_𝔸 = 𝔸 ⊗[K] V` carrying its module topology over `𝔸`. A basis `b` of `V` identifies `V_𝔸`
with `𝔸^ι` coordinatewise (`TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸)`), and so
transports the product of the self-dual measures `adeleSelfDualHaar K` of the coordinates to a Haar
measure on `V_𝔸`. This file shows that the result does not depend on `b`, and calls it the
**self-dual measure** `adeleTensorSelfDualHaar K V` of `V_𝔸`: the same coordinates identify the
transform for `ψ (B_𝔸 (·, ·))` with the self-dual transform of `𝔸` in each coordinate, for every
nondegenerate bilinear form `B` on `V`
(`TauCeti.NumberTheory.NumberField.Global.Adeles.Fourier.AdeleTensor`). The measure is defined
without reference to `B`, and that file proves Fourier inversion for it, for every nondegenerate
`B`, on products of functions of the coordinates.

The independence of `b` comes from the covolume. For a basis `b`, the set
`adeleTensorFundamentalDomain b` of `x ∈ V_𝔸` whose coordinates lie in the fundamental domain
`F × Ô` of `K` in `𝔸` (`adeleFundamentalDomain`) is a fundamental domain of `V`, embedded as
`v ↦ 1 ⊗ v`, in `V_𝔸`. Its mass for the measure transported by `b` is `1 ^ dim V = 1`, by
`adeleSelfDualHaar_adeleFundamentalDomain`. All measurable fundamental domains of `V` have the same
mass for an additive Haar measure, and two additive Haar measures agreeing on one of them are equal,
so the measures transported by all bases coincide. Equivalently, the change of basis matrix
`P ∈ GL_n(K)` preserves the product measure on `𝔸^n` because `|det P|_𝔸 = 1` by the product
formula; the covolume argument avoids computing the determinant.

## Main definitions

* `TauCeti.GlobalNumberFields.adeleTensorPrincipalSubgroup`: `V` as the subgroup `1 ⊗ V` of `V_𝔸`.
* `TauCeti.GlobalNumberFields.adeleTensorFundamentalDomain`: the fundamental domain `(F × Ô)^ι`
  of `V` in `V_𝔸` in the coordinates of a basis.
* `TauCeti.GlobalNumberFields.adeleTensorSelfDualHaar`: the self-dual measure on `V_𝔸`.

## Main results

* `TauCeti.GlobalNumberFields.isAddFundamentalDomain_adeleTensorFundamentalDomain`: it is a
  fundamental domain, for every measure.
* `TauCeti.GlobalNumberFields.adeleTensorSelfDualHaar_adeleTensorFundamentalDomain`,
  `MeasureTheory.IsAddFundamentalDomain.adeleTensorSelfDualHaar_eq_one`: **`V_𝔸 / V` has volume
  one** for the self-dual measure.
* `TauCeti.GlobalNumberFields.eq_adeleTensorSelfDualHaar_iff`: the self-dual measure is the only
  additive Haar measure on `V_𝔸` for which `V_𝔸 / V` has volume one.
* `TauCeti.GlobalNumberFields.map_equivFun_symm_pi_adeleSelfDualHaar`: for every basis of `V`, the
  self-dual measure is the product of the coordinate measures `adeleSelfDualHaar K`
  (`TauCeti.GlobalNumberFields.measurePreserving_equivFunHomeomorph_baseChange`).
* `TauCeti.GlobalNumberFields.map_baseChange_adeleTensorSelfDualHaar`: a `K`-linear isomorphism
  `V ≃ W` carries the self-dual measure of `V_𝔸` to that of `W_𝔸`.

## References

* J. Tate, *Fourier analysis in number fields and Hecke's zeta-functions*, in J. W. S. Cassels and
  A. Fröhlich, eds., *Algebraic Number Theory* (1967), §4.1, Theorem 4.1.4 and its Corollary.
* A. Weil, *Basic Number Theory*, Chapter VII, §2, Proposition 7.
-/

public section

noncomputable section

open Function Module NumberField MeasureTheory Measure
open scoped NumberField.AdeleRing TensorProduct ENNReal

namespace TauCeti.GlobalNumberFields

variable (K : Type*) [Field K] [NumberField K] (V : Type*) [AddCommGroup V] [Module K V]

/-- `V`, embedded in `V_𝔸 = 𝔸 ⊗[K] V` as `v ↦ 1 ⊗ v`, as an additive subgroup. For `V = K` this is
the analogue of `AdeleRing.principalSubgroup`. -/
def adeleTensorPrincipalSubgroup : AddSubgroup (𝔸[K] ⊗[K] V) :=
  (TensorProduct.mk K 𝔸[K] V 1).toAddMonoidHom.range

variable {K V} in
@[simp]
theorem mem_adeleTensorPrincipalSubgroup {x : 𝔸[K] ⊗[K] V} :
    x ∈ adeleTensorPrincipalSubgroup K V ↔ ∃ w : V, (1 : 𝔸[K]) ⊗ₜ[K] w = x :=
  Iff.rfl

instance countable_adeleTensorPrincipalSubgroup [FiniteDimensional K V] :
    Countable (adeleTensorPrincipalSubgroup K V) :=
  have : Countable V := Countable.of_moduleFinite (R := K)
  (Set.countable_range _).to_subtype

variable {K V}

/-- **A fundamental domain of `V` in `V_𝔸`**: the adelic vectors whose coordinates in the basis
`b ⊗ 1` all lie in the fundamental domain `F × Ô` of `K` in `𝔸` (`adeleFundamentalDomain`). -/
def adeleTensorFundamentalDomain {ι : Type*} [Finite ι] (b : Basis ι K V) : Set (𝔸[K] ⊗[K] V) :=
  (b.baseChange 𝔸[K]).equivFun ⁻¹' Set.univ.pi fun _ ↦ adeleFundamentalDomain K

/-- Membership in `adeleTensorFundamentalDomain b`: every coordinate in `b ⊗ 1` lies in
`adeleFundamentalDomain K`. -/
@[simp]
theorem mem_adeleTensorFundamentalDomain {ι : Type*} [Finite ι] {b : Basis ι K V}
    {x : 𝔸[K] ⊗[K] V} :
    x ∈ adeleTensorFundamentalDomain b ↔
      ∀ i, (b.baseChange 𝔸[K]).equivFun x i ∈ adeleFundamentalDomain K := by
  simp [adeleTensorFundamentalDomain]

/-- Every adelic vector has exactly one translate by an element of `V` in
`adeleTensorFundamentalDomain b`. -/
theorem existsUnique_sub_one_tmul_mem_adeleTensorFundamentalDomain {ι : Type*} [Finite ι]
    (b : Basis ι K V) (x : 𝔸[K] ⊗[K] V) :
    ∃! w : V, x - (1 : 𝔸[K]) ⊗ₜ[K] w ∈ adeleTensorFundamentalDomain b := by
  have key (w : V) : x - (1 : 𝔸[K]) ⊗ₜ[K] w ∈ adeleTensorFundamentalDomain b ↔
      (fun i ↦ (b.baseChange 𝔸[K]).equivFun x i - algebraMap K 𝔸[K] (b.equivFun w i)) ∈
        Set.univ.pi fun _ ↦ adeleFundamentalDomain K := by
    simp only [mem_adeleTensorFundamentalDomain, Set.mem_pi, Set.mem_univ, true_implies, map_sub,
      Pi.sub_apply, Basis.baseChange_equivFun_one_tmul]
  obtain ⟨c, hc, hcu⟩ :=
    existsUnique_sub_algebraMap_mem_pi_adeleFundamentalDomain K ((b.baseChange 𝔸[K]).equivFun x)
  refine ⟨b.equivFun.symm c, (key _).2 (by simpa only [LinearEquiv.apply_symm_apply] using hc),
    fun w hw ↦ ?_⟩
  rw [← hcu _ ((key w).1 hw), LinearEquiv.symm_apply_apply]

variable [TopologicalSpace (𝔸[K] ⊗[K] V)] [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] V)]

private theorem coe_equivFunHomeomorph_baseChange {ι : Type*} [Finite ι] (b : Basis ι K V) :
    ⇑(TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])) =
      (b.baseChange 𝔸[K]).equivFun :=
  funext (TauCeti.ModuleTopology.equivFunHomeomorph_apply _)

private theorem coe_equivFunHomeomorph_baseChange_symm {ι : Type*} [Finite ι] (b : Basis ι K V) :
    ⇑(TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])).symm =
      (b.baseChange 𝔸[K]).equivFun.symm :=
  funext (TauCeti.ModuleTopology.equivFunHomeomorph_symm_apply _)

private theorem continuous_baseChange_equivFun {ι : Type*} [Finite ι] (b : Basis ι K V) :
    Continuous (b.baseChange 𝔸[K]).equivFun :=
  coe_equivFunHomeomorph_baseChange b ▸ (TauCeti.ModuleTopology.equivFunHomeomorph _).continuous

private theorem continuous_baseChange_equivFun_symm {ι : Type*} [Finite ι] (b : Basis ι K V) :
    Continuous (b.baseChange 𝔸[K]).equivFun.symm :=
  coe_equivFunHomeomorph_baseChange_symm b ▸
    (TauCeti.ModuleTopology.equivFunHomeomorph _).symm.continuous

variable [MeasurableSpace (𝔸[K] ⊗[K] V)] [BorelSpace (𝔸[K] ⊗[K] V)]

/-- `adeleTensorFundamentalDomain b` is measurable. -/
theorem measurableSet_adeleTensorFundamentalDomain {ι : Type*} [Finite ι] (b : Basis ι K V) :
    MeasurableSet (adeleTensorFundamentalDomain b) :=
  (continuous_baseChange_equivFun b).measurable
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_adeleFundamentalDomain K)

variable (V) in
/-- **`(F × Ô)^ι` is a fundamental domain of `V` in `V_𝔸`**, in the coordinates of any basis of `V`
and for every measure on `V_𝔸`. -/
theorem isAddFundamentalDomain_adeleTensorFundamentalDomain {ι : Type*} [Finite ι]
    (b : Basis ι K V) (μ : Measure (𝔸[K] ⊗[K] V)) :
    IsAddFundamentalDomain (adeleTensorPrincipalSubgroup K V) (adeleTensorFundamentalDomain b)
      μ :=
  .of_existsUnique_sub (TensorProduct.mk K 𝔸[K] V 1) (fun _ ↦ Iff.rfl)
    (measurableSet_adeleTensorFundamentalDomain b).nullMeasurableSet
    (existsUnique_sub_one_tmul_mem_adeleTensorFundamentalDomain b)

/-- The product of the self-dual measures of the coordinates, transported to `V_𝔸` by a basis. -/
private def basisHaar {ι : Type*} [Fintype ι] (b : Basis ι K V) : Measure (𝔸[K] ⊗[K] V) :=
  (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).map (b.baseChange 𝔸[K]).equivFun.symm

private instance isAddHaarMeasure_basisHaar {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    (basisHaar b).IsAddHaarMeasure :=
  AddEquiv.isAddHaarMeasure_map _ (b.baseChange 𝔸[K]).equivFun.symm.toAddEquiv
    (continuous_baseChange_equivFun_symm b) (continuous_baseChange_equivFun b)

private theorem basisHaar_adeleTensorFundamentalDomain {ι : Type*} [Fintype ι]
    (b : Basis ι K V) : basisHaar b (adeleTensorFundamentalDomain b) = 1 := by
  have h : (b.baseChange 𝔸[K]).equivFun.symm ⁻¹' adeleTensorFundamentalDomain b =
      Set.univ.pi fun _ ↦ adeleFundamentalDomain K := by
    ext; simp [Set.mem_pi]
  rw [basisHaar, map_apply (continuous_baseChange_equivFun_symm b).measurable
    (measurableSet_adeleTensorFundamentalDomain b), h, Measure.pi_pi]
  simp

variable [FiniteDimensional K V]

variable (K V) in
/-- **The self-dual measure on `V_𝔸 = 𝔸 ⊗[K] V`**: the product of the self-dual measures
`adeleSelfDualHaar K` in the coordinates of a basis of `V`. It does not depend on the basis
(`map_equivFun_symm_pi_adeleSelfDualHaar`) and is the additive Haar measure for which `V_𝔸 / V`
has volume one (`eq_adeleTensorSelfDualHaar_iff`). -/
def adeleTensorSelfDualHaar : Measure (𝔸[K] ⊗[K] V) :=
  basisHaar (Module.finBasis K V)

instance isAddHaarMeasure_adeleTensorSelfDualHaar :
    (adeleTensorSelfDualHaar K V).IsAddHaarMeasure :=
  isAddHaarMeasure_basisHaar _

/-- **`V_𝔸 / V` has volume one for the self-dual measure**: every null-measurable fundamental
domain of `V` acting on `V_𝔸` by translation has self-dual measure one. -/
theorem _root_.MeasureTheory.IsAddFundamentalDomain.adeleTensorSelfDualHaar_eq_one
    {s : Set (𝔸[K] ⊗[K] V)}
    (hs : IsAddFundamentalDomain (adeleTensorPrincipalSubgroup K V) s
      (adeleTensorSelfDualHaar K V)) :
    adeleTensorSelfDualHaar K V s = 1 :=
  (hs.measure_eq (isAddFundamentalDomain_adeleTensorFundamentalDomain V _ _)).trans
    (basisHaar_adeleTensorFundamentalDomain _)

/-- `V_𝔸 / V` has volume one for the self-dual measure, in the coordinates of any basis. -/
@[simp]
theorem adeleTensorSelfDualHaar_adeleTensorFundamentalDomain {ι : Type*} [Finite ι]
    (b : Basis ι K V) : adeleTensorSelfDualHaar K V (adeleTensorFundamentalDomain b) = 1 :=
  (isAddFundamentalDomain_adeleTensorFundamentalDomain V b _).adeleTensorSelfDualHaar_eq_one

/-- **The self-dual measure is characterized by covolume one**: an additive Haar measure `μ` on
`V_𝔸` is the self-dual measure exactly when the fundamental domain `(F × Ô)^ι` of `V` in the
coordinates of a basis `b` has `μ` mass one. -/
theorem eq_adeleTensorSelfDualHaar_iff {ι : Type*} [Finite ι] (b : Basis ι K V)
    (μ : Measure (𝔸[K] ⊗[K] V)) [μ.IsAddHaarMeasure] :
    μ = adeleTensorSelfDualHaar K V ↔ μ (adeleTensorFundamentalDomain b) = 1 := by
  have h1 := adeleTensorSelfDualHaar_adeleTensorFundamentalDomain b
  refine ⟨fun h ↦ h ▸ h1, fun h ↦ ?_⟩
  exact isAddLeftInvariant_eq_of_apply_eq μ _ (h1 ▸ one_ne_zero) (h1 ▸ ENNReal.one_ne_top)
    (h.trans h1.symm)

/-- **The self-dual measure in coordinates**: for every basis `b` of `V`, the self-dual measure on
`V_𝔸` is the product of the self-dual measures `adeleSelfDualHaar K` in the coordinates of `b`. -/
theorem map_equivFun_symm_pi_adeleSelfDualHaar {ι : Type*} [Fintype ι] (b : Basis ι K V) :
    (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K).map (b.baseChange 𝔸[K]).equivFun.symm =
      adeleTensorSelfDualHaar K V :=
  (eq_adeleTensorSelfDualHaar_iff b (basisHaar b)).2 (basisHaar_adeleTensorFundamentalDomain b)

/-- The coordinate map of the base change of a basis `b` of `V`, as a measurable equivalence
`V_𝔸 ≃ᵐ 𝔸^ι`, carries the self-dual measure of `V_𝔸` to the product of the self-dual measures of
`𝔸`. -/
theorem measurePreserving_equivFunHomeomorph_baseChange {ι : Type*} [Fintype ι]
    (b : Basis ι K V) :
    MeasurePreserving
      (TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])).toMeasurableEquiv
      (adeleTensorSelfDualHaar K V) (Measure.pi fun _ : ι ↦ adeleSelfDualHaar K) := by
  set e := TauCeti.ModuleTopology.equivFunHomeomorph (b.baseChange 𝔸[K])
  refine ⟨e.toMeasurableEquiv.measurable, ?_⟩
  rw [← map_equivFun_symm_pi_adeleSelfDualHaar b, ← coe_equivFunHomeomorph_baseChange_symm,
    Homeomorph.toMeasurableEquiv_coe,
    map_map e.continuous.measurable e.symm.continuous.measurable, e.self_comp_symm, map_id]

/-- **Invariance of the self-dual measure**: a `K`-linear isomorphism `f : V ≃ W` carries the
self-dual measure of `V_𝔸` to that of `W_𝔸`. -/
theorem map_baseChange_adeleTensorSelfDualHaar {W : Type*} [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [TopologicalSpace (𝔸[K] ⊗[K] W)]
    [IsModuleTopology 𝔸[K] (𝔸[K] ⊗[K] W)] [MeasurableSpace (𝔸[K] ⊗[K] W)]
    [BorelSpace (𝔸[K] ⊗[K] W)] (f : V ≃ₗ[K] W) :
    (adeleTensorSelfDualHaar K V).map (f.baseChange K 𝔸[K] V W) =
      adeleTensorSelfDualHaar K W := by
  let b := Module.finBasis K V
  have hf : (f.baseChange K 𝔸[K] V W) ∘ (b.baseChange 𝔸[K]).equivFun.symm =
      ((b.map f).baseChange 𝔸[K]).equivFun.symm := by
    ext c
    rw [Function.comp_apply, LinearEquiv.eq_symm_apply, Basis.baseChange_map_equivFun_baseChange,
      LinearEquiv.apply_symm_apply]
  have hcont : Continuous (f.baseChange K 𝔸[K] V W) :=
    IsModuleTopology.continuous_of_linearMap (f.baseChange K 𝔸[K] V W).toLinearMap
  rw [← map_equivFun_symm_pi_adeleSelfDualHaar b,
    map_map hcont.measurable (continuous_baseChange_equivFun_symm b).measurable, hf,
    map_equivFun_symm_pi_adeleSelfDualHaar]

end TauCeti.GlobalNumberFields

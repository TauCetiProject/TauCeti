/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.DeRham.Basic
public import TauCeti.Geometry.Manifold.DeRham.CompactSupport
public import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.Geometry.Manifold.ContMDiffMap.Basic
import TauCeti.Geometry.Manifold.MFDeriv.Constancy
import TauCeti.Geometry.Manifold.Topology
import TauCeti.Topology.Connected.TotallyDisconnected
import TauCeti.Topology.LocallyConstant.ConnectedComponents

/-!
# De Rham cohomology in degree zero

A `0`-form is a function, and its exterior derivative is the differential of that function.
A differentiable function has zero differential exactly when it is locally constant, so the
closed smooth `0`-forms are the locally constant real functions. Since there are no exact forms
in degree zero, this identifies `H⁰_dR(M)` with `LocallyConstant M ℝ`; on a connected manifold
it is one-dimensional, and in general its dimension is the number of connected components.

On a preconnected noncompact manifold a locally constant function is constant, and a nonzero
constant does not have compact support, so compactly supported cohomology `H⁰_c(M)` vanishes.

Everything holds on `C²` manifolds with boundary or corners, without finite dimensionality,
separation or completeness hypotheses on the model.

## Main declarations

* `TauCeti.mem_closedForms_zero_iff`: a smooth `0`-form is closed exactly when its
  function is locally constant.
* `TauCeti.mextDerivₗ_ofFunction_const`: the differential of a constant function vanishes.
* `TauCeti.SmoothForm.apply_eq_of_mextDerivₗ_eq_zero`: on a preconnected manifold, a smooth
  vector-valued `0`-form with zero exterior derivative is constant.
* `TauCeti.SmoothForm.apply_sub_apply_eq_of_mextDerivₗ_eq`: on a preconnected manifold, two smooth
  vector-valued `0`-forms with the same exterior derivative differ by a constant.
* `TauCeti.closedFormsZeroEquiv`: closed smooth `0`-forms are locally constant functions.
* `TauCeti.exists_mextDerivₗ_eq_and_forall_eq_zero_iff`: `df` has a primitive vanishing on a set
  `s` exactly when `f|_s` extends to a locally constant function on `M`.
* `TauCeti.deRhamCohomologyZeroEquiv`: `H⁰_dR(M) ≃ₗ[ℝ] LocallyConstant M ℝ`.
* `TauCeti.deRhamCohomology.const`: the degree-zero class of a constant real function.
* `TauCeti.deRhamCohomology.exists_eq_const`: on a preconnected manifold, every degree-zero
  class is constant.
* `TauCeti.deRhamCohomology.const_injective`: on a nonempty manifold, distinct constants have
  distinct degree-zero classes.
* `TauCeti.finrank_deRhamCohomology_zero_eq_natCard_connectedComponents`: `H⁰_dR(M)` has
  dimension the number of connected components of `M` (both sides are `0` when there are
  infinitely many).
* `TauCeti.finrank_deRhamCohomology_zero`: `H⁰_dR(M)` has dimension one when `M` is connected.
* `TauCeti.finrank_deRhamCohomology_zero_of_discreteTopology`: on a discrete manifold,
  `finrank ℝ H⁰_dR(M) = Nat.card M`, so `H⁰_dR(M)` has dimension the number of points when `M` is
  finite (both sides are `0` when `M` is infinite).
* `TauCeti.mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const`: a function constant outside
  a compact closed set has compactly supported exact differential.
* `TauCeti.subsingleton_compactlySupportedDeRhamCohomology_zero`: `H⁰_c(M) = 0` when `M` is
  preconnected and noncompact.

## References

* John M. Lee, *Introduction to Smooth Manifolds*, 2nd ed., Chapter 17, cohomology in
  degree zero, and section *Cohomology with Compact Support*.
-/

public section

noncomputable section

open Set Filter Topology
open scoped ContDiff Manifold

namespace TauCeti

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 2 M]

/-- A smooth real `0`-form is closed exactly when its function is locally constant. -/
theorem mem_closedForms_zero_iff (φ : SmoothForm I M ℝ 0) :
    φ ∈ closedForms I M 0 ↔ IsLocallyConstant fun x ↦ φ.val x 0 := by
  have hφ : IsSmoothForm I ∞ (RoughForm.ofFunction I fun x ↦ φ.val x 0) := by
    rw [← RoughForm.eq_ofFunction, isSmoothForm_def]
    exact φ.contMDiff
  have h := mextDeriv_ofFunction_eq_zero_iff
    ((isSmoothForm_ofFunction_iff.mp hφ).mdifferentiable (by simp))
  rwa [← RoughForm.eq_ofFunction, ← mem_closedForms] at h

/-- The exterior derivative of a constant vector-valued function vanishes. -/
@[simp]
theorem mextDerivₗ_ofFunction_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) :
    mextDerivₗ I 0 (SmoothForm.ofFunction (ContMDiffMap.const c : C^∞⟮I, M; 𝓘(ℝ, F), F⟯)) = 0 := by
  refine Subtype.ext (funext fun x ↦ ?_)
  rw [mextDerivₗ_apply, SmoothForm.coe_ofFunction]
  exact mextDeriv_ofFunction_apply_eq_zero_iff.2 mfderiv_const

omit [IsManifold I 2 M] in
/-- The constant `0`-form with value `c` takes the value `c` at every point. Not `@[simp]`: `simp`
already proves it through `TauCeti.SmoothForm.coe_ofFunction`. -/
theorem SmoothForm.ofFunction_const_apply_zero [IsManifold I 1 M] {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F] (c : F) (x : M) :
    (SmoothForm.ofFunction (ContMDiffMap.const c : C^∞⟮I, M; 𝓘(ℝ, F), F⟯)).val x 0 = c :=
  congrFun (SmoothForm.ofFunction_apply_zero _) x

variable {I} in
/-- A smooth vector-valued `0`-form with zero exterior derivative on a preconnected manifold is
constant. -/
theorem SmoothForm.apply_eq_of_mextDerivₗ_eq_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [PreconnectedSpace M] {f : SmoothForm I M F 0} (hf : mextDerivₗ I 0 f = 0)
    (x y : M) : f.val x 0 = f.val y 0 := by
  refine MDifferentiable.apply_eq_of_mfderiv_eq_zero
    (f.contMDiff_apply_zero.mdifferentiable (by simp)) (fun z ↦ ?_) x y
  rw [← mextDeriv_ofFunction_apply_eq_zero_iff, ← RoughForm.eq_ofFunction, ← mextDerivₗ_apply, hf,
    Submodule.coe_zero, Pi.zero_apply]

variable {I} in
/-- Two smooth vector-valued `0`-forms with the same exterior derivative on a preconnected manifold
differ by a constant. -/
theorem SmoothForm.apply_sub_apply_eq_of_mextDerivₗ_eq {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] [PreconnectedSpace M] {f f' : SmoothForm I M F 0}
    (h : mextDerivₗ I 0 f = mextDerivₗ I 0 f') (x y : M) :
    f.val x 0 - f'.val x 0 = f.val y 0 - f'.val y 0 := by
  have h' := apply_eq_of_mextDerivₗ_eq_zero (f := f - f') (by rw [map_sub, h, sub_self]) x y
  simpa only [Submodule.coe_sub, Pi.sub_apply, sub_apply] using h'

variable (M) in
/-- Closed smooth real `0`-forms are exactly the locally constant real functions. -/
def closedFormsZeroEquiv : closedForms I M 0 ≃ₗ[ℝ] LocallyConstant M ℝ where
  toFun φ := ⟨fun x ↦ φ.val.val x 0, (mem_closedForms_zero_iff I φ.val).mp φ.property⟩
  invFun f := ⟨⟨RoughForm.ofFunction I f,
      (isSmoothForm_ofFunction_iff.mpr f.isLocallyConstant.contMDiff).mem_smoothBundleForms⟩,
    (mem_closedForms_zero_iff I _).mpr <| by
      simp only [RoughForm.ofFunction_apply]
      exact f.isLocallyConstant⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv φ := Subtype.ext <| Subtype.ext (RoughForm.eq_ofFunction φ.val.val).symm
  right_inv f := LocallyConstant.ext fun x ↦ RoughForm.ofFunction_apply (I := I) (f := ⇑f) x 0

/-- The locally constant function of a closed `0`-form is its value on the empty tuple. -/
@[simp]
theorem closedFormsZeroEquiv_apply (φ : closedForms I M 0) (x : M) :
    closedFormsZeroEquiv I M φ x = φ.val.val x 0 := by
  rw [closedFormsZeroEquiv]
  rfl

/-- The closed `0`-form of a locally constant function is its `0`-form. -/
@[simp]
theorem coe_closedFormsZeroEquiv_symm_apply (f : LocallyConstant M ℝ) :
    ((closedFormsZeroEquiv I M).symm f).val.val = RoughForm.ofFunction I f := by
  rw [closedFormsZeroEquiv]
  rfl

/-- **Primitives vanishing on a subset.** A smooth function `f` on `M` differs by a locally
constant function from a smooth function vanishing on a set `s ⊆ M`, that is, `df` has a primitive
vanishing on `s`, exactly when `f|_s` is the restriction of a locally constant function `c` on `M`;
then `f - c` is such a primitive. The set `s` need not be open. -/
theorem exists_mextDerivₗ_eq_and_forall_eq_zero_iff (s : Set M) (f : SmoothForm I M ℝ 0) :
    (∃ g : SmoothForm I M ℝ 0, mextDerivₗ I (F := ℝ) 0 g = mextDerivₗ I (F := ℝ) 0 f ∧
        ∀ x ∈ s, g.val x 0 = 0) ↔
      ∃ c : LocallyConstant M ℝ, ∀ x ∈ s, c x = f.val x 0 := by
  constructor
  · rintro ⟨g, hdg, hg⟩
    have hfg : f - g ∈ closedForms I M 0 := by
      rw [mem_closedForms_iff_mextDerivₗ_eq_zero, map_sub, hdg, sub_self]
    refine ⟨closedFormsZeroEquiv I M ⟨f - g, hfg⟩, fun x hx ↦ ?_⟩
    have hgx : g.val x ![] = 0 := (congrArg (g.val x) (Subsingleton.elim _ _)).trans (hg x hx)
    simp [hgx]
  · rintro ⟨c, hc⟩
    set c' := ((closedFormsZeroEquiv I M).symm c).val
    have hdc : mextDerivₗ I (F := ℝ) 0 c' = 0 :=
      (mem_closedForms_iff_mextDerivₗ_eq_zero I _).mp ((closedFormsZeroEquiv I M).symm c).property
    refine ⟨f - c', by rw [map_sub, hdc, sub_zero], fun x hx ↦ ?_⟩
    simp [c', hc x hx]

/-- In degree zero the cycle-class map is injective, since there are no exact `0`-forms. -/
theorem deRhamCohomology.mk_zero_injective :
    Function.Injective (deRhamCohomology.mk I (M := M) 0) := by
  refine (injective_iff_map_eq_zero _).mpr fun φ hφ ↦ ?_
  rw [deRhamCohomology.mk_eq_zero_iff, exactForms_zero, Submodule.mem_bot] at hφ
  exact Subtype.ext hφ

variable (M) in
/-- **Degree-zero de Rham cohomology.** `H⁰_dR(M)` is the space of locally constant real
functions on `M`, for any `C²` manifold with boundary or corners. -/
def deRhamCohomologyZeroEquiv : deRhamCohomology I M 0 ≃ₗ[ℝ] LocallyConstant M ℝ :=
  (LinearEquiv.ofBijective (deRhamCohomology.mk I 0)
    ⟨deRhamCohomology.mk_zero_injective I, deRhamCohomology.mk_surjective I 0⟩).symm ≪≫ₗ
    closedFormsZeroEquiv I M

/-- The class of a closed `0`-form corresponds to its locally constant function. -/
@[simp]
theorem deRhamCohomologyZeroEquiv_mk (φ : closedForms I M 0) (x : M) :
    deRhamCohomologyZeroEquiv I M (deRhamCohomology.mk I 0 φ) x = φ.val.val x 0 := by
  rw [deRhamCohomologyZeroEquiv, LinearEquiv.trans_apply, ← closedFormsZeroEquiv_apply]
  congr 2
  rw [LinearEquiv.symm_apply_eq]
  exact (LinearEquiv.ofBijective_apply _ _).symm

/-- A locally constant function corresponds to the class of its `0`-form. -/
@[simp]
theorem deRhamCohomologyZeroEquiv_symm_apply (f : LocallyConstant M ℝ) :
    (deRhamCohomologyZeroEquiv I M).symm f =
      deRhamCohomology.mk I 0 ((closedFormsZeroEquiv I M).symm f) := by
  rw [deRhamCohomologyZeroEquiv, LinearEquiv.symm_trans_apply, LinearEquiv.symm_symm]
  exact LinearEquiv.ofBijective_apply _ _

namespace deRhamCohomology

variable {I}

variable (I M) in
/-- The degree-zero de Rham class of a constant real function, as a linear map. -/
def const : ℝ →ₗ[ℝ] deRhamCohomology I M 0 :=
  (deRhamCohomologyZeroEquiv I M).symm.toLinearMap.comp (LocallyConstant.constₗ ℝ)

/-- A constant cohomology class is represented by the corresponding constant closed zero-form. -/
theorem const_eq_mk (r : ℝ) :
    const I M r = mk I 0 ((closedFormsZeroEquiv I M).symm (LocallyConstant.const M r)) := by
  have hconst : LocallyConstant.constₗ ℝ r = LocallyConstant.const M r := by
    ext x
    exact LocallyConstant.constₗ_apply_apply ℝ r x
  rw [const, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hconst,
    deRhamCohomologyZeroEquiv_symm_apply]

/-- The degree-zero identification takes a constant class to its constant function. -/
@[simp]
theorem deRhamCohomologyZeroEquiv_const (r : ℝ) :
    deRhamCohomologyZeroEquiv I M (const I M r) = LocallyConstant.const M r := by
  rw [const, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
  ext x
  exact LocallyConstant.constₗ_apply_apply ℝ r x

/-- On a nonempty manifold, distinct real constants have distinct degree-zero classes. -/
theorem const_injective [Nonempty M] : Function.Injective (const I M) := fun a b hab ↦ by
  simpa using DFunLike.congr_fun (congrArg (deRhamCohomologyZeroEquiv I M) hab)
    (Classical.arbitrary M)

/-- On a preconnected manifold, every degree-zero de Rham class is the class of a constant
function. -/
theorem exists_eq_const [PreconnectedSpace M] (c : deRhamCohomology I M 0) :
    ∃ r, c = const I M r := by
  obtain ⟨r, hr⟩ := (deRhamCohomologyZeroEquiv I M c).exists_eq_const
  exact ⟨r, (deRhamCohomologyZeroEquiv I M).injective <| by
    rw [deRhamCohomologyZeroEquiv_const, hr]⟩

end deRhamCohomology

variable (M) in
/-- **Degree-zero de Rham cohomology counts connected components.** The dimension of `H⁰_dR(M)` is
the number of connected components of `M`: the components of a manifold are open, and a locally
constant function is an arbitrary function of the component. When `M` has infinitely many
components both sides are `0` by convention. -/
theorem finrank_deRhamCohomology_zero_eq_natCard_connectedComponents :
    Module.finrank ℝ (deRhamCohomology I M 0) = Nat.card (ConnectedComponents M) := by
  have : LocallyPathConnectedSpace M := I.locallyPathConnectedSpace_of_chartedSpace M
  rw [(deRhamCohomologyZeroEquiv I M).finrank_eq,
    LocallyConstant.finrank_eq_natCard_connectedComponents]

variable (M) in
/-- On a connected manifold, degree-zero de Rham cohomology is one-dimensional. -/
theorem finrank_deRhamCohomology_zero [ConnectedSpace M] :
    Module.finrank ℝ (deRhamCohomology I M 0) = 1 := by
  rw [finrank_deRhamCohomology_zero_eq_natCard_connectedComponents, Nat.card_eq_one_iff_unique]
  exact ⟨inferInstance, inferInstance⟩

variable (M) in
/-- On a discrete manifold, degree-zero de Rham cohomology has dimension the number of points,
since every point is a connected component. For an infinite manifold both sides are `0` by
convention. -/
theorem finrank_deRhamCohomology_zero_of_discreteTopology [DiscreteTopology M] :
    Module.finrank ℝ (deRhamCohomology I M 0) = Nat.card M := by
  rw [finrank_deRhamCohomology_zero_eq_natCard_connectedComponents]
  exact (Nat.card_eq_of_bijective _ ⟨ConnectedComponents.mk_injective,
    ConnectedComponents.surjective_coe⟩).symm

/-- **Cutting off a function constant near infinity.** If a smooth `0`-form `g` equals a constant
`c` outside a compact closed set `K`, then `g - c` is compactly supported with the same
differential, so `dg` is the differential of a compactly supported function. -/
theorem mextDerivₗ_mem_exactCompactlySupportedForms_of_eq_const {g : SmoothForm I M ℝ 0}
    {K : Set M} (hK : IsCompact K) (hK' : IsClosed K) {c : ℝ} (hg : ∀ x ∉ K, g.val x 0 = c) :
    mextDerivₗ I 0 g ∈ exactCompactlySupportedForms I M 1 := by
  let κ := (closedFormsZeroEquiv I M).symm (LocallyConstant.const M c)
  rw [exactCompactlySupportedForms_succ]
  refine Submodule.mem_map.mpr ⟨g - κ.val, ?_, ?_⟩
  · rw [mem_compactlySupportedForms]
    refine hK.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun x hx ↦ ?_) hK')
    by_contra hxK
    refine RoughForm.mem_support_iff.mp hx (ContinuousAlternatingMap.ext fun v ↦ ?_)
    have hκ : (g - κ.val).val x 0 = g.val x 0 - c := by simp [κ]
    rw [Subsingleton.elim v 0, hκ, hg x hxK, sub_self, FunLike.coe_zero,
      Pi.zero_apply]
  · rw [map_sub, (mem_closedForms_iff_mextDerivₗ_eq_zero I κ.val).mp κ.property, sub_zero]

/-- On a preconnected noncompact manifold, the only compactly supported closed `0`-form is zero:
its function is locally constant, hence constant, and a nonzero constant function on a noncompact
space does not have compact support. -/
theorem eq_zero_of_mem_compactlySupportedClosedForms_zero [PreconnectedSpace M]
    [NoncompactSpace M] {φ : SmoothForm I M ℝ 0}
    (hφ : φ ∈ compactlySupportedClosedForms I M 0) : φ = 0 := by
  rw [mem_compactlySupportedClosedForms, mem_compactlySupportedForms] at hφ
  obtain ⟨c, hc⟩ := ((mem_closedForms_zero_iff I φ).mp hφ.2).exists_eq_const
  have hφc (x : M) : φ.val x 0 = c := congrFun hc x
  obtain rfl | h0 := eq_or_ne c 0
  · refine Subtype.ext (funext fun x ↦ ?_)
    ext v
    rw [Subsingleton.elim v 0, hφc]
    simp
  · refine absurd (hφ.1.of_isClosed_subset isClosed_univ fun x _ ↦ ?_) (noncompact_univ M)
    refine subset_tsupport _ (RoughForm.mem_support_iff.mpr fun h ↦ h0 ?_)
    rw [← hφc x, h, FunLike.coe_zero, Pi.zero_apply]

variable (M) in
/-- **Compactly supported cohomology in degree zero.** On a preconnected noncompact manifold,
`H⁰_c(M)` vanishes. -/
theorem subsingleton_compactlySupportedDeRhamCohomology_zero [PreconnectedSpace M]
    [NoncompactSpace M] : Subsingleton (compactlySupportedDeRhamCohomology I M 0) := by
  refine subsingleton_of_forall_eq 0 fun c ↦ ?_
  obtain ⟨φ, rfl⟩ := compactlySupportedDeRhamCohomology.mk_surjective I 0 c
  -- The closed-form representative vanishes because its underlying form does.
  have hφ : φ = 0 := Subtype.ext (eq_zero_of_mem_compactlySupportedClosedForms_zero I φ.property)
  rw [hφ, map_zero]

end TauCeti

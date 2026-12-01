/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.CStarAlgebra.Cone.Basic
public import TauCeti.Analysis.CStarAlgebra.Homotopy.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Covering.FundamentalGroupCircle
import Mathlib.Topology.Order.ProjIcc

/-!
# Contractibility of cones and non-contractibility of the suspension of `ℂ`

The cone `CStarCone A = C₀((0, 1], A)` of a C⋆-algebra is contractible through
`φ_t(f)(s) = f(s - t)` for `s > t` and `0` otherwise, so the inclusion of the suspension
`CStarSuspension A` into the cone is null-homotopic. The suspension `CStarSuspension ℂ` itself,
and hence `C₀(ℝ, ℂ)`, is not contractible: a null-homotopy would transport the winding-number-`1`
loop `s ↦ exp(2πis)` to a null-homotopy in the circle (Blackadar, *Operator Algebras*,
II.5.5.11).

## Main declarations

* `TauCeti.CStarCone.contractionHomotopy` and `TauCeti.CStarCone.isContractibleCStarAlgebra`: the
  explicit contraction of `CStarCone A`.
* `TauCeti.CStarSuspension.toConeContractionHomotopy` and
  `TauCeti.CStarSuspension.toCone_homotopic_zero`: the suspension is subcontractible inside the
  cone.
* `TauCeti.CStarSuspension.not_isContractibleCStarAlgebra_complex` and
  `TauCeti.not_isContractibleCStarAlgebra_zeroAtInfty_real`: `CStarSuspension ℂ` and `C₀(ℝ, ℂ)`
  are not contractible.

## References

* Bruce Blackadar, *Operator Algebras: Theory of C*-Algebras and von Neumann Algebras*,
  II.5.5.11.
-/

public section

open Set Topology unitInterval
open scoped CStarAlgebra ZeroAtInfty

namespace TauCeti

namespace CStarCone

open NonUnitalStarAlgHom

section Contraction

/-- Truncated shift `(t, s) ↦ max (s - t) 0` on `unitInterval × unitInterval`. -/
private noncomputable def truncatedShift : C(I × I, I) where
  toFun p := Set.projIcc (0 : ℝ) 1 zero_le_one ((p.2 : ℝ) - (p.1 : ℝ))
  continuous_toFun := continuous_projIcc.comp
    ((continuous_subtypeVal.comp continuous_snd).sub (continuous_subtypeVal.comp continuous_fst))

/-- The real value of `truncatedShift p` is `max (p.2 - p.1) 0`. -/
@[simp] private theorem coe_truncatedShift (p : I × I) :
    (truncatedShift p : ℝ) = max ((p.2 : ℝ) - (p.1 : ℝ)) 0 := by
  simp [truncatedShift, Set.coe_projIcc,
    min_eq_right ((sub_le_self _ p.1.property.1).trans p.2.property.2), max_comm]

@[simp] private theorem truncatedShift_zero_right (t : I) : truncatedShift (t, 0) = 0 := by
  ext; simp [t.property.1]

@[simp] private theorem truncatedShift_zero_left (s : I) : truncatedShift (0, s) = s := by
  simp [truncatedShift]

@[simp] private theorem truncatedShift_one_left (s : I) : truncatedShift (1, s) = 0 := by
  ext; simp [s.property.2]

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- Continuous family `t ↦ φ_t(f)` in `CStarCone A` induced by precomposing
`toUnitIntervalMap f` with `truncatedShift`. -/
private noncomputable def contractionMap (f : CStarCone A) : C(I, CStarCone A) where
  toFun t := ofUnitIntervalMap
    (((toUnitIntervalMap f).comp truncatedShift).curry t) (by
      rw [ContinuousMap.curry_apply, ContinuousMap.comp_apply, truncatedShift_zero_right,
        toUnitIntervalMap_apply_zero])
  continuous_toFun := by
    exact continuous_ofUnitIntervalMap
      ((toUnitIntervalMap f).comp truncatedShift).curry.continuous _

@[simp] private theorem contractionMap_apply (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1) :
    contractionMap f t s =
      toUnitIntervalMap f (truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s)) := by
  simp [contractionMap]

/-- Explicit contraction homotopy on `CStarCone A` given by `φ_t(f)(s) = f(s - t)` for `s > t` and
`0` for `s ≤ t` (Blackadar, II.5.5.11). -/
noncomputable def contractionHomotopy :
    NonUnitalStarAlgHom.Homotopy (.id ℂ (CStarCone A)) (0 : CStarCone A →⋆ₙₐ[ℂ] CStarCone A) where
  toHom :=
    { toFun := contractionMap
      map_smul' c f := by ext t s; simp [map_smul]
      map_zero' := by ext t s; simp
      map_add' f g := by ext t s; simp [map_add]
      map_mul' f g := by ext t s; simp [map_mul]
      map_star' f := by ext t s; simp [map_star] }
  toHom_apply_zero f := by ext s; simp
  toHom_apply_one f := by ext s; simp

private theorem contractionHomotopy_toHom_apply (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1) :
    (contractionHomotopy (A := A)).toHom f t s =
      toUnitIntervalMap f (truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s)) :=
  contractionMap_apply f t s

@[simp]
theorem contractionHomotopy_toHom_apply_of_lt (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1)
    (hst : (t : ℝ) < (s : ℝ)) :
    (contractionHomotopy (A := A)).toHom f t s =
      f ⟨(s : ℝ) - (t : ℝ), sub_pos.mpr hst, (sub_le_self _ t.property.1).trans s.property.2⟩ := by
  have hshift : truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s) =
      Set.inclusion Ioc_subset_Icc_self ⟨(s : ℝ) - (t : ℝ), sub_pos.mpr hst,
        (sub_le_self _ t.property.1).trans s.property.2⟩ := by
    ext; simp [max_eq_left (sub_pos.mpr hst).le]
  rw [contractionHomotopy_toHom_apply, hshift, toUnitIntervalMap_apply_inclusion]

@[simp]
theorem contractionHomotopy_toHom_apply_of_le (f : CStarCone A) (t : I) (s : Ioc (0 : ℝ) 1)
    (hst : (s : ℝ) ≤ (t : ℝ)) : (contractionHomotopy (A := A)).toHom f t s = 0 := by
  have hshift : truncatedShift (t, Set.inclusion Ioc_subset_Icc_self s) = 0 := by
    ext; simp [max_eq_right (sub_nonpos.mpr hst)]
  rw [contractionHomotopy_toHom_apply, hshift, toUnitIntervalMap_apply_zero]

/-- Every cone C⋆-algebra `CStarCone A` is contractible. -/
theorem isContractibleCStarAlgebra (A : Type*) [NonUnitalCStarAlgebra A] :
    IsContractibleCStarAlgebra (CStarCone A) := ⟨contractionHomotopy⟩

end Contraction

end CStarCone

namespace CStarSuspension

section Homotopic

variable {A : Type*} [NonUnitalCStarAlgebra A]

/-- The inclusion `CStarSuspension A →⋆ₙₐ[ℂ] CStarCone A` is null-homotopic (the suspension is
subcontractible inside the cone). -/
noncomputable def toConeContractionHomotopy :
    NonUnitalStarAlgHom.Homotopy (toCone (A := A)) 0 where
  toHom := (CStarCone.contractionHomotopy (A := A)).toHom.comp toCone
  toHom_apply_zero _ := by simp
  toHom_apply_one _ := by simp

/-- Evaluating `toConeContractionHomotopy` at time `t` equals `CStarCone.contractionHomotopy.eval t`
restricted along `toCone`. -/
@[simp] theorem eval_toConeContractionHomotopy (t : I) :
    (toConeContractionHomotopy (A := A)).eval t =
      ((CStarCone.contractionHomotopy (A := A)).eval t).comp toCone := by
  ext f; simp [toConeContractionHomotopy]

/-- The canonical inclusion `toCone : CStarSuspension A →⋆ₙₐ[ℂ] CStarCone A` is homotopic to zero
(even though `CStarSuspension A` itself need not be contractible). -/
theorem toCone_homotopic_zero : NonUnitalStarAlgHom.Homotopic (toCone (A := A)) 0 :=
  ⟨toConeContractionHomotopy⟩

end Homotopic

section NonContractibleComplex

/-- The winding-number-`1` loop on `unitInterval` shifted by `-1`, vanishing at `0` and `1`. -/
private noncomputable def windingQuasiUnitaryMap : C(I, ℂ) where
  toFun s := ((AddCircle.homeomorphCircle one_ne_zero
    (AddCircle.zsmulLoop (1 : ℝ) 0 1 s) : Circle) : ℂ) - 1
  continuous_toFun := by fun_prop

private theorem windingQuasiUnitaryMap_zero : windingQuasiUnitaryMap 0 = 0 := by
  simp [windingQuasiUnitaryMap, AddCircle.homeomorphCircle_apply]

private theorem windingQuasiUnitaryMap_one : windingQuasiUnitaryMap 1 = 0 := by
  simp [windingQuasiUnitaryMap, AddCircle.homeomorphCircle_apply]

/-- The winding-number-`1` quasi-unitary generator in `CStarSuspension ℂ`. -/
private noncomputable def windingQuasiUnitary : CStarSuspension ℂ :=
  ofUnitIntervalMap windingQuasiUnitaryMap windingQuasiUnitaryMap_zero
    windingQuasiUnitaryMap_one

private theorem toUnitIntervalMap_windingQuasiUnitary :
    toUnitIntervalMap windingQuasiUnitary = windingQuasiUnitaryMap :=
  toUnitIntervalMap_ofUnitIntervalMap _ _ _

private theorem windingQuasiUnitary_relation :
    star windingQuasiUnitary + windingQuasiUnitary +
      star windingQuasiUnitary * windingQuasiUnitary = 0 := by
  apply toUnitIntervalMap_injective
  ext s
  set u : Circle := AddCircle.homeomorphCircle one_ne_zero (AddCircle.zsmulLoop (1 : ℝ) 0 1 s)
  have hu : star (u : ℂ) * (u : ℂ) = 1 := by simp [mul_comm, Complex.mul_conj]
  simp only [map_add, map_mul, map_star, map_zero, toUnitIntervalMap_windingQuasiUnitary,
    ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.star_apply,
    ContinuousMap.zero_apply, windingQuasiUnitaryMap, ContinuousMap.coe_mk]
  rw [star_sub, star_one]; linear_combination hu

section NullHomotopy

variable (H : NonUnitalStarAlgHom.Homotopy (.id ℂ (CStarSuspension ℂ))
  (0 : CStarSuspension ℂ →⋆ₙₐ[ℂ] CStarSuspension ℂ))

/-- Complex-valued continuous square `(t, s) ↦ toUnitIntervalMap (H_t(windingQuasiUnitary)) s`
induced by a null-homotopy `H` of `CStarSuspension ℂ`. -/
private noncomputable def windingComplexSquare : C(I × I, ℂ) :=
  ((ContinuousMap.compNonUnitalStarAlgHom I (toUnitIntervalMap (A := ℂ))
      (map_continuous (toUnitIntervalMap (A := ℂ))))
    (H.toHom windingQuasiUnitary)).uncurry

private theorem windingComplexSquare_apply (p : I × I) :
    windingComplexSquare H p = toUnitIntervalMap (H.toHom windingQuasiUnitary p.1) p.2 := by
  simp [windingComplexSquare, Function.uncurry]

private theorem windingComplexSquare_relation (p : I × I) :
    star (windingComplexSquare H p) + windingComplexSquare H p +
      star (windingComplexSquare H p) * windingComplexSquare H p = 0 := by
  have hrel := congrArg (fun x => toUnitIntervalMap (H.eval p.1 x) p.2) windingQuasiUnitary_relation
  simpa only [map_add, map_mul, map_star, map_zero, ContinuousMap.add_apply,
    ContinuousMap.mul_apply, ContinuousMap.star_apply, ContinuousMap.zero_apply,
    NonUnitalStarAlgHom.Homotopy.eval_apply, ← windingComplexSquare_apply] using hrel

/-- Circle-valued continuous square `(t, s) ↦ toUnitIntervalMap (H_t(windingQuasiUnitary)) s + 1`
induced by a null-homotopy `H` of `CStarSuspension ℂ`. -/
private noncomputable def windingCircleSquare : C(I × I, Circle) :=
  ⟨fun p => ⟨windingComplexSquare H p + 1, by
    have hmul : star (windingComplexSquare H p + 1) * (windingComplexSquare H p + 1) = 1 := by
      rw [star_add, star_one]; linear_combination windingComplexSquare_relation H p
    have hnorm_sq : ‖windingComplexSquare H p + 1‖ * ‖windingComplexSquare H p + 1‖ = 1 := by
      simpa only [CStarRing.norm_star_mul_self, norm_one] using congrArg norm hmul
    exact mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (windingComplexSquare H p + 1)])⟩,
    Continuous.subtype_mk ((windingComplexSquare H).continuous.add continuous_const) _⟩

private theorem coe_windingCircleSquare (t s : I) :
    (windingCircleSquare H (t, s) : ℂ) = toUnitIntervalMap (H.toHom windingQuasiUnitary t) s + 1 :=
  congrArg (· + 1) (windingComplexSquare_apply H (t, s))

/-- Transport a null-homotopy of `.id ℂ (CStarSuspension ℂ)` along `windingQuasiUnitary` to a
path homotopy from the winding-number-`1` loop on `AddCircle 1` to the constant loop. -/
private noncomputable def windingNullHomotopy :
    Path.Homotopy (AddCircle.zsmulLoop (1 : ℝ) 0 1)
      (Path.refl ((0 : ℝ) : AddCircle (1 : ℝ))) := by
  let eCircle := AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero
  let U := windingCircleSquare H
  let W : C(I × I, AddCircle (1 : ℝ)) :=
    (ContinuousMap.mk eCircle.symm eCircle.continuous_symm).comp U
  have he1 : eCircle.symm 1 = (0 : AddCircle (1 : ℝ)) :=
    eCircle.symm_apply_eq.mpr (by simp [eCircle, AddCircle.homeomorphCircle_apply])
  exact
    { toContinuousMap := W
      map_zero_left s := by
        have hU0 : U (0, s) = eCircle (AddCircle.zsmulLoop (1 : ℝ) 0 1 s) := by
          apply Circle.ext; rw [coe_windingCircleSquare]
          simp [toUnitIntervalMap_windingQuasiUnitary, windingQuasiUnitaryMap, eCircle]
        simp [W, hU0]
      map_one_left s := by
        have hU1 : U (1, s) = 1 := by apply Circle.ext; rw [coe_windingCircleSquare]; simp
        simp [W, hU1, he1]
      prop' t s hs := by
        have hUs : U (t, s) = 1 := by
          apply Circle.ext; rw [coe_windingCircleSquare]
          rcases hs with rfl | rfl <;>
            simp [toUnitIntervalMap_apply_zero, toUnitIntervalMap_apply_one]
        rcases hs with rfl | rfl <;> simp [W, hUs, he1] }

end NullHomotopy

/-- `CStarSuspension ℂ = C₀((0, 1), ℂ)` is not contractible (Blackadar, II.5.5.11): any homotopy
from `.id` to `0` transports the quasi-unitary loop `s ↦ exp(2πis) - 1` to a null-homotopy of the
winding-number-`1` loop in `AddCircle 1`. -/
theorem not_isContractibleCStarAlgebra_complex :
    ¬IsContractibleCStarAlgebra (CStarSuspension ℂ) := by
  rintro ⟨H⟩
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  have hfg : (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (1 : ℝ) 0 1)) :
        FundamentalGroup (AddCircle (1 : ℝ)) (0 : ℝ)) = 1 :=
    (congrArg FundamentalGroup.fromPath (Quotient.sound ⟨windingNullHomotopy H⟩)).trans
      FundamentalGroup.one_def.symm
  have hw := congrArg (AddCircle.windingNumber (p := (1 : ℝ)) (x := (0 : ℝ))) hfg
  -- The loop of winding number `0` is the constant loop, which represents `1`.
  have h0 : (FundamentalGroup.fromPath
      (Path.Homotopic.Quotient.mk (AddCircle.zsmulLoop (1 : ℝ) 0 0)) :
        FundamentalGroup (AddCircle (1 : ℝ)) (0 : ℝ)) = 1 := by
    have hrefl : AddCircle.zsmulLoop (1 : ℝ) 0 0 = Path.refl _ := by
      ext t; rw [AddCircle.zsmulLoop_apply]; simp
    rw [hrefl, Path.Homotopic.Quotient.mk_refl, FundamentalGroup.one_def]
  rw [AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 1, ← h0,
    AddCircle.windingNumber_zsmulLoop (p := (1 : ℝ)) 0 0] at hw
  exact one_ne_zero hw

end NonContractibleComplex

end CStarSuspension

/-- `C₀(ℝ, ℂ)` is not contractible. -/
theorem not_isContractibleCStarAlgebra_zeroAtInfty_real : ¬IsContractibleCStarAlgebra C₀(ℝ, ℂ) :=
  fun h =>
    CStarSuspension.not_isContractibleCStarAlgebra_complex
      ((IsContractibleCStarAlgebra.iff_of_starAlgEquiv (CStarSuspension.equivReal ℂ ℂ)).mpr h)

end TauCeti

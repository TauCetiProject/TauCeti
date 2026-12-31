/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Operators
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Restrict

/-!
# Vector-valued partially periodic Sobolev functions as fields

An element of `sobolevSpaceVec Λ k N` is a tuple of `N` elements of `Hᵏ_Λ`. This file reads it as a
map from the covering space to `ℝᴺ` (`toField`), so that matrices can act on its values, and gives
the inclusion and the weak partial derivatives of such tuples.

## Main definitions

* `TauCeti.PartiallyPeriodicSobolev.toField`: the values of an element of `sobolevSpaceVec`.
* `TauCeti.PartiallyPeriodicSobolev.inclusionVec`, `TauCeti.PartiallyPeriodicSobolev.weakDerivVec`:
  the inclusions and the weak partial derivatives, coordinate by coordinate.

## Main results

* `TauCeti.PartiallyPeriodicSobolev.inner_eq_setIntegral_dotProduct`: the inner product of
  `L²_Λ(ℝᴺ)` is `∫_F v ⬝ᵥ w` for every fundamental domain `F`.
-/

public section

open MeasureTheory
open scoped InnerProductSpace

namespace TauCeti.PartiallyPeriodicSobolev

variable {n N k l : ℕ} {Λ : AddSubgroup (EuclideanSpace ℝ (Fin n))} [DiscreteTopology Λ]
  {F : Set (EuclideanSpace ℝ (Fin n))}

/-- The values of an element of `Hᵏ_Λ(ℝᴺ)`, as a map to `ℝᴺ` on the covering space. Only its almost
everywhere class is meaningful. -/
noncomputable def toField (w : sobolevSpaceVec Λ k N) (x : EuclideanSpace ℝ (Fin n)) : Fin N → ℝ :=
  fun j ↦ (w j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) x

/-- The components of the values are the values of the components. -/
@[simp]
theorem toField_apply (w : sobolevSpaceVec Λ k N) (x : EuclideanSpace ℝ (Fin n)) (j : Fin N) :
    toField w x j = (w j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) x :=
  (rfl)

/-- Elements of `Hᵏ_Λ(ℝᴺ)` whose values agree almost everywhere are equal. -/
theorem toField_ae_eq_iff {v w : sobolevSpaceVec Λ k N} :
    toField v =ᵐ[volume] toField w ↔ v = w := by
  refine ⟨fun h ↦ PiLp.ext fun j ↦ sobolevSpace.ext ?_, fun h ↦ by rw [h]⟩
  filter_upwards [h] with x hx
  simpa only [toField_apply] using congrFun hx j

/-- The values of a sum. -/
theorem toField_add_ae_eq (v w : sobolevSpaceVec Λ k N) :
    toField (v + w) =ᵐ[volume] fun x ↦ toField v x + toField w x := by
  filter_upwards [ae_all_iff.2 fun j ↦ AEEqFun.coeFn_add (v j).val (w j).val] with x hx
  ext j
  rw [toField_apply, PiLp.add_apply, Submodule.coe_add, hx, Pi.add_apply, Pi.add_apply,
    toField_apply, toField_apply]

/-- The values of a scalar multiple. -/
theorem toField_smul_ae_eq (c : ℝ) (w : sobolevSpaceVec Λ k N) :
    toField (c • w) =ᵐ[volume] fun x ↦ c • toField w x := by
  filter_upwards [ae_all_iff.2 fun j ↦ AEEqFun.coeFn_smul c (w j).val] with x hx
  ext j
  rw [toField_apply, PiLp.smul_apply, Submodule.coe_smul, hx, Pi.smul_apply, Pi.smul_apply,
    toField_apply]

/-- The values of the zero element. -/
theorem toField_zero_ae_eq :
    toField (0 : sobolevSpaceVec Λ k N) =ᵐ[volume] fun _ ↦ 0 := by
  filter_upwards [toField_smul_ae_eq 0 (0 : sobolevSpaceVec Λ k N)] with x hx
  simpa only [zero_smul] using hx

/-- The values of the negative of an element. -/
theorem toField_neg_ae_eq (w : sobolevSpaceVec Λ k N) :
    toField (-w) =ᵐ[volume] fun x ↦ -toField w x := by
  simpa only [neg_one_smul] using toField_smul_ae_eq (-1) w

/-- The values of a difference. -/
theorem toField_sub_ae_eq (v w : sobolevSpaceVec Λ k N) :
    toField (v - w) =ᵐ[volume] fun x ↦ toField v x - toField w x := by
  filter_upwards [toField_add_ae_eq v (-w), toField_neg_ae_eq w] with x h₁ h₂
  rw [sub_eq_add_neg, h₁, h₂, sub_eq_add_neg]

/-- The values of a finite sum. -/
theorem toField_finsetSum_ae_eq {ι : Type*} (s : Finset ι) (w : ι → sobolevSpaceVec Λ k N) :
    toField (∑ i ∈ s, w i) =ᵐ[volume] fun x ↦ ∑ i ∈ s, toField (w i) x := by
  filter_upwards [ae_all_iff.2 fun j ↦ AEEqFun.coeFn_fun_finsetSum s fun i ↦ (w i j).val] with x hx
  ext j
  rw [toField_apply, WithLp.ofLp_sum, Finset.sum_apply, AddSubmonoidClass.coe_finsetSum, hx,
    Finset.sum_apply]
  simp only [toField_apply]

/-- The field given by a mixed Sobolev field `u` is `u`. -/
theorem MemSobolev.toField_toSobolevSpaceVec_ae_eq (hF : IsAddFundamentalDomain Λ F volume)
    {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hu : MemSobolev Λ (sobolevNormSqVec F k) u) :
    toField (hu.toSobolevSpaceVec hF : sobolevSpaceVec Λ k N) =ᵐ[volume] u := by
  filter_upwards [ae_all_iff.2 fun j ↦ hu.coeFn_toSobolevSpaceVec hF j] with x hx
  ext j
  rw [toField_apply, hx]

variable (N) in
/-- The inclusion `Hᵏ_Λ(ℝᴺ) → Hˡ_Λ(ℝᴺ)` for `l ≤ k`. -/
noncomputable def inclusionVec (h : l ≤ k) :
    sobolevSpaceVec Λ k N →L[ℝ] sobolevSpaceVec Λ l N :=
  PiLp.piMap 2 fun _ ↦ inclusion h

variable (N) in
/-- The weak partial derivative `∂ᵢ : Hᵏ⁺¹_Λ(ℝᴺ) → Hᵏ_Λ(ℝᴺ)`. -/
noncomputable def weakDerivVec (i : Fin n) :
    sobolevSpaceVec Λ (k + 1) N →L[ℝ] sobolevSpaceVec Λ k N :=
  PiLp.piMap 2 fun _ ↦ weakDeriv i

/-- The components of the inclusion are the inclusions of the components. -/
@[simp]
theorem inclusionVec_apply (h : l ≤ k) (w : sobolevSpaceVec Λ k N) (j : Fin N) :
    inclusionVec N h w j = inclusion h (w j) := by
  rw [inclusionVec, PiLp.piMap_apply]

/-- The components of the weak partial derivative are the weak partial derivatives of the
components. -/
@[simp]
theorem weakDerivVec_apply (i : Fin n) (w : sobolevSpaceVec Λ (k + 1) N) (j : Fin N) :
    weakDerivVec N i w j = weakDeriv i (w j) := by
  rw [weakDerivVec, PiLp.piMap_apply]

/-- The inclusion does not change the values. -/
@[simp]
theorem toField_inclusionVec (h : l ≤ k) (w : sobolevSpaceVec Λ k N) :
    toField (inclusionVec N h w) = toField w := by
  ext x j
  simp

/-- The inclusions are injective. -/
theorem inclusionVec_injective (h : l ≤ k) :
    Function.Injective (inclusionVec (Λ := Λ) N h) := fun v w hvw ↦
  PiLp.ext fun j ↦ inclusion_injective h (by simpa only [inclusionVec_apply] using congr($hvw j))

/-- The scalar product of the values of two elements is integrable over a fundamental domain. -/
theorem integrableOn_toField_dotProduct (hF : IsAddFundamentalDomain Λ F volume)
    (v : sobolevSpaceVec Λ k N) (w : sobolevSpaceVec Λ l N) :
    IntegrableOn (fun x ↦ toField v x ⬝ᵥ toField w x) F := by
  simp only [dotProduct, toField_apply]
  exact integrable_finsetSum _ fun j _ ↦
    (memLp_two_restrict hF (v j)).integrable_mul (memLp_two_restrict hF (w j))

/-- **The inner product of `L²_Λ(ℝᴺ)`** is the integral of the scalar product of the values over any
fundamental domain. -/
theorem inner_eq_setIntegral_dotProduct (hF : IsAddFundamentalDomain Λ F volume)
    (v w : sobolevSpaceVec Λ 0 N) : ⟪v, w⟫_ℝ = ∫ x in F, toField v x ⬝ᵥ toField w x := by
  have h (j : Fin N) : Integrable (fun x ↦ (v j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) x *
      (w j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) x) (volume.restrict F) :=
    (memLp_two_restrict hF (v j)).integrable_mul (memLp_two_restrict hF (w j))
  simp only [dotProduct, toField_apply]
  rw [PiLp.inner_apply, integral_finsetSum _ fun j _ ↦ h j]
  exact Finset.sum_congr rfl fun j _ ↦ inner_eq_setIntegral hF _ _

/-- The squared norm of `L²_Λ(ℝᴺ)` is the integral of `|w|²` over any fundamental domain. -/
theorem norm_sq_eq_setIntegral_dotProduct (hF : IsAddFundamentalDomain Λ F volume)
    (w : sobolevSpaceVec Λ 0 N) : ‖w‖ ^ 2 = ∫ x in F, toField w x ⬝ᵥ toField w x := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_setIntegral_dotProduct hF]

end TauCeti.PartiallyPeriodicSobolev

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Lp.PiLp.Basic
public import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Operators
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Sobolev.PartiallyPeriodic.Restrict
import TauCeti.MeasureTheory.Function.Lp.Deriv
import TauCeti.MeasureTheory.Group.FundamentalDomain.Discrete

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
* `TauCeti.PartiallyPeriodicSobolev.toField_weakDerivVec_ae_eq_fderiv`: the weak partial derivatives
  of an element with `C¹` values are the classical ones.
* `TauCeti.PartiallyPeriodicSobolev.toField_ae_eq_of_hasDerivAt`: if the values of a
  differentiable curve in `Hᵏ_Λ(ℝᴺ)` are given near `t` by a field whose time derivative at `t`
  exists at almost every point, then that time derivative gives the values of the derivative of the
  curve at `t`, almost everywhere.
-/

public section

open Filter MeasureTheory
open scoped InnerProductSpace Pointwise Topology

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

/-- The inclusion of `Hᵏ_Λ(ℝᴺ)` in itself is the identity. -/
@[simp]
theorem inclusionVec_self (w : sobolevSpaceVec Λ k N) : inclusionVec N le_rfl w = w :=
  PiLp.ext fun j ↦ by rw [inclusionVec_apply, inclusion_self]

/-- The inclusions compose. -/
@[simp]
theorem inclusionVec_inclusionVec {m : ℕ} (h : m ≤ l) (h' : l ≤ k) (w : sobolevSpaceVec Λ k N) :
    inclusionVec N h (inclusionVec N h' w) = inclusionVec N (h.trans h') w :=
  PiLp.ext fun j ↦ by simp only [inclusionVec_apply, inclusion_inclusion]

/-- The weak partial derivatives commute with the inclusions. -/
theorem inclusionVec_weakDerivVec (h : l ≤ k) (i : Fin n) (w : sobolevSpaceVec Λ (k + 1) N) :
    inclusionVec N h (weakDerivVec N i w) =
      weakDerivVec N i (inclusionVec N (Nat.succ_le_succ h) w) :=
  PiLp.ext fun j ↦ by simp only [inclusionVec_apply, weakDerivVec_apply, inclusion_weakDeriv]

/-- The inclusion does not increase the norm. -/
theorem norm_inclusionVec_le (h : l ≤ k) (w : sobolevSpaceVec Λ k N) :
    ‖inclusionVec N h w‖ ≤ ‖w‖ :=
  PiLp.norm_mono fun j ↦ by simpa only [inclusionVec_apply] using norm_inclusion_le h (w j)

/-- The weak partial derivatives do not increase the norm. -/
theorem norm_weakDerivVec_le (i : Fin n) (w : sobolevSpaceVec Λ (k + 1) N) :
    ‖weakDerivVec N i w‖ ≤ ‖w‖ :=
  PiLp.norm_mono fun j ↦ by simpa only [weakDerivVec_apply] using norm_weakDeriv_le i (w j)

/-- The weak partial derivatives of an element whose values are given by a `C¹` field are the
classical partial derivatives of that field. -/
theorem toField_weakDerivVec_ae_eq_fderiv {w : sobolevSpaceVec Λ (k + 1) N}
    {u : EuclideanSpace ℝ (Fin n) → Fin N → ℝ} (hu : ContDiff ℝ 1 u) (hw : toField w =ᵐ[volume] u)
    (i : Fin n) : toField (weakDerivVec N i w) =ᵐ[volume]
      fun x ↦ fderiv ℝ u x (EuclideanSpace.single i 1) := by
  have h (j : Fin N) : (weakDeriv i (w j) : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume]
      fun x ↦ fderiv ℝ (fun y ↦ u y j) x (EuclideanSpace.single i 1) :=
    weakDeriv_ae_eq i <| ((contDiff_pi.1 hu j).contDiffOn.hasWeakFDerivOn_fderiv.hasWeakLineDerivOn
      _).congr_ae (ae_restrict_of_ae (hw.mono fun x hx ↦ (congrFun hx j).symm))
  filter_upwards [ae_all_iff.2 h] with x hx
  ext j
  rw [toField_apply, weakDerivVec_apply, hx,
    fderiv_apply (hu.differentiable one_ne_zero).differentiableAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

/-- If a curve in `Hᵏ_Λ(ℝᴺ)` is differentiable at `t` and its values are given near `t` by a field
`u` that has the time derivative `v x` at `t` for almost every `x`, then the derivative of the curve
has the values `v`. -/
theorem toField_ae_eq_of_hasDerivAt {W : ℝ → sobolevSpaceVec Λ k N} {w' : sobolevSpaceVec Λ k N}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → Fin N → ℝ} {v : EuclideanSpace ℝ (Fin n) → Fin N → ℝ}
    {t : ℝ} (hW : HasDerivAt W w' t) (hu : ∀ᶠ s in 𝓝 t, toField (W s) =ᵐ[volume] u s)
    (hv : ∀ᵐ x, HasDerivAt (fun s ↦ u s x) (v x) t) : toField w' =ᵐ[volume] v := by
  have : Countable Λ := countable_of_Lindelof_of_discrete
  obtain ⟨F, hF⟩ := (Λ.hasAddFundamentalDomain_add_left volume).ExistsIsAddFundamentalDomain
  -- on every translate of `F` this is the statement for curves in `L²`, and the translates cover
  have h (j : Fin N) : (w' j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ) =ᵐ[volume] fun x ↦ v x j := by
    suffices H : ∀ a : Λ, (w' j : EuclideanSpace ℝ (Fin n) →ₘ[volume] ℝ)
        =ᵐ[volume.restrict (a +ᵥ F)] fun x ↦ v x j by
      have H' := (ae_restrict_iUnion_iff _ _).2 H
      rwa [Measure.restrict_congr_set hF.iUnion_vadd_ae_eq, Measure.restrict_univ] at H'
    intro a
    have hj := ((toLpRestrict (hF.vadd a)).comp
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin N ↦ sobolevSpace Λ k) j)).hasFDerivAt.comp_hasDerivAt t hW
    refine (toLpRestrict_ae_eq (hF.vadd a) (w' j)).symm.trans
      (ae_eq_of_hasDerivAt_Lp (f := fun s x ↦ u s x j) (f' := fun _ x ↦ v x j) hj ?_
        (ae_restrict_of_ae (hv.mono fun x hx ↦ hasDerivAt_pi.1 hx j)))
    filter_upwards [hu] with s hs
    exact (toLpRestrict_ae_eq (hF.vadd a) (W s j)).trans
      (ae_restrict_of_ae (hs.mono fun x hx ↦ congrFun hx j))
  filter_upwards [ae_all_iff.2 h] with x hx
  ext j
  rw [toField_apply, hx]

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

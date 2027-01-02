/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Metric
public import Mathlib.NumberTheory.Modular
import TauCeti.Analysis.Complex.UpperHalfPlane.ProperAction
import TauCeti.NumberTheory.Modular.Height
import TauCeti.NumberTheory.Modular.Orbits
import TauCeti.Topology.Algebra.ConstMulAction
import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The height of an orbit of the modular group

The *height* `H z` of the `SL(2, ℤ)`-orbit of `z : ℍ` is the largest imaginary part of a point of
the orbit, `TauCeti.ModularGroup.orbitHeight z = max_g Im (g • z)`. It is an `SL(2, ℤ)`-invariant
continuous function on `ℍ`, which measures how far the orbit is up the cusp of `SL(2, ℤ) \ ℍ`:
every orbit of height at most `T` meets the compact part `Im z ≤ T` of the standard fundamental
domain.

Above height `1` the function `H` is locally the imaginary part of a fixed translate. Indeed
`Im (g • z)` is either `Im z` or at most `(Im z)⁻¹` (`ModularGroup.im_smul_eq_or_le_inv`), so
`H z = Im z` as soon as `Im z ≥ 1`. Below height `1` the function `H` is not smooth in general, as
the maximum passes from one translate to another.

## Main declarations

* `TauCeti.ModularGroup.orbitHeight`: the height of an orbit, with
  `TauCeti.ModularGroup.exists_orbitHeight_eq` (the maximum is attained) and
  `TauCeti.ModularGroup.orbitHeight_smul` (invariance).
* `TauCeti.ModularGroup.orbitHeight_eq_im`: `H z = Im z` if `1 ≤ Im z`.
* `TauCeti.ModularGroup.orbitHeight_eq_im_of_mem_fd`: `H z = Im z` on the standard fundamental
  domain.
* `TauCeti.ModularGroup.continuous_orbitHeight`: `H` is continuous.
* `TauCeti.ModularGroup.eventually_orbitHeight_eq`: near a point with `1 < H z`, the function `H`
  is `w ↦ Im (g • w)` for a fixed `g`.
* `TauCeti.ModularGroup.exists_smul_mem_truncatedFundamentalDomain`: every orbit of height at most
  `T` meets the standard fundamental domain truncated at height `T`.
* `Subgroup.quotientOrbitHeight`: the height as a continuous function on `Γ \ ℍ`, for
  `Γ ≤ SL(2, ℤ)`.
* `Subgroup.isCompact_image_orbitHeight_le`: for `Γ ≤ SL(2, ℤ)` of finite index, a bound on the
  height defines a compact part of `Γ \ ℍ`; `Subgroup.isCompact_setOf_quotientOrbitHeight_le` is the
  same statement on `Γ \ ℍ`.
-/

public section

noncomputable section

open Filter MulAction Set Topology UpperHalfPlane
open scoped MatrixGroups Modular

namespace TauCeti.ModularGroup

/-- **The height of the `SL(2, ℤ)`-orbit of `z`**: the largest imaginary part of a point of the
orbit. The supremum is attained (`TauCeti.ModularGroup.exists_orbitHeight_eq`). -/
def orbitHeight (z : ℍ) : ℝ :=
  ⨆ g : SL(2, ℤ), (g • z).im

/-- The height of an orbit is the supremum of the imaginary parts of its points. -/
theorem orbitHeight_def (z : ℍ) : orbitHeight z = ⨆ g : SL(2, ℤ), (g • z).im :=
  (rfl)

/-- The points of an orbit have height at most that of the orbit. -/
theorem im_smul_le_orbitHeight (g : SL(2, ℤ)) (z : ℍ) : (g • z).im ≤ orbitHeight z := by
  obtain ⟨g₀, hg₀⟩ := _root_.ModularGroup.exists_max_im z
  exact le_ciSup (f := fun g : SL(2, ℤ) ↦ (g • z).im)
    ⟨_, forall_mem_range.2 hg₀⟩ g

/-- A point has imaginary part at most the height of its orbit. -/
theorem im_le_orbitHeight (z : ℍ) : z.im ≤ orbitHeight z := by
  simpa using im_smul_le_orbitHeight 1 z

/-- The height of an orbit is attained at one of its points. -/
theorem exists_orbitHeight_eq (z : ℍ) : ∃ g : SL(2, ℤ), orbitHeight z = (g • z).im := by
  obtain ⟨g₀, hg₀⟩ := _root_.ModularGroup.exists_max_im z
  exact ⟨g₀, le_antisymm (ciSup_le hg₀) (im_smul_le_orbitHeight g₀ z)⟩

/-- The height of an orbit is positive. -/
theorem orbitHeight_pos (z : ℍ) : 0 < orbitHeight z :=
  z.im_pos.trans_le (im_le_orbitHeight z)

/-- The height is a function of the `SL(2, ℤ)`-orbit. -/
theorem orbitHeight_smul (g : SL(2, ℤ)) (z : ℍ) : orbitHeight (g • z) = orbitHeight z := by
  simp_rw [orbitHeight_def, smul_smul]
  exact (Equiv.mulRight g).iSup_comp (g := fun g' : SL(2, ℤ) ↦ (g' • z).im)

/-- A point `z` with `1 ≤ Im z` is a highest point of its orbit. -/
theorem orbitHeight_eq_im {z : ℍ} (hz : 1 ≤ z.im) : orbitHeight z = z.im := by
  refine le_antisymm (ciSup_le fun g ↦ ?_) (im_le_orbitHeight z)
  rcases _root_.ModularGroup.im_smul_eq_or_le_inv g z with h | h
  · exact h.le
  · exact h.trans ((inv_le_one_of_one_le₀ hz).trans hz)

/-- A point of the standard fundamental domain is a highest point of its orbit. -/
theorem orbitHeight_eq_im_of_mem_fd {z : ℍ} (hz : z ∈ 𝒟) : orbitHeight z = z.im := by
  refine le_antisymm (ciSup_le fun g ↦ ?_) (im_le_orbitHeight z)
  rw [_root_.ModularGroup.im_smul_eq_div_normSq]
  refine div_le_self z.im_pos.le ?_
  have hrow := UpperHalfPlane.sq_add_sq_le_two_mul_normSq_of_mem_fd hz (g 1 0) (g 1 1)
  have hcop := _root_.ModularGroup.bottom_row_coprime g
  rw [_root_.ModularGroup.denom_apply]
  push_cast at hrow
  rcases eq_or_ne (g 1 0) 0 with hc | hc
  · have hd : (g 1 1) ^ 2 = 1 := by
      rw [hc, isCoprime_zero_left, Int.isUnit_iff] at hcop
      rcases hcop with h | h <;> simp [h]
    have hd' : ((g 1 1 : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast hd
    simp [hc, Complex.normSq_apply, ← sq, hd']
  rcases eq_or_ne (g 1 1) 0 with hd | hd
  · have hc' : ((g 1 0 : ℤ) : ℝ) ^ 2 = 1 := by
      rw [hd, isCoprime_zero_right, Int.isUnit_iff] at hcop
      rcases hcop with h | h <;> simp [h]
    simpa [hd, Complex.normSq_mul, ← sq, hc'] using hz.1
  · have h1 : (1 : ℝ) ≤ (g 1 0 : ℝ) ^ 2 := by
      exact_mod_cast Int.add_one_le_iff.2 (sq_pos_of_ne_zero hc)
    have h2 : (1 : ℝ) ≤ (g 1 1 : ℝ) ^ 2 := by
      exact_mod_cast Int.add_one_le_iff.2 (sq_pos_of_ne_zero hd)
    linarith

/-- The height grows at most exponentially with the hyperbolic distance. -/
theorem orbitHeight_le_mul_exp_dist (z w : ℍ) :
    orbitHeight z ≤ orbitHeight w * Real.exp (dist z w) := by
  refine ciSup_le fun g ↦ (im_le_im_mul_exp_dist (g • z) (g • w)).trans ?_
  rw [dist_smul]
  gcongr
  exact im_smul_le_orbitHeight g w

/-- The height of the orbit of `z` depends continuously on `z`. -/
@[fun_prop]
theorem continuous_orbitHeight : Continuous orbitHeight := by
  refine continuous_iff_continuousAt.2 fun z ↦ ?_
  have hd : Tendsto (fun w ↦ dist w z) (𝓝 z) (𝓝 0) := tendsto_iff_dist_tendsto_zero.1 tendsto_id
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le
    (g := fun w ↦ orbitHeight z * Real.exp (-dist w z))
    (h := fun w ↦ orbitHeight z * Real.exp (dist w z)) ?_ ?_ (fun w ↦ ?_)
    fun w ↦ orbitHeight_le_mul_exp_dist w z
  · simpa using ((Real.continuous_exp.tendsto _).comp hd.neg).const_mul (orbitHeight z)
  · simpa using ((Real.continuous_exp.tendsto _).comp hd).const_mul (orbitHeight z)
  · beta_reduce
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), dist_comm]
    exact orbitHeight_le_mul_exp_dist z w

/-- **Near an orbit of height greater than `1`, the height is the imaginary part of a fixed
translate.** -/
theorem eventually_orbitHeight_eq {z : ℍ} {g : SL(2, ℤ)} (hg : 1 < (g • z).im) :
    ∀ᶠ w in 𝓝 z, orbitHeight w = (g • w).im := by
  have hc : Continuous fun w : ℍ ↦ (g • w).im :=
    UpperHalfPlane.continuous_im.comp (continuous_const_smul g)
  filter_upwards [hc.continuousAt.eventually_const_lt hg] with w hw
  rw [← orbitHeight_smul g w, orbitHeight_eq_im hw.le]

/-- Every orbit of height at most `T` meets the standard fundamental domain truncated at height
`T`, which is compact (`ModularGroup.isCompact_truncatedFundamentalDomain`). -/
theorem exists_smul_mem_truncatedFundamentalDomain {z : ℍ} {T : ℝ} (hz : orbitHeight z ≤ T) :
    ∃ g : SL(2, ℤ), g • z ∈ _root_.ModularGroup.truncatedFundamentalDomain T := by
  obtain ⟨g, hg⟩ := _root_.ModularGroup.exists_smul_mem_fd z
  exact ⟨g, hg, (im_smul_le_orbitHeight g z).trans hz⟩

end TauCeti.ModularGroup

namespace Subgroup

open TauCeti.ModularGroup

/-- **The part of `Γ \ ℍ` of bounded height is compact** for `Γ ≤ SL(2, ℤ)` of finite index: it is
covered by the images of finitely many translates of the truncated standard fundamental domain. -/
theorem isCompact_image_orbitHeight_le (Γ : Subgroup SL(2, ℤ)) [Γ.FiniteIndex] (T : ℝ) :
    IsCompact (Quotient.mk (orbitRel Γ ℍ) '' {z | orbitHeight z ≤ T}) := by
  have hq : IsOpenQuotientMap (Quotient.mk (orbitRel Γ ℍ)) :=
    isOpenQuotientMap_quotientMk
  have hcompact : IsCompact (⋃ q : SL(2, ℤ) ⧸ Γ, Quotient.mk (orbitRel Γ ℍ) ''
      ((fun z : ℍ ↦ q.out⁻¹ • z) '' _root_.ModularGroup.truncatedFundamentalDomain T)) :=
    isCompact_iUnion fun q ↦ ((_root_.ModularGroup.isCompact_truncatedFundamentalDomain T).image
      (continuous_const_smul _)).image hq.continuous
  refine hcompact.of_isClosed_subset ?_ ?_
  · rw [← hq.isQuotientMap.isClosed_preimage]
    convert isClosed_le continuous_orbitHeight (continuous_const (y := T)) using 1
    refine Subset.antisymm ?_ (subset_preimage_image _ _)
    rintro z ⟨w, hw, hwz⟩
    obtain ⟨γ, rfl⟩ := Quotient.exact hwz
    exact (orbitHeight_smul (γ : SL(2, ℤ)) z).symm.trans_le hw
  · rintro _ ⟨z, hz, rfl⟩
    obtain ⟨g, hg⟩ := exists_smul_mem_truncatedFundamentalDomain hz
    obtain ⟨γ, hγ⟩ := QuotientGroup.mk_out_eq_mul Γ g
    refine mem_iUnion.2 ⟨(g : SL(2, ℤ) ⧸ Γ), _, ⟨g • z, hg, rfl⟩, Quotient.sound ⟨γ⁻¹, ?_⟩⟩
    simp only [hγ, mul_inv_rev, Subgroup.smul_def, smul_smul]
    simp

variable (Γ : Subgroup SL(2, ℤ))

/-- **The height on `Γ \ ℍ`**: the function on `Γ \ ℍ` whose lift to `ℍ` is the height
`TauCeti.ModularGroup.orbitHeight` of the `SL(2, ℤ)`-orbit. -/
def quotientOrbitHeight : orbitRel.Quotient Γ ℍ → ℝ :=
  TauCeti.MulAction.orbitRelQuotientLift orbitHeight fun (γ : Γ) z ↦
    orbitHeight_smul (γ : SL(2, ℤ)) z

/-- The height at the image in `Γ \ ℍ` of a point of `ℍ` is the height of its
`SL(2, ℤ)`-orbit. -/
@[simp]
theorem quotientOrbitHeight_mk (z : ℍ) :
    Γ.quotientOrbitHeight (Quotient.mk (orbitRel Γ ℍ) z) = orbitHeight z :=
  TauCeti.MulAction.orbitRelQuotientLift_mk z

/-- The height on `Γ \ ℍ` is positive. -/
theorem quotientOrbitHeight_pos (x : orbitRel.Quotient Γ ℍ) : 0 < Γ.quotientOrbitHeight x := by
  induction x using Quotient.inductionOn with | _ z =>
  rw [quotientOrbitHeight_mk]
  exact orbitHeight_pos z

/-- The height on `Γ \ ℍ` is continuous. -/
@[fun_prop]
theorem continuous_quotientOrbitHeight : Continuous Γ.quotientOrbitHeight :=
  TauCeti.continuous_orbitRelQuotientLift_iff.2 continuous_orbitHeight

/-- The height on `Γ \ ℍ` is proper for `Γ` of finite index: its sublevel sets are compact. -/
theorem isCompact_setOf_quotientOrbitHeight_le [Γ.FiniteIndex] (T : ℝ) :
    IsCompact {x | Γ.quotientOrbitHeight x ≤ T} := by
  have h : {x | Γ.quotientOrbitHeight x ≤ T} =
      Quotient.mk (orbitRel Γ ℍ) '' {z | orbitHeight z ≤ T} := by
    simpa only [preimage_ofPred_eq, quotientOrbitHeight_mk] using
      (image_preimage_eq {x | Γ.quotientOrbitHeight x ≤ T} Quotient.mk_surjective).symm
  rw [h]
  exact Γ.isCompact_image_orbitHeight_le T

end Subgroup

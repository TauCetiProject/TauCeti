/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.Basic
import TauCeti.Analysis.SpecialFunctions.Log.Basic

/-!
# The norm-one idele class group

The idele norm `‖·‖ : 𝕀_K → ℝ>0` of a number field `K` is trivial on the principal ideles by the
product formula, so it descends to a continuous surjective homomorphism
`ideleClassNorm : C_K → ℝ>0` on the idele class group `C_K = 𝕀_K / Kˣ`.  Its kernel is the
**norm-one idele class group** `C_K¹`, a closed subgroup of `C_K`.

The full idele class group is not compact, since it surjects continuously onto the positive reals,
and `C_K¹` is a proper subgroup.  The norm-one subgroup is the carrier of the compactness theorem
for `C_K¹`, the adelic form of the finiteness of the class group and Dirichlet's unit theorem.

## Main definitions

* `TauCeti.GlobalNumberFields.ideleClassNorm`: the idele norm on the idele class group.
* `TauCeti.GlobalNumberFields.IdeleClassGroup.normOne`: the norm-one idele class group, the kernel
  of `ideleClassNorm`.

## Main results

* `TauCeti.GlobalNumberFields.ideleClassNorm_mk`: the norm of the class of an idele is its idele
  norm.
* `TauCeti.GlobalNumberFields.continuous_ideleClassNorm`: the idele class norm is continuous.
* `TauCeti.GlobalNumberFields.log_ideleClassNorm_mul`,
  `TauCeti.GlobalNumberFields.log_ideleClassNorm_eq_zero_iff`: the logarithm of the idele class norm
  is additive, with kernel the norm-one idele class group.
* `TauCeti.GlobalNumberFields.ideleClassNorm_surjective`: the idele class norm is surjective.
* `TauCeti.GlobalNumberFields.IdeleClassGroup.isClosed_normOne`: the norm-one idele class group is
  closed.
* `TauCeti.GlobalNumberFields.IdeleClassGroup.comap_normOne`: the ideles whose class has norm one
  are exactly the ideles of norm one.
* `TauCeti.GlobalNumberFields.IdeleClassGroup.noncompactSpace`: the idele class group is not
  compact.
## References

* J. W. S. Cassels and A. Fröhlich, eds., *Algebraic Number Theory*, Chapter II, §16.
* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1.
-/

public section
noncomputable section

open IsDedekindDomain NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped NNReal

namespace TauCeti.GlobalNumberFields

variable {K : Type*} [Field K] [NumberField K]

/-- The idele norm on the idele class group of a number field: the idele norm descends along the
quotient by the principal ideles, on which it is trivial by the product formula. -/
def ideleClassNorm : IdeleClassGroup (𝓞 K) K →* ℝ≥0ˣ :=
  QuotientGroup.lift _ ideleNorm principalSubgroup_le_ker_ideleNorm

/-- The idele class norm of the class of an idele is its idele norm. -/
@[simp]
theorem ideleClassNorm_mk (x : IdeleGroup (𝓞 K) K) :
    ideleClassNorm (x : IdeleClassGroup (𝓞 K) K) = ideleNorm x :=
  QuotientGroup.lift_mk _ _ x

/-- The idele class norm of an idele class is a positive real number. -/
theorem coe_ideleClassNorm_pos (c : IdeleClassGroup (𝓞 K) K) :
    0 < ((ideleClassNorm c : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (ideleClassNorm c).ne_zero.bot_lt

/-- The idele class norm is continuous. -/
theorem continuous_ideleClassNorm : Continuous (ideleClassNorm (K := K)) :=
  (QuotientGroup.isQuotientMap_mk _).continuous_iff.mpr (continuous_ideleNorm (K := K))

/-- The idele class norm, read as a real number, is continuous. -/
theorem continuous_coe_ideleClassNorm :
    Continuous fun c : IdeleClassGroup (𝓞 K) K ↦ ((ideleClassNorm c : ℝ≥0) : ℝ) :=
  NNReal.continuous_coe.comp (Units.continuous_val.comp continuous_ideleClassNorm)

/-- The logarithm of the idele class norm is continuous. -/
theorem continuous_log_ideleClassNorm :
    Continuous fun c : IdeleClassGroup (𝓞 K) K ↦ Real.log ((ideleClassNorm c : ℝ≥0) : ℝ) :=
  continuous_coe_ideleClassNorm.log fun c ↦ (coe_ideleClassNorm_pos c).ne'

/-- The logarithm of the idele class norm is additive. -/
theorem log_ideleClassNorm_mul (c c' : IdeleClassGroup (𝓞 K) K) :
    Real.log (ideleClassNorm (c * c') : ℝ≥0) =
      Real.log (ideleClassNorm c : ℝ≥0) + Real.log (ideleClassNorm c' : ℝ≥0) := by
  rw [map_mul, NNReal.log_units_mul]

/-- The idele class norm is surjective. -/
theorem ideleClassNorm_surjective : Function.Surjective (ideleClassNorm (K := K)) :=
  QuotientGroup.lift_surjective_of_surjective _ _ ideleNorm_surjective _

namespace IdeleClassGroup

variable (K) in
/-- The **norm-one idele class group** `C_K¹` of a number field: the classes of ideles of idele
norm one. -/
def normOne : Subgroup (IdeleClassGroup (𝓞 K) K) :=
  (ideleClassNorm (K := K)).ker

/-- The norm-one idele class group is normal, being a kernel. -/
instance normal_normOne : (normOne K).Normal :=
  MonoidHom.normal_ker _

/-- An idele class lies in the norm-one subgroup exactly when its idele class norm is `1`. -/
@[simp]
theorem mem_normOne_iff {x : IdeleClassGroup (𝓞 K) K} : x ∈ normOne K ↔ ideleClassNorm x = 1 :=
  MonoidHom.mem_ker

/-- The class of an idele lies in the norm-one subgroup exactly when the idele has norm `1`. -/
theorem mk_mem_normOne_iff {x : IdeleGroup (𝓞 K) K} :
    (x : IdeleClassGroup (𝓞 K) K) ∈ normOne K ↔ ideleNorm x = 1 := by
  rw [mem_normOne_iff, ideleClassNorm_mk]

variable (K)

/-- The preimage of the norm-one idele class group in the idele group is the kernel of the idele
norm. -/
theorem comap_normOne :
    (normOne K).comap (QuotientGroup.mk' (IdeleGroup.principalSubgroup (𝓞 K) K)) =
      (ideleNorm (K := K)).ker := by
  ext x
  simp

/-- The norm-one idele class group is closed in the idele class group. -/
theorem isClosed_normOne : IsClosed (normOne K : Set (IdeleClassGroup (𝓞 K) K)) :=
  isClosed_singleton.preimage continuous_ideleClassNorm

/-- The norm-one idele class group is a proper subgroup: the idele class norm is surjective onto
the nontrivial group `ℝ>0`. -/
theorem normOne_ne_top : normOne K ≠ ⊤ := by
  intro h
  obtain ⟨x, hx⟩ := ideleClassNorm_surjective (K := K) (Units.mk0 (2 : ℝ≥0) two_ne_zero)
  have hx1 : ideleClassNorm x = 1 := mem_normOne_iff.mp (h ▸ Subgroup.mem_top x)
  rw [hx1] at hx
  have := congrArg (fun u : ℝ≥0ˣ ↦ (u : ℝ≥0)) hx
  norm_num at this

/-- **The idele class group of a number field is not compact**: it surjects continuously onto
the noncompact group `ℝ>0`. This is in contrast to the norm-one subgroup `C_K¹`, which is
compact. -/
instance noncompactSpace : NoncompactSpace (IdeleClassGroup (𝓞 K) K) := by
  refine not_compactSpace_iff.mp fun _ ↦ ?_
  obtain ⟨M, hM⟩ := (isCompact_range <| Units.continuous_val.comp
    (continuous_ideleClassNorm (K := K))).bddAbove
  obtain ⟨c, hc⟩ := ideleClassNorm_surjective (K := K)
    (Units.mk0 (M + 1) (by positivity))
  have h := hM ⟨c, rfl⟩
  simp only [Function.comp_apply, hc, Units.val_mk0] at h
  exact (lt_add_one M).not_ge h

end IdeleClassGroup

/-- The logarithm of the idele class norm vanishes exactly on the idele classes of norm one. -/
theorem log_ideleClassNorm_eq_zero_iff {c : IdeleClassGroup (𝓞 K) K} :
    Real.log (ideleClassNorm c : ℝ≥0) = 0 ↔ c ∈ IdeleClassGroup.normOne K := by
  rw [IdeleClassGroup.mem_normOne_iff, ← Units.val_eq_one, ← NNReal.coe_eq_one]
  refine ⟨Real.eq_one_of_pos_of_log_eq_zero (coe_ideleClassNorm_pos c), fun h ↦ ?_⟩
  rw [h, Real.log_one]

end TauCeti.GlobalNumberFields

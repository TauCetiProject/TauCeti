/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.IntegralLattice.Discriminant.Cardinality
public import TauCeti.LinearAlgebra.IntegralLattice.Dual.Finiteness
public import TauCeti.LinearAlgebra.IntegralLattice.Isometry.Basic
public import TauCeti.Algebra.Module.Primitive.Basic
public import TauCeti.LinearAlgebra.IntegralLattice.Examples
public import TauCeti.LinearAlgebra.IntegralLattice.Orthogonal.Sum
public import TauCeti.LinearAlgebra.IntegralLattice.Scaling
public import Mathlib.LinearAlgebra.PerfectPairing.Basic
import TauCeti.LinearAlgebra.Dual.Basic


/-!
# Unimodular integral lattices

An integral lattice is unimodular when its carrier is equal to its dual carrier.  For a
nondegenerate lattice this file identifies that condition with each of the standard criteria: the
discriminant group is trivial, its cardinality is one, the Gram determinant is a unit, the
discriminant is one, and the restricted integral pairing is a linear equivalence.
Unimodularity also forces nondegeneracy of the rational form.

The cardinality of the discriminant group is also computed as the absolute value of the Gram
determinant.  The proof uses Mathlib's determinant/index formula for a full-rank submodule rather
than reproving Smith normal form.

## Main declarations

* `IsUnimodular.integralForm_compl₂_surjective`: every form on a primitive submodule of a
  unimodular lattice is induced by pairing with an element of the lattice.

* `TauCeti.IntegralLattice.IsUnimodular`: equality of the carrier and dual carrier.
* `TauCeti.IntegralLattice.natCard_discriminantGroup`: the formula
  `#A_L = |det Gram(L)|`.
* `TauCeti.IntegralLattice.isUnimodular_iff_subsingleton_discriminantGroup`: the quotient
  criterion.
* `TauCeti.IntegralLattice.isUnimodular_iff_integralForm_bijective`: the perfect-pairing
  criterion.
* `TauCeti.IntegralLattice.IsUnimodular.isPerfPair_integralForm`: the integral form of a
  unimodular lattice is a perfect pairing.
* `TauCeti.IntegralLattice.IsUnimodular.exists_integralForm_eq_one`: in a unimodular lattice
  every primitive vector pairs to `1` with some lattice vector.
* `TauCeti.IntegralLattice.isUnimodular_iff_discriminant_eq_one`: the determinant criterion.
* `TauCeti.IntegralLattice.integralPairingEquiv`: the restricted pairing as a linear equivalence.
* `TauCeti.IntegralLattice.isUnimodular_neg_iff`: form negation preserves unimodularity.
* `TauCeti.IntegralLattice.isUnimodular_orthogonalSum_iff`: an orthogonal sum is unimodular
  exactly when both summands are.
* `TauCeti.IntegralLattice.isUnimodular_hyperbolicPlane`: the hyperbolic plane is unimodular.

## References

* V. V. Nikulin, *Integral symmetric bilinear forms and some of their applications*, §1.1.
* W. Ebeling, *Lattices and Codes*, Chapter 1.
-/

public section

open Module

namespace TauCeti

universe u v

namespace IntegralLattice

variable {V : Type u} [AddCommGroup V] [Module ℚ V]

/-- An integral lattice is unimodular when it is equal to its dual lattice inside the common
rational ambient space. -/
def IsUnimodular (L : IntegralLattice V) : Prop :=
  L.carrier = L.dualCarrier

/-- Unimodularity unfolded as equality with the dual carrier. -/
@[simp]
theorem isUnimodular_def (L : IntegralLattice V) :
    L.IsUnimodular ↔ L.carrier = L.dualCarrier :=
  Iff.rfl

/-- A unimodular integral lattice has a nondegenerate rational form. -/
theorem IsUnimodular.nondegenerate {L : IntegralLattice V}
    (hL : L.IsUnimodular) : L.form.Nondegenerate := by
  apply L.isFullLattice_dualCarrier_iff_nondegenerate.mp
  rw [L.isUnimodular_def] at hL
  simpa only [← hL] using (inferInstance : L.carrier.IsFullLattice ℚ)

/-- Unimodularity is equivalent to every vector in the dual carrier already belonging to the
original carrier. -/
theorem isUnimodular_iff_dualCarrier_le (L : IntegralLattice V) :
    L.IsUnimodular ↔ L.dualCarrier ≤ L.carrier := by
  rw [L.isUnimodular_def]
  exact ⟨fun h ↦ h.symm.le, fun h ↦ le_antisymm L.le_dualCarrier h⟩

/-- Unimodularity is equivalent to the embedded carrier filling the dual carrier. -/
theorem isUnimodular_iff_carrierInDual_eq_top (L : IntegralLattice V) :
    L.IsUnimodular ↔ L.carrierInDual = ⊤ := by
  rw [L.isUnimodular_iff_dualCarrier_le, L.carrierInDual_eq_submoduleOf,
    Submodule.submoduleOf_eq_top]

/-- Unimodularity is equivalent to triviality of the discriminant group. -/
theorem isUnimodular_iff_subsingleton_discriminantGroup (L : IntegralLattice V) :
    L.IsUnimodular ↔ Subsingleton L.DiscriminantGroup := by
  exact L.isUnimodular_iff_carrierInDual_eq_top.trans
    Submodule.Quotient.subsingleton_iff.symm

/-- Unimodularity is equivalent to the discriminant group having one element. -/
theorem isUnimodular_iff_natCard_discriminantGroup_eq_one (L : IntegralLattice V) :
    L.IsUnimodular ↔ Nat.card L.DiscriminantGroup = 1 := by
  rw [L.isUnimodular_iff_subsingleton_discriminantGroup, Nat.card_eq_one_iff_unique]
  exact ⟨fun h ↦ ⟨h, ⟨0⟩⟩, fun h ↦ h.1⟩

namespace Isometry

variable {W : Type v} [AddCommGroup W] [Module ℚ W]
variable {L : IntegralLattice V} {M : IntegralLattice W}

/-- Unimodularity is preserved and reflected by an integral-lattice isometry. -/
theorem isUnimodular_iff (e : TauCeti.IntegralLattice.Isometry L M) :
    L.IsUnimodular ↔ M.IsUnimodular := by
  rw [L.isUnimodular_iff_subsingleton_discriminantGroup,
    M.isUnimodular_iff_subsingleton_discriminantGroup]
  exact e.discriminantGroupEquiv.toEquiv.subsingleton_congr

end Isometry

section Pairing

variable (L : IntegralLattice V) [L.IsNondegenerate]

omit [L.IsNondegenerate] in
private theorem isUnimodular_iff_surjective_inclusion :
    L.IsUnimodular ↔
      Function.Surjective (Submodule.inclusion L.le_dualCarrier) := by
  rw [← LinearMap.range_eq_top, Submodule.range_inclusion]
  have hrange : Submodule.comap L.dualCarrier.subtype L.carrier = L.carrierInDual := by
    ext x
    exact (L.mem_carrierInDual_iff x).symm
  rw [hrange]
  exact L.isUnimodular_iff_carrierInDual_eq_top

/-- The restricted integral form factors as carrier inclusion followed by the perfect dual
pairing. -/
theorem integralForm_eq_dualPairingEquiv_comp :
    L.integralForm = L.dualPairingEquiv.toLinearMap.comp
      (Submodule.inclusion L.le_dualCarrier) := by
  ext x y
  apply Int.cast_injective (α := ℚ)
  rw [L.integralForm_cast]
  symm
  rw [LinearMap.comp_apply]
  convert L.dualPairingEquiv_cast (Submodule.inclusion L.le_dualCarrier x) y using 1
  rfl

/-- A nondegenerate integral lattice is unimodular exactly when its restricted pairing with the
module dual is bijective. -/
theorem isUnimodular_iff_integralForm_bijective :
    L.IsUnimodular ↔ Function.Bijective L.integralForm := by
  rw [L.isUnimodular_iff_surjective_inclusion]
  constructor
  · intro h
    rw [L.integralForm_eq_dualPairingEquiv_comp]
    exact L.dualPairingEquiv.bijective.comp
      ⟨Submodule.inclusion_injective L.le_dualCarrier, h⟩
  · intro h x
    obtain ⟨y, hy⟩ := h.2 (L.dualPairingEquiv x)
    refine ⟨y, L.dualPairingEquiv.injective ?_⟩
    rw [← hy, L.integralForm_eq_dualPairingEquiv_comp]
    rfl

/-- For a unimodular lattice, the restricted integral pairing is a linear equivalence with the
module dual. -/
noncomputable def integralPairingEquiv (hL : L.IsUnimodular) :
    L ≃ₗ[ℤ] Module.Dual ℤ L :=
  LinearEquiv.ofBijective L.integralForm
    (L.isUnimodular_iff_integralForm_bijective.mp hL)

/-- The underlying linear map of `integralPairingEquiv` is the restricted integral form. -/
@[simp]
theorem integralPairingEquiv_toLinearMap (hL : L.IsUnimodular) :
    (L.integralPairingEquiv hL).toLinearMap = L.integralForm := by
  apply LinearMap.ext
  intro x
  exact LinearEquiv.ofBijective_apply L.integralForm x

end Pairing

/-- The integral form of a unimodular lattice is a perfect pairing. -/
theorem IsUnimodular.isPerfPair_integralForm {L : IntegralLattice V} (hL : L.IsUnimodular) :
    L.integralForm.IsPerfPair :=
  let _ : L.IsNondegenerate := ⟨hL.nondegenerate⟩
  .of_bijective _ (L.isUnimodular_iff_integralForm_bijective.mp hL)

/-- In a unimodular lattice every primitive vector pairs to `1` with some lattice vector. -/
theorem IsUnimodular.exists_integralForm_eq_one {L : IntegralLattice V} (hL : L.IsUnimodular)
    {v : L} (hv : IsPrimitive v) : ∃ w : L, L.integralForm v w = 1 := by
  obtain ⟨f, hf⟩ := isPrimitive_def.1 hv
  -- `IsPrimitive` uses the `ℤ`-module structure of an additive group, so `f` is converted to a
  -- linear map for the `ℤ`-module structure of the carrier submodule.
  obtain ⟨w, hw⟩ := hL.isPerfPair_integralForm.bijective_left.2 f.toAddMonoidHom.toIntLinearMap
  refine ⟨w, ?_⟩
  rw [L.isSymm_integralForm.eq v w, hw, AddMonoidHom.coe_toIntLinearMap]
  exact hf

section DeterminantCriteria

variable (L : IntegralLattice V)

/-- An integral lattice is unimodular exactly when its basis-independent discriminant is one.
Both sides force the ambient form to be nondegenerate. -/
theorem isUnimodular_iff_discriminant_eq_one :
    L.IsUnimodular ↔ L.discriminant = 1 := by
  by_cases hL : L.IsNondegenerate
  · rw [L.isUnimodular_iff_natCard_discriminantGroup_eq_one, L.natCard_discriminantGroup]
  · exact iff_of_false (fun h ↦ hL ⟨h.nondegenerate⟩) fun h ↦
      hL ⟨(L.discriminant_pos_iff).mp (by omega)⟩

/-- An integral lattice is unimodular exactly when its signed determinant is a unit of `ℤ`. -/
theorem isUnimodular_iff_isUnit_determinant :
    L.IsUnimodular ↔ IsUnit L.determinant := by
  rw [L.isUnimodular_iff_discriminant_eq_one, L.discriminant_def,
    ← Int.isUnit_iff_natAbs_eq]

/-- Form negation preserves unimodularity. -/
theorem isUnimodular_neg_iff : (-L).IsUnimodular ↔ L.IsUnimodular := by
  rw [isUnimodular_iff_discriminant_eq_one, discriminant_neg, isUnimodular_iff_discriminant_eq_one]

/-- An orthogonal sum is unimodular exactly when both summands are. -/
theorem isUnimodular_orthogonalSum_iff {W : Type v} [AddCommGroup W] [Module ℚ W]
    (M : IntegralLattice W) :
    (L.orthogonalSum M).IsUnimodular ↔ L.IsUnimodular ∧ M.IsUnimodular := by
  simp only [isUnimodular_iff_isUnit_determinant, determinant_orthogonalSum, IsUnit.mul_iff]

/-- In every carrier basis, unimodularity is equivalent to the Gram determinant having absolute
value one. -/
theorem isUnimodular_iff_natAbs_gramDet_eq_one {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.IsUnimodular ↔ (L.gramDet e).natAbs = 1 := by
  rw [L.isUnimodular_iff_discriminant_eq_one, L.discriminant_eq_natAbs_gramDet e]

/-- In every carrier basis, unimodularity is equivalent to the signed Gram determinant being a
unit of `ℤ`; in particular, determinant `-1` is allowed. -/
theorem isUnimodular_iff_isUnit_gramDet {ι : Type v} [Fintype ι] [DecidableEq ι]
    (e : Basis ι ℤ L) :
    L.IsUnimodular ↔ IsUnit (L.gramDet e) := by
  rw [L.isUnimodular_iff_natAbs_gramDet_eq_one e, ← Int.isUnit_iff_natAbs_eq]

end DeterminantCriteria

/-- A unimodular lattice has null index zero: its determinant is a unit, hence nonzero. -/
theorem IsUnimodular.sigNull_eq_zero {L : IntegralLattice V} (hL : L.IsUnimodular) :
    L.sigNull = 0 :=
  L.sigNull_eq_zero_iff_determinant_ne_zero.mpr
    (L.isUnimodular_iff_isUnit_determinant.mp hL).ne_zero

/-- The hyperbolic plane is unimodular. -/
theorem isUnimodular_hyperbolicPlane : hyperbolicPlane.IsUnimodular :=
  hyperbolicPlane.isUnimodular_iff_discriminant_eq_one.mpr hyperbolicPlane_discriminant

/-- On a unimodular lattice every linear form on a primitive submodule extends by pairing
with a vector of the ambient lattice. -/
theorem IsUnimodular.integralForm_compl₂_surjective {W : Type*} [AddCommGroup W]
    [Module ℚ W] {E' : IntegralLattice W} (hE' : E'.IsUnimodular) (S : Submodule ℤ E')
    (hsat : Module.IsTorsionFree ℤ (E' ⧸ S)) :
    Function.Surjective (E'.integralForm.compl₂ S.subtype) := by
  exact (Submodule.dualRestrict_surjective_of_isComplemented
    ((Submodule.exists_isCompl_iff_isTorsionFree_quotient S).mpr hsat)).comp
      hE'.isPerfPair_integralForm.bijective_left.2

end IntegralLattice

end TauCeti

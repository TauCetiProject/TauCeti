/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Topology.Algebra.Group.Units

/-!
# The Levi factor of the adelic Bessel group

For `V = (J, x)` (Gram matrix `J`, adelic frame `x`, signs `s`) over a CM field `E` and a grading
`Y` of `J` with `X`-block, the `X`-block of the graded coordinates is a continuous projection `p` of
`R(𝔸) ⊆ G(s)` onto `G(1) = U(X)(𝔸)`, with continuous section `σ : a ↦ x⁻¹ diag(a, 1) x`.

## Main definitions

* `TauCeti.FramedHermitianSpace.besselLevi`: the Levi projection `p : R(𝔸) →* G(1)`.
* `TauCeti.FramedHermitianSpace.besselLeviSection`: its section `σ : G(1) →* G(s)`.

## Main results

* `TauCeti.FramedHermitianSpace.isClosed_besselGroup`: `R(𝔸)` is closed in `G(s)`.
* `TauCeti.FramedHermitianSpace.besselLevi_besselLeviSection`: `p` retracts the section.
* `TauCeti.FramedHermitianSpace.mul_inv_besselLeviSection_besselLevi_mem_gradedUnipotent`:
  `r · σ(p(r))⁻¹` is unipotent in the graded coordinates.

## Attribution

This follows `New.Grading.besselProj`, `New.Grading.inclX`, `exists_besselGroup_proj`
and `continuous_inclX` in `src/Lib/Weil/Periods/Grading.lean` of grh-lean
(https://github.com/lsernau/grh-lean, commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section
noncomputable section

open Matrix NumberField TauCeti
open scoped NumberField.AdeleRing

namespace TauCeti

variable {X : Type*} [Fintype X] [DecidableEq X] {R : Type*} [CommRing R] [StarRing R]
  {H : Subgroup (GL X R)} (h : H = unitarySubgroup (GL X R))

/-- A subgroup `H` of `GL_X(R)` equal to the unitary subgroup is the unitary group `U(X)` of `R`. -/
def unitaryGroupEquivOfEq : H ≃* unitaryGroup X R :=
  (MulEquiv.subgroupCongr h).trans unitarySubgroupUnitsEquiv

/-- The identification `H ≃* U(X)` keeps the matrix. -/
@[simp]
theorem coe_unitaryGroupEquivOfEq (g : H) :
    (unitaryGroupEquivOfEq h g : Matrix X X R) = ((g : GL X R) : Matrix X X R) :=
  (rfl)

/-- The identification `U(X) ≃* H` keeps the matrix. -/
@[simp]
theorem coe_unitaryGroupEquivOfEq_symm (a : unitaryGroup X R) :
    (((unitaryGroupEquivOfEq h).symm a : GL X R) : Matrix X X R) = a :=
  (rfl)

variable {E : Type*} [Field E] [NumberField E] [IsCMField E]

/-- `G_∞(1) = U(1_X)(E_∞)` is the unitary subgroup of `GL_X(E_∞)`. -/
theorem infiniteAdelicUnitaryGroup_one :
    infiniteAdelicUnitaryGroup E (1 : X → ℤˣ) = unitarySubgroup (GL X (InfiniteAdeleRing E)) := by
  rw [← unitaryGroupOf_one]; exact congrArg unitaryGroupOf (by simp)

namespace FramedHermitianSpace

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The infinite graded coordinates are continuous. -/
@[fun_prop]
theorem continuous_infiniteGradedCoords : Continuous (V.infiniteGradedCoords Y) :=
  continuous_induced_rng.2 <| ((Subgroup.subtype _).comp
    (V.infiniteGradedCoords Y)).continuous_iff_continuous_val.2 <| by
      simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_def,
        coe_infiniteGradedCoords, Units.val_mul]; fun_prop

/-- The finite graded coordinates are continuous. -/
@[fun_prop]
theorem continuous_finiteGradedCoords : Continuous (V.finiteGradedCoords Y) :=
  continuous_induced_rng.2 <| ((Subgroup.subtype _).comp
    (V.finiteGradedCoords Y)).continuous_iff_continuous_val.2 <| by
      simp only [MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_def,
        coe_finiteGradedCoords, Units.val_mul]; fun_prop

/-- The adelic Bessel group `R(𝔸)` is closed in `G(s)`. -/
theorem isClosed_besselGroup : IsClosed (V.besselGroup Y : Set (adelicUnitaryGroup E s)) := by
  convert (isClosed_gradedBesselGroup.preimage (V.continuous_infiniteGradedCoords Y)).inter
    (isClosed_gradedBesselGroup.preimage (V.continuous_finiteGradedCoords Y)) using 1
  exact Set.ext fun _ ↦ V.mem_besselGroup_iff Y

/-- The **Levi projection** `R(𝔸) → G(1) = U(X)(𝔸)`: the `X`-block of the graded coordinates. -/
def besselLevi : V.besselGroup Y →* adelicUnitaryGroup E (1 : X → ℤˣ) :=
  (adelicUnitaryGroup.prodEquiv E 1).symm.toMonoidHom.comp <| MonoidHom.prod
    ((unitaryGroupEquivOfEq infiniteAdelicUnitaryGroup_one).symm.toMonoidHom.comp <|
      (gradedBesselProj X m _).comp <| ((V.infiniteGradedCoords Y).comp
        (V.besselGroup Y).subtype).codRestrict _ fun r ↦ ((V.mem_besselGroup_iff Y).1 r.property).1)
    ((unitaryGroupEquivOfEq rfl).symm.toMonoidHom.comp <| (gradedBesselProj X m _).comp <|
      ((V.finiteGradedCoords Y).comp (V.besselGroup Y).subtype).codRestrict _
        fun r ↦ ((V.mem_besselGroup_iff Y).1 r.property).2)

/-- The archimedean part of the Levi projection is the `X`-block of the infinite coordinates. -/
@[simp]
theorem infinitePart_besselLevi (r : V.besselGroup Y) :
    adelicUnitaryGroup.infinitePart E 1 (V.besselLevi Y r) =
      (unitaryGroupEquivOfEq infiniteAdelicUnitaryGroup_one).symm (gradedBesselProj X m _
        ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).1⟩) :=
  adelicUnitaryGroup.infinitePart_prodEquiv_symm _

/-- The finite part of the Levi projection is the `X`-block of the finite graded coordinates. -/
@[simp]
theorem finitePart_besselLevi (r : V.besselGroup Y) :
    adelicUnitaryGroup.finitePart E 1 (V.besselLevi Y r) = (unitaryGroupEquivOfEq rfl).symm
      (gradedBesselProj X m _ ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).2⟩) :=
  adelicUnitaryGroup.finitePart_prodEquiv_symm _

/-- The Levi projection is continuous. -/
theorem continuous_besselLevi : Continuous (V.besselLevi Y) := by
  refine continuous_induced_rng.2 (.prodMk (((MonoidHom.fst _ _).comp ((Subgroup.subtype _).comp
    (V.besselLevi Y))).continuous_iff_continuous_val.2 ?_) (((MonoidHom.snd _ _).comp
      ((Subgroup.subtype _).comp (V.besselLevi Y))).continuous_iff_continuous_val.2 ?_)) <;>
  simp only [MonoidHom.coe_comp, MonoidHom.coe_fst, MonoidHom.coe_snd, Subgroup.coe_subtype,
    Function.comp_apply, ← adelicUnitaryGroup.coe_infinitePart, infinitePart_besselLevi,
    ← adelicUnitaryGroup.coe_finitePart, finitePart_besselLevi, coe_unitaryGroupEquivOfEq_symm,
    coe_gradedBesselProj] <;> exact (by fun_prop : Continuous _).matrix_submatrix _ _

/-- The **section** `a ↦ x⁻¹ diag(a, 1) x` of the Levi projection, in graded coordinates. -/
def besselLeviSection : adelicUnitaryGroup E (1 : X → ℤˣ) →* adelicUnitaryGroup E s :=
  ((adelicUnitaryGroup.prodEquiv E s).symm.toMonoidHom.comp <| MonoidHom.prodMap
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_fst).toMonoidHom.comp <|
      (Y.map _).unitaryGroupEquiv.symm.toMonoidHom.comp <| (gradedInclusion X m _).comp
        (unitaryGroupEquivOfEq infiniteAdelicUnitaryGroup_one).toMonoidHom)
    ((MulEquiv.subgroupCongr unitaryGroupOf_one).toMonoidHom.comp <|
      (unitaryGroupOf.frameEquiv V.star_mul_gram_mul_snd).toMonoidHom.comp <|
        (Y.map _).unitaryGroupEquiv.symm.toMonoidHom.comp <|
          (gradedInclusion X m _).comp (unitaryGroupEquivOfEq rfl).toMonoidHom)).comp
    (adelicUnitaryGroup.prodEquiv E 1).toMonoidHom

/-- The infinite graded coordinates of the section at `a` are `diag(a_∞, 1)`. -/
@[simp]
theorem infiniteGradedCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.infiniteGradedCoords Y (V.besselLeviSection Y a) = gradedInclusion X m _
      (unitaryGroupEquivOfEq infiniteAdelicUnitaryGroup_one
        (adelicUnitaryGroup.infinitePart E 1 a)) := by ext : 3; simp [besselLeviSection, mul_assoc]

/-- The finite graded coordinates of the section at `a` are `diag(a_f, 1)`. -/
@[simp]
theorem finiteGradedCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.finiteGradedCoords Y (V.besselLeviSection Y a) =
      gradedInclusion X m _ (unitaryGroupEquivOfEq rfl (adelicUnitaryGroup.finitePart E 1 a)) := by
  ext : 3; simp [besselLeviSection, mul_assoc]

/-- The section takes values in `R(𝔸)`. -/
theorem besselLeviSection_mem_besselGroup (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselLeviSection Y a ∈ V.besselGroup Y := by simp

/-- The section is continuous. -/
theorem continuous_besselLeviSection : Continuous (V.besselLeviSection Y) := by
  refine continuous_induced_rng.2 (.prodMk (((MonoidHom.fst _ _).comp ((Subgroup.subtype _).comp
    (V.besselLeviSection Y))).continuous_iff_continuous_val.2 ?_) (((MonoidHom.snd _ _).comp
      ((Subgroup.subtype _).comp (V.besselLeviSection Y))).continuous_iff_continuous_val.2 ?_)) <;>
  simp only [besselLeviSection, ContinuousMulEquiv.toMulEquiv_eq_coe, MulEquiv.toMonoidHom_eq_coe,
    MonoidHom.coe_comp, MonoidHom.coe_fst, MonoidHom.coe_snd, Subgroup.coe_subtype,
    MonoidHom.coe_ofClass, MulEquiv.coe_toMulEquiv, MonoidHom.coe_prodMap, Function.comp_def,
    adelicUnitaryGroup.prodEquiv_apply, Prod.map_apply, adelicUnitaryGroup.prodEquiv_symm_apply_fst,
    adelicUnitaryGroup.prodEquiv_symm_apply_snd, MulEquiv.subgroupCongr_apply, Units.val_mul,
    unitaryGroupOf.coe_frameEquiv, Grading.coe_unitaryGroupEquiv_symm, coe_gradedInclusion,
    coe_unitaryGroupEquivOfEq] <;> fun_prop

/-- The Levi projection retracts the section. -/
@[simp]
theorem besselLevi_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselLevi Y ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ = a := by
  refine (adelicUnitaryGroup.prodEquiv E 1).injective (Prod.ext ?_ ?_) <;> ext : 3 <;> simp

/-- For `N ≠ 0` and `r ∈ R(𝔸)`, the graded coordinates of `r · σ(p(r))⁻¹` are unipotent. -/
theorem mul_inv_besselLeviSection_besselLevi_mem_gradedUnipotent (hN : N ≠ 0)
    (r : V.besselGroup Y) :
    V.infiniteGradedCoords Y (r * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) ∈
        gradedUnipotent X m _ ∧
      V.finiteGradedCoords Y (r * (V.besselLeviSection Y (V.besselLevi Y r))⁻¹) ∈
        gradedUnipotent X m _ := by
  simp only [map_mul, map_inv, infiniteGradedCoords_besselLeviSection,
    finiteGradedCoords_besselLeviSection, infinitePart_besselLevi, finitePart_besselLevi,
    MulEquiv.apply_symm_apply]
  exact ⟨mul_inv_gradedInclusion_mem_gradedUnipotent (hN.isUnit.map _).isRegular.left
      ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).1⟩, mul_inv_gradedInclusion_mem_gradedUnipotent
        (hN.isUnit.map _).isRegular.left ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).2⟩⟩

end FramedHermitianSpace

end TauCeti

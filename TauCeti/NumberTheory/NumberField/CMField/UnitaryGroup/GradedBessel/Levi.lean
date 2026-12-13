/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.GradedBessel
public import TauCeti.NumberTheory.NumberField.CMField.UnitaryGroup.PlaceProduct
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.Star.Unitary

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

open Matrix NumberField TauCeti adelicUnitaryGroup
open scoped NumberField.AdeleRing

namespace TauCeti.FramedHermitianSpace

variable {X : Type*} [Fintype X] [DecidableEq X] {E : Type*} [Field E] [NumberField E] [IsCMField E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] {s : ι → ℤˣ} (V : FramedHermitianSpace E s)
  {m : ℕ} {N c : E} (Y : V.gram.Grading X m N c)

/-- The infinite graded coordinates are continuous. -/
theorem continuous_infiniteGradedCoords : Continuous (V.infiniteGradedCoords Y) := by
  simp only [MonoidHom.continuous_iff_continuous_val_subgroup, coe_infiniteGradedCoords]; fun_prop

/-- The finite graded coordinates are continuous. -/
theorem continuous_finiteGradedCoords : Continuous (V.finiteGradedCoords Y) := by
  simp only [MonoidHom.continuous_iff_continuous_val_subgroup, coe_finiteGradedCoords]; fun_prop

/-- The adelic Bessel group `R(𝔸)` is closed in `G(s)`. -/
theorem isClosed_besselGroup : IsClosed (V.besselGroup Y : Set (adelicUnitaryGroup E s)) := by
  convert (isClosed_gradedBesselGroup.preimage (V.continuous_infiniteGradedCoords Y)).inter
    (isClosed_gradedBesselGroup.preimage (V.continuous_finiteGradedCoords Y)) using 1
  exact Set.ext fun _ ↦ V.mem_besselGroup_iff Y

/-- The **Levi projection** `R(𝔸) → G(1) = U(X)(𝔸)`: the `X`-block of the graded coordinates. -/
def besselLevi : V.besselGroup Y →* adelicUnitaryGroup E (1 : X → ℤˣ) :=
  (prodEquiv E 1).symm.toMonoidHom.comp <| MonoidHom.prod
    ((unitaryEquivOfEq infiniteAdelicUnitaryGroup_one).symm.toMonoidHom.comp <|
      (gradedBesselProj X m _).comp <| ((V.infiniteGradedCoords Y).comp
        (V.besselGroup Y).subtype).codRestrict _ fun r ↦ ((V.mem_besselGroup_iff Y).1 r.property).1)
    ((unitaryEquivOfEq rfl).symm.toMonoidHom.comp <| (gradedBesselProj X m _).comp <|
      ((V.finiteGradedCoords Y).comp (V.besselGroup Y).subtype).codRestrict _
        fun r ↦ ((V.mem_besselGroup_iff Y).1 r.property).2)

/-- The archimedean part of the Levi projection is the `X`-block of the infinite coordinates. -/
@[simp]
theorem infinitePart_besselLevi (r : V.besselGroup Y) :
    infinitePart E 1 (V.besselLevi Y r) = (unitaryEquivOfEq infiniteAdelicUnitaryGroup_one).symm
      (gradedBesselProj X m _ ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).1⟩) :=
  infinitePart_prodEquiv_symm _

/-- The finite part of the Levi projection is the `X`-block of the finite graded coordinates. -/
@[simp]
theorem finitePart_besselLevi (r : V.besselGroup Y) :
    finitePart E 1 (V.besselLevi Y r) = (unitaryEquivOfEq rfl).symm
      (gradedBesselProj X m _ ⟨_, ((V.mem_besselGroup_iff Y).1 r.property).2⟩) :=
  finitePart_prodEquiv_symm _

/-- The Levi projection is continuous. -/
theorem continuous_besselLevi : Continuous (V.besselLevi Y) :=
  (prodEquiv E 1).symm.continuous.comp <| .prodMk
    ((continuous_unitaryEquivOfEq_symm _).comp <| continuous_gradedBesselProj.comp <|
      ((V.continuous_infiniteGradedCoords Y).comp continuous_subtypeVal).subtype_mk _)
    ((continuous_unitaryEquivOfEq_symm rfl).comp <| continuous_gradedBesselProj.comp <|
      ((V.continuous_finiteGradedCoords Y).comp continuous_subtypeVal).subtype_mk _)

/-- The **section** `a ↦ x⁻¹ diag(a, 1) x` of the Levi projection, in graded coordinates. -/
def besselLeviSection : adelicUnitaryGroup E (1 : X → ℤˣ) →* adelicUnitaryGroup E s :=
  ((prodEquiv E s).symm.toMonoidHom.comp <| MonoidHom.prodMap
    ((unitaryGroupOf.frameEquiv V.star_mul_gram_mul_fst).toMonoidHom.comp <|
      (Y.map _).unitaryGroupEquiv.symm.toMonoidHom.comp <| (gradedInclusion X m _).comp
        (unitaryEquivOfEq infiniteAdelicUnitaryGroup_one).toMonoidHom)
    ((MulEquiv.subgroupCongr unitaryGroupOf_one).toMonoidHom.comp <|
      (unitaryGroupOf.frameEquiv V.star_mul_gram_mul_snd).toMonoidHom.comp <|
        (Y.map _).unitaryGroupEquiv.symm.toMonoidHom.comp <|
          (gradedInclusion X m _).comp (unitaryEquivOfEq rfl).toMonoidHom)).comp
    (prodEquiv E 1).toMonoidHom

/-- The infinite graded coordinates of the section at `a` are `diag(a_∞, 1)`. -/
@[simp]
theorem infiniteGradedCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.infiniteGradedCoords Y (V.besselLeviSection Y a) = gradedInclusion X m _
      (unitaryEquivOfEq infiniteAdelicUnitaryGroup_one (infinitePart E 1 a)) := by
  ext : 3; simp [besselLeviSection, mul_assoc]

/-- The finite graded coordinates of the section at `a` are `diag(a_f, 1)`. -/
@[simp]
theorem finiteGradedCoords_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.finiteGradedCoords Y (V.besselLeviSection Y a) =
      gradedInclusion X m _ (unitaryEquivOfEq rfl (finitePart E 1 a)) := by
  ext : 3; simp [besselLeviSection, mul_assoc]

/-- The section takes values in `R(𝔸)`. -/
theorem besselLeviSection_mem_besselGroup (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselLeviSection Y a ∈ V.besselGroup Y := by simp

/-- The section is continuous. -/
theorem continuous_besselLeviSection : Continuous (V.besselLeviSection Y) := by
  rw [besselLeviSection, MonoidHom.coe_comp, MonoidHom.coe_comp, MonoidHom.coe_prodMap]
  refine (prodEquiv E s).symm.continuous.comp ((Continuous.prodMap ?_ ?_).comp
    (prodEquiv E 1).continuous) <;>
  refine (MonoidHom.continuous_iff_continuous_val_subgroup _).2 ?_ <;>
  simp only [MonoidHom.coe_comp, Function.comp_apply, MulEquiv.coe_toMonoidHom,
    MulEquiv.subgroupCongr_apply, unitaryGroupOf.coe_frameEquiv, Units.val_mul,
    Grading.coe_unitaryGroupEquiv_symm, coe_gradedInclusion, coe_unitaryEquivOfEq] <;> fun_prop

/-- The Levi projection retracts the section. -/
@[simp]
theorem besselLevi_besselLeviSection (a : adelicUnitaryGroup E (1 : X → ℤˣ)) :
    V.besselLevi Y ⟨V.besselLeviSection Y a, V.besselLeviSection_mem_besselGroup Y a⟩ = a := by
  refine (prodEquiv E 1).injective (Prod.ext ?_ ?_) <;> ext : 3 <;> simp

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

end TauCeti.FramedHermitianSpace

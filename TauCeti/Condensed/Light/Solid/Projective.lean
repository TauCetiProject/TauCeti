/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Presentable.Finite
public import TauCeti.Condensed.Light.Solid.Product
public import TauCeti.Condensed.Light.Solid.Reflection

import Mathlib.CategoryTheory.Presentable.Adjunction
import TauCeti.CategoryTheory.Yoneda
import TauCeti.Condensed.Light.NullSequence.Presentable
import TauCeti.Condensed.Light.NullSequence.Projective

/-!
# The countable product of discrete coefficients is projective and finitely presentable

Let `R` be a quotient of `ℤ`, for instance the lifted integers `ULift ℤ` in any universe. The
countable product `∏_ℕ R` of discrete copies of `R` is a light solid module
(`TauCeti.lightSolidPi R`). Restriction along the null sequence of unit vectors identifies maps
`∏_ℕ R ⟶ M` with maps `nullSeq R ⟶ M` for every light solid `M`
(`TauCeti.lightSolidPiCorepresentableBy`), so `∏_ℕ R` is the light solidification of the
null-sequence module (`TauCeti.lightSolidificationNullSeqIso`), with unit the null sequence of
unit vectors.

Solidification is left adjoint to an inclusion that preserves epimorphisms and filtered colimits,
so it preserves projective and finitely presentable objects. The null-sequence module is both, so
`∏_ℕ R` is a projective (`TauCeti.projective_lightSolidPi`) and finitely presentable
(`TauCeti.isFinitelyPresentable_lightSolidPi`) light solid module. These are the projectivity and
compactness of the solid generator `∏_ℕ ℤ` in Rodríguez Camargo, *Notes on Solid Geometry*,
[Theorem 3.2.4](https://arxiv.org/abs/2603.03012v1).
-/

public section

universe u

open CategoryTheory Limits LightCondensed Opposite

namespace TauCeti

attribute [local instance] Cardinal.fact_isRegular_aleph0

variable {R : Type u} [CommRing R]

variable (R) in
/-- The countable product of discrete copies of `R`, as a light solid module. -/
noncomputable abbrev lightSolidPi : (IsLightSolid (R := R)).FullSubcategory :=
  ⟨_, isLightSolid_pi_locallyConstant R fun _ : ℕ ↦ ModuleCat.of R R⟩

/-- For a quotient `R` of `ℤ`, the light solid module `∏_ℕ R` corepresents maps out of the
null-sequence module: maps `∏_ℕ R ⟶ M` correspond to maps `nullSeq R ⟶ M` by restriction along
the null sequence of unit vectors. -/
noncomputable def lightSolidPiCorepresentableBy (hR : Function.Surjective (Int.cast : ℤ → R)) :
    ((IsLightSolid (R := R)).ι ⋙ coyoneda.obj (op (nullSeq R))).CorepresentableBy
      (lightSolidPi R) where
  homEquiv {M} := Equiv.ofBijective (fun f : lightSolidPi R ⟶ M ↦ nullSeqToPi R ≫ f.hom)
    ((nullSeqToPi_comp_bijective hR M.property).comp
      ((IsLightSolid (R := R)).fullyFaithfulι.map_bijective (lightSolidPi R) M))
  homEquiv_comp _ _ := by
    simp only [Equiv.ofBijective_apply]
    exact (Category.assoc _ _ _).symm

/-- The correspondence `lightSolidPiCorepresentableBy` is restriction along the null sequence of
unit vectors. -/
-- The codomain is stated in `simp`-normal form, so that `simp` still matches after it has
-- normalized the codomain `(ι ⋙ coyoneda.obj _).obj M` of the coercion.
@[simp]
lemma lightSolidPiCorepresentableBy_homEquiv_apply (hR : Function.Surjective (Int.cast : ℤ → R))
    {M : (IsLightSolid (R := R)).FullSubcategory} (f : lightSolidPi R ⟶ M) :
    DFunLike.coe (F := (lightSolidPi R ⟶ M) ≃ (nullSeq R ⟶ M.obj))
      (lightSolidPiCorepresentableBy hR).homEquiv f = nullSeqToPi R ≫ f.hom := (rfl)

/-- For a quotient `R` of `ℤ`, the light solidification of the null-sequence module is the
countable product `∏_ℕ R` of discrete copies of `R`. -/
noncomputable def lightSolidificationNullSeqIso (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (IsLightSolid (R := R)).ι.leftAdjoint.obj (nullSeq R) ≅ lightSolidPi R :=
  ((Adjunction.ofIsRightAdjoint _).corepresentableBy (nullSeq R)).uniqueUpToIso
    (lightSolidPiCorepresentableBy hR)

/-- The solidification unit of the null-sequence module, followed by
`lightSolidificationNullSeqIso`, is the null sequence of unit vectors. -/
@[reassoc (attr := simp)]
lemma unit_comp_lightSolidificationNullSeqIso_hom (hR : Function.Surjective (Int.cast : ℤ → R)) :
    (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).unit.app (nullSeq R) ≫
      (lightSolidificationNullSeqIso hR).hom.hom = nullSeqToPi R := by
  -- `lightSolidificationNullSeqIso` is the adjoint transpose of the null sequence of unit vectors.
  refine ((Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι).homEquiv_unit (nullSeq R)
    (lightSolidPi R) (lightSolidificationNullSeqIso hR).hom).symm.trans ?_
  rw [← Adjunction.corepresentableBy_homEquiv, lightSolidificationNullSeqIso,
    Functor.CorepresentableBy.homEquiv_uniqueUpToIso_hom,
    lightSolidPiCorepresentableBy_homEquiv_apply]
  simp

/-- For a quotient `R` of `ℤ`, the countable product `∏_ℕ R` of discrete copies of `R` is a
projective light solid module. -/
theorem projective_lightSolidPi (hR : Function.Surjective (Int.cast : ℤ → R)) :
    Projective (lightSolidPi R) :=
  Projective.of_iso (lightSolidificationNullSeqIso hR)
    ((Adjunction.ofIsRightAdjoint _).map_projective _ inferInstance)

/-- For a quotient `R` of `ℤ`, the countable product `∏_ℕ R` of discrete copies of `R` is a
finitely presentable light solid module. -/
theorem isFinitelyPresentable_lightSolidPi (hR : Function.Surjective (Int.cast : ℤ → R)) :
    IsFinitelyPresentable.{u} (lightSolidPi R) := by
  have : PreservesFilteredColimitsOfSize.{u, u} (IsLightSolid (R := R)).ι := ⟨inferInstance⟩
  have : (IsLightSolid (R := R)).ι.IsFinitelyAccessible :=
    Functor.IsFinitelyAccessible_iff_preservesFilteredColimitsOfSize.mpr this
  have := (Adjunction.ofIsRightAdjoint (IsLightSolid (R := R)).ι)
    |>.isCardinalPresentable_leftAdjoint_obj (Cardinal.aleph0 : Cardinal.{u}) (nullSeq R)
  exact isCardinalPresentable_of_iso (lightSolidificationNullSeqIso hR) _

end TauCeti

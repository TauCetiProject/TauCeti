/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.Algebra.Bialgebra.Polynomial
public import TauCeti.AlgebraicGeometry.Over
public import TauCeti.CategoryTheory.Monoidal.Cartesian.ComapRegular

/-!
# Scaling actions on the affine line

Let `R` be a commutative ring. The affine line `𝔸¹ = Spec R[X]` is a monoid scheme under
multiplication, since `X` is group-like in the bialgebra `R[X]`. Its unit is the point `X = 1`
(`TauCeti.one_spec_asOver_spec_polynomial_left`).

A group-like element `a` of a commutative bialgebra `H` over `R` gives a homomorphism `χ` from the
monoid scheme `Spec H` to this monoid, on which the coordinate `X` takes the value `a`. Through `χ`,
the monoid scheme `Spec H` acts on the line by `g • t = χ(g) t`. For instance, the multiplicative
group and the group schemes of roots of unity act on the line by multiplication.

## Main declarations

* `IsGroupLikeElem.toAffineLine`: the homomorphism `χ`.
* `IsGroupLikeElem.scaling`: the action of `Spec H` on the affine line, with
  `IsGroupLikeElem.scaling_smul` its formula on points.
* `IsGroupLikeElem.orbitMap_scaling_one`: the orbit morphism of the point `1` is `χ` itself.
-/

public section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry Polynomial
open TauCeti

universe u

noncomputable section

/-- The affine scheme `Spec A` over `Spec R`. -/
local notation "𝐒[" R ", " A "]" =>
  Scheme.asOver (Spec (CommRingCat.of A)) (Spec (CommRingCat.of R))

namespace IsGroupLikeElem

variable {R : Type u} [CommRing R] {H : Type u} [CommRing H] [Bialgebra R H] {a : H}

/-- The homomorphism from the monoid scheme `Spec H` to the affine line with its multiplication on
which the coordinate `X` takes the value `a`, for a group-like element `a` of `H`. -/
def toAffineLine (ha : IsGroupLikeElem R a) : 𝐒[R, H] ⟶ 𝐒[R, R[X]] :=
  ((bialgSpec (.of R)).map (CommBialgCat.ofHom (aevalBialgHom ha)).op).hom

instance isMonHom_toAffineLine (ha : IsGroupLikeElem R a) : IsMonHom ha.toAffineLine :=
  ((bialgSpec (.of R)).map (CommBialgCat.ofHom (aevalBialgHom ha)).op).isMonHom_hom

/-- The morphism of schemes underlying `toAffineLine` is the spectrum of `X ↦ a`. -/
theorem toAffineLine_left (ha : IsGroupLikeElem R a) :
    ha.toAffineLine.left = Spec.map (CommRingCat.ofHom (aeval (R := R) a).toRingHom) := by
  rw [← toAlgHom_aevalBialgHom ha]
  -- By definition `bialgSpec` sends a homomorphism of bialgebras to a morphism whose underlying
  -- morphism of schemes is `Spec.map` of the underlying ring homomorphism.
  rfl

/-- The action of `Spec H` on the affine line by `g • t = χ(g) t`, where `χ = ha.toAffineLine` is
the homomorphism attached to a group-like element of `H`. -/
@[instance_reducible]
def scaling (ha : IsGroupLikeElem R a) : ModObj 𝐒[R, H] 𝐒[R, R[X]] :=
  (Mod.comapRegular ha.toAffineLine).mod

/-- A point `g` of `Spec H` acts on the points of the affine line as multiplication by its image
under `toAffineLine`. -/
theorem scaling_smul (ha : IsGroupLikeElem R a) {T : Over (Spec (.of R))} (g : T ⟶ 𝐒[R, H])
    (t : T ⟶ 𝐒[R, R[X]]) : letI := ha.scaling; g • t = (g ≫ ha.toAffineLine) * t :=
  smul_comapRegular ha.toAffineLine g t

/-- For the scaling action, the orbit morphism of the point `1` of the line is `toAffineLine`. -/
theorem orbitMap_scaling_one (ha : IsGroupLikeElem R a) :
    letI := ha.scaling
    orbitMap 𝐒[R, H] (1 : 𝟙_ _ ⟶ 𝐒[R, R[X]]) = ha.toAffineLine :=
  orbitMap_one_comapRegular ha.toAffineLine

end IsGroupLikeElem

namespace TauCeti

/-- The unit of the multiplication of the affine line is the point `X = 1`. -/
theorem one_spec_asOver_spec_polynomial_left {R : Type u} [CommRing R] :
    (1 : 𝟙_ (Over (Spec (.of R))) ⟶ 𝐒[R, R[X]]).left =
      Spec.map (CommRingCat.ofHom (aeval (R := R) (1 : R)).toRingHom) := by
  rw [← counitAlgHom_eq_aeval_one, ← MonObj.one_eq_one]
  exact one_spec_asOver_spec_left (R := .of R) (A := .of R[X])

end TauCeti

end

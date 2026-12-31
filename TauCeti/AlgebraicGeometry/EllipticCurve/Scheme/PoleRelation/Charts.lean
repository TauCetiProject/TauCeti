/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.EllipticCurve.Scheme.PoleRelation.Coordinates

/-!
# The affine coordinates of a pole relation

For the weight-three sections `u x z, u y, z³` built from a pole relation, the chart `Z ≠ 0` of
the morphism to the cubic is the locus where `z³` generates, that is, where `z` generates
(`WeierstrassCurve.projModelMapOfSections_preimage_basicOpen`). On it the affine coordinates
`X / Z` and `Y / Z` satisfy `(X / Z) z² = u x` as sections of `L ^ 2` and `(Y / Z) z³ = u y` as
sections of `L ^ 3`. Both have the form `r • s|_D = t|_D` for global sections `s` and `t`, so they
pull back along every morphism `g : Y ⟶ X`, in particular to a closed fibre, by
`AlgebraicGeometry.Scheme.Hom.pullbackSections_smul_map_eq_map`.

## Main results

* `TauCeti.AlgebraicGeometry.sectionRatio_weierstrassPoleCoordinates_zero_smul` and
  `TauCeti.AlgebraicGeometry.sectionRatio_weierstrassPoleCoordinates_one_smul`: the relations
  `(X / Z) z² = u x` and `(Y / Z) z³ = u y`.

## References

* N. M. Katz and B. Mazur, *Arithmetic Moduli of Elliptic Curves*, 2.2.
-/

public section

open CategoryTheory AlgebraicGeometry TauCeti
open AlgebraicGeometry.Scheme.Modules TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

namespace TauCeti.AlgebraicGeometry

variable {X : Scheme.{u}} (L : InvertibleSheaf X) (u : Γ(X, ⊤)) (z : Γ(L.obj, ⊤))
  (x : Γ(tensorPow L.obj 2, ⊤)) (y : Γ(tensorPow L.obj 3, ⊤))

/-- On the affine chart `Z ≠ 0`, the first coordinate ratio satisfies `(X/Z) z² = u x`
as an equality of sections of the second tensor power. -/
theorem sectionRatio_weierstrassPoleCoordinates_zero_smul :
    (L.objTensorPow 3).sectionRatio (weierstrassPoleCoordinates u z x y) 2 0 •
        (tensorPow L.obj 2).presheaf.map
          ((tensorPow L.obj 3).nonvanishingLocus (weierstrassPoleCoordinates u z x y 2)).leTop.op
          (tensorPowSection z 2) =
      (tensorPow L.obj 2).presheaf.map
        ((tensorPow L.obj 3).nonvanishingLocus (weierstrassPoleCoordinates u z x y 2)).leTop.op
        (u • x) := by
  set v := weierstrassPoleCoordinates u z x y
  set D := (tensorPow L.obj 3).nonvanishingLocus (v 2)
  -- On `D`, the restriction of `z` is a frame of `L`.
  let e := L.obj.presheaf.map D.leTop.op z
  have hD : D = L.obj.nonvanishingLocus z :=
    (congrArg (tensorPow L.obj 3).nonvanishingLocus (weierstrassPoleCoordinates_two u z x y)).trans
      (nonvanishingLocus_tensorPowSection z (by decide : 0 < 3))
  have he : D ≤ L.obj.nonvanishingLocus e := by
    rw [(nonvanishingLocus_map D.leTop z : L.obj.nonvanishingLocus e = _)]
    exact le_inf le_rfl hD.le
  have hepow (n : ℕ) (hn : 0 < n) : D ≤ (tensorPow L.obj n).nonvanishingLocus
      (tensorPowSection e n) := (nonvanishingLocus_tensorPowSection e hn).ge.trans' he
  obtain ⟨b, hb⟩ := surjective_smul_of_le_nonvanishingLocus (hepow 2 (by decide))
    ((tensorPow L.obj 2).presheaf.map D.leTop.op x)
  obtain ⟨d, hd⟩ := surjective_smul_of_le_nonvanishingLocus (hepow 3 (by decide))
    ((tensorPow L.obj 3).presheaf.map D.leTop.op y)
  have hframe :=
    map_weierstrassPoleCoordinates_of_frame L.obj u z x y e 1 b d (one_smul _ _) hb hd
  have h₀ : (tensorPow L.obj 3).presheaf.map D.leTop.op (v 0) =
      (X.presheaf.map D.leTop.op u * b) • tensorPowSection e 3 := by
    simpa only [Matrix.cons_val_zero, mul_one] using hframe 0
  have h₂ : (tensorPow L.obj 3).presheaf.map D.leTop.op (v 2) = tensorPowSection e 3 := by
    simpa only [Matrix.cons_val, one_pow, one_smul] using hframe 2
  have hr := (L.objTensorPow 3).sectionRatio_smul v 2 0
  rw [InvertibleSheaf.sectionOnNonvanishing_def, InvertibleSheaf.sectionOnNonvanishing_def, h₂,
    h₀] at hr
  rw [injective_smul_of_le_nonvanishingLocus (hepow 3 (by decide)) hr,
    map_tensorPowSection D.leTop z 2, AlgebraicGeometry.Scheme.Modules.map_smul, ← hb,
    smul_smul]

/-- On the affine chart `Z ≠ 0`, the second coordinate ratio satisfies `(Y/Z) z³ = u y`
as an equality of sections of the third tensor power. -/
theorem sectionRatio_weierstrassPoleCoordinates_one_smul :
    (L.objTensorPow 3).sectionRatio (weierstrassPoleCoordinates u z x y) 2 1 •
        (tensorPow L.obj 3).presheaf.map
          ((tensorPow L.obj 3).nonvanishingLocus (weierstrassPoleCoordinates u z x y 2)).leTop.op
          (tensorPowSection z 3) =
      (tensorPow L.obj 3).presheaf.map
        ((tensorPow L.obj 3).nonvanishingLocus (weierstrassPoleCoordinates u z x y 2)).leTop.op
        (u • y) := by
  -- The sections `z³` and `u • y` are the third and second coordinates themselves.
  have hr := (L.objTensorPow 3).sectionRatio_smul (weierstrassPoleCoordinates u z x y) 2 1
  rw [InvertibleSheaf.sectionOnNonvanishing_def, InvertibleSheaf.sectionOnNonvanishing_def] at hr
  exact (congrArg (fun t ↦ _ • (tensorPow L.obj 3).presheaf.map _ t)
    (weierstrassPoleCoordinates_two u z x y).symm).trans (hr.trans
      (congrArg ((tensorPow L.obj 3).presheaf.map _) (weierstrassPoleCoordinates_one u z x y)))

end TauCeti.AlgebraicGeometry

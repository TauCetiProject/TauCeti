/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicGeometry.Group.Affine
public import TauCeti.AlgebraicGeometry.GoodReduction.Subscheme
import TauCeti.AlgebraicGeometry.GoodReduction.Sections
import TauCeti.AlgebraicGeometry.GroupScheme.SectionValues

/-!
# Good reduction of a point of a group scheme and its inverse

Let `G` be a separated group scheme over an integral scheme `S`, for instance an abelian scheme, and
`P` a section of `G` with `P ^ 2 ≠ 1`. Let `i : Y ⟶ G` lie over a scheme-theoretically dominant
`j : T ⟶ S`, for instance the inclusion of the generic fibre, and let `a` and `b` be the points of
`Y` over `T` given by `P` and `P⁻¹`. The closed subscheme `{a} ⊔ {b}` of `Y` has good reduction at
`s` exactly when `P ^ 2` does not meet the unit section at `s`
(`TauCeti.GroupScheme.hasGoodReductionAt_ker_inf_ker_inv_iff`).

## References

* S. Bosch, W. Lütkebohmert, M. Raynaud, *Néron Models*, Ergebnisse der Mathematik und ihrer
  Grenzgebiete (3) 21, Springer, 1990, §2.5, pp. 55–56 (schematic closures over a Dedekind base).
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry MonObj

universe u

namespace TauCeti.GroupScheme

variable {S Y T : Scheme.{u}} {G : Over S} [GrpObj G] {i : Y ⟶ G.left} {j : T ⟶ S} {a b : T ⟶ Y}

/-- **Good reduction of `{P} ⊔ {P⁻¹}`.** Let `P` be a section of a separated group scheme `G` over
an integral scheme `S`, with `P ^ 2 ≠ 1`, and let `a` and `b` be points of `Y` over a
scheme-theoretically dominant `j : T ⟶ S` that extend to `P` and `P⁻¹`. The closed subscheme
`{a} ⊔ {b}` of `Y` has good reduction at `s` exactly when `P ^ 2` does not meet the unit section
at `s`. -/
theorem hasGoodReductionAt_ker_inf_ker_inv_iff [IsIntegral S] [IsSeparated G.hom]
    [IsSchemeTheoreticallyDominant j] {P : 𝟙_ (Over S) ⟶ G} (hP : P ^ 2 ≠ 1)
    (ha : a ≫ i = j ≫ P.left) (hb : b ≫ i = j ≫ P⁻¹.left)
    [LocallyOfFinitePresentation (((a.ker ⊓ b.ker).map i).subschemeι ≫ G.hom)] {s : S} :
    (a.ker ⊓ b.ker).HasGoodReductionAt G.hom i s ↔
      (P ^ 2).left s ≠ (1 : 𝟙_ (Over S) ⟶ G).left s := by
  have hne : P ≠ P⁻¹ := fun h ↦ hP (by rw [pow_two, mul_eq_one_iff_eq_inv, ← h])
  rw [ne_eq, ← left_apply_eq_inv_left_apply_iff]
  exact Scheme.IdealSheafData.hasGoodReductionAt_ker_inf_ker_iff (S := S) (Over.w P) (Over.w P⁻¹)
    (fun h ↦ hne (Over.OverMorphism.ext h)) ha hb

end TauCeti.GroupScheme

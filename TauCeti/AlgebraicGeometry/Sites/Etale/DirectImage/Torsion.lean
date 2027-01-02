/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Sites.Etale.DirectImage.FilteredColimit
public import TauCeti.AlgebraicGeometry.Sites.Etale.Torsion

/-!
# Reduction of geometric fibre comparison to bounded torsion

For a quasi-compact quasi-separated morphism, the class of abelian étale sheaves
for which the geometric fibre comparison is invertible is closed under filtered
colimits. A sheaf with torsion geometric stalks is the union of the kernels of
multiplication by `n!`. Consequently it suffices to prove the comparison for
sheaves killed by a single positive integer. The integer need not be invertible
on the base, and the sheaves need not be constructible.

This is the coefficient reduction for the stalk form of proper base change
(Stacks Project, §59.91).
-/

public section

open CategoryTheory Limits Preadditive

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y) {Ω : Type u} [Field Ω] [IsSepClosed Ω]
  (y : Spec (.of Ω) ⟶ Y) {p : Z ⟶ Spec (.of Ω)} {q : Z ⟶ X} (w : p ≫ y = q ≫ f)
  [QuasiCompact f] [QuasiSeparated f] [CompactSpace Z] [QuasiSeparatedSpace Z]

/-- For a sheaf with torsion geometric stalks, it suffices to check the fibre
comparison on its subsheaves killed by factorials. -/
theorem isIso_geometricFiberCohomologyMap_of_torsionSheaf
    (F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}) (n : ℕ)
    (hF : X.torsionSheaf F)
    (h : ∀ m : ℕ, IsIso (f.geometricFiberCohomologyMap y w (kernel (m.factorial • 𝟙 F)) n)) :
    IsIso (f.geometricFiberCohomologyMap y w F n) := by
  exact f.isIso_geometricFiberCohomologyMap_of_isColimit y w n
    ((X.torsionSheaf_iff_nonempty_isColimit F).mp hF).some h

/-- For a fixed square and degree, geometric fibre comparison for all torsion
sheaves is equivalent to comparison for all sheaves of bounded torsion. -/
theorem isIso_geometricFiberCohomologyMap_iff_isIso_of_isBoundedTorsion (n : ℕ) :
    (∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u},
      X.torsionSheaf F →
      IsIso (f.geometricFiberCohomologyMap y w F n)) ↔
    (∀ F : Sheaf X.smallEtaleTopology AddCommGrpCat.{u}, ObjectProperty.isBoundedTorsion _ F →
      IsIso (f.geometricFiberCohomologyMap y w F n)) := by
  constructor
  · intro h F hF
    exact h F (X.isBoundedTorsion_le_torsionSheaf F hF)
  · intro h F hF
    apply f.isIso_geometricFiberCohomologyMap_of_torsionSheaf y w F n hF
    intro m
    exact h _ (ObjectProperty.isKilledBy_le_isBoundedTorsion (Nat.factorial_ne_zero m) _
      (isKilledBy_kernel_nsmul_id F m.factorial))

end AlgebraicGeometry.Scheme.Hom

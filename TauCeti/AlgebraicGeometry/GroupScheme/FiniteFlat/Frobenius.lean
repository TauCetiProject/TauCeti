/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat

/-!
# Relative Frobenius of finite locally free commutative group schemes

Over a scheme `S` of characteristic `p`, the relative Frobenius `G ⟶ G^{(p)}` of a finite locally
free commutative group scheme `G` is a homomorphism to its base change along the absolute Frobenius
of `S`, and it is natural in `G`.

## References

* The Stacks Project, chapter Varieties, section Frobenii.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

variable {S : Scheme.{u}} (G : FiniteFlatCommGroupScheme S) {H : FiniteFlatCommGroupScheme S}
  (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- **The relative Frobenius `G ⟶ G^{(p)}`** of a finite locally free commutative group scheme over
a scheme of characteristic `p`. -/
noncomputable def relativeFrobenius : G ⟶ G.baseChange (S.frobenius p hS) :=
  homMk (S.relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) ≫
    eqToHom (G.grpMk_baseChange (S.frobenius p hS)).symm)

/-- The relative Frobenius of `G` is that of its underlying group scheme. -/
@[simp]
theorem relativeFrobenius_hom :
    (G.relativeFrobenius p hS).hom = S.relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) ≫
      eqToHom (G.grpMk_baseChange (S.frobenius p hS)).symm :=
  (rfl)

/-- Read on group objects, through `grpMk_baseChange`, the relative Frobenius of `G` is the relative
Frobenius of its underlying group scheme. -/
theorem relativeFrobenius_hom_comp_eqToHom :
    (G.relativeFrobenius p hS).hom ≫ eqToHom (G.grpMk_baseChange (S.frobenius p hS)) =
      S.relativeFrobeniusGrpHom p hS (Grp.mk G.toOver) := by
  rw [relativeFrobenius_hom, Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]

variable {G}

/-- Every homomorphism of finite locally free commutative group schemes commutes with the relative
Frobenius. -/
@[reassoc]
theorem relativeFrobenius_naturality (f : G ⟶ H) :
    f ≫ H.relativeFrobenius p hS =
      G.relativeFrobenius p hS ≫ (baseChangeFunctor (S.frobenius p hS)).map f := by
  ext1
  simp [Scheme.relativeFrobeniusGrpHom_naturality_assoc]

end TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme

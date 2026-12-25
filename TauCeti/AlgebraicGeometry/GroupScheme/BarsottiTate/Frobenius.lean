/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.GroupScheme.BarsottiTate.Hom
public import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Frobenius
import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Frobenius

/-!
# Relative Frobenius of Barsotti–Tate groups

Over a scheme `S` of characteristic `p`, the relative Frobenius homomorphisms of the levels of a
Barsotti–Tate group `G` form a homomorphism `G ⟶ G^{(p)}` to its base change along the absolute
Frobenius of `S`.

For the Barsotti–Tate group `A[p^∞]` of a commutative group scheme `A`, this homomorphism is the
restriction of the relative Frobenius of `A`.

## Main definitions

* `TauCeti.AlgebraicGeometry.BarsottiTate.relativeFrobenius`: the relative Frobenius
  `G ⟶ G^{(p)}`.

## Main statements

* `TauCeti.AlgebraicGeometry.BarsottiTate.Hom.comp_relativeFrobenius`: every homomorphism of
  Barsotti–Tate groups, of any two heights, commutes with it.
* `TauCeti.AlgebraicGeometry.BarsottiTate.ofTorsionMap_relativeFrobeniusCommGrpHom_comp`: the
  relative Frobenius of `A` restricts to that of `A[p^∞]`.

## References

* W. Messing, *The crystals associated to Barsotti–Tate groups*, Lecture Notes in Mathematics
  264, Springer, 1972, Chapter I.
-/

public section

open CategoryTheory AlgebraicGeometry
open TauCeti.GroupScheme

universe u

namespace TauCeti.AlgebraicGeometry.BarsottiTate

variable {S : Scheme.{u}} {p h : ℕ} [Fact p.Prime] (G : BarsottiTate S p h)
  {H : BarsottiTate S p h} (hS : (p : Γ(S, ⊤)) = 0)

/-- **The relative Frobenius `G ⟶ G^{(p)}` of a Barsotti–Tate group** over a scheme of
characteristic `p`, given on each level by the relative Frobenius of that level. -/
noncomputable def relativeFrobenius : G ⟶ G.baseChange (S.frobenius p hS) where
  level v := (G.level v).relativeFrobenius p hS
  transition_comp_level v :=
    FiniteFlatCommGroupScheme.relativeFrobenius_naturality p hS (G.transition v)

/-- The relative Frobenius of a Barsotti–Tate group is levelwise the relative Frobenius. -/
@[simp]
theorem relativeFrobenius_level (v : ℕ) :
    (G.relativeFrobenius hS).level v = (G.level v).relativeFrobenius p hS :=
  (rfl)

/-- Every homomorphism of Barsotti–Tate groups, of any two heights, commutes with the relative
Frobenius. -/
theorem Hom.comp_relativeFrobenius {h₁ h₂ : ℕ} {G : BarsottiTate S p h₁} {H : BarsottiTate S p h₂}
    (f : Hom G H) :
    f.comp (H.relativeFrobenius hS) =
      (G.relativeFrobenius hS).comp (f.baseChange (S.frobenius p hS)) :=
  Hom.ext <| funext fun v ↦ by
    rw [Hom.comp_level, Hom.comp_level, relativeFrobenius_level, relativeFrobenius_level,
      Hom.baseChange_level]
    exact FiniteFlatCommGroupScheme.relativeFrobenius_naturality p hS (f.level v)

variable {G} in
/-- The relative Frobenius is natural with respect to homomorphisms of Barsotti–Tate groups of one
height. -/
@[reassoc]
theorem relativeFrobenius_naturality (f : G ⟶ H) :
    f ≫ H.relativeFrobenius hS =
      G.relativeFrobenius hS ≫ (baseChangeFunctor (S.frobenius p hS)).map f :=
  Hom.comp_relativeFrobenius hS f

/-- **The relative Frobenius of `A` restricts to the relative Frobenius of `A[p^∞]`.** Here `D` is
any presentation of the Frobenius twist of `A`, and the twist of `A[p^∞]` is identified with
`D[p^∞]` by `ofTorsionBaseChangeIso`. -/
theorem ofTorsionMap_relativeFrobeniusCommGrpHom_comp {A D : CommGrp (Over S)}
    [∀ v, IsFinite ((A.torsionTower p).obj v).X.hom]
    [∀ v, Flat ((A.torsionTower p).obj v).X.hom]
    [∀ v, LocallyOfFinitePresentation ((A.torsionTower p).obj v).X.hom]
    [∀ v, IsFinite ((D.torsionTower p).obj v).X.hom]
    [∀ v, Flat ((D.torsionTower p).obj v).X.hom]
    [∀ v, LocallyOfFinitePresentation ((D.torsionTower p).obj v).X.hom]
    (hA : ∀ v s, ((A.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))
    (hD : ∀ v s, ((D.torsionTower p).obj v).X.hom.finrank s = p ^ (h * v))
    (e : (Over.pullback (S.frobenius p hS)).mapCommGrp.obj A ≅ D) :
    ofTorsionMap hA hD (S.relativeFrobeniusCommGrpHom p hS A ≫ e.hom) =
      (ofTorsion A p h hA).relativeFrobenius hS ≫
        (ofTorsionBaseChangeIso hA (S.frobenius p hS) hD e).hom := by
  refine hom_ext fun v ↦ FiniteFlatCommGroupScheme.hom_ext _ _ <| Grp.hom_ext _ _ ?_
  rw [comp_level, FiniteFlatCommGroupScheme.comp_hom, relativeFrobenius_level]
  refine Eq.trans ?_ (Grp.comp_hom_hom _ _).symm
  rw [ofTorsionMap_level_hom_hom_hom, torsionMap_comp, torsionMap_relativeFrobeniusCommGrpHom,
    ofTorsionBaseChangeIso_hom_level_hom_hom_hom]
  -- the group object of the level `v` of `A[p^∞]` is `A[p ^ v]` (`grpMk_ofTorsion_level`), so the
  -- Frobenius of the level is that of `A[p ^ v]`
  have hF := congrArg (fun i ↦ i.hom.hom)
    (((ofTorsion A p h hA).level v).relativeFrobenius_hom_comp_eqToHom p hS)
  rw [Grp.comp_hom_hom] at hF
  -- reassociate by terms: the two presentations of the level agree only up to defeq
  exact (Category.assoc _ _ _).trans ((hF.symm =≫ _).trans (Category.assoc _ _ _))

end TauCeti.AlgebraicGeometry.BarsottiTate

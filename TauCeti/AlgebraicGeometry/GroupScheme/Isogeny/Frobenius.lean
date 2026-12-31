/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.Frobenius.Smooth

/-!
# The relative Frobenius of a smooth group scheme is an isogeny

Let `S` be a scheme of characteristic `p` and `G` a smooth group scheme over `S`, not necessarily
commutative. The relative Frobenius `G ⟶ G^{(p)}` is an isogeny, that is, finite, flat and
surjective, and if `G` is smooth of relative dimension `g`, then its degree is `p ^ g`.

## Main results

* `TauCeti.GroupScheme.isIsogeny_relativeFrobeniusGrpHom`: the relative Frobenius of a smooth group
  scheme is an isogeny.
* `TauCeti.GroupScheme.isogenyOfDegree_relativeFrobeniusGrpHom`: its degree is `p ^ g` in relative
  dimension `g`.
* `TauCeti.GroupScheme.isIsogeny_relativeFrobeniusCommGrpHom` and
  `TauCeti.GroupScheme.isogenyOfDegree_relativeFrobeniusCommGrpHom`: the same for the relative
  Frobenius as a homomorphism of commutative group schemes.

## References

* The Stacks Project, [Tag 0CC6](https://stacks.math.columbia.edu/tag/0CC6), for the rank of the
  relative Frobenius of a smooth morphism.
-/

public section

open CategoryTheory AlgebraicGeometry

universe u

namespace TauCeti.GroupScheme

variable {S : Scheme.{u}}

section Grp

variable (G : Grp (Over S)) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- **The relative Frobenius of a smooth group scheme is an isogeny**: it is finite, flat and
surjective. -/
theorem isIsogeny_relativeFrobeniusGrpHom [Smooth G.X.hom] :
    IsIsogeny (S.relativeFrobeniusGrpHom p hS G) := by
  rw [isIsogeny_iff, Scheme.relativeFrobeniusGrpHom_hom_hom_left]
  -- the underlying scheme of the target `(Over.pullback _).mapGrp.obj G` is the Frobenius twist
  -- `pullback G.X.hom (S.frobenius p hS)`, by unfolding `mapGrp` and `Over.pullback`
  exact ⟨Scheme.Hom.isFinite_relativeFrobenius G.X.hom p hS,
    Scheme.Hom.flat_relativeFrobenius_of_smooth G.X.hom hS,
    (Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius G.X.hom p hS).surjective⟩

/-- **The degree of the relative Frobenius.** The relative Frobenius of a group scheme which is
smooth of relative dimension `g` is an isogeny of degree `p ^ g`. -/
theorem isogenyOfDegree_relativeFrobeniusGrpHom (g : ℕ) [SmoothOfRelativeDimension g G.X.hom] :
    IsogenyOfDegree (S.relativeFrobeniusGrpHom p hS G) (p ^ g) := by
  have := SmoothOfRelativeDimension.smooth g G.X.hom
  have hF := isIsogeny_relativeFrobeniusGrpHom G p hS
  have := hF.isFinite
  have := hF.flat
  refine ⟨hF, fun s ↦ ?_⟩
  rw [degree_eq_finrank]
  -- as above, the target is the Frobenius twist by unfolding `mapGrp` and `Over.pullback`
  exact (congrFun (congrArg Scheme.Hom.finrank
    (Scheme.relativeFrobeniusGrpHom_hom_hom_left S p hS G)) _).trans
      (congrFun (Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension G.X.hom hS g) _)

end Grp

section CommGrp

variable (A : CommGrp (Over S)) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The relative Frobenius of a smooth commutative group scheme is an isogeny: it is finite, flat
and surjective. -/
theorem isIsogeny_relativeFrobeniusCommGrpHom [Smooth A.X.hom] :
    IsIsogeny (S.relativeFrobeniusCommGrpHom p hS A).hom := by
  rw [Scheme.relativeFrobeniusCommGrpHom_hom]
  -- the group scheme underlying `(Over.pullback _).mapCommGrp.obj A` is
  -- `(Over.pullback _).mapGrp.obj A.toGrp`, by unfolding `mapCommGrp`
  exact isIsogeny_relativeFrobeniusGrpHom A.toGrp p hS

/-- The relative Frobenius of a commutative group scheme which is smooth of relative dimension `g`
is an isogeny of degree `p ^ g`. -/
theorem isogenyOfDegree_relativeFrobeniusCommGrpHom (g : ℕ) [SmoothOfRelativeDimension g A.X.hom] :
    IsogenyOfDegree (S.relativeFrobeniusCommGrpHom p hS A).hom (p ^ g) := by
  rw [Scheme.relativeFrobeniusCommGrpHom_hom]
  -- as above, the underlying group scheme of the target is found by unfolding `mapCommGrp`
  exact isogenyOfDegree_relativeFrobeniusGrpHom A.toGrp p hS g

end CommGrp

end TauCeti.GroupScheme

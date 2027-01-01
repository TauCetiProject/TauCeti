/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.Frobenius.Relative
public import TauCeti.AlgebraicGeometry.GroupScheme.Degree
import TauCeti.AlgebraicGeometry.Frobenius.Smooth
import TauCeti.AlgebraicGeometry.GroupScheme.FiniteFlat.Frobenius

/-!
# The relative Frobenius of a smooth group scheme is an isogeny

Let `S` be a scheme of characteristic `p` and `G` a smooth group scheme over `S`, not necessarily
commutative. The relative Frobenius `G ⟶ G^{(p)}` is an isogeny, that is, finite, flat and
surjective, and if `G` is smooth of relative dimension `g`, then its degree is `p ^ g`.

If `G` is commutative, smooth or not, and the kernel of the relative Frobenius is finite locally
free, then the kernel is killed by `p`, since its own relative Frobenius is trivial. This applies to
every smooth `G`, and also, for instance, to `α_p`.

## Main results

* `CategoryTheory.Grp.isIsogeny_relativeFrobeniusGrpHom`: the relative Frobenius of a smooth group
  scheme is an isogeny.
* `CategoryTheory.Grp.isogenyOfDegree_relativeFrobeniusGrpHom`: its degree is `p ^ g` in relative
  dimension `g`.
* `CategoryTheory.CommGrp.isIsogeny_relativeFrobeniusCommGrpHom` and
  `CategoryTheory.CommGrp.isogenyOfDegree_relativeFrobeniusCommGrpHom`: the same for the relative
  Frobenius as a homomorphism of commutative group schemes.
* `CategoryTheory.CommGrp.kernel_ι_relativeFrobeniusCommGrpHom_pow_eq_one`: a finite locally free
  Frobenius kernel is killed by `p`.

## References

* The Stacks Project, [Tag 0CC6](https://stacks.math.columbia.edu/tag/0CC6), for the rank of the
  relative Frobenius of a smooth morphism.
-/

public section

open CategoryTheory Limits AlgebraicGeometry TauCeti.GroupScheme
open scoped CategoryTheory.MonObj

universe u

variable {S : Scheme.{u}}

namespace CategoryTheory.Grp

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
  have hF := G.isIsogeny_relativeFrobeniusGrpHom p hS
  have := hF.isFinite
  have := hF.flat
  refine ⟨hF, fun s ↦ ?_⟩
  rw [degree_eq_finrank]
  -- as above, the target is the Frobenius twist by unfolding `mapGrp` and `Over.pullback`
  exact (congrFun (congrArg Scheme.Hom.finrank
    (Scheme.relativeFrobeniusGrpHom_hom_hom_left S p hS G)) _).trans
      (congrFun (Scheme.Hom.finrank_relativeFrobenius_of_smoothOfRelativeDimension G.X.hom hS g) _)

end CategoryTheory.Grp

namespace CategoryTheory.CommGrp

variable (A : CommGrp (Over S)) (p : ℕ) [Fact p.Prime] (hS : (p : Γ(S, ⊤)) = 0)

/-- The relative Frobenius of a smooth commutative group scheme is an isogeny: it is finite, flat
and surjective. -/
theorem isIsogeny_relativeFrobeniusCommGrpHom [Smooth A.X.hom] :
    IsIsogeny (S.relativeFrobeniusCommGrpHom p hS A).hom := by
  rw [Scheme.relativeFrobeniusCommGrpHom_hom]
  -- the group scheme underlying `(Over.pullback _).mapCommGrp.obj A` is
  -- `(Over.pullback _).mapGrp.obj A.toGrp`, by unfolding `mapCommGrp`
  exact A.toGrp.isIsogeny_relativeFrobeniusGrpHom p hS

/-- The relative Frobenius of a commutative group scheme which is smooth of relative dimension `g`
is an isogeny of degree `p ^ g`. -/
theorem isogenyOfDegree_relativeFrobeniusCommGrpHom (g : ℕ) [SmoothOfRelativeDimension g A.X.hom] :
    IsogenyOfDegree (S.relativeFrobeniusCommGrpHom p hS A).hom (p ^ g) := by
  rw [Scheme.relativeFrobeniusCommGrpHom_hom]
  -- as above, the underlying group scheme of the target is found by unfolding `mapCommGrp`
  exact A.toGrp.isogenyOfDegree_relativeFrobeniusGrpHom p hS g

/-! The relative Frobenius of a smooth commutative group scheme is finite locally free and
surjective; smoothness is only needed for flatness. These instances make the results on faithfully
flat homomorphisms and on finite locally free kernels apply to it. -/

/-- The relative Frobenius of a commutative group scheme which is locally of finite type is
finite. -/
instance isFinite_relativeFrobeniusCommGrpHom_left [LocallyOfFiniteType A.X.hom] :
    IsFinite (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left := by
  rw [Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left]
  exact Scheme.Hom.isFinite_relativeFrobenius A.X.hom p hS

/-- The relative Frobenius of a smooth commutative group scheme is flat. -/
instance flat_relativeFrobeniusCommGrpHom_left [Smooth A.X.hom] :
    Flat (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left :=
  (A.isIsogeny_relativeFrobeniusCommGrpHom p hS).flat

/-- The relative Frobenius of a commutative group scheme is surjective. -/
instance surjective_relativeFrobeniusCommGrpHom_left :
    Surjective (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left := by
  rw [Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left]
  exact (Scheme.Hom.isUniversalHomeomorphism_relativeFrobenius A.X.hom p hS).surjective

/-- The relative Frobenius of a commutative group scheme which is locally of finite presentation is
locally of finite presentation. -/
instance locallyOfFinitePresentation_relativeFrobeniusCommGrpHom_left
    [LocallyOfFinitePresentation A.X.hom] :
    LocallyOfFinitePresentation (S.relativeFrobeniusCommGrpHom p hS A).hom.hom.hom.left := by
  rw [Scheme.relativeFrobeniusCommGrpHom_hom_hom_hom_left]
  exact Scheme.Hom.locallyOfFinitePresentation_relativeFrobenius A.X.hom p hS

/-- **The Frobenius kernel is killed by `p`.** If the kernel of the relative Frobenius of a
commutative group scheme is finite locally free, for instance if the group scheme is smooth, then it
is killed by `p`. -/
theorem kernel_ι_relativeFrobeniusCommGrpHom_pow_eq_one
    [IsFinite (kernel (S.relativeFrobeniusCommGrpHom p hS A).hom).X.hom]
    [Flat (kernel (S.relativeFrobeniusCommGrpHom p hS A).hom).X.hom]
    [LocallyOfFinitePresentation (kernel (S.relativeFrobeniusCommGrpHom p hS A).hom).X.hom] :
    (kernel.ι (S.relativeFrobeniusCommGrpHom p hS A).hom).hom.hom ^ p = 1 := by
  let F := (S.relativeFrobeniusCommGrpHom p hS A).hom
  -- The relative Frobenius of the kernel is trivial, since that of `A` is trivial on it.
  have h0 : S.relativeFrobeniusGrpHom p hS (kernel F) = 0 := by
    refine Scheme.relativeFrobeniusGrpHom_eq_zero_of_mono (kernel.ι F) ?_
    rw [← Scheme.relativeFrobeniusCommGrpHom_hom]
    -- the group scheme underlying the Frobenius twist of `A`, the target of `F`, is the Frobenius
    -- twist of `A.toGrp`, by unfolding `mapCommGrp`
    exact kernel.condition F
  refine TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.kernel_ι_pow_eq_one_of_ofGrp F ?_
  refine (TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.ofGrp
    (kernel F)).pow_eq_one_of_relativeFrobeniusGrpHom_eq_zero (hS := hS) ?_ _
  rwa [TauCeti.AlgebraicGeometry.FiniteFlatCommGroupScheme.grpMk_ofGrp]

end CategoryTheory.CommGrp

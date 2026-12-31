/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Points.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Verschiebung
import TauCeti.Algebra.Module.Torsion.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Degree

/-!
# The Verschiebung of an abelian variety and its points of order `p`

Let `A` be an abelian variety of dimension `g` over a field `K` of characteristic `p`. The relative
Frobenius `F : A ⟶ A^{(p)}` has degree `p ^ g` and `[p] = F ≫ V` has degree `p ^ (2g)`, so the
Verschiebung `V : A^{(p)} ⟶ A` has degree `p ^ g`. Since `F` is injective on points with values in a
field, it embeds the points of `A` killed by `p` into the kernel of `V`. So there are at most
`p ^ g` of them over any field, although the group scheme `A[p]` has order `p ^ (2g)`. In
characteristic different from `p` there are `p ^ (2g)` over a separably closed field
(`AbelianVariety.natCard_torsionBy_geometricPoints_of_dim_eq`).

## Main results

* `AbelianVariety.isogenyOfDegree_verschiebung_of_dim_eq`: the Verschiebung is an isogeny of degree
  `p ^ g`.
* `AbelianVariety.natCard_torsionBy_points_le_of_charP`: `A(Ω)[p]` has at most `p ^ g` elements for
  every field `Ω` over `K`.

## References

* D. Mumford, *Abelian Varieties*, §15.
* J. S. Milne, *Abelian Varieties* (2008), Chapter I, §7.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

variable {g : ℕ} (hg : A.dim = g) (p : ℕ) [Fact p.Prime] [CharP K p]

include hg

omit [CharP K p] in
/-- Multiplication by `p` has degree `p ^ g * p ^ g`, in the form used for the Verschiebung. -/
private theorem isogenyOfDegree_natCast_prime :
    GroupScheme.IsogenyOfDegree (p : CategoryTheory.End (CommGrp.mk A.toOver)).asHom.hom
      (p ^ g * p ^ g) := by
  simpa [two_mul, pow_add] using
    A.isogenyOfDegree_intCast_of_dim_eq hg (Int.natCast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

/-- **The Verschiebung of an abelian variety of dimension `g` has degree `p ^ g`.** -/
theorem isogenyOfDegree_verschiebung_of_dim_eq :
    GroupScheme.IsogenyOfDegree (GroupScheme.verschiebung (CommGrp.mk A.toOver) p
      (Scheme.natCast_spec_eq_zero (.of K))).hom (p ^ g) :=
  have : SmoothOfRelativeDimension g (CommGrp.mk A.toOver).X.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hg
  GroupScheme.isogenyOfDegree_verschiebung _ g (A.isogenyOfDegree_natCast_prime hg p)

/-- **In characteristic `p` there are at most `p ^ g` points of order dividing `p`.** Let `A` be an
abelian variety of dimension `g` over a field of characteristic `p`. For every field `Ω` over `K`
the group `A(Ω)[p]`, which is finite (`AbelianVariety.finite_torsionBy_points`), has at most
`p ^ g` elements, although `[p]` has degree `p ^ (2g)`. -/
theorem natCard_torsionBy_points_le_of_charP (Ω : Type u) [Field Ω] [Algebra K Ω] :
    Nat.card (AddSubgroup.torsionBy (A.Points Ω) (p : ℤ)) ≤ p ^ g := by
  have : SmoothOfRelativeDimension g (CommGrp.mk A.toOver).X.hom :=
    smoothOfRelativeDimension_of_topologicalKrullDim_eq A.toOver.hom hg
  have hle := GroupScheme.natCard_ker_zpowGroupHom_le_of_isogenyOfDegree
    (Scheme.natCast_spec_eq_zero (.of K)) g (A.isogenyOfDegree_natCast_prime hg p)
    (Spec.map (CommRingCat.ofHom (algebraMap K Ω)))
  rw [ker_zpowGroupHom_eq_torsionBy] at hle
  -- `A.Points Ω` is the additive group of the points of `A` above `Spec Ω ⟶ Spec K`
  exact hle

end TauCeti.AlgebraicGeometry.AbelianVariety

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Dimension
import TauCeti.AlgebraicGeometry.AbelianVariety.Projectivity
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.Basic
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Finite
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem

/-!
# Multiplication by a nonzero integer is an isogeny

Let `A` be an abelian variety over a field `K`. Multiplication by every nonzero integer `n` on `A`
is an isogeny, in every characteristic of `K`. Choose an ample line-bundle class `c` on `A`
(`TauCeti.AlgebraicGeometry.AbelianVariety.exists_isAmple`). By the theorem of the cube, `[n]`
pulls back `c · (1^* c) ^ (n² - 1)`, where `1^* c` is the pullback of `c` along the constant map
through the zero section, to `c ^ (n(n+1)/2) · (ι^* c) ^ (n(n-1)/2)` with `ι` the inversion. Both
exponents are nonnegative and not both zero, so this class is ample, and a proper morphism along
which some class pulls back to an ample class is finite. Multiplication by `n` is an
endomorphism, so finiteness makes it an isogeny.

When `n` is nonzero in `K` this also follows from the tangent space
(`TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy_of_ne_zero`). The point here is the
characteristic `p` of `K`, where multiplication by `p` acts as zero on the tangent space.

Consequently, the scheme-theoretic `n`-torsion `A[n]`, the kernel of `[n]`, is finite over `K` for
every nonzero `n`, and multiplication by a nonzero integer is the zero homomorphism exactly on
abelian varieties of dimension zero. Further consequences, that homomorphism groups are torsion-free and
that torsion detects divisibility, are in `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Torsion`
and `TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Divisibility`.

## Main results

* `TauCeti.AlgebraicGeometry.AbelianVariety.isIsogeny_mulBy`: multiplication by every nonzero
  integer is an isogeny on every abelian variety.
* `TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_torsion_hom`: for `n ≠ 0`, `A[n]` is finite
  over `K`.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_ne_one`: in positive dimension it is not the
  zero homomorphism.
* `TauCeti.AlgebraicGeometry.AbelianVariety.mulBy_eq_one_iff_dim_eq_zero`: for `n ≠ 0`,
  multiplication by `n` is zero exactly on abelian varieties of dimension zero.

## References

* [Stacks Project, Tag 0BFG](https://stacks.math.columbia.edu/tag/0BFG).
* D. Mumford, *Abelian Varieties*, §4, Application 2 and §6, Application 2.
* J. S. Milne, *Abelian Varieties* (2008), Theorem 7.2.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- **Multiplication by a nonzero integer on an abelian variety is an isogeny**, over every field
and in every characteristic, including multiplication by the characteristic itself. -/
theorem isIsogeny_mulBy (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0) :
    IsIsogeny (mulBy A n) := by
  obtain ⟨c, hc⟩ := A.exists_isAmple
  have : IsFinite (Hom.toSchemeHom (mulBy A n)) := by
    rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id]
    exact LineBundleClass.isFinite_zpow_id_left_of_isAmple hc
      (LineBundleClass.cubeClass_eq_one c) hn
  exact isIsogeny_of_isFinite _ le_rfl

/-- **The `n`-torsion is finite** for every nonzero integer `n`, in every characteristic of `K`:
`A[n]` is the kernel of the isogeny `[n]`, the base change of a finite morphism along the zero
section. -/
theorem isFinite_torsion_hom (A : AbelianVariety K) {n : ℤ} (hn : n ≠ 0) :
    IsFinite (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom := by
  have := (isIsogeny_mulBy A hn).isFinite
  rw [GroupScheme.torsion_eq_kernel]
  refine MorphismProperty.of_isPullback (GroupScheme.isPullback_kernel_left _) ?_
  rw [forget₂Grp_map_intCast, Grp.ofHom_hom_hom]
  exact ‹IsFinite (Hom.toSchemeHom (mulBy A n))›

/-- On an abelian variety of nonzero dimension, multiplication by a nonzero integer is not the
zero homomorphism, written `1`: it is an isogeny, which the zero homomorphism is not in positive
dimension. -/
theorem mulBy_ne_one {A : AbelianVariety K} (hA : A.dim ≠ 0) {n : ℤ} (hn : n ≠ 0) :
    mulBy A n ≠ 1 := fun h ↦
  not_isIsogeny_one hA (h ▸ isIsogeny_mulBy A hn)

/-- Multiplication by a nonzero integer on an abelian variety is the zero homomorphism, written
`1`, exactly when the abelian variety has dimension zero. -/
theorem mulBy_eq_one_iff_dim_eq_zero {A : AbelianVariety K} {n : ℤ} (hn : n ≠ 0) :
    mulBy A n = 1 ↔ A.dim = 0 :=
  ⟨fun h ↦ not_not.mp fun hA ↦ mulBy_ne_one hA hn h,
    fun h ↦ ((isZero_iff_dim_eq_zero A).mpr h).eq_of_src _ _⟩

end TauCeti.AlgebraicGeometry.AbelianVariety

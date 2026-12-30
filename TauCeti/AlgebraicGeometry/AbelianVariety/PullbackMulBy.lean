/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Pullback
import TauCeti.AlgebraicGeometry.LineBundle.Cube.Theorem
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# Pullback of line bundles along multiplication by an integer on an abelian variety

Let `A` be an abelian variety over a field and `c` a line-bundle class on `A`. By the theorem of
the cube, multiplication by an integer `n` pulls `c` back to
`c ^ (n(n+1)/2) · ([-1]^* c) ^ (n(n-1)/2)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_toSchemeHom_mulBy`). If `c` is symmetric, that
is `[-1]^* c = c`, this is `c ^ (n²)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_toSchemeHom_mulBy_of_symmetric`).

These are the formulas for group schemes in `TauCeti.AlgebraicGeometry.LineBundle.Cube.Pullback`.
Over a field their hypotheses are automatic: the cube class of `c` is trivial by the theorem of the
cube, and so is the pullback of `c` along the zero section, as `Spec K` has no nontrivial line
bundles.

## References

* D. Mumford, *Abelian Varieties*, §6, Corollary 3.
* J. S. Milne, *Abelian Varieties* (2022), Corollary 6.6.
-/

public section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open LineBundleClass

universe u

variable {K : Type u} [Field K]

/-- A line-bundle class on an abelian variety is trivial along the zero section. -/
private lemma pullback_one_left_eq_one (A : AbelianVariety K) (c : LineBundleClass A.toScheme) :
    pullback η[A.toOver].left c = 1 :=
  Subsingleton.elim (α := LineBundleClass (Spec (.of K))) _ _

/-- **Pullback along multiplication by an integer.** For a line-bundle class `c` on an abelian
variety and an integer `n`, `[n]^* c = c ^ (n(n+1)/2) · ([-1]^* c) ^ (n(n-1)/2)`. -/
theorem pullback_toSchemeHom_mulBy (A : AbelianVariety K) (c : LineBundleClass A.toScheme)
    (n : ℤ) :
    pullback (Hom.toSchemeHom (mulBy A n)) c =
      c ^ (n * (n + 1) / 2) * pullback ι[A.toOver].left c ^ (n * (n - 1) / 2) := by
  rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id,
    pullback_zpow_of_cubeClass_eq_one_of_unit_eq_one (cubeClass_eq_one c)
      (pullback_one_left_eq_one A c), pullback_inv_point, Over.id_left, pullback_id, pullback_id]

/-- **Multiplication by `n` pulls a symmetric class back to its `n²`-th power.** If a line-bundle
class `c` on an abelian variety satisfies `[-1]^* c = c`, then `[n]^* c = c ^ (n²)` for every
integer `n`. -/
theorem pullback_toSchemeHom_mulBy_of_symmetric (A : AbelianVariety K)
    {c : LineBundleClass A.toScheme} (hc : pullback ι[A.toOver].left c = c) (n : ℤ) :
    pullback (Hom.toSchemeHom (mulBy A n)) c = c ^ (n ^ 2) := by
  rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id,
    pullback_zpow_of_cubeClass_eq_one_of_symmetric (cubeClass_eq_one c)
      (pullback_one_left_eq_one A c) hc, Over.id_left, pullback_id]

end TauCeti.AlgebraicGeometry.AbelianVariety

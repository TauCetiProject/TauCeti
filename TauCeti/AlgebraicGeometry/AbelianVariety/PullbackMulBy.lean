/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Functoriality
import TauCeti.AlgebraicGeometry.AbelianScheme.Cube
import TauCeti.AlgebraicGeometry.LineBundle.LocalRing
import TauCeti.AlgebraicGeometry.LineBundle.Pairing.Basic

/-!
# Pullback of line bundles along multiplication by an integer on an abelian variety

Let `A` be an abelian variety over a field and `c` a line-bundle class on `A`. By the theorem of
the cube, multiplication by an integer `n` pulls `c` back to
`c ^ (n(n+1)/2) · ([-1]^* c) ^ (n(n-1)/2)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_toSchemeHom_mulBy`). If `c` is symmetric, that
is `[-1]^* c = c`, this is `c ^ (n²)`
(`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_toSchemeHom_mulBy_of_symmetric`). If `c` is
antisymmetric, that is `[-1]^* c = c⁻¹`, this is `c ^ n`
(`TauCeti.AlgebraicGeometry.AbelianVariety.pullback_toSchemeHom_mulBy_of_antisymmetric`).

These are the formulas for abelian schemes in `TauCeti.AlgebraicGeometry.AbelianScheme.Cube`. Over
a field their hypothesis is automatic: the pullback of `c` along the zero section is trivial, as
`Spec K` has no nontrivial line bundles.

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

/-- **Pullback along multiplication by an integer.** For a line-bundle class `c` on an abelian
variety and an integer `n`, `[n]^* c = c ^ (n(n+1)/2) · ([-1]^* c) ^ (n(n-1)/2)`. -/
theorem pullback_toSchemeHom_mulBy (A : AbelianVariety K) (c : LineBundleClass A.toScheme)
    (n : ℤ) :
    pullback (Hom.toSchemeHom (mulBy A n)) c =
      c ^ (n * (n + 1) / 2) * pullback ι[A.toOver].left c ^ (n * (n - 1) / 2) := by
  -- `ofAbelianVariety A` has the same underlying scheme over `Spec K` and group law as `A`.
  have h := (AbelianScheme.ofAbelianVariety A).pullback_mulBy_left (c := c)
    (pullback_one_left_eq_one (G := A.toOver) c) n
  rwa [← AbelianScheme.toOverHom_mulBy_toAbelianVariety] at h

/-- **Multiplication by `n` pulls a symmetric class back to its `n²`-th power.** If a line-bundle
class `c` on an abelian variety satisfies `[-1]^* c = c`, then `[n]^* c = c ^ (n²)` for every
integer `n`. -/
theorem pullback_toSchemeHom_mulBy_of_symmetric (A : AbelianVariety K)
    {c : LineBundleClass A.toScheme} (hc : pullback ι[A.toOver].left c = c) (n : ℤ) :
    pullback (Hom.toSchemeHom (mulBy A n)) c = c ^ (n ^ 2) := by
  -- `ofAbelianVariety A` has the same underlying scheme over `Spec K` and group law as `A`.
  have h := (AbelianScheme.ofAbelianVariety A).pullback_mulBy_left_of_symmetric (c := c)
    (pullback_one_left_eq_one (G := A.toOver) c) hc n
  rwa [← AbelianScheme.toOverHom_mulBy_toAbelianVariety] at h

/-- **Multiplication by `n` pulls an antisymmetric class back to its `n`-th power.** If a
line-bundle class `c` on an abelian variety satisfies `[-1]^* c = c⁻¹`, then `[n]^* c = c ^ n` for
every integer `n`. -/
theorem pullback_toSchemeHom_mulBy_of_antisymmetric (A : AbelianVariety K)
    {c : LineBundleClass A.toScheme} (hc : pullback ι[A.toOver].left c = c⁻¹) (n : ℤ) :
    pullback (Hom.toSchemeHom (mulBy A n)) c = c ^ n := by
  rw [Hom.toSchemeHom, mulBy_eq_zpow, toOverHom_zpow, Hom.toOverHom_id,
    pullback_zpow_of_cubeClass_eq_one_of_antisymmetric (cubeClass_eq_one c)
      (pullback_one_left_eq_one (G := A.toOver) c) hc, Over.id_left, pullback_id]

end TauCeti.AlgebraicGeometry.AbelianVariety

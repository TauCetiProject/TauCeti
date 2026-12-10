/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Mumford.Kernel
public import TauCeti.AlgebraicGeometry.LineBundle.LocalRing

/-!
# The Néron–Severi group of an abelian variety

For an abelian variety `A` over a field `K`, `Pic⁰(A)` is the kernel of `L ↦ φ_L`, equivalently
the kernel of the normalized Mumford correspondence
`TauCeti.GroupScheme.mumfordClass A.toOver : Pic(A) → Pic(A × A)`
(`TauCeti.GroupScheme.mem_ker_mumfordClass_iff_forall_mumfordPicardMap_app_eq_one`). Since every
line bundle on `Spec K` is trivial, it consists of the classes with `m^*c = p₁^*c · p₂^*c`
(`AbelianVariety.mem_picZero_iff`). Over an algebraically closed field this is equivalent to
Mumford's definition of `Pic⁰` by `T_x^*L ≅ L` for all closed points `x` (Mumford, §8), and these
are the classes algebraically equivalent to zero (Mumford, §8). Over a general field the condition
must be imposed on all `T`-points `x : T ⟶ A`, as in the characterization by `φ_L` above, not only
on `K`-points.

The Néron–Severi group `AbelianVariety.NeronSeveri A` is the quotient `Pic(A) / Pic⁰(A)`, that is,
`TauCeti.GroupScheme.MumfordQuotient A.toOver`. Its API (the class map, the criterion for two
classes to agree, the injective Mumford class, pullback along homomorphisms and base change) is that
of `TauCeti.GroupScheme.MumfordQuotient`.

For a general monoid scheme the kernel of the Mumford correspondence can differ from the subgroup
of algebraically trivial classes, which is why the names `picZero` and `NeronSeveri` are reserved
for abelian varieties.

## References

* D. Mumford, *Abelian Varieties*, §8, the definition of `Pic⁰` and Theorem 1 there.
* J. S. Milne, *Abelian Varieties* (2022 revision), Corollary 12.8.
* B. Conrad, *Polarizations*, the discussion of the `Pic⁰` kernel, p. 8.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonObj
open AlgebraicGeometry

universe u

namespace TauCeti.AlgebraicGeometry.AbelianVariety

variable {K : Type u} [Field K]

/-- The subgroup `Pic⁰(A)` of the Picard group of an abelian variety `A`: the kernel of the
normalized Mumford correspondence, equivalently of `L ↦ φ_L`. -/
noncomputable abbrev picZero (A : AbelianVariety K) : Subgroup (LineBundleClass A.toScheme) :=
  (GroupScheme.mumfordClass A.toOver).ker

/-- A class `c` on an abelian variety lies in `Pic⁰` exactly when `m^*c = p₁^*c · p₂^*c` on
`A × A`. -/
theorem mem_picZero_iff (A : AbelianVariety K) {c : LineBundleClass A.toScheme} :
    c ∈ A.picZero ↔ LineBundleClass.pullback μ[A.toOver].left c =
      LineBundleClass.pullback (fst A.toOver A.toOver).left c *
        LineBundleClass.pullback (snd A.toOver A.toOver).left c :=
  GroupScheme.mem_ker_mumfordClass_iff_of_subsingleton

/-- The **Néron–Severi group** `Pic(A) / Pic⁰(A)` of an abelian variety `A`. -/
noncomputable abbrev NeronSeveri (A : AbelianVariety K) : Type (u + 1) :=
  GroupScheme.MumfordQuotient A.toOver

end TauCeti.AlgebraicGeometry.AbelianVariety

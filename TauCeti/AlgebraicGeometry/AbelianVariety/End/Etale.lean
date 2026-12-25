/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Basic
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Etale
import TauCeti.AlgebraicGeometry.AbelianVariety.DimensionZero
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Ramification
import TauCeti.AlgebraicGeometry.AbelianVariety.Isogeny.Ample
import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
import TauCeti.AlgebraicGeometry.GroupScheme.Multiplication.Etale

/-!
# Prime-to-characteristic multiplication on abelian varieties

For an abelian variety `A` over a field `K` and an integer `n` that is nonzero in `K`,
multiplication by `n` is étale, and the scheme-theoretic `n`-torsion `A[n]`, the fibre of `[n]`
over the zero section, is finite étale over `K`. Étaleness holds for every smooth commutative
group scheme over a field (`TauCeti.GroupScheme.etale_zpow_id_left_of_intCast_ne_zero`);
finiteness of `A[n]` holds for every nonzero `n`
(`TauCeti.AlgebraicGeometry.AbelianVariety.isFinite_torsion_hom`).

When `n` vanishes in `K` and `A` has positive dimension, `[n]` is not even formally unramified
(`AbelianVariety.not_formallyUnramified_mulBy_of_intCast_eq_zero`), so on a positive-dimensional
abelian variety `[n]` is étale exactly when `n` is nonzero in `K`. In dimension zero `[n]` is the
identity, hence étale for every `n`. Either way an étale `[n]` is an isogeny, in particular
surjective.

## Main results

* `AbelianVariety.etale_mulBy_of_intCast_ne_zero`: `[n]` is étale when `(n : K) ≠ 0`.
* `AbelianVariety.etale_mulBy_iff`: on a positive-dimensional `A`, `[n]` is étale if and only if
  `(n : K) ≠ 0`.
* `AbelianVariety.isIsogeny_mulBy_of_etale`: an étale `[n]` is an isogeny.

## References

* J. S. Milne, *Abelian Varieties* (2008), Chapter I, Theorem 7.2 and Remark 7.3.
-/

public section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

/-- Multiplication by an integer invertible in the ground field is étale. -/
theorem etale_mulBy_of_intCast_ne_zero (A : AbelianVariety K) {n : ℤ} (hn : (n : K) ≠ 0) :
    Etale (Hom.toSchemeHom (mulBy A n)) := by
  have h := GroupScheme.etale_zpow_id_left_of_intCast_ne_zero (CommGrp.mk A.toOver) hn
  rwa [← CommGrp.intCast_hom_hom_hom, intCast_asHom_eq_mulBy_hom,
    ← toSchemeHom_eq_hom_hom_hom_hom_left] at h

/-- On a positive-dimensional abelian variety, multiplication by `n` is étale exactly when `n` is
nonzero in the ground field. -/
theorem etale_mulBy_iff (A : AbelianVariety K) (hA : 0 < A.dim) (n : ℤ) :
    Etale (Hom.toSchemeHom (mulBy A n)) ↔ (n : K) ≠ 0 :=
  ⟨fun _ hn ↦ A.not_formallyUnramified_mulBy_of_intCast_eq_zero hA hn inferInstance,
    A.etale_mulBy_of_intCast_ne_zero⟩

/-- **An étale multiplication map is an isogeny.** For `n ≠ 0` multiplication by `n` is always an
isogeny; `[0]` is étale only in dimension zero, where it is the identity. -/
theorem isIsogeny_mulBy_of_etale (A : AbelianVariety K) (n : ℤ)
    [Etale (Hom.toSchemeHom (mulBy A n))] : IsIsogeny (mulBy A n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · refine (isIsogeny_mulBy_zero_iff A).mpr (not_not.mp fun hA ↦ ?_)
    exact (A.etale_mulBy_iff ((dim_nonneg A).lt_of_ne' hA) 0).mp ‹_› Int.cast_zero
  · exact isIsogeny_mulBy A hn

end TauCeti.AlgebraicGeometry.AbelianVariety

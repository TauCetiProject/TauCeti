/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic
public import TauCeti.AlgebraicGeometry.AbelianVariety.TangentSpace
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.AbelianVariety.Dimension.Zero
import TauCeti.AlgebraicGeometry.AbelianVariety.End.Ramification
import TauCeti.AlgebraicGeometry.GroupScheme.Etale
import TauCeti.AlgebraicGeometry.GroupScheme.Unramified
import TauCeti.AlgebraicGeometry.Morphisms.Etale.Basic

/-!
# Ramification of abelian variety torsion

If the integer `n` vanishes in the ground field, multiplication by `n` is not formally
unramified on an abelian variety of positive dimension. The scheme-theoretic kernel
criterion transfers this obstruction to the torsion scheme. Conversely, the torsion scheme
is étale whenever multiplication by `n` is. In dimension zero the multiplication map is the
identity, so the torsion scheme is étale.

## References

* J. S. Milne, *Abelian Varieties*, Theorem 7.2.
-/

public section

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

open scoped Hom

universe u

variable {K : Type u} [Field K]

/-- Multiplication by `n` is formally unramified exactly when the `n`-torsion scheme
is formally unramified over the ground field. -/
theorem formallyUnramified_mulBy_iff_formallyUnramified_torsion_hom
    (A : AbelianVariety K) (n : ℤ) :
    FormallyUnramified (Hom.toSchemeHom (mulBy A n)) ↔
      FormallyUnramified (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom := by
  have h := congrArg (fun f : Grp.mk A.toOver ⟶ Grp.mk A.toOver ↦ f.hom.hom.left)
    (forget₂Grp_map_intCast A n)
  rw [CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom,
    Grp.ofHom_hom_hom, ← Hom.toSchemeHom] at h
  rw [← h]
  exact GroupScheme.formallyUnramified_zpow_iff_formallyUnramified_torsion_hom
    (CommGrp.mk A.toOver) n

/-- If multiplication by `n` is étale, then the `n`-torsion scheme, its fibre over the zero
section, is étale over the ground field. -/
theorem etale_torsion_hom_of_etale_mulBy (A : AbelianVariety K) (n : ℤ)
    [Etale (Hom.toSchemeHom (mulBy A n))] :
    Etale (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom := by
  rw [GroupScheme.torsion_eq_kernel]
  apply Grp.etale_kernel_hom
  rw [forget₂Grp_map_intCast, Grp.ofHom_hom_hom]
  exact ‹Etale (Hom.toSchemeHom (mulBy A n))›

/-- Every torsion scheme of a zero-dimensional abelian variety is étale over the ground field. -/
theorem etale_torsion_hom_of_dim_eq_zero (A : AbelianVariety K) (hd : A.dim = 0) (n : ℤ) :
    Etale (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom := by
  have : Etale (Hom.toSchemeHom (mulBy A n)) := by
    rw [mulBy_eq_id_of_dim_eq_zero hd n, Hom.toSchemeHom_id]
    exact MorphismProperty.id_mem (@Etale.{u}) A.toScheme
  exact etale_torsion_hom_of_etale_mulBy A n

/-- When the index vanishes in the ground field, the torsion scheme is formally
unramified precisely when the abelian variety has dimension zero. -/
theorem formallyUnramified_torsion_hom_iff_of_intCast_eq_zero (A : AbelianVariety K) {n : ℤ}
    (hn : (n : K) = 0) :
    FormallyUnramified (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom ↔ A.dim = 0 := by
  constructor
  · intro h
    by_contra hdim
    exact not_formallyUnramified_mulBy_of_intCast_eq_zero A ((dim_nonneg A).lt_of_ne' hdim) hn
      ((formallyUnramified_mulBy_iff_formallyUnramified_torsion_hom A n).mpr h)
  · intro hd
    let := etale_torsion_hom_of_dim_eq_zero A hd n
    infer_instance

/-- When the index vanishes in the ground field, the torsion scheme is étale
precisely when the abelian variety has dimension zero. -/
theorem etale_torsion_hom_iff_of_intCast_eq_zero (A : AbelianVariety K) {n : ℤ} (hn : (n : K) = 0) :
    Etale (GroupScheme.torsion (CommGrp.mk A.toOver) n).X.hom ↔ A.dim = 0 := by
  constructor
  · intro h
    exact (formallyUnramified_torsion_hom_iff_of_intCast_eq_zero A hn).mp inferInstance
  · exact fun hd ↦ etale_torsion_hom_of_dim_eq_zero A hd n

end TauCeti.AlgebraicGeometry.AbelianVariety

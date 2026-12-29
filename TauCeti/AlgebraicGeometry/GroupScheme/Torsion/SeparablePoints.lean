/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.FieldTheory.IsSepClosed
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
import TauCeti.AlgebraicGeometry.GroupScheme.Kernel.GeometricPoints
import TauCeti.GroupTheory.ExponentPrime.Basic

/-!
# Geometric points of finite étale torsion

The number of points of a finite étale torsion group scheme above a geometric point
`x : Spec Ω ⟶ S` with `Ω` separably closed equals its rank at the image of `x`.
For torsion killed by a prime `ℓ` of rank `ℓ ^ r` at that point, the group of torsion
points is isomorphic to `(ℤ/ℓℤ)^r`.
For an affine base, this count applies to the kernel acted on by algebra automorphisms.

## References

* J. S. Milne, *Abelian Varieties*, §7, Remark 7.3.
* The Stacks Project, [Tag 03QR](https://stacks.math.columbia.edu/tag/03QR).
-/

public section

open AlgebraicGeometry CategoryTheory Limits MonObj

namespace TauCeti.GroupScheme

universe u

section Cardinalities

variable {S : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

/-- The cardinality of the kernel of the power map on points above `x` equals the rank of
the finite étale torsion scheme at the image of `x`. -/
theorem natCard_ker_zpowGroupHom_of_isSepClosed (A : CommGrp (Over S)) (n : ℤ)
    [IsFinite (torsion A n).X.hom] [Etale (torsion A n).X.hom] (x : Spec (.of Ω) ⟶ S) :
    Nat.card ((zpowGroupHom n : (Over.mk x ⟶ A.X) →* (Over.mk x ⟶ A.X)).ker) =
      (torsion A n).X.hom.finrank (x default) := by
  let f := (CommGrp.forget₂Grp (Over S)).map (n : End A).asHom
  have : IsFinite (kernel f).X.hom := torsion_eq_kernel A n ▸ ‹_›
  have : Etale (kernel f).X.hom := torsion_eq_kernel A n ▸ ‹_›
  have hf : IsMonHom.monoidHom f.hom.hom (Over.mk x) = zpowGroupHom n := by
    refine MonoidHom.ext fun (y : Over.mk x ⟶ A.X) ↦ ?_
    simp only [f, CommGrp.forget₂Grp_map_hom, CommGrp.intCast_hom_hom_hom]
    -- `f` has the same underlying scheme `A.X` as source and target.
    change y ≫ (𝟙 A.X ^ n) = y ^ n
    rw [GrpObj.comp_zpow, Category.comp_id]
  rw [torsion_eq_kernel, ← natCard_ker_eq_finrank_kernel f x, hf]
  -- `rfl`: the two sides differ by the identification of `(CommGrp.forget₂Grp _).obj A` with `A`.
  rfl

/-- If the finite étale `ℓ`-torsion has rank `ℓ ^ r` at the image of `x`, its points above `x`
form an elementary abelian group of rank `r`. -/
theorem nonempty_mulEquiv_ker_zpowGroupHom_of_isSepClosed
    (A : CommGrp (Over S)) {ℓ : ℕ} (hℓ : ℓ.Prime)
    [IsFinite (torsion A ℓ).X.hom] [Etale (torsion A ℓ).X.hom]
    {r : ℕ} (x : Spec (.of Ω) ⟶ S) (hr : (torsion A ℓ).X.hom.finrank (x default) = ℓ ^ r) :
    Nonempty ((zpowGroupHom (ℓ : ℤ) : (Over.mk x ⟶ A.X) →* (Over.mk x ⟶ A.X)).ker ≃*
        Multiplicative (Fin r → ZMod ℓ)) := by
  refine nonempty_mulEquiv_of_exponent_dvd_of_natCard_eq_pow hℓ
    (Monoid.exponent_dvd_iff_forall_pow_eq_one.2 fun p ↦ ?_) ?_
  · rw [Subtype.ext_iff, SubgroupClass.coe_pow, OneMemClass.coe_one, ← zpow_natCast]
    exact MonoidHom.mem_ker.mp p.property
  · exact (natCard_ker_zpowGroupHom_of_isSepClosed A ℓ x).trans hr

end Cardinalities

end TauCeti.GroupScheme

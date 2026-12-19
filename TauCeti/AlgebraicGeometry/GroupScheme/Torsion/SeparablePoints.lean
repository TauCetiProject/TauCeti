/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Jie Xu, Shitan Xu
-/
module

public import TauCeti.AlgebraicGeometry.FiniteEtale.Fiber
public import TauCeti.AlgebraicGeometry.GroupScheme.Torsion.Basic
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
  let T := FiniteEtaleScheme.ofHom (torsion A n).X.hom
  let e := torsionPointsMulEquiv A n (Over.mk x)
  let i := ((FiniteEtaleScheme.fiberCompInclIso x).app T).toEquiv
  calc
    _ = Nat.card ((FiniteEtaleScheme.fiber x).obj T) :=
      Nat.card_congr (e.toEquiv.symm.trans i.symm)
    _ = _ := FiniteEtaleScheme.natCard_fiber_obj T x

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

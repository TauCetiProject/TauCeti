/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Quotient.Augmentation
public import TauCeti.Algebra.AlgebraicGroup.Isogeny.Basic
public import TauCeti.Algebra.AlgebraicGroup.SpecialLinear.Center.Basic

/-!
# Finite flatness of the center of the special linear group

For a positive integer `n`, the center of `SLₙ` is the finite diagonalizable group `μₙ`.
The preceding center calculation identifies its coordinate Hopf algebra with the group algebra
`k[Multiplicative (ZMod n)]`. The standard group-algebra basis therefore makes this coordinate
ring finite free of rank `n` over `k`.

This file transports the standard group-algebra basis across
`SpecialLinear.centerCoordinateIsoGroupAlgebra` to the represented center of `SLₙ`. It follows
that the center coordinate ring is finite free and faithfully flat of rank `n`. For `n = 0` the
group `SL₀` is trivial, so its center is still finite and flat, but of rank `1`. In particular,
the structure morphism from that center to the trivial group is a central isogeny. This is the
finite-kernel input for the standard central isogeny from `SLₙ` to its adjoint form.

No reducedness or smoothness assertion is made: when the characteristic divides `n`, `μₙ` is
finite flat but nonreduced, exactly as the group-scheme statement requires.

## Main declarations

* `TauCeti.SpecialLinear.moduleFinite_centerCoordinate`: the represented center of `SLₙ` is
  finite over the ground field.
* `TauCeti.SpecialLinear.moduleFaithfullyFlat_centerCoordinate`: it is faithfully flat.
* `TauCeti.SpecialLinear.finrank_centerCoordinate`: its rank is `n`, for positive `n`.
* `TauCeti.SpecialLinear.centerDefiningIdeal_ne_augmentation`: for `1 < n`, the scheme-theoretic
  center `Z(SLₙ) = μₙ` is nontrivial over every field.
* `TauCeti.SpecialLinear.isCentralIsogeny_centerStructureMorphism`: the center's structure
  morphism is a central isogeny.

## References

* J. S. Milne, *Algebraic Groups* (2017), Examples 2.4 and 5.49, and §21.4.
* W. C. Waterhouse, *Introduction to Affine Group Schemes*, Chapter 3.
-/

public section

open CategoryTheory WithConv

namespace TauCeti

universe u

noncomputable section

namespace SpecialLinear

variable {k : Type u} [Field k] (n : ℕ)

-- This is kept private because the public API records the resulting intrinsic module properties.
private noncomputable def centerCoordinateLinearEquiv (hn : 0 < n) :
    CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)) ≃ₗ[k]
      MonoidAlgebra k (Multiplicative (ZMod n)) :=
  LinearEquiv.ofBijective
    (centerCoordinateIsoGroupAlgebra n hn).hom.hom.toLinearMap
    (ConcreteCategory.bijective_of_isIso (centerCoordinateIsoGroupAlgebra n hn).hom)

/-- The represented center coordinate algebra of `SLₙ` is a free module over the ground field. -/
theorem moduleFree_centerCoordinate :
    Module.Free k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
  inferInstance

/-- The coordinate algebra of the trivial group `SL₀` is the ground field, so it is finite. -/
private theorem moduleFinite_coordinateHopfAlgebra_zero :
    Module.Finite k (coordinateHopfAlgebra k 0) := by
  -- The trivial group has one point over its own coordinate algebra, so the identity is the
  -- composite of the counit and the unit.
  have : Subsingleton (WithConv (coordinateHopfAlgebra k 0 →ₐ[k] coordinateHopfAlgebra k 0)) :=
    (pointsMulEquiv (R := k) 0).injective.subsingleton
  have h := congrArg ofConv (Subsingleton.elim
    (toConv ((Algebra.ofId k (coordinateHopfAlgebra k 0)).comp
      (Bialgebra.counitAlgHom k (coordinateHopfAlgebra k 0))))
    (toConv (AlgHom.id k (coordinateHopfAlgebra k 0))))
  exact .of_surjective (Algebra.linearMap k _) fun x ↦ ⟨_, DFunLike.congr_fun h x⟩

/-- The represented center coordinate algebra of `SLₙ` is finite as a module over the ground
field. -/
theorem moduleFinite_centerCoordinate :
    Module.Finite k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) := by
  obtain rfl | hn := n.eq_zero_or_pos
  · have := moduleFinite_coordinateHopfAlgebra_zero (k := k)
    infer_instance
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let _ : Module.Finite k (MonoidAlgebra k (Multiplicative (ZMod n))) := by
    infer_instance
  exact Module.Finite.equiv (centerCoordinateLinearEquiv n hn).symm

/-- The represented center coordinate algebra of `SLₙ` is a finite-type algebra over the ground
field. -/
theorem finiteType_centerCoordinate :
    Algebra.FiniteType k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
  (moduleFinite_centerCoordinate n).finiteType

/-- The represented center coordinate algebra of `SLₙ` is faithfully flat over the ground
field. -/
theorem moduleFaithfullyFlat_centerCoordinate :
    Module.FaithfullyFlat k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) := by
  have := (Bialgebra.counitAlgHom k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)))
      ).toRingHom.domain_nontrivial
  infer_instance

/-- The represented center coordinate algebra of `SLₙ` has rank `n` over the ground field. -/
theorem finrank_centerCoordinate (hn : 0 < n) :
    Module.finrank k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) = n := by
  let _ : NeZero n := ⟨Nat.ne_of_gt hn⟩
  rw [(centerCoordinateLinearEquiv n hn).finrank_eq,
    Module.finrank_eq_card_basis (MonoidAlgebra.basis (Multiplicative (ZMod n)) k)]
  simp

/-- For `1 < n`, the scheme-theoretic center `Z(SLₙ) = μₙ` is nontrivial over every field. -/
theorem centerDefiningIdeal_ne_augmentation {n : ℕ} (hn : 1 < n) :
    CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n) ≠
      HopfIdeal.augmentation k (coordinateHopfAlgebra k n) := by
  intro heq
  have hrank := finrank_centerCoordinate (k := k) n (Nat.zero_lt_of_lt hn)
  have haug := HopfIdeal.finrank_quotient_augmentation (R := k) (coordinateHopfAlgebra k n)
  rw [heq, haug] at hrank
  omega

/-- The structure morphism from the represented center of `SLₙ` to the trivial group is a
central isogeny. The kernel is the center itself, which for `n ≠ 0` is identified with the finite
flat group `μₙ`. -/
theorem isCentralIsogeny_centerStructureMorphism :
    CommHopfAlgCat.IsCentralIsogeny
      (CommHopfAlgCat.ofHom
        (Bialgebra.unitBialgHom k
          (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
            (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))))) := by
  let _ : Module.Finite k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
    moduleFinite_centerCoordinate n
  let _ : Module.FaithfullyFlat k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
    moduleFaithfullyFlat_centerCoordinate n
  let _ : Coalgebra.IsCocomm k
      (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
        (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n))) :=
    (CommHopfAlgCat.isCentral_centerDefiningIdeal
      (coordinateHopfAlgebra k n)).isCocomm_quotient
  exact CommHopfAlgCat.isCentralIsogeny_unit_of_isCocomm
    (CommHopfAlgCat.quotient (coordinateHopfAlgebra k n)
      (CommHopfAlgCat.centerDefiningIdeal (coordinateHopfAlgebra k n)))

end SpecialLinear

end

end TauCeti

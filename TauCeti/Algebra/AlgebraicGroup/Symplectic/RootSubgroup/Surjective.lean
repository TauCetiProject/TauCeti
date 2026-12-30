/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Symplectic.RootSubgroup.Basic
import TauCeti.LinearAlgebra.SymmetricAlgebra.Basic

/-!
# The root subgroups of `Sp₂ₘ` are closed

The coordinate morphism `O(Sp₂ₘ) → O(𝔾ₐ)` of every root subgroup of `Sp₂ₘ`, long or short, positive
or negative, is surjective over every commutative ring. The root matrix has the coordinate of `𝔾ₐ`
as one of its entries.

## Main declarations

* `TauCeti.Symplectic.rootSubgroupCoordinateMap_surjective`: the coordinate morphism of a root
  subgroup is surjective.

## References

* J. S. Milne, *Algebraic Groups* (2017), §24.6.
-/

public section

namespace TauCeti.Symplectic

universe u

variable (R : Type u) [CommRing R] {m : ℕ}

/-- **Every root subgroup of `Sp₂ₘ` is a closed subgroup**: its coordinate morphism is surjective
over every commutative ring. -/
theorem rootSubgroupCoordinateMap_surjective (root : GLSymplecticFin.RootSubgroupIndex m) :
    Function.Surjective (rootSubgroupCoordinateMap (R := R) root).hom := by
  classical
  let f := (rootSubgroupCoordinateMap (R := R) root).hom.toAlgHom
  apply f.surjective_of_ι_one_mem_range
  have hentry (a b : Fin m ⊕ Fin m)
      (hab : (1 + root.tangentMatrix (SymmetricAlgebra.ι R R 1)) a b =
        SymmetricAlgebra.ι R R 1) : SymmetricAlgebra.ι R R 1 ∈ f.range :=
    (AlgHom.mem_range _).mpr ⟨_, (rootSubgroupCoordinateMap_apply_X root a b).trans hab⟩
  cases root with
  | positiveLong i => apply hentry (.inl i) (.inr i); simp
  | negativeLong i => apply hentry (.inr i) (.inl i); simp
  | difference i j hij => apply hentry (.inl i) (.inl j); simp [hij]
  | positiveSum i j hij => apply hentry (.inl i) (.inr j); simp [hij.ne, hij.ne']
  | negativeSum i j hij => apply hentry (.inr i) (.inl j); simp [hij.ne, hij.ne']

end TauCeti.Symplectic

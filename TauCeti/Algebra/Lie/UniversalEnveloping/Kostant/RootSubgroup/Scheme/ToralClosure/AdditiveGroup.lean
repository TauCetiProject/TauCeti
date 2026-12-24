/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.AdditiveGroup.CoordinateBaseChange
public import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.RootSubgroup.Scheme.ToralClosure.BaseChange

/-!
# The toral Kostant closure of one root subgroup and a torus of rank zero

A torus of rank zero is trivial, so it contributes nothing to a toral Kostant closure. If there is
moreover a single root index, and its represented root subgroup `𝔾ₐ ⟶ GLₙ` is a closed immersion
over `ℤ`, then the toral closure is that copy of `𝔾ₐ`, and so is its base change to every
commutative ring. This is the smallest nontrivial input of the construction.

## Main declarations

All of them live in the namespace `TauCeti.UniversalEnvelopingAlgebra`.

* `kostantToralDefiningIdeal_eq_kerOfSurjective`: for one root subgroup with surjective coordinate
  map, the defining ideal is the kernel of that map.
* `kostantToralBaseChangeIsoAdditiveGroup`: the base change of this toral closure to `A` is `𝔾ₐ`
  over `A`, compatibly with the root-subgroup coordinate map.

## References

* J. S. Milne, *Algebraic Groups* (2017), Chapter 2.
-/

public section

open CategoryTheory

namespace TauCeti.UniversalEnvelopingAlgebra

universe u v w

-- Match tensor products to the `ℤ`-algebra structure used by scalar extension.
attribute [local instance high] Algebra.toModule

variable {L : Type u} [LieRing L] [LieAlgebra ℚ L]
variable {I : Type w} {κ : Type} [IsEmpty κ]
variable {V : Type} [AddCommGroup V] [Module ℚ V]

variable (e : I → L) (h : κ → L)
variable (ρ : _root_.UniversalEnvelopingAlgebra ℚ L →ₐ[ℚ] Module.End ℚ V)
variable (M : AddSubgroup V)
variable (hM : ∀ u ∈ kostantForm e h, ∀ m ∈ M, ρ u m ∈ M)
variable (hnil : ∀ i, IsNilpotent (ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ (e i))))
variable {n : ℕ} (b : Module.Basis (Fin n) ℤ M)
variable (wt : Fin n → κ → ℤ)

variable [Subsingleton I] (i : I)
variable (hsurj : Function.Surjective
  (kostantRootSubgroupCoordinateMap e h ρ M hM i (hnil i) b).hom)

/-- For a single root subgroup which is a closed immersion, and a torus of rank zero, the defining
ideal of the toral closure is the kernel of the root-subgroup coordinate map. -/
theorem kostantToralDefiningIdeal_eq_kerOfSurjective :
    kostantToralDefiningIdeal e h ρ M hM hnil b wt =
      HopfIdeal.kerOfSurjective
        (kostantRootSubgroupCoordinateMap e h ρ M hM i (hnil i) b).hom hsurj := by
  refine eq_of_forall_le_iff fun J ↦ ?_
  rw [kostantToralDefiningIdeal_eq_kostantGeneratedDefiningIdeal_of_isEmpty,
    le_kostantGeneratedDefiningIdeal_iff]
  constructor
  · exact fun hJ x hx ↦ (HopfIdeal.mem_kerOfSurjective _ _).2 (hJ i hx)
  · intro hJ j x hx
    obtain rfl := Subsingleton.elim i j
    exact (HopfIdeal.mem_kerOfSurjective _ _).1 (hJ hx)

variable (A : Type v) [CommRing A]

/-- **The toral closure of a single closed root subgroup and a torus of rank zero is `𝔾ₐ`**, after
base change to any commutative ring `A`. -/
noncomputable def kostantToralBaseChangeIsoAdditiveGroup :
    CommHopfAlgCat.quotient
        (CommHopfAlgCat.baseChange (K := A) (GeneralLinear.coordinateHopfAlgebra ℤ n))
        (kostantToralBaseChangeIdeal e h ρ M hM hnil b wt A) ≅
      AdditiveGroup.coordinateHopfAlgebra A :=
  kostantToralBaseChangeIso e h ρ M hM hnil b wt A ≪≫
    (CommHopfAlgCat.baseChangeFunctor (K := A)).mapIso
      (CommHopfAlgCat.Hom.quotientIsoOfKerOfSurjectiveEq
        (kostantRootSubgroupCoordinateMap e h ρ M hM i (hnil i) b) hsurj
        (kostantToralDefiningIdeal_eq_kerOfSurjective e h ρ M hM hnil b wt i hsurj).symm) ≪≫
    AdditiveGroup.coordinateHopfAlgebraBaseChangeIso ℤ A

/-- The identification with `𝔾ₐ` carries the quotient map presenting the toral closure to the base
change of the root-subgroup coordinate map. -/
@[reassoc (attr := simp)]
theorem mkQuotient_comp_kostantToralBaseChangeIsoAdditiveGroup_hom :
    CommHopfAlgCat.mkQuotient
          (CommHopfAlgCat.baseChange (K := A) (GeneralLinear.coordinateHopfAlgebra ℤ n))
          (kostantToralBaseChangeIdeal e h ρ M hM hnil b wt A) ≫
        (kostantToralBaseChangeIsoAdditiveGroup e h ρ M hM hnil b wt i hsurj A).hom =
      CommHopfAlgCat.baseChangeMap (K := A)
          (kostantRootSubgroupCoordinateMap e h ρ M hM i (hnil i) b) ≫
        (AdditiveGroup.coordinateHopfAlgebraBaseChangeIso ℤ A).hom := by
  -- The base change of the factorization of the root-subgroup map through its integral quotient.
  have hquot := (CommHopfAlgCat.baseChangeFunctor (K := A)).congr_map
    (CommHopfAlgCat.Hom.mkQuotient_comp_quotientIsoOfKerOfSurjectiveEq_hom
      (kostantRootSubgroupCoordinateMap e h ρ M hM i (hnil i) b) hsurj
      (kostantToralDefiningIdeal_eq_kerOfSurjective e h ρ M hM hnil b wt i hsurj).symm)
  rw [Functor.map_comp] at hquot
  rw [kostantToralBaseChangeIsoAdditiveGroup, Iso.trans_hom, Iso.trans_hom,
    reassoc_of% mkQuotient_comp_kostantToralBaseChangeIso_hom e h ρ M hM hnil b wt A]
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hquot)

end TauCeti.UniversalEnvelopingAlgebra

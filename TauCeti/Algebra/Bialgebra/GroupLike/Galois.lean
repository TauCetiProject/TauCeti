/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.HopfAlgebra.GroupLike
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import TauCeti.Algebra.Bialgebra.GroupLike.BaseChange
public import TauCeti.Algebra.Bialgebra.GroupLike.ScalarAut
public import TauCeti.Algebra.Coalgebra.GroupLike.BaseChange
public import TauCeti.Algebra.TensorProduct.Galois

/-!
# Galois-fixed characters are defined over the ground field

Let `L / k` be a Galois extension, possibly of infinite degree, and `A` a bialgebra over `k`. The
group `L ≃ₐ[k] L` acts on the group-like elements of the scalar extension `L ⊗[k] A` through the
scalar factor. A group-like element of `A` extends to the group-like element `1 ⊗ g`, which is
fixed by this action. Conversely, a fixed group-like element of `L ⊗[k] A` is a fixed tensor, so it
is `1 ⊗ a` for some `a ∈ A`
(`TauCeti.GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq`), and `a` is
group-like because being group-like descends along the faithfully flat extension
`k → L` (`TauCeti.isGroupLikeElem_one_tmul_iff`).

For the coordinate Hopf algebra `A` of an affine group `G` over `k`, the group-like elements are
the characters of `G` defined over `k`. So the characters of `G` over `k` are exactly the
characters over `L` fixed by `Gal(L / k)`. No finiteness, smoothness or commutativity hypothesis on
`A` is needed for this. Over a perfect field the algebraic closure is a Galois extension, which
gives the description of rational characters as Galois-fixed geometric characters in
`TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.CharacterLattice.Rational`.

## Main declarations

* `TauCeti.exists_groupLikeBaseChange_eq_iff_forall_smul_eq`: a group-like element of `L ⊗[k] A`
  is the scalar extension of one of `A` exactly when it is fixed by `L ≃ₐ[k] L`.
* `TauCeti.groupLikeEquivFixedPoints`: for a Hopf algebra `A`, the group-like elements
  of `A` are multiplicatively equivalent, by scalar extension, to the fixed group-like elements of
  `L ⊗[k] A`.
* `GroupLike.exists_groupLikeBaseChange_eq_prod_smul`: if `L / k` is finite, the product of the
  conjugates of a group-like element of `L ⊗[k] A` comes from a group-like element of `A`.
* `BialgHom.monoidAlgebraBaseChange_smul_groupLike`: the base change of a morphism from `A` to a
  group algebra over `k` takes the same value at conjugate group-like elements.

## References

* J. S. Milne, *Algebraic Groups* (2017), Appendix A.64 (Galois descent of vector spaces) and §12.c.
* A. Borel, *Linear Algebraic Groups*, 2nd ed. (1991), §AG.14 and §8.12.
-/

public section

open scoped TensorProduct

namespace TauCeti

variable {k L A : Type*} [Field k] [Field L] [Algebra k L] [IsGalois k L]

/-- **Galois-fixed characters are defined over the ground field.** For a Galois extension
`L / k`, a group-like element of `L ⊗[k] A` is the scalar extension `1 ⊗ g` of a group-like
element `g` of `A` if and only if it is fixed by every automorphism of `L` over `k`. -/
theorem exists_groupLikeBaseChange_eq_iff_forall_smul_eq [Ring A] [Bialgebra k A]
    (χ : GroupLike L (L ⊗[k] A)) :
    (∃ g : GroupLike k A, groupLikeBaseChange g = χ) ↔ ∀ σ : L ≃ₐ[k] L, σ • χ = χ := by
  constructor
  · rintro ⟨g, rfl⟩ σ
    apply GroupLike.val_injective
    rw [ScalarAut.val_smul, val_groupLikeBaseChange, ScalarAut.smul_tmul, map_one]
  · intro hχ
    obtain ⟨a, ha⟩ :=
      (GaloisDescent.tensorProduct_forall_map_eq_self_iff_exists_one_tmul_eq χ.val).mp fun σ ↦ by
        rw [ScalarAut.tensorProductMap_eq_smul, ← ScalarAut.val_smul, hχ σ]
    have hga : IsGroupLikeElem k a :=
      (isGroupLikeElem_one_tmul_iff (K := L) a).mp (ha ▸ χ.isGroupLikeElem_val)
    exact ⟨⟨a, hga⟩, GroupLike.val_injective ((val_groupLikeBaseChange _).trans ha)⟩

variable (L) in
/-- For a Galois extension `L / k` and a Hopf algebra `A` over `k`, scalar extension
identifies the group-like elements of `A` with the group-like elements of `L ⊗[k] A` fixed by
`L ≃ₐ[k] L`. -/
noncomputable def groupLikeEquivFixedPoints [Ring A] [HopfAlgebra k A] :
    GroupLike k A ≃* FixedPoints.subgroup (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] A)) :=
  MulEquiv.ofBijective
    ((groupLikeBaseChange (R := k) (K := L) (A := A)).codRestrict _ fun g ↦
      (FixedPoints.mem_subgroup _ _ _).mpr <|
        (exists_groupLikeBaseChange_eq_iff_forall_smul_eq _).mp ⟨g, rfl⟩)
    ⟨fun _ _ h ↦ groupLikeBaseChange_injective (congrArg Subtype.val h), fun χ ↦
      let ⟨g, hg⟩ := (exists_groupLikeBaseChange_eq_iff_forall_smul_eq χ.val).mpr
        ((FixedPoints.mem_subgroup _ _ _).mp χ.property)
      ⟨g, Subtype.ext hg⟩⟩

/-- The identification of group-like elements with fixed group-like elements of the scalar
extension is scalar extension. -/
@[simp]
theorem coe_groupLikeEquivFixedPoints_apply [Ring A] [HopfAlgebra k A] (g : GroupLike k A) :
    (groupLikeEquivFixedPoints L g : GroupLike L (L ⊗[k] A)) = groupLikeBaseChange g :=
  (rfl)

/-- The inverse of `TauCeti.groupLikeEquivFixedPoints` descends a fixed group-like element of the
scalar extension to the group-like element whose scalar extension it is. -/
@[simp]
theorem groupLikeBaseChange_groupLikeEquivFixedPoints_symm [Ring A] [HopfAlgebra k A]
    (χ : FixedPoints.subgroup (L ≃ₐ[k] L) (GroupLike L (L ⊗[k] A))) :
    groupLikeBaseChange ((groupLikeEquivFixedPoints L).symm χ) =
      (χ : GroupLike L (L ⊗[k] A)) := by
  rw [← coe_groupLikeEquivFixedPoints_apply, MulEquiv.apply_symm_apply]

/-- **The Galois norm of a character is defined over the ground field.** For a finite Galois
extension `L / k`, the product of the conjugates of a group-like element of `L ⊗[k] A` is the scalar
extension of a group-like element of `A`. -/
theorem _root_.GroupLike.exists_groupLikeBaseChange_eq_prod_smul [FiniteDimensional k L]
    [CommRing A] [Bialgebra k A] (χ : GroupLike L (L ⊗[k] A)) :
    ∃ g : GroupLike k A, groupLikeBaseChange g = ∏ σ : L ≃ₐ[k] L, σ • χ := by
  refine (exists_groupLikeBaseChange_eq_iff_forall_smul_eq _).2 fun σ ↦ ?_
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv (Equiv.mulLeft σ) _ _ fun τ ↦ smul_smul σ τ χ

omit [IsGalois k L] in
/-- **A homomorphism from a diagonalizable group over `k` does not distinguish conjugate
characters.** The base change to `L` of a bialgebra morphism `f : A → k[X]` takes the same value at
a group-like element of `L ⊗[k] A` and at its conjugates under `L ≃ₐ[k] L`. -/
@[simp]
theorem _root_.BialgHom.monoidAlgebraBaseChange_smul_groupLike [Semiring A] [Bialgebra k A]
    {X : Type*} [CommMonoid X] (f : A →ₐc[k] MonoidAlgebra k X) (σ : L ≃ₐ[k] L)
    (χ : GroupLike L (L ⊗[k] A)) :
    f.monoidAlgebraBaseChange L (σ • χ.val) = f.monoidAlgebraBaseChange L χ.val := by
  -- The base change is semilinear for the action of `σ` on coefficients.
  have h (z : L ⊗[k] A) : f.monoidAlgebraBaseChange L (σ • z) =
      MonoidAlgebra.mapAlgHom X (σ : L →ₐ[k] L) (f.monoidAlgebraBaseChange L z) := by
    induction z using TensorProduct.inductionOn with
    | add x y hx hy => simp only [ScalarAut.smul_add_tensor, map_add, hx, hy]
    | tmul a x =>
      ext g
      simp [Algebra.ofId_apply]
  -- The value at `χ` is an element of `X`, whose coefficients are fixed by `σ`.
  obtain ⟨x, hx, -⟩ := (MonoidAlgebra.isGroupLikeElem_iff_eq_single _).1
    (χ.isGroupLikeElem_val.map (f.monoidAlgebraBaseChange L))
  rw [h, hx]
  simp

end TauCeti

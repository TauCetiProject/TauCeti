/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Vanishing
public import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion

/-!
# Rational translates of the dynamic big cell cover the points over a local ring

Let `λ` be a cocharacter of a smooth affine group `G` over a field `k`. Its big cell is the image
of the open immersion `U_G(λ) × P_G(-λ) → G`. If the rational points `G(k)` are Zariski dense in
`G`, the translates `g U_G(λ) P_G(-λ)` with `g ∈ G(k)` cover `G`, and even its points over every
local `k`-algebra `A`:

`G(A) = G(k) U_G(λ)(A) P_G(-λ)(A)`

(`BialgHom.exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot`). It is enough to use the elements
`g` of a fixed Zariski dense subgroup of `G(k)`.

Over any base ring, a point of `G` over a local ring lies in the cell as soon as its image under
some local homomorphism to a local ring does, for instance over a field containing the residue field
(`BialgHom.exists_unipotent_mul_parabolic_eq_of_mapValue_of_isLocalHom`).

The proof moves the closed point of `Spec A` into the cell by a rational translation. As `A` is
local, the whole translated point then factors through the cell.

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open scoped TensorProduct
open WithConv TauCeti TauCeti.Cocharacter

universe u v

namespace BialgHom

/-- **Membership in the big cell is an open condition at the closed point.** Let `λ` be a
cocharacter of a smooth affine group `G` over a commutative ring `R`, and let `φ : A → B` be a local
homomorphism of `R`-algebras to a local ring, such as a field. If the image under `φ` of a point
`x ∈ G(A)` is a product `u q` with `u ∈ U_G(λ)(B)` and `q ∈ P_G(-λ)(B)`, then `x` is such a product
over `A`. -/
theorem exists_unipotent_mul_parabolic_eq_of_mapValue_of_isLocalHom {R H : Type u} [CommRing R]
    [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H] (l : H →ₐc[R] LaurentPolynomial R)
    {A : Type v} [CommRing A] [Algebra R A] {B : Type*} [CommRing B] [IsLocalRing B] [Algebra R B]
    (φ : A →ₐ[R] B) [IsLocalHom φ] {x : WithConv (H →ₐ[R] A)} {u q : WithConv (H →ₐ[R] B)}
    (hu : u ∈ unipotent B l) (hq : q ∈ parabolic B l.oppositeCocharacter)
    (hx : u * q = AlgHom.mapValue φ x) :
    ∃ u' ∈ unipotent A l, ∃ q' ∈ parabolic A l.oppositeCocharacter, u' * q' = x := by
  obtain ⟨d, hd⟩ := (l.exists_comp_bigCellCoordinateMap_eq_iff (g := (u * q).ofConv)).mpr
    ⟨u, hu, q, hq, toConv_ofConv _⟩
  -- The closed point of `Spec B` has a principal open neighbourhood `f` in `G` inside the cell.
  obtain ⟨f, hf, hcell⟩ := l.exists_forall_isUnit_exists_unipotent_mul_parabolic_eq
    ((IsLocalRing.maximalIdeal B).comap d.toRingHom)
  refine hcell x (isUnit_of_map_unit φ _ ?_)
  have h : d (l.bigCellCoordinateMap f) = φ (x.ofConv f) :=
    (DFunLike.congr_fun hd f).trans (by rw [hx, AlgHom.mapValue_apply, ofConv_toConv,
      AlgHom.comp_apply])
  rw [← h]
  exact IsLocalRing.notMem_maximalIdeal.mp hf

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.Smooth k H]

/-- **Rational translates of the big cell cover the points over a local ring.** Let `λ` be a
cocharacter of a smooth affine group `G` over a field `k`, and `S` a Zariski dense subgroup of
`G(k)`. Over a local `k`-algebra `A`, every point of `G` is a product `g u q` with `g ∈ S`,
`u ∈ U_G(λ)(A)` and `q ∈ P_G(-λ)(A)`. -/
theorem exists_mapValue_mul_mul_eq_of_vanishingIdeal_eq_bot (l : H →ₐc[k] LaurentPolynomial k)
    {S : Subgroup (WithConv (H →ₐ[k] k))} (hS : HopfIdeal.vanishingIdeal S = ⊥)
    {A : Type v} [CommRing A] [IsLocalRing A] [Algebra k A] (x : WithConv (H →ₐ[k] A)) :
    ∃ g ∈ S, ∃ u ∈ unipotent A l, ∃ q ∈ parabolic A l.oppositeCocharacter,
      AlgHom.mapValue (Algebra.ofId k A) g * u * q = x := by
  let C := (H ⧸ l.unipotentDefiningHopfIdeal.toIdeal) ⊗[k]
    (H ⧸ (parabolicDefiningHopfIdeal l.oppositeCocharacter).toIdeal)
  -- The cell contains a nonempty principal open subset `f ≠ 0` of `G`.
  have : Nontrivial C := Bialgebra.nontrivial k
  obtain ⟨m, hm⟩ := Ideal.exists_maximal C
  obtain ⟨f, hf, hcell⟩ := l.exists_forall_isUnit_exists_unipotent_mul_parabolic_eq m
  -- A rational translate of `x` maps the closed point of `Spec A` into this open subset.
  obtain ⟨g, hg, hgf⟩ : ∃ g ∈ S, (AlgHom.mapValue (Algebra.ofId k A) g * x).ofConv f ∉
      IsLocalRing.maximalIdeal A := by
    by_contra! h
    refine hf ?_
    rw [HopfIdeal.eq_zero_of_forall_mapValue_mul_apply_eq_zero hS
      (AlgHom.mapValue (IsScalarTower.toAlgHom k A (IsLocalRing.ResidueField A)) x) (f := f)
      fun g hg ↦ ?_]
    · simp
    · rw [← AlgHom.mapValue_mapValue_ofId (IsScalarTower.toAlgHom k A _), ← map_mul]
      simpa using h g hg
  -- Hence the translate is a point of the cell.
  obtain ⟨u, hu, q, hq, huq⟩ :=
    hcell (AlgHom.mapValue (Algebra.ofId k A) g * x) (by simpa using hgf)
  refine ⟨g⁻¹, inv_mem hg, u, hu, q, hq, ?_⟩
  rw [mul_assoc, huq, map_inv, inv_mul_cancel_left]

end BialgHom

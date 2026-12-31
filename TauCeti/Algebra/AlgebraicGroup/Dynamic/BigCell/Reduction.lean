/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.OpenImmersion
import TauCeti.AlgebraicGeometry.AffineScheme.OpenImmersion

/-!
# Points that reduce into the dynamic big cell

Let `λ` be a cocharacter of a smooth affine group `G` over a commutative ring `R`, and let `I` be an
ideal contained in the Jacobson radical of an `R`-algebra `A`, for instance a proper ideal of a
local ring. If the reduction in `G(A ⧸ I)` of a point `x` of `G(A)` is a product `v z u` with
`v ∈ U(-λ)`, `z ∈ Z(λ)` and `u ∈ U(λ)`, then so is `x`, and its factors reduce to `v`, `z` and `u`
(`BialgHom.exists_mul_mul_eq_of_mapValue_mk_eq`).

The set of the products `v z u` is the set of points of an affine open subscheme of `G`, the big
cell of `λ`. A morphism from `Spec A` lands in an open subscheme as soon as its restriction to
`Spec (A ⧸ I)` does, because every nonempty closed subset of `Spec A` meets the closed subset
`Spec (A ⧸ I)`. The factors reduce as stated because they are unique.

In particular, a point whose reduction lies in `P(λ)` is the product of a point of `U(-λ)(A)` and a
point of `P(λ)(A)` (`BialgHom.exists_unipotent_mul_parabolic_eq_of_mapValue_mk_mem`).

## References

* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [Algebra.Smooth R H]
  [CommRing A] [Algebra R A]

/-- **A point that reduces into the big cell lies in the big cell.** Let `λ` be a cocharacter of a
smooth affine group `G`, and `I` an ideal in the Jacobson radical of `A`. If the reduction modulo
`I` of `x ∈ G(A)` is `v z u` with `v ∈ U(-λ)(A ⧸ I)`, `z ∈ Z(λ)(A ⧸ I)` and `u ∈ U(λ)(A ⧸ I)`, then
`x` is a product of points of `U(-λ)(A)`, `Z(λ)(A)` and `U(λ)(A)` that lift `v`, `z` and `u`. The
lifts are unique by `TauCeti.Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq`. -/
theorem exists_mul_mul_eq_of_mapValue_mk_eq (l : H →ₐc[R] LaurentPolynomial R) {I : Ideal A}
    (hI : I ≤ Ideal.jacobson ⊥) {x : WithConv (H →ₐ[R] A)} {v z u : WithConv (H →ₐ[R] A ⧸ I)}
    (hv : v ∈ unipotent (A ⧸ I) l.oppositeCocharacter) (hz : z ∈ levi (A ⧸ I) l)
    (hu : u ∈ unipotent (A ⧸ I) l)
    (hx : AlgHom.mapValue (Ideal.Quotient.mkₐ R I) x = v * z * u) :
    ∃ v' ∈ unipotent A l.oppositeCocharacter, ∃ z' ∈ levi A l, ∃ u' ∈ unipotent A l,
      v' * z' * u' = x ∧ AlgHom.mapValue (Ideal.Quotient.mkₐ R I) v' = v ∧
        AlgHom.mapValue (Ideal.Quotient.mkₐ R I) z' = z ∧
        AlgHom.mapValue (Ideal.Quotient.mkₐ R I) u' = u := by
  -- The reduction of `x` is a point `f` of the open cell, so `x` is one too.
  obtain ⟨f, hf⟩ := (l.exists_comp_tripleBigCellCoordinateMap_eq_iff (g := (v * z * u).ofConv)).mpr
    ⟨v, hv, z, hz, u, hu, rfl⟩
  have hfx : f.toRingHom.comp l.tripleBigCellCoordinateMap.toRingHom =
      (Ideal.Quotient.mk I).comp x.ofConv.toRingHom :=
    RingHom.ext fun h ↦ by
      simpa [← hx] using DFunLike.congr_fun hf h
  have := l.isOpenImmersion_specMap_tripleBigCellCoordinateMap
  obtain ⟨g, hg, -⟩ := RingHom.exists_comp_eq_of_le_jacobson_of_isOpenImmersion
    (S := l.TripleBigCellRing) l.tripleBigCellCoordinateMap.toRingHom hI hfx
  let g' : l.TripleBigCellRing →ₐ[R] A := { g with
    commutes' r := by simpa using DFunLike.congr_fun hg (algebraMap R H r) }
  obtain ⟨v', hv', z', hz', u', hu', h⟩ :=
    (l.exists_comp_tripleBigCellCoordinateMap_eq_iff (g := x.ofConv)).mp
      ⟨g', AlgHom.ext fun h ↦ DFunLike.congr_fun hg h⟩
  -- The factors of `x` reduce to the factors of its reduction, by uniqueness.
  refine ⟨v', hv', z', hz', u', hu', h, eq_of_unipotent_mul_levi_mul_unipotent_eq
    (unipotent_le_comap _ hv') hv (levi_le_comap _ hz') hz (unipotent_le_comap _ hu') hu ?_⟩
  rw [← map_mul, ← map_mul, h, ← hx]

/-- **A point that reduces into the parabolic subgroup lies in the big cell.** If the reduction of
`x ∈ G(A)` modulo an ideal in the Jacobson radical lies in `P(λ)`, then `x = v p` with
`v ∈ U(-λ)(A)` and `p ∈ P(λ)(A)`. -/
theorem exists_unipotent_mul_parabolic_eq_of_mapValue_mk_mem (l : H →ₐc[R] LaurentPolynomial R)
    {I : Ideal A} (hI : I ≤ Ideal.jacobson ⊥) {x : WithConv (H →ₐ[R] A)}
    (hx : AlgHom.mapValue (Ideal.Quotient.mkₐ R I) x ∈ parabolic (A ⧸ I) l) :
    ∃ v ∈ unipotent A l.oppositeCocharacter, ∃ p ∈ parabolic A l, v * p = x := by
  obtain ⟨u, hu, z, hz, h⟩ := exists_mem_unipotent_mem_levi hx
  have hu' := conj_mem_unipotent (levi_le_parabolic (inv_mem hz)) hu
  obtain ⟨v, hv, z', hz', u', hu', h', -⟩ := l.exists_mul_mul_eq_of_mapValue_mk_eq hI (one_mem _)
    hz hu' (x := x) (by rw [h]; group)
  exact ⟨v, hv, z' * u', mul_mem (levi_le_parabolic hz') (unipotent_le_parabolic hu'), by
    rw [← mul_assoc, h']⟩

end BialgHom

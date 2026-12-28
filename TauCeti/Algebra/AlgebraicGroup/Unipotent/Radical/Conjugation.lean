/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Unipotent.Radical.Isomorphism

/-!
# Unipotent radicals of conjugate subgroups

Let `N` be a closed subgroup of an affine group `G` of finite type over a field. Its unipotent
radical `R_u(N)` is a closed subgroup of `G`, cut out by the functions whose restriction to `N`
vanishes on `R_u(N)`. This file proves that `R_u(g N g⁻¹) = g R_u(N) g⁻¹` for every rational point
`g` of `G`. In particular a rational point normalizing `N` normalizes `R_u(N)`.

## Main declarations

* `TauCeti.HopfIdeal.conjugate_comapOfSurjective_unipotentRadicalDefiningIdeal`: the unipotent
  radical of a conjugate subgroup is the conjugate of the unipotent radical.

## References

* J. S. Milne, *Algebraic Groups* (2017), §6.g.
-/

public section

open CategoryTheory

universe u

namespace TauCeti.HopfIdeal

variable {k : Type u} [Field k] {H : FiniteTypeCommHopfAlgCat.{u, u} k}

/-- **Unipotent radicals of conjugate subgroups.** Inside the ambient group `G`, the unipotent
radical of `g N g⁻¹` is the conjugate by `g` of the unipotent radical of `N`. -/
theorem conjugate_comapOfSurjective_unipotentRadicalDefiningIdeal (I : HopfIdeal k H)
    (g : WithConv (H →ₐ[k] k)) :
    ((FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
      (FiniteTypeCommHopfAlgCat.quotient H I)).comapOfSurjective
        (CommHopfAlgCat.mkQuotient H.obj I).hom
        (CommHopfAlgCat.mkQuotient_surjective _ _)).conjugate g =
      (FiniteTypeCommHopfAlgCat.unipotentRadicalDefiningIdeal
        (FiniteTypeCommHopfAlgCat.quotient H (I.conjugate g))).comapOfSurjective
          (CommHopfAlgCat.mkQuotient H.obj (I.conjugate g)).hom
          (CommHopfAlgCat.mkQuotient_surjective _ _) := by
  -- Conjugation by `g` identifies `g N g⁻¹` with `N`, hence also their unipotent radicals.
  let e : FiniteTypeCommHopfAlgCat.quotient H (I.conjugate g) ≅
      FiniteTypeCommHopfAlgCat.quotient H I := ObjectProperty.isoMk _
    (_root_.CommHopfAlgCat.isoMk (I.quotientConjugationEquiv (I.conjugate g) g rfl))
  ext x
  have h : FiniteTypeCommHopfAlgCat.toBialgHom e.hom
      ((CommHopfAlgCat.mkQuotient H.obj (I.conjugate g)).hom x) =
        (CommHopfAlgCat.mkQuotient H.obj I).hom (HopfAlgebra.pointConjugationAlgHom g x) :=
    I.quotientConjugationEquiv_mk (I.conjugate g) g rfl x
  rw [mem_conjugate, mem_comapOfSurjective, mem_comapOfSurjective, ← h,
    ← FiniteTypeCommHopfAlgCat.comapOfSurjective_unipotentRadicalDefiningIdeal e,
    mem_comapOfSurjective]

end TauCeti.HopfIdeal

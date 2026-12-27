/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.ClosedImmersion.Parabolic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Unipotent.Representability
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Points.Order

/-!
# Defining ideals of dynamic subgroups under closed immersions

A closed immersion identifies the dynamic parabolic, Levi and unipotent subgroup with the
scheme-theoretic inverse images of the corresponding ambient subgroups. This file expresses
that compatibility as equality of defining Hopf ideals. In particular, differentiating these
equalities allows a faithful matrix representation to compute dynamic tangent spaces.
Read in the ambient group, the dynamic parabolic and unipotent subgroups of a closed subgroup `Z`
are the intersections `Z ∩ P_G(λ)` and `Z ∩ U_G(λ)`, and its dynamic Levi subgroup is
`Z ∩ Z_G(λ)`.

The comparison retains the infinitesimal structure; no reducedness or smoothness
assumption is required.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter WithConv

namespace BialgHom

universe u v w

variable {R : Type u} {H : Type v} {K : Type w}
  [CommRing R] [CommRing H] [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- A homomorphism of affine groups carries the dynamic parabolic subgroup of a cocharacter `l` into
that of the composite cocharacter: the coordinate map `φ` carries the ideal of the latter into that
of the former. -/
theorem apply_mem_parabolicDefiningHopfIdeal (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R)
    {x : H} (hx : x ∈ parabolicDefiningHopfIdeal (l.comp φ)) :
    φ x ∈ parabolicDefiningHopfIdeal l := by
  -- Test on the generic point of the parabolic subgroup of `l`.
  let q := Ideal.Quotient.mkₐ R (parabolicDefiningHopfIdeal l).toIdeal
  have hq : toConv q ∈ parabolic (K ⧸ (parabolicDefiningHopfIdeal l).toIdeal) l := by
    rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal,
      CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
    exact fun y hy ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hy
  have h := mapDomain_mem_parabolic φ l hq
  rw [← quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at h
  exact Ideal.Quotient.eq_zero_iff_mem.mp
    ((mapDomain_apply_apply φ _ x).symm.trans (h x hx))

/-- The dynamic parabolic of a closed subgroup is the scheme-theoretic inverse image
of the ambient dynamic parabolic. -/
theorem parabolicDefiningHopfIdeal_eq_map_of_surjective
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    parabolicDefiningHopfIdeal l = (parabolicDefiningHopfIdeal (l.comp φ)).map φ := by
  -- Use the all-algebra point criteria of Dynamic.ClosedImmersion.Parabolic and
  -- HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq.
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := _root_.CommHopfAlgCat.of R K)
  intro A
  ext g
  rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal,
    mem_parabolic_iff_of_surjective φ hφ l g,
    ← quotientPointsSubgroup_parabolicDefiningHopfIdeal]
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  simp only [HopfIdeal.mem_map_iff_of_surjective hφ, BialgHom.mapDomain_apply_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- The dynamic Levi subgroup of a closed subgroup is the scheme-theoretic inverse image of the
ambient dynamic Levi subgroup. -/
theorem leviDefiningHopfIdeal_eq_map_of_surjective
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    leviDefiningHopfIdeal l = (leviDefiningHopfIdeal (l.comp φ)).map φ := by
  rw [leviDefiningHopfIdeal_def, leviDefiningHopfIdeal_def, HopfIdeal.map_sup,
    parabolicDefiningHopfIdeal_eq_map_of_surjective φ hφ l,
    parabolicDefiningHopfIdeal_eq_map_of_surjective φ hφ l.oppositeCocharacter,
    oppositeCocharacter_comp]

/-- The dynamic unipotent subgroup of a closed subgroup is the scheme-theoretic inverse
image of the ambient dynamic unipotent subgroup. -/
theorem unipotentDefiningHopfIdeal_eq_map_of_surjective
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    l.unipotentDefiningHopfIdeal = ((l.comp φ).unipotentDefiningHopfIdeal).map φ := by
  apply HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq
    (H := _root_.CommHopfAlgCat.of R K)
  intro A
  ext g
  rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal,
    mem_unipotent_iff_of_surjective φ hφ l g,
    ← quotientPointsSubgroup_unipotentDefiningHopfIdeal]
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff,
    CommHopfAlgCat.mem_quotientPointsSubgroup_iff]
  simp only [HopfIdeal.mem_map_iff_of_surjective hφ, BialgHom.mapDomain_apply_apply,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]

/-- A commutative closed subgroup of `G` that contains the image of a cocharacter `l` lies in the
dynamic Levi subgroup `Z(l)`. -/
theorem leviDefiningHopfIdeal_le_of_forall_apply_eq_zero {l : H →ₐc[R] LaurentPolynomial R}
    {I : HopfIdeal R H} [Coalgebra.IsCocomm R (H ⧸ I.toIdeal)] (hl : ∀ x ∈ I, l x = 0) :
    leviDefiningHopfIdeal l ≤ I := by
  have hm := Bialgebra.Quotient.mkBialgHom_surjective (R := R) I.toIdeal
  let l' : (H ⧸ I.toIdeal) →ₐc[R] LaurentPolynomial R := Bialgebra.Quotient.liftBialgHom _ l hl
  have hl' : l'.comp (Bialgebra.Quotient.mkBialgHom I.toIdeal) = l :=
    Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
  have hbot : leviDefiningHopfIdeal l' = ⊥ :=
    HopfIdeal.eq_of_forall_quotientPointsSubgroup_eq (H := .of R (H ⧸ I.toIdeal)) fun A ↦ by
      rw [quotientPointsSubgroup_leviDefiningHopfIdeal, levi_eq_top,
        CommHopfAlgCat.quotientPointsSubgroup_bot]
  rwa [leviDefiningHopfIdeal_eq_map_of_surjective _ hm, hl', HopfIdeal.map_eq_bot_iff_le_ker _ _ hm,
    HopfIdeal.kerOfSurjective_mkBialgHom] at hbot

/-- Pulling back the defining ideal of the dynamic parabolic of a closed subgroup `Z` along
`H → O(Z)` gives the ideal of `Z ∩ P_G(λ)`: the image of that parabolic under `Z ↪ G` is the
intersection of `Z` with the ambient dynamic parabolic. -/
theorem comapOfSurjective_parabolicDefiningHopfIdeal
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    (parabolicDefiningHopfIdeal l).comapOfSurjective φ hφ =
      parabolicDefiningHopfIdeal (l.comp φ) ⊔ HopfIdeal.kerOfSurjective φ hφ := by
  rw [parabolicDefiningHopfIdeal_eq_map_of_surjective φ hφ l, HopfIdeal.comapOfSurjective_map]

/-- Pulling back the defining ideal of the dynamic unipotent subgroup of a closed subgroup `Z`
along `H → O(Z)` gives the ideal of `Z ∩ U_G(λ)`: the image of that subgroup under `Z ↪ G` is the
intersection of `Z` with the ambient dynamic unipotent subgroup. -/
theorem comapOfSurjective_unipotentDefiningHopfIdeal
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    l.unipotentDefiningHopfIdeal.comapOfSurjective φ hφ =
      (l.comp φ).unipotentDefiningHopfIdeal ⊔ HopfIdeal.kerOfSurjective φ hφ := by
  rw [unipotentDefiningHopfIdeal_eq_map_of_surjective φ hφ l, HopfIdeal.comapOfSurjective_map]

/-- Regard `λ` as a cocharacter of its dynamic parabolic `P(λ)`. Its dynamic parabolic is then
the whole of `P(λ)`. -/
@[simp]
theorem parabolicDefiningHopfIdeal_parabolicCocharacter (l : H →ₐc[R] LaurentPolynomial R) :
    parabolicDefiningHopfIdeal l.parabolicCocharacter = ⊥ := by
  have hs : Function.Surjective
      (Bialgebra.Quotient.mkBialgHom (R := R) (parabolicDefiningHopfIdeal l).toIdeal) :=
    Bialgebra.Quotient.mkBialgHom_surjective _
  rw [parabolicDefiningHopfIdeal_eq_map_of_surjective _ hs,
    parabolicCocharacter_comp_mkBialgHom, HopfIdeal.map_eq_bot_iff_le_ker _ _ hs,
    HopfIdeal.kerOfSurjective_mkBialgHom]

/-- A function on `P(λ)` lies in the defining ideal of the dynamic Levi of the restricted
cocharacter exactly when it vanishes on the ambient dynamic Levi `Z(λ)`. -/
theorem mem_leviDefiningHopfIdeal_parabolicCocharacter_iff (l : H →ₐc[R] LaurentPolynomial R)
    {x : H ⧸ (parabolicDefiningHopfIdeal l).toIdeal} :
    x ∈ leviDefiningHopfIdeal l.parabolicCocharacter ↔
      (CommHopfAlgCat.quotientMapOfLe (.of R H)
        (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).hom x = 0 := by
  rw [leviDefiningHopfIdeal_eq_map_of_surjective _ (Bialgebra.Quotient.mkBialgHom_surjective _),
    parabolicCocharacter_comp_mkBialgHom,
    ← CommHopfAlgCat.kerOfSurjective_quotientMapOfLe (.of R H)
      (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l), HopfIdeal.mem_kerOfSurjective,
    CommHopfAlgCat.quotientMapOfLe, CommHopfAlgCat.hom_ofHom]

end BialgHom

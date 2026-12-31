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
For a homomorphism that need not be a closed immersion there is an inclusion of these ideals.
Read in the ambient group, the dynamic parabolic and unipotent subgroups of a closed subgroup `Z`
are the intersections `Z ∩ P_G(λ)` and `Z ∩ U_G(λ)`, and its dynamic Levi subgroup is
`Z ∩ Z_G(λ)`.

The comparison retains the infinitesimal structure; no reducedness or smoothness
assumption is required.

## References

* B. Conrad, O. Gabber, G. Prasad, *Pseudo-reductive Groups*, §2.1.
-/

public section

open TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v w

variable {R : Type u} {H : Type v} {K : Type w}
  [CommRing R] [CommRing H] [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- If the homomorphism presented by `φ` maps the points of the closed subgroup of `J` with values
in `K ⧸ J` to points of the closed subgroup of `I`, then `φ` maps `I` into `J`. -/
private theorem map_mem_of_forall_mapDomain_mem {φ : H →ₐc[R] K} {I : HopfIdeal R H}
    {J : HopfIdeal R K}
    (h : ∀ g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R K) J (.of R (K ⧸ J.toIdeal)),
      φ.mapDomain g ∈ CommHopfAlgCat.quotientPointsSubgroup (.of R H) I (.of R (K ⧸ J.toIdeal)))
    {a : H} (ha : a ∈ I) : φ a ∈ J := by
  -- Apply this to the universal point of the closed subgroup of `J`.
  have hu := h _ (CommHopfAlgCat.toConv_comp_mkₐ_mem_quotientPointsSubgroup (.of R K) J
    (.of R (K ⧸ J.toIdeal)) (.id R _))
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hu
  simpa [Ideal.Quotient.eq_zero_iff_mem] using hu a ha

/-- **A homomorphism `G' → G` maps the dynamic parabolic subgroup of a cocharacter of `G'` to that
of the resulting cocharacter of `G`.** In coordinates: if `φ` presents the homomorphism, then `φ h`
vanishes on the subgroup of `G'` when `h` vanishes on the subgroup of `G`. The homomorphism need
not be a closed immersion. -/
theorem map_mem_parabolicDefiningHopfIdeal (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R)
    {h : H} (hh : h ∈ parabolicDefiningHopfIdeal (l.comp φ)) : φ h ∈ parabolicDefiningHopfIdeal l :=
  map_mem_of_forall_mapDomain_mem (fun g hg ↦ by
    rw [quotientPointsSubgroup_parabolicDefiningHopfIdeal] at hg ⊢
    exact mapDomain_mem_parabolic φ l hg) hh

/-- **A homomorphism `G' → G` maps the dynamic Levi subgroup of a cocharacter of `G'` to that of the
resulting cocharacter of `G`**, in the coordinates of `map_mem_parabolicDefiningHopfIdeal`. -/
theorem map_mem_leviDefiningHopfIdeal (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R)
    {h : H} (hh : h ∈ leviDefiningHopfIdeal (l.comp φ)) : φ h ∈ leviDefiningHopfIdeal l :=
  map_mem_of_forall_mapDomain_mem (fun g hg ↦ by
    rw [quotientPointsSubgroup_leviDefiningHopfIdeal] at hg ⊢
    exact mapDomain_mem_levi φ l hg) hh

/-- **A homomorphism `G' → G` maps the dynamic unipotent subgroup of a cocharacter of `G'` to that
of the resulting cocharacter of `G`**, in the coordinates of
`map_mem_parabolicDefiningHopfIdeal`. -/
theorem map_mem_unipotentDefiningHopfIdeal (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R)
    {h : H} (hh : h ∈ (l.comp φ).unipotentDefiningHopfIdeal) : φ h ∈ l.unipotentDefiningHopfIdeal :=
  map_mem_of_forall_mapDomain_mem (fun g hg ↦ by
    rw [quotientPointsSubgroup_unipotentDefiningHopfIdeal] at hg ⊢
    exact mapDomain_mem_unipotent φ l hg) hh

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

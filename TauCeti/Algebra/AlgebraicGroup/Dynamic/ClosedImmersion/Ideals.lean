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

open WithConv TauCeti TauCeti.Cocharacter

namespace BialgHom

universe u v w

variable {R : Type u} {H : Type v} {K : Type w}
  [CommRing R] [CommRing H] [CommRing K] [HopfAlgebra R H] [HopfAlgebra R K]

/-- **A homomorphism `G' → G` maps the dynamic parabolic subgroup of a cocharacter of `G'` to that
of the resulting cocharacter of `G`.** In coordinates: if `φ` presents the homomorphism, then `φ h`
vanishes on the subgroup of `G'` when `h` vanishes on the subgroup of `G`. The homomorphism need
not be a closed immersion. -/
theorem map_mem_parabolicDefiningHopfIdeal (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R)
    {h : H} (hh : h ∈ parabolicDefiningHopfIdeal (l.comp φ)) :
    φ h ∈ parabolicDefiningHopfIdeal l := by
  -- Map the universal point of the dynamic parabolic subgroup of `l`.
  have h1 := mapDomain_mem_parabolic φ l (toConv_comp_mkₐ_mem_parabolic l (.id R _))
  simpa [Ideal.Quotient.eq_zero_iff_mem] using (mem_parabolic_iff_toIdeal_le_ker _ _).mp h1 hh

/-- **A homomorphism `G' → G` maps the dynamic Levi subgroup of a cocharacter of `G'` to that of the
resulting cocharacter of `G`**, in the coordinates of `map_mem_parabolicDefiningHopfIdeal`. -/
theorem map_mem_leviDefiningHopfIdeal (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R)
    {h : H} (hh : h ∈ leviDefiningHopfIdeal (l.comp φ)) : φ h ∈ leviDefiningHopfIdeal l := by
  rw [leviDefiningHopfIdeal_def, HopfIdeal.mem_sup] at hh ⊢
  obtain ⟨a, ha, b, hb, rfl⟩ := hh
  rw [oppositeCocharacter_comp] at hb
  exact ⟨φ a, map_mem_parabolicDefiningHopfIdeal φ l ha, φ b,
    map_mem_parabolicDefiningHopfIdeal φ _ hb, (map_add φ a b).symm⟩

/-- **A homomorphism `G' → G` maps the dynamic unipotent subgroup of a cocharacter of `G'` to that
of the resulting cocharacter of `G`**, in the coordinates of
`map_mem_parabolicDefiningHopfIdeal`. -/
theorem map_mem_unipotentDefiningHopfIdeal (φ : H →ₐc[R] K) (l : K →ₐc[R] LaurentPolynomial R)
    {h : H} (hh : h ∈ (l.comp φ).unipotentDefiningHopfIdeal) :
    φ h ∈ l.unipotentDefiningHopfIdeal := by
  -- Map the universal point of the dynamic unipotent subgroup of `l`.
  have h1 := mapDomain_mem_unipotent φ l (l.toConv_comp_mkₐ_mem_unipotent (.id R _))
  simpa [Ideal.Quotient.eq_zero_iff_mem] using (mem_unipotent_iff_toIdeal_le_ker _ _).mp h1 hh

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

/-- For a cocharacter factoring through a closed subgroup, the defining ideal of its
dynamic parabolic in that subgroup is the image of the ambient defining ideal. -/
theorem parabolicDefiningHopfIdeal_liftBialgHom
    {I : HopfIdeal R H} {l : H →ₐc[R] LaurentPolynomial R}
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    parabolicDefiningHopfIdeal (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI) =
      (parabolicDefiningHopfIdeal l).map (Bialgebra.Quotient.mkBialgHom I.toIdeal) := by
  simpa only [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] using
    parabolicDefiningHopfIdeal_eq_map_of_surjective _
      (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)
      (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI)

/-- For a cocharacter factoring through a closed subgroup, the defining ideal of its
dynamic Levi in that subgroup is the image of the ambient defining ideal. -/
theorem leviDefiningHopfIdeal_liftBialgHom
    {I : HopfIdeal R H} {l : H →ₐc[R] LaurentPolynomial R}
    (hI : I.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom) :
    leviDefiningHopfIdeal (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI) =
      (leviDefiningHopfIdeal l).map (Bialgebra.Quotient.mkBialgHom I.toIdeal) := by
  simpa only [Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom] using
    leviDefiningHopfIdeal_eq_map_of_surjective _
      (Bialgebra.Quotient.mkBialgHom_surjective I.toIdeal)
      (Bialgebra.Quotient.liftBialgHom I.toIdeal l hI)

/-- **Containment in no proper dynamic parabolic of a closed subgroup.** Let `J` define a closed
subgroup `Z` of `G`, and let `Γ` be a subgroup of `G(A)` that lies in `Z(A)`. Then `P_Z(λ) = Z` for
each cocharacter `λ` of `Z` with `Γ ≤ P_Z(λ)`, if and only if `P_G(λ)` contains `Z` for each
cocharacter `λ` of `G` with values in `Z` and `Γ ≤ P_G(λ)`. -/
theorem forall_parabolicDefiningHopfIdeal_eq_bot_iff {A : Type*} [CommRing A] [Algebra R A]
    {J : HopfIdeal R H} {Γ : Subgroup (WithConv (H →ₐ[R] A))}
    (hΓJ : Γ ≤ (mapDomain (A := A) (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal)).range) :
    (∀ l : H ⧸ J.toIdeal →ₐc[R] LaurentPolynomial R,
      Γ.comap (mapDomain (A := A) (Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal)) ≤
        parabolic A l → parabolicDefiningHopfIdeal l = ⊥) ↔
    ∀ l : H →ₐc[R] LaurentPolynomial R, J.toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom →
      Γ ≤ parabolic A l → parabolicDefiningHopfIdeal l ≤ J := by
  let q := Bialgebra.Quotient.mkBialgHom (R := R) J.toIdeal
  have hq : Function.Surjective q := Bialgebra.Quotient.mkBialgHom_surjective _
  have hP (l : H ⧸ J.toIdeal →ₐc[R] LaurentPolynomial R) :
      parabolicDefiningHopfIdeal l = ⊥ ↔ parabolicDefiningHopfIdeal (l.comp q) ≤ J := by
    rw [parabolicDefiningHopfIdeal_eq_map_of_surjective q hq,
      HopfIdeal.map_eq_bot_iff_le_ker _ _ hq, HopfIdeal.kerOfSurjective_mkBialgHom]
  have hΓ (l : H ⧸ J.toIdeal →ₐc[R] LaurentPolynomial R) :
      Γ.comap (mapDomain (A := A) q) ≤ parabolic A l ↔ Γ ≤ parabolic A (l.comp q) := by
    refine ⟨fun h g hg ↦ ?_, fun h x hx ↦ (mem_parabolic_iff_of_surjective q hq l x).mpr (h hx)⟩
    obtain ⟨x, rfl⟩ := hΓJ hg
    exact mapDomain_mem_parabolic q l (h hg)
  refine ⟨fun h l hl hg ↦ ?_, fun h l hl ↦ (hP l).mpr (h _ ?_ ((hΓ l).mp hl))⟩
  · let l' := Bialgebra.Quotient.liftBialgHom J.toIdeal l hl
    have hl' : l'.comp q = l := Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom ..
    rw [← hl', ← hP]
    exact h l' ((hΓ l').mpr (by rwa [hl']))
  · intro x hx
    simp [q, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.mpr hx]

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

/-- Pulling back the defining ideal of the dynamic Levi subgroup of a closed subgroup `Z` along
`H → O(Z)` gives the ideal of `Z ∩ Z_G(λ)`: the image of that subgroup under `Z ↪ G` is the
intersection of `Z` with the ambient dynamic Levi subgroup. -/
theorem comapOfSurjective_leviDefiningHopfIdeal
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    (leviDefiningHopfIdeal l).comapOfSurjective φ hφ =
      leviDefiningHopfIdeal (l.comp φ) ⊔ HopfIdeal.kerOfSurjective φ hφ := by
  rw [leviDefiningHopfIdeal_eq_map_of_surjective φ hφ l, HopfIdeal.comapOfSurjective_map]

/-- An isomorphism of groups carries the dynamic parabolic subgroup of a cocharacter to that of its
image. -/
theorem comapOfSurjective_parabolicDefiningHopfIdeal_of_injective
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ) (hinj : Function.Injective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    (parabolicDefiningHopfIdeal l).comapOfSurjective φ hφ =
      parabolicDefiningHopfIdeal (l.comp φ) := by
  rw [comapOfSurjective_parabolicDefiningHopfIdeal,
    (HopfIdeal.kerOfSurjective_eq_bot_iff φ hφ).mpr hinj, sup_bot_eq]

/-- An isomorphism of groups carries the dynamic unipotent subgroup of a cocharacter to that of its
image. -/
theorem comapOfSurjective_unipotentDefiningHopfIdeal_of_injective
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ) (hinj : Function.Injective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    l.unipotentDefiningHopfIdeal.comapOfSurjective φ hφ =
      (l.comp φ).unipotentDefiningHopfIdeal := by
  rw [comapOfSurjective_unipotentDefiningHopfIdeal,
    (HopfIdeal.kerOfSurjective_eq_bot_iff φ hφ).mpr hinj, sup_bot_eq]

/-- An isomorphism of groups carries the dynamic Levi subgroup of a cocharacter to that of its
image. -/
theorem comapOfSurjective_leviDefiningHopfIdeal_of_injective
    (φ : H →ₐc[R] K) (hφ : Function.Surjective φ) (hinj : Function.Injective φ)
    (l : K →ₐc[R] LaurentPolynomial R) :
    (leviDefiningHopfIdeal l).comapOfSurjective φ hφ =
      leviDefiningHopfIdeal (l.comp φ) := by
  rw [comapOfSurjective_leviDefiningHopfIdeal,
    (HopfIdeal.kerOfSurjective_eq_bot_iff φ hφ).mpr hinj, sup_bot_eq]

/-- A commutative closed subgroup `Z` containing the image of a cocharacter `λ` is contained in the
centralizer `Z_G(λ)`. Hopf ideals reverse inclusions of closed subgroups. -/
theorem leviDefiningHopfIdeal_le_of_le_ker {I : HopfIdeal R H}
    [Coalgebra.IsCocomm R (H ⧸ I.toIdeal)] {l : H →ₐc[R] LaurentPolynomial R}
    (h : I.toIdeal ≤ RingHom.ker (l : H →ₐ[R] LaurentPolynomial R).toRingHom) :
    leviDefiningHopfIdeal l ≤ I := by
  have hs := Bialgebra.Quotient.mkBialgHom_surjective (R := R) I.toIdeal
  have hl := leviDefiningHopfIdeal_eq_map_of_surjective _ hs
    (Bialgebra.Quotient.liftBialgHom I.toIdeal l h)
  rwa [leviDefiningHopfIdeal_eq_bot, Bialgebra.Quotient.liftBialgHom_comp_mkBialgHom, eq_comm,
    HopfIdeal.map_eq_bot_iff_le_ker _ _ hs, HopfIdeal.kerOfSurjective_mkBialgHom] at hl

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

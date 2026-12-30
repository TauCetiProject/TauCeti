/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.Algebra.AlgebraicGroup.CongruenceSubgroup.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Opposite
import TauCeti.Algebra.AlgebraicGroup.Dynamic.BigCell.Reduction

/-!
# Iwahori factorizations of congruence subgroups

Let `λ : 𝔾ₘ → G` be a cocharacter of a smooth affine group `G = Spec H` over a commutative ring `R`,
with opposite unipotent subgroups `U(-λ)` and `U(λ)` and centralizer `Z(λ)`. Let `I` be an ideal
contained in the Jacobson radical of an `R`-algebra `A`. This file proves that the following
subgroups `K` of `G(A)` are the products of their intersections with the three subgroups,

  `K = (K ∩ U(-λ)) (K ∩ Z(λ)) (K ∩ U(λ))`:

* the congruence subgroup `K_I = ker (G(A) → G(A ⧸ I))`, for every `λ`
  (`TauCeti.Cocharacter.exists_mul_mul_eq_of_mem_congruenceSubgroup`);
* the subgroup `TauCeti.Cocharacter.parabolicCongruenceSubgroup l I` of the points whose reduction
  modulo `I` lies in the parabolic `P(λ)(A ⧸ I)`. It is the product
  `(K_I ∩ U(-λ)) · Z(λ)(A) · U(λ)(A)`
  (`TauCeti.Cocharacter.mem_parabolicCongruenceSubgroup_iff_exists_mul_mul_eq`). When `G` is a split
  reductive group over the valuation ring of a local field, `I` is the maximal ideal and `λ` is
  regular, this is an Iwahori subgroup;
* more generally, the preimage of any subgroup of `G(A ⧸ I)` that has such a factorization
  (`TauCeti.Cocharacter.exists_mul_mul_eq_of_mem_comap`).

The three factors are unique by `TauCeti.Cocharacter.eq_of_unipotent_mul_levi_mul_unipotent_eq`. The
factorization in the opposite order follows by inversion. It is stated in
`TauCeti.Cocharacter.exists_eq_mul_mul_of_mem_map` for the image of `K` in `G(B)`, where `B` is an
extension of `A`, for instance the fraction field of a valuation ring. There it has the form used
for the action of `K` on representations of `G(B)`, with the middle factor in the preimage of `K`
under the inclusion of `Z(λ)(B)`.

The hypothesis on `I` cannot be omitted. In `SL₂(ℤ)` the congruence subgroup of level `5` contains
`!![11, 5; 35, 16]`, which is not the product of a lower unitriangular, a diagonal and an upper
unitriangular matrix over `ℤ` because its upper left entry is not a unit.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §1.4.
* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local I*, Publ. Math. IHÉS 41 (1972),
  Proposition (6.4.9).
* B. Conrad, O. Gabber and G. Prasad, *Pseudo-reductive Groups*, Proposition 2.1.8.
-/

public section

open WithConv TauCeti.HopfAlgebra

namespace TauCeti.Cocharacter

variable {R H A : Type*} [CommRing R] [CommRing H] [HopfAlgebra R H] [CommRing A]
  [Algebra R A] {l : H →ₐc[R] LaurentPolynomial R} {I : Ideal A}

/-- **Iwahori factorizations lift from the reduction.** Let `I` lie in the Jacobson radical of `A`.
If every element of a subgroup `K` of `G(A ⧸ I)` is a product of elements of `K ∩ U(-λ)`, `K ∩ Z(λ)`
and `K ∩ U(λ)`, then the preimage of `K` in `G(A)` has the same property. -/
theorem exists_mul_mul_eq_of_mem_comap [Algebra.Smooth R H] (hI : I ≤ Ideal.jacobson ⊥)
    {K : Subgroup (WithConv (H →ₐ[R] A ⧸ I))}
    (hK : ∀ x ∈ K, ∃ v ∈ K ⊓ unipotent (A ⧸ I) l.oppositeCocharacter,
      ∃ z ∈ K ⊓ levi (A ⧸ I) l, ∃ u ∈ K ⊓ unipotent (A ⧸ I) l, v * z * u = x)
    {x : WithConv (H →ₐ[R] A)} (hx : x ∈ K.comap (AlgHom.mapValue (Ideal.Quotient.mkₐ R I))) :
    ∃ v ∈ K.comap (AlgHom.mapValue (Ideal.Quotient.mkₐ R I)) ⊓ unipotent A l.oppositeCocharacter,
      ∃ z ∈ K.comap (AlgHom.mapValue (Ideal.Quotient.mkₐ R I)) ⊓ levi A l,
        ∃ u ∈ K.comap (AlgHom.mapValue (Ideal.Quotient.mkₐ R I)) ⊓ unipotent A l,
          v * z * u = x := by
  obtain ⟨v, ⟨hvK, hv⟩, z, ⟨hzK, hz⟩, u, ⟨huK, hu⟩, h⟩ := hK _ hx
  obtain ⟨v', hv', z', hz', u', hu', h', rfl, rfl, rfl⟩ :=
    l.exists_mul_mul_eq_of_mapValue_mk_eq hI hv hz hu h.symm
  exact ⟨v', ⟨hvK, hv'⟩, z', ⟨hzK, hz'⟩, u', ⟨huK, hu'⟩, h'⟩

/-- **The Iwahori factorization of a congruence subgroup.** For `I` in the Jacobson radical of `A`,
every element of `K_I = ker (G(A) → G(A ⧸ I))` is a product of elements of `K_I ∩ U(-λ)`,
`K_I ∩ Z(λ)` and `K_I ∩ U(λ)`. The subgroup `K_I` does not depend on the cocharacter `λ`. -/
theorem exists_mul_mul_eq_of_mem_congruenceSubgroup [Algebra.Smooth R H]
    (l : H →ₐc[R] LaurentPolynomial R) (hI : I ≤ Ideal.jacobson ⊥)
    {x : WithConv (H →ₐ[R] A)} (hx : x ∈ congruenceSubgroup R H I) :
    ∃ v ∈ congruenceSubgroup R H I ⊓ unipotent A l.oppositeCocharacter,
      ∃ z ∈ congruenceSubgroup R H I ⊓ levi A l,
        ∃ u ∈ congruenceSubgroup R H I ⊓ unipotent A l, v * z * u = x := by
  have h : congruenceSubgroup R H I =
      (⊥ : Subgroup _).comap (AlgHom.mapValue (Ideal.Quotient.mkₐ R I)) := by
    rw [MonoidHom.comap_bot, ker_mapValue_eq_congruenceSubgroup, Ideal.Quotient.mkₐ_ker]
  rw [h] at hx ⊢
  refine exists_mul_mul_eq_of_mem_comap hI (fun x hx ↦ ?_) hx
  exact ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by simpa using (Subgroup.mem_bot.mp hx).symm⟩

/-! ### The preimage of the parabolic of the reduction -/

variable (l I) in
/-- The subgroup of the points of `G(A)` whose reduction modulo `I` lies in the dynamic parabolic
`P(λ)(A ⧸ I)`. -/
noncomputable def parabolicCongruenceSubgroup : Subgroup (WithConv (H →ₐ[R] A)) :=
  (parabolic (A ⧸ I) l).comap (AlgHom.mapValue (Ideal.Quotient.mkₐ R I))

/-- A point lies in `parabolicCongruenceSubgroup l I` exactly when its reduction modulo `I` lies in
the dynamic parabolic. -/
theorem mem_parabolicCongruenceSubgroup_iff {x : WithConv (H →ₐ[R] A)} :
    x ∈ parabolicCongruenceSubgroup l I ↔
      AlgHom.mapValue (Ideal.Quotient.mkₐ R I) x ∈ parabolic (A ⧸ I) l :=
  Iff.rfl

/-- A point lies in `parabolicCongruenceSubgroup l I` exactly when the coefficients in negative
degree of its conjugation family `λ(T) x λ(T)⁻¹` lie in `I`. -/
theorem mem_parabolicCongruenceSubgroup_iff_forall_coeff_conjugate_mem {x : WithConv (H →ₐ[R] A)} :
    x ∈ parabolicCongruenceSubgroup l I ↔
      ∀ h : H, ∀ n : ℤ, n < 0 → ((conjugate A l x).ofConv h).coeff n ∈ I := by
  rw [mem_parabolicCongruenceSubgroup_iff, mem_parabolic_iff_forall_coeff_conjugate_eq_zero,
    ← mapValue_conjugate_mapAlgHom]
  simp only [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply,
    AddMonoidAlgebra.coeff_mapAlgHom, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]

/-- The subgroup `parabolicCongruenceSubgroup l I` grows with the ideal `I`. -/
theorem parabolicCongruenceSubgroup_mono :
    Monotone (parabolicCongruenceSubgroup (A := A) l) := fun _ _ hIJ _ hx ↦
  mem_parabolicCongruenceSubgroup_iff_forall_coeff_conjugate_mem.mpr fun h n hn ↦
    hIJ (mem_parabolicCongruenceSubgroup_iff_forall_coeff_conjugate_mem.mp hx h n hn)

/-- At the unit ideal, `parabolicCongruenceSubgroup l I` is the whole group of points. -/
@[simp]
theorem parabolicCongruenceSubgroup_top : parabolicCongruenceSubgroup l (⊤ : Ideal A) = ⊤ := by
  ext x
  simp [mem_parabolicCongruenceSubgroup_iff_forall_coeff_conjugate_mem]

/-- At the zero ideal, `parabolicCongruenceSubgroup l I` is the dynamic parabolic `P(λ)(A)`. -/
@[simp]
theorem parabolicCongruenceSubgroup_bot :
    parabolicCongruenceSubgroup l (⊥ : Ideal A) = parabolic A l := by
  ext x
  simp only [mem_parabolicCongruenceSubgroup_iff_forall_coeff_conjugate_mem, Ideal.mem_bot,
    mem_parabolic_iff_forall_coeff_conjugate_eq_zero]

/-- The points of the dynamic parabolic over `A` reduce into the dynamic parabolic. -/
theorem parabolic_le_parabolicCongruenceSubgroup :
    parabolic A l ≤ parabolicCongruenceSubgroup l I :=
  parabolic_le_comap _

/-- The points that reduce to the identity reduce into the dynamic parabolic. -/
theorem congruenceSubgroup_le_parabolicCongruenceSubgroup :
    congruenceSubgroup R H I ≤ parabolicCongruenceSubgroup l I := fun x hx ↦ by
  rw [mem_parabolicCongruenceSubgroup_iff, mem_congruenceSubgroup_iff_mapValue_eq_one.mp hx]
  exact one_mem _

/-- A point of `U(-λ)(A)` whose reduction modulo `I` lies in the parabolic `P(λ)` reduces to the
identity. -/
theorem parabolicCongruenceSubgroup_inf_unipotent_oppositeCocharacter :
    parabolicCongruenceSubgroup l I ⊓ unipotent A l.oppositeCocharacter =
      congruenceSubgroup R H I ⊓ unipotent A l.oppositeCocharacter := by
  refine le_antisymm (fun x ⟨hx, hxU⟩ ↦ ⟨?_, hxU⟩)
    (inf_le_inf_right _ congruenceSubgroup_le_parabolicCongruenceSubgroup)
  have h := disjoint_unipotent_parabolic_oppositeCocharacter (A := A ⧸ I) l.oppositeCocharacter
  rw [BialgHom.oppositeCocharacter_oppositeCocharacter] at h
  exact mem_congruenceSubgroup_iff_mapValue_eq_one.mpr
    (Subgroup.disjoint_def.mp h (unipotent_le_comap _ hxU) hx)

/-- **The preimage of the parabolic of the reduction as a product.** For `I` in the Jacobson radical
of `A`, the points of `G(A)` that reduce into `P(λ)(A ⧸ I)` are the products `v z u` with
`v ∈ U(-λ)(A)` reducing to the identity, `z ∈ Z(λ)(A)` and `u ∈ U(λ)(A)`. -/
theorem mem_parabolicCongruenceSubgroup_iff_exists_mul_mul_eq [Algebra.Smooth R H]
    (hI : I ≤ Ideal.jacobson ⊥) {x : WithConv (H →ₐ[R] A)} :
    x ∈ parabolicCongruenceSubgroup l I ↔
      ∃ v ∈ congruenceSubgroup R H I ⊓ unipotent A l.oppositeCocharacter,
        ∃ z ∈ levi A l, ∃ u ∈ unipotent A l, v * z * u = x := by
  constructor
  · intro hx
    obtain ⟨u, hu, z, hz, h⟩ :=
      exists_mem_unipotent_mem_levi (mem_parabolicCongruenceSubgroup_iff.mp hx)
    obtain ⟨v', hv', z', hz', u', hu', h', hv, -, -⟩ :=
      l.exists_mul_mul_eq_of_mapValue_mk_eq hI (one_mem _) hz
        (inv_inv z ▸ conj_mem_unipotent (levi_le_parabolic (inv_mem hz)) hu)
        (by rw [h]; group)
    exact ⟨v', ⟨mem_congruenceSubgroup_iff_mapValue_eq_one.mpr hv, hv'⟩, z', hz', u', hu', h'⟩
  · rintro ⟨v, ⟨hvI, -⟩, z, hz, u, hu, rfl⟩
    exact mul_mem (mul_mem (congruenceSubgroup_le_parabolicCongruenceSubgroup hvI)
      (parabolic_le_parabolicCongruenceSubgroup (levi_le_parabolic hz)))
      (parabolic_le_parabolicCongruenceSubgroup (unipotent_le_parabolic hu))

/-- **The Iwahori factorization of the preimage of the parabolic of the reduction**, in the form of
`TauCeti.Cocharacter.exists_mul_mul_eq_of_mem_congruenceSubgroup`: every element is a product of
elements of its intersections with `U(-λ)(A)`, `Z(λ)(A)` and `U(λ)(A)`. -/
theorem exists_mul_mul_eq_of_mem_parabolicCongruenceSubgroup [Algebra.Smooth R H]
    (hI : I ≤ Ideal.jacobson ⊥) {x : WithConv (H →ₐ[R] A)}
    (hx : x ∈ parabolicCongruenceSubgroup l I) :
    ∃ v ∈ parabolicCongruenceSubgroup l I ⊓ unipotent A l.oppositeCocharacter,
      ∃ z ∈ parabolicCongruenceSubgroup l I ⊓ levi A l,
        ∃ u ∈ parabolicCongruenceSubgroup l I ⊓ unipotent A l, v * z * u = x := by
  obtain ⟨v, hv, z, hz, u, hu, h⟩ :=
    (mem_parabolicCongruenceSubgroup_iff_exists_mul_mul_eq hI).mp hx
  rw [← parabolicCongruenceSubgroup_inf_unipotent_oppositeCocharacter] at hv
  exact ⟨v, hv, z, ⟨parabolic_le_parabolicCongruenceSubgroup (levi_le_parabolic hz), hz⟩, u,
    ⟨parabolic_le_parabolicCongruenceSubgroup (unipotent_le_parabolic hu), hu⟩, h⟩

/-! ### The images in the points over an extension -/

/-- Let every element of a subgroup `K` of `G(A)` be a product of elements of `K ∩ U(-λ)`,
`K ∩ Z(λ)` and `K ∩ U(λ)`. Then the image `K'` of `K` in `G(B)` under a homomorphism `A → B` has a
factorization in the opposite order: every element is a product of elements of `K' ∩ U(λ)(B)`,
`K' ∩ Z(λ)(B)` and `K' ∩ U(-λ)(B)`. -/
theorem exists_eq_mul_mul_of_mem_map {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    {K : Subgroup (WithConv (H →ₐ[R] A))}
    (hK : ∀ x ∈ K, ∃ v ∈ K ⊓ unipotent A l.oppositeCocharacter, ∃ z ∈ K ⊓ levi A l,
      ∃ u ∈ K ⊓ unipotent A l, v * z * u = x)
    {c : WithConv (H →ₐ[R] B)} (hc : c ∈ K.map (AlgHom.mapValue φ)) :
    ∃ n ∈ K.map (AlgHom.mapValue φ) ⊓ unipotent B l,
      ∃ m ∈ (K.map (AlgHom.mapValue φ)).comap (levi B l).subtype,
        ∃ n' ∈ K.map (AlgHom.mapValue φ) ⊓ unipotent B l.oppositeCocharacter,
          c = n * (levi B l).subtype m * n' := by
  obtain ⟨x, hx, rfl⟩ := hc
  obtain ⟨v, hv, z, hz, u, hu, h⟩ := hK _ (inv_mem hx)
  refine ⟨_, ⟨Subgroup.mem_map_of_mem _ (inv_mem hu.1), unipotent_le_comap _ (inv_mem hu.2)⟩,
    ⟨_, levi_le_comap _ (inv_mem hz.2)⟩, Subgroup.mem_map_of_mem _ (inv_mem hz.1), _,
    ⟨Subgroup.mem_map_of_mem _ (inv_mem hv.1), unipotent_le_comap _ (inv_mem hv.2)⟩, ?_⟩
  have hx' : x = u⁻¹ * z⁻¹ * v⁻¹ := by
    rw [← inv_inv x, ← h]
    group
  rw [hx', map_mul, map_mul, Subgroup.subtype_apply]

end TauCeti.Cocharacter

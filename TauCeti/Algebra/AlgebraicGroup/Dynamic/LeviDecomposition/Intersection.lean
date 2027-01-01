/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Basic
public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Stability

/-!
# Intersections of dynamic parabolics

Write `P = L ⋉ U` and `Q = M ⋉ V` for the dynamic decompositions attached to two
commuting cocharacters of an affine group. On points over every commutative algebra,
multiplication gives a bijection

`(M ∩ L) × (V ∩ L) × (M ∩ U) × (V ∩ U) ≃ P ∩ Q`.

This is the unique factorization of Dudas–Michel, *Lectures on finite reductive groups
and their representations*, Proposition 8.9, for dynamic subgroups. The hypothesis says
that the second cocharacter factors through the first Levi. It holds in particular for
cocharacters of a common torus. No smoothness or reductivity is needed.

The key observation is that Levi decomposition restricts to any subgroup preserved by
the limit. First split inside `Q` using the first cocharacter, then split inside `L`
and `U` using the second. Stability of the defining ideals ensures that these restrictions
work even on points over nonreduced rings.

If `U(l) ≤ U(m)` on points, a point of `P(l)` lies in `P(m)` or in `U(m)` exactly when its limit for
`l` does, and the limit for `m` can be taken in stages, first for `l` and then for `m`. This is the
case of two nested parabolic subgroups `P(m) ≤ P(l)` of a reductive group.
-/

public section

open WithConv

namespace TauCeti.Cocharacter

universe u v w

section Nested

variable {R H A : Type*} [CommSemiring R] [Semiring H] [HopfAlgebra R H] [CommSemiring A]
  [Algebra R A] {l m : H →ₐc[R] LaurentPolynomial R}

/-- A subgroup that contains `U(l)(A)` contains a point of `P(l)(A)` exactly when it contains the
limit of this point. -/
theorem limit_mem_iff_of_unipotent_le {K : Subgroup (WithConv (H →ₐ[R] A))}
    (hK : unipotent A l ≤ K) (g : parabolic A l) : limit A l g ∈ K ↔ g.val ∈ K := by
  rw [← K.mul_mem_cancel_left (hK (mul_limit_inv_mem_unipotent g.property)), inv_mul_cancel_right]

/-- If `U(l)(A) ≤ U(m)(A)`, a point of `P(l)(A)` lies in `P(m)(A)` exactly when its limit for `l`
lies in the subgroup `P(m)(A) ∩ Z(l)(A)` of `Z(l)(A)`. -/
theorem limitToLevi_mem_parabolic_subgroupOf_iff (h : unipotent A l ≤ unipotent A m)
    (g : parabolic A l) :
    limitToLevi A l g ∈ (parabolic A m).subgroupOf (levi A l) ↔ g.val ∈ parabolic A m := by
  rw [Subgroup.mem_subgroupOf, coe_limitToLevi_apply,
    limit_mem_iff_of_unipotent_le (h.trans unipotent_le_parabolic)]

/-- **Limits in stages.** If `U(l)(A) ≤ U(m)(A)`, the limit of a point for `m` is the limit for `m`
of its limit for `l`. -/
theorem limit_limit_of_unipotent_le (h : unipotent A l ≤ unipotent A m) (g : parabolic A l)
    (hg : g.val ∈ parabolic A m) :
    limit A m ⟨limit A l g,
      (limit_mem_iff_of_unipotent_le (h.trans unipotent_le_parabolic) g).2 hg⟩ =
        limit A m ⟨g, hg⟩ := by
  -- The points `g` and `limit g` differ by a point of `U(l)`, whose limit for `m` is trivial.
  obtain ⟨hu, hu₁⟩ := mem_unipotent_iff.1 (h (mul_limit_inv_mem_unipotent g.property))
  rw [← mul_inv_eq_one, ← map_inv, ← map_mul, ← inv_eq_one, ← map_inv, ← hu₁]
  exact congrArg _ (Subtype.ext (by simp))

variable (l m) in
/-- `P(m) ∩ Z(l)` normalizes `U(m) ∩ Z(l)` in `Z(l)`. -/
theorem parabolic_subgroupOf_levi_le_normalizer :
    (parabolic A m).subgroupOf (levi A l) ≤
      Subgroup.normalizer ((unipotent A m).subgroupOf (levi A l) : Set (levi A l)) :=
  (Subgroup.comap_mono parabolic_le_normalizer_unipotent).trans (Subgroup.le_normalizer_comap _)

end Nested

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {A : Type w} [CommRing A] [Algebra R A] {l m : H →ₐc[R] LaurentPolynomial R}

/-- For commuting cocharacters the first limit preserves the second parabolic. -/
theorem limit_mem_parabolic_of_le_ker
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    ∀ g : parabolic A l, g.val ∈ parabolic A m → limit A l g ∈ parabolic A m := by
  have hl := (HopfIdeal.toIdeal_le_toIdeal.mpr
    (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal m)).trans
      (leviDefiningHopfIdeal_le_ker_symm h)
  exact limit_mem_of_eq_quotientPointsSubgroup (HopfIdeal.isCocharacterStable_of_le_ker hl)
    (quotientPointsSubgroup_parabolicDefiningHopfIdeal m)

variable (A) in
/-- **Four-factor decomposition of an intersection of dynamic parabolics.** If `m` factors
through the Levi of `l`, each point in both parabolics is uniquely a product of a point
in both Levis, one in each mixed intersection, and one in both unipotent subgroups. -/
noncomputable def parabolicInfEquiv
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    ((↥(levi A m ⊓ levi A l) × ↥(unipotent A m ⊓ levi A l)) ×
      (↥(levi A m ⊓ unipotent A l) × ↥(unipotent A m ⊓ unipotent A l))) ≃
      ↥(parabolic A l ⊓ parabolic A m) := by
  have hm := (HopfIdeal.toIdeal_le_toIdeal.mpr
    (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal l)).trans h
  let eL := leviDecompositionInfEquiv (limit_mem_of_eq_quotientPointsSubgroup
    (HopfIdeal.isCocharacterStable_of_le_ker h)
    (quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of R A)))
  let eU := leviDecompositionInfEquiv (limit_mem_of_eq_quotientPointsSubgroup (A := A)
    (HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal_of_le_ker hm)
    (BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal l))
  let eQ := leviDecompositionInfEquiv (limit_mem_parabolic_of_le_ker (A := A) h)
  exact ((eL.trans (MulEquiv.subgroupCongr (inf_comm _ _)).toEquiv).prodCongr
    (eU.trans (MulEquiv.subgroupCongr (inf_comm _ _)).toEquiv)).trans eQ

/-- The four coordinates multiply in the order common Levi, mixed factors, common
unipotent subgroup. -/
@[simp]
theorem coe_parabolicInfEquiv_apply
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom)
    (x : (↥(levi A m ⊓ levi A l) × ↥(unipotent A m ⊓ levi A l)) ×
      (↥(levi A m ⊓ unipotent A l) × ↥(unipotent A m ⊓ unipotent A l))) :
    (parabolicInfEquiv A h x).val = x.1.1.val * x.1.2.val * (x.2.1.val * x.2.2.val) := by
  simp [parabolicInfEquiv]

section

variable (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom)
  (g : ↥(parabolic A l ⊓ parabolic A m))

/-- Taking the second limit gives the Levi component of the first limit. -/
@[simp]
theorem coe_parabolicInfEquiv_symm_apply_fst_fst :
    ((parabolicInfEquiv A h).symm g).1.1.val =
      let z := limit A l ⟨g.val, g.property.1⟩
      limit A m ⟨z, limit_mem_parabolic_of_le_ker h _ g.property.2⟩ := by
  simp [parabolicInfEquiv]

/-- Removing the second limit gives the unipotent component of the first limit. -/
@[simp]
theorem coe_parabolicInfEquiv_symm_apply_fst_snd :
    ((parabolicInfEquiv A h).symm g).1.2.val =
      let z := limit A l ⟨g.val, g.property.1⟩
      (limit A m ⟨z, limit_mem_parabolic_of_le_ker h _ g.property.2⟩)⁻¹ * z := by
  simp [parabolicInfEquiv]

/-- Taking the second limit gives the Levi component of the first left quotient. -/
@[simp]
theorem coe_parabolicInfEquiv_symm_apply_snd_fst :
    ((parabolicInfEquiv A h).symm g).2.1.val =
      let z := limit A l ⟨g.val, g.property.1⟩
      have hz : z ∈ parabolic A m := limit_mem_parabolic_of_le_ker h _ g.property.2
      let u := z⁻¹ * g.val
      limit A m ⟨u, mul_mem (inv_mem hz) g.property.2⟩ := by
  simp [parabolicInfEquiv]

/-- Removing the second limit gives the unipotent component of the first left quotient. -/
@[simp]
theorem coe_parabolicInfEquiv_symm_apply_snd_snd :
    ((parabolicInfEquiv A h).symm g).2.2.val =
      let z := limit A l ⟨g.val, g.property.1⟩
      have hz : z ∈ parabolic A m := limit_mem_parabolic_of_le_ker h _ g.property.2
      let u := z⁻¹ * g.val
      (limit A m ⟨u, mul_mem (inv_mem hz) g.property.2⟩)⁻¹ * u := by
  simp [parabolicInfEquiv]

end

/-- Change of value algebra acts coordinatewise on the four factors. In particular, for
an endomorphism and `y = x`, a product is fixed exactly when each coordinate is fixed. -/
theorem mapValue_parabolicInfEquiv_eq_iff {B : Type*} [CommRing B] [Algebra R B]
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom)
    (φ : A →ₐ[R] B)
    (x : (↥(levi A m ⊓ levi A l) × ↥(unipotent A m ⊓ levi A l)) ×
      (↥(levi A m ⊓ unipotent A l) × ↥(unipotent A m ⊓ unipotent A l)))
    (y : (↥(levi B m ⊓ levi B l) × ↥(unipotent B m ⊓ levi B l)) ×
      (↥(levi B m ⊓ unipotent B l) × ↥(unipotent B m ⊓ unipotent B l))) :
    AlgHom.mapValue φ (parabolicInfEquiv A h x).val = (parabolicInfEquiv B h y).val ↔
      (AlgHom.mapValue φ x.1.1.val = y.1.1.val ∧ AlgHom.mapValue φ x.1.2.val = y.1.2.val) ∧
      (AlgHom.mapValue φ x.2.1.val = y.2.1.val ∧ AlgHom.mapValue φ x.2.2.val = y.2.2.val) := by
  let z : (↥(levi B m ⊓ levi B l) × ↥(unipotent B m ⊓ levi B l)) ×
      (↥(levi B m ⊓ unipotent B l) × ↥(unipotent B m ⊓ unipotent B l)) :=
    ((⟨AlgHom.mapValue φ x.1.1.val, levi_le_comap φ x.1.1.property.1,
        levi_le_comap φ x.1.1.property.2⟩,
      ⟨AlgHom.mapValue φ x.1.2.val, unipotent_le_comap φ x.1.2.property.1,
        levi_le_comap φ x.1.2.property.2⟩),
     (⟨AlgHom.mapValue φ x.2.1.val, levi_le_comap φ x.2.1.property.1,
        unipotent_le_comap φ x.2.1.property.2⟩,
      ⟨AlgHom.mapValue φ x.2.2.val, unipotent_le_comap φ x.2.2.property.1,
        unipotent_le_comap φ x.2.2.property.2⟩))
  have hz : AlgHom.mapValue φ (parabolicInfEquiv A h x).val = (parabolicInfEquiv B h z).val := by
    simp only [coe_parabolicInfEquiv_apply, map_mul, z]
  rw [hz, Subtype.val_inj, (parabolicInfEquiv B h).injective.eq_iff]
  simp only [Prod.ext_iff, Subtype.ext_iff, z]

end TauCeti.Cocharacter

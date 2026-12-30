/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.Levi.Representability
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
-/

public section

open WithConv

namespace TauCeti.Cocharacter

universe u v w

variable {R : Type u} {H : Type v} [CommRing R] [CommRing H] [HopfAlgebra R H]
  {A : Type w} [CommRing A] [Algebra R A] {l m : H →ₐc[R] LaurentPolynomial R}

/-- The limit of a point in a closed subgroup stable under the cocharacter stays in it. -/
theorem limit_mem_quotientPointsSubgroup {I : HopfIdeal R H} (hI : I.IsCocharacterStable l)
    (g : parabolic A l) (hg : g.val ∈ CommHopfAlgCat.quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R A)) :
    limit A l g ∈ CommHopfAlgCat.quotientPointsSubgroup
      (_root_.CommHopfAlgCat.of R H) I (CommAlgCat.of R A) := by
  rw [CommHopfAlgCat.mem_quotientPointsSubgroup_iff] at hg ⊢
  intro x hx
  rw [limit_apply_eq_coeff_conjugate, coeff_conjugate]
  exact hg _ (HopfIdeal.isCocharacterStable_iff_coeff_mem.mp hI x hx 0)

/-- If one cocharacter factors through the Levi of another, the converse holds too. -/
theorem leviDefiningHopfIdeal_le_ker_symm
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom) :
    (leviDefiningHopfIdeal m).toIdeal ≤ RingHom.ker l.toAlgHom.toRingHom := by
  have hm := HopfIdeal.genericPoint_mem_quotientPointsSubgroup_of_le_ker
    (A := LaurentPolynomial R) h
  rw [quotientPointsSubgroup_leviDefiningHopfIdeal] at hm
  apply (m.mem_levi_iff_toIdeal_le_ker (toConv l.toAlgHom)).mp
  rw [← l.genericPoint_self, mem_levi_iff, conjugate_apply, mul_inv_eq_iff_eq_mul,
    genericPoint_eq_pointsHom l, constPoint_apply, ← AlgHom.mapValue_apply,
    mapValue_pointsHom]
  exact (l.commute_pointsHom_of_mem_levi hm _).eq

variable {K : Subgroup (WithConv (H →ₐ[R] A))}

/-- The unipotent coordinate when the Levi factor is written on the left. -/
theorem limit_inv_mul_mem_unipotent {g : WithConv (H →ₐ[R] A)} (hg : g ∈ parabolic A l) :
    (limit A l ⟨g, hg⟩)⁻¹ * g ∈ unipotent A l := by
  have h := inv_mem (mul_limit_inv_mem_unipotent (inv_mem hg))
  rw [mul_inv_rev, inv_inv, inv_inv] at h
  rw [← map_inv]
  exact h

/-- Multiplication in Levi-first order restricts to a bijection on intersections with
any subgroup preserved by the limit of the cocharacter. -/
noncomputable def leviDecompositionInfEquiv
    (hK : ∀ g : parabolic A l, g.val ∈ K → limit A l g ∈ K) :
    (↥(levi A l ⊓ K) × ↥(unipotent A l ⊓ K)) ≃ ↥(parabolic A l ⊓ K) where
  toFun x := ⟨x.1.val * x.2.val,
    mul_mem ⟨levi_le_parabolic x.1.property.1, x.1.property.2⟩
      ⟨unipotent_le_parabolic x.2.property.1, x.2.property.2⟩⟩
  invFun g :=
    let p : parabolic A l := ⟨g.val, g.property.1⟩
    have hz := hK p g.property.2
    (⟨limit A l p, limit_mem_levi p, hz⟩,
      ⟨(limit A l p)⁻¹ * g.val, limit_inv_mul_mem_unipotent p.property,
        K.mul_mem (K.inv_mem hz) g.property.2⟩)
  left_inv x := by
    have hd : Disjoint (unipotent A l) (levi A l) :=
      disjoint_iff.mpr unipotent_inf_levi
    apply Subgroup.mul_injective_of_disjoint (hd.symm.mono inf_le_left inf_le_left)
    exact mul_inv_cancel_left _ _
  right_inv g := Subtype.ext (mul_inv_cancel_left _ _)

/-- The restricted Levi decomposition in the forward direction is multiplication. -/
@[simp]
theorem coe_leviDecompositionInfEquiv_apply
    (hK : ∀ g : parabolic A l, g.val ∈ K → limit A l g ∈ K)
    (x : ↥(levi A l ⊓ K) × ↥(unipotent A l ⊓ K)) :
    (leviDecompositionInfEquiv hK x).val = x.1.val * x.2.val := (rfl)

/-- The first coordinate of the restricted decomposition is the limit. -/
@[simp]
theorem coe_leviDecompositionInfEquiv_symm_apply_fst
    (hK : ∀ g : parabolic A l, g.val ∈ K → limit A l g ∈ K)
    (g : ↥(parabolic A l ⊓ K)) :
    ((leviDecompositionInfEquiv hK).symm g).1.val = limit A l ⟨g.val, g.property.1⟩ := (rfl)

/-- Removing the limit on the left gives the second coordinate. -/
@[simp]
theorem coe_leviDecompositionInfEquiv_symm_apply_snd
    (hK : ∀ g : parabolic A l, g.val ∈ K → limit A l g ∈ K)
    (g : ↥(parabolic A l ⊓ K)) :
    ((leviDecompositionInfEquiv hK).symm g).2.val =
      (limit A l ⟨g.val, g.property.1⟩)⁻¹ * g.val := (rfl)

private theorem limit_mem_of_stable {I : HopfIdeal R H} (hI : I.IsCocharacterStable l)
    (he : CommHopfAlgCat.quotientPointsSubgroup (_root_.CommHopfAlgCat.of R H) I
      (CommAlgCat.of R A) = K) :
    ∀ g : parabolic A l, g.val ∈ K → limit A l g ∈ K := by
  subst K
  exact limit_mem_quotientPointsSubgroup hI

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
  have hl := (HopfIdeal.toIdeal_le_toIdeal.mpr
    (parabolicDefiningHopfIdeal_le_leviDefiningHopfIdeal m)).trans
      (leviDefiningHopfIdeal_le_ker_symm h)
  let eL := leviDecompositionInfEquiv (limit_mem_of_stable
    (HopfIdeal.isCocharacterStable_of_le_ker h)
    (quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of R A)))
  let eU := leviDecompositionInfEquiv (limit_mem_of_stable (A := A)
    (HopfIdeal.isCocharacterStable_unipotentDefiningHopfIdeal_of_le_ker hm)
    (BialgHom.quotientPointsSubgroup_unipotentDefiningHopfIdeal l))
  let eQ := leviDecompositionInfEquiv (limit_mem_of_stable (A := A)
    (HopfIdeal.isCocharacterStable_of_le_ker hl)
    (quotientPointsSubgroup_parabolicDefiningHopfIdeal m))
  exact ((eL.trans (MulEquiv.subgroupCongr (inf_comm _ _)).toEquiv).prodCongr
    (eU.trans (MulEquiv.subgroupCongr (inf_comm _ _)).toEquiv)).trans eQ

/-- The four coordinates multiply in the order common Levi, mixed factors, common
unipotent subgroup. -/
@[simp]
theorem coe_parabolicInfEquiv_apply
    (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom)
    (x : (↥(levi A m ⊓ levi A l) × ↥(unipotent A m ⊓ levi A l)) ×
      (↥(levi A m ⊓ unipotent A l) × ↥(unipotent A m ⊓ unipotent A l))) :
    (parabolicInfEquiv A h x).val = x.1.1.val * x.1.2.val * (x.2.1.val * x.2.2.val) := (rfl)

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

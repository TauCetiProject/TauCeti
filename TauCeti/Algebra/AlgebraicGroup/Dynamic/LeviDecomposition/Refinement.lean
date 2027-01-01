/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Dynamic.LeviDecomposition.Intersection
public import Mathlib.GroupTheory.Complement
import TauCeti.GroupTheory.GroupExtension.Of.Surjective
import TauCeti.GroupTheory.GroupExtension.Splitting

/-!
# Refining a dynamic parabolic by a second parabolic

Write `P = L ⋉ U` and `Q = M ⋉ V` for the dynamic subgroups of two commuting
cocharacters. On points over every commutative algebra, `(P ∩ Q)U` is the inverse
image of `L ∩ Q` under the Levi projection of `P`. Taking both limits in succession
gives a split projection of this subgroup onto `L ∩ M` with kernel `(L ∩ V)U`.

This is the pointwise splitting for the first assertion of Dudas–Michel, *Lectures on
finite reductive groups and their representations*, Proposition 8.9. The splitting
does not require smoothness or reductivity and does not assert parabolicity.
Subgroup joins here are set products since `P` normalizes `U`.
-/

public section

namespace TauCeti.Cocharacter

universe u v w

section

variable {R : Type u} {H : Type v} {A : Type w} [CommSemiring R] [Semiring H]
  [HopfAlgebra R H] [CommSemiring A] [Algebra R A] {l : H →ₐc[R] LaurentPolynomial R}
  {m : H →ₐc[R] LaurentPolynomial R} {K : Subgroup (WithConv (H →ₐ[R] A))}

/-- The inverse image of a subgroup under the limit is the product of its intersection
with the Levi and the dynamic unipotent subgroup. -/
theorem limit_mem_iff_mem_levi_inf_sup_unipotent (g : parabolic A l) :
    limit A l g ∈ K ↔ g.val ∈ (levi A l ⊓ K) ⊔ unipotent A l := by
  constructor
  · intro hg
    have hz : limit A l g ∈ levi A l ⊓ K := ⟨limit_mem_levi g, hg⟩
    simpa only [mul_inv_cancel_left] using mul_mem (Subgroup.mem_sup_left hz)
      (Subgroup.mem_sup_right (limit_inv_mul_mem_unipotent g.property))
  · intro hg
    rw [← SetLike.mem_coe, Subgroup.coe_mul_of_left_le_normalizer_right _ _
      (inf_le_left.trans (levi_le_parabolic.trans parabolic_le_normalizer_unipotent))] at hg
    obtain ⟨z, hz, u, hu, hzu⟩ := hg
    obtain ⟨huP, hu1⟩ := mem_unipotent_iff.mp hu
    have he : g = (⟨z, levi_le_parabolic hz.1⟩ : parabolic A l) * ⟨u, huP⟩ :=
      Subtype.ext hzu.symm
    rw [he, map_mul, limit_of_mem_levi hz.1, hu1, mul_one]
    exact hz.2

/-- Replacing the Levi by the whole parabolic in the product formula is valid exactly
when the limit preserves the subgroup inside the parabolic. -/
theorem parabolic_inf_sup_unipotent_eq_iff :
    (parabolic A l ⊓ K) ⊔ unipotent A l = (levi A l ⊓ K) ⊔ unipotent A l ↔
      ∀ g : parabolic A l, g.val ∈ K → limit A l g ∈ K := by
  constructor
  · intro he g hg
    rw [limit_mem_iff_mem_levi_inf_sup_unipotent, ← he]
    exact Subgroup.mem_sup_left (Subgroup.mem_inf.mpr ⟨g.property, hg⟩)
  · intro h
    refine le_antisymm (sup_le ?_ le_sup_right)
      (sup_le_sup (inf_le_inf_right _ levi_le_parabolic) le_rfl)
    exact fun g hg ↦ (limit_mem_iff_mem_levi_inf_sup_unipotent ⟨g, hg.1⟩).mp
      (h ⟨g, hg.1⟩ hg.2)

/-- The common Levi embeds in the refinement. -/
theorem levi_inf_le_parabolic_inf_sup_unipotent :
    levi A l ⊓ levi A m ≤ (parabolic A l ⊓ parabolic A m) ⊔ unipotent A l :=
  (inf_le_inf levi_le_parabolic levi_le_parabolic).trans le_sup_left

/-- Change of value algebra preserves the refinement. -/
theorem parabolic_inf_sup_unipotent_le_comap {B : Type*} [CommSemiring B] [Algebra R B]
    (φ : A →ₐ[R] B) :
    (parabolic A l ⊓ parabolic A m) ⊔ unipotent A l ≤
      ((parabolic B l ⊓ parabolic B m) ⊔ unipotent B l).comap (AlgHom.mapValue φ) := by
  refine sup_le (fun g hg ↦ Subgroup.mem_sup_left ?_)
    (fun g hg ↦ Subgroup.mem_sup_right (unipotent_le_comap φ hg))
  exact ⟨parabolic_le_comap φ hg.1, parabolic_le_comap φ hg.2⟩

end

variable {R : Type u} {H : Type v} {A : Type w} [CommRing R] [CommRing H]
  [HopfAlgebra R H] [CommRing A] [Algebra R A] {l m : H →ₐc[R] LaurentPolynomial R}
  (h : (leviDefiningHopfIdeal l).toIdeal ≤ RingHom.ker m.toAlgHom.toRingHom)

include h in
/-- For commuting cocharacters, `(P ∩ Q)U = (L ∩ Q)U`. -/
theorem parabolic_inf_parabolic_sup_unipotent :
    (parabolic A l ⊓ parabolic A m) ⊔ unipotent A l =
      (levi A l ⊓ parabolic A m) ⊔ unipotent A l :=
  parabolic_inf_sup_unipotent_eq_iff.mpr (limit_mem_parabolic_of_le_ker h)

include h in
/-- A point of the first parabolic belongs to the refinement exactly when its limit
belongs to the second parabolic. -/
theorem limit_mem_parabolic_iff_mem_inf_sup_unipotent (g : parabolic A l) :
    limit A l g ∈ parabolic A m ↔ g.val ∈ (parabolic A l ⊓ parabolic A m) ⊔ unipotent A l := by
  rw [limit_mem_iff_mem_levi_inf_sup_unipotent, parabolic_inf_parabolic_sup_unipotent h]

variable (A) in
/-- The projection `(P ∩ Q)U → L ∩ M` obtained by first taking the limit in `P`,
then the limit in `Q`. -/
noncomputable def refinementLimit :
    ↥((parabolic A l ⊓ parabolic A m) ⊔ unipotent A l) →* ↥(levi A l ⊓ levi A m) :=
  let f := (limit A l).comp (Subgroup.inclusion
    (sup_le inf_le_left unipotent_le_parabolic :
      (parabolic A l ⊓ parabolic A m) ⊔ unipotent A l ≤ parabolic A l))
  let q := f.codRestrict (parabolic A m) fun g ↦
    (limit_mem_parabolic_iff_mem_inf_sup_unipotent h ⟨g.val,
      sup_le inf_le_left unipotent_le_parabolic g.property⟩).mpr g.property
  ((limit A m).comp q).codRestrict _ fun g ↦
    ⟨limit_mem_of_eq_quotientPointsSubgroup (HopfIdeal.isCocharacterStable_of_le_ker h)
      (quotientPointsSubgroup_leviDefiningHopfIdeal l (CommAlgCat.of R A)) (q g)
      (limit_mem_levi _), limit_mem_levi (q g)⟩

/-- The ambient point of the projection is the iterated limit. -/
@[simp]
theorem coe_refinementLimit_apply (g : ↥((parabolic A l ⊓ parabolic A m) ⊔ unipotent A l)) :
    (refinementLimit A h g).val =
      let p : parabolic A l :=
        ⟨g.val, sup_le inf_le_left unipotent_le_parabolic g.property⟩
      limit A m ⟨limit A l p, (limit_mem_parabolic_iff_mem_inf_sup_unipotent h p).mpr g.property⟩ :=
  (rfl)

/-- The inclusion of the common Levi splits the iterated limit. -/
@[simp]
theorem refinementLimit_inclusion (z : ↥(levi A l ⊓ levi A m)) :
    refinementLimit A h (Subgroup.inclusion levi_inf_le_parabolic_inf_sup_unipotent z) = z := by
  apply Subtype.ext
  rw [coe_refinementLimit_apply]
  exact (congrArg (limit A m) (Subtype.ext (limit_of_mem_levi z.property.1))).trans
    (limit_of_mem_levi z.property.2)

/-- The kernel of the projection to the common Levi is the product `(L ∩ V)U`. -/
theorem ker_refinementLimit :
    (refinementLimit A h).ker = ((levi A l ⊓ unipotent A m) ⊔ unipotent A l).subgroupOf
      ((parabolic A l ⊓ parabolic A m) ⊔ unipotent A l) := by
  ext g
  let p : parabolic A l := ⟨g.val, sup_le inf_le_left unipotent_le_parabolic g.property⟩
  rw [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, ← Subtype.val_inj,
    coe_refinementLimit_apply, Subgroup.coe_one]
  refine Iff.trans ?_ (limit_mem_iff_mem_levi_inf_sup_unipotent p)
  rw [mem_unipotent_iff]
  exact ⟨fun he ↦ ⟨(limit_mem_parabolic_iff_mem_inf_sup_unipotent h p).mpr g.property, he⟩,
    fun ⟨_, he⟩ ↦ he⟩

include h in
/-- **Unique factorization in the refinement.** Every point of `(P ∩ Q)U` is uniquely
a point of `(L ∩ V)U` times a point of `L ∩ M`. -/
theorem isComplement'_refinement :
    let D := (parabolic A l ⊓ parabolic A m) ⊔ unipotent A l
    (((levi A l ⊓ unipotent A m) ⊔ unipotent A l).subgroupOf D).IsComplement'
      ((levi A l ⊓ levi A m).subgroupOf D) := by
  have hs : Function.Surjective (refinementLimit A h) :=
    fun z ↦ ⟨_, refinementLimit_inclusion h z⟩
  let s : (GroupExtension.ofSurjective hs).Splitting :=
    { __ := Subgroup.inclusion levi_inf_le_parabolic_inf_sup_unipotent
      rightInverse_rightHom z := by
        rw [GroupExtension.ofSurjective_rightHom]
        exact refinementLimit_inclusion h z }
  simpa only [GroupExtension.ofSurjective_inl, Subgroup.range_subtype, ker_refinementLimit,
    s, Subgroup.inclusion_range] using s.isComplement'_range

/-- The projection to the common Levi is natural in the value algebra. -/
theorem mapValue_refinementLimit {B : Type*} [CommRing B] [Algebra R B] (φ : A →ₐ[R] B)
    (g : ↥((parabolic A l ⊓ parabolic A m) ⊔ unipotent A l)) :
    AlgHom.mapValue φ (refinementLimit A h g).val =
      (refinementLimit B h
        ⟨AlgHom.mapValue φ g.val, parabolic_inf_sup_unipotent_le_comap φ g.property⟩).val := by
  simp only [coe_refinementLimit_apply, mapValue_limit]

end TauCeti.Cocharacter

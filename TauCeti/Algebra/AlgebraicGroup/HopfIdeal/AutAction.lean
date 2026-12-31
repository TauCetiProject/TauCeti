/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.InnerConjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.HopfIdeal.Stable

/-!
# The action of automorphisms on closed subgroups

Let `G = Spec H` be an affine group over a commutative ring `R`. The automorphisms of `G` permute
its closed subgroups. In coordinates this is an action of the group `Aut H` on the Hopf ideals of
`H`. The conventions are those of `TauCeti.CommHopfAlgCat.pointsAction`: the coordinate
automorphism `e` acts on points by `x ↦ x ∘ e⁻¹`, and if `I` cuts out the closed subgroup `K`, then
`e • I` cuts out the image of `K` under this map.

The action extends the conjugation action of the rational points on Hopf ideals: the inner
automorphism of a rational point `g` sends `I` to `I.conjugate g`.

## Main declarations

* `TauCeti.HopfIdeal.instMulActionAut`: the action of `Aut H` on the Hopf ideals of `H`.
* `TauCeti.HopfIdeal.mem_aut_smul_iff`: its description on elements.
* `TauCeti.HopfIdeal.pointsAction_mem_quotientPointsSubgroup_smul_iff`,
  `TauCeti.HopfIdeal.pointsAction_symm_mem_quotientPointsSubgroup_iff` and
  `TauCeti.HopfIdeal.pointsAction_smul_quotientPointsSubgroup`: its description on points.
* `TauCeti.HopfIdeal.isStable_iff_forall_smul_eq`: a closed subgroup is stable under a group acting
  on `G` exactly when the action fixes its Hopf ideal.
* `TauCeti.HopfIdeal.innerAut_smul`: inner automorphisms act by conjugation.

## References

* W. C. Waterhouse, *Introduction to Affine Group Schemes*, §2.1 (closed subgroups as Hopf ideals).
-/

public section

open CategoryTheory WithConv TauCeti.CommHopfAlgCat

namespace TauCeti.HopfIdeal

universe u v w w'

section Basic

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{v} R}

/-- An automorphism `e` of the coordinate ring `H` sends a Hopf ideal `I` to its inverse image under
`e⁻¹`. -/
noncomputable instance instSMulAut : SMul (Aut H) (HopfIdeal R H) where
  smul e I :=
    I.comapOfSurjective e.asIso.inv.hom (ConcreteCategory.bijective_of_isIso e.asIso.inv).2

/-- The action of `e` on Hopf ideals is the inverse image under `e⁻¹`. -/
theorem aut_smul_eq_comapOfSurjective (e : Aut H) (I : HopfIdeal R H) :
    e • I = I.comapOfSurjective e.asIso.inv.hom
      (ConcreteCategory.bijective_of_isIso e.asIso.inv).2 :=
  (rfl)

/-- An element `x` lies in `e • I` exactly when `e⁻¹ x` lies in `I`. -/
@[simp]
theorem mem_aut_smul_iff {e : Aut H} {I : HopfIdeal R H} {x : H} :
    x ∈ e • I ↔ e.asIso.inv.hom x ∈ I := by
  rw [aut_smul_eq_comapOfSurjective, mem_comapOfSurjective]

/-- The group of automorphisms of the coordinate ring `H` acts on the Hopf ideals of `H`: `e • I` is
the inverse image of `I` under `e⁻¹`. If `I` cuts out the closed subgroup `K` of `G = Spec H`, then
`e • I` cuts out the image of `K` under the automorphism `x ↦ x ∘ e⁻¹` of `G`. -/
noncomputable instance instMulActionAut : MulAction (Aut H) (HopfIdeal R H) where
  one_smul I := by
    ext x
    rw [mem_aut_smul_iff, Aut.one_asIso, Iso.refl_inv, hom_id_eq_bialgHom_id, BialgHom.id_apply]
  mul_smul e f I := by
    ext x
    rw [mem_aut_smul_iff, mem_aut_smul_iff, mem_aut_smul_iff, Aut.mul_asIso, Iso.trans_inv,
      _root_.CommHopfAlgCat.hom_comp, BialgHom.comp_apply]

/-- The action of `e⁻¹` on Hopf ideals is the inverse image under `e`. -/
theorem aut_inv_smul_eq_comapOfSurjective (e : Aut H) (I : HopfIdeal R H) :
    e⁻¹ • I = I.comapOfSurjective e.asIso.hom.hom
      (ConcreteCategory.bijective_of_isIso e.asIso.hom).2 := by
  ext x
  rw [mem_aut_smul_iff, Aut.inv_asIso, Iso.symm_inv, mem_comapOfSurjective]

/-- Automorphisms preserve and reflect containment of Hopf ideals. -/
@[simp]
theorem aut_smul_le_aut_smul_iff (e : Aut H) {I J : HopfIdeal R H} : e • I ≤ e • J ↔ I ≤ J := by
  rw [aut_smul_eq_comapOfSurjective, aut_smul_eq_comapOfSurjective,
    comapOfSurjective_le_comapOfSurjective_iff]

/-- Automorphisms fix the zero ideal, which cuts out the whole group. -/
@[simp]
theorem aut_smul_bot (e : Aut H) : e • (⊥ : HopfIdeal R H) = ⊥ :=
  le_bot_iff.mp <| by
    rw [← aut_smul_le_aut_smul_iff e⁻¹, inv_smul_smul]
    exact bot_le

/-- The closed subgroup cut out by `e • I` is reduced exactly when the one cut out by `I` is. -/
theorem isReduced_quotient_aut_smul_iff (e : Aut H) (I : HopfIdeal R H) :
    IsReduced (CommHopfAlgCat.quotient H (e • I)) ↔ IsReduced (CommHopfAlgCat.quotient H I) := by
  rw [aut_smul_eq_comapOfSurjective]
  exact _root_.CommHopfAlgCat.Hom.isReduced_quotient_comapOfSurjective_iff e.asIso.inv _ I

/-- **The action on points.** Let `Θ` act on `G = Spec H` through `ρ`. If `I` cuts out the closed
subgroup `K`, then `ρ θ • I` cuts out `θ K`: the point `θ x` lies in the closed subgroup cut out by
`ρ θ • I` exactly when `x` lies in the one cut out by `I`. -/
@[simp]
theorem pointsAction_mem_quotientPointsSubgroup_smul_iff {Θ : Type w} [Monoid Θ] (ρ : Θ →* Aut H)
    (θ : Θ) (I : HopfIdeal R H) (A : Type w') [CommRing A] [Algebra R A]
    (x : WithConv (H →ₐ[R] A)) :
    pointsAction ρ A θ x ∈ quotientPointsSubgroup H (ρ θ • I) (CommAlgCat.of R A) ↔
      x ∈ quotientPointsSubgroup H I (CommAlgCat.of R A) := by
  rw [aut_smul_eq_comapOfSurjective, pointsAction_apply, Aut.inv_asIso, Iso.symm_hom]
  exact BialgHom.mapDomain_mem_quotientPointsSubgroup_comapOfSurjective_iff
    (ρ θ).asIso.inv.hom _ I (CommAlgCat.of R A) x

/-- **The inverse action on points.** Let `Θ` act on `G = Spec H` through `ρ`. The point `θ⁻¹ x`
lies in the closed subgroup cut out by `I` exactly when `x` lies in the one cut out by
`ρ θ • I`. -/
@[simp]
theorem pointsAction_symm_mem_quotientPointsSubgroup_iff {Θ : Type w} [Monoid Θ] (ρ : Θ →* Aut H)
    (θ : Θ) (I : HopfIdeal R H) (A : Type w') [CommRing A] [Algebra R A]
    (x : WithConv (H →ₐ[R] A)) :
    (pointsAction ρ A θ).symm x ∈ quotientPointsSubgroup H I (CommAlgCat.of R A) ↔
      x ∈ quotientPointsSubgroup H (ρ θ • I) (CommAlgCat.of R A) := by
  rw [← pointsAction_mem_quotientPointsSubgroup_smul_iff ρ θ I A, MulEquiv.apply_symm_apply]

open scoped Pointwise in
/-- Let `Θ` act on `G = Spec H` through `ρ`. The action of `θ` on points carries the points of the
closed subgroup cut out by `I` onto the points of the one cut out by `ρ θ • I`. -/
@[simp]
theorem pointsAction_smul_quotientPointsSubgroup {Θ : Type w} [Monoid Θ] (ρ : Θ →* Aut H)
    (θ : Θ) (I : HopfIdeal R H) (A : Type w') [CommRing A] [Algebra R A] :
    pointsAction ρ A θ • quotientPointsSubgroup H I (CommAlgCat.of R A) =
      quotientPointsSubgroup H (ρ θ • I) (CommAlgCat.of R A) := by
  ext x
  rw [Subgroup.mem_pointwise_smul_iff_inv_smul_mem, MulAut.smul_def, MulAut.inv_def,
    pointsAction_symm_mem_quotientPointsSubgroup_iff]

/-- Let a group `W` act on `G`. A closed subgroup of `G` is stable under `W` exactly when every
element of `W` fixes its Hopf ideal. -/
theorem isStable_iff_forall_smul_eq {W : Type w} [Group W] {σ : W →* Aut H} {I : HopfIdeal R H} :
    I.IsStable σ ↔ ∀ w, σ w • I = I := by
  refine ⟨fun hI w ↦ HopfIdeal.ext fun x ↦ ?_, fun h ↦ isStable_iff.mpr fun w x hx ↦ ?_⟩
  · rw [mem_aut_smul_iff, ← hI.apply_mem_iff w]
    simp
  · rw [← h w, mem_aut_smul_iff]
    simpa using hx

end Basic

section Inner

variable {R : Type u} [CommRing R] {H : _root_.CommHopfAlgCat.{u} R}

/-- The inner automorphism of a rational point `g` acts on Hopf ideals by conjugation with `g`. -/
@[simp]
theorem innerAut_smul (g : WithConv (H →ₐ[R] R)) (I : HopfIdeal R H) :
    H.innerAut g • I = I.conjugate g := by
  ext x
  rw [mem_aut_smul_iff, mem_conjugate, _root_.CommHopfAlgCat.innerAut_asIso,
    ← BialgHom.coe_toAlgHom, _root_.CommHopfAlgCat.innerConjugationIso_inv_toAlgHom, inv_inv]

end Inner

end TauCeti.HopfIdeal

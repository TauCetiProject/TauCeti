/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.GaloisInvariance
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Twist
public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Trivial

/-!
# The classification of the forms of a split reductive group

Let `G` be a split reductive group over a field `k` of characteristic zero, with a pinning `P`, and
let `L` be an algebraic closure of `k`. The forms of `G` are classified by the nonabelian cohomology
of the Galois group with values in the automorphisms of `G_L`
(`TauCeti.HopfAlgebraForm.equivNonabelianH1`). These automorphisms are the semidirect product of the
inner and the pinned automorphisms, and the Galois group acts trivially on the pinned ones. So every
form has an *outer class*: a continuous homomorphism from the Galois group to the pinned
automorphisms of `G_L`, up to conjugation.

This file proves that two forms have the same outer class exactly when they are inner twists of each
other, that every conjugacy class of homomorphisms is an outer class, and that every outer class
contains exactly one pinned twist of `G` up to isomorphism over `k`. The pinned twists are
quasi-split by `TauCeti.Pinning.IsPinnedTwist.exists_isBorel`. If the based root datum of `G` is
given, then the pinned twists are classified by the actions of the Galois group on it.

There are two extreme cases. If `G` is a torus, then all automorphisms are pinned and the outer
class determines the form. If the pinning has no nontrivial automorphisms, as for `SL₂` and `PGL₂`,
then all forms are inner twists of `G`, and `G` itself is the only pinned twist.

## Main definitions

* `TauCeti.Pinning.pinnedForms`: the isomorphism classes of pinned twists.
* `TauCeti.Pinning.outerClass`: the outer class of a form.
* `TauCeti.Pinning.pinnedFormsEquiv`: the classification of pinned twists by their outer classes.
* `TauCeti.Pinning.pinnedFormsEquivBasedAut`: the classification of pinned twists by the Galois
  actions on the based root datum.

## Main results

* `TauCeti.Pinning.outerClass_mk_eq_iff`: two forms have the same outer class exactly when there is
  an inner twist between them.
* `TauCeti.Pinning.outerClass_eq_equivOfTrivial_map_cohomologyClass`: the outer class is the image
  of the cohomology class under the projection onto the pinned automorphisms.
* `TauCeti.Pinning.bijOn_outerClass_pinnedForms`: every conjugacy class is the outer class of
  exactly one pinned twist.
* `TauCeti.Pinning.IsPinnedTwist.nonempty_iso_iff_outerAction_eq_one`: a pinned twist is
  isomorphic to the group itself over `k` exactly when its outer action is trivial.
* `TauCeti.Pinning.outerClass_bijective_of_isCocomm`: the forms of a split torus are classified by
  their outer classes.
* `TauCeti.Pinning.pinnedForms_eq_singleton_of_subsingleton_pinnedAut`: if the pinning has no
  nontrivial automorphisms, then the group itself is the only pinned twist.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §7.1 and §7.2.
* J.-P. Serre, *Galois Cohomology*, Springer, 1997, I.5 and III.1.
-/

public section

open CategoryTheory
open scoped TauCeti.CommHopfAlgCat

namespace TauCeti.Pinning

open GaloisPoints (IsInnerTwist)

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]
  {H H₁ H₂ : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  {r : ℕ} (P : Pinning k H r)

section Integral

variable [Algebra.IsIntegral k L]

variable (L) in
/-- The isomorphism classes of the pinned twists of a group with a pinning. -/
def pinnedForms : Set (HopfAlgebraForm k L H) :=
  {c | ∃ (H₁ : CommHopfAlgCat.{u} k)
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H),
    P.IsPinnedTwist e ∧ HopfAlgebraForm.mk e = c}

/-- A class of forms is in `TauCeti.Pinning.pinnedForms` exactly when it is the class of a pinned
twist. -/
theorem mem_pinnedForms_iff {c : HopfAlgebraForm k L H} :
    c ∈ P.pinnedForms L ↔ ∃ (H₁ : CommHopfAlgCat.{u} k)
      (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H),
      P.IsPinnedTwist e ∧ HopfAlgebraForm.mk e = c :=
  Iff.rfl

variable {P} in
/-- The class of a pinned twist is in `TauCeti.Pinning.pinnedForms`. -/
theorem IsPinnedTwist.mk_mem_pinnedForms
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    (he : P.IsPinnedTwist e) : HopfAlgebraForm.mk e ∈ P.pinnedForms L :=
  ⟨H₁, e, he, rfl⟩

/-- The class of a form is in `TauCeti.Pinning.pinnedForms` exactly when the form is a pinned twist
for some isomorphism over `L`. -/
theorem mk_mem_pinnedForms_iff
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H} :
    HopfAlgebraForm.mk e ∈ P.pinnedForms L ↔
      ∃ f : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H,
        P.IsPinnedTwist f := by
  constructor
  · intro h
    obtain ⟨H₂, f, hf, hfe⟩ := P.mem_pinnedForms_iff.1 h
    obtain ⟨i⟩ := HopfAlgebraForm.mk_eq_mk_iff.1 hfe
    exact ⟨_, (isPinnedTwist_mapIso_trans_iff i.symm).2 hf⟩
  · rintro ⟨f, hf⟩
    rw [(HopfAlgebraForm.mk_eq_mk_iff (f := f)).2 ⟨Iso.refl H₁⟩]
    exact hf.mk_mem_pinnedForms

/-- The class of the group itself is the class of a pinned twist. -/
@[simp]
theorem one_mem_pinnedForms : 1 ∈ P.pinnedForms L := by
  rw [← HopfAlgebraForm.mk_refl]
  exact (P.isPinnedTwist_refl L).mk_mem_pinnedForms

/-- Every form of a commutative group with a pinning is the class of a pinned twist. -/
@[simp]
theorem pinnedForms_eq_univ_of_isCocomm [Coalgebra.IsCocomm k H] : P.pinnedForms L = Set.univ :=
  Set.eq_univ_of_forall fun c ↦ by
    induction c using HopfAlgebraForm.induction_on with
    | mk H₁ e => exact (P.isPinnedTwist_of_isCocomm e).mk_mem_pinnedForms

section OuterClass

variable [IsAlgClosed L] [CharZero L]

/-- The outer actions of two forms are conjugate if and only if there is an inner twist between
them. This makes `TauCeti.Pinning.outerClass` well defined. The public form is
`TauCeti.Pinning.outerClass_mk_eq_iff`. -/
private theorem mk_outerAction_eq_iff
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    {f : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H} :
    (Quotient.mk (NonabelianH1.conjSetoid _ _) (P.outerAction e)) =
        Quotient.mk _ (P.outerAction f) ↔
      ∃ ψ : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H₂,
        IsInnerTwist ψ := by
  rw [Quotient.eq, NonabelianH1.conjSetoid_apply]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨(e ≪≫ ((a⁻¹ : (P.baseChange L).pinnedAut) : Aut _).asIso) ≪≫ f.symm,
      P.outerAction_eq_iff_isInnerTwist.1 <| DFunLike.ext _ _ fun σ ↦ ?_⟩
    rw [outerAction_trans_asIso, toPinnedAut_coe, inv_inv, ha]
  · rintro ⟨ψ, hψ⟩
    exact ⟨((P.baseChange L).toPinnedAut (.of (e.symm ≪≫ ψ ≪≫ f)))⁻¹, fun σ ↦ by
      rw [P.outerAction_apply_eq_of_isInnerTwist hψ, inv_inv]⟩

/-- **The outer class of a form**: the conjugacy class of its outer action
`TauCeti.Pinning.outerAction`. It does not depend on the isomorphism over `L`. -/
noncomputable def outerClass :
    HopfAlgebraForm k L H →
      Quotient (NonabelianH1.conjSetoid Gal(L/k) (P.baseChange L).pinnedAut) :=
  HopfAlgebraForm.lift (fun _ e ↦ Quotient.mk _ (P.outerAction e)) fun _ _ _ _ ⟨i⟩ ↦
    P.mk_outerAction_eq_iff.2 ⟨_, GaloisPoints.isInnerTwist_baseChangeFunctor_mapIso i⟩

/-- The outer class of a form is the class of its outer action. -/
@[simp]
theorem outerClass_mk
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    P.outerClass (.mk e) = Quotient.mk _ (P.outerAction e) := by
  rw [outerClass, HopfAlgebraForm.lift_mk]

/-- The outer class of the group itself is the class of the trivial homomorphism. -/
@[simp]
theorem outerClass_one : P.outerClass (1 : HopfAlgebraForm k L H) = Quotient.mk _ 1 := by
  rw [← HopfAlgebraForm.mk_refl, outerClass_mk, outerAction_refl]

/-- **Two forms have the same outer class exactly when they are inner twists of each other.** -/
theorem outerClass_mk_eq_iff
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    {f : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H} :
    P.outerClass (.mk e) = P.outerClass (.mk f) ↔
      ∃ ψ : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H₂,
        IsInnerTwist ψ := by
  rw [outerClass_mk, outerClass_mk, mk_outerAction_eq_iff]

/-- The outer class of a form is trivial exactly when the form is an inner twist of the group
itself. -/
theorem outerClass_mk_eq_mk_one_iff
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H} :
    P.outerClass (.mk e) = Quotient.mk _ 1 ↔ IsInnerTwist e := by
  rw [outerClass_mk, NonabelianH1.mk_conjSetoid_eq_mk_one_iff, outerAction_eq_one_iff]

attribute [local instance] trivialMulDistribMulAction in
/-- **The outer class is the image of the cohomology class** under the map on `H¹` induced by the
projection `TauCeti.Pinning.toPinnedAut` of the automorphisms of `G_L` onto the pinned ones, on
which the Galois group acts trivially. -/
theorem outerClass_eq_equivOfTrivial_map_cohomologyClass (c : HopfAlgebraForm k L H) :
    P.outerClass c = NonabelianH1.equivOfTrivial trivialMulDistribMulAction_smul
      (NonabelianH1.map (.id Gal(L/k))
        ⟨(P.baseChange L).toPinnedAut, continuous_of_discreteTopology⟩
        (fun σ a ↦ by
          rw [trivialMulDistribMulAction_smul, ContinuousMonoidHom.coe_id, id_eq,
            ContinuousMonoidHom.coe_mk, P.toPinnedAut_smul])
        c.cohomologyClass) := by
  induction c using HopfAlgebraForm.induction_on with | mk H₁ e =>
  rw [outerClass_mk, HopfAlgebraForm.cohomologyClass_mk, NonabelianH1.map_mk,
    NonabelianH1.equivOfTrivial_mk]
  refine congrArg _ <| DFunLike.ext _ _ fun σ ↦ ?_
  rw [outerAction_apply, NonabelianH1.Cocycle.equivOfTrivial_apply, NonabelianH1.Cocycle.map_apply]
  simp

end OuterClass

end Integral

variable [IsGalois k L]

/-- If the pinning has no nontrivial automorphisms, then the group itself is the only pinned twist,
up to isomorphism over `k`. -/
theorem pinnedForms_eq_singleton_of_subsingleton_pinnedAut
    [Subsingleton (P.baseChange L).pinnedAut] :
    P.pinnedForms L = {(1 : HopfAlgebraForm k L H)} := by
  refine Set.eq_singleton_iff_unique_mem.2 ⟨P.one_mem_pinnedForms, ?_⟩
  rintro _ ⟨H₁, e, he, rfl⟩
  have h : e.formCocycle = (Iso.refl (CommHopfAlgCat.baseChange (K := L) H)).formCocycle :=
    NonabelianH1.Cocycle.ext fun σ ↦ congrArg Subtype.val <|
      Subsingleton.elim (α := (P.baseChange L).pinnedAut) ⟨_, isPinnedTwist_iff.1 he σ⟩
        ⟨_, isPinnedTwist_iff.1 (P.isPinnedTwist_refl L) σ⟩
  obtain ⟨i, -⟩ := Iso.exists_mapIso_eq_of_formCocycle_eq h
  exact HopfAlgebraForm.mk_eq_one_iff.2 ⟨i⟩

variable [IsAlgClosed L] [CharZero L]

/-- **Classification of the pinned twists by their outer classes.** Every conjugacy class of
continuous homomorphisms from the Galois group to the pinned automorphisms is the outer class of
exactly one pinned twist, up to isomorphism over `k`. -/
theorem bijOn_outerClass_pinnedForms : Set.BijOn P.outerClass (P.pinnedForms L) Set.univ := by
  refine ⟨Set.mapsTo_univ _ _, ?_, fun x _ ↦ ?_⟩
  · rintro _ ⟨H₁, e, he, rfl⟩ _ ⟨H₂, f, hf, rfl⟩ h
    obtain ⟨ψ, hψ⟩ := P.outerClass_mk_eq_iff.1 h
    obtain ⟨i, -⟩ := he.exists_iso_of_isInnerTwist hf hψ
    exact HopfAlgebraForm.mk_eq_mk_iff.2 ⟨i⟩
  · induction x using Quotient.inductionOn with | h φ =>
    obtain ⟨H₁, e, he⟩ := P.exists_formCocycle_eq_of_continuousMonoidHom φ
    exact ⟨_, (isPinnedTwist_of_formCocycle_eq he).mk_mem_pinnedForms, by
      rw [outerClass_mk, outerAction_eq_of_formCocycle_eq he]⟩

variable {P} in
/-- **A pinned twist is isomorphic to the group itself over `k` if and only if its outer action is
trivial.** -/
theorem IsPinnedTwist.nonempty_iso_iff_outerAction_eq_one
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    (he : P.IsPinnedTwist e) : Nonempty (H₁ ≅ H) ↔ P.outerAction e = 1 := by
  rw [← HopfAlgebraForm.mk_eq_one_iff (e := e), ← P.bijOn_outerClass_pinnedForms.injOn.eq_iff
    he.mk_mem_pinnedForms P.one_mem_pinnedForms, outerClass_mk, outerClass_one,
    NonabelianH1.mk_conjSetoid_eq_mk_one_iff]

/-- Every conjugacy class of continuous homomorphisms from the Galois group to the pinned
automorphisms is the outer class of a form. -/
theorem outerClass_surjective : Function.Surjective (P.outerClass (L := L)) := fun x ↦
  have ⟨c, _, hc⟩ := P.bijOn_outerClass_pinnedForms.surjOn (Set.mem_univ x)
  ⟨c, hc⟩

/-- **The pinned twist in an outer class.** For every form there is exactly one pinned twist
with the same outer class, up to isomorphism over `k`. -/
theorem existsUnique_mem_pinnedForms_outerClass_eq (c : HopfAlgebraForm k L H) :
    ∃! d, d ∈ P.pinnedForms L ∧ P.outerClass d = P.outerClass c := by
  obtain ⟨d, hd, h⟩ := P.bijOn_outerClass_pinnedForms.surjOn (Set.mem_univ (P.outerClass c))
  exact ⟨d, ⟨hd, h⟩, fun d' hd' ↦
    P.bijOn_outerClass_pinnedForms.injOn hd'.1 hd (hd'.2.trans h.symm)⟩

variable (L) in
/-- **Pinned twists and homomorphisms to the pinned automorphisms.** The isomorphism classes of
pinned twists are in bijection with the conjugacy classes of continuous homomorphisms from the
Galois group to the pinned automorphisms, by the outer class. -/
noncomputable def pinnedFormsEquiv : P.pinnedForms L ≃
    Quotient (NonabelianH1.conjSetoid Gal(L/k) (P.baseChange L).pinnedAut) :=
  (P.bijOn_outerClass_pinnedForms.equiv _).trans (Equiv.Set.univ _)

/-- The bijection for pinned twists is the outer class. -/
@[simp]
theorem pinnedFormsEquiv_apply (c : P.pinnedForms L) :
    P.pinnedFormsEquiv L c = P.outerClass c :=
  (rfl)

/-- The pinned twist of the class of `φ` is the form with cocycle `φ`. -/
theorem pinnedFormsEquiv_symm_mk {φ : Gal(L/k) →ₜ* (P.baseChange L).pinnedAut}
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    (he : ∀ σ, e.formCocycle σ = φ σ) :
    ((P.pinnedFormsEquiv L).symm (Quotient.mk _ φ) : HopfAlgebraForm k L H) = .mk e := by
  rw [← outerAction_eq_of_formCocycle_eq he, ← outerClass_mk, ← P.pinnedFormsEquiv_apply
    ⟨_, (isPinnedTwist_of_formCocycle_eq he).mk_mem_pinnedForms⟩, Equiv.symm_apply_apply]

section RootDatum

variable {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] {Ψ : RootDatum ι X Y} {b : Ψ.Base}
  [TopologicalSpace b.basedAut] [DiscreteTopology b.basedAut]
  (M : (P.baseChange L).torus.RootModel (P.baseChange L).borel b)

/-- **Pinned twists and Galois actions on the based root datum.** If the based root datum `(Ψ, Δ)`
is realized on the pinning over `L`, then the isomorphism classes of pinned twists are in bijection
with the continuous homomorphisms from the Galois group to the automorphisms of `(Ψ, Δ)`, up to
conjugation. -/
noncomputable def pinnedFormsEquivBasedAut :
    P.pinnedForms L ≃ Quotient (NonabelianH1.conjSetoid Gal(L/k) b.basedAut) :=
  (P.pinnedFormsEquiv L).trans <| NonabelianH1.quotientConjSetoidCongr
    ⟨M.pinnedAutEquiv, continuous_of_discreteTopology, continuous_of_discreteTopology⟩

/-- The bijection with Galois actions on the based root datum is the outer class, for the
identification of pinned and based automorphisms of the isomorphism theorem. -/
@[simp]
theorem pinnedFormsEquivBasedAut_apply (c : P.pinnedForms L) :
    P.pinnedFormsEquivBasedAut M c = NonabelianH1.quotientConjSetoidCongr
      ⟨M.pinnedAutEquiv, continuous_of_discreteTopology, continuous_of_discreteTopology⟩
      (P.outerClass (c : HopfAlgebraForm k L H)) := by
  rw [pinnedFormsEquivBasedAut, Equiv.trans_apply, pinnedFormsEquiv_apply]

/-- The homomorphism to the based automorphisms of the class of a pinned twist is given by its outer
action, for the identification of pinned and based automorphisms of the isomorphism theorem. -/
theorem pinnedFormsEquivBasedAut_mk
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    (he : P.IsPinnedTwist e) {φ : Gal(L/k) →ₜ* b.basedAut}
    (hφ : ∀ σ, φ σ = M.pinnedAutHom (P.outerAction e σ)) :
    P.pinnedFormsEquivBasedAut M ⟨.mk e, he.mk_mem_pinnedForms⟩ = Quotient.mk _ φ := by
  rw [pinnedFormsEquivBasedAut_apply, outerClass_mk, NonabelianH1.quotientConjSetoidCongr_mk]
  refine congrArg _ <| DFunLike.ext _ _ fun σ ↦ ?_
  rw [ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_apply_apply, hφ,
    ContinuousMulEquiv.coe_mk, M.pinnedAutEquiv_apply]

/-- The pinned twist of the class of a Galois action `φ` on the based root datum is the form whose
cocycle is given by the pinned automorphisms that correspond to `φ`. -/
theorem pinnedFormsEquivBasedAut_symm_mk {φ : Gal(L/k) →ₜ* b.basedAut}
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    (he : ∀ σ, e.formCocycle σ = M.pinnedAutEquiv.symm (φ σ)) :
    ((P.pinnedFormsEquivBasedAut M).symm (Quotient.mk _ φ) : HopfAlgebraForm k L H) = .mk e := by
  have h : P.IsPinnedTwist e := isPinnedTwist_iff.2 fun σ ↦ he σ ▸ Subtype.property _
  rw [← P.pinnedFormsEquivBasedAut_mk M h fun σ ↦ ?_, Equiv.symm_apply_apply]
  rw [Subtype.ext ((h.coe_outerAction σ).trans (he σ)), M.pinnedAutHom_pinnedAutEquiv_symm]

end RootDatum

/-- **The forms of a split torus are classified by their outer classes**, the conjugacy classes of
continuous homomorphisms from the Galois group to the automorphisms of the torus. -/
theorem outerClass_bijective_of_isCocomm [Coalgebra.IsCocomm k H] :
    Function.Bijective (P.outerClass (L := L)) := by
  rw [← Set.bijOn_univ, ← P.pinnedForms_eq_univ_of_isCocomm]
  exact P.bijOn_outerClass_pinnedForms

end TauCeti.Pinning

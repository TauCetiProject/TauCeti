/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.InnerTwist
public import TauCeti.Algebra.AlgebraicGroup.Pinning.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.OuterAutomorphism
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.GaloisInvariance
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.GroupAction.Trivial
import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Trivial

/-!
# The quasi-split inner form of a reductive group

Let `G₀` be a split reductive group over a field `k` with a pinning `P`, and let `L / k` be a Galois
extension. A form `ψ : G₀_L ≃ G₁_L` is a *pinned twist* of `G₀` if its cocycle `σ ↦ ψ⁻¹ ∘ σ(ψ)`
takes values in the automorphisms of `G₀_L` that preserve the pinning. The pinned automorphisms
preserve the Borel subgroup of `P`, so this Borel subgroup descends to `G₁`: a pinned twist is
quasi-split.

Now let `L` be an algebraic closure of `k`, of characteristic zero. This file proves that every form
`G` of `G₀` has a quasi-split inner form: there is a quasi-split group `G*` over `k` with an inner
twist `G*_L ≃ G_L`. Here `G*` is a pinned twist of `G₀`. It is also proved that `G*` is unique among
the pinned twists, in the strong sense that an inner twist between two of them is the composite of
an isomorphism over `k` and an inner automorphism.

The automorphism group of `G₀_L` is the semidirect product of the inner automorphisms and the pinned
automorphisms, and the Galois group fixes the pinned automorphisms. So the projection to the pinned
automorphisms is Galois-equivariant. The group `G*` is the twist of `G₀` by the image of the cocycle
of `G` under this projection.

The existence is stated for the groups `G` that are given as forms of a split group with a pinning,
and the uniqueness for the quasi-split groups that are given as pinned twists. The extension to all
reductive groups uses that every reductive group is such a form, and that every quasi-split group is
a pinned twist of its split form.

## Main definitions

* `TauCeti.Pinning.IsPinnedTwist`: a form whose cocycle takes values in the pinned automorphisms.
* `TauCeti.Pinning.outerAction`: the homomorphism from the Galois group to the pinned automorphisms
  which a form determines.

## Main results

* `TauCeti.Pinning.exists_formCocycle_eq_of_continuousMonoidHom`: every continuous homomorphism from
  the Galois group to the pinned automorphisms is the cocycle of a pinned twist.
* `TauCeti.Pinning.IsPinnedTwist.exists_isBorel`: a pinned twist is quasi-split.
* `TauCeti.Pinning.outerAction_eq_iff_isInnerTwist`: two forms, given by isomorphisms `e` and `f`
  over `L`, have equal outer actions exactly when the isomorphism `e ≪≫ f.symm` between them is an
  inner twist.
* `TauCeti.Pinning.outerAction_eq_one_iff`: a form is an inner twist of the group itself exactly
  when its outer action is trivial.
* `TauCeti.Pinning.isInnerTwist_of_subsingleton_pinnedAut`: if the pinning has no nontrivial
  automorphisms, then all forms are inner.
* `TauCeti.Pinning.exists_isPinnedTwist_isInnerTwist`: every form of `G₀` is an inner twist of a
  pinned twist.
* `TauCeti.Pinning.exists_isBorel_isInnerTwist`: **existence of the quasi-split inner form**.
* `TauCeti.Pinning.IsPinnedTwist.exists_iso_of_isInnerTwist`: **uniqueness of the quasi-split inner
  form**, for pinned twists.

## References

* B. Conrad, *Reductive Group Schemes* (2014), §7.
* T. A. Springer, *Reductive groups*, in *Automorphic Forms, Representations and L-functions*
  (1979), §3.
-/

public section

open CategoryTheory
open scoped TauCeti.CommHopfAlgCat

namespace TauCeti

universe u

variable {k L : Type u} [Field k] [Field L] [Algebra k L]

namespace Pinning

open GaloisPoints (IsInnerTwist conjIso)

variable {H H₁ H₂ : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.Smooth k H]
  {r : ℕ} (P : Pinning k H r)

section Pinned

variable [Algebra.IsIntegral k L]

/-- A form `G₁` of a group `G` with a pinning `P`, given by an isomorphism `e` over `L`, is a
**pinned twist** if its cocycle takes values in the automorphisms of `G_L` that preserve the
pinning. -/
def IsPinnedTwist
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) : Prop :=
  ∀ σ : L ≃ₐ[k] L, e.formCocycle σ ∈ (P.baseChange L).pinnedAut

variable {P}

/-- A form is a pinned twist exactly when each value of its cocycle is a pinned automorphism. -/
theorem isPinnedTwist_iff
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H} :
    P.IsPinnedTwist e ↔ ∀ σ : L ≃ₐ[k] L, e.formCocycle σ ∈ (P.baseChange L).pinnedAut :=
  Iff.rfl

variable (P) in
/-- Every form of a commutative group with a pinning is a pinned twist, because all
automorphisms of such a group are pinned. -/
theorem isPinnedTwist_of_isCocomm [Coalgebra.IsCocomm k H]
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    P.IsPinnedTwist e :=
  isPinnedTwist_iff.2 fun σ ↦ by
    rw [pinnedAut_eq_top_of_isCocomm]
    exact Subgroup.mem_top _

/-- If the cocycle of a form is given by a homomorphism `φ` to the pinned automorphisms, then the
form is a pinned twist. -/
theorem isPinnedTwist_of_formCocycle_eq
    {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    {φ : Gal(L/k) →ₜ* (P.baseChange L).pinnedAut} (h : ∀ σ, e.formCocycle σ = φ σ) :
    P.IsPinnedTwist e :=
  fun σ ↦ h σ ▸ (φ σ).property

variable (P L) in
/-- A group with a pinning is a pinned twist of itself. -/
@[simp]
theorem isPinnedTwist_refl :
    P.IsPinnedTwist (Iso.refl (CommHopfAlgCat.baseChange (K := L) H)) := fun σ ↦ by
  rw [Iso.formCocycle_refl, NonabelianH1.Cocycle.one_apply]
  exact one_mem _

/-- Changing a form by an isomorphism over `k` does not change whether it is a pinned twist. -/
@[simp]
theorem isPinnedTwist_mapIso_trans_iff (i : H₁ ≅ H₂)
    {f : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H} :
    P.IsPinnedTwist ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso i ≪≫ f) ↔
      P.IsPinnedTwist f := by
  rw [isPinnedTwist_iff, isPinnedTwist_iff, Iso.formCocycle_mapIso_trans]

end Pinned

variable {P}

-- For the trivial action of the Galois group on the pinned automorphisms, the cocycles are the
-- homomorphisms.
attribute [local instance] trivialMulDistribMulAction

variable (P) in
/-- **Pinned twists from homomorphisms.** Every continuous homomorphism from the Galois group to the
pinned automorphisms of `G_L` is the cocycle of a form of `G`, which is then a pinned twist. -/
theorem exists_formCocycle_eq_of_continuousMonoidHom [IsGalois k L] [CharZero L]
    (φ : Gal(L/k) →ₜ* (P.baseChange L).pinnedAut) :
    ∃ (H₁ : CommHopfAlgCat.{u} k)
      (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H),
      ∀ σ, e.formCocycle σ = φ σ := by
  let c := (NonabelianH1.Cocycle.equivOfTrivial trivialMulDistribMulAction_smul).symm φ
  let ι := ContinuousMonoidHom.subgroupSubtype (P.baseChange L).pinnedAut
  have hι (σ : Gal(L/k)) (a : (P.baseChange L).pinnedAut) : ι (σ • a) = σ • ι a := by
    rw [trivialMulDistribMulAction_smul, ContinuousMonoidHom.subgroupSubtype_apply,
      smul_eq_self_of_mem_pinnedAut a.property]
  obtain ⟨H₁, e, he⟩ := (c.map (.id _) ι hι).exists_formCocycle_eq
  refine ⟨H₁, e, fun σ ↦ ?_⟩
  rw [he, NonabelianH1.Cocycle.map_apply, NonabelianH1.Cocycle.equivOfTrivial_symm_apply,
    ContinuousMonoidHom.subgroupSubtype_apply, ContinuousMonoidHom.coe_id, id_eq]

namespace IsPinnedTwist

variable [IsGalois k L]
  {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}

/-- **A pinned twist is quasi-split**: the Borel subgroup of the pinning descends to a Borel
subgroup of the twist over `k`. -/
theorem exists_isBorel [Algebra.FiniteType k H₁] (he : P.IsPinnedTwist e) :
    ∃ B : HopfIdeal k H₁, B.IsBorel k H₁ ∧ CommHopfAlgCat.baseChangeHopfIdeal (K := L) B =
      (P.baseChange L).borel.comapOfSurjective e.hom.hom
        (ConcreteCategory.bijective_of_isIso e.hom).2 := by
  obtain ⟨B, hB, -⟩ := e.existsUnique_baseChangeHopfIdeal_eq_comapOfSurjective
    P.borel fun σ x hx ↦ by
      rw [← baseChange_borel] at hx ⊢
      rw [← (P.baseChange L).comapOfSurjective_borel ⟨_, he σ⟩] at hx
      exact HopfIdeal.mem_comapOfSurjective.1 hx
  rw [← baseChange_borel] at hB
  exact ⟨B, (hB ▸ (P.baseChange L).isBorel.comapOfIso e).isBorel_of_baseChange, hB⟩

end IsPinnedTwist

section AlgClosed

variable [IsAlgClosed L] [CharZero L] [IsGalois k L]

section Integral

omit [IsGalois k L]

variable [Algebra.IsIntegral k L]
  {e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
  {f : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H}

variable (P) in
/-- **The outer Galois action of a form.** A form of `G`, given by an isomorphism `e` over `L`,
determines a continuous homomorphism from the Galois group to the pinned automorphisms of `G_L`:
it sends `σ` to the pinned part of the value at `σ` of the cocycle of `e`. -/
noncomputable def outerAction
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    Gal(L/k) →ₜ* (P.baseChange L).pinnedAut where
  toFun σ := (P.baseChange L).toPinnedAut (e.formCocycle σ)
  map_one' := by rw [NonabelianH1.Cocycle.apply_one, map_one]
  map_mul' σ τ := by rw [NonabelianH1.Cocycle.apply_mul, map_mul, P.toPinnedAut_smul]
  continuous_toFun := continuous_of_discreteTopology.comp e.formCocycle.continuous

variable (P) in
/-- The outer action of a form is the pinned part of its cocycle. -/
theorem outerAction_apply
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H)
    (σ : Gal(L/k)) : P.outerAction e σ = (P.baseChange L).toPinnedAut (e.formCocycle σ) :=
  (rfl)

variable (P) in
/-- The outer automorphism of the outer action at `σ` is the class of the cocycle at `σ`. So the
homomorphism from the Galois group to the outer automorphisms does not depend on the pinning. The
outer automorphisms are the classes modulo the rational points of the adjoint group of `G_L`, as in
`TauCeti.Pinning.outerAutEquivPinnedAut`. Since `L` is algebraically closed, these are the inner
automorphisms (`CommHopfAlgCat.range_centerQuotientAut_eq`). -/
@[simp]
theorem mk_outerAction
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H)
    (σ : Gal(L/k)) :
    (QuotientGroup.mk (P.outerAction e σ : Aut (CommHopfAlgCat.baseChange (K := L) H)) :
      Aut (CommHopfAlgCat.baseChange (K := L) H) ⧸
        (CommHopfAlgCat.baseChange (K := L) H).centerQuotientAut.range) =
      QuotientGroup.mk (e.formCocycle σ) := by
  rw [outerAction_apply, toPinnedAut_apply, mk_outerAutEquivPinnedAut]

/-- The outer action of a pinned twist is its cocycle. -/
theorem IsPinnedTwist.coe_outerAction (he : P.IsPinnedTwist e) (σ : Gal(L/k)) :
    (P.outerAction e σ : Aut (CommHopfAlgCat.baseChange (K := L) H)) = e.formCocycle σ := by
  rw [outerAction_apply, (P.baseChange L).toPinnedAut_eq_self (he σ)]

/-- If the cocycle of a form is given by a homomorphism `φ` to the pinned automorphisms, then `φ` is
the outer action of the form. -/
theorem outerAction_eq_of_formCocycle_eq {φ : Gal(L/k) →ₜ* (P.baseChange L).pinnedAut}
    (h : ∀ σ, e.formCocycle σ = φ σ) : P.outerAction e = φ :=
  DFunLike.ext _ _ fun σ ↦ by rw [outerAction_apply, h, toPinnedAut_coe]

variable (P L) in
/-- The outer action of the group itself is trivial. -/
@[simp]
theorem outerAction_refl :
    P.outerAction (Iso.refl (CommHopfAlgCat.baseChange (K := L) H)) = 1 :=
  DFunLike.ext _ _ fun σ ↦ by
    rw [outerAction_apply, Iso.formCocycle_refl, NonabelianH1.Cocycle.one_apply, map_one]
    simp

variable (P) in
/-- Changing a form by an isomorphism over `k` does not change its outer action. -/
@[simp]
theorem outerAction_mapIso_trans (i : H₁ ≅ H₂)
    (f : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    P.outerAction ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso i ≪≫ f) = P.outerAction f :=
  DFunLike.ext _ _ fun σ ↦ by
    rw [outerAction_apply, Iso.formCocycle_mapIso_trans, outerAction_apply]

variable (P) in
/-- The outer action of the isomorphism over `L` induced by an isomorphism over `k` is trivial. -/
@[simp]
theorem outerAction_mapIso (i : H₁ ≅ H) :
    P.outerAction ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso i) = 1 := by
  rw [← P.outerAction_refl L, ← P.outerAction_mapIso_trans i, Iso.trans_refl]

variable (P) in
/-- Changing the isomorphism of a form by an automorphism `a` of `G_L` conjugates the outer action
by the pinned part of `a`. -/
theorem outerAction_trans_asIso
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H)
    (a : Aut (CommHopfAlgCat.baseChange (K := L) H)) (σ : Gal(L/k)) :
    P.outerAction (e ≪≫ a.asIso) σ = (P.baseChange L).toPinnedAut a * P.outerAction e σ *
      ((P.baseChange L).toPinnedAut a)⁻¹ := by
  rw [outerAction_apply, Iso.formCocycle_trans_asIso, map_mul, map_mul, map_inv,
    P.toPinnedAut_smul, outerAction_apply]

variable (P) in
/-- **The outer action determines a form up to inner twists.** Two forms have the same outer action
exactly when the isomorphism over `L` between them is an inner twist. -/
theorem outerAction_eq_iff_isInnerTwist :
    P.outerAction e = P.outerAction f ↔ IsInnerTwist (e ≪≫ f.symm) := by
  simp only [GaloisPoints.isInnerTwist_trans_symm_iff, DFunLike.ext_iff, outerAction_apply,
    mul_inv_mem_range_innerAut_iff (P.baseChange L)]

variable (P) in
/-- A form is an inner twist of the group itself exactly when its outer action is trivial. -/
theorem outerAction_eq_one_iff : P.outerAction e = 1 ↔ IsInnerTwist e := by
  rw [← P.outerAction_refl L, outerAction_eq_iff_isInnerTwist, Iso.refl_symm, Iso.trans_refl]

variable (P) in
/-- An inner twist `ψ` between two forms conjugates their outer actions, by the pinned part of the
automorphism of `G_L` which `ψ` induces. -/
theorem outerAction_apply_eq_of_isInnerTwist
    {ψ : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H₂}
    (hψ : IsInnerTwist ψ) (σ : Gal(L/k)) :
    P.outerAction f σ = (P.baseChange L).toPinnedAut (.of (e.symm ≪≫ ψ ≪≫ f)) *
      P.outerAction e σ * ((P.baseChange L).toPinnedAut (.of (e.symm ≪≫ ψ ≪≫ f)))⁻¹ := by
  rw [← outerAction_trans_asIso]
  refine DFunLike.congr_fun (P.outerAction_eq_iff_isInnerTwist.2 ?_).symm σ
  simpa using hψ

variable (P) in
include P in
/-- If the pinning has no nontrivial automorphisms, then every form is an inner twist. -/
theorem isInnerTwist_of_subsingleton_pinnedAut [Subsingleton (P.baseChange L).pinnedAut]
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    IsInnerTwist e :=
  P.outerAction_eq_one_iff.1 <| DFunLike.ext _ _ fun _ ↦ Subsingleton.elim _ _

end Integral

variable (P) in
/-- **Every form is an inner twist of a pinned twist**: the twist by the pinned parts of the values
of the cocycle. -/
theorem exists_isPinnedTwist_isInnerTwist
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    ∃ (H₂ : CommHopfAlgCat.{u} k)
      (f : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H),
      P.IsPinnedTwist f ∧ IsInnerTwist (e ≪≫ f.symm) := by
  obtain ⟨H₂, f, hf⟩ := P.exists_formCocycle_eq_of_continuousMonoidHom (P.outerAction e)
  exact ⟨H₂, f, isPinnedTwist_of_formCocycle_eq hf,
    P.outerAction_eq_iff_isInnerTwist.1 (outerAction_eq_of_formCocycle_eq hf).symm⟩

variable (P) in
include P in
/-- **Existence of the quasi-split inner form.** Let `G₀` be a split reductive group with a pinning
over a field `k` of characteristic zero, and `L` an algebraic closure of `k`. For every group `G₁`
over `k` with an isomorphism `G₁_L ≃ G₀_L`, there is an inner twist between `G₁` and a reductive
group `G₂` over `k` that has a Borel subgroup defined over `k`. -/
theorem exists_isBorel_isInnerTwist
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    ∃ (H₂ : CommHopfAlgCat.{u} k) (_ : Algebra.FiniteType k H₂) (B : HopfIdeal k H₂)
      (ψ : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H₂),
      reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H₂) ∧
        B.IsBorel k H₂ ∧ IsInnerTwist ψ := by
  obtain ⟨H₂, f, hf, hψ⟩ := P.exists_isPinnedTwist_isInnerTwist e
  have : Algebra.FiniteType k H₂ := f.finiteType_of_baseChange
  obtain ⟨B, hB, -⟩ := hf.exists_isBorel
  exact ⟨H₂, this, B, _, .of_baseChange (K := L) <| (reductiveCommHopfAlgProperty L).prop_of_iso
    (ObjectProperty.isoMk _ f.symm) (P.baseChange L).reductive.reductiveCommHopfAlgProperty,
    hB, hψ⟩

/-- **Uniqueness of the quasi-split inner form, for pinned twists.** An inner twist `ψ` between two
pinned twists `G₁` and `G₂` of the same group is the composite of the base change of an isomorphism
over `k` and an inner automorphism. In particular `G₁` and `G₂` are isomorphic over `k`. -/
theorem IsPinnedTwist.exists_iso_of_isInnerTwist
    {e₁ : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H}
    {e₂ : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H}
    (h₁ : P.IsPinnedTwist e₁) (h₂ : P.IsPinnedTwist e₂)
    {ψ : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H₂}
    (hψ : IsInnerTwist ψ) :
    ∃ (i : H₁ ≅ H₂) (g : GaloisPoints k H₂ L),
      ψ = (CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso i ≪≫ conjIso g := by
  -- `ψ` is given by an automorphism `a` of `G_L`, and `b` is the pinned part of `a`.
  let a : Aut (CommHopfAlgCat.baseChange (K := L) H) := .of (e₁.symm ≪≫ ψ ≪≫ e₂)
  let b := (P.baseChange L).toPinnedAut a
  have ha : ψ = (e₁ ≪≫ a.asIso) ≪≫ e₂.symm := by simp [a]
  -- The cocycles of pinned twists are their outer actions, and `b` carries the first to the second.
  have hb : (e₁ ≪≫ b.val.asIso).formCocycle = e₂.formCocycle := by
    refine NonabelianH1.Cocycle.ext fun σ ↦ ?_
    rw [Iso.formCocycle_trans_asIso, smul_eq_self_of_mem_pinnedAut b.property,
      ← h₁.coe_outerAction, ← h₂.coe_outerAction, P.outerAction_apply_eq_of_isInnerTwist hψ,
      Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv]
  obtain ⟨i, hi⟩ := Iso.exists_mapIso_eq_of_formCocycle_eq hb
  -- The isomorphisms `ψ` and `i` differ by the inner part of `a`, transported to `G₂_L`.
  obtain ⟨g, hg⟩ := GaloisPoints.mem_range_innerAut_iff.1 <|
    e₂.symm.conjAut_mem_range_innerAut_iff.2 <|
      (P.baseChange L).mul_inv_toPinnedAut_mem_range_innerAut a
  refine ⟨i, g, ?_⟩
  rw [hi, ← hg, ha, Iso.conjAut_apply]
  ext1
  simp

end AlgClosed

end Pinning

end TauCeti

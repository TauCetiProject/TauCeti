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
a pinned twist of its split form. For the latter, over a finite extension which splits a maximal
torus of a Borel subgroup, see `TauCeti.HopfIdeal.IsBorel.exists_isPinnedTwist` in the file
`TauCeti/Algebra/AlgebraicGroup/Pinning/Root/Model/QuasiSplit.lean`.

## Main definitions

* `TauCeti.Pinning.IsPinnedTwist`: a form whose cocycle takes values in the pinned automorphisms.

## Main results

* `TauCeti.Pinning.exists_formCocycle_eq_of_continuousMonoidHom`: every continuous homomorphism from
  the Galois group to the pinned automorphisms is the cocycle of a pinned twist.
* `TauCeti.Pinning.IsPinnedTwist.exists_isBorel`: a pinned twist is quasi-split.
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

variable (P L) in
/-- A group with a pinning is a pinned twist of itself. -/
@[simp]
theorem isPinnedTwist_refl :
    P.IsPinnedTwist (Iso.refl (CommHopfAlgCat.baseChange (K := L) H)) := fun σ ↦ by
  rw [Iso.formCocycle_refl, NonabelianH1.Cocycle.one_apply]
  exact one_mem _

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

variable (P) in
/-- **Every form is an inner twist of a pinned twist**: the twist by the pinned parts of the values
of the cocycle. -/
theorem exists_isPinnedTwist_isInnerTwist
    (e : CommHopfAlgCat.baseChange (K := L) H₁ ≅ CommHopfAlgCat.baseChange (K := L) H) :
    ∃ (H₂ : CommHopfAlgCat.{u} k)
      (f : CommHopfAlgCat.baseChange (K := L) H₂ ≅ CommHopfAlgCat.baseChange (K := L) H),
      P.IsPinnedTwist f ∧ IsInnerTwist (e ≪≫ f.symm) := by
  let π : Aut (CommHopfAlgCat.baseChange (K := L) H) →ₜ* (P.baseChange L).pinnedAut :=
    { toMonoidHom := (P.baseChange L).toPinnedAut
      continuous_toFun := continuous_of_discreteTopology }
  have hπ (σ : Gal(L/k)) (a : Aut (CommHopfAlgCat.baseChange (K := L) H)) :
      π (σ • a) = σ • π a := by
    rw [trivialMulDistribMulAction_smul, ContinuousMonoidHom.coe_mk, P.toPinnedAut_smul]
  obtain ⟨H₂, f, hf⟩ := P.exists_formCocycle_eq_of_continuousMonoidHom (L := L) <|
    NonabelianH1.Cocycle.equivOfTrivial trivialMulDistribMulAction_smul
      (e.formCocycle.map (.id _) π hπ)
  have hf' (σ : Gal(L/k)) :
      f.formCocycle σ = ((P.baseChange L).toPinnedAut (e.formCocycle σ) : Aut _) := by
    have h := NonabelianH1.Cocycle.map_apply (.id _) π hπ e.formCocycle σ
    rw [ContinuousMonoidHom.coe_mk, ContinuousMonoidHom.coe_id, id_eq] at h
    rw [hf, NonabelianH1.Cocycle.equivOfTrivial_apply, ← h]
  refine ⟨H₂, f, fun σ ↦ hf' σ ▸ Subtype.property _,
    GaloisPoints.isInnerTwist_trans_symm_iff.2 fun σ ↦ ?_⟩
  exact hf' σ ▸ (P.baseChange L).mul_inv_toPinnedAut_mem_range_innerAut _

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
  -- Modulo inner automorphisms `a` carries the first cocycle to the second, hence so does `b`.
  have hb : (e₁ ≪≫ b.val.asIso).formCocycle = e₂.formCocycle := by
    refine NonabelianH1.Cocycle.ext fun σ ↦ ?_
    have h := GaloisPoints.isInnerTwist_trans_symm_iff.1 (ha ▸ hψ) σ
    lift e₁.formCocycle σ to (P.baseChange L).pinnedAut using h₁ σ with c₁ hc₁
    lift e₂.formCocycle σ to (P.baseChange L).pinnedAut using h₂ σ with c₂ hc₂
    rw [Iso.formCocycle_trans_asIso, ← hc₁, mul_inv_mem_range_innerAut_iff (P.baseChange L),
      map_mul, map_mul, map_inv, P.toPinnedAut_smul, toPinnedAut_coe, toPinnedAut_coe] at h
    rw [Iso.formCocycle_trans_asIso, smul_eq_self_of_mem_pinnedAut b.property, ← hc₁, ← h,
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

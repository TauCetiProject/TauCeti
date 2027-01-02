/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.Form
public import TauCeti.Algebra.AlgebraicGroup.GaloisPoints.AdjointAction
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange

/-!
# Inner twists of an affine group and the cohomology of its adjoint group

Let `G` be an affine group of finite type over a field `k`, with adjoint group `G_ad = G/Z`, and let
`L/k` be an integral extension, for instance a separable closure of `k`. An **inner twist** of `G`
split by `L` is a pair `(G', ψ)` of an affine group `G'` over `k` and an isomorphism
`ψ : G_L ≅ G'_L` such that for every `σ ∈ Gal(L/k)` the automorphism

`c_ψ(σ) = ψ⁻¹ ∘ σ(ψ)`

of `G_L` is given by a point of `G_ad` over `L`. This point is unique, and `c_ψ` is a continuous
1-cocycle of `Gal(L/k)` in the discrete group `G_ad(L)`. The point is not required to lift to
`G(L)`: over a separable closure of an imperfect field it may not, and then the condition is weaker
than `TauCeti.GaloisPoints.IsInnerTwist`.

Two inner twists `(G₁, ψ₁)` and `(G₂, ψ₂)` are **equivalent** if there are an isomorphism
`f : G₁ ≅ G₂` over `k` and a point `x ∈ G_ad(L)` with `f ∘ ψ₁ = ψ₂ ∘ Ad(x)`. If `L/k` is Galois, the
class of the cocycle gives a bijection from the equivalence classes to `H¹(Gal(L/k), G_ad(L))`. For
`L` a separable closure of `k` this is the set `H¹(k, G_ad)`, which is `TauCeti.GaloisH1` of the
coordinate Hopf algebra of `G_ad`.

Affine groups are represented by their coordinate Hopf algebras, so `ψ` and `f` are given by
coordinate maps in the opposite direction. The group `G` is arbitrary, and so is the characteristic
of `k`. The main case is that of a connected reductive group.

## Main definitions

* `TauCeti.InnerTwist H L`: the inner twists, split by `L`, of the affine group with coordinate Hopf
  algebra `H`.
* `TauCeti.InnerTwist.cocycle`: the cocycle of an inner twist in `G_ad(L)`.
* `TauCeti.InnerTwist.IsEquivalent`: equivalence of inner twists.
* `TauCeti.InnerTwist.cohomologyClass`: the class of the cocycle.
* `TauCeti.InnerTwist.classEquivH1`: the bijection of the set of equivalence classes with
  `H¹(Gal(L/k), G_ad(L))`, for a Galois extension.

## Main results

* `TauCeti.InnerTwist.isEquivalent_iff_cohomologyClass_eq`: two inner twists are equivalent exactly
  when their classes agree.
* `TauCeti.InnerTwist.exists_cocycle_eq`: every cocycle in `G_ad(L)` is the cocycle of an inner
  twist.
* `TauCeti.InnerTwist.reductive_form_iff`: the group `G'` is reductive exactly when `G` is.
* `TauCeti.InnerTwist.isEquivalent_trivial_of_isCocomm`: a commutative group has only the trivial
  inner twist.

## References

* T. Kaletha, *Rigid inner forms of real and p-adic groups*, Ann. of Math. 184 (2016), §5.1.
* J.-P. Serre, *Galois Cohomology*, Chapter III, §1.
* B. Conrad, *Reductive Group Schemes* (2014), §7.1.
-/

public section

open CategoryTheory

namespace TauCeti

universe u

open TauCeti.CommHopfAlgCat GaloisPoints

/-- An **inner twist**, split by the extension `L/k`, of the affine group `G` over `k` with
coordinate Hopf algebra `H`: a pair `(G', ψ)` of an affine group `G'` over `k` and an isomorphism
`ψ : G_L ≅ G'_L` such that each automorphism `ψ⁻¹ ∘ σ(ψ)` of `G_L` is given by a point of the
adjoint group over `L`. -/
structure InnerTwist {k : Type u} [Field k] (H : _root_.CommHopfAlgCat.{u} k)
    [Algebra.FiniteType k H] (L : Type u) [Field L] [Algebra k L] [Algebra.IsIntegral k L] where
  /-- The coordinate Hopf algebra of the affine group `G'` over `k`. -/
  form : _root_.CommHopfAlgCat.{u} k
  /-- The coordinate map `O(G'_L) ≅ O(G_L)` of the isomorphism `ψ : G_L ≅ G'_L`. -/
  iso : baseChange (K := L) form ≅ baseChange (K := L) H
  /-- The automorphism `ψ⁻¹ ∘ σ(ψ)` is given by a point of the adjoint group over `L`. -/
  formCocycle_mem (σ : Gal(L/k)) : iso.formCocycle σ ∈ Set.range (adjointAut L H)

namespace InnerTwist

section Integral

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {L : Type u} [Field L] [Algebra k L] [Algebra.IsIntegral k L] (P Q R : InnerTwist H L)

/-- Equality of the two components suffices, even though the isomorphism depends on the form. -/
@[ext]
theorem ext {P Q : InnerTwist H L} (h : P.form = Q.form) (hi : HEq P.iso Q.iso) : P = Q := by
  cases P
  cases Q
  cases h
  cases hi
  rfl

/-- The group `G'` of an inner twist is of finite type. -/
instance finiteType_form : Algebra.FiniteType k P.form :=
  P.iso.finiteType_of_baseChange

/-- **The group `G'` of an inner twist of `G` is reductive exactly when `G` is.** -/
theorem reductive_form_iff :
    reductiveCommHopfAlgProperty k (.of k P.form) ↔ reductiveCommHopfAlgProperty k (.of k H) := by
  rw [← reductiveCommHopfAlgProperty.baseChange_iff (K := L),
    ← reductiveCommHopfAlgProperty.baseChange_iff (K := L) (.of k H)]
  exact (reductiveCommHopfAlgProperty L).prop_iff_of_iso (ObjectProperty.isoMk _ P.iso)

/-- **The cocycle of an inner twist** `(G', ψ)`. Its value at `σ` is the point of `G_ad(L)` which
gives the automorphism `ψ⁻¹ ∘ σ(ψ)` of `G_L`. -/
noncomputable def cocycle : NonabelianH1.Cocycle Gal(L/k)
    (GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L) :=
  .liftOfMemRange (adjointAut L H) isEmbedding_adjointAut adjointAut_smul P.iso.formCocycle
    P.formCocycle_mem

/-- The cocycle of an inner twist gives the automorphisms `ψ⁻¹ ∘ σ(ψ)`. -/
@[simp]
theorem adjointAut_cocycle (σ : Gal(L/k)) : adjointAut L H (P.cocycle σ) = P.iso.formCocycle σ :=
  NonabelianH1.Cocycle.apply_liftOfMemRange ..

/-- The value of the cocycle at `σ` is the only point of `G_ad(L)` which gives the automorphism
`ψ⁻¹ ∘ σ(ψ)`. -/
theorem cocycle_apply_eq_iff {σ : Gal(L/k)}
    {x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L} :
    P.cocycle σ = x ↔ P.iso.formCocycle σ = adjointAut L H x := by
  rw [← adjointAut_injective.eq_iff, adjointAut_cocycle]

/-- The trivial inner twist `(G, id)`. -/
-- Exposed because the type of the component `iso` depends on the component `form`.
@[expose, simps]
noncomputable def trivial (H : _root_.CommHopfAlgCat.{u} k) [Algebra.FiniteType k H] (L : Type u)
    [Field L] [Algebra k L] [Algebra.IsIntegral k L] : InnerTwist H L where
  form := H
  iso := Iso.refl _
  formCocycle_mem σ := ⟨1, by
    rw [Iso.formCocycle_refl, NonabelianH1.Cocycle.one_apply, map_one]⟩

noncomputable instance : Inhabited (InnerTwist H L) := ⟨trivial H L⟩

/-- The trivial inner twist has the trivial cocycle. -/
@[simp]
theorem trivial_cocycle : (trivial H L).cocycle = 1 :=
  NonabelianH1.Cocycle.ext fun σ ↦ (cocycle_apply_eq_iff _).2 <|
    (DFunLike.congr_fun Iso.formCocycle_refl σ).trans <| by
      rw [NonabelianH1.Cocycle.one_apply, NonabelianH1.Cocycle.one_apply, map_one]

/-- **Equivalence of inner twists.** The inner twists `(G₁, ψ₁)` and `(G₂, ψ₂)` of `G` are
equivalent if there are an isomorphism `f : G₁ ≅ G₂` over `k` and a point `x ∈ G_ad(L)` with
`f ∘ ψ₁ = ψ₂ ∘ Ad(x)`. The equation is stated for the coordinate map `i` of `f⁻¹`. -/
def IsEquivalent : Prop :=
  ∃ (i : P.form ≅ Q.form)
    (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L),
    (baseChangeFunctor (K := L)).mapIso i ≪≫ Q.iso = P.iso ≪≫ (adjointAut L H x).asIso

variable {P Q R}

/-- The definition of equivalence, in coordinates. -/
theorem isEquivalent_iff : P.IsEquivalent Q ↔ ∃ (i : P.form ≅ Q.form)
    (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L),
    (baseChangeFunctor (K := L)).mapIso i ≪≫ Q.iso = P.iso ≪≫ (adjointAut L H x).asIso :=
  Iff.rfl

/-- An equivalence with point `x` changes the cocycle by the coboundary of `x`. -/
theorem cocycle_apply_of_mapIso_trans_eq {i : P.form ≅ Q.form}
    {x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L}
    (h : (baseChangeFunctor (K := L)).mapIso i ≪≫ Q.iso = P.iso ≪≫ (adjointAut L H x).asIso)
    (σ : Gal(L/k)) : Q.cocycle σ = x * P.cocycle σ * (σ • x)⁻¹ := by
  rw [cocycle_apply_eq_iff, ← Iso.formCocycle_mapIso_trans i, h, Iso.formCocycle_trans_asIso,
    map_mul, map_mul, map_inv, adjointAut_smul, adjointAut_cocycle]

/-- Equivalence of inner twists is reflexive. -/
@[refl]
theorem IsEquivalent.refl (P : InnerTwist H L) : P.IsEquivalent P :=
  ⟨Iso.refl _, 1, by
    rw [Functor.mapIso_refl, map_one, Aut.one_asIso, Iso.trans_refl]; exact Iso.refl_trans _⟩

/-- Equivalence of inner twists is symmetric. -/
@[symm]
theorem IsEquivalent.symm (h : P.IsEquivalent Q) : Q.IsEquivalent P := by
  obtain ⟨i, x, h⟩ := h
  refine ⟨i.symm, x⁻¹, ?_⟩
  have h' : P.iso = (baseChangeFunctor (K := L)).mapIso i ≪≫ Q.iso ≪≫
      (adjointAut L H x⁻¹).asIso := by
    rw [← Iso.trans_assoc, h, Iso.trans_assoc, map_inv, Aut.inv_asIso, Iso.self_symm_id,
      Iso.trans_refl]
  rw [h', Functor.mapIso_symm, Iso.symm_self_id_assoc]

/-- Equivalence of inner twists is transitive. -/
@[trans]
theorem IsEquivalent.trans (h : P.IsEquivalent Q) (h' : Q.IsEquivalent R) : P.IsEquivalent R := by
  obtain ⟨i, x, h⟩ := h
  obtain ⟨j, y, h'⟩ := h'
  refine ⟨i ≪≫ j, y * x, ?_⟩
  rw [Functor.mapIso_trans, Iso.trans_assoc, h', ← Iso.trans_assoc, h, Iso.trans_assoc, map_mul,
    Aut.mul_asIso]

variable (H L) in
/-- The setoid of equivalence of inner twists. -/
instance setoid : Setoid (InnerTwist H L) :=
  ⟨IsEquivalent, .refl, .symm, .trans⟩

/-- The relation of the setoid is equivalence of inner twists. -/
theorem equiv_iff : P ≈ Q ↔ P.IsEquivalent Q := Iff.rfl

variable (P) in
/-- The class in `H¹(Gal(L/k), G_ad(L))` of the cocycle of an inner twist. -/
noncomputable def cohomologyClass : NonabelianH1 Gal(L/k)
    (GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L) :=
  .mk P.cocycle

variable (P) in
/-- The cohomology class of an inner twist is the class of its cocycle. -/
theorem cohomologyClass_def : P.cohomologyClass = .mk P.cocycle :=
  (rfl)

/-- The trivial inner twist has the trivial class. -/
@[simp]
theorem cohomologyClass_trivial : (trivial H L).cohomologyClass = 1 := by
  rw [cohomologyClass_def, trivial_cocycle, NonabelianH1.mk_one]

/-- Equivalent inner twists have the same class. -/
theorem IsEquivalent.cohomologyClass_eq (h : P.IsEquivalent Q) :
    P.cohomologyClass = Q.cohomologyClass := by
  obtain ⟨i, x, h⟩ := h
  exact NonabelianH1.mk_eq_mk_iff.2
    ⟨x⁻¹, fun σ ↦ by rw [cocycle_apply_of_mapIso_trans_eq h, inv_inv, smul_inv']⟩

end Integral

section Galois

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H]
  {L : Type u} [Field L] [Algebra k L] [IsGalois k L] {P Q : InnerTwist H L}

/-- **Inner twists are classified by their cohomology classes**: two inner twists split by a Galois
extension are equivalent exactly when their classes agree. -/
theorem isEquivalent_iff_cohomologyClass_eq :
    P.IsEquivalent Q ↔ P.cohomologyClass = Q.cohomologyClass := by
  refine ⟨IsEquivalent.cohomologyClass_eq, fun h ↦ ?_⟩
  obtain ⟨x, hx⟩ := NonabelianH1.mk_eq_mk_iff.1 h
  obtain ⟨i, hi⟩ := Iso.exists_mapIso_eq_of_formCocycle_eq
    (e := P.iso ≪≫ (adjointAut L H x⁻¹).asIso) (f := Q.iso) <|
      NonabelianH1.Cocycle.ext fun σ ↦ by
        rw [Iso.formCocycle_trans_asIso, ← adjointAut_cocycle, ← adjointAut_cocycle, hx,
          ← adjointAut_smul, ← map_mul, ← map_inv, ← map_mul, smul_inv', inv_inv]
  refine ⟨i, x⁻¹, ?_⟩
  rw [hi, Iso.trans_assoc, Iso.symm_self_id, Iso.trans_refl]

/-- An inner twist is equivalent to the trivial one exactly when its class is trivial. -/
theorem isEquivalent_trivial_iff : P.IsEquivalent (trivial H L) ↔ P.cohomologyClass = 1 := by
  rw [isEquivalent_iff_cohomologyClass_eq, cohomologyClass_trivial]

/-- If the class of an inner twist `(G', ψ)` of `G` is trivial, then `G'` is isomorphic to `G` over
`k`. -/
theorem nonempty_form_iso_of_cohomologyClass_eq_one (h : P.cohomologyClass = 1) :
    Nonempty (P.form ≅ H) :=
  let ⟨i, _⟩ := isEquivalent_trivial_iff.2 h
  ⟨i⟩

/-- **Every cocycle in the adjoint group is the cocycle of an inner twist**, obtained by twisting
the Galois action on the coordinate algebra of `G_L`. -/
theorem exists_cocycle_eq (c : NonabelianH1.Cocycle Gal(L/k)
    (GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L)) :
    ∃ P : InnerTwist H L, P.cocycle = c := by
  have hsmul (σ : Gal(L/k))
      (x : GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L) :
      adjointAut L H (ContinuousMonoidHom.id Gal(L/k) σ • x) = σ • adjointAut L H x :=
    adjointAut_smul σ x
  obtain ⟨H₁, e, he⟩ := (c.map (.id _) (adjointAut L H) hsmul).exists_formCocycle_eq
  have h (σ : Gal(L/k)) : e.formCocycle σ = adjointAut L H (c σ) := by
    rw [he, NonabelianH1.Cocycle.map_apply, ContinuousMonoidHom.coe_id, id_eq]
  exact ⟨⟨H₁, e, fun σ ↦ ⟨c σ, (h σ).symm⟩⟩,
    NonabelianH1.Cocycle.ext fun σ ↦ (cocycle_apply_eq_iff _).2 (h σ)⟩

variable (H L) in
/-- **The classification of inner twists.** For a Galois extension `L/k`, the equivalence classes of
inner twists of `G` split by `L` are in bijection with `H¹(Gal(L/k), G_ad(L))`. -/
noncomputable def classEquivH1 : Quotient (setoid H L) ≃ NonabelianH1 Gal(L/k)
    (GaloisPoints k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L) :=
  .ofBijective (Quotient.lift cohomologyClass fun _ _ ↦ IsEquivalent.cohomologyClass_eq) <| by
    refine ⟨?_, fun c ↦ ?_⟩
    · rintro ⟨P⟩ ⟨Q⟩ h
      exact Quotient.sound (isEquivalent_iff_cohomologyClass_eq.2 h)
    · obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective c
      obtain ⟨P, rfl⟩ := exists_cocycle_eq c
      exact ⟨⟦P⟧, P.cohomologyClass_def⟩

/-- The bijection sends the class of an inner twist to its cohomology class. -/
@[simp]
theorem classEquivH1_mk (P : InnerTwist H L) : classEquivH1 H L ⟦P⟧ = P.cohomologyClass :=
  (rfl)

/-- **A commutative group has only the trivial inner twist**, because its adjoint group is
trivial. -/
theorem isEquivalent_trivial_of_isCocomm [Coalgebra.IsCocomm k H] (P : InnerTwist H L) :
    P.IsEquivalent (trivial H L) := by
  have := AlgHom.subsingleton_withConv_of_augmentation_eq_bot (B := L)
    (FiniteTypeCommHopfAlgCat.of k H).augmentation_centerQuotient_eq_bot_of_isCocomm
  have := (equiv k (FiniteTypeCommHopfAlgCat.of k H).centerQuotient.obj L).symm.subsingleton
  rw [isEquivalent_trivial_iff, cohomologyClass_def,
    NonabelianH1.Cocycle.ext fun σ ↦ Subsingleton.elim (P.cocycle σ) _, NonabelianH1.mk_one]

end Galois

end InnerTwist

end TauCeti

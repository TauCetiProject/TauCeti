/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.IsomorphismTheorem
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.ScalarConjugation
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Twist
public import TauCeti.Algebra.AlgebraicGroup.Reductive.Basic
import TauCeti.Algebra.AlgebraicGroup.Borel.FieldExtension
import TauCeti.Algebra.AlgebraicGroup.Pinning.GaloisInvariance
import TauCeti.Algebra.AlgebraicGroup.Pinning.QuasiSplit
import TauCeti.Algebra.AlgebraicGroup.Pinning.Uniqueness
import TauCeti.Algebra.AlgebraicGroup.Reductive.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Smooth.CharZero
import TauCeti.CategoryTheory.Endomorphism

/-!
# Quasi-split groups as twisted forms of split groups

Let `L` be a finite Galois extension of a field `k` of characteristic zero, and let `G` be a
reductive group over `k`. Suppose that `G_L` has a split maximal torus and a Borel subgroup
containing it which are stable under the automorphisms `σ` of `L` over `k`. This is the case if `G`
is quasi-split and `L` splits a maximal torus of a Borel subgroup over `k`. The automorphisms then
act on the based root datum of `G_L` (`TauCeti.SplitMaximalTorus.RootModel.scalarAction`). This file
shows that the based root datum with this action determines `G`, and how it does so.

* Two such groups are isomorphic over `k`, by an isomorphism which matches the tori and the Borel
  subgroups, exactly when there is an isomorphism of the based root data which is equivariant.
* Let `G'` be a group over `k` with a pinning of `G'_L` which is fixed by every `σ`, for instance
  a split group with a pinning over `k`, and with the same based root datum `(R, b)` as `G`. Then
  there is an isomorphism `G_L ≃ G'_L` whose cocycle sends `σ` to the pinned automorphism which
  induces the action of `σ` on `(R, b)`. So a quasi-split group is a pinned twist
  (`TauCeti.Pinning.IsPinnedTwist`) of its split form.
* The pinned automorphisms of `G'_L` are defined over `k`. So the action on `(R, b)` becomes a
  homomorphism `γ` from the automorphisms of `L` over `k` to those of `G'`, and through the
  isomorphism `σ` acts on the functions on `G'` over `k` as `γ σ`.

## Outline of the proof

The stable torus and Borel subgroup belong to a stable pinning
(`TauCeti.SplitMaximalTorus.exists_pinning_scalarConj_eq_reindex`). By the isomorphism theorem an
isomorphism of based root data is induced by a unique isomorphism over `L` which matches the
pinnings. Its conjugate by `σ` matches them too, so by uniqueness it is determined by its effect on
characters. This gives the cocycle, and the isomorphism descends to `k` if it is equivariant on
characters.

## Main declarations

* `TauCeti.SplitMaximalTorus.RootModel.existsUnique_comapOfIso_mapIso_eq_reindex_iff`: an
  isomorphism of based root data comes from a unique isomorphism over `k` which matches two stable
  pinnings exactly when it is equivariant.
* `TauCeti.SplitMaximalTorus.RootModel.exists_comapOfIso_mapIso_eq_reindex_iff`: the same for stable
  tori and Borel subgroups, where the isomorphism need not be unique.
* `TauCeti.HopfIdeal.IsBorel.exists_comapOfSurjective_eq_iff`: reductive groups over `k` with a
  Borel subgroup and a torus in it, which becomes split maximal over `L`, are classified by their
  based root data with the action of the automorphisms of `L`.
* `TauCeti.SplitMaximalTorus.RootModel.exists_iso_comapOfIso_eq_reindex_formCocycle_eq`: the cocycle
  of a group with a stable pinning as a form of a group with a fixed pinning, for an isomorphism
  which matches the pinnings.
* `TauCeti.SplitMaximalTorus.RootModel.exists_iso_formCocycle_eq` and
  `TauCeti.HopfIdeal.IsBorel.exists_iso_formCocycle_eq`: the cocycle of a group with a stable torus
  and Borel subgroup, and in particular of a quasi-split group, as a form of a group with a fixed
  pinning.
* `TauCeti.HopfIdeal.IsBorel.exists_isPinnedTwist`: a quasi-split group is a pinned twist of the
  split group.
* `TauCeti.SplitMaximalTorus.RootModel.descendedPinnedAut`: the automorphisms over `k` of a group
  with a fixed pinning which are attached to the automorphisms of its based root datum. They are
  those which preserve the pinning over `L`
  (`TauCeti.SplitMaximalTorus.RootModel.range_descendedPinnedAut`). By
  `TauCeti.SplitMaximalTorus.RootModel.formCocycle_eq_pinnedAutEquiv_symm_iff` they describe the
  Galois action on the twist.

## References

* B. Conrad, *Reductive Group Schemes* (2014), Theorem 6.1.17 (isomorphisms of pinned groups) and
  Chapter 7 (automorphisms and quasi-split forms).
-/

public section

open CategoryTheory
open scoped TensorProduct

namespace TauCeti

universe u

variable {k L : Type u} [Field k] [Field L] [CharZero L] [Algebra k L]
  {H H' : CommHopfAlgCat.{u} k} [Algebra.FiniteType k H] [Algebra.FiniteType k H'] {r : ℕ}

namespace SplitMaximalTorus.RootModel

variable {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {R : RootDatum ι X Y} {b : R.Base} {R' : RootDatum ι' X' Y'} {b' : R'.Base}

section Pinning

variable [Algebra.Smooth k H] [Algebra.Smooth k H']
  {P : Pinning L (CommHopfAlgCat.baseChange (K := L) H) r}
  {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H') r}
  (M : P.torus.RootModel P.borel b) (N : Q.torus.RootModel Q.borel b')

/-- **Isomorphisms over `k` of groups with stable pinnings.** Let `P` and `Q` be pinnings over `L`
which are stable under the automorphisms of `L` over `k`, and let `ε` be an isomorphism of their
based root data. Then `ε` is induced by an isomorphism of the groups over `k` which matches the
pinnings exactly when `ε` is equivariant for the actions on the based root data, and this
isomorphism is unique. -/
theorem existsUnique_comapOfIso_mapIso_eq_reindex_iff [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
    {hT hB hT' hB'}
    (hP : ∀ σ : L ≃ₐ[k] L, P.scalarConj σ = P.reindex (P.torus.scalarAction hT σ).toAdd.symm)
    (hQ : ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q.reindex (Q.torus.scalarAction hT' σ).toAdd.symm)
    (ε : R.Equiv R') (hb : b.map ε = b') :
    (∃! f : H ≅ H', Q.comapOfIso ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso f) =
      P.reindex (M.characterCongr N ε)) ↔
    ∀ (σ : L ≃ₐ[k] L) x, ε.weightEquiv ((M.scalarAction hT hB σ : R.Aut) • x) =
      (N.scalarAction hT' hB' σ : R'.Aut) • ε.weightEquiv x := by
  obtain ⟨e, he, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex N ε hb
  rw [Pinning.existsUnique_comapOfIso_mapIso_eq_reindex_iff he]
  exact forall_congr' fun σ ↦ (Pinning.scalarConjIso_eq_self_iff he (hP σ) (hQ σ)).trans
    (M.symm_scalarAction_trans_eq_iff N ε σ)

/-- **The cocycle of a group with a stable pinning.** Let `P` be a stable pinning and `Q` a fixed
pinning over `L`, of groups over `k`, with the same based root datum. Then some isomorphism over `L`
matches them, and the value at `σ` of its cocycle is the pinned automorphism which induces the
action of `σ` on the based root datum. -/
theorem exists_iso_comapOfIso_eq_reindex_formCocycle_eq [Algebra.IsIntegral k L]
    (N : Q.torus.RootModel Q.borel b) {hT hB}
    (hP : ∀ σ : L ≃ₐ[k] L, P.scalarConj σ = P.reindex (P.torus.scalarAction hT σ).toAdd.symm)
    (hQ : ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q) :
    ∃ e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H',
      Q.comapOfIso e = P.reindex (M.characterCongr N (.id R)) ∧
        ∀ σ : L ≃ₐ[k] L, e.formCocycle σ =
          (N.pinnedAutEquiv.symm (M.scalarAction hT hB σ) :
            Aut (CommHopfAlgCat.baseChange (K := L) H')) := by
  obtain ⟨e, he, -⟩ := M.existsUnique_pinning_comapOfIso_eq_reindex N (.id R) b.map_id
  refine ⟨e, he, fun σ ↦ Aut.ext_asIso_hom ?_⟩
  have h₁ := Pinning.comapOfIso_scalarConjIso_eq_reindex he (hP σ)
    ((hQ σ).trans Q.reindex_refl.symm)
  have h₂ := Q.comapOfIso_eq_reindex_characterAction
    (N.pinnedAutEquiv.symm (M.scalarAction hT hB σ))
  have h : CommHopfAlgCat.scalarConjIso σ e ≪≫
      (N.pinnedAutEquiv.symm (M.scalarAction hT hB σ)).val.asIso = e := by
    refine Q.comapOfIso_injective <|
      (Pinning.comapOfIso_trans_eq_reindex h₂ h₁).trans (Eq.trans ?_ he.symm)
    congr 1
    ext x : 1
    obtain ⟨x, rfl⟩ := (P.torus.scalarAction hT σ).toAdd.surjective x
    obtain ⟨x, rfl⟩ := M.characterEquiv.surjective x
    rw [AddEquiv.trans_apply, AddEquiv.trans_apply, AddEquiv.symm_apply_apply,
      ← characterEquiv_scalarAction_smul M hT hB]
    simp [-characterEquiv_scalarAction_smul]
  rw [Iso.formCocycle_asIso_hom, ← CommHopfAlgCat.scalarConjIso_inv, Iso.inv_comp_eq,
    ← Iso.trans_hom, h]

section Fixed

variable [Algebra.IsInvariant k L (L ≃ₐ[k] L)] (hQ : ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q)

/-- **The automorphisms over `k` attached to the automorphisms of the based root datum.** Let `Q` be
a pinning over `L` which is fixed by the automorphisms of `L` over `k`, for instance the base change
of a pinning over `k`. An automorphism of the based root datum is induced by a unique pinned
automorphism over `L`, and this is the base change of a unique automorphism over `k`, the value of
this homomorphism. -/
noncomputable def descendedPinnedAut : b'.basedAut →* Aut H' :=
  (MonoidHom.ofInjective ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut_injective H')).symm
    |>.toMonoidHom.comp
    ((Subgroup.inclusion (Pinning.pinnedAut_le_range_mapAut hQ)).comp
      N.pinnedAutEquiv.symm.toMonoidHom)

/-- The base change to `L` of the automorphism attached to `a` is the pinned automorphism which
induces `a`. -/
@[simp]
theorem mapAut_descendedPinnedAut (a : b'.basedAut) :
    (CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut H' (N.descendedPinnedAut hQ a) =
      (N.pinnedAutEquiv.symm a : Aut (CommHopfAlgCat.baseChange (K := L) H')) :=
  MonoidHom.apply_ofInjective_symm
    ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut_injective H') _

/-- An automorphism of the based root datum is determined by the attached automorphism over `k`. -/
theorem descendedPinnedAut_injective : Function.Injective (N.descendedPinnedAut hQ) := by
  intro a c h
  have h' := congrArg ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut H') h
  rw [mapAut_descendedPinnedAut, mapAut_descendedPinnedAut] at h'
  exact N.pinnedAutEquiv.symm.injective (Subtype.ext h')

/-- The automorphism attached to `a` is characterized by its base change to `L`. -/
theorem descendedPinnedAut_eq_iff {a : b'.basedAut} {f : Aut H'} :
    N.descendedPinnedAut hQ a = f ↔ (CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut H' f =
      (N.pinnedAutEquiv.symm a : Aut (CommHopfAlgCat.baseChange (K := L) H')) := by
  rw [← mapAut_descendedPinnedAut N hQ, eq_comm,
    ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut_injective H').eq_iff]

/-- The automorphisms over `k` attached to the automorphisms of the based root datum are those whose
base change to `L` preserves the pinning. -/
theorem range_descendedPinnedAut : (N.descendedPinnedAut hQ).range =
    Q.pinnedAut.comap ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapAut H') := by
  ext f
  simp only [MonoidHom.mem_range, descendedPinnedAut_eq_iff, Subgroup.mem_comap]
  exact ⟨fun ⟨a, ha⟩ ↦ ha ▸ Subtype.property _, fun hf ↦ ⟨N.pinnedAutEquiv ⟨_, hf⟩, by simp⟩⟩

omit [Algebra.FiniteType k H] [Algebra.Smooth k H] in
/-- **The Galois action on a twist.** The value at `σ` of the cocycle of a form of `H'` is the
pinned automorphism which induces `a` exactly when, through the isomorphism of the form, `σ` acts on
the functions on `H'` over `k` as the automorphism over `k` attached to `a`. -/
theorem formCocycle_eq_pinnedAutEquiv_symm_iff [Algebra.IsIntegral k L]
    {e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H'}
    {σ : L ≃ₐ[k] L} {a : b'.basedAut} :
    e.formCocycle σ = (N.pinnedAutEquiv.symm a : Aut (CommHopfAlgCat.baseChange (K := L) H')) ↔
      ∀ h : H', e.inv.hom (1 ⊗ₜ (N.descendedPinnedAut hQ a).asIso.hom.hom h) =
        σ • e.inv.hom (1 ⊗ₜ h) := by
  rw [← mapAut_descendedPinnedAut N hQ, Iso.formCocycle_eq_mapAut_iff]

end Fixed

end Pinning

section BorelPair

variable [Finite (L ≃ₐ[k] L)] {T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r}
  {B : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H)}

/-- **Isomorphisms over `k` of groups with stable Borel pairs.** Let two groups over `k` be
reductive over `L`, with split maximal tori over `L` and Borel subgroups containing them, all stable
under the automorphisms of `L` over `k`. An isomorphism `ε` of the based root data is induced by an
isomorphism of the groups over `k` which matches the tori and the Borel subgroups exactly when `ε`
is equivariant for the actions on the based root data. -/
theorem exists_comapOfIso_mapIso_eq_reindex_iff [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
    {T' : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H') r}
    {B' : HopfIdeal L (CommHopfAlgCat.baseChange (K := L) H')}
    (M : T.RootModel B b) (M' : T'.RootModel B' b')
    (hH : reductiveCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.of L (CommHopfAlgCat.baseChange (K := L) H)))
    (hH' : reductiveCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.of L (CommHopfAlgCat.baseChange (K := L) H')))
    (hBorel : B.IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H)) (hBT : B ≤ T.definingIdeal)
    (hBorel' : B'.IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H'))
    (hBT' : B' ≤ T'.definingIdeal) {hT hB hT' hB'} (ε : R.Equiv R') (hb : b.map ε = b') :
    (∃ f : H ≅ H', T'.comapOfIso ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso f) =
        T.reindex (M.characterCongr M' ε) ∧
      B'.comapOfSurjective ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso f).hom.hom
        (ConcreteCategory.bijective_of_isIso _).2 = B) ↔
    ∀ (σ : L ≃ₐ[k] L) x, ε.weightEquiv ((M.scalarAction hT hB σ : R.Aut) • x) =
      (M'.scalarAction hT' hB' σ : R'.Aut) • ε.weightEquiv x := by
  refine ⟨fun ⟨f, hf, _⟩ σ x ↦ M.weightEquiv_scalarAction_smul M' ε hf σ x, fun hε ↦ ?_⟩
  have : CharZero k := (algebraMap k L).charZero
  have := HopfAlgebra.smooth_of_charZero k H
  have := HopfAlgebra.smooth_of_charZero k H'
  obtain ⟨P, rfl, rfl, hP⟩ := T.exists_pinning_scalarConj_eq_reindex hH hT hBorel hBT hB
  obtain ⟨Q, rfl, rfl, hQ⟩ := T'.exists_pinning_scalarConj_eq_reindex hH' hT' hBorel' hBT' hB'
  obtain ⟨f, hf, -⟩ := (M.existsUnique_comapOfIso_mapIso_eq_reindex_iff M' hP hQ ε hb).mpr hε
  exact ⟨f, by rw [← Pinning.comapOfIso_torus, hf, Pinning.reindex_torus],
    by rw [← Pinning.comapOfIso_borel, hf, Pinning.reindex_borel]⟩

/-- **The cocycle of a group with a stable Borel pair.** Let a group over `k` be reductive over `L`,
with a split maximal torus over `L` and a Borel subgroup containing it, both stable under the
automorphisms of `L` over `k`. Let another group over `k` have a pinning `Q` over `L` which is fixed
by these automorphisms and has the same based root datum. Then some isomorphism over `L` matches the
tori and the Borel subgroups, and the value at `σ` of its cocycle is the pinned automorphism which
induces the action of `σ` on the based root datum. -/
theorem exists_iso_formCocycle_eq [Algebra.IsIntegral k L] [Algebra.Smooth k H']
    (M : T.RootModel B b)
    (hH : reductiveCommHopfAlgProperty L
      (FiniteTypeCommHopfAlgCat.of L (CommHopfAlgCat.baseChange (K := L) H)))
    (hBorel : B.IsBorelOver L (CommHopfAlgCat.baseChange (K := L) H)) (hBT : B ≤ T.definingIdeal)
    {hT hB} {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H') r}
    (N : Q.torus.RootModel Q.borel b) (hQ : ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q) :
    ∃ e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H',
      Q.torus.comapOfIso e = T.reindex (M.characterCongr N (.id R)) ∧
        Q.borel.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso _).2 = B ∧
          ∀ σ : L ≃ₐ[k] L, e.formCocycle σ =
            (N.pinnedAutEquiv.symm (M.scalarAction hT hB σ) :
              Aut (CommHopfAlgCat.baseChange (K := L) H')) := by
  have : CharZero k := (algebraMap k L).charZero
  have := HopfAlgebra.smooth_of_charZero k H
  obtain ⟨P, rfl, rfl, hP⟩ := T.exists_pinning_scalarConj_eq_reindex hH hT hBorel hBT hB
  obtain ⟨e, he, h⟩ := M.exists_iso_comapOfIso_eq_reindex_formCocycle_eq N hP hQ
  exact ⟨e, by rw [← Pinning.comapOfIso_torus, he, Pinning.reindex_torus],
    by rw [← Pinning.comapOfIso_borel, he, Pinning.reindex_borel], h⟩

end BorelPair

end SplitMaximalTorus.RootModel

namespace HopfIdeal.IsBorel

open SplitMaximalTorus

variable [Finite (L ≃ₐ[k] L)]
  {ι X Y ι' X' Y' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] {R : RootDatum ι X Y} {b : R.Base} {R' : RootDatum ι' X' Y'} {b' : R'.Base}
  {B I : HopfIdeal k H} {T : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H) r}

/-- **Classification of quasi-split groups by based root data with Galois action.** Let two
reductive groups over `k` have Borel subgroups `B` and `B'` over `k` containing closed subgroups,
defined by `I` and `I'`, which over `L` are the tori of split maximal tori. Then the groups are
isomorphic over `k`, by an isomorphism which matches these subgroups, exactly when there is an
isomorphism of the based root data which is equivariant for the automorphisms of `L` over `k`. -/
theorem exists_comapOfSurjective_eq_iff [Algebra.IsInvariant k L (L ≃ₐ[k] L)]
    {B' I' : HopfIdeal k H'}
    {T' : SplitMaximalTorus L (CommHopfAlgCat.baseChange (K := L) H') r}
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hH' : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H'))
    (hB : B.IsBorel k H) (hB' : B'.IsBorel k H') (hBI : B ≤ I) (hBI' : B' ≤ I')
    (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)
    (hT' : T'.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I')
    (M : T.RootModel (CommHopfAlgCat.baseChangeHopfIdeal (K := L) B) b)
    (M' : T'.RootModel (CommHopfAlgCat.baseChangeHopfIdeal (K := L) B') b') :
    (∃ f : H ≅ H',
      I'.comapOfSurjective f.hom.hom (ConcreteCategory.bijective_of_isIso f.hom).2 = I ∧
        B'.comapOfSurjective f.hom.hom (ConcreteCategory.bijective_of_isIso f.hom).2 = B) ↔
    ∃ ε : R.Equiv R', b.map ε = b' ∧ ∀ (σ : L ≃ₐ[k] L) x,
      ε.weightEquiv ((M.scalarAction (fun τ ↦ exists_scalarConj_eq_reindex τ hT)
          (fun τ ↦ CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal τ B) σ : R.Aut) • x) =
        (M'.scalarAction (fun τ ↦ exists_scalarConj_eq_reindex τ hT')
          (fun τ ↦ CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal τ B') σ : R'.Aut) •
            ε.weightEquiv x := by
  -- The base change of an isomorphism over `k` matches `J_L` and `J'_L` if it matches `J` and `J'`.
  have key (f : H ≅ H') (J : HopfIdeal k H) (J' : HopfIdeal k H') :
      (CommHopfAlgCat.baseChangeHopfIdeal (K := L) J').comapOfSurjective
          ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso f).hom.hom
          (ConcreteCategory.bijective_of_isIso _).2 =
        CommHopfAlgCat.baseChangeHopfIdeal (K := L) J ↔
      J'.comapOfSurjective f.hom.hom (ConcreteCategory.bijective_of_isIso f.hom).2 = J := by
    rw [← (CommHopfAlgCat.baseChangeHopfIdeal_injective (k := k) (K := L)).eq_iff,
      CommHopfAlgCat.baseChangeHopfIdeal_comapOfSurjective]
    simp only [Functor.mapIso_hom]
  constructor
  · rintro ⟨f, hfI, hfB⟩
    obtain ⟨φ, hφ⟩ := definingIdeal_eq_iff_exists_reindex_eq.mp (show T.definingIdeal =
      (T'.comapOfIso ((CommHopfAlgCat.baseChangeFunctor (K := L)).mapIso f)).definingIdeal by
        simp only [definingIdeal_comapOfIso, hT, hT', (key f I I').mpr hfI])
    obtain ⟨ε, hb, hε⟩ := M.exists_equiv_map_eq_of_comapOfIso_eq_reindex M' hφ.symm
      ((key f B B').mpr hfB)
    have hφε : φ = M.characterCongr M' ε :=
      (M.eq_characterCongr_iff M').mpr fun x ↦ by rw [hε]; simp
    exact ⟨ε, hb, M.weightEquiv_scalarAction_smul M' ε (f := f) (hφε ▸ hφ.symm)⟩
  · rintro ⟨ε, hb, hε⟩
    obtain ⟨f, hf, hfB⟩ := (M.exists_comapOfIso_mapIso_eq_reindex_iff M' (hH.baseChange)
      (hH'.baseChange) (hB.isBorelOver.baseChange L)
      (hT ▸ CommHopfAlgCat.baseChangeHopfIdeal_mono hBI) (hB'.isBorelOver.baseChange L)
      (hT' ▸ CommHopfAlgCat.baseChangeHopfIdeal_mono hBI') ε hb).mpr hε
    refine ⟨f, (key f I I').mp ?_, (key f B B').mp hfB⟩
    have h := congrArg definingIdeal hf
    simpa only [definingIdeal_comapOfIso, definingIdeal_reindex, hT, hT'] using h

/-- **A quasi-split group is a twist of the split group.** Let a reductive group over `k` have a
Borel subgroup `B` over `k` containing a closed subgroup, defined by `I`, which over `L` is the
torus of a split maximal torus `T`. Let another group over `k` have a pinning `Q` over `L` which is
fixed by the automorphisms of `L` over `k`, for instance a split group with a pinning over `k`
(`TauCeti.Pinning.scalarConj_baseChange`), and with the same based root datum. Then some isomorphism
over `L` matches the tori and the Borel subgroups, and the value at `σ` of its cocycle is the pinned
automorphism which induces the action of `σ` on the based root datum. -/
theorem exists_iso_formCocycle_eq [Algebra.IsIntegral k L] [Algebra.Smooth k H']
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (hB : B.IsBorel k H)
    (hBI : B ≤ I) (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)
    (M : T.RootModel (CommHopfAlgCat.baseChangeHopfIdeal (K := L) B) b)
    {Q : Pinning L (CommHopfAlgCat.baseChange (K := L) H') r}
    (N : Q.torus.RootModel Q.borel b) (hQ : ∀ σ : L ≃ₐ[k] L, Q.scalarConj σ = Q) :
    ∃ e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H',
      Q.torus.comapOfIso e = T.reindex (M.characterCongr N (.id R)) ∧
        Q.borel.comapOfSurjective e.hom.hom (ConcreteCategory.bijective_of_isIso _).2 =
          CommHopfAlgCat.baseChangeHopfIdeal (K := L) B ∧
        ∀ σ : L ≃ₐ[k] L, e.formCocycle σ =
          (N.pinnedAutEquiv.symm (M.scalarAction (fun τ ↦ exists_scalarConj_eq_reindex τ hT)
              (fun τ ↦ CommHopfAlgCat.mapBaseChangeHopfIdeal_baseChangeHopfIdeal τ B) σ) :
            Aut (CommHopfAlgCat.baseChange (K := L) H')) :=
  M.exists_iso_formCocycle_eq hH.baseChange (hB.isBorelOver.baseChange L)
    (hT ▸ CommHopfAlgCat.baseChangeHopfIdeal_mono hBI) N hQ

/-- **A quasi-split group is a pinned twist of the split group.** Let a reductive group over `k`
have a Borel subgroup `B` over `k` containing a closed subgroup, defined by `I`, which over `L` is
the torus of a split maximal torus. Let `P` be a pinning over `k` of a group which has over `L` the
same based root datum. Then the first group is a form of the second whose cocycle takes values in
the pinned automorphisms. -/
theorem exists_isPinnedTwist [Algebra.IsIntegral k L] [Algebra.Smooth k H']
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H)) (hB : B.IsBorel k H)
    (hBI : B ≤ I) (hT : T.definingIdeal = CommHopfAlgCat.baseChangeHopfIdeal (K := L) I)
    (M : T.RootModel (CommHopfAlgCat.baseChangeHopfIdeal (K := L) B) b) {P : Pinning k H' r}
    (N : (P.baseChange L).torus.RootModel (P.baseChange L).borel b) :
    ∃ e : CommHopfAlgCat.baseChange (K := L) H ≅ CommHopfAlgCat.baseChange (K := L) H',
      P.IsPinnedTwist e := by
  obtain ⟨e, -, -, he⟩ := hB.exists_iso_formCocycle_eq hH hBI hT M N P.scalarConj_baseChange
  exact ⟨e, Pinning.isPinnedTwist_iff.mpr fun σ ↦ he σ ▸ Subtype.property _⟩

end HopfIdeal.IsBorel

end TauCeti

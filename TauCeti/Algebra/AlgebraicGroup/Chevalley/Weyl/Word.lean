/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Chevalley.Torus.Weyl
import TauCeti.Algebra.AlgebraicGroup.Chevalley.RankOne
import TauCeti.Algebra.AlgebraicGroup.Chevalley.Root.Weyl
import TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange

/-!
# Strong-exchange shortening for lifted Weyl words

Let `G` be a group with a subgroup `T`, elements `nᵢ` lifting the simple reflections of the Weyl
group of a valid Dynkin type `t` (including `G₂`), and for each root `γ` a set `W γ` of lifts of
the reflection `s_γ`, such that

* conjugation by `nᵢ` carries `W γ` into `W (sᵢ γ)`,
* each `nᵢ` normalizes `T`, and `nᵢ` times an element of `W αᵢ` lies in `T`,
* `nᵢ` itself lies in `W αᵢ`.

Then every word in the `nᵢ` spelling `1` in the Weyl group lies in `T`
(`TauCeti.DynkinType.list_prod_mem_of_simplyConnectedWeylWordProd_eq_one`). The proof transports
the strong-exchange witness
(`RootPairing.exists_wordProd_drop_apply_eq_and_wordProd_eraseIdx_eq_mul_ofIdx`) from
`TauCeti.LinearAlgebra.RootSystem.Inversions.StrongExchange` to lifted words, deleting a crossing
letter up to a factor in `T`.

For a Chevalley datum `D` over an arbitrary commutative ring `A`, conjugating Steinberg's Weyl
element `n_γ(s)` by `n_{αᵢ}(1)` produces `n_{sᵢ γ}(ε s)`
(`ChevalleyDatum.weylElement_conj_weylElement`), so the hypotheses hold for the pinned simple Weyl
representatives, the elements `n_γ(s)` and the actual character-lattice torus `T_D(A)`. The same
statement serves Steinberg's presented group, whose relations give these identities as well.

## Main results

* `TauCeti.DynkinType.list_prod_mem_of_simplyConnectedWeylWordProd_eq_one`: under the hypotheses
  above, a lifted word spelling `1` in the Weyl group lies in `T`.
* `ChevalleyDatum.weylWord_mem_range_torusPoints_of_simplyConnectedWeylWordProd_eq_one`: any
  word of pinned simple Weyl representatives spelling `1` in the Weyl group lies in
  `(D.torusPoints A).range`, over every commutative ring `A` and for every valid Dynkin type.

## References

* R. Steinberg, *Lectures on Chevalley Groups*, Chapter 3, Lemmas 19–22.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, GTM 9, Ch. III, §10.3.
* R. W. Carter, *Simple Groups of Lie Type*, §7.2.
-/

public section

namespace TauCeti.DynkinType

variable {t : DynkinType} {ht : t.Valid} {G : Type*} [Group G] {T : Subgroup G}
  {n : Fin t.rank → G} {W : Fin t.numRoots → Set G}

/-- Conjugating an element of `W γ` by a lifted word lands in `W (w γ)`, for `w` the Weyl element
the word spells. -/
private theorem list_prod_conj_mem
    (hconj : ∀ i γ, ∀ x ∈ W γ, n i * x * (n i)⁻¹ ∈
      W ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ))
    (l : List (Fin t.rank)) {γ : Fin t.numRoots} {x : G} (hx : x ∈ W γ) :
    (l.map n).prod * x * ((l.map n).prod)⁻¹ ∈
      W ((t.simplyConnectedRootDatum ht).weylGroupToPerm
        (t.simplyConnectedWeylWordProd ht l) γ) := by
  induction l with
  | nil => simpa using hx
  | cons i l ih =>
    have h := hconj i _ _ ih
    rw [List.map_cons, List.prod_cons, mul_inv_rev, simplyConnectedWeylWordProd_cons,
      RootPairing.weylGroupToPerm_ofIdx_mul_apply]
    simpa only [mul_assoc] using h

/-- **Strong-exchange shortening of lifted words.** If `l` spells a Weyl element sending a positive
root `γ` to a negative root, multiplying the lifted word on the right by an element of `W γ`
deletes a letter from `l` up to a left factor in `T`. -/
private theorem exists_eraseIdx_list_prod_mul
    (hconj : ∀ i γ, ∀ x ∈ W γ, n i * x * (n i)⁻¹ ∈
      W ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ))
    (hnorm : ∀ i, n i ∈ Subgroup.normalizer (T : Set G))
    (hcancel : ∀ i, ∀ x ∈ W (t.simpleIndex ht i), n i * x ∈ T)
    {γ : Fin t.numRoots} (hγ : (t.simplyConnectedBase ht).IsPos γ) (l : List (Fin t.rank))
    (h : ¬(t.simplyConnectedBase ht).IsPos
      ((t.simplyConnectedRootDatum ht).weylGroupToPerm (t.simplyConnectedWeylWordProd ht l) γ))
    {x : G} (hx : x ∈ W γ) :
    ∃ p < l.length,
      t.simplyConnectedWeylWordProd ht (l.eraseIdx p) =
        t.simplyConnectedWeylWordProd ht l *
          RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ ∧
      ∃ y ∈ T, (l.map n).prod * x = y * ((l.eraseIdx p).map n).prod := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  let e := t.simpleSupportEquivSimplyConnectedBase ht
  rw [← t.wordProd_map_simpleSupportEquiv ht] at h
  obtain ⟨p, hp, hdrop, hwp⟩ :=
    (t.simplyConnectedRootDatum ht).exists_wordProd_drop_apply_eq_and_wordProd_eraseIdx_eq_mul_ofIdx
      (t.simplyConnectedBase ht) hγ (l.map e) h
  have hp' : p < l.length := by simpa using hp
  have hdrop' :
      (t.simplyConnectedRootDatum ht).weylGroupToPerm
          (t.simplyConnectedWeylWordProd ht (l.drop (p + 1))) γ =
        t.simpleIndex ht l[p] := by
    simpa [e, ← List.map_drop] using hdrop
  have hwp' :
      t.simplyConnectedWeylWordProd ht (l.eraseIdx p) =
        t.simplyConnectedWeylWordProd ht l *
          RootPairing.weylGroup.ofIdx (t.simplyConnectedRootDatum ht) γ := by
    simpa [e, List.eraseIdx_map] using hwp
  -- The suffix after the crossing letter carries `x` into `W αᵢ` for that letter `i`, where it
  -- cancels against `nᵢ` up to `T`; the prefix then moves the factor in `T` to the left.
  let pre := ((l.take p).map n).prod
  let suf := ((l.drop (p + 1)).map n).prod
  have hmid : n l[p] * (suf * x * suf⁻¹) ∈ T :=
    hcancel _ _ (hdrop' ▸ list_prod_conj_mem hconj (l.drop (p + 1)) hx)
  have hpre : pre ∈ Subgroup.normalizer (T : Set G) :=
    list_prod_mem fun _ hy => by
      obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
      exact hnorm i
  refine ⟨p, hp', hwp', pre * (n l[p] * (suf * x * suf⁻¹)) * pre⁻¹,
    (Subgroup.mem_normalizer_iff.mp hpre _).mp hmid, ?_⟩
  have hl_split : l.take p ++ l[p] :: l.drop (p + 1) = l := by
    rw [← List.drop_eq_getElem_cons hp', List.take_append_drop]
  calc
    (l.map n).prod * x = pre * (n l[p] * suf * x) := by
          conv_lhs => rw [← hl_split]
          simp only [pre, suf, List.map_append, List.map_cons, List.prod_append, List.prod_cons,
            mul_assoc]
    _ = pre * (n l[p] * (suf * x * suf⁻¹)) * pre⁻¹ * (pre * suf) := by group
    _ = _ := by
          rw [List.eraseIdx_eq_take_drop_succ, List.map_append, List.prod_append]

/-- **A lifted word spelling `1` in the Weyl group lies in `T`.** Let `nᵢ ∈ G` lift the simple
reflections and `W γ ⊆ G` the reflection in each root `γ`, so that conjugation by `nᵢ` carries
`W γ` into `W (sᵢ γ)`, each `nᵢ` normalizes `T`, `nᵢ` times an element of `W αᵢ` lies in `T`, and
`nᵢ ∈ W αᵢ`. Then every word in the `nᵢ` whose product of simple reflections is `1` lies in `T`. -/
theorem list_prod_mem_of_simplyConnectedWeylWordProd_eq_one
    (hconj : ∀ i γ, ∀ x ∈ W γ, n i * x * (n i)⁻¹ ∈
      W ((t.simplyConnectedRootDatum ht).reflectionPerm (t.simpleIndex ht i) γ))
    (hnorm : ∀ i, n i ∈ Subgroup.normalizer (T : Set G))
    (hcancel : ∀ i, ∀ x ∈ W (t.simpleIndex ht i), n i * x ∈ T)
    (hsimple : ∀ i, n i ∈ W (t.simpleIndex ht i))
    (l : List (Fin t.rank)) (hl : t.simplyConnectedWeylWordProd ht l = 1) :
    (l.map n).prod ∈ T := by
  let _ := t.isReduced_simplyConnectedRootDatum ht
  let P := t.simplyConnectedRootDatum ht
  let b := t.simplyConnectedBase ht
  induction h : l.length using Nat.strong_induction_on generalizing l with
  | _ m ih =>
    rcases List.eq_nil_or_concat l with rfl | ⟨l₁, k, rfl⟩
    · simp
    · rw [List.concat_eq_append, simplyConnectedWeylWordProd_append,
        simplyConnectedWeylWordProd_cons, simplyConnectedWeylWordProd_nil, mul_one] at hl
      have hl₁ :
          t.simplyConnectedWeylWordProd ht l₁ =
            RootPairing.weylGroup.ofIdx P (t.simpleIndex ht k) :=
        (eq_inv_of_mul_eq_one_left hl).trans (RootPairing.weylGroup.ofIdx_inv_eq P _)
      have hkpos : b.IsPos (t.simpleIndex ht k) := by
        rw [← mem_posRoots, ← posRoots_rationalRootSystem]
        exact simpleIndex_mem_posRoots k
      have hkneg :
          ¬b.IsPos
            (P.weylGroupToPerm (t.simplyConnectedWeylWordProd ht l₁) (t.simpleIndex ht k)) := by
        rw [hl₁, RootPairing.weylGroupToPerm_ofIdx_apply, ← mem_posRoots]
        exact reflectionPerm_self_notMem_posRoots P b ((mem_posRoots P b _).mpr hkpos)
      obtain ⟨p, hp, hwp, y, hy, hr⟩ :=
        exists_eraseIdx_list_prod_mul hconj hnorm hcancel hkpos l₁ hkneg (hsimple k)
      have hlen_lt : (l₁.eraseIdx p).length < m := by
        have hlen' := List.length_eraseIdx_add_one hp
        rw [← h, List.concat_eq_append, List.length_append]
        omega
      rw [List.concat_eq_append, List.map_append, List.prod_append, List.map_singleton,
        List.prod_singleton, hr]
      exact mul_mem hy (ih _ hlen_lt (l₁.eraseIdx p) (hwp.trans hl) rfl)

namespace ChevalleyDatum

universe v

variable (D : ChevalleyDatum t ht)

/-- **Any word of simple Weyl representatives spelling `1` in the Weyl group lies in the actual
torus `T_D(A)`**, over an arbitrary commutative ring `A` and for every valid Dynkin type. -/
theorem weylWord_mem_range_torusPoints_of_simplyConnectedWeylWordProd_eq_one (A : Type v)
    [CommRing A] (l : List (Fin t.rank)) (hl : t.simplyConnectedWeylWordProd ht l = 1) :
    (l.map fun i => D.weylElement (t.simpleIndex ht i) A 1).prod ∈ (D.torusPoints A).range := by
  refine list_prod_mem_of_simplyConnectedWeylWordProd_eq_one
    (W := fun γ => Set.range (D.weylElement γ A))
    (fun i γ _ ⟨s, hs⟩ => ⟨_, hs ▸ (D.weylElement_conj_weylElement i γ A s).symm⟩)
    (fun i => D.weylElement_mem_normalizer_range_torusPoints i A) (fun i _ ⟨s, hs⟩ => ?_)
    (fun i => ⟨1, rfl⟩) l hl
  have h : D.weylElement (t.simpleIndex ht i) A 1 * D.weylElement (t.simpleIndex ht i) A s =
      D.weylElement (t.simpleIndex ht i) A 1 * D.torusPoints A (D.simpleCorootParameter i A s) *
          (D.weylElement (t.simpleIndex ht i) A 1)⁻¹ *
        (D.weylElement (t.simpleIndex ht i) A 1 * D.weylElement (t.simpleIndex ht i) A 1) := by
    rw [D.weylElement_simpleIndex_eq_torusPoints_mul A i s]
    group
  rw [← hs, h, D.weylElement_conj_torusPoints, D.weylElement_mul_self,
    D.simpleCorootPoints_eq_torusPoints, ← map_mul]
  exact ⟨_, rfl⟩

end ChevalleyDatum

end TauCeti.DynkinType

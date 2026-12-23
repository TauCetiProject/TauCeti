/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CompositionSeries.JordanHolder
public import TauCeti.RepresentationTheory.CharacterTable.Glauberman.CompositionSeries
import TauCeti.GroupTheory.Solvable.Composition.Series
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Independence
import TauCeti.RepresentationTheory.CharacterTable.Glauberman.Step

/-!
# Transitivity of Glauberman's construction

Let a finite solvable group `S` act on a finite group `Γ` with coprime orders, and let `T` be a
normal subgroup of `S`. Then `T` acts on `Γ`, and `S ⧸ T` acts on `C_Γ(T)` with fixed subgroup
`C_Γ(S)`. This file proves that Glauberman's construction for `S` is the composite of those for
`S ⧸ T` and `T`,
`Irr(C_Γ(S)) → Irr(C_Γ(T)) → Irr(Γ)`.

A composition series `t` of `T` and one `q` of `S ⧸ T` combine to a composition series of `S`
through `T`, `TauCeti.GroupCompositionSeries.extension t q`. Along it, the stages from `S` down to
`T` are those of `q`, and the stages from `T` down to `1` are those of `t`. The result for
other series of `S` follows because Glauberman's character does not depend on the series.

## Main results

* `TauCeti.GroupCompositionSeries.glaubermanStage_extension_natAdd` and
  `TauCeti.GroupCompositionSeries.glaubermanStage_extension_castLE`: the stages of the construction
  along `t.extension q`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_extension`: transitivity along `t.extension q`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_eq_glaubermanLift_glaubermanLift`: transitivity for
  arbitrary composition series of `S`, `T` and `S ⧸ T`.
* `TauCeti.GroupCompositionSeries.glaubermanLift_eq_cyclicCorrespondentInv_cyclicCorrespondentInv`:
  if `T` and `S ⧸ T` are cyclic, `Λ` is the composite of two inverse cyclic correspondences.

## References

* G. Glauberman, *Correspondences of characters for relatively prime operator groups*,
  Canad. J. Math. 20 (1968), 1465–1488, Theorem 4, p. 1478.
-/

public section

open Subgroup

namespace TauCeti

variable {k Γ S : Type*} [Field k] [Group Γ] [Group S] [MulDistribMulAction S Γ]

/-- The extension by zero of a function on a subgroup vanishes off the subgroup. -/
private theorem extend_coe_apply_of_notMem {H : Subgroup Γ} (f : H → k) {x : Γ} (hx : x ∉ H) :
    Function.extend (fun y : H ↦ (y : Γ)) f 0 x = 0 :=
  Function.extend_apply' _ _ _ fun ⟨y, hy⟩ ↦ hx (hy ▸ y.property)

/-- A step depends only on the two subgroups, not on the proof of normality. -/
private theorem glaubermanStep_congr_subgroup {U T U' T' : Subgroup S}
    {_ : (U.subgroupOf T).Normal} [(U'.subgroupOf T').Normal] (hU : U = U') (hT : T = T')
    (μ : Γ → k) : glaubermanStep U T μ = glaubermanStep U' T' μ := by
  subst hU hT
  rfl

namespace GroupCompositionSeries

variable [IsAlgClosed k] [CharZero k] [Finite Γ] [Group.IsSolvable S]
  {T : Subgroup S} [T.Normal]

omit [Finite Γ] [Group.IsSolvable S] [CharZero k] [IsAlgClosed k] in
/-- An irreducible character of `C_Γ(S)`, read on the fixed points of `S ⧸ T` in `C_Γ(T)`. -/
private theorem comp_subgroupQuotientEquiv_mem {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    (fun x ↦ θ (FixedPoints.subgroupQuotientEquiv (H := T) x)) ∈
      irreducibleCharacters k (FixedPoints.subgroup (S ⧸ T) (FixedPoints.subgroup T Γ)) :=
  (FixedPoints.subgroupQuotientEquiv (H := T) (α := Γ)).comp_mem_irreducibleCharacters_iff.2 hθ

/-- **The upper stages along an extension of series**: between `S` and `T`, the stages along
`t.extension q` are those of the series `q` of `S ⧸ T` acting on `C_Γ(T)`, extended by zero. -/
theorem glaubermanStage_extension_natAdd (t : GroupCompositionSeries T)
    (q : GroupCompositionSeries (S ⧸ T)) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (i : Fin (q.length + 1)) :
    (t.extension q).glaubermanStage θ (i.natAdd t.length) =
      Function.extend (fun x : FixedPoints.subgroup T Γ ↦ (x : Γ))
        (q.glaubermanStage (fun x ↦ θ (FixedPoints.subgroupQuotientEquiv x)) i) 0 := by
  have := (t.extension q).finite
  have hval : Function.Injective fun x : FixedPoints.subgroup T Γ ↦ (x : Γ) :=
    Subtype.val_injective
  have hθ' := comp_subgroupQuotientEquiv_mem (T := T) hθ
  induction i using Fin.reverseInduction with
  | last =>
    refine ((t.extension q).glaubermanStage_last θ).trans (funext fun x ↦ ?_)
    by_cases hxT : x ∈ FixedPoints.subgroup T Γ
    · refine .trans ?_ (hval.extend_apply (q.glaubermanStage _ _) 0 ⟨x, hxT⟩).symm
      by_cases hx : x ∈ FixedPoints.subgroup S Γ
      · let y : FixedPoints.subgroup (S ⧸ T) (FixedPoints.subgroup T Γ) :=
          ⟨⟨x, hxT⟩, FixedPoints.mem_subgroup_quotient_iff.2 hx⟩
        refine .trans ?_ (q.glaubermanStage_last_apply _ y).symm
        have h := Subtype.val_injective.extend_apply θ 0 (FixedPoints.subgroupQuotientEquiv y)
        rwa [FixedPoints.coe_subgroupQuotientEquiv] at h
      · rw [extend_coe_apply_of_notMem θ hx, q.glaubermanStage_last_apply_of_notMem _
          fun h ↦ hx (FixedPoints.mem_subgroup_quotient_iff.1 h)]
    · rw [extend_coe_apply_of_notMem _ hxT, extend_coe_apply_of_notMem θ fun hx ↦ hxT <|
        (FixedPoints.mem_subgroup T Γ x).2 fun a ↦ (FixedPoints.mem_subgroup S Γ x).1 hx a]
  | cast i ih =>
    have := q.isCyclic_quotient i
    have hle := (q.step i).lt.le
    refine ((t.extension q).glaubermanStage_castSucc θ (i.natAdd t.length)).trans ?_
    refine (glaubermanStep_congr_subgroup (extension_natAdd t q i) (extension_succ_natAdd t q i)
      _).trans ?_
    refine (congrArg (glaubermanStep ((q i.castSucc).comap (QuotientGroup.mk' T))
      ((q i.succ).comap (QuotientGroup.mk' T))) ih).trans (funext fun x ↦ ?_)
    by_cases hx : x ∈ FixedPoints.subgroup T Γ
    · have hμ := q.glaubermanStage_mem_irreducibleCharacters
        (FixedPoints.coprime_natCard_quotient hcop) hθ' i.succ
      refine (glaubermanStep_comap_mk' hle (hcop.coprime_dvd_right (card_subgroup_dvd_card _))
        (by simpa only [hval.extend_apply] using hμ) ⟨x, hx⟩).trans ?_
      refine .trans ?_ (hval.extend_apply (q.glaubermanStage _ _) 0 ⟨x, hx⟩).symm
      simp only [hval.extend_apply, glaubermanStage_castSucc]
    · rw [extend_coe_apply_of_notMem _ hx]
      exact glaubermanStep_apply_of_notMem_fixedPoints (comap_mono hle) _
        fun h ↦ hx (fixedPoints_subgroup_antitone S Γ (QuotientGroup.le_comap_mk' T _) h)

/-- **The lower stages along an extension of series**: between `T` and `1`, the stages along
`t.extension q` are those of the series `t` of `T`, starting from the character of `C_Γ(T)` built
along `q`. -/
theorem glaubermanStage_extension_castLE (t : GroupCompositionSeries T)
    (q : GroupCompositionSeries (S ⧸ T)) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) (i : Fin (t.length + 1)) :
    (t.extension q).glaubermanStage θ (i.castLE (by simp)) =
      t.glaubermanStage
        (q.glaubermanLift fun x ↦ θ (FixedPoints.subgroupQuotientEquiv x)) i := by
  have := (t.extension q).finite
  have hη := q.glaubermanLift_mem_irreducibleCharacters
    (FixedPoints.coprime_natCard_quotient hcop) (comp_subgroupQuotientEquiv_mem (T := T) hθ)
  have hcopT := hcop.coprime_dvd_right T.card_subgroup_dvd_card
  induction i using Fin.reverseInduction with
  | last =>
    rw [glaubermanStage_last, ← glaubermanStage_zero]
    exact glaubermanStage_extension_natAdd t q hcop hθ 0
  | cast i ih =>
    have := t.isCyclic_quotient i
    refine ((t.extension q).glaubermanStage_castSucc θ (i.castAdd q.length)).trans ?_
    refine (glaubermanStep_congr_subgroup (extension_castAdd t q i) (extension_succ_castAdd t q i)
      _).trans ?_
    refine (congrArg (glaubermanStep ((t i.castSucc).map T.subtype)
      ((t i.succ).map T.subtype)) ih).trans ?_
    rw [glaubermanStage_castSucc, glaubermanStep_map_subtype (t.step i).lt.le
      (hcopT.coprime_dvd_right (card_subgroup_dvd_card _))
      (t.glaubermanStage_mem_irreducibleCharacters hcopT hη i.succ)]

/-- **Transitivity along an extension of series**: along the composition series of `S` built from
one of `T` and one of `S ⧸ T`, Glauberman's construction is the construction for `S ⧸ T` acting on
`C_Γ(T)` followed by the one for `T` acting on `Γ`. -/
theorem glaubermanLift_extension (t : GroupCompositionSeries T)
    (q : GroupCompositionSeries (S ⧸ T)) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    (t.extension q).glaubermanLift θ =
      t.glaubermanLift (q.glaubermanLift fun x ↦ θ (FixedPoints.subgroupQuotientEquiv x)) := by
  rw [← glaubermanStage_zero, ← glaubermanStage_zero]
  exact glaubermanStage_extension_castLE t q hcop hθ 0

/-- **Transitivity of Glauberman's construction**: for a normal subgroup `T` of a solvable group `S`
acting on `Γ` with coprime orders, `Λ_S = Λ_T ∘ Λ_{S ⧸ T}`, where `S ⧸ T` acts on `C_Γ(T)` and its
fixed subgroup is identified with `C_Γ(S)`. The three composition series are arbitrary. -/
theorem glaubermanLift_eq_glaubermanLift_glaubermanLift (s : GroupCompositionSeries S)
    (t : GroupCompositionSeries T) (q : GroupCompositionSeries (S ⧸ T))
    (hcop : (Nat.card Γ).Coprime (Nat.card S)) {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ =
      t.glaubermanLift (q.glaubermanLift fun x ↦ θ (FixedPoints.subgroupQuotientEquiv x)) :=
  (s.glaubermanLift_eq_glaubermanLift _ hcop hθ).trans (t.glaubermanLift_extension q hcop hθ)

omit [Group.IsSolvable S] in
/-- **Two cyclic factors**: if `T` and `S ⧸ T` are cyclic, for instance if `S` is cyclic, then `Λ`
is the inverse cyclic correspondence for `S ⧸ T` acting on `C_Γ(T)`, followed by the one for `T`
acting on `Γ`. -/
theorem glaubermanLift_eq_cyclicCorrespondentInv_cyclicCorrespondentInv [IsCyclic T]
    [IsCyclic (S ⧸ T)] (s : GroupCompositionSeries S) (hcop : (Nat.card Γ).Coprime (Nat.card S))
    {θ : FixedPoints.subgroup S Γ → k}
    (hθ : θ ∈ irreducibleCharacters k (FixedPoints.subgroup S Γ)) :
    s.glaubermanLift θ = cyclicCorrespondentInv T
      (cyclicCorrespondentInv (S ⧸ T) fun x ↦ θ (FixedPoints.subgroupQuotientEquiv x)) := by
  have : Group.IsSolvable S := Group.isSolvable_of_subgroup_quotient T
  have := s.finite
  obtain ⟨t⟩ := nonempty_groupCompositionSeries (G := T)
  obtain ⟨q⟩ := nonempty_groupCompositionSeries (G := S ⧸ T)
  have hcopQ := FixedPoints.coprime_natCard_quotient (α := Γ) (H := T) hcop
  have hθ' := comp_subgroupQuotientEquiv_mem (T := T) hθ
  rw [s.glaubermanLift_eq_glaubermanLift_glaubermanLift t q hcop hθ,
    ← q.glaubermanLift_eq_cyclicCorrespondentInv hcopQ hθ',
    t.glaubermanLift_eq_cyclicCorrespondentInv (hcop.coprime_dvd_right T.card_subgroup_dvd_card)
      (q.glaubermanLift_mem_irreducibleCharacters hcopQ hθ')]

end GroupCompositionSeries

end TauCeti

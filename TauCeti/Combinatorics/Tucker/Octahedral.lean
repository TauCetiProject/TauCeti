/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Sign.Defs
public import Mathlib.Algebra.Order.Group.Unbundled.Abs
public import Mathlib.Algebra.Order.Group.Int
public import TauCeti.Data.SignType.Specializes
import TauCeti.Combinatorics.Tucker.Flag
import TauCeti.Order.Chain.Basic
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Piecewise
import Mathlib.Order.Preorder.Chain

/-!
# The octahedral Tucker lemma

A signed set on `Fin n` is a sign vector `X : Fin n → SignType`. Signed sets are ordered by
specialization: `TauCeti.SignSpecializes A B` when `B` agrees with `A` wherever `A` is nonzero,
that is when the positive and negative parts of `A` are contained in those of `B`. This file
proves the octahedral form of Tucker's lemma: if every nonzero sign vector of length `n ≥ 1`
carries an integer label of absolute value below `n`, antipodally (`lab (-X) = -lab X`), then
some `A ≠ 0` and some `B` with `SignSpecializes A B` carry opposite labels. It is the
combinatorial input of Ziegler's proof of Dol'nikov's theorem and of Matoušek's proof of
Kneser's conjecture on the chromatic number of Kneser graphs.

The proof applies `TauCeti.flag_tucker` to the barycentric subdivision of the boundary of the
cross-polytope: its vertices are the nonzero sign vectors, its simplices the chains for
specialization, and the antipodal map is negation. For `d < n` the `d`-th hemisphere of the
flag consists of the chains of nonzero sign vectors `X` with `X j = 0` for `j > d` and
`X d ≥ 0`. The hypotheses of the flag lemma are checked by counting: a chain of nonzero sign
vectors supported in `k` coordinates has at most `k` elements, and a chain of `k` elements in
the `k`-th hemisphere extends to a chain of `k + 1` elements there in exactly two ways, or in
one way when it or its antipode lies in the `(k - 1)`-th hemisphere.

## Main results

* `TauCeti.octahedral_tucker`: the octahedral Tucker lemma.

## References

* G. M. Ziegler, *Generalized Kneser coloring theorems with combinatorial proofs*, Invent. Math.
  147 (2002), 671–691, arXiv:math/0103146: Lemma 4.1 (p. 5).
* J. Matoušek, *A combinatorial proof of Kneser's conjecture*, Combinatorica 24 (2004),
  163–170: §2.
* T. Prescott and F. E. Su, *A constructive proof of Ky Fan's generalization of Tucker's lemma*,
  J. Combin. Theory Ser. A 111 (2005), 257–265, arXiv:math/0310444: the flag of hemispheres
  (p. 2) and Theorem 2 (p. 6).
-/

public section

open Finset

namespace TauCeti

variable {n : ℕ}

private lemma neg_ne_zero_of_ne_zero {X : Fin n → SignType} (hX : X ≠ 0) : -X ≠ 0 := fun h =>
  hX <| funext fun i => SignType.neg_eq_zero_iff.1 (congrFun h i)

/-- The sign vectors of the `d`-th hemisphere: nonzero, zero beyond `d`, nonnegative at `d`. -/
private def InHemi (d : ℕ) (X : Fin n → SignType) : Prop :=
  X ≠ 0 ∧ (∀ j : Fin n, d < j → X j = 0) ∧ ∀ j : Fin n, (j : ℕ) = d → 0 ≤ X j

private instance (d : ℕ) : DecidablePred (InHemi (n := n) d) := fun X =>
  inferInstanceAs
    (Decidable (X ≠ 0 ∧ (∀ j : Fin n, d < j → X j = 0) ∧ ∀ j : Fin n, (j : ℕ) = d → 0 ≤ X j))

/-- A nonzero specialization of a member of the `d`-th hemisphere lies in it. -/
private lemma InHemi.of_signSpecializes {d : ℕ} {X Z : Fin n → SignType} (hX : InHemi d X)
    (hZ : Z ≠ 0) (h : SignSpecializes Z X) : InHemi d Z := by
  refine ⟨hZ, fun j hj => by_contra fun hZj => ?_, fun j hj => ?_⟩
  · exact hZj (h.apply_eq hZj ▸ hX.2.1 j hj)
  · by_cases hZj : Z j = 0
    · exact hZj ▸ le_rfl
    · exact h.apply_eq hZj ▸ hX.2.2 j hj

private lemma InHemi.succ {d : ℕ} {X : Fin n → SignType} (hX : InHemi d X) :
    InHemi (d + 1) X ∧ InHemi (d + 1) (-X) := by
  have h0 (j : Fin n) (hj : d < j) : X j = 0 := hX.2.1 j hj
  refine ⟨⟨hX.1, fun j hj => h0 j (by omega), fun j hj => (h0 j (by omega)).symm ▸ le_rfl⟩,
    ⟨neg_ne_zero_of_ne_zero hX.1, fun j hj => ?_, fun j hj => ?_⟩⟩ <;>
    simp [h0 j (by omega)]

/-- A nonzero sign vector vanishing beyond `d` lies in the `d`-th hemisphere, or its negation
does. -/
private lemma inHemi_or_inHemi_neg {d : ℕ} (hd : d < n) {X : Fin n → SignType} (hX : X ≠ 0)
    (h : ∀ j : Fin n, d < j → X j = 0) : InHemi d X ∨ InHemi d (-X) := by
  by_cases hXd : 0 ≤ X ⟨d, hd⟩
  · refine .inl ⟨hX, h, fun j hj => ?_⟩
    rwa [show j = ⟨d, hd⟩ from Fin.ext hj]
  · refine .inr ⟨neg_ne_zero_of_ne_zero hX, fun j hj => by simp [h j hj], fun j hj => ?_⟩
    rw [show j = ⟨d, hd⟩ from Fin.ext hj, Pi.neg_apply]
    have key : ∀ x : SignType, ¬0 ≤ x → 0 ≤ -x := by decide
    exact key _ hXd

/-- Membership in `Iic ⟨k, hk⟩`, read on the values of `Fin n`. -/
private lemma mem_Iic_mk {k : ℕ} {hk : k < n} {j : Fin n} :
    j ∈ Iic (⟨k, hk⟩ : Fin n) ↔ (j : ℕ) ≤ k := by
  rw [mem_Iic, Fin.le_def]

/-- The members of the `d`-th hemisphere are supported in the coordinates `j ≤ d`. -/
private lemma InHemi.signSupport_subset {d : ℕ} (hd : d < n) {X : Fin n → SignType}
    (hX : InHemi d X) : signSupport X ⊆ Iic ⟨d, hd⟩ := fun j hj =>
  mem_Iic_mk.2 (not_lt.1 fun h => mem_signSupport.1 hj (hX.2.1 j h))

open Classical in
/-- The `d`-th hemisphere of the flag: the chains of sign vectors in `InHemi d`. -/
private noncomputable def hemi (n d : ℕ) : Finset (Finset (Fin n → SignType)) :=
  {s ∈ univ.powerset | IsChain SignSpecializes (s : Set (Fin n → SignType)) ∧ ∀ X ∈ s, InHemi d X}

private lemma mem_hemi {d : ℕ} {s : Finset (Fin n → SignType)} :
    s ∈ hemi n d ↔ IsChain SignSpecializes (s : Set (Fin n → SignType)) ∧ ∀ X ∈ s, InHemi d X := by
  simp [hemi]

private lemma isChain_image_neg {s : Finset (Fin n → SignType)}
    (hs : IsChain SignSpecializes (s : Set (Fin n → SignType))) :
    IsChain SignSpecializes (s.image (-·) : Set (Fin n → SignType)) := by
  rw [coe_image]
  exact hs.image_of_map_rel _ _ _ fun _ _ h => h.neg

private lemma erase_mem_hemi {d : ℕ} {s : Finset (Fin n → SignType)} (hs : s ∈ hemi n d)
    (X : Fin n → SignType) : s.erase X ∈ hemi n d := by
  rw [mem_hemi] at hs ⊢
  exact ⟨hs.1.mono (coe_subset.2 (erase_subset X s)), fun Y hY => hs.2 Y (mem_of_mem_erase hY)⟩

private lemma mem_hemi_succ {d : ℕ} {s : Finset (Fin n → SignType)} (hs : s ∈ hemi n d) :
    s ∈ hemi n (d + 1) ∧ s.image (-·) ∈ hemi n (d + 1) := by
  simp only [mem_hemi] at hs ⊢
  refine ⟨⟨hs.1, fun X hX => (hs.2 X hX).succ.1⟩, isChain_image_neg hs.1, ?_⟩
  simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  exact fun X hX => (hs.2 X hX).succ.2

/-- No `d`-simplex of the `d`-th hemisphere has its antipode in the `d`-th hemisphere. -/
private lemma image_neg_notMem_hemi {d : ℕ} (hd : d < n) {s : Finset (Fin n → SignType)}
    (hs : s ∈ hemi n d) (hcard : #s = d + 1) : s.image (-·) ∉ hemi n d := fun hs' => by
  rw [mem_hemi] at hs hs'
  have hT : ∀ X ∈ s, X ≠ 0 ∧ signSupport X ⊆ Iio ⟨d, hd⟩ := fun X hX => by
    refine ⟨(hs.2 X hX).1, fun j hj => ?_⟩
    have h1 := (hs.2 X hX).2
    have h2 := (hs'.2 (-X) (mem_image_of_mem _ hX)).2
    rw [mem_Iio, Fin.lt_def]
    rcases lt_trichotomy (j : ℕ) d with h | h | h
    · exact h
    · have key : ∀ x : SignType, 0 ≤ -x → 0 ≤ x → x = 0 := by decide
      exact absurd (key _ (h2.2 j h) (h1.2 j h)) (mem_signSupport.1 hj)
    · exact absurd (h1.1 j h) (mem_signSupport.1 hj)
  have := card_le_card_of_isChain_of_signSupport_subset hs.1 hT
  simp only [Fin.card_Iio] at this
  omega

/-- The `0`-th hemisphere has exactly one vertex, the first unit vector. -/
private lemma card_hemi_zero (hn : 0 < n) : #{s ∈ hemi n 0 | #s = 1} = 1 := by
  set e : Fin n → SignType := Pi.single ⟨0, hn⟩ 1
  have he : InHemi 0 e := by
    refine ⟨fun h => by simpa [e] using congrFun h ⟨0, hn⟩, fun j hj => ?_, fun j hj => ?_⟩
    · exact Pi.single_eq_of_ne (by rintro rfl; simp at hj) _
    · rw [show j = ⟨0, hn⟩ from Fin.ext hj]
      simp [e]
  refine card_eq_one.2 ⟨{e}, ext fun s => ?_⟩
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨hs, hcard⟩
    obtain ⟨X, rfl⟩ := card_eq_one.1 hcard
    have hX := (mem_hemi.1 hs).2 X (mem_singleton_self X)
    refine congrArg _ (funext fun j => ?_)
    by_cases hj : (j : ℕ) = 0
    · obtain rfl : j = ⟨0, hn⟩ := Fin.ext hj
      have h1 : X ⟨0, hn⟩ ≠ 0 := fun h0 => hX.1 <| funext fun i => by
        by_cases hi : (i : ℕ) = 0
        · rwa [show i = ⟨0, hn⟩ from Fin.ext hi]
        · exact hX.2.1 i (by omega)
      simp only [e, Pi.single_eq_same]
      exact (SignType.nonneg_iff.1 (hX.2.2 ⟨0, hn⟩ rfl)).resolve_left h1
    · have hj' : j ≠ ⟨0, hn⟩ := fun h => hj (by rw [h])
      rw [hX.2.1 j (by omega)]
      simp [e, hj']
  · rintro rfl
    exact ⟨mem_hemi.2 ⟨by simp, by simpa using he⟩, by simp⟩

private lemma isChain_insert {s : Finset (Fin n → SignType)}
    (hs : IsChain SignSpecializes (s : Set (Fin n → SignType)))
    {Z : Fin n → SignType} (hZ : ∀ X ∈ s, SignSpecializes X Z ∨ SignSpecializes Z X) :
    IsChain SignSpecializes ((insert Z s : Finset _) : Set (Fin n → SignType)) := by
  rw [coe_insert]
  exact hs.insert fun X hX _ => (hZ X hX).symm

/-- The chains of the `e`-th hemisphere with one element more than a member `ρ` and containing it
correspond to the sign vectors that can be added to `ρ`. -/
private lemma card_hemi_supset {e : ℕ} {ρ : Finset (Fin n → SignType)} (hρ : ρ ∈ hemi n e) :
    #{τ ∈ hemi n e | #τ = #ρ + 1 ∧ ρ ⊆ τ} =
      #{Z | Z ∉ ρ ∧ InHemi e Z ∧ ∀ X ∈ ρ, SignSpecializes X Z ∨ SignSpecializes Z X} := by
  rw [mem_hemi] at hρ
  set V : Finset (Fin n → SignType) :=
    {Z | Z ∉ ρ ∧ InHemi e Z ∧ ∀ X ∈ ρ, SignSpecializes X Z ∨ SignSpecializes Z X}
  rw [← card_image_of_injOn (s := V) (f := (insert · ρ)) fun Z hZ Z' _ h =>
    (insert_inj (mem_filter.1 hZ).2.1).1 h]
  congr 1
  ext τ
  simp only [V, mem_filter, mem_image, mem_univ, true_and, mem_hemi]
  constructor
  · rintro ⟨hτ, hcard, hsub⟩
    obtain ⟨Z, hZ, rfl⟩ := exists_eq_insert_iff.2 ⟨hsub, hcard.symm⟩
    exact ⟨Z, ⟨hZ, hτ.2 Z (mem_insert_self Z ρ), fun X hX =>
      hτ.1.total (mem_insert_of_mem hX) (mem_insert_self Z ρ)⟩, rfl⟩
  · rintro ⟨Z, ⟨hZρ, hZ, hcomp⟩, rfl⟩
    refine ⟨⟨isChain_insert hρ.1 hcomp, fun X hX => ?_⟩, card_insert_of_notMem hZρ,
      subset_insert Z ρ⟩
    rcases mem_insert.1 hX with rfl | hX
    exacts [hZ, hρ.2 X hX]

/-- If the largest element `Y` of a chain `ρ` of `d + 1` elements of the `(d + 1)`-th hemisphere
is supported in all the coordinates `j ≤ d + 1`, then exactly two sign vectors can be added to
`ρ`: restrictions of `Y` to sets of coordinates. -/
private lemma card_extensions_of_signSupport_eq {d : ℕ} (hd : d + 1 < n)
    {ρ : Finset (Fin n → SignType)} (hρ : ρ ∈ hemi n (d + 1)) (hcard : #ρ = d + 1)
    {Y : Fin n → SignType} (hY : Y ∈ ρ) (htop : ∀ X ∈ ρ, SignSpecializes X Y)
    (hsupp : signSupport Y = Iic ⟨d + 1, hd⟩) :
    #{Z | Z ∉ ρ ∧ InHemi (d + 1) Z ∧ ∀ X ∈ ρ, SignSpecializes X Z ∨ SignSpecializes Z X} = 2 := by
  rw [mem_hemi] at hρ
  set U : Finset (Fin n) := Iic ⟨d + 1, hd⟩
  set 𝒮 := ρ.image signSupport
  have hvalid : ({Z | Z ∉ ρ ∧ InHemi (d + 1) Z ∧
      ∀ X ∈ ρ, SignSpecializes X Z ∨ SignSpecializes Z X} : Finset (Fin n → SignType)) =
      {T ∈ U.powerset | T.Nonempty ∧ T ∉ 𝒮 ∧ ∀ S ∈ 𝒮, S ⊆ T ∨ T ⊆ S}.image (·.piecewise Y 0) := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_powerset, 𝒮,
      forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    constructor
    · rintro ⟨hZρ, hZ, hcomp⟩
      have hZY : SignSpecializes Z Y := (hcomp Y hY).elim (fun h => absurd
        ((h.eq_of_signSupport_subset (hsupp ▸ hZ.signSupport_subset hd)) ▸ hY) hZρ) id
      refine ⟨signSupport Z, ⟨hsupp ▸ hZY.signSupport_subset, signSupport_nonempty.2 hZ.1,
        fun ⟨X, hX, hXZ⟩ => hZρ ?_, fun X hX => (hcomp X hX).imp
          SignSpecializes.signSupport_subset SignSpecializes.signSupport_subset⟩,
        hZY.eq_piecewise.symm⟩
      have hZX : Z = X := by rw [hZY.eq_piecewise, ← hXZ, ← (htop X hX).eq_piecewise]
      exact hZX ▸ hX
    · rintro ⟨T, ⟨hTU, hTne, hT𝒮, hTc⟩, rfl⟩
      have hTs : signSupport (T.piecewise Y 0) = T := signSupport_piecewise (hsupp ▸ hTU)
      refine ⟨fun h => hT𝒮 ⟨_, h, hTs⟩, (hρ.2 Y hY).of_signSpecializes
        (signSupport_nonempty.1 (by rwa [hTs])) (signSpecializes_piecewise Y T), fun X hX => ?_⟩
      rw [signSpecializes_iff_signSupport_subset (htop X hX) (signSpecializes_piecewise Y T),
        signSpecializes_iff_signSupport_subset (signSpecializes_piecewise Y T) (htop X hX), hTs]
      exact hTc X hX
  rw [hvalid]
  refine (card_image_of_injOn fun T hT T' hT' h => ?_).trans ?_
  · have hTU := mem_powerset.1 (mem_filter.1 hT).1
    have hTU' := mem_powerset.1 (mem_filter.1 hT').1
    rw [← signSupport_piecewise (hsupp ▸ hTU : T ⊆ signSupport Y), h,
      signSupport_piecewise (hsupp ▸ hTU')]
  · have hU : #U = d + 1 + 1 := by simp [U]
    have h𝒮 : #𝒮 = d + 1 := by
      rw [card_image_of_injOn (injOn_signSupport_of_isChain hρ.1), hcard]
    have hU𝒮 : U ∈ 𝒮 := by
      rw [← hsupp]
      exact mem_image_of_mem signSupport hY
    have hsub : ∀ S ∈ 𝒮, S.Nonempty ∧ S ⊆ U := fun S hS => by
      obtain ⟨X, hX, rfl⟩ := mem_image.1 hS
      exact ⟨signSupport_nonempty.2 (hρ.2 X hX).1, (hρ.2 X hX).signSupport_subset hd⟩
    have hchain : IsChain (· ⊆ ·) (𝒮 : Set (Finset (Fin n))) := by
      rw [coe_image]
      exact isChain_image_signSupport hρ.1
    -- the decidability instances of the two filters differ, hence `convert`
    convert card_filter_comparable_eq_two_of_isChain hchain hU h𝒮 hU𝒮 hsub

/-- If the largest element `Y` of a chain `ρ` of nonzero sign vectors is supported in at most
`#ρ` coordinates, then `Y` specializes every nonzero sign vector outside `ρ` comparable with all
of `ρ`: otherwise adding it to `ρ` would give a chain of `#ρ + 1` nonzero sign vectors supported
in `signSupport Y`. -/
private lemma signSpecializes_of_card_signSupport_le {ρ : Finset (Fin n → SignType)}
    (hρ : IsChain SignSpecializes (ρ : Set (Fin n → SignType))) (hρ0 : ∀ X ∈ ρ, X ≠ 0)
    {Y : Fin n → SignType} (hY : Y ∈ ρ) (htop : ∀ X ∈ ρ, SignSpecializes X Y)
    (hcard : #(signSupport Y) ≤ #ρ) {Z : Fin n → SignType} (hZρ : Z ∉ ρ) (hZ : Z ≠ 0)
    (hcomp : ∀ X ∈ ρ, SignSpecializes X Z ∨ SignSpecializes Z X) : SignSpecializes Y Z :=
  (hcomp Y hY).elim id fun h => absurd
    (card_le_card_of_isChain_of_signSupport_subset (isChain_insert hρ hcomp) (T := signSupport Y)
      fun X hX => by
        rcases mem_insert.1 hX with rfl | hX
        exacts [⟨hZ, h.signSupport_subset⟩, ⟨hρ0 X hX, (htop X hX).signSupport_subset⟩])
    (by rw [card_insert_of_notMem hZρ]; omega)

/-- If the largest element `Y` of a chain `ρ` of `d + 1` elements of the `(d + 1)`-th hemisphere
misses exactly the coordinate `i` among the coordinates `j ≤ d + 1`, then the sign vectors that
can be added to `ρ` are the extensions of `Y` by a nonzero sign at `i`, positive if `i = d + 1`. -/
private lemma card_extensions_of_signSupport_eq_erase {d : ℕ} (hd : d + 1 < n)
    {ρ : Finset (Fin n → SignType)} (hρ : ρ ∈ hemi n (d + 1)) (hcard : #ρ = d + 1)
    {Y : Fin n → SignType} (hY : Y ∈ ρ) (htop : ∀ X ∈ ρ, SignSpecializes X Y) {i : Fin n}
    (hi : i ∈ Iic ⟨d + 1, hd⟩) (hsupp : signSupport Y = (Iic ⟨d + 1, hd⟩).erase i) :
    #{Z | Z ∉ ρ ∧ InHemi (d + 1) Z ∧ ∀ X ∈ ρ, SignSpecializes X Z ∨ SignSpecializes Z X} =
      if (i : ℕ) = d + 1 then 1 else 2 := by
  rw [mem_hemi] at hρ
  have hYi : Y i = 0 := by_contra fun h => by simpa [hsupp] using mem_signSupport.2 h
  have hmemY (j : Fin n) : j ∈ signSupport Y ↔ (j : ℕ) ≤ d + 1 ∧ j ≠ i := by
    rw [hsupp, mem_erase, mem_Iic_mk, and_comm]
  have hvalid : ({Z | Z ∉ ρ ∧ InHemi (d + 1) Z ∧
      ∀ X ∈ ρ, SignSpecializes X Z ∨ SignSpecializes Z X} : Finset (Fin n → SignType)) =
      ({s | s ≠ 0 ∧ ((i : ℕ) = d + 1 → s = 1)} : Finset SignType).image (Function.update Y i) := by
    ext Z
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · rintro ⟨hZρ, hZ, hcomp⟩
      have hYZ : SignSpecializes Y Z := signSpecializes_of_card_signSupport_le hρ.1
        (fun X hX => (hρ.2 X hX).1) hY htop
        (by rw [hsupp, card_erase_of_mem hi]; simp [hcard]) hZρ hZ.1 hcomp
      have hZi : Z i ≠ 0 := fun hZi => hZρ <| (hYZ.eq_of_signSupport_subset fun j hj => (hmemY j).2
        ⟨mem_Iic_mk.1 (hZ.signSupport_subset hd hj), fun h => mem_signSupport.1 hj (h ▸ hZi)⟩) ▸ hY
      refine ⟨Z i, ⟨hZi, fun h => ?_⟩, funext fun j => ?_⟩
      · exact (SignType.nonneg_iff.1 (hZ.2.2 i h)).resolve_left hZi
      · by_cases hj : j = i
        · subst hj
          simp
        rw [Function.update_of_ne hj]
        by_cases hYj : Y j = 0
        · rw [hYj, hZ.2.1 j (by_contra fun h =>
            (mem_signSupport.1 ((hmemY j).2 ⟨by omega, hj⟩)) hYj)]
        · exact (hYZ.apply_eq hYj).symm
    · rintro ⟨s, ⟨hs0, hs1⟩, rfl⟩
      have hYZ : SignSpecializes Y (Function.update Y i s) := signSpecializes_iff.2 fun j =>
        or_iff_not_imp_left.2 fun hj =>
          (Function.update_of_ne (fun h => hj (by rw [h]; exact hYi)) _ _).symm
      refine ⟨fun h => hs0 ?_, ⟨fun h => hs0 (by simpa using congrFun h i), fun j hj => ?_,
        fun j hj => ?_⟩, fun X hX => .inl ((htop X hX).trans hYZ)⟩
      · have := (htop _ h).apply_eq (j := i) (by rwa [Function.update_self])
        rw [Function.update_self, hYi] at this
        exact this.symm
      · rw [Function.update_of_ne fun h => absurd (mem_Iic_mk.1 (h ▸ hi)) (by omega)]
        exact (hρ.2 Y hY).2.1 j hj
      · by_cases hji : j = i
        · subst hji
          simp [hs1 hj]
        · rw [Function.update_of_ne hji]
          exact (hρ.2 Y hY).2.2 j hj
  rw [hvalid, card_image_of_injective _ (Function.update_injective Y i)]
  split_ifs with h
  · simp only [h, forall_const]
    decide
  · simp only [h, false_imp_iff, and_true]
    decide

/-- If a chain or its antipode lies in the `d`-th hemisphere, its members vanish at `d + 1`. -/
private lemma apply_eq_zero_of_mem_hemi_or_image_neg {d : ℕ} (hd : d + 1 < n)
    {ρ : Finset (Fin n → SignType)} (h : ρ ∈ hemi n d ∨ ρ.image (-·) ∈ hemi n d)
    {Y : Fin n → SignType} (hY : Y ∈ ρ) : Y ⟨d + 1, hd⟩ = 0 := by
  rcases h with h | h
  · exact (mem_hemi.1 h).2 Y hY |>.2.1 _ (by simp)
  · simpa using ((mem_hemi.1 h).2 (-Y) (mem_image_of_mem _ hY)).2.1 ⟨d + 1, hd⟩ (by simp)

/-- In the situation of `card_extensions_of_signSupport_eq_erase`, `ρ` lies in the `d`-th
hemisphere or its antipode does exactly when `i = d + 1`. -/
private lemma mem_hemi_or_image_neg_mem_hemi_iff {d : ℕ} (hd : d + 1 < n)
    {ρ : Finset (Fin n → SignType)} (hρ : ρ ∈ hemi n (d + 1)) {Y : Fin n → SignType}
    (hY : Y ∈ ρ) (htop : ∀ X ∈ ρ, SignSpecializes X Y) {i : Fin n}
    (hsupp : signSupport Y = (Iic ⟨d + 1, hd⟩).erase i) :
    (ρ ∈ hemi n d ∨ ρ.image (-·) ∈ hemi n d) ↔ (i : ℕ) = d + 1 := by
  rw [mem_hemi] at hρ
  have hmemY (j : Fin n) : j ∈ signSupport Y ↔ (j : ℕ) ≤ d + 1 ∧ j ≠ i := by
    rw [hsupp, mem_erase, mem_Iic_mk, and_comm]
  constructor
  · -- the coordinate `d + 1` vanishes on `Y`, so it is the coordinate `i` missed by `Y`
    intro h
    have hY0 := apply_eq_zero_of_mem_hemi_or_image_neg hd h hY
    by_contra hne
    exact mem_signSupport.1 ((hmemY _).2 ⟨le_rfl, fun h => hne (by rw [← h])⟩) hY0
  · intro h
    have hY0 (j : Fin n) (hj : d < j) : Y j = 0 :=
      by_contra fun hYj => (hmemY j).1 (mem_signSupport.2 hYj) |>.2 (Fin.ext (by
        have := ((hmemY j).1 (mem_signSupport.2 hYj)).1
        omega))
    rcases inHemi_or_inHemi_neg (by omega) (hρ.2 Y hY).1 hY0 with hYd | hYd
    · exact .inl (mem_hemi.2 ⟨hρ.1, fun X hX => hYd.of_signSpecializes (hρ.2 X hX).1 (htop X hX)⟩)
    · refine .inr (mem_hemi.2 ⟨isChain_image_neg hρ.1, ?_⟩)
      simp only [mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact fun X hX =>
        hYd.of_signSpecializes (neg_ne_zero_of_ne_zero (hρ.2 X hX).1) (htop X hX).neg

/-- The incidence count of the flag: a chain of `d + 1` elements of the `(d + 1)`-th hemisphere
lies in one chain of `d + 2` elements there when it or its antipode lies in the `d`-th
hemisphere, and in two otherwise. -/
private lemma card_hemi_supset_eq {d : ℕ} (hd : d + 1 < n) {ρ : Finset (Fin n → SignType)}
    (hρ : ρ ∈ hemi n (d + 1)) (hcard : #ρ = d + 1) :
    #{τ ∈ hemi n (d + 1) | #τ = d + 2 ∧ ρ ⊆ τ} =
      if ρ ∈ hemi n d ∨ ρ.image (-·) ∈ hemi n d then 1 else 2 := by
  rw [show d + 2 = #ρ + 1 by omega, card_hemi_supset hρ]
  have hρ' := mem_hemi.1 hρ
  obtain ⟨Y, hY, htop⟩ := exists_forall_of_isChain hρ'.1 (card_pos.1 (by omega))
  have hYU : signSupport Y ⊆ Iic ⟨d + 1, hd⟩ := (hρ'.2 Y hY).signSupport_subset hd
  by_cases hsupp : signSupport Y = Iic ⟨d + 1, hd⟩
  · -- `Y` is nonzero at `d + 1`, so neither `ρ` nor its antipode lies in the `d`-th hemisphere
    have hYd : Y ⟨d + 1, hd⟩ ≠ 0 := mem_signSupport.1 (hsupp ▸ mem_Iic.2 le_rfl)
    have hn : ¬(ρ ∈ hemi n d ∨ ρ.image (-·) ∈ hemi n d) := fun h =>
      hYd (apply_eq_zero_of_mem_hemi_or_image_neg hd h hY)
    rw [card_extensions_of_signSupport_eq hd hρ hcard hY htop hsupp]
    simp only [hn, ↓reduceIte]
  · -- `Y` is supported in `d + 1` of the `d + 2` coordinates `j ≤ d + 1`; let `i` be the other
    have hle : #ρ ≤ #(signSupport Y) :=
      card_le_card_of_isChain_of_signSupport_subset hρ'.1 fun X hX =>
        ⟨(hρ'.2 X hX).1, (htop X hX).signSupport_subset⟩
    have hlt := card_lt_card (ssubset_of_subset_of_ne hYU hsupp)
    have h1 : #(Iic (⟨d + 1, hd⟩ : Fin n) \ signSupport Y) = 1 := by
      rw [card_sdiff_of_subset hYU]
      simp only [Fin.card_Iic] at hlt ⊢
      omega
    obtain ⟨i, hi⟩ := card_eq_one.1 h1
    have hiU : i ∈ Iic ⟨d + 1, hd⟩ := (mem_sdiff.1 (hi ▸ mem_singleton_self i)).1
    have hYi : signSupport Y = (Iic ⟨d + 1, hd⟩).erase i := by
      ext j
      rw [mem_erase]
      refine ⟨fun hj => ⟨fun h => (mem_sdiff.1 (hi ▸ mem_singleton.2 h)).2 hj, hYU hj⟩,
        fun ⟨hji, hj⟩ => by_contra fun h => hji (mem_singleton.1 (hi ▸ mem_sdiff.2 ⟨hj, h⟩))⟩
    rw [card_extensions_of_signSupport_eq_erase hd hρ hcard hY htop hiU hYi]
    simp only [mem_hemi_or_image_neg_mem_hemi_iff hd hρ hY htop hYi]

/-- **The octahedral Tucker lemma.** Let `n ≥ 1` and let `lab` label every nonzero sign vector
`X : Fin n → SignType` by an integer of absolute value below `n`, antipodally:
`lab (-X) = -lab X`. Then there are sign vectors `A ≠ 0` and `B`, with `A` a specialization of
`B` (`B` agrees with `A` wherever `A` is nonzero), whose labels are opposite. When all labels are
nonzero, `A ≠ B`. -/
theorem octahedral_tucker {n : ℕ} (hn : 0 < n) (lab : (Fin n → SignType) → ℤ)
    (hlab : ∀ X, X ≠ 0 → |lab X| < n) (hanti : ∀ X, X ≠ 0 → lab (-X) = -lab X) :
    ∃ A B : Fin n → SignType, A ≠ 0 ∧ SignSpecializes A B ∧ lab A = -lab B := by
  -- a nonzero sign vector with label `0` is opposite to itself
  by_cases h0 : ∃ X, X ≠ 0 ∧ lab X = 0
  · obtain ⟨X, hX, h⟩ := h0
    exact ⟨X, X, hX, .refl, by omega⟩
  push Not at h0
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.2 hn
  obtain ⟨s, hs, u, hu, w, hw, -, huw⟩ := flag_tucker (ι := (-·)) neg_involutive (n := m)
    (H := hemi (m + 1)) (lab := lab) (fun d _ s hs X _ => erase_mem_hemi hs X)
    (fun d _ s hs => mem_hemi_succ hs) (fun d hd s hs hcard => image_neg_notMem_hemi
      (by omega) hs hcard) (fun d hd ρ hρ hcard => card_hemi_supset_eq (by omega) hρ hcard)
    (card_hemi_zero hn) (fun s hs X hX => ⟨h0 X ((mem_hemi.1 hs).2 X hX).1, by
      have := hlab X ((mem_hemi.1 hs).2 X hX).1
      push_cast at this
      omega⟩) fun d _ s hs X hX => hanti X ((mem_hemi.1 hs).2 X hX).1
  have hs' := mem_hemi.1 hs
  rcases hs'.1.total hu hw with h | h
  · exact ⟨u, w, (hs'.2 u hu).1, h, huw⟩
  · exact ⟨w, u, (hs'.2 w hw).1, h, by omega⟩

end TauCeti

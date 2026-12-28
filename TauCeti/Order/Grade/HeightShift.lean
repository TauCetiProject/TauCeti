/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Order.Hom.Basic
public import TauCeti.Order.Grade.ChainCondition

import TauCeti.Order.KrullDimension

/-!
# Shifting monotone maps by the height

Let `P` be a finite poset. Adding the height to a monotone map `f : P → ℕ` gives a strictly monotone
map `f + height`, and every strictly monotone map is at least the height. If `P` has length `ℓ` and
`f` takes values below `i`, then `f + height` takes values below `ℓ + i`. These two shifts are
injective, and they are surjective exactly under chain conditions on `P`:

* the shift on maps to `ℕ` is onto exactly when `P` satisfies the δ-chain condition;
* the shift on maps to `Fin 1` is onto exactly when `P` satisfies the λ-chain condition, that is,
  the height is then the only strictly monotone map from `P` to a chain of `ℓ + 1` elements;
* the shifts on maps to `Fin 1` and to `Fin 2` are both onto exactly when `P` is uniformly graded,
  and then the shift on maps to `Fin i` is onto for every `i`.

Comparing the numbers of the maps on both sides turns the chain conditions into identities for the
generating function and for the order polynomial of the poset.

## Main definitions

* `TauCeti.addHeight`: the map `f ↦ f + height` from the monotone to the strictly monotone maps
  `P → ℕ`.
* `TauCeti.addHeightFin`: the same map from the monotone maps `P → Fin i` to the strictly monotone
  maps `P → Fin (ℓ + i)`, for a poset of length `ℓ`.

## Main results

* `TauCeti.addHeight_injective`, `TauCeti.addHeightFin_injective`.
* `TauCeti.surjective_addHeight_iff`: the criterion for the δ-chain condition.
* `TauCeti.surjective_addHeightFin_one_iff`: the criterion for the λ-chain condition.
* `TauCeti.IsUniformlyGraded.surjective_addHeightFin`,
  `TauCeti.isUniformlyGraded_iff_surjective_addHeightFin`: the criterion for uniformly graded
  posets.

## References

* R. P. Stanley, *Enumerative Combinatorics*, Volume 1, second edition, §3.15.4, Lemmas 3.15.15
  and 3.15.17. Stanley's P-partitions are order-reversing, so his shift uses the longest chain
  upwards from an element where this file uses its height.
-/

public section

namespace TauCeti

open _root_.Order Function

variable {P : Type*}

section Preorder

variable [Preorder P] [Finite P]

/-- The heights of a finite order are natural numbers. -/
@[simp]
theorem coe_toNat_height (t : P) : ((height t).toNat : ℕ∞) = height t := by
  have := Fintype.ofFinite P
  exact ENat.natCast_toNat (height_lt_card t).ne_top

/-- The natural-number valued height of a finite order is strictly monotone. -/
theorem strictMono_toNat_height : StrictMono fun t : P => (height t).toNat := fun s t hst => by
  have := Fintype.ofFinite P
  rw [← ENat.natCast_lt_natCast, coe_toNat_height, coe_toNat_height]
  exact height_strictMono hst (height_lt_card s).lt_top

omit [Finite P] in
/-- A strictly monotone map to `ℕ` is at least the height. -/
theorem _root_.StrictMono.toNat_height_le {g : P → ℕ} (hg : StrictMono g) (t : P) :
    (height t).toNat ≤ g t :=
  ENat.toNat_le_of_le_natCast <|
    (height_le_height_apply_of_strictMono g hg t).trans_eq (height_nat _)

/-- **Shifting by the height**: adding the height turns a monotone map from a finite order to `ℕ`
into a strictly monotone one. -/
noncomputable def addHeight (f : P →o ℕ) : {g : P → ℕ // StrictMono g} :=
  ⟨fun t => f t + (height t).toNat, f.monotone.add_strictMono strictMono_toNat_height⟩

@[simp]
theorem val_addHeight_apply (f : P →o ℕ) (t : P) :
    (addHeight f).val t = f t + (height t).toNat :=
  (rfl)

/-- Shifting by the height is injective. -/
theorem addHeight_injective : Injective (addHeight (P := P)) := fun f f' h => by
  ext t
  simpa using congrFun (congrArg Subtype.val h) t

variable {ℓ : ℕ}

omit [Finite P] in
/-- In an order of length `ℓ` all heights are at most `ℓ`. -/
private theorem toNat_height_le (hℓ : krullDim P = ℓ) (t : P) : (height t).toNat ≤ ℓ := by
  have h := height_le_krullDim t
  rw [hℓ, ← WithBot.coe_natCast, WithBot.coe_le_coe] at h
  exact ENat.toNat_le_of_le_natCast h

/-- **Shifting by the height, for bounded maps**: in a finite order of length `ℓ`, adding the height
turns a monotone map to a chain of `i` elements into a strictly monotone map to a chain of `ℓ + i`
elements. -/
noncomputable def addHeightFin (hℓ : krullDim P = ℓ) (i : ℕ) (f : P →o Fin i) :
    {g : P → Fin (ℓ + i) // StrictMono g} :=
  ⟨fun t => ⟨f t + (height t).toNat, by have := toNat_height_le hℓ t; omega⟩, fun s t hst =>
    add_lt_add_of_le_of_lt (Fin.le_def.mp (f.monotone hst.le)) (strictMono_toNat_height hst)⟩

@[simp]
theorem coe_val_addHeightFin_apply (hℓ : krullDim P = ℓ) {i : ℕ} (f : P →o Fin i) (t : P) :
    ((addHeightFin hℓ i f).val t : ℕ) = f t + (height t).toNat :=
  (rfl)

/-- Shifting bounded maps by the height is injective. -/
theorem addHeightFin_injective (hℓ : krullDim P = ℓ) (i : ℕ) :
    Injective (addHeightFin hℓ i) := fun f f' h => by
  ext t
  simpa using congrArg (fun g => (g.val t : ℕ)) h

/-- A strictly monotone map to a chain of `N` elements leaves room above `g t` for the coheight of
`t`. -/
private theorem coe_add_toNat_coheight_lt {N : ℕ} {g : P → Fin N} (hg : StrictMono g) (t : P) :
    (g t : ℕ) + (coheight t).toNat < N := by
  obtain ⟨q, rfl, hq⟩ := exists_series_of_coheight_eq_coe t
    (coe_toNat_height (OrderDual.toDual t)).symm
  have hg' : StrictMono fun u => (g u : ℕ) := fun _ _ h => Fin.lt_def.mp (hg h)
  have h := LTSeries.head_add_length_le_nat (q.map _ hg')
  rw [LTSeries.head_map, LTSeries.last_map, LTSeries.map_length, hq] at h
  exact h.trans_lt (g q.last).isLt

/-- The λ-chain condition in an order of length `ℓ`, in natural numbers. -/
private theorem lambdaChainCondition_iff_toNat (hℓ : krullDim P = ℓ) :
    LambdaChainCondition P ↔ ∀ t : P, (height t).toNat + (coheight t).toNat = ℓ := by
  rw [lambdaChainCondition_iff_height_add_coheight]
  refine forall_congr' fun t => ?_
  have h₁ := coe_toNat_height t
  have h₂ : ((coheight t).toNat : ℕ∞) = coheight t := coe_toNat_height (OrderDual.toDual t)
  rw [hℓ, ← h₁, ← h₂]
  norm_cast

/-- **The λ-chain condition and maps to the shortest possible chain**: in a finite order of length
`ℓ`, every element lies on a chain of `ℓ + 1` elements exactly when the height is the only strictly
monotone map to a chain of `ℓ + 1` elements. -/
theorem surjective_addHeightFin_one_iff (hℓ : krullDim P = ℓ) :
    Surjective (addHeightFin hℓ 1) ↔ LambdaChainCondition P := by
  rw [lambdaChainCondition_iff_toNat hℓ]
  constructor
  · intro h t
    have hle (u : P) : (coheight u).toNat ≤ ℓ :=
      toNat_height_le (krullDim_orderDual.trans hℓ) (OrderDual.toDual u)
    -- the map `ℓ - coheight` is strictly monotone, so it is the height
    obtain ⟨f, hf⟩ := h ⟨fun u => ⟨ℓ - (coheight u).toNat, by omega⟩, fun u v huv => by
      have : (coheight v).toNat < (coheight u).toNat :=
        strictMono_toNat_height (OrderDual.toDual_lt_toDual.mpr huv)
      have := hle u
      simp only [Fin.mk_lt_mk]
      omega⟩
    have := congrArg (fun g => (g.val t : ℕ)) hf
    have := hle t
    simp only [coe_val_addHeightFin_apply] at *
    omega
  · intro h g
    refine ⟨⟨fun _ => 0, monotone_const⟩, Subtype.ext <| funext fun t => Fin.ext ?_⟩
    have h₁ : (height t).toNat ≤ g.val t :=
      StrictMono.toNat_height_le (g := fun u => (g.val u : ℕ)) (fun _ _ h => g.prop h) t
    have h₂ := coe_add_toNat_coheight_lt g.prop t
    have h₃ := h t
    rw [coe_val_addHeightFin_apply]
    simp only [OrderHom.coe_mk, Fin.val_zero]
    omega

end Preorder

section PartialOrder

variable [PartialOrder P] [Finite P]

/-- The δ-chain condition in terms of heights, in natural numbers. -/
private theorem deltaChainCondition_iff_toNat :
    DeltaChainCondition P ↔ ∀ ⦃s t : P⦄, s ⋖ t → (height t).toNat = (height s).toNat + 1 := by
  rw [deltaChainCondition_iff_height_eq_add_one]
  refine forall₂_congr fun s t => forall_congr' fun _ => ?_
  rw [← coe_toNat_height t, ← coe_toNat_height s]
  norm_cast

/-- If the height rises by more than one along a covering pair `s ⋖ t`, then some strictly monotone
map exceeds the height by at most one, exceeds it at `s` and agrees with it at `t`. -/
private theorem exists_strictMono_of_height_ne {s t : P} (hst : s ⋖ t)
    (hne : (height t).toNat ≠ (height s).toNat + 1) :
    ∃ g : P → ℕ, StrictMono g ∧ (∀ u, g u ≤ (height u).toNat + 1) ∧
      g s = (height s).toNat + 1 ∧ g t = (height t).toNat := by
  classical
  -- raise by one the elements reached from `s` by steps `u < v` along which the height rises by one
  let R : P → P → Prop := fun u v => u < v ∧ (height v).toNat = (height u).toNat + 1
  have ht : ¬ Relation.ReflTransGen R s t := fun h => by
    rcases h.cases_head with rfl | ⟨c, hsc, hct⟩
    · exact hst.lt.false
    · have hct' : c ≤ t :=
        Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ h => h.1.le) c t hct
      obtain rfl := hct'.eq_of_not_lt (hst.2 hsc.1)
      exact hne hsc.2
  refine ⟨fun u => (height u).toNat + if Relation.ReflTransGen R s u then 1 else 0,
    fun u v huv => ?_, fun u => by dsimp only; split_ifs <;> omega,
    by simp [Relation.ReflTransGen.refl], by simp [ht]⟩
  have huv' : (height u).toNat < (height v).toNat := strictMono_toNat_height huv
  by_cases hu : Relation.ReflTransGen R s u
  · by_cases hv : (height v).toNat = (height u).toNat + 1
    · simp [hu, hu.tail ⟨huv, hv⟩, huv']
    · simp only [hu, ite_true]
      omega
  · simp only [hu, ite_false]
    omega

/-- Under the δ-chain condition, subtracting the height from a strictly monotone map to `ℕ` leaves a
monotone map. -/
private theorem DeltaChainCondition.monotone_sub_height (h : DeltaChainCondition P) {g : P → ℕ}
    (hg : StrictMono g) : Monotone fun t => g t - (height t).toNat := by
  classical
  have := Fintype.ofFinite P
  let := Fintype.toLocallyFiniteOrder (α := P)
  refine (monotone_iff_forall_covBy _).mpr fun s t hst => ?_
  have := deltaChainCondition_iff_toNat.mp h hst
  have := hg hst.lt
  omega

/-- **The δ-chain condition and maps to `ℕ`**: every strictly monotone map from a finite poset to
`ℕ` is the sum of the height and a monotone map exactly when all principal lower sets are uniformly
graded. -/
theorem surjective_addHeight_iff :
    Surjective (addHeight (P := P)) ↔ DeltaChainCondition P := by
  constructor
  · refine fun h => deltaChainCondition_iff_toNat.mpr fun s t hst => by_contra fun hne => ?_
    obtain ⟨g, hg, -, hgs, hgt⟩ := exists_strictMono_of_height_ne hst hne
    obtain ⟨f, hf⟩ := h ⟨g, hg⟩
    have hs := congrArg (fun g => g.val s) hf
    have ht := congrArg (fun g => g.val t) hf
    have := f.monotone hst.le
    simp only [val_addHeight_apply] at hs ht
    omega
  · refine fun h g => ⟨⟨fun t => g.val t - (height t).toNat, h.monotone_sub_height g.prop⟩, ?_⟩
    exact Subtype.ext <| funext fun t => Nat.sub_add_cancel (g.prop.toNat_height_le t)

variable {ℓ : ℕ}

/-- For a uniformly graded finite poset of length `ℓ`, every strictly monotone map to a chain of
`ℓ + i` elements is the sum of the height and a monotone map to a chain of `i` elements. -/
theorem IsUniformlyGraded.surjective_addHeightFin (h : IsUniformlyGraded P)
    (hℓ : krullDim P = ℓ) (i : ℕ) : Surjective (addHeightFin hℓ i) := by
  intro g
  obtain ⟨hδ, hlam⟩ := isUniformlyGraded_iff.mp h
  have hg : StrictMono fun t => (g.val t : ℕ) := fun _ _ h => g.prop h
  have hlt (t : P) : (g.val t : ℕ) - (height t).toNat < i := by
    have := coe_add_toNat_coheight_lt g.prop t
    have := (lambdaChainCondition_iff_toNat hℓ).mp hlam t
    have := hg.toNat_height_le t
    omega
  refine ⟨⟨fun t => ⟨_, hlt t⟩, fun s t hst => hδ.monotone_sub_height hg hst⟩, ?_⟩
  exact Subtype.ext <| funext fun t => Fin.ext <| Nat.sub_add_cancel (hg.toNat_height_le t)

/-- **Uniformly graded posets and shifts by the height**: a finite poset of length `ℓ` is uniformly
graded exactly when, for `i = 1` and for `i = 2`, every strictly monotone map to a chain of `ℓ + i`
elements is the sum of the height and a monotone map to a chain of `i` elements. -/
theorem isUniformlyGraded_iff_surjective_addHeightFin (hℓ : krullDim P = ℓ) :
    IsUniformlyGraded P ↔ Surjective (addHeightFin hℓ 1) ∧ Surjective (addHeightFin hℓ 2) := by
  refine ⟨fun h => ⟨h.surjective_addHeightFin hℓ 1, h.surjective_addHeightFin hℓ 2⟩,
    fun ⟨h₁, h₂⟩ => isUniformlyGraded_iff.mpr ⟨?_, (surjective_addHeightFin_one_iff hℓ).mp h₁⟩⟩
  refine deltaChainCondition_iff_toNat.mpr fun s t hst => by_contra fun hne => ?_
  obtain ⟨g, hg, hle, hgs, hgt⟩ := exists_strictMono_of_height_ne hst hne
  obtain ⟨f, hf⟩ := h₂ ⟨fun u => ⟨g u, by have := hle u; have := toNat_height_le hℓ u; omega⟩, hg⟩
  have hs := congrArg (fun g => (g.val s : ℕ)) hf
  have ht := congrArg (fun g => (g.val t : ℕ)) hf
  have := Fin.le_def.mp (f.monotone hst.le)
  simp only [coe_val_addHeightFin_apply] at hs ht
  omega

end PartialOrder

end TauCeti

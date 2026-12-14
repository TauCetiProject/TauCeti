/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Algebra.Module.Prod
public import TauCeti.GroupTheory.Commutator.Product
public import TauCeti.GroupTheory.SpecificGroups.Affine.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring

/-!
# Generating tuples in the affine group with nontrivial commutator product

For a tuple of pairs of affine transformations, the ordered product of the commutators is a
translation. Fixing the linear parts makes its translation parameter a linear functional of
the remaining coordinates. Over a field, this functional is onto whenever at least one
multiplier differs from one.

Over a field, a subgroup with all multipliers and a nonzero translation contains
every translation by conjugation. Consequently, among tuples with nontrivial commutator
product, generation can be tested on the multipliers alone.

The three parts of Lawrence and Venkatesh, Lemma 2.11, are
`TauCeti.AffineGroup.pairedSubgroup_eq_top_iff`,
`TauCeti.AffineGroup.image_linearParts_generating` and
`TauCeti.AffineGroup.card_generating_lifts`. The first two work over arbitrary fields.
The count holds over every finite field, with no restriction on the number of pairs beyond
the existence of a nontrivial multiplier.
-/

public section

namespace TauCeti

variable {ι : Type*} {s : ℕ}

namespace AffineGroup

open SemidirectProduct Multiplicative

section Ring

variable {R : Type*} [Ring R]

/-- The multipliers in a family of pairs of affine transformations. -/
def linearParts (x : ι → AffineGroup R × AffineGroup R) : ι → Rˣ × Rˣ :=
  fun i ↦ ((x i).1.right, (x i).2.right)

/-- Read the two multipliers of the pair at `i`. -/
@[simp]
theorem linearParts_apply (x : ι → AffineGroup R × AffineGroup R) (i : ι) :
    linearParts x i = ((x i).1.right, (x i).2.right) := (rfl)

/-- The translation parameters in a family of pairs of affine transformations. -/
def translationParts (x : ι → AffineGroup R × AffineGroup R) : ι → R × R :=
  fun i ↦ ((x i).1.left.toAdd, (x i).2.left.toAdd)

/-- Read both translation parameters of the pair at `i`. -/
@[simp]
theorem translationParts_apply (x : ι → AffineGroup R × AffineGroup R) (i : ι) :
    translationParts x i = ((x i).1.left.toAdd, (x i).2.left.toAdd) := (rfl)

/-- On a fibre of the multiplier map, translation parameters are unrestricted. -/
def translationPartsEquiv (u : ι → Rˣ × Rˣ) :
    {x : ι → AffineGroup R × AffineGroup R // linearParts x = u} ≃ (ι → R × R) where
  toFun x := translationParts x.val
  invFun v := ⟨fun i ↦ (⟨ofAdd (v i).1, (u i).1⟩, ⟨ofAdd (v i).2, (u i).2⟩), rfl⟩
  left_inv := by
    rintro ⟨x, rfl⟩
    rfl
  right_inv _ := rfl

/-- The fibre equivalence reads off both translation coordinates. -/
@[simp]
theorem translationPartsEquiv_apply (u : ι → Rˣ × Rˣ)
    (x : {x : ι → AffineGroup R × AffineGroup R // linearParts x = u}) :
    translationPartsEquiv u x = translationParts x.val := (rfl)

/-- The inverse equivalence builds each affine pair from the prescribed translations
and multipliers. -/
@[simp]
theorem translationPartsEquiv_symm_apply_val (u : ι → Rˣ × Rˣ) (v : ι → R × R) (i : ι) :
    ((translationPartsEquiv u).symm v).val i =
      (⟨ofAdd (v i).1, (u i).1⟩, ⟨ofAdd (v i).2, (u i).2⟩) := (rfl)

end Ring

section CommRing

variable {R : Type*} [CommRing R]

/-- With multipliers fixed, the translation parameter of the product of commutators as a
linear functional of all the translation parameters. -/
def commutatorForm (u : Fin s → Rˣ × Rˣ) : (Fin s → R × R) →ₗ[R] R where
  toFun v := ∑ i, ((1 - ((u i).2 : R)) * (v i).1 - (1 - ((u i).1 : R)) * (v i).2)
  map_add' v w := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' a v := by
    simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.smul_apply, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    ring

/-- Evaluate the commutator form by summing the contributions of the individual pairs. -/
theorem commutatorForm_apply (u : Fin s → Rˣ × Rˣ) (v : Fin s → R × R) :
    commutatorForm u v =
      ∑ i, ((1 - ((u i).2 : R)) * (v i).1 - (1 - ((u i).1 : R)) * (v i).2) := (rfl)

/-- The ordered commutator product is translation by the value of the commutator form. -/
theorem commutatorProduct_eq_inl (x : Fin s → AffineGroup R × AffineGroup R) :
    commutatorProduct s x = inl (ofAdd (commutatorForm (linearParts x) (translationParts x))) := by
  rw [commutatorProduct_apply, commutatorForm_apply, ofAdd_sum, ← Fin.prod_ofFn,
    map_list_prod, List.map_ofFn]
  simp only [commutatorElement_eq_inl, Function.comp_def, linearParts_apply, translationParts_apply]

/-- When all the multipliers are trivial, the commutator form vanishes. -/
@[simp]
theorem commutatorForm_one : commutatorForm (1 : Fin s → Rˣ × Rˣ) = 0 := by
  ext v
  simp [commutatorForm_apply]

/-- Triviality of the product is the single linear equation on translation parameters. -/
theorem commutatorProduct_eq_one_iff (x : Fin s → AffineGroup R × AffineGroup R) :
    commutatorProduct s x = 1 ↔ commutatorForm (linearParts x) (translationParts x) = 0 := by
  rw [commutatorProduct_eq_inl, ← map_one (inl : Multiplicative R →* AffineGroup R),
    inl_inj, ofAdd_eq_one]

end CommRing

variable {F : Type*} [Field F]

/-- **Lawrence–Venkatesh, Lemma 2.11(a).** For nontrivial commutator product, generation is
detected by the linear parts. -/
theorem pairedSubgroup_eq_top_iff {x : Fin s → AffineGroup F × AffineGroup F}
    (hx : commutatorProduct s x ≠ 1) :
    pairedSubgroup x = ⊤ ↔ pairedSubgroup (linearParts x) = ⊤ := by
  have he : (pairedSubgroup x).map rightHom = pairedSubgroup (linearParts x) := by
    rw [map_pairedSubgroup]
    apply congrArg pairedSubgroup
    funext i
    simp only [rightHom_eq_right, linearParts_apply]
  rw [← he]
  refine ⟨fun h ↦ h ▸ Subgroup.map_top_of_surjective rightHom rightHom_surjective, fun h ↦ ?_⟩
  have hm := commutatorProduct_mem_pairedSubgroup x
  rw [commutatorProduct_eq_inl] at hm hx
  exact eq_top_of_map_rightHom_of_inl_mem h (fun hz ↦ hx (by simp [hz])) hm

/-- A nontrivial multiplier in either position makes the commutator form surjective. -/
theorem commutatorForm_surjective {u : Fin s → Fˣ × Fˣ} (hu : u ≠ 1) :
    Function.Surjective (commutatorForm u) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  have he (v : F × F) : commutatorForm u (Pi.single i v) =
      (1 - ((u i).2 : F)) * v.1 - (1 - ((u i).1 : F)) * v.2 := by
    rw [commutatorForm_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  intro t
  by_cases h : ((u i).2 : F) = 1
  · have h₁ : 1 - ((u i).1 : F) ≠ 0 := by
      intro hz
      exact hi (Prod.ext (Units.val_eq_one.mp (sub_eq_zero.mp hz).symm) (Units.val_eq_one.mp h))
    exact ⟨Pi.single i (0, -t / (1 - ((u i).1 : F))), by rw [he]; simp [mul_div_cancel₀ _ h₁]⟩
  · have h₂ : 1 - ((u i).2 : F) ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
    exact ⟨Pi.single i (t / (1 - ((u i).2 : F)), 0), by rw [he]; simp [mul_div_cancel₀ _ h₂]⟩

/-- **Lawrence–Venkatesh, Lemma 2.11(b).** The possible multipliers of generating tuples
with nontrivial commutator product are
exactly the nontrivial generating tuples of units. The exclusion of the trivial tuple only
matters over the field with two elements. -/
theorem image_linearParts_generating :
    linearParts '' {x : Fin s → AffineGroup F × AffineGroup F |
      commutatorProduct s x ≠ 1 ∧ pairedSubgroup x = ⊤} =
      {u | u ≠ 1 ∧ pairedSubgroup u = ⊤} := by
  ext u
  constructor
  · rintro ⟨x, ⟨hx, hgen⟩, rfl⟩
    refine ⟨fun he ↦ hx ?_, (pairedSubgroup_eq_top_iff hx).mp hgen⟩
    simp [commutatorProduct_eq_one_iff, he]
  · rintro ⟨hu, hgen⟩
    obtain ⟨v, hv⟩ := commutatorForm_surjective hu 1
    obtain ⟨x, hx⟩ := (translationPartsEquiv u).surjective v
    have hne : commutatorProduct s x.val ≠ 1 := by
      rw [translationPartsEquiv_apply] at hx
      simp [commutatorProduct_eq_one_iff, x.property, hx, hv]
    exact ⟨x.val, ⟨hne, (pairedSubgroup_eq_top_iff hne).mpr (x.property.symm ▸ hgen)⟩, x.property⟩

/-- With any nontrivial choice of multipliers, exactly a fraction `1 - 1/q` of translation
parameters give a nonzero commutator form over the field of order `q`. -/
theorem card_subtype_commutatorForm_ne_zero_eq [Fintype F] {u : Fin s → Fˣ × Fˣ} (hu : u ≠ 1) :
    Nat.card {v // commutatorForm u v ≠ 0} =
      Fintype.card F ^ (2 * s - 1) * (Fintype.card F - 1) := by
  let f := (commutatorForm u).toAddMonoidHom
  have hf : Function.Surjective f := by
    simpa only [f, LinearMap.toAddMonoidHom_coe] using commutatorForm_surjective hu
  have hs : s ≠ 0 := by
    rintro rfl
    exact hu (Subsingleton.elim _ _)
  have hc : Nat.card (Fin s → F × F) =
      Fintype.card F ^ (2 * s - 1) * Fintype.card F := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    simp [pow_mul, sq]
  have he := AddSubgroup.card_ker_mul_card_of_surjective hf
  rw [hc, Nat.card_eq_fintype_card (α := F)] at he
  have hk := Nat.eq_of_mul_eq_mul_right Fintype.card_pos he
  have hcompl : Nat.card {v // commutatorForm u v ≠ 0} =
      Nat.card (Fin s → F × F) - Nat.card f.ker := by
    let S : Set (Fin s → F × F) := f.ker
    have heq (v) : commutatorForm u v ≠ 0 ↔ v ∈ Sᶜ := by
      simp only [S, Set.mem_compl_iff, SetLike.mem_coe, AddMonoidHom.mem_ker, f,
        LinearMap.toAddMonoidHom_coe, ne_eq]
    rw [Nat.card_congr (Equiv.subtypeEquivRight heq), Nat.card_coe_set_eq, Set.ncard_compl]
    rw [← Nat.card_coe_set_eq, SetLike.coe_sort_coe]
  rw [hcompl, hc, hk, Nat.mul_sub, mul_one]

/-- **Lawrence–Venkatesh, Lemma 2.11(c).** Over a finite field of order `q`, each nontrivial
generating tuple of multipliers has exactly `q^(2s-1) (q-1)` generating affine lifts with
nontrivial commutator product. -/
theorem card_generating_lifts [Fintype F] {u : Fin s → Fˣ × Fˣ}
    (hu : u ≠ 1) (hgen : pairedSubgroup u = ⊤) :
    Nat.card {x : Fin s → AffineGroup F × AffineGroup F //
      linearParts x = u ∧ commutatorProduct s x ≠ 1 ∧ pairedSubgroup x = ⊤} =
      Fintype.card F ^ (2 * s - 1) * (Fintype.card F - 1) := by
  rw [← card_subtype_commutatorForm_ne_zero_eq hu]
  apply Nat.card_congr
  refine (Equiv.subtypeSubtypeEquivSubtypeInter (fun x ↦ linearParts x = u)
    (fun x ↦ commutatorProduct s x ≠ 1 ∧ pairedSubgroup x = ⊤)).symm.trans ?_
  refine (translationPartsEquiv u).subtypeEquiv fun x ↦ ?_
  have he := commutatorProduct_eq_one_iff x.val
  rw [x.property] at he
  rw [translationPartsEquiv_apply]
  refine Iff.trans ?_ (not_congr he)
  exact and_iff_left_of_imp fun h ↦ (pairedSubgroup_eq_top_iff h).mpr (x.property.symm ▸ hgen)

end AffineGroup

end TauCeti

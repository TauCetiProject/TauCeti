/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.Galois.MvZpExtension
import TauCeti.FieldTheory.Galois.Basic
import TauCeti.FieldTheory.Galois.Quotient

/-!
# Galois groups and degrees of uniform layers

The Galois group over a uniform layer is its defining closed power subgroup, whereas the
Galois group of the layer over the base is the product of the coordinate reductions modulo
`p ^ n`. These identifications use the Krull and product topologies in arbitrary rank, and
restriction between layers is coordinatewise reduction.

In finite rank the degree of the `n`-th layer is `p ^ (n * Nat.card ι)`. In infinite rank
all positive layers have infinite degree. Every finite intermediate field has p-power degree
and is contained in the layer indexed by the exponent of its degree, irrespective of rank.

The constructions use `IntermediateField.fixingSubgroupContinuousMulEquiv`,
`TauCeti.quotientFixingSubgroupEquiv` and `TauCeti.padicIntPiQuotientEquiv`.
-/

public section

open IntermediateField Multiplicative

namespace TauCeti.MvZpExtension

variable {p : ℕ} [Fact p.Prime] {ι K L : Type*} [Field K] [Field L] [Algebra K L]
    (E : MvZpExtension p ι K L)

/-- Restriction of scalars identifies the Galois group over a uniform layer with the closed
subgroup of the original Galois group that fixes it. -/
noncomputable def layerSubgroupEquiv (n : ℕ) :
    Gal(L/E.layer n) ≃ₜ* (E.layerSubgroup n).toSubgroup :=
  have := E.isGalois
  (E.layer n).fixingSubgroupContinuousMulEquiv.symm.trans <|
    (ContinuousMulEquiv.refl Gal(L/K)).ofSubgroups _ _ (by
      have hid : (ContinuousMulEquiv.refl Gal(L/K)).toMulEquiv.toMonoidHom =
          MonoidHom.id _ := rfl
      rw [hid, Subgroup.map_id, E.fixingSubgroup_layer])

/-- The identification with the layer subgroup is restriction of scalars on automorphisms. -/
@[simp]
theorem coe_layerSubgroupEquiv_apply (n : ℕ) (σ : Gal(L/E.layer n)) :
    (E.layerSubgroupEquiv n σ : Gal(L/K)) = σ.restrictScalars K := by
  have := E.isGalois
  rw [layerSubgroupEquiv, ContinuousMulEquiv.trans_apply,
    ContinuousMulEquiv.coe_ofSubgroups_apply, ContinuousMulEquiv.refl_apply,
    IntermediateField.coe_fixingSubgroupContinuousMulEquiv_symm,
    IntermediateField.coe_fixingSubgroupEquiv_symm]

private theorem map_fixingSubgroup_layer (n : ℕ) :
    (E.layer n).fixingSubgroup.map E.galEquiv.toMonoidHom = padicIntPiPowSubgroup p ι n := by
  rw [E.fixingSubgroup_layer, E.layerSubgroup_toSubgroup,
    Subgroup.map_comap_eq_self_of_surjective E.galEquiv.surjective]

/-- The Galois group of a uniform layer over the base is the product of the residue groups
modulo `p ^ n`, with its product topology. -/
noncomputable def layerGaloisEquiv (n : ℕ) :
    Gal(E.layer n/K) ≃ₜ* Multiplicative (ι → ZMod (p ^ n)) :=
  have := E.isGalois
  (quotientFixingSubgroupEquiv K L (E.layer n)).symm.trans <|
    (E.galEquiv.quotientCongr _ _ (E.map_fixingSubgroup_layer n)).trans
      (padicIntPiQuotientEquiv p ι n)

/-- Restricting an automorphism to the uniform layer corresponds to reducing all its
coordinates modulo `p ^ n`. -/
@[simp]
theorem layerGaloisEquiv_restrictNormal (n : ℕ) (σ : Gal(L/K)) :
    E.layerGaloisEquiv n (σ.restrictNormal (E.layer n)) =
      padicIntPiToZModPow p ι n (E.galEquiv σ) := by
  have := E.isGalois
  rw [layerGaloisEquiv, ContinuousMulEquiv.trans_apply,
    ← AlgEquiv.restrictNormalHom_apply_eq_restrictNormal,
    quotientFixingSubgroupEquiv_symm_restrictNormalHom,
    ContinuousMulEquiv.trans_apply, ContinuousMulEquiv.quotientCongr_mk,
    padicIntPiQuotientEquiv_mk]

/-- Restriction of an automorphism from a higher layer to a lower layer is coordinatewise
reduction of the corresponding residue classes. -/
@[simp]
theorem layerGaloisEquiv_restrictNormalHom_inclusion {m n : ℕ} (h : m ≤ n)
    (σ : Gal(E.layer n/K)) (i : ι) :
    (E.layerGaloisEquiv m
      ((IntermediateField.inclusion (E.layer_mono h)).restrictNormalHom σ)).toAdd i =
      ZMod.castHom (pow_dvd_pow p h) (ZMod (p ^ m)) ((E.layerGaloisEquiv n σ).toAdd i) := by
  have := E.isGalois
  obtain ⟨τ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective (K₁ := E.layer n) L σ
  rw [IntermediateField.restrictNormalHom_inclusion]
  simp only [AlgEquiv.restrictNormalHom_apply_eq_restrictNormal, layerGaloisEquiv_restrictNormal,
    padicIntPiToZModPow_apply, ZMod.castHom_apply]
  exact (PadicInt.cast_toZModPow (p := p) m n h _).symm

/-! ## Degrees of layers -/

/-- The uniform layers of a finite-rank multivariate extension are finite over the base. -/
instance finiteDimensional_layer [Finite ι] (n : ℕ) : FiniteDimensional K (E.layer n) := by
  have := E.isGalois
  apply (InfiniteGalois.isOpen_iff_finite (E.layer n)).mp
  rw [E.fixingSubgroup_layer, ← E.layerOpenSubgroup_toSubgroup]
  exact (E.layerOpenSubgroup n).isOpen

/-- The degree of a uniform layer in finite rank is `p ^ (n * Nat.card ι)`. -/
@[simp]
theorem finrank_layer [Finite ι] (n : ℕ) :
    Module.finrank K (E.layer n) = p ^ (n * Nat.card ι) := by
  rw [← IsGalois.card_aut_eq_finrank, Nat.card_congr
    ((E.layerGaloisEquiv n).toEquiv.trans Multiplicative.toAdd)]
  simp [Nat.card_fun, pow_mul]

/-- In finite rank the relative degree between uniform layers is the power corresponding
to the difference of indices. If the second layer is smaller, the relative degree over the
intersection is one. -/
@[simp]
theorem relfinrank_layer [Finite ι] (n m : ℕ) :
    (E.layer n).relfinrank (E.layer m) = p ^ ((m - n) * Nat.card ι) := by
  by_cases h : n ≤ m
  · have hdeg := finrank_bot_mul_relfinrank (E.layer_mono h)
    rw [finrank_layer, finrank_layer] at hdeg
    apply Nat.eq_of_mul_eq_mul_left (pow_pos (Fact.out : p.Prime).pos (n * Nat.card ι))
    rw [hdeg, ← pow_add, ← Nat.add_mul, Nat.add_sub_of_le h]
  · rw [relfinrank_eq_one_of_le (E.layer_mono (le_of_not_ge h)),
      Nat.sub_eq_zero_of_le (le_of_not_ge h), zero_mul, pow_zero]

/-- Every positive uniform layer of an infinite-rank extension has infinite degree over the
base. -/
theorem not_finiteDimensional_layer [Infinite ι] {n : ℕ} (hn : n ≠ 0) :
    ¬ FiniteDimensional K (E.layer n) := by
  intro h
  have : Nontrivial (ZMod (p ^ n)) :=
    ZMod.nontrivial_iff.mpr (Nat.one_lt_pow hn (Fact.out : p.Prime).one_lt).ne'
  have : Infinite (ι → ZMod (p ^ n)) := Function.infinite_of_left
  have : Finite (ι → ZMod (p ^ n)) := Finite.of_equiv _
    ((E.layerGaloisEquiv n).toEquiv.trans Multiplicative.toAdd)
  exact not_finite (ι → ZMod (p ^ n))

/-! ## Finite intermediate fields -/

include E in
/-- The degree of every finite intermediate field in a multivariate extension is a power of
`p`. -/
theorem exists_finrank_eq_pow (M : IntermediateField K L) [FiniteDimensional K M] :
    ∃ a : ℕ, Module.finrank K M = p ^ a := by
  have := E.isAbelianGalois
  have h : IsPGroup p Gal(M/K) :=
    isPGroup_of_surjective_continuous_discrete p ι
      ⟨(AlgEquiv.restrictNormalHom M).comp E.galEquiv.symm.toMonoidHom,
        (InfiniteGalois.restrictNormalHom_continuous M).comp E.galEquiv.symm.continuous⟩
      ((AlgEquiv.restrictNormalHom_surjective L).comp E.galEquiv.symm.surjective)
  simpa only [IsGalois.card_aut_eq_finrank] using IsPGroup.iff_card.mp h

/-- An intermediate field of degree `p ^ a` is contained in the `a`-th uniform layer. -/
theorem le_layer_of_finrank_eq_pow (M : IntermediateField K L) {a : ℕ}
    (h : Module.finrank K M = p ^ a) : M ≤ E.layer a := by
  have := E.isAbelianGalois
  have : FiniteDimensional K M := Module.finite_of_finrank_pos (by
    rw [h]
    exact pow_pos (Fact.out : p.Prime).pos _)
  intro x hx
  rw [E.mem_layer_iff]
  intro σ
  have hpow : (AlgEquiv.restrictNormalHom M σ) ^ p ^ a = 1 := by
    rw [← h, ← IsGalois.card_aut_eq_finrank]
    exact pow_card_eq_one'
  have he := congrArg (fun g : Gal(M/K) ↦ g ⟨x, hx⟩) hpow
  rw [← map_pow (AlgEquiv.restrictNormalHom M)] at he
  simpa only [AlgEquiv.restrictNormalHom_apply, AlgEquiv.one_apply] using
    congrArg Subtype.val he

/-- Every finite intermediate field is contained in a uniform layer, including in infinite
rank. -/
theorem exists_le_layer (M : IntermediateField K L) [FiniteDimensional K M] :
    ∃ n : ℕ, M ≤ E.layer n :=
  let ⟨a, ha⟩ := E.exists_finrank_eq_pow M
  ⟨a, E.le_layer_of_finrank_eq_pow M ha⟩

end TauCeti.MvZpExtension

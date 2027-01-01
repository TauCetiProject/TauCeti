/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Cohomology
public import TauCeti.NumberTheory.ClassFieldTheory.Global.IdeleClass.Invariant
public import TauCeti.NumberTheory.NumberField.Global.Ideles.Extension
public import TauCeti.NumberTheory.NumberField.Global.Ideles.LocallyCompact
import TauCeti.GroupTheory.GroupExtension.LiftObstruction
import TauCeti.NumberTheory.NumberField.Global.Ideles.GaloisDescent
import TauCeti.NumberTheory.NumberField.Global.Ideles.Norm.One
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import TauCeti.NumberTheory.NumberField.Countable
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic
import TauCeti.Topology.Algebra.Group.Units
import TauCeti.Topology.Algebra.GroupExtension.FactorSet

/-!
# The relative Weil group of an extension of number fields

Let `L/K` be a finite Galois extension of number fields. The fundamental class of `L/K` in
`H²(Gal(L/K), C_L)` is the class of a group extension

`1 → C_L → W_{L/K} → Gal(L/K) → 1`,

in which `W_{L/K}` acts on the idele class group `C_L` by conjugation through `Gal(L/K)`. The group
`W_{L/K}` is the relative global Weil group. This file constructs the extension as a twisted
product, and proves that it is determined up to an equivalence of extensions by its class.

The group `W_{L/K}` carries the topology for which `C_L`, with its own topology, is an open
subgroup. It is a second-countable locally compact Hausdorff topological group, and the projection
to the finite discrete group `Gal(L/K)` is continuous.

## Main definitions

All in the namespace `TauCeti.ClassFieldTheory`:

* `RelativeGlobalWeilGroup K L`: the relative global Weil group `W_{L/K}`.
* `relativeGlobalWeilExtension K L`: the extension of `Gal(L/K)` by `C_L`.

## Main results

* `cohomologyClass_factorSet_relativeGlobalWeilExtension`: the class of the extension is the
  fundamental class.
* `nonempty_equiv_relativeGlobalWeilExtension_iff`: an extension with the same action is
  equivalent to it exactly when its class has invariant `1/[L:K]`.
* `inl_ideleClassExtension_mem_center`: the idele classes extended from `K` are central.
* `exists_mem_normOne_forall_conj_inl_eq`: conjugation by an idele class is conjugation by one of
  norm one.
* `nonempty_splitting_relativeGlobalWeilExtension_iff`: it splits only for `L = K`.
* `eq_bot_of_disjoint_range_inl_relativeGlobalWeilExtension`: every nontrivial subgroup of
  `W_{L/K}` meets `C_L` nontrivially.
* `isOpenEmbedding_inl_relativeGlobalWeilExtension`: `C_L` is an open subgroup of `W_{L/K}`, with
  the topology of the idele class group.
* `isOpenQuotientMap_rightHom_relativeGlobalWeilExtension`: the projection `W_{L/K} → Gal(L/K)` is
  an open quotient map.

## References

* E. Artin, J. Tate, *Class Field Theory*, Chapter XV.
* J. Tate, *Number theoretic background*, in *Automorphic Forms, Representations and L-functions*,
  Proc. Sympos. Pure Math. 33, Part 2, Section 1.
-/

public section

noncomputable section

open NumberField TauCeti.GlobalNumberFields TauCeti.GroupExtension
open scoped AdeleGaloisAction

namespace TauCeti.ClassFieldTheory

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

/-- A factor set of `Gal(L/K)` with values in `C_L` that represents the fundamental class. -/
private def relativeGlobalWeilFactorSet : FactorSet (L ≃ₐ[K] L) (IdeleClassGroup (𝓞 L) L) :=
  (FactorSet.exists_cohomologyClass_eq (ideleClassFundamentalClass K L)).choose

private theorem cohomologyClass_relativeGlobalWeilFactorSet :
    (relativeGlobalWeilFactorSet K L).cohomologyClass = ideleClassFundamentalClass K L :=
  (FactorSet.exists_cohomologyClass_eq (ideleClassFundamentalClass K L)).choose_spec

/-- The **relative global Weil group** `W_{L/K}` of a finite Galois extension of number fields. -/
def RelativeGlobalWeilGroup : Type := (relativeGlobalWeilFactorSet K L).Extension

@[no_expose]
instance : Group (RelativeGlobalWeilGroup K L) :=
  inferInstanceAs (Group (relativeGlobalWeilFactorSet K L).Extension)

/-- The **relative global Weil extension** `1 → C_L → W_{L/K} → Gal(L/K) → 1`. -/
def relativeGlobalWeilExtension :
    GroupExtension (IdeleClassGroup (𝓞 L) L) (RelativeGlobalWeilGroup K L) (L ≃ₐ[K] L) :=
  (relativeGlobalWeilFactorSet K L).groupExtension

/-! ### The topology -/

/-- The topology of the relative Weil group: `C_L` is open in it, with its own topology
(`isOpenEmbedding_inl_relativeGlobalWeilExtension`). -/
@[no_expose]
instance : TopologicalSpace (RelativeGlobalWeilGroup K L) :=
  inferInstanceAs (TopologicalSpace (relativeGlobalWeilFactorSet K L).Extension)

instance : IsTopologicalGroup (RelativeGlobalWeilGroup K L) :=
  FactorSet.Extension.isTopologicalGroup (α := relativeGlobalWeilFactorSet K L)
    continuous_of_discreteTopology

instance : LocallyCompactSpace (RelativeGlobalWeilGroup K L) :=
  inferInstanceAs (LocallyCompactSpace (relativeGlobalWeilFactorSet K L).Extension)

instance : T2Space (RelativeGlobalWeilGroup K L) :=
  inferInstanceAs (T2Space (relativeGlobalWeilFactorSet K L).Extension)

instance : SecondCountableTopology (RelativeGlobalWeilGroup K L) :=
  inferInstanceAs (SecondCountableTopology (relativeGlobalWeilFactorSet K L).Extension)

/-- **`C_L` is an open subgroup of `W_{L/K}`**, with the topology of the idele class group. -/
theorem isOpenEmbedding_inl_relativeGlobalWeilExtension :
    Topology.IsOpenEmbedding (relativeGlobalWeilExtension K L).inl := by
  rw [relativeGlobalWeilExtension, FactorSet.groupExtension_inl]
  exact (relativeGlobalWeilFactorSet K L).isOpenEmbedding_inl

/-- The projection `W_{L/K} → Gal(L/K)` is an open quotient map. -/
theorem isOpenQuotientMap_rightHom_relativeGlobalWeilExtension :
    IsOpenQuotientMap (relativeGlobalWeilExtension K L).rightHom := by
  rw [relativeGlobalWeilExtension, FactorSet.groupExtension_rightHom]
  exact ⟨(relativeGlobalWeilFactorSet K L).rightHom_surjective,
    (relativeGlobalWeilFactorSet K L).continuous_rightHom,
    (relativeGlobalWeilFactorSet K L).isOpenMap_rightHom⟩

variable {K L} in
/-- A homomorphism from `W_{L/K}` to a group or monoid with continuous left translations is
continuous exactly when its restriction to `C_L` is. -/
theorem continuous_relativeGlobalWeilGroup_iff {H : Type*} [MulOneClass H] [TopologicalSpace H]
    [ContinuousConstSMul H H] (φ : RelativeGlobalWeilGroup K L →* H) :
    Continuous φ ↔ Continuous (φ.comp (relativeGlobalWeilExtension K L).inl) :=
  φ.continuous_iff_continuous_comp_of_isOpenEmbedding
    (isOpenEmbedding_inl_relativeGlobalWeilExtension K L)

/-! ### The class of the extension -/

/-- The relative Weil group acts on `C_L` by conjugation through the action of `Gal(L/K)`. -/
theorem inducesAction_relativeGlobalWeilExtension :
    (relativeGlobalWeilExtension K L).InducesAction :=
  (relativeGlobalWeilFactorSet K L).inducesAction_groupExtension

/-- **The relative Weil extension represents the fundamental class.** For each normalized section,
the class of its factor set is the fundamental class of `L/K`. -/
theorem cohomologyClass_factorSet_relativeGlobalWeilExtension
    (σ : (relativeGlobalWeilExtension K L).Section)
    (hσ : σ 1 = 1) :
    (factorSet σ hσ (inducesAction_relativeGlobalWeilExtension K L)).cohomologyClass =
      ideleClassFundamentalClass K L :=
  (cohomologyClass_factorSet_groupExtension (relativeGlobalWeilFactorSet K L) σ hσ).trans
    (cohomologyClass_relativeGlobalWeilFactorSet K L)

/-- The idele classes extended from `K` are central in `W_{L/K}`. -/
theorem inl_ideleClassExtension_mem_center (c : IdeleClassGroup (𝓞 K) K) :
    (relativeGlobalWeilExtension K L).inl (ideleClassExtension K L c) ∈
      Subgroup.center (RelativeGlobalWeilGroup K L) := by
  refine Subgroup.mem_center_iff.2 fun w ↦ ?_
  rw [← mul_inv_eq_iff_eq_mul,
    ← (inducesAction_relativeGlobalWeilExtension K L).inl_smul w (ideleClassExtension K L c),
    smul_ideleClassExtension]

variable {K L} in
/-- Conjugation of `W_{L/K}` by an element of `C_L` is the conjugation by an element of the compact
group `C_L¹` of idele classes of norm one, because `C_L` is generated by `C_L¹` and the central
subgroup `C_K`. -/
theorem exists_mem_normOne_forall_conj_inl_eq (c : IdeleClassGroup (𝓞 L) L) :
    ∃ d ∈ IdeleClassGroup.normOne L, ∀ w,
      (relativeGlobalWeilExtension K L).inl d * w * ((relativeGlobalWeilExtension K L).inl d)⁻¹ =
        (relativeGlobalWeilExtension K L).inl c * w *
          ((relativeGlobalWeilExtension K L).inl c)⁻¹ := by
  have hn : Module.finrank K L ≠ 0 := Module.finrank_pos.ne'
  -- an idele class of `K` whose extension to `L` has the norm of `c`
  obtain ⟨b, hb⟩ : ∃ b : IdeleClassGroup (𝓞 K) K,
      ideleClassNorm (ideleClassExtension K L b) = ideleClassNorm c := by
    obtain ⟨b, hb⟩ := ideleClassNorm_surjective (K := K) (Units.mk0
      ((ideleClassNorm c : NNReal) ^ (Module.finrank K L : ℝ)⁻¹)
      (NNReal.rpow_pos (coe_ideleClassNorm_pos c)).ne')
    refine ⟨b, Units.ext ?_⟩
    rw [ideleClassNorm_ideleClassExtension, hb, Units.val_pow_eq_pow_val, Units.val_mk0,
      NNReal.rpow_inv_natCast_pow _ hn]
  refine ⟨c * (ideleClassExtension K L b)⁻¹, ?_, fun w ↦ ?_⟩
  · rw [IdeleClassGroup.mem_normOne_iff, map_mul, map_inv, hb, mul_inv_cancel]
  · have h := Subgroup.mem_center_iff.1 (inv_mem (inl_ideleClassExtension_mem_center K L b)) w
    rw [map_mul, map_inv, mul_assoc _ _ w, ← h, mul_inv_rev, inv_inv]
    group

variable {K L} in
/-- **Uniqueness of the relative Weil extension.** An extension of `Gal(L/K)` by `C_L` that induces
the Galois action is equivalent to the relative Weil extension exactly when its class has invariant
`1/[L:K]`. -/
theorem nonempty_equiv_relativeGlobalWeilExtension_iff {E : Type*} [Group E]
    {S : GroupExtension (IdeleClassGroup (𝓞 L) L) E (L ≃ₐ[K] L)} (hS : S.InducesAction)
    (σ : S.Section) (hσ : σ 1 = 1) :
    Nonempty (S.Equiv (relativeGlobalWeilExtension K L)) ↔
      ideleClassInv K L (factorSet σ hσ hS).cohomologyClass =
        ((1 / Module.finrank K L : ℚ) : AddCircle (1 : ℚ)) := by
  rw [← eq_ideleClassFundamentalClass_iff, ← cohomologyClass_relativeGlobalWeilFactorSet]
  exact nonempty_equiv_groupExtension_iff (relativeGlobalWeilFactorSet K L) σ hσ hS

/-- The relative Weil extension splits exactly for the trivial extension `L = K`, because the
fundamental class has order `[L:K]`. -/
theorem nonempty_splitting_relativeGlobalWeilExtension_iff :
    Nonempty (relativeGlobalWeilExtension K L).Splitting ↔ Module.finrank K L = 1 := by
  rw [← addOrderOf_ideleClassFundamentalClass, AddMonoid.addOrderOf_eq_one_iff,
    ← cohomologyClass_relativeGlobalWeilFactorSet]
  exact FactorSet.nonempty_splitting_iff_cohomologyClass_eq_zero

variable {K L} in
/-- **Every nontrivial subgroup of `W_{L/K}` meets `C_L` nontrivially.** In other words, the
relative Weil extension splits over no nontrivial subgroup of `Gal(L/K)`: the fundamental class
would be killed by the index of this subgroup, but its order is `[L:K]`. -/
theorem eq_bot_of_disjoint_range_inl_relativeGlobalWeilExtension
    {H : Subgroup (RelativeGlobalWeilGroup K L)}
    (h : Disjoint H (relativeGlobalWeilExtension K L).inl.range) : H = ⊥ := by
  let S := relativeGlobalWeilExtension K L
  have hS := inducesAction_relativeGlobalWeilExtension K L
  have hd : (H.map S.rightHom).index • ideleClassFundamentalClass K L = 0 :=
    (congrArg _ (cohomologyClass_factorSet_relativeGlobalWeilExtension K L _
      (normalizeSection_one S.surjInvRightHom))).symm.trans
      (hS.index_map_nsmul_cohomologyClass_eq_zero (M := IdeleClassGroup (𝓞 L) L) _ _ h)
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,
    addOrderOf_ideleClassFundamentalClass, ← IsGalois.card_aut_eq_finrank,
    ← (H.map S.rightHom).card_mul_index] at hd
  have hR : H.map S.rightHom = ⊥ := Subgroup.card_eq_one.1 <| Nat.dvd_one.1 <|
    Nat.dvd_of_mul_dvd_mul_right
      (Nat.pos_of_ne_zero (H.map S.rightHom).index_ne_zero_of_finite) (by rwa [one_mul])
  rw [Subgroup.map_eq_bot_iff, ← S.range_inl_eq_ker_rightHom] at hR
  exact h.eq_bot_of_le hR

end TauCeti.ClassFieldTheory

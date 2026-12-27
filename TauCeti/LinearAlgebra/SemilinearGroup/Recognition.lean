/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.SemilinearGroup.OneDimensional
import Mathlib.Algebra.Ring.Shrink
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.SimpleModule.Rank
import Mathlib.SetTheory.Cardinal.NatCard

/-!
# Recognizing one-dimensional semilinear groups

A group of additive automorphisms of a finite nontrivial abelian group acts
semilinearly on a line over some field exactly when it normalizes a cyclic group
that leaves no proper nonzero additive subgroup invariant.

The key is to recover the field from the cyclic group. Its elements generate a
commutative subring of the endomorphism ring, acting faithfully and simply.
By `IsSimpleModule.annihilator_isMaximal` the zero ideal is maximal, so this
subring is a field. Conjugation by the normalizer supplies the companions.
-/

public section

open TauCeti Module
open scoped IsMulCommutative

namespace Subgroup

variable {V : Type*} [AddCommGroup V] [Finite V] [Nontrivial V]

/-- The normalizer of an irreducible abelian group of additive automorphisms
acts semilinearly for a field structure making `V` a line. -/
theorem exists_finrank_eq_one_normalizer_le_semilinearGroup (C : Subgroup (V ≃ₗ[ℤ] V))
    [IsMulCommutative C]
    (hirr : ∀ W : AddSubgroup V, (∀ g ∈ C, Set.MapsTo g W W) → W = ⊥ ∨ W = ⊤) :
    ∃ (K : Type) (_ : Field K) (_ : Module K V),
      finrank K V = 1 ∧ normalizer (C : Set (V ≃ₗ[ℤ] V)) ≤ semilinearGroup K V := by
  let S := LinearEquiv.toLinearMap '' (C : Set (V ≃ₗ[ℤ] V))
  let R := Subring.closure S
  have : IsMulCommutative R := by
    apply Subring.isMulCommutative_closure
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ _
    exact congrArg LinearEquiv.toLinearMap (setLike_mul_comm ha hb)
  -- Take a copy in Type even if V lives in a larger universe.
  have : Finite (V →ₗ[ℤ] V) := Finite.of_injective _ DFunLike.coe_injective
  have : Small.{0} R := small_of_injective (Finite.equivFin R).injective
  let K := Shrink.{0} R
  let ι : K ≃+* R := Shrink.ringEquiv R
  let := Module.compHom V ι.toRingHom
  have hsmul (c : K) (v : V) : c • v = (ι c).val v := rfl
  have : FaithfulSMul K V := ⟨fun {_ _} h ↦ ι.injective (Subtype.ext (LinearMap.ext h))⟩
  have : IsSimpleModule K V := by
    refine (isSimpleModule_iff K V).mpr ⟨fun W ↦ ?_⟩
    rw [← Submodule.toAddSubgroup_eq_bot, ← Submodule.toAddSubgroup_eq_top]
    apply hirr
    intro g hg v hv
    have hgR : g.toLinearMap ∈ R := Subring.subset_closure ⟨g, hg, rfl⟩
    obtain ⟨c, hc⟩ := ι.surjective ⟨_, hgR⟩
    simpa [hsmul, hc] using W.smul_mem c hv
  have hK : IsField K := by
    rw [Ring.isField_iff_maximal_bot, ← Module.annihilator_eq_bot.mpr
      (inferInstance : FaithfulSMul K V)]
    exact IsSimpleModule.annihilator_isMaximal
  let := hK.toField
  refine ⟨K, inferInstance, inferInstance, isSimpleModule_iff_finrank_eq_one.mp inferInstance, ?_⟩
  intro f hf
  have hR : R.map f.conjRingEquiv.toRingHom = R := by
    rw [RingHom.map_closure]
    congr 1
    have h := congrArg (Set.image LinearEquiv.toLinearMap) (mem_normalizer_iff_conj_image_eq.mp hf)
    rw [Set.image_image] at h ⊢
    exact h
  let σ := (f.conjRingEquiv.subringMap (s := R)).trans (RingEquiv.subringCongr hR)
  rw [mem_semilinearGroup_iff]
  refine ⟨(ι.trans σ).trans ι.symm, fun c v ↦ ?_⟩
  have hσ (r : R) : (σ r).val = f.conjRingEquiv r.val := rfl
  simp [hsmul, hσ]

/-- **Recognition of subgroups of ΓL₁.** A group of additive automorphisms of
a finite nontrivial abelian group is semilinear in dimension one for some field
exactly when it normalizes an irreducible cyclic group. -/
theorem exists_finrank_eq_one_le_semilinearGroup_iff (H : Subgroup (V ≃ₗ[ℤ] V)) :
    (∃ (K : Type) (_ : Field K) (_ : Module K V),
      finrank K V = 1 ∧ H ≤ semilinearGroup K V) ↔
    ∃ C : Subgroup (V ≃ₗ[ℤ] V), IsCyclic C ∧ H ≤ normalizer (C : Set (V ≃ₗ[ℤ] V)) ∧
      ∀ W : AddSubgroup V, (∀ g ∈ C, Set.MapsTo g W W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · rintro ⟨K, _, _, hV, hH⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : V)
    have : Finite K := Finite.of_injective _ (smul_left_injective K hx)
    refine ⟨(DistribMulAction.toModuleAut ℤ V : Kˣ →* (V ≃ₗ[ℤ] V)).range,
      inferInstance, hH.trans (semilinearGroup_le_normalizer_range_toModuleAut K V), ?_⟩
    intro W hW
    refine or_iff_not_imp_left.mpr fun h ↦ top_unique fun v _ ↦ ?_
    obtain ⟨w, hw⟩ := AddSubgroup.ne_bot_iff_exists_ne_zero.mp h
    by_cases hv : v = 0
    · exact hv.symm ▸ W.zero_mem
    obtain ⟨f, hf, -⟩ := existsUnique_mem_range_toModuleAut_apply_eq hV
      (Subtype.coe_ne_coe.mpr hw) hv
    exact hf ▸ hW f f.property w.property
  · rintro ⟨C, _, hH, hirr⟩
    obtain ⟨K, _, _, hV, hC⟩ := C.exists_finrank_eq_one_normalizer_le_semilinearGroup hirr
    exact ⟨K, inferInstance, inferInstance, hV, hH.trans hC⟩

end Subgroup

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.GroupTheory.GroupAction.Regular.Basic
public import TauCeti.GroupTheory.SpecificGroups.Cyclic.MulAut
import TauCeti.Algebra.GroupAction.PermutationRepresentation
import TauCeti.GroupTheory.GroupAction.Centralizer

/-!
# The normalizer of a regular permutation group

For a regular subgroup `H` of the symmetric group, every automorphism of `H` lifts to a
normalizing permutation fixing a chosen point. The lift `Subgroup.regularNormalizerSection`
splits conjugation. When `H` is abelian and transitive, conjugation therefore identifies
the normalizer quotient with the full automorphism group. In particular this lets one
compute Weyl invariants of transitive cyclic permutation groups using all automorphisms.
For such a group of order `n`, `Subgroup.normalizerQuotientUnitsEquiv` identifies the
quotient with the units modulo `n`. For finite groups, conjugation by a representative
determines its unit coordinate via `Subgroup.normalizerQuotientUnitsEquiv_mk_eq_iff`.
-/

public section

open Equiv MulAction

namespace Subgroup

variable {Ω : Type*} (H : Subgroup (Perm Ω)) [IsPretransitive H Ω]

section Regular

variable [IsCancelSMul H Ω]

private theorem regular_conj (a : Ω) (φ : MulAut H) (h : H) :
    MulAut.conj ((regularEquiv H a).permutationRepresentation φ) h = (φ h : Perm Ω) := by
  rw [MulAut.conj_apply, mul_inv_eq_iff_eq_mul]
  apply Perm.ext
  intro b
  simp only [Perm.mul_apply, permutationRepresentation_apply]
  simp only [← Perm.smul_def (h : Perm Ω), ← Perm.smul_def (φ h : Perm Ω),
    ← Subgroup.smul_def, regularEquiv_symm_apply_smul_eq_mul,
    MulAut.smul_def, map_mul, regularEquiv_apply, mul_smul]

/-- Lift an automorphism of a regular permutation group to its normalizer by fixing `a`
and acting on orbit coordinates based at `a`. -/
noncomputable def regularNormalizerSection (a : Ω) :
    MulAut H →* normalizer (H : Set (Perm Ω)) :=
  ((regularEquiv H a).permutationRepresentation (G := MulAut H)).codRestrict
    _ fun φ => by
      rw [mem_normalizer_iff_conj_image_eq]
      ext g
      constructor
      · rintro ⟨h, hh, rfl⟩
        exact (regular_conj H a φ ⟨h, hh⟩).symm ▸ (φ ⟨h, hh⟩).property
      · intro hg
        refine ⟨φ.symm ⟨g, hg⟩, (φ.symm ⟨g, hg⟩).property, ?_⟩
        exact (regular_conj H a φ _).trans (congrArg Subtype.val (φ.apply_symm_apply _))

/-- The lifted permutation acts by the given automorphism in orbit coordinates. -/
@[simp]
theorem regularNormalizerSection_apply_smul (a : Ω) (φ : MulAut H) (h : H) :
    (H.regularNormalizerSection a φ : Perm Ω) (h • a) = φ h • a := by
  simp [regularNormalizerSection, MulAut.smul_def]

/-- The chosen origin is fixed by the lift. -/
@[simp]
theorem regularNormalizerSection_apply_self (a : Ω) (φ : MulAut H) :
    (H.regularNormalizerSection a φ : Perm Ω) a = a := by
  simpa using H.regularNormalizerSection_apply_smul a φ 1

/-- The lift splits the normalizer's conjugation map. -/
@[simp]
theorem normalizerMonoidHom_regularNormalizerSection (a : Ω) (φ : MulAut H) :
    H.normalizerMonoidHom (H.regularNormalizerSection a φ) = φ := by
  ext h : 1
  apply Subtype.ext
  rw [normalizerMonoidHom_apply_apply_coe]
  exact regular_conj H a φ h

/-- Every automorphism of a regular permutation group is induced by conjugation. -/
theorem normalizerMonoidHom_surjective_of_regular :
    Function.Surjective H.normalizerMonoidHom := by
  intro φ
  cases isEmpty_or_nonempty Ω with
  | inl h =>
    refine ⟨1, ?_⟩
    ext _ x
    exact isEmptyElim x
  | inr h =>
    obtain ⟨a⟩ := h
    exact ⟨_, H.normalizerMonoidHom_regularNormalizerSection a φ⟩

end Regular

section Abelian

variable [IsMulCommutative H]

/-- For an abelian transitive permutation group, the normalizer quotient acts on the
group by all automorphisms, each occurring exactly once. -/
noncomputable def normalizerQuotientMulAutEquivOfIsPretransitive :
    H.normalizerQuotient ≃* MulAut H := by
  have : IsCancelSMul H Ω := isCancelSMul_of_isMulCommutative
  refine MulEquiv.ofBijective H.normalizerQuotientMulAut
    ⟨H.normalizerQuotientMulAut_injective_iff.mpr
      (H.centralizer_eq_self_of_isPretransitive_of_isMulCommutative Ω).le, ?_⟩
  intro φ
  obtain ⟨g, rfl⟩ := H.normalizerMonoidHom_surjective_of_regular φ
  refine ⟨g, ?_⟩
  ext h : 1
  exact Subtype.ext (by rw [coe_normalizerQuotientMulAut_mk_apply,
    normalizerMonoidHom_apply_apply_coe])

@[simp]
theorem normalizerQuotientMulAutEquivOfIsPretransitive_apply (w : H.normalizerQuotient) :
    H.normalizerQuotientMulAutEquivOfIsPretransitive w = H.normalizerQuotientMulAut w :=
  MulEquiv.ofBijective_apply _ _ _

/-- The inverse equivalence gives the unique class inducing the given automorphism. -/
@[simp]
theorem normalizerQuotientMulAut_normalizerQuotientMulAutEquivOfIsPretransitive_symm_apply
    (φ : MulAut H) :
    H.normalizerQuotientMulAut (H.normalizerQuotientMulAutEquivOfIsPretransitive.symm φ) = φ := by
  rw [← normalizerQuotientMulAutEquivOfIsPretransitive_apply, MulEquiv.apply_symm_apply]

@[simp]
theorem normalizerQuotientMulAutEquivOfIsPretransitive_symm_apply
    (w : H.normalizerQuotient) :
    H.normalizerQuotientMulAutEquivOfIsPretransitive.symm (H.normalizerQuotientMulAut w) = w := by
  rw [← normalizerQuotientMulAutEquivOfIsPretransitive_apply, MulEquiv.symm_apply_apply]

end Abelian

section Cyclic

variable [IsCyclic H] {n : ℕ}

/-- The Weyl group of a transitive cyclic permutation group of order `n`, in unit
coordinates. For a full cycle of prime length `p` this gives the units of the prime field. -/
noncomputable def normalizerQuotientUnitsEquiv (hn : Nat.card H = n) :
    H.normalizerQuotient ≃* (ZMod n)ˣ := by
  subst n
  exact H.normalizerQuotientMulAutEquivOfIsPretransitive.trans (IsCyclic.mulAutMulEquiv H)

/-- At the natural cardinality, the coordinate is the unit of the conjugation automorphism,
including for infinite cyclic groups where the modulus is zero. -/
theorem normalizerQuotientUnitsEquiv_rfl_apply (w : H.normalizerQuotient) :
    H.normalizerQuotientUnitsEquiv rfl w =
      IsCyclic.mulAutMulEquiv H (H.normalizerQuotientMulAut w) := by
  rw [normalizerQuotientUnitsEquiv, MulEquiv.trans_apply,
    normalizerQuotientMulAutEquivOfIsPretransitive_apply]

/-- A unit acts by its own power under conjugation by the corresponding Weyl element. -/
@[simp]
theorem normalizerQuotientMulAut_normalizerQuotientUnitsEquiv_symm_apply [Finite H]
    (hn : Nat.card H = n) (c : (ZMod n)ˣ) (h : H) :
    H.normalizerQuotientMulAut ((H.normalizerQuotientUnitsEquiv hn).symm c) h =
      h ^ (c : ZMod n).val := by
  subst n
  rw [← normalizerQuotientMulAutEquivOfIsPretransitive_apply]
  simp only [normalizerQuotientUnitsEquiv, MulEquiv.symm_trans_apply,
    MulEquiv.apply_symm_apply, IsCyclic.mulAutMulEquiv_symm_apply]

/-- The coordinate of a normalizing permutation records its conjugation exponent. -/
theorem pow_val_normalizerQuotientUnitsEquiv_mk [Finite H] (hn : Nat.card H = n)
    (g : normalizer (H : Set (Perm Ω))) (h : H) :
    (h : Perm Ω) ^ (H.normalizerQuotientUnitsEquiv hn g : ZMod n).val =
      g * h * (g : Perm Ω)⁻¹ := by
  have he := H.normalizerQuotientMulAut_normalizerQuotientUnitsEquiv_symm_apply hn
    (H.normalizerQuotientUnitsEquiv hn g) h
  rw [MulEquiv.symm_apply_apply] at he
  rw [← Subgroup.coe_pow, ← he, coe_normalizerQuotientMulAut_mk_apply]

/-- A normalizing permutation has coordinate `c` exactly when it conjugates by the power `c`. -/
theorem normalizerQuotientUnitsEquiv_mk_eq_iff [Finite H] (hn : Nat.card H = n)
    (g : normalizer (H : Set (Perm Ω))) (c : (ZMod n)ˣ) :
    H.normalizerQuotientUnitsEquiv hn g = c ↔
      ∀ h : H, (g : Perm Ω) * h * (g : Perm Ω)⁻¹ = (h : Perm Ω) ^ (c : ZMod n).val := by
  constructor
  · rintro rfl h
    exact (H.pow_val_normalizerQuotientUnitsEquiv_mk hn g h).symm
  · intro hc
    apply (H.normalizerQuotientUnitsEquiv hn).symm.injective
    rw [MulEquiv.symm_apply_apply]
    apply H.normalizerQuotientMulAutEquivOfIsPretransitive.injective
    ext h : 1
    apply Subtype.ext
    simpa only [normalizerQuotientMulAutEquivOfIsPretransitive_apply,
      coe_normalizerQuotientMulAut_mk_apply,
      normalizerQuotientMulAut_normalizerQuotientUnitsEquiv_symm_apply, Subgroup.coe_pow] using hc h

end Cyclic

end Subgroup

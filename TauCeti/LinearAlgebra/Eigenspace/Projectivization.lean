/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Projectivization.Action
public import Mathlib.LinearAlgebra.Semisimple
import Mathlib.Algebra.Group.Pointwise.Set.Card
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Algebra.Group.Semiconj
import TauCeti.LinearAlgebra.Eigenspace.Finite
import TauCeti.LinearAlgebra.GeneralLinearGroup.Basic

/-!
# Eigenlines in projective space

The eigenlines of an endomorphism are the projective points whose representatives
are eigenvectors. For a nonscalar operator on a plane, each eigenvalue in the
ground field gives exactly one eigenline. Thus there are at most two eigenlines,
even when the characteristic polynomial does not split. A semisimple nonscalar operator on a plane
has no eigenline or exactly two, and an operator commuting with a nonscalar operator on a plane
preserves the eigenlines of the latter.

Conjugating an operator by `g` moves its eigenlines by `g`. So if an operator on a plane commutes
with its conjugate by `g`, then `g` permutes its eigenlines.
-/

public section

open Module Submodule
open scoped LinearAlgebra.Projectivization Pointwise

namespace Module.End

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {T : End K V}

/-- The lines contained in an eigenspace of `T`. -/
def eigenlines (T : End K V) : Set (ℙ K V) := {p | ∃ a : K, p.submodule ≤ T.eigenspace a}

/-- A projective point is an eigenline if and only if its line lies in an eigenspace. -/
theorem mem_eigenlines_iff {p : ℙ K V} :
    p ∈ T.eigenlines ↔ ∃ a : K, p.submodule ≤ T.eigenspace a := by
  rw [eigenlines, Set.mem_ofPred_eq]

/-- A vector represents an eigenline precisely when it is an eigenvector. -/
@[simp]
theorem mk_mem_eigenlines_iff {v : V} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ T.eigenlines ↔ ∃ a : K, T v = a • v := by
  simp only [mem_eigenlines_iff, Projectivization.submodule_mk,
    span_singleton_le_iff_mem, mem_eigenspace_iff]

/-- A point lies outside the eigenlines exactly when its representative and its image are
linearly independent. -/
theorem notMem_eigenlines_iff (p : ℙ K V) :
    p ∉ T.eigenlines ↔ LinearIndependent K ![p.rep, T p.rep] := by
  simp only [mem_eigenlines_iff, p.submodule_eq, span_singleton_le_iff_mem,
    mem_eigenspace_iff, LinearIndependent.pair_iff' p.rep_ne_zero, not_exists, ne_eq, eq_comm]

/-- An eigenspace of a plane operator containing a line equals that line unless the operator
is scalar multiplication by the given eigenvalue. -/
theorem eigenspace_eq_submodule_of_le (hV : finrank K V = 2) {a : K} (hT : T ≠ a • 1)
    {p : ℙ K V} (h : p.submodule ≤ T.eigenspace a) :
    T.eigenspace a = p.submodule := by
  have := Module.finite_of_finrank_eq_succ hV
  symm
  apply Submodule.eq_of_le_of_finrank_le h
  rw [p.finrank_submodule]
  apply Nat.le_of_lt_succ
  apply lt_of_lt_of_eq _ hV
  apply Submodule.finrank_lt
  intro htop
  apply hT
  ext x
  rw [LinearMap.smul_apply, one_apply_eq_self, ← mem_eigenspace_iff, htop]
  exact Submodule.mem_top

/-- For a nonscalar operator on a plane, the number of eigenlines is exactly
the number of distinct eigenvalues in the ground field. -/
theorem encard_eigenlines_eq_encard_spectrum (hV : finrank K V = 2)
    (hT : ∀ a : K, T ≠ a • 1) : T.eigenlines.encard = (spectrum K T).encard := by
  have := Module.finite_of_finrank_eq_succ hV
  have he : Projectivization.submodule '' T.eigenlines = T.eigenspace '' spectrum K T := by
    ext W
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨a, ha⟩ := mem_eigenlines_iff.mp hp
      refine ⟨a, ?_, eigenspace_eq_submodule_of_le hV (hT a) ha⟩
      rw [p.submodule_eq, span_singleton_le_iff_mem] at ha
      exact (hasEigenvalue_of_hasEigenvector ⟨ha, p.rep_ne_zero⟩).mem_spectrum
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨v, hv⟩ := (hasEigenvalue_iff_mem_spectrum.mpr ha).exists_hasEigenvector
      have h : (Projectivization.mk K v hv.2).submodule ≤ T.eigenspace a :=
        (span_singleton_le_iff_mem v _).mpr hv.1
      exact ⟨_, mem_eigenlines_iff.mpr ⟨a, h⟩, (eigenspace_eq_submodule_of_le hV (hT a) h).symm⟩
  have hi : Set.InjOn T.eigenspace (spectrum K T) := by
    intro a ha b _ hab
    obtain ⟨v, hv⟩ := (hasEigenvalue_iff_mem_spectrum.mpr ha).exists_hasEigenvector
    have hb : v ∈ T.eigenspace b := hab ▸ hv.1
    exact smul_left_injective K hv.2 (hv.apply_eq_smul.symm.trans (mem_eigenspace_iff.mp hb))
  rw [← Projectivization.submodule_injective.injOn.encard_image, he, hi.encard_image]

/-- A nonscalar operator on a plane has at most two eigenlines over the ground field. -/
theorem encard_eigenlines_le_two (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1) :
    T.eigenlines.encard ≤ 2 := by
  have := Module.finite_of_finrank_eq_succ hV
  rw [encard_eigenlines_eq_encard_spectrum hV hT, ← T.finite_spectrum.cast_ncard_eq]
  exact_mod_cast T.ncard_spectrum_le_finrank.trans_eq hV

/-- A nonscalar operator on a plane has finitely many eigenlines. -/
theorem finite_eigenlines (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1) :
    T.eigenlines.Finite :=
  Set.finite_of_encard_le_coe (k := 2) (encard_eigenlines_le_two hV hT)

/-- Every eigenline of a nonscalar operator `T` on a plane is an eigenline of each operator
commuting with `T`. -/
theorem eigenlines_subset_of_commute (hV : finrank K V = 2) (hT : ∀ a : K, T ≠ a • 1)
    {S : End K V} (h : Commute T S) : T.eigenlines ⊆ S.eigenlines := by
  intro p hp
  obtain ⟨a, ha⟩ := mem_eigenlines_iff.mp hp
  have he := eigenspace_eq_submodule_of_le hV (hT a) ha
  induction p using Projectivization.ind with | h v hv => ?_
  rw [Projectivization.submodule_mk] at ha he
  have hTv : T v = a • v := mem_eigenspace_iff.mp (ha (mem_span_singleton_self v))
  have hSv : S v ∈ T.eigenspace a := by
    rw [mem_eigenspace_iff, h.apply_apply, hTv, map_smul]
  rw [he, mem_span_singleton] at hSv
  exact (mk_mem_eigenlines_iff hv).mpr (hSv.imp fun _ ↦ Eq.symm)

/-- A semisimple operator on a plane with an eigenline has a second one: an invariant complement of
the first. -/
theorem IsSemisimple.exists_ne_mem_eigenlines (hs : T.IsSemisimple) (hV : finrank K V = 2)
    {p : ℙ K V} (hp : p ∈ T.eigenlines) : ∃ q ∈ T.eigenlines, q ≠ p := by
  have := Module.finite_of_finrank_eq_succ hV
  obtain ⟨a, ha⟩ := mem_eigenlines_iff.mp hp
  obtain ⟨W, hW, hc⟩ := isSemisimple_iff.mp hs p.submodule fun v hv ↦ by
    rw [mem_comap, mem_eigenspace_iff.mp (ha hv)]
    exact smul_mem _ a hv
  have hW1 : finrank K W = 1 := by
    have hadd := finrank_add_eq_of_isCompl hc
    rw [p.finrank_submodule, hV] at hadd
    omega
  obtain ⟨⟨v, hvW⟩, hv, hspan⟩ := finrank_eq_one_iff'.mp hW1
  have hv0 : v ≠ 0 := fun h ↦ hv (Subtype.ext h)
  refine ⟨.mk K v hv0, (mk_mem_eigenlines_iff hv0).mpr ?_, ?_⟩
  · obtain ⟨c, h⟩ := hspan ⟨T v, hW hvW⟩
    exact ⟨c, by simpa using (congrArg Subtype.val h).symm⟩
  · rintro rfl
    refine hv0 (disjoint_def.mp hc.disjoint v ?_ hvW)
    rw [Projectivization.submodule_mk]
    exact mem_span_singleton_self v

/-- A semisimple nonscalar operator on a plane with an eigenline has exactly two eigenlines. -/
theorem IsSemisimple.ncard_eigenlines_eq_two (hs : T.IsSemisimple) (hV : finrank K V = 2)
    (hT : ∀ a : K, T ≠ a • 1) (hne : T.eigenlines.Nonempty) : T.eigenlines.ncard = 2 := by
  have hfin := finite_eigenlines hV hT
  obtain ⟨p, hp⟩ := hne
  obtain ⟨q, hq, hqp⟩ := hs.exists_ne_mem_eigenlines hV hp
  refine le_antisymm ?_ ((Set.one_lt_ncard hfin).mpr ⟨q, hq, p, hp, hqp⟩)
  have hle := encard_eigenlines_le_two hV hT
  rw [← hfin.cast_ncard_eq] at hle
  exact_mod_cast hle

/-- An operator with a non-eigenline cannot be scalar. -/
theorem ne_smul_one_of_notMem_eigenlines {p : ℙ K V} (hp : p ∉ T.eigenlines) :
    ∀ a : K, T ≠ a • 1 := by
  intro a ha
  refine hp (mem_eigenlines_iff.mpr ⟨a, fun x _ ↦ mem_eigenspace_iff.mpr ?_⟩)
  rw [ha, LinearMap.smul_apply, one_apply_eq_self]

/-! ### Conjugation -/

/-- Conjugating an operator by `g` moves its eigenlines by `g`. -/
@[simp]
theorem smul_mem_eigenlines_conj_iff (g : (End K V)ˣ) {p : ℙ K V} :
    g • p ∈ eigenlines (g * T * ↑g⁻¹ : End K V) ↔ p ∈ T.eigenlines := by
  induction p using Projectivization.ind with | h v hv => ?_
  have hinj : Function.Injective (g : End K V) := ((End.isUnit_iff _).mp g.isUnit).injective
  simp only [Projectivization.smul_mk, mk_mem_eigenlines_iff, Units.smul_def, Module.End.smul_def,
    mul_apply_eq_comp, units_inv_apply_apply, ← map_smul, hinj.eq_iff]

/-- The eigenlines of `g * T * g⁻¹` are the images under `g` of the eigenlines of `T`. -/
theorem eigenlines_conj (g : (End K V)ˣ) :
    eigenlines (g * T * ↑g⁻¹ : End K V) = g • T.eigenlines := by
  ext p
  rw [Set.mem_smul_set_iff_inv_smul_mem, ← smul_mem_eigenlines_conj_iff (T := T) g, smul_inv_smul]

/-- If an operator `T` on a plane commutes with its conjugate `g * T * g⁻¹`, then `g` permutes the
eigenlines of `T`. -/
theorem smul_eigenlines_eq_of_commute_conj (hV : finrank K V = 2)
    {g : (End K V)ˣ} (h : Commute T (g * T * ↑g⁻¹)) : g • T.eigenlines = T.eigenlines := by
  by_cases hT : ∃ a : K, T = a • 1
  · -- A scalar operator equals its conjugates.
    obtain ⟨a, rfl⟩ := hT
    rw [← eigenlines_conj, mul_smul_comm, mul_one, smul_mul_assoc, Units.mul_inv]
  rw [not_exists] at hT
  have hsub := eigenlines_subset_of_commute hV hT h
  rw [eigenlines_conj] at hsub
  exact (Set.eq_of_subset_of_ncard_le hsub (Set.ncard_smul_set g _).le
    (finite_eigenlines hV hT).smul_set).symm

end Module.End

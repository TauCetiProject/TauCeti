/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Commutator.Basic
public import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Noncentral
import TauCeti.GroupTheory.Commutator.Basic
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Congruence.Kernel
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Quasisimple
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.SerreSubgroup.Transition
import TauCeti.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic

/-!
# Centrality of the rank-two congruence defect

Let `A` be a domain with finite quotients and a unit of infinite order, and let `F` be its fraction
field. For an ideal `I` of `A` the principal congruence subgroup `Γ₂(I)` contains Serre's relative
elementary subgroup `Eˢ(A, I)`, and the quotient `Γ₂(I) / Eˢ(A, I)` measures the failure of the
congruence subgroup property at level `I`. This file shows that this quotient is central in
`SL₂(A) / Eˢ(A, I)` for every `I`, in the form `⁅SL₂(A), Γ₂(I)⁆ ≤ Eˢ(A, I)`, as soon as one
noncentral matrix `g₀` centralizes these quotients in the limit: for every `I ≠ 0` there is
`J ≠ 0` with `⁅g₀, Γ₂(J)⁆ ⊆ Eˢ(A, I)`.

The proof is Serre's. Conjugation by a matrix of `SL₂(F)` carries deep levels into any given level,
both for principal congruence subgroups and for the subgroups `Eˢ(A, I)`. Hence the matrices of
`SL₂(F)` that centralize the quotients in the limit form a normal subgroup of `SL₂(F)`. It contains
the noncentral matrix `g₀`, so it is all of `SL₂(F)`, which is quasisimple. The statement at a fixed
level `I` follows since `Γ₂(I) = Eˢ(A, I) Γ₂(J)` for `0 ≠ J ≤ I`.

## Main results

* `Ideal.commutator_top_ker_map_quotientMk_le_serreElementarySubgroup`: the centrality theorem.
* `Ideal.map_mk'_ker_map_quotientMk_le_center_iff`: the commutator form of centrality is equivalent
  to centrality of the image of `Γ₂(I)` in `SL₂(A) / Eˢ(A, I)`.

## References

* J.-P. Serre, *Le problème des groupes de congruence pour SL2*, Ann. of Math. (2) 92 (1970),
  489–527, Lemma 5 and Proposition 4, pp. 496–497.
-/

public section

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup
open scoped commutatorElement

namespace Ideal

/-- The principal congruence subgroup of level `I` has central image modulo Serre's relative
elementary subgroup exactly when its commutators with `SL₂(A)` lie in the latter. -/
theorem map_mk'_ker_map_quotientMk_le_center_iff {A : Type*} [CommRing A] {I : Ideal A} :
    (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker.map
        (QuotientGroup.mk' I.serreElementarySubgroup) ≤
          Subgroup.center (SpecialLinearGroup (Fin 2) A ⧸ I.serreElementarySubgroup) ↔
      ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
        (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup := by
  rw [TauCeti.commutator_le_iff_map_mk'_eq_bot,
    Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective _),
    Subgroup.commutator_top_left_eq_bot_iff_le_center]

variable {A : Type*} [CommRing A] [Ring.HasFiniteQuotients A]

/-- The matrices of `SL₂(F)` that commute, modulo every `Eˢ(A, I)` with `I ≠ 0`, with some
principal congruence subgroup of nonzero level depending on `I`. -/
private def asymptoticCentralizer (F : Type*) [Field F] [Algebra A F] [IsFractionRing A F]
    {u : Aˣ} (hu : ¬ IsOfFinOrder u) : Subgroup (SpecialLinearGroup (Fin 2) F) where
  carrier := {g | ∀ I : Ideal A, I ≠ ⊥ → ∃ J : Ideal A, J ≠ ⊥ ∧
    ∀ x ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker,
      ⁅g, SpecialLinearGroup.map (algebraMap A F) x⁆ ∈
        I.serreElementarySubgroup.map (SpecialLinearGroup.map (algebraMap A F))}
  one_mem' I hI := ⟨I, hI, fun x _ ↦ by simp [one_mem]⟩
  mul_mem' {g h} hg hh I hI := by
    -- `⁅g h, x⁆ = g ⁅h, x⁆ g⁻¹ ⁅g, x⁆`
    obtain ⟨I', hI', hconj⟩ := exists_forall_map_eq_conj_map_serreElementarySubgroup hu g hI
    obtain ⟨J, hJ, hgJ⟩ := hg I hI
    obtain ⟨J', hJ', hhJ⟩ := hh I' hI'
    have := (IsFractionRing.injective A F).isDomain
    refine ⟨J' ⊓ J, inf_ne_bot_of_ne_bot hJ' hJ, fun x hx ↦ ?_⟩
    obtain ⟨z, hz, hzx⟩ := hhJ x (ker_map_quotientMk_mono inf_le_left hx)
    obtain ⟨y, hy, hyz⟩ := hconj z hz
    have h₁ := mul_mem (Subgroup.mem_map_of_mem _ hy)
      (hgJ x (ker_map_quotientMk_mono inf_le_right hx))
    rw [hyz, hzx] at h₁
    convert h₁ using 1
    simp only [commutatorElement_def]
    group
  inv_mem' {g} hg I hI := by
    -- `⁅g⁻¹, x⁆ = g⁻¹ ⁅g, x⁆⁻¹ g`
    obtain ⟨I', hI', hconj⟩ := exists_forall_map_eq_conj_map_serreElementarySubgroup hu g⁻¹ hI
    obtain ⟨J, hJ, hgJ⟩ := hg I' hI'
    refine ⟨J, hJ, fun x hx ↦ ?_⟩
    obtain ⟨z, hz, hzx⟩ := hgJ x hx
    obtain ⟨y, hy, hyz⟩ := hconj z⁻¹ (inv_mem hz)
    refine ⟨y, hy, ?_⟩
    rw [hyz, map_inv, hzx]
    simp only [commutatorElement_def]
    group

/-- The matrices centralizing the congruence defects in the limit form a normal subgroup. -/
private theorem normal_asymptoticCentralizer (F : Type*) [Field F] [Algebra A F]
    [IsFractionRing A F] {u : Aˣ} (hu : ¬ IsOfFinOrder u) :
    (asymptoticCentralizer (A := A) F hu).Normal where
  conj_mem g hg k I hI := by
    -- `⁅k g k⁻¹, x⁆ = k ⁅g, k⁻¹ x k⁆ k⁻¹`
    obtain ⟨I', hI', hconj⟩ := exists_forall_map_eq_conj_map_serreElementarySubgroup hu k hI
    obtain ⟨J', hJ', hgJ⟩ := hg I' hI'
    obtain ⟨J, hJ, hJconj⟩ := exists_forall_map_eq_conj_map k⁻¹ hJ'
    refine ⟨J, hJ, fun x hx ↦ ?_⟩
    obtain ⟨x', hx', hxx'⟩ := hJconj x hx
    obtain ⟨z, hz, hzx⟩ := hgJ x' hx'
    obtain ⟨y, hy, hyz⟩ := hconj z hz
    refine ⟨y, hy, ?_⟩
    rw [hyz, hzx, hxx']
    simp only [commutatorElement_def]
    group

/-- **Centrality of the rank-two congruence defect** (Serre). Let `A` be a commutative ring
with finite quotients and a unit of infinite order; such a ring is a domain. Suppose that some
noncentral `g₀ ∈ SL₂(A)` satisfies: for every nonzero ideal `I` there is a nonzero ideal `J` such
that the commutators of `g₀` with the principal congruence subgroup of level `J` lie in `Eˢ(A, I)`.
Then, for every ideal `I`, the principal congruence subgroup of level `I` is central in `SL₂(A)`
modulo `Eˢ(A, I)`. -/
theorem commutator_top_ker_map_quotientMk_le_serreElementarySubgroup {u : Aˣ}
    (hu : ¬ IsOfFinOrder u) {g₀ : SpecialLinearGroup (Fin 2) A}
    (hg₀ : g₀ ∉ Subgroup.center (SpecialLinearGroup (Fin 2) A))
    (h : ∀ I : Ideal A, I ≠ ⊥ → ∃ J : Ideal A, J ≠ ⊥ ∧
      ∀ x ∈ (SpecialLinearGroup.map (Ideal.Quotient.mk J)).ker,
        ⁅g₀, x⁆ ∈ I.serreElementarySubgroup)
    (I : Ideal A) :
    ⁅(⊤ : Subgroup (SpecialLinearGroup (Fin 2) A)),
      (SpecialLinearGroup.map (Ideal.Quotient.mk I)).ker⁆ ≤ I.serreElementarySubgroup := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · simp
  have : Infinite A := by
    by_contra hA
    have := not_infinite_iff_finite.1 hA
    exact hu (isOfFinOrder_of_finite u)
  have := Ring.HasFiniteQuotients.isDomain_of_infinite A
  let F := FractionRing A
  set φ := SpecialLinearGroup.map (n := Fin 2) (algebraMap A F)
  have hinj : Function.Injective φ :=
    SpecialLinearGroup.map_injective (IsFractionRing.injective A F)
  have : Infinite F := .of_injective _ (IsFractionRing.injective A F)
  have hmem : φ g₀ ∈ asymptoticCentralizer (A := A) F hu := fun I hI ↦ by
    obtain ⟨J, hJ, hx⟩ := h I hI
    refine ⟨J, hJ, fun x hxJ ↦ ⟨_, hx x hxJ, ?_⟩⟩
    rw [map_commutatorElement]
  have htop : asymptoticCentralizer (A := A) F hu = ⊤ := by
    by_contra hne
    refine hg₀ (Subgroup.mem_center_iff.2 fun g ↦ hinj ?_)
    have := isQuasisimple_of_infinite.le_center_of_normal (normal_asymptoticCentralizer F hu) hne
      hmem
    simpa using Subgroup.mem_center_iff.1 this (φ g)
  refine Subgroup.commutator_le.2 fun g _ x hx ↦ ?_
  obtain ⟨J, hJ, hgJ⟩ := (htop ▸ Subgroup.mem_top (φ g) : φ g ∈ asymptoticCentralizer F hu) I hI
  rw [← serreElementarySubgroup_sup_ker_map_quotientMk (inf_ne_bot_of_ne_bot hI hJ) inf_le_left,
    Subgroup.mem_sup_of_normal_left] at hx
  obtain ⟨e, he, y, hy, rfl⟩ := hx
  obtain ⟨z, hz, hzy⟩ := hgJ y (ker_map_quotientMk_mono inf_le_right hy)
  rw [← map_commutatorElement] at hzy
  have hgy : ⁅g, y⁆ ∈ I.serreElementarySubgroup := hinj hzy ▸ hz
  have hfac : ⁅g, e * y⁆ = g * e * g⁻¹ * ⁅g, y⁆ * e⁻¹ := by
    simp only [commutatorElement_def]
    group
  rw [hfac]
  exact mul_mem (mul_mem (I.normal_serreElementarySubgroup.conj_mem e he g) hgy) (inv_mem he)

end Ideal

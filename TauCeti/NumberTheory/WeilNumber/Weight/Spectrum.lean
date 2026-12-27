/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.WeilNumber.Embedding
public import TauCeti.NumberTheory.WeilNumber.Pure

import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Polynomial.SmallDegreeVieta
import TauCeti.Algebra.Polynomial.Splits
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.LinearAlgebra.Charpoly.Inverse
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal

/-!
# Real weights of a linear endomorphism

For an embedding `ι : Ω →+* ℂ` of a splitting field of the characteristic polynomial,
`ι.iotaWeights q F` collects the distinct real weights of the eigenvalues of `F`.
One can compute the set in any larger field with a compatible embedding, even after
extending the coefficient ring. The transport result also holds with multiplicities.

We express purity as in `TauCeti.NumberTheory.WeilNumber.Power`, by requiring
`IsIotaPure ι q β` of every characteristic root. Over a coefficient field this amounts to
invertibility and containment of the weight set in `{β}`. Both qualifications matter.
The zero space has no weights, and a zero eigenvalue contributes the numerical weight zero
but fails purity.

See P. Deligne, *La conjecture de Weil. II*, §1.2, Variante (1.2.4) and (1.2.6).
-/

public section

open Module Polynomial

namespace TauCeti

section FiniteFree

variable {K V Ω : Type*} [CommRing K] [AddCommGroup V] [Module K V] [Module.Free K V]
  [Module.Finite K V] [Field Ω] [Algebra K Ω] {ι : Ω →+* ℂ} {q β : ℝ} {F : End K V}

/-- The distinct numerical `ι`-weights of the characteristic roots of `F` in `Ω`.
Take a splitting field to see all the weights. -/
noncomputable def _root_.RingHom.iotaWeights (ι : Ω →+* ℂ) (q : ℝ) (F : End K V) : Finset ℝ :=
  ((F.charpoly.aroots Ω).map (iotaWeight ι q)).toFinset

theorem iotaWeights_def :
    ι.iotaWeights q F = ((F.charpoly.aroots Ω).map (iotaWeight ι q)).toFinset := (rfl)

@[simp]
theorem mem_iotaWeights_iff :
    β ∈ ι.iotaWeights q F ↔ ∃ α ∈ F.charpoly.aroots Ω, iotaWeight ι q α = β := by
  rw [iotaWeights_def, Multiset.mem_toFinset, Multiset.mem_map]

/-- The zero space has no weights. -/
@[simp]
theorem iotaWeights_of_subsingleton [Subsingleton V] : ι.iotaWeights q F = ∅ := by
  simp [iotaWeights_def, LinearMap.charpoly_eq_one_of_subsingleton]

/-- Over a splitting field the weight set detects whether the space is nonzero. -/
theorem _root_.Polynomial.Splits.iotaWeights_nonempty_iff
    (hs : (F.charpoly.map (algebraMap K Ω)).Splits) :
    (ι.iotaWeights q F).Nonempty ↔ Nontrivial V := by
  have := (algebraMap K Ω).domain_nontrivial
  have hc : (F.charpoly.aroots Ω).card = finrank K V := by
    rw [hs.card_aroots_eq_natDegree_of_leadingCoeff_ne_zero
      (by simp [F.charpoly_monic.leadingCoeff]),
      LinearMap.charpoly_natDegree]
  rw [← finrank_pos_iff_of_free K V, ← hc, Multiset.card_pos_iff_exists_mem]
  simp [Finset.Nonempty]

section BaseChange

variable {Ω' : Type*} [Field Ω'] [Algebra K Ω'] {ι' : Ω' →+* ℂ}

/-- Extension of coefficients preserves the multiset of real weights when the embedding
of the original splitting field is the restriction of the new embedding. -/
theorem map_iotaWeight_aroots_charpoly_baseChange (L : Type*) [CommRing L] [Algebra K L]
    [Algebra L Ω'] [IsScalarTower K L Ω'] (σ : Ω →ₐ[K] Ω')
    (hs : (F.charpoly.map (algebraMap K Ω)).Splits) :
    ((F.baseChange L).charpoly.aroots Ω').map (iotaWeight ι' q) =
      (F.charpoly.aroots Ω).map (iotaWeight (ι'.comp σ.toRingHom) q) := by
  rw [LinearMap.charpoly_baseChange, aroots_map, ← hs.map_aroots_algHom σ, Multiset.map_map]
  exact Multiset.map_congr rfl fun α _ ↦ (iotaWeight_comp σ.toRingHom q α).symm

variable {L : Type*} [CommRing L] [Algebra K L] [Algebra L Ω'] [IsScalarTower K L Ω']

/-- The weight set is independent of the compatible choice of splitting field after
extending coefficients. -/
theorem _root_.AlgHom.iotaWeights_baseChange (σ : Ω →ₐ[K] Ω')
    (hs : (F.charpoly.map (algebraMap K Ω)).Splits) :
    ι'.iotaWeights q (F.baseChange L) = (ι'.comp σ.toRingHom).iotaWeights q F := by
  rw [iotaWeights_def, iotaWeights_def, map_iotaWeight_aroots_charpoly_baseChange L σ hs]

/-- Real purity is preserved and reflected by coefficient extension with compatible
complex embeddings of the splitting fields. -/
theorem _root_.AlgHom.forall_isIotaPure_aroots_charpoly_baseChange_iff (σ : Ω →ₐ[K] Ω')
    (hs : (F.charpoly.map (algebraMap K Ω)).Splits) :
    (∀ α ∈ (F.baseChange L).charpoly.aroots Ω', IsIotaPure ι' q β α) ↔
      ∀ α ∈ F.charpoly.aroots Ω, IsIotaPure (ι'.comp σ.toRingHom) q β α := by
  rw [LinearMap.charpoly_baseChange, aroots_map, ← hs.map_aroots_algHom σ,
    Multiset.forall_mem_map_iff]
  simp only [isIotaPure_comp_iff, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]

end BaseChange

end FiniteFree

variable {K V Ω : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [Field Ω] [Algebra K Ω] {ι : Ω →+* ℂ} {q β : ℝ} {F : End K V}

/-- All characteristic roots in `Ω` are pure of weight `β` exactly when `F` is invertible
and every weight visible in `Ω` equals `β`. This tests purity when `Ω` is a splitting field. -/
theorem forall_isIotaPure_aroots_charpoly_iff :
    (∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q β α) ↔
      IsUnit F ∧ ι.iotaWeights q F ⊆ {β} := by
  constructor
  · intro h
    refine ⟨?_, fun γ hγ ↦ ?_⟩
    · rw [← LinearMap.isUnit_baseChange_iff K V (A := Ω), LinearMap.isUnit_iff_isUnit_det,
        isUnit_iff_ne_zero]
      apply ((LinearMap.not_hasEigenvalue_zero_tfae (F.baseChange Ω)).out 1 4).mp
      rw [End.hasEigenvalue_baseChange_iff]
      exact fun h0 ↦ (h 0 h0).ne_zero rfl
    · obtain ⟨α, hα, rfl⟩ := mem_iotaWeights_iff.mp hγ
      exact Finset.mem_singleton.mpr (h α hα).iotaWeight_eq
  · rintro ⟨hF, h⟩ α hα
    exact ⟨fun e ↦ LinearMap.zero_notMem_aroots_charpoly hF Ω (e ▸ hα),
      Finset.mem_singleton.mp (h (mem_iotaWeights_iff.mpr ⟨α, hα, rfl⟩))⟩

/-- Integer purity gives real purity at every complex embedding, even if only some
characteristic roots are defined over `Ω`. -/
theorem IsPure.forall_isIotaPure_aroots_charpoly [Algebra ℚ K] {n : ℤ}
    (h : IsPure q n F) (ι : Ω →+* ℂ) :
    ∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q n α := by
  have := ι.charZero
  exact fun _ hα ↦ (h.isWeilNumber_of_mem_aroots hα).isIotaPure ι

/- An automorphism over the coefficient ring permutes the roots with multiplicity. -/
example [IsAlgClosed Ω] (σ : Ω ≃ₐ[K] Ω) :
    (F.charpoly.aroots Ω).map σ = F.charpoly.aroots Ω :=
  (IsAlgClosed.splits _).map_aroots_algHom σ.toAlgHom

/- The zero space is pure of every real weight. -/
example [Subsingleton V] : ∀ α ∈ F.charpoly.aroots Ω, IsIotaPure ι q β α := by
  simp [LinearMap.charpoly_eq_one_of_subsingleton]

/- For the weight-one example in WeilNumber.Pure, the rational roots miss both
eigenvalues. In an algebraic closure these are the two square roots of -q. -/
example {q : ℚ} (hq : 1 < q) (ι : ℚ →+* ℂ) :
    let G := Matrix.toLin' !![0, -q; 1, 0]
    ι.iotaWeights q G = ∅ ∧
      ∃ z : AlgebraicClosure ℚ, z ^ 2 = -↑q ∧ G.charpoly.aroots (AlgebraicClosure ℚ) = {z, -z} := by
  intro G
  have hp : G.charpoly = X ^ 2 + C q := by
    simp [G, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin, Matrix.charpoly_fin_two]
  rw [iotaWeights_def, hp]
  constructor
  · suffices (X ^ 2 + C q).aroots ℚ = 0 by simp [this]
    apply Multiset.eq_zero_of_forall_notMem
    intro a ha
    rw [mem_aroots'] at ha
    have he := ha.2
    simp at he
    nlinarith [sq_nonneg a]
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-(q : AlgebraicClosure ℚ)) zero_lt_two
    refine ⟨z, hz, ?_⟩
    simpa using (aroots_quadratic_eq_pair_iff_of_ne_zero' (a := (1 : ℚ)) (b := 0) (c := q)
      (x1 := z) (x2 := -z) (by simp)).mpr (by simp [← sq, hz, eq_ratCast])

/- The eigenvalues of a diagonal matrix can have different weights. -/
example {q : ℚ} (hq : 1 < q) (ι : ℚ →+* ℂ) :
    ι.iotaWeights q (Matrix.toLin' (Matrix.diagonal ![1, q])) = {0, 2} := by
  rw [iotaWeights_def, Matrix.toLin'_apply', Matrix.charpoly_mulVecLin,
    aroots_def, Algebra.algebraMap_self, Polynomial.map_id, Matrix.roots_charpoly_diagonal]
  have h : iotaWeight ι q q = 2 := by
    simpa only [Rat.cast_id] using iotaWeight_ratCast_self (ι := ι) (zero_lt_one.trans hq) hq.ne'
  simp [Finset.univ_fin2, h]

/- The zero eigenvalue has numerical weight zero with multiplicity one on a line. -/
example (ι : ℚ →+* ℂ) :
    ((0 : End ℚ ℚ).charpoly.aroots ℚ).map (iotaWeight ι q) = {0} := by
  simp [LinearMap.charpoly_zero]

/- The zero map on a line keeps its numerical weight under scaling by 2. -/
example (ι : ℚ →+* ℂ) :
    ι.iotaWeights 2 ((2 : ℚ) • (0 : End ℚ ℚ)) ≠
      (ι.iotaWeights 2 (0 : End ℚ ℚ)).image (fun β ↦ iotaWeight ι 2 2 + β) := by
  have h : iotaWeight ι 2 2 = 2 := by
    simpa using iotaWeight_ratCast_self (ι := ι) (q := 2) (by norm_num) (by norm_num)
  norm_num [iotaWeights_def, LinearMap.charpoly_zero, h]

end TauCeti

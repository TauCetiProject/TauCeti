/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.NumberTheory.NumberField.Enumeration.T2
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.FieldTheory.PrimitiveElement
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.NumberTheory.NumberField.Enumeration.CoeffBound

/-!
# Relative polynomial candidates for number field enumeration

For a polynomial over `𝓞 F`, the relative `T₂` norm sums `‖α‖ ^ 2` over the roots `α` of each
complex image of the polynomial, counted with multiplicity. The sum runs over all embeddings
`F →+* ℂ`, including both members of each complex conjugate pair. For monic polynomials of
fixed degree, a bound on the relative `T₂` norm bounds every conjugate of each coefficient,
leaving only finitely many choices per coefficient.

* `TauCeti.NumberField.relCandidates_finite` gives finiteness for any fixed relative degree
  and real bound, as needed for the relative Hunter construction.
* `NumberField.RingOfIntegers.minpoly_mem_relCandidates_iff` characterizes full-degree
  membership by generation and a bound on the sum of squared norms over the extension.
-/

public section

open NumberField Polynomial

variable {F : Type*} [Field F] [NumberField F]

namespace TauCeti.NumberField

/-- Monic relative polynomials of degree `r` with relative `T₂` norm at most `B`. -/
def relCandidates (F : Type*) [Field F] [_root_.NumberField F] (r : ℕ) (B : ℝ) :
    Set (𝓞 F)[X] :=
  {P | P.Monic ∧ P.natDegree = r ∧ P.relT2 ≤ B}

@[simp]
theorem mem_relCandidates {r : ℕ} {B : ℝ} {P : (𝓞 F)[X]} :
    P ∈ relCandidates F r B ↔ P.Monic ∧ P.natDegree = r ∧ P.relT2 ≤ B :=
  Iff.rfl

variable (F)

theorem relCandidates_mono (r : ℕ) : Monotone (relCandidates F r) :=
  fun _ _ h _ hP ↦ ⟨hP.1, hP.2.1, hP.2.2.trans h⟩

theorem relCandidates_eq_empty_of_neg {B : ℝ} (hB : B < 0) (r : ℕ) :
    relCandidates F r B = ∅ :=
  Set.eq_empty_of_forall_notMem fun P hP ↦ (hB.trans_le P.relT2_nonneg).not_ge hP.2.2

theorem relCandidates_zero {B : ℝ} (hB : 0 ≤ B) : relCandidates F 0 B = {1} := by
  ext P
  simp only [mem_relCandidates, Set.mem_singleton_iff]
  refine ⟨fun h ↦ eq_one_of_monic_natDegree_zero h.1 h.2.1, ?_⟩
  rintro rfl
  exact ⟨monic_one, natDegree_one, by rwa [relT2_one]⟩

/-- For any fixed degree and bound there are only finitely many relative candidates. -/
theorem relCandidates_finite (r : ℕ) (B : ℝ) : (relCandidates F r B).Finite := by
  let bound (k : ℕ) := (r.choose k : ℝ) * (B / r) ^ ((k : ℝ) / 2)
  let box (i : Fin r) := {a : 𝓞 F | ∀ τ : F →+* ℂ, ‖τ a‖ ≤ bound (r - i.val)}
  have hbox (i : Fin r) : (box i).Finite := by
    refine Set.Finite.of_finite_image (f := ((↑) : 𝓞 F → F)) ?_ Subtype.val_injective.injOn
    exact (Embeddings.finite_of_norm_le F ℂ (bound (r - i.val))).subset
      (Set.image_subset_iff.mpr fun a ha ↦ ⟨a.isIntegral_coe, ha⟩)
  apply (TauCeti.Polynomial.finite_setOf_monic_natDegree_eq_coeff_mem_pi r hbox).subset
  rintro P ⟨hm, hd, hB⟩
  refine ⟨hm, hd, fun i τ ↦ ?_⟩
  have h := hm.norm_coeff_le_choose_mul_relT2_rpow τ hd (Nat.sub_le r i.val)
  rw [Nat.sub_sub_self i.isLt.le] at h
  refine h.trans ?_
  dsimp only [bound]
  have h₀ := P.relT2_nonneg
  gcongr

end TauCeti.NumberField

namespace NumberField.RingOfIntegers

open Module IntermediateField

variable {K : Type*} [Field K] [NumberField K] [Algebra F K]

/-- At the full relative degree, candidate membership for a minimal polynomial is equivalent
to generation of the extension and the bound on the sum over all embeddings of `K`. -/
theorem minpoly_mem_relCandidates_iff (θ : 𝓞 K) {B : ℝ} :
    minpoly (𝓞 F) θ ∈ TauCeti.NumberField.relCandidates F (finrank F K) B ↔
      F⟮(θ : K)⟯ = ⊤ ∧ ∑ σ : K →+* ℂ, ‖σ θ‖ ^ 2 ≤ B := by
  have hi : IsIntegral (𝓞 F) θ := θ.isIntegral.tower_top
  have hdeg : F⟮(θ : K)⟯ = ⊤ ↔ (minpoly (𝓞 F) θ).natDegree = finrank F K := by
    have hm : minpoly F (θ : K) = (minpoly (𝓞 F) θ).map (algebraMap (𝓞 F) F) :=
      minpoly.isIntegrallyClosed_eq_field_fractions F K hi
    rw [Field.primitive_element_iff_minpoly_natDegree_eq, hm, (minpoly.monic hi).natDegree_map]
  rw [TauCeti.NumberField.mem_relCandidates, and_iff_right (minpoly.monic hi), ← hdeg]
  refine and_congr_right fun h ↦ ?_
  rw [θ.sum_norm_sq_embeddings_eq_finrank_mul_relT2 F, h, IntermediateField.finrank_top,
    Nat.cast_one, one_mul]

end NumberField.RingOfIntegers

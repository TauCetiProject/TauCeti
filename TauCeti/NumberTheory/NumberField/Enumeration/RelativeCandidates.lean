/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import TauCeti.NumberTheory.NumberField.Enumeration.T2
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.RingTheory.AlgebraTower
import TauCeti.Algebra.Polynomial.Card.BoundedCoeff
import TauCeti.FieldTheory.Minpoly.SumAlgHom
import TauCeti.NumberTheory.NumberField.Enumeration.CoeffBound

/-!
# Relative polynomial candidates for number field enumeration

To enumerate extensions of a number field `F`, measure a polynomial over `𝓞 F` by summing
its root norm over all complex embeddings of `F`. This counts both members of each complex
conjugate pair. A bound on this sum controls each conjugate of each coefficient, so
`NumberField.Embeddings.finite_of_norm_le` gives finitely many choices per coefficient.

* `Polynomial.relT2` is this sum, agreeing with `Polynomial.t2` over the rationals.
* `TauCeti.NumberField.relCandidates_finite` gives finiteness for any fixed relative degree
  and real bound, as needed for the relative Hunter construction.
* `NumberField.RingOfIntegers.minpoly_mem_relCandidates_iff` characterizes full-degree
  membership by generation and a bound on the sum of squared norms over the extension.
  The multiplicity formula uses `TauCeti.sum_algHom_apply_eq_finrank_nsmul_sum_map_aroots`
  separately over each embedding of the base.
-/

public section

open NumberField Polynomial

variable {F : Type*} [Field F] [NumberField F]

namespace Polynomial

/-- The sum of the root norms of the complex images of a polynomial over `𝓞 F`. -/
noncomputable def relT2 (P : (𝓞 F)[X]) : ℝ :=
  ∑ τ : F →+* ℂ, complexT2 (P.map (τ.comp (algebraMap (𝓞 F) F)))

theorem relT2_def (P : (𝓞 F)[X]) :
    P.relT2 = ∑ τ : F →+* ℂ, complexT2 (P.map (τ.comp (algebraMap (𝓞 F) F))) :=
  (rfl)

theorem relT2_nonneg (P : (𝓞 F)[X]) : 0 ≤ P.relT2 :=
  Finset.sum_nonneg fun _ _ ↦ complexT2_nonneg _

theorem complexT2_map_le_relT2 (P : (𝓞 F)[X]) (τ : F →+* ℂ) :
    complexT2 (P.map (τ.comp (algebraMap (𝓞 F) F))) ≤ P.relT2 := by
  rw [relT2_def]
  exact Finset.single_le_sum (f := fun σ : F →+* ℂ ↦
    complexT2 (P.map (σ.comp (algebraMap (𝓞 F) F)))) (fun _ _ ↦ complexT2_nonneg _)
    (Finset.mem_univ τ)

@[simp]
theorem relT2_C (a : 𝓞 F) : (C a).relT2 = 0 := by simp [relT2_def]

@[simp]
theorem relT2_zero : (0 : (𝓞 F)[X]).relT2 = 0 := by simp [relT2_def]

@[simp]
theorem relT2_one : (1 : (𝓞 F)[X]).relT2 = 0 := by simp [relT2_def]

@[simp]
theorem relT2_X : (X : (𝓞 F)[X]).relT2 = 0 := by simp [relT2_def]

/-- Root norms add under multiplication of nonzero polynomials. -/
theorem relT2_mul {P Q : (𝓞 F)[X]} (hP : P ≠ 0) (hQ : Q ≠ 0) :
    (P * Q).relT2 = P.relT2 + Q.relT2 := by
  simp only [relT2_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hi := τ.injective.comp (IsFractionRing.injective (𝓞 F) F)
  rw [Polynomial.map_mul]
  exact complexT2_mul ((Polynomial.map_ne_zero_iff hi).mpr hP)
    ((Polynomial.map_ne_zero_iff hi).mpr hQ)

/-- Over the rationals the unique embedding gives the integer polynomial root norm. -/
theorem relT2_rat (P : (𝓞 ℚ)[X]) :
    P.relT2 = (P.map Rat.ringOfIntegersEquiv.toRingHom).t2 := by
  rw [relT2_def, Fintype.sum_subsingleton _ (algebraMap ℚ ℂ),
    ← complexT2_map_intCast, Polynomial.map_map]
  congr 2
  ext a
  simp [← Rat.ringOfIntegersEquiv_apply_coe]

/-- The relative root norm controls every conjugate of each coefficient. -/
theorem Monic.norm_coeff_le_choose_mul_relT2_rpow {P : (𝓞 F)[X]} (hP : P.Monic)
    (τ : F →+* ℂ) {n k : ℕ} (hn : P.natDegree = n) (hk : k ≤ n) :
    ‖τ (P.coeff (n - k))‖ ≤ (n.choose k : ℝ) * (P.relT2 / n) ^ ((k : ℝ) / 2) := by
  have h := (hP.map (τ.comp (algebraMap (𝓞 F) F))).norm_coeff_le_choose_mul_complexT2_rpow
    ((hP.natDegree_map _).trans hn) hk
  rw [coeff_map, RingHom.comp_apply] at h
  refine h.trans ?_
  have hτ := P.complexT2_map_le_relT2 τ
  have h₀ := complexT2_nonneg (P.map (τ.comp (algebraMap (𝓞 F) F)))
  gcongr

end Polynomial

namespace TauCeti.NumberField

/-- Monic relative polynomials of degree `r` with total root norm at most `B`. -/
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

/-- The sum of squared norms of the images of `θ` is the relative root norm of its minimal
polynomial multiplied by `[K : F(θ)]`. For a generator this factor is one. -/
theorem sum_norm_sq_embeddings_eq_finrank_mul_relT2 (θ : 𝓞 K) (F : Type*)
    [Field F] [NumberField F] [Algebra F K] :
    ∑ σ : K →+* ℂ, ‖σ θ‖ ^ 2 =
      finrank F⟮(θ : K)⟯ K * (minpoly (𝓞 F) θ).relT2 := by
  have hm : minpoly F (θ : K) = (minpoly (𝓞 F) θ).map (algebraMap (𝓞 F) F) :=
    minpoly.isIntegrallyClosed_eq_field_fractions F K (θ.isIntegral.tower_top (A := 𝓞 F))
  -- Group embeddings by restriction to F. The second projection of algHomEquivSigma
  -- is the original homomorphism with scalars extended, so its value on θ is unchanged.
  rw [Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun σ ↦ ‖σ (θ : K)‖ ^ 2)
    (fun σ ↦ ‖σ (θ : K)‖ ^ 2) (fun _ ↦ by simp [RingHom.equivRatAlgHom_apply])]
  rw [Fintype.sum_equiv (algHomEquivSigma (B := F)) (fun σ : K →ₐ[ℚ] ℂ ↦ ‖σ (θ : K)‖ ^ 2)
    (fun p ↦ ‖p.2 (θ : K)‖ ^ 2) (fun _ ↦ rfl), ← Finset.univ_sigma_univ, Finset.sum_sigma]
  rw [relT2_def, Finset.mul_sum]
  refine Fintype.sum_equiv (RingHom.equivRatAlgHom F ℂ).symm _ _ fun τ ↦ ?_
  -- In this fibre the algebra map F → ℂ is precisely τ.
  let : Algebra F ℂ := τ.toRingHom.toAlgebra
  rw [TauCeti.sum_algHom_apply_eq_finrank_nsmul_sum_map_aroots (fun z : ℂ ↦ ‖z‖ ^ 2),
    nsmul_eq_mul, hm, aroots_def, Polynomial.map_map, complexT2_def]
  rw [τ.toRingHom.algebraMap_toAlgebra]
  -- The inverse of equivRatAlgHom forgets the rational algebra structure via toRingHom.
  rfl

/-- At the full relative degree, candidate membership for a minimal polynomial is equivalent
to generation of the extension and the bound on the sum over all embeddings of `K`. -/
theorem minpoly_mem_relCandidates_iff (θ : 𝓞 K) {B : ℝ} :
    minpoly (𝓞 F) θ ∈ TauCeti.NumberField.relCandidates F (finrank F K) B ↔
      F⟮(θ : K)⟯ = ⊤ ∧ ∑ σ : K →+* ℂ, ‖σ θ‖ ^ 2 ≤ B := by
  have hi : IsIntegral (𝓞 F) θ := θ.isIntegral.tower_top
  have hdeg : F⟮(θ : K)⟯ = ⊤ ↔ (minpoly (𝓞 F) θ).natDegree = finrank F K := by
    rw [IntermediateField.eq_iff_finrank_eq_of_le le_top, IntermediateField.finrank_top',
      IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral _)]
    have hm : minpoly F (θ : K) = (minpoly (𝓞 F) θ).map (algebraMap (𝓞 F) F) :=
      minpoly.isIntegrallyClosed_eq_field_fractions F K hi
    rw [hm, (minpoly.monic hi).natDegree_map]
  rw [TauCeti.NumberField.mem_relCandidates, and_iff_right (minpoly.monic hi), ← hdeg]
  refine and_congr_right fun h ↦ ?_
  rw [θ.sum_norm_sq_embeddings_eq_finrank_mul_relT2 F, h, IntermediateField.finrank_top,
    Nat.cast_one, one_mul]

end NumberField.RingOfIntegers

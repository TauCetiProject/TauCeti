/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.RowCompact.WeightedSubst
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.DiscSlash
import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Moebius.RowBound

/-!
# Compact Möbius slash operators on analytic coefficient modules

Suppose the entries of a matrix have norm at most one, its lower left entry has norm less
than one and its lower right entry is a unit with inverse of norm one. The Möbius
substitution then preserves the closed unit disc. If the determinant
also has norm less than one, the substitution contracts differences. Its coefficients of
positive degree decay geometrically, with rate the larger of the norms of the lower left
entry and determinant. The constant term may still have norm one.

Over a complete ultrametric Tate ring, contraction in every variable makes the slash operator
row compact in the sense of `ContinuousLinearMap.IsPrCompact`. Only the substitutions have to
contract. The automorphy factor can be any restricted series, including one with no geometric
coefficient bound. In particular the criterion is unchanged by determinant twists.

On a finite cover by residue discs the local matrices have the original determinant.
Consequently the same criterion applies to `RestrictedAutomorphyFactor.discSlash` on the
product of Tate algebras. Restriction to discs and strict refinement of the cover are
compact as well. These are the local operators used in the compactness argument for Hecke
operators on overconvergent quaternionic forms.

## References

* K. Buzzard, *Eigenvarieties*, in *L-functions and Galois representations*, LMS Lecture
  Note Ser. 320 (2007), §10 and Lemma 12.2.
-/

public section

open MvPowerSeries MulOpposite TauCeti.Matrix

namespace TauCeti.MvPowerSeries.RestrictedAutomorphyFactor

variable {R : Type*} [NormedCommRing R] [IsUltrametricDist R]
  [CompleteSpace R] [TauCeti.NormedRing.IsTate R] {k : ℕ}

/-- A slash operator with Möbius substitutions is compact when the determinant in every
coordinate has norm strictly less than one. No decay rate is required of the factor. -/
theorem isPrCompact_slash_of_moebius {M : Type*} [Monoid M]
    (A : RestrictedAutomorphyFactor M R k) {γ : M} {g : Fin k → Matrix (Fin 2) (Fin 2) R}
    (hsubst : ∀ i, A.subst γ i = moebius i (g i)) (hg : ∀ i, g i ∈ moebiusSubmonoid R)
    (hdet : ∀ i, ‖(g i).det‖ < 1) : (A.slash (op γ)).IsPrCompact := by
  let s (i : Fin k) := max ‖g i 1 0‖ ‖(g i).det‖
  have hs (i : Fin k) : s i ∈ Set.Ico 0 1 :=
    ⟨(norm_nonneg _).trans (le_max_left _ _),
      max_lt (norm_lowerLeft_lt_one_of_mem_moebiusSubmonoid (hg i)) (hdet i)⟩
  rw [slash_op]
  refine isPrCompact_restrictedWeightedSubstCLM_of_norm_coeff_le _ _ _ hs fun i t ↦ ?_
  rw [hsubst]
  exact norm_coeff_moebius_le (fun j ↦ (hs j).1) (hg i) (le_max_left _ _) (le_max_right _ _) t

variable {O : Type*} [CommRing O] {I : Ideal O} {hI : I ≤ Ring.jacobson O}
  (A : RestrictedAutomorphyFactor (sigma0Submonoid I hI) R k)
  (σ : Fin k → O →+* R) (hσ : ∀ i x, ‖σ i x‖ ≤ 1) (hσI : ∀ i, ∀ y ∈ I, ‖σ i y‖ < 1)

include hσ hσI in
/-- Compactness on the unit polydisc for the action of `Σ₀(I)` through the maps `σᵢ`.
For an analytic weight the substitution formula is `AnalyticWeight.automorphyFactor_subst`. -/
theorem isPrCompact_slash_of_norm_det_lt_one {γ : sigma0Submonoid I hI}
    (hsubst : ∀ i, A.subst γ i = moebius i ((σ i).mapMatrix (γ : Matrix (Fin 2) (Fin 2) O)))
    (hdet : ∀ i, ‖σ i (γ : Matrix (Fin 2) (Fin 2) O).det‖ < 1) :
    (A.slash (op γ)).IsPrCompact := by
  refine A.isPrCompact_slash_of_moebius hsubst
    (fun i ↦ mapMatrix_mem_moebiusSubmonoid_of_mem_sigma0Submonoid
      (σ i) (hσ i) (hσI i) γ.property) fun i ↦ ?_
  simpa only [RingHom.map_det] using hdet i

/-- A chart with strictly contracting scale acts compactly. Its centre lies in the unit
polydisc because it is the constant term of the bounded substitution. -/
theorem isPrCompact_slash_sigma0Chart {π x : O}
    (hsubst : ∀ i, A.subst (sigma0Chart π x) i =
      moebius i ((σ i).mapMatrix (!![π, x; 0, 1] : Matrix (Fin 2) (Fin 2) O)))
    (hlt : ∀ i, ‖σ i π‖ < 1) :
    (A.slash (op (sigma0Chart π x))).IsPrCompact := by
  refine A.isPrCompact_slash_of_moebius hsubst (fun i ↦ ?_) (fun i ↦ ?_)
  · have hx := (norm_constantCoeff_le _).trans (A.norm_subst_le (sigma0Chart π x) i)
    rw [hsubst, moebius_eq_moebiusNum_of_eq_zero_of_eq_one i (by simp) (by simp),
      ← coeff_zero_eq_constantCoeff_apply, coe_moebiusNum, map_add] at hx
    rw [mem_moebiusSubmonoid_iff_of_eq_one (by simp)]
    simpa [(hlt i).le, coeff_monomial, (Finsupp.single_ne_zero.mpr one_ne_zero).symm] using hx
  · simpa [Matrix.det_fin_two] using hlt i

variable {π : O} [Fintype (O ⧸ Ideal.span {π})] (s : O ⧸ Ideal.span {π} → O)
  (hs : ∀ a, Ideal.Quotient.mk (Ideal.span {π}) (s a) = a)

include hσ hσI in
/-- The slash on a finite cover by residue discs is compact under the same determinant
condition as on the unit disc. The disc map need not be injective. -/
theorem isPrCompact_discSlash (hπ : IsRegular π) {γ : sigma0Submonoid I hI}
    (hsubst : ∀ a i, A.subst (sigma0DiscMatrix π s hs γ a) i =
      moebius i ((σ i).mapMatrix (sigma0DiscMatrix π s hs γ a : Matrix (Fin 2) (Fin 2) O)))
    (hdet : ∀ i, ‖σ i (γ : Matrix (Fin 2) (Fin 2) O).det‖ < 1) :
    (A.discSlash hπ s hs (op γ)).IsPrCompact := by
  refine ContinuousLinearMap.isPrCompact_of_forall_proj_comp fun a ↦ ?_
  have hu := A.isPrCompact_slash_of_norm_det_lt_one σ hσ hσI (hsubst a)
    (by simpa only [det_sigma0DiscMatrix] using hdet)
  convert hu.comp_clm (ContinuousLinearMap.proj (sigma0DiscMap _ γ a)) hu.hasPr_source.pi using 1
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, discSlash_apply]

/-- Restricting to a finite family of residue discs of strictly smaller radius is compact. -/
theorem isPrCompact_toDiscs
    (hchart : ∀ a i, A.subst (sigma0Chart π (s a)) i =
      moebius i ((σ i).mapMatrix (!![π, s a; 0, 1] : Matrix (Fin 2) (Fin 2) O)))
    (hlt : ∀ i, ‖σ i π‖ < 1) : (A.toDiscs s).IsPrCompact := by
  refine ContinuousLinearMap.isPrCompact_of_forall_proj_comp fun a ↦ ?_
  convert A.isPrCompact_slash_sigma0Chart σ (hchart a) hlt using 1
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, toDiscs_apply]

/-- Refining a finite disc cover by a scale strictly smaller than one in every coordinate
is a compact map to the finer finite product. -/
theorem isPrCompact_refineDiscs (π' : O) [Fintype (O ⧸ Ideal.span {π * π'})]
    (s' : O ⧸ Ideal.span {π * π'} → O)
    (hs' : ∀ b, Ideal.Quotient.mk (Ideal.span {π * π'}) (s' b) = b)
    (hchart : ∀ b i, A.subst (sigma0RefineChart π π' s hs s' hs' b) i =
      moebius i ((σ i).mapMatrix
        (!![π', sigma0RefineOffset π π' s hs s' hs' b; 0, 1] : Matrix (Fin 2) (Fin 2) O)))
    (hlt : ∀ i, ‖σ i π'‖ < 1) :
    (A.refineDiscs π' s hs s' hs').IsPrCompact := by
  refine ContinuousLinearMap.isPrCompact_of_forall_proj_comp fun b ↦ ?_
  simp only [sigma0RefineChart_def] at hchart
  have hu := A.isPrCompact_slash_sigma0Chart σ (hchart b) hlt
  convert hu.comp_clm (ContinuousLinearMap.proj (Ideal.Quotient.factor
    (Ideal.span_singleton_le_span_singleton.2 (dvd_mul_right π π')) b)) hu.hasPr_source.pi using 1
  ext1 f
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    refineDiscs_apply, sigma0RefineChart_def]

end TauCeti.MvPowerSeries.RestrictedAutomorphyFactor

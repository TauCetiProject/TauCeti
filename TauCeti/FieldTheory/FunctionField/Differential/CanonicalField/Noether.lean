/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Differential.CanonicalField.Basic
public import TauCeti.FieldTheory.FunctionField.Gonality.Index
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.LinearSystem
-- Proof-only: normal closures, separating elements, constant extensions, and places.
import Mathlib.FieldTheory.Normal.Closure
import TauCeti.FieldTheory.FunctionField.Consequences.SeparatingElement
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Place
import TauCeti.FieldTheory.FunctionField.ConstantExtension.Regular
import TauCeti.FieldTheory.FunctionField.Different.Divisor
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.RationalSubfield
import TauCeti.FieldTheory.FunctionField.Place.ConstantField
import TauCeti.FieldTheory.FunctionField.Place.Degree
import TauCeti.FieldTheory.FunctionField.Place.Existence
import TauCeti.FieldTheory.FunctionField.Place.Extension.Degree
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.IntermediateField.LinearDisjoint

/-!
# Noether's theorem via the canonical field

This file establishes **Noether's theorem** characterizing very ampleness of the canonical
divisor and `canonicalField k F = ⊤`:

* Over an algebraically closed constant field in genus `g ≥ 2` (`TauCeti.noether`), very ampleness
  of a canonical divisor `W`, non-hyperellipticity of `F / k`, `gonality k F ≥ 3`, and
  `canonicalField k F = ⊤` are all equivalent.
* Over any perfect field with exact constants (`TauCeti.noether_iff_canonicalField`), a canonical
  divisor `W` is very ample if and only if `canonicalField k F = ⊤`, proved via base-change
  descent (`TauCeti.isVeryAmple_conorm_iff_of_constantCompositum_eq_top`).

## Main results

* `TauCeti.noether`: Noether's theorem over an algebraically closed constant field.
* `TauCeti.isVeryAmple_conorm_iff_of_constantCompositum_eq_top`: over a perfect field with exact
  constants, very ampleness is preserved and reflected by base change to an algebraically closed
  constant field.
* `TauCeti.noether_iff_canonicalField`: Noether's theorem over a perfect field with exact
  constants.

## References

* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter IV, Theorem 5.1.
* H. Stichtenoth, *Algebraic Function Fields and Codes*, 2nd ed., GTM 254, Springer, 2009,
  Chapter 1 and Section VI.2.
-/

public section

open scoped IntermediateField TensorProduct

namespace TauCeti

open AlgebraicGeometry

universe u v

section NoetherAlgClosed

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private lemma not_isHyperellipticFunctionField_of_isVeryAmple [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {W : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F)) (hva : W.IsVeryAmple hex) :
    ¬ IsHyperellipticFunctionField k F := by
  intro hhyp
  obtain ⟨A, hAdeg, hAdim⟩ := hhyp.exists_degree_eq_two_and_two_le_dim
  obtain ⟨E, hE0, hlin⟩ := (riemannRochSpace_ne_bot_iff hF).mp
    ((Divisor.one_le_dim_iff_riemannRochSpace_ne_bot hF A).mp (by omega))
  have hEdeg : Divisor.degree E = 2 := by
    rwa [← Divisor.degree_eq_of_linearlyEquivalent hF hlin]
  have hEdim : 2 ≤ E.dim := by
    rwa [← Divisor.dim_eq_of_linearlyEquivalent hF hlin]
  have hcomp : constantCompositum F k F = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ (constantCompositum F k F).algebraMap_mem x
  have hvaE := hva.dim_conorm_sub_add_degree hcomp hE0 (by omega)
  rw [Divisor.conorm_self, hEdeg, hW.dim_eq hF hex] at hvaE
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW E
  rw [hEdeg] at hRR
  omega

private lemma isHyperellipticFunctionField_of_not_isVeryAmple [IsAlgClosed k]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F))
    (hnva : ¬ W.IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed) :
    IsHyperellipticFunctionField k F := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  rw [Divisor.isVeryAmple_iff_forall_dim_sub_ofPoint_eq hF W] at hnva
  push Not at hnva
  obtain ⟨P, Q, hPQ⟩ := hnva
  have _ := finiteDimensional_riemannRochSpace hF (W - WeilDivisor.ofPoint P)
  have _ := finiteDimensional_riemannRochSpace hF
    (W - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q)
  have h1 := finrank_riemannRochSpace_add_ofPoint_le hF (W - WeilDivisor.ofPoint P) P
    inferInstance
  have h2 := finrank_riemannRochSpace_add_ofPoint_le hF
    (W - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q) Q inferInstance
  rw [sub_add_cancel] at h1 h2
  rw [← Divisor.dim_def, ← Divisor.dim_def, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
    hW.dim_eq hF hex] at h1
  rw [← Divisor.dim_def, ← Divisor.dim_def, Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
    at h2
  rw [hW.dim_eq hF hex] at hPQ
  let E : Divisor k F := WeilDivisor.ofPoint P + WeilDivisor.ofPoint Q
  have hEdeg : Divisor.degree E = 2 := by
    rw [Divisor.degree_add, Divisor.degree_ofPoint, Divisor.degree_ofPoint,
      P.degree_eq_one_of_isAlgClosed_of_isFunctionField hF,
      Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF]
    norm_num
  have hRR := Divisor.isRiemannRochDivisor_iff.mp hW E
  have hWE : W - E = W - WeilDivisor.ofPoint P - WeilDivisor.ofPoint Q := by
    simp only [E]; abel
  rw [hWE, hEdeg] at hRR
  have hEdim : 2 ≤ E.dim := by omega
  exact isHyperellipticFunctionField_iff_two_le_genus_and_exists_finrank_adjoin_eq_two.mpr
    ⟨hg, exists_transcendental_finrank_adjoin_eq_two_of_degree_eq_two hF hex hEdeg hEdim⟩

private lemma exists_separating_mem_riemannRochSpace [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) :
    ∃ x ∈ riemannRochSpace W, Transcendental k x ∧ Algebra.IsSeparable k⟮x⟯ F := by
  obtain ⟨p, hp⟩ := ExpChar.exists F
  cases hp with
  | zero =>
    obtain ⟨x, hxW, hx⟩ := Divisor.exists_mem_riemannRochSpace_transcendental hF hex
      (D := W) (by rw [hW.dim_eq hF hex]; exact hg)
    have : FiniteDimensional k⟮x⟯ F := hF.finiteDimensional_adjoin hx
    exact ⟨x, hxW, hx, inferInstance⟩
  | prime hp =>
    have _ : Fact p.Prime := ⟨hp⟩
    have hdegW : Divisor.degree W = 2 * (genus k F : ℤ) - 2 := hW.degree_eq hF hex
    have hdimW : Module.finrank k (riemannRochSpace W) = genus k F := by
      rw [← Divisor.dim_def, hW.dim_eq hF hex]
    have hlt : Divisor.degree W <
        p * (2 * (Module.finrank k (riemannRochSpace W) : ℤ) - 2) := by
      rw [hdegW, hdimW]
      have : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      have : (2 : ℤ) ≤ genus k F := by exact_mod_cast hg
      nlinarith
    exact Divisor.exists_mem_transcendental_and_isSeparable_adjoin hF hex p
      (by omega) (by omega) le_rfl hlt

/-- If `K := canonicalField k F` is proper inside `F` and separable, then an unramified place
of `K` outside `W'.support` splits into at least two rational places `P₁ ≠ P₂` of `F`. -/
private lemma exists_ne_places_restrict_eq_of_lt_finrank [IsAlgClosed k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    [Algebra.IsIntegral (canonicalField k F) F]
    [Algebra.IsSeparable (canonicalField k F) F] (hgt : 1 < Module.finrank (canonicalField k F) F)
    (W' : Divisor k F) :
    ∃ P₁ P₂ : Place k F, P₁ ≠ P₂ ∧ P₁.restrict k (canonicalField k F) =
      P₂.restrict k (canonicalField k F) ∧
      W' P₁ = 0 ∧ W' P₂ = 0 ∧
      Place.ramificationIdx (canonicalField k F) P₁ = 1 ∧
      Place.ramificationIdx (canonicalField k F) P₂ = 1 := by
  classical
  let K := canonicalField k F
  have _ : FiniteDimensional K F := finiteDimensional_canonicalField hF hex hg
  have hK : IsFunctionField k K := isFunctionField_canonicalField hF hex hg
  let S : Finset (Place k K) :=
    W'.support.image (fun P : Place k F ↦ P.restrict k K) ∪
      (Divisor.different k F hK).support.image (fun P : Place k F ↦ P.restrict k K)
  have _ := Place.infinite hK
  obtain ⟨P₀, hP₀⟩ := (Set.infinite_univ.sdiff S.finite_toSet).nonempty
  rw [Set.mem_sdiff, Finset.mem_coe, Finset.mem_union, not_or] at hP₀
  obtain ⟨-, hP₀W', hP₀diff⟩ := hP₀
  have (P : Place k K) : Finite {Q : Place k F // Q.restrict k K = P} :=
    (Place.finite_setOf_restrict_eq k K P).to_subtype
  let s : Finset (Place k F) := (Place.finite_setOf_restrict_eq k K P₀).toFinset
  have hs (Q : Place k F) : Q ∈ s ↔ Q.restrict k K = P₀ := Set.Finite.mem_toFinset _
  have he (Q : Place k F) (hQ : Q ∈ s) : Place.ramificationIdx K Q = 1 := by
    by_contra hne1
    exact hP₀diff (Finset.mem_image.mpr ⟨Q,
      Divisor.mem_support_different_of_one_lt_ramificationIdx k F hK
        (by have := Place.ramificationIdx_pos K Q; omega), (hs Q).mp hQ⟩)
  have hterm : ∀ Q ∈ s, Place.ramificationIdx K Q * Place.relativeDegree k K Q = 1 := fun Q hQ ↦ by
    have hdegQ : Q.degree = 1 := Q.degree_eq_one_of_isAlgClosed_of_isFunctionField hF
    have hmul := Place.degree_eq_degree_restrict_mul_relativeDegree k K Q
    have hpos_deg : 0 < (Q.restrict k K).degree :=
      (Q.restrict k K).one_le_degree_of_isFunctionField hK
    have hf1 : Place.relativeDegree k K Q = 1 := by nlinarith
    rw [he Q hQ, hf1, mul_one]
  have hsum := Place.sum_ramificationIdx_mul_relativeDegree_eq_finrank_of_isSeparable k K P₀ hs
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one] at hsum
  obtain ⟨P₁, hP₁, P₂, hP₂, hPne⟩ := Finset.one_lt_card.mp (hsum ▸ hgt)
  have hW'P (Q : Place k F) (hQ : Q ∈ s) : W' Q = 0 := by
    by_contra hne0
    exact hP₀W' (Finset.mem_image.mpr ⟨Q, Finsupp.mem_support_iff.mpr hne0, (hs Q).mp hQ⟩)
  exact ⟨P₁, P₂, hPne, ((hs P₁).mp hP₁).trans ((hs P₂).mp hP₂).symm,
    hW'P P₁ hP₁, hW'P P₂ hP₂, he P₁ hP₁, he P₂ hP₂⟩

private lemma riemannRochSpace_sub_ofPoint_eq_sub_ofPoint_sub_ofPoint
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) (hg : 2 ≤ genus k F)
    [Algebra.IsIntegral (canonicalField k F) F]
    {W' : Divisor k F} (hW'0 : 0 ≤ W') (hW' : W'.IsRiemannRochDivisor (genus k F))
    {P₁ P₂ : Place k F} (hPne : P₁ ≠ P₂)
    (hres : P₁.restrict k (canonicalField k F) = P₂.restrict k (canonicalField k F))
    (hW₁ : W' P₁ = 0) (hW₂ : W' P₂ = 0)
    (he₁ : Place.ramificationIdx (canonicalField k F) P₁ = 1)
    (he₂ : Place.ramificationIdx (canonicalField k F) P₂ = 1) :
    riemannRochSpace (W' - WeilDivisor.ofPoint P₁) =
      riemannRochSpace (W' - WeilDivisor.ofPoint P₁ - WeilDivisor.ofPoint P₂) := by
  let K := canonicalField k F
  have _ : FiniteDimensional K F := finiteDimensional_canonicalField hF hex hg
  have hKeq := canonicalField_eq_adjoin_riemannRochSpace hF hex hW'0 hW'
  refine le_antisymm (fun a ha ↦ ?_) (riemannRochSpace_mono (sub_le_self _
    (WeilDivisor.ofPoint_nonneg P₂)))
  rcases eq_or_ne a 0 with rfl | ha0
  · exact zero_mem _
  have haW' : a ∈ riemannRochSpace W' :=
    riemannRochSpace_mono (sub_le_self W' (WeilDivisor.ofPoint_nonneg P₁)) ha
  have haK : a ∈ K := by dsimp only [K]; rw [hKeq]; exact IntermediateField.subset_adjoin k _ haW'
  have hP₁ord : 1 ≤ P₁.ord a := by
    have hord := (mem_riemannRochSpace_iff_neg_le_ord ha0).mp ha P₁
    have hW₁' : WeilDivisor.coeff W' P₁ = 0 := hW₁
    rw [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_self, hW₁'] at hord
    omega
  have hmul₁ : P₁.ord a =
      (Place.ramificationIdx K P₁ : ℤ) * (P₁.restrict k K).ord (⟨a, haK⟩ : K) :=
    Place.ord_algebraMap_restrict k K P₁ (⟨a, haK⟩ : K)
  have hmul₂ : P₂.ord a =
      (Place.ramificationIdx K P₂ : ℤ) * (P₂.restrict k K).ord (⟨a, haK⟩ : K) :=
    Place.ord_algebraMap_restrict k K P₂ (⟨a, haK⟩ : K)
  have hres' : P₁.restrict k K = P₂.restrict k K := hres
  rw [he₁, Nat.cast_one, one_mul] at hmul₁
  rw [he₂, Nat.cast_one, one_mul, ← hres'] at hmul₂
  have hP₂ord : 1 ≤ P₂.ord a := by omega
  refine (mem_riemannRochSpace_iff_neg_le_ord ha0).mpr fun Q ↦ ?_
  rcases eq_or_ne Q P₂ with hQP₂ | hQP₂
  · subst Q
    have hW₂' : WeilDivisor.coeff W' P₂ = 0 := hW₂
    simpa [WeilDivisor.coeff_sub, WeilDivisor.coeff_ofPoint_of_ne hPne.symm,
      WeilDivisor.coeff_ofPoint_self, hW₂'] using hP₂ord
  · have hord := (mem_riemannRochSpace_iff_neg_le_ord ha0).mp ha Q
    simpa [WeilDivisor.coeff_ofPoint_of_ne hQP₂] using hord

private lemma canonicalField_eq_top_of_isVeryAmple [IsAlgClosed k]
    (hF : IsFunctionField k F) (hg : 2 ≤ genus k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F))
    (hva : W.IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed) :
    canonicalField k F = ⊤ := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨W', hW'0, hW'⟩ := exists_nonneg_isRiemannRochDivisor hF hex (by omega)
  have hlin : (Place.orderSystem hF).LinearlyEquivalent W W' :=
    (Place.orderSystem hF).divisorClass_eq_iff.mp <| by
      rw [(divisorClass_eq_canonicalClass_iff hF hex W).mpr
          ⟨hW.degree_eq hF hex, (hW.dim_eq hF hex).ge⟩,
        (divisorClass_eq_canonicalClass_iff hF hex W').mpr
          ⟨hW'.degree_eq hF hex, (hW'.dim_eq hF hex).ge⟩]
  have hva' : W'.IsVeryAmple hex := hva.of_linearlyEquivalent hF hlin
  obtain ⟨x, hxW', -, _⟩ := exists_separating_mem_riemannRochSpace hF hex hg hW'
  have hKeq := canonicalField_eq_adjoin_riemannRochSpace hF hex hW'0 hW'
  let K := canonicalField k F
  have _ : FiniteDimensional K F := finiteDimensional_canonicalField hF hex hg
  have : Algebra.IsIntegral K F := Algebra.IsAlgebraic.isIntegral
  have hxK : x ∈ K := by dsimp only [K]; rw [hKeq]; exact IntermediateField.subset_adjoin k _ hxW'
  have hle_kx : k⟮x⟯ ≤ K := IntermediateField.adjoin_simple_le_iff.mpr hxK
  let : Algebra k⟮x⟯ K := (IntermediateField.inclusion hle_kx).toRingHom.toAlgebra
  have : IsScalarTower k⟮x⟯ K F := .of_algebraMap_eq fun _ ↦ rfl
  have _ : Algebra.IsSeparable K F := Algebra.isSeparable_tower_top_of_isSeparable k⟮x⟯ K F
  by_contra hne
  have hgt : 1 < Module.finrank K F := by
    have := Module.finrank_pos (R := K) (M := F)
    have hne1 : Module.finrank K F ≠ 1 := fun h1 ↦
      hne (IntermediateField.finrank_eq_one_iff_eq_top.mp h1)
    omega
  obtain ⟨P₁, P₂, hPne, hres, hW₁, hW₂, he₁, he₂⟩ :=
    exists_ne_places_restrict_eq_of_lt_finrank hF hex hg hgt W'
  have hsub_eq := riemannRochSpace_sub_ofPoint_eq_sub_ofPoint_sub_ofPoint
    hF hex hg hW'0 hW' hPne hres hW₁ hW₂ he₁ he₂
  have hva_iff := (Divisor.isVeryAmple_iff_forall_dim_sub_ofPoint_eq hF W').mp hva' P₁ P₂
  have hle1 : Divisor.dim (W' - WeilDivisor.ofPoint P₁) ≤ Divisor.dim W' :=
    Divisor.dim_mono hF (sub_le_self _ (WeilDivisor.ofPoint_nonneg P₁))
  have _ := finiteDimensional_riemannRochSpace hF (W' - WeilDivisor.ofPoint P₁)
  have h1 := finrank_riemannRochSpace_add_ofPoint_le hF (W' - WeilDivisor.ofPoint P₁) P₁
    inferInstance
  rw [sub_add_cancel, ← Divisor.dim_def, ← Divisor.dim_def,
    P₁.degree_eq_one_of_isAlgClosed_of_isFunctionField hF] at h1
  have hdim_eq : Divisor.dim (W' - WeilDivisor.ofPoint P₁) =
      Divisor.dim (W' - WeilDivisor.ofPoint P₁ - WeilDivisor.ofPoint P₂) := by
    rw [Divisor.dim_def, Divisor.dim_def, hsub_eq]
  omega

/-- **Noether's theorem over an algebraically closed field**: for a function field `F / k` of
genus `g ≥ 2` with `k` algebraically closed and `W` a canonical divisor, very ampleness of `W`,
non-hyperellipticity of `F / k`, `gonality k F ≥ 3`, and `canonicalField k F = ⊤` are equivalent.
-/
theorem noether [IsAlgClosed k] (hF : IsFunctionField k F) (hg : 2 ≤ genus k F)
    {W : Divisor k F} (hW : W.IsRiemannRochDivisor (genus k F)) :
    (W.IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed ↔ ¬ IsHyperellipticFunctionField k F) ∧
      (¬ IsHyperellipticFunctionField k F ↔ 3 ≤ gonality k F) ∧
      (3 ≤ gonality k F ↔ canonicalField k F = ⊤) := by
  have hex : IsIntegrallyClosedIn k F := isIntegrallyClosedIn_of_isAlgClosed
  have h1 : W.IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed ↔
      ¬ IsHyperellipticFunctionField k F :=
    ⟨not_isHyperellipticFunctionField_of_isVeryAmple hF hex hW,
      fun nhyp ↦ by_contra fun hnva ↦
        nhyp (isHyperellipticFunctionField_of_not_isVeryAmple hF hg hW hnva)⟩
  have h2 : ¬ IsHyperellipticFunctionField k F ↔ 3 ≤ gonality k F := by
    have hge2 := two_le_gonality_of_genus_ne_zero hF (by omega)
    rw [← gonality_eq_two_iff_isHyperellipticFunctionField hF hg]
    omega
  have h3 : 3 ≤ gonality k F ↔ canonicalField k F = ⊤ := by
    refine ⟨fun hgon ↦ ?_, fun htop ↦ ?_⟩
    · exact canonicalField_eq_top_of_isVeryAmple hF hg hW
        (h1.mpr (h2.mpr hgon))
    · refine h2.mp fun hhyp ↦ ?_
      have hfin := finrank_canonicalField_eq_two hhyp
      rw [htop, IntermediateField.finrank_eq_one_iff_eq_top.mpr rfl] at hfin
      omega
  exact ⟨h1, h2, h3⟩

end NoetherAlgClosed

section NoetherPerfect

variable {k : Type u} {F : Type v} [Field k] [Field F] [Algebra k F]

private lemma constantCompositum_top_of_tower {F M kbar F' : Type*} [Field F] [Field M]
    [Field kbar] [Field F'] [Algebra F M] [Algebra F F'] [Algebra M F'] [Algebra kbar F']
    [IsScalarTower F M F'] (hcomp : constantCompositum F kbar F' = ⊤) :
    constantCompositum M kbar F' = ⊤ := by
  have hmem : ∀ z ∈ IntermediateField.adjoin F (Set.range (algebraMap kbar F')),
      z ∈ IntermediateField.adjoin M (Set.range (algebraMap kbar F')) := by
    intro z hz
    induction hz using IntermediateField.adjoin_induction with
    | mem _ hy =>
      obtain ⟨c, rfl⟩ := hy
      exact IntermediateField.subset_adjoin M _ ⟨c, rfl⟩
    | algebraMap f =>
      rw [IsScalarTower.algebraMap_apply F M F']
      exact IntermediateField.algebraMap_mem _ _
    | add _ _ _ _ ha hb => exact add_mem ha hb
    | mul _ _ _ _ ha hb => exact mul_mem ha hb
    | inv _ _ ha => exact inv_mem ha
  refine eq_top_iff.mpr fun z _ ↦ ?_
  rw [constantCompositum_def]
  exact hmem z (by rw [← constantCompositum_def, hcomp]; exact IntermediateField.mem_top)

private lemma exists_algHom_constantCompositum_of_perfectField [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {L M kbar F' : Type*} [Field L] [Field M] [Field kbar] [Field F']
    [Algebra k L] [Algebra k M] [Algebra L M] [Algebra F M] [IsScalarTower k L M]
    [IsScalarTower k F M] [FiniteDimensional k L]
    [Algebra k kbar] [Algebra k F'] [Algebra kbar F'] [Algebra F F']
    [IsScalarTower k kbar F'] [IsScalarTower k F F'] [IsAlgClosed kbar]
    (hLM : constantCompositum F L M = ⊤) :
    ∃ (σ : L →ₐ[k] kbar) (τ : M →ₐ[F] F'),
      ∀ c : L, τ (algebraMap L M c) = algebraMap kbar F' (σ c) := by
  obtain ⟨x, hx, _⟩ := hF.exists_transcendental_and_isSeparable_adjoin_of_perfectField
  have : Algebra.IsGeometricallyReduced k F := isGeometricallyReduced_of_separating hx
  have : Algebra.IsAlgebraic k L := Algebra.IsAlgebraic.of_finite k L
  have : IsDomain (F ⊗[k] L) := isDomain_tensorProduct_of_isGeometricallyReduced hex L
  let φ := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F M)
    (IsScalarTower.toAlgHom k L M)
  have hφ : Function.Bijective φ := by
    convert productMap_bijective_of_constantCompositum_eq_top (k := k) (F' := M) hLM using 1
    exact congrArg DFunLike.coe
      (Algebra.TensorProduct.ext' fun _ _ ↦ by simp [φ] : φ.restrictScalars k = _)
  let eML : F ⊗[k] L ≃ₐ[F] M := AlgEquiv.ofBijective φ hφ
  let σ : L →ₐ[k] kbar := IsAlgClosed.lift
  let ψ : F ⊗[k] L →ₐ[F] F' := Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId F F')
    ((IsScalarTower.toAlgHom k kbar F').comp σ)
  refine ⟨σ, ψ.comp eML.symm.toAlgHom, fun c ↦ ?_⟩
  have hec : eML (1 ⊗ₜ[k] c) = algebraMap L M c := by
    simp [eML, φ]
  rw [← hec, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, eML.symm_apply_apply]
  simp [ψ]

/-- Forward implication of `isVeryAmple_conorm_iff_of_constantCompositum_eq_top`: if `Con D` is
very ample over the algebraic closure `kbar` of `k`, then `D` is very ample over `k`. -/
private lemma isVeryAmple_of_isVeryAmple_conorm [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {kbar F' : Type*} [Field kbar] [Field F']
    [Algebra k kbar] [Algebra k F'] [Algebra kbar F'] [Algebra F F']
    [IsScalarTower k kbar F'] [IsScalarTower k F F'] [IsAlgClosed kbar]
    [Algebra.IsAlgebraic k kbar] [Algebra.IsIntegral F F']
    [∀ P : Place k F, Finite {P' : Place kbar F' // P'.restrict k F = P}]
    (hcomp : constantCompositum F kbar F' = ⊤) {D : Divisor k F}
    (hD : (Divisor.conorm kbar F' D).IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed) :
    D.IsVeryAmple hex := by
  rw [Divisor.isVeryAmple_iff]
  intro L M _ _ _ _ _ _ _ _ _ _ hLM E hE0 hE2
  obtain ⟨σ, τ, hστ⟩ :=
    exists_algHom_constantCompositum_of_perfectField (kbar := kbar) (F' := F') hF hex hLM
  let : Algebra L kbar := σ.toRingHom.toAlgebra
  let : Algebra L F' := ((algebraMap kbar F').comp σ.toRingHom).toAlgebra
  let : Algebra M F' := τ.toRingHom.toAlgebra
  have : IsScalarTower k L kbar := .of_algebraMap_eq fun c ↦ (σ.commutes c).symm
  have : IsScalarTower L kbar F' := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower L M F' := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, hστ]
  have : IsScalarTower k L F' := .of_algebraMap_eq fun c ↦ by
    simp [RingHom.algebraMap_toAlgebra, σ.commutes, IsScalarTower.algebraMap_apply k kbar F']
  have : IsScalarTower F M F' := .of_algebraMap_eq fun f ↦ (τ.commutes f).symm
  have hM : IsFunctionField L M := hF.of_constantCompositum_eq_top hLM
  have : Algebra.IsSeparable k L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hexM : IsIntegrallyClosedIn L M := hex.of_constantCompositum_eq_top hLM
  have : Algebra.IsSeparable k kbar := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have : Algebra.IsSeparable L kbar := Algebra.isSeparable_tower_top_of_isSeparable k L kbar
  have : Algebra.IsAlgebraic L kbar := Algebra.IsSeparable.isAlgebraic L kbar
  have : Algebra.IsIntegral F M :=
    (isAlgebraic_of_constantCompositum_eq_top (k := k) hLM).isIntegral
  have : Algebra.IsIntegral M F' := Algebra.IsIntegral.tower_top F
  have hcompM : constantCompositum M kbar F' = ⊤ := constantCompositum_top_of_tower hcomp
  have (P : Place k F) : Finite {P' : Place L M // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hLM P).to_subtype
  have (P : Place L M) : Finite {P' : Place kbar F' // P'.restrict L M = P} :=
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hM hcompM P).to_subtype
  have hcon : Divisor.conorm kbar F' (Divisor.conorm L M D) = Divisor.conorm kbar F' D :=
    Divisor.conorm_conorm (k₁ := L) (F₁ := M) (k₂ := kbar) (F₂ := F') D
  let E' : Divisor kbar F' := Divisor.conorm kbar F' E
  have hE'0 : 0 ≤ E' := Divisor.conorm_nonneg kbar F' hE0
  have hE'deg : Divisor.degree E' = Divisor.degree E :=
    Divisor.degree_conorm_of_constantCompositum_eq_top hM hexM hcompM E
  have hcompF' : constantCompositum F' kbar F' = ⊤ :=
    eq_top_iff.mpr fun x _ ↦ (constantCompositum F' kbar F').algebraMap_mem x
  have hstep := hD.dim_conorm_sub_add_degree hcompF' hE'0 (hE'deg ▸ hE2)
  rw [Divisor.conorm_self, Divisor.dim_conorm hex hcomp hF D, hE'deg, ← hcon, ← map_sub,
    Divisor.dim_conorm hexM hcompM hM] at hstep
  exact hstep

private lemma conorm_ofPoint_eq_ofPoint_of_restrict_eq {L M kbar F' : Type*} [Field L] [Field M]
    [Field kbar] [Field F'] [Algebra L kbar] [Algebra L M] [Algebra L F'] [Algebra kbar F']
    [Algebra M F'] [IsScalarTower L kbar F'] [IsScalarTower L M F']
    [Algebra.IsSeparable L kbar] [Algebra.IsIntegral M F']
    (hexM : IsIntegrallyClosedIn L M) (hcompM : constantCompositum M kbar F' = ⊤)
    [∀ P : Place L M, Finite {R' : Place kbar F' // R'.restrict L M = P}]
    {P' : Place kbar F'} (hPdeg : (P'.restrict L M).degree = 1) :
    Divisor.conorm kbar F' (WeilDivisor.ofPoint (P'.restrict L M)) = WeilDivisor.ofPoint P' := by
  have H := linearDisjoint_fieldRange_of_isIntegrallyClosedIn (k' := kbar) (E := F') hexM
  refine WeilDivisor.ext fun R' ↦ ?_
  rw [Divisor.coeff_conorm]
  rcases eq_or_ne R' P' with rfl | hne
  · rw [WeilDivisor.coeff_ofPoint_self, WeilDivisor.coeff_ofPoint_self, mul_one,
      Place.ramificationIdx_eq_one_of_constantCompositum_eq_top (k := L) hcompM R', Nat.cast_one]
  · have hres : R'.restrict L M ≠ P'.restrict L M := fun heq ↦ hne <|
      Place.eq_of_degree_eq_one_of_integers_comap_eq H hcompM hPdeg
        (SetLike.ext fun f ↦ (Place.mem_integers_restrict_iff L M R' f).symm.trans
          (by rw [heq]))
        (SetLike.ext fun f ↦ (Place.mem_integers_restrict_iff L M P' f).symm)
    rw [WeilDivisor.coeff_ofPoint_of_ne hres, WeilDivisor.coeff_ofPoint_of_ne hne, mul_zero]

private lemma isVeryAmple_conorm_step {k F L M kbar F' : Type*} [Field k] [Field F] [Field L]
    [Field M] [Field kbar] [Field F'] [Algebra k F] [Algebra k L] [Algebra k M] [Algebra k kbar]
    [Algebra k F'] [Algebra L M] [Algebra F M] [Algebra L F'] [Algebra kbar F'] [Algebra F F']
    [Algebra M F'] [Algebra L kbar] [IsScalarTower k L M] [IsScalarTower k F M]
    [IsScalarTower k kbar F'] [IsScalarTower k F F'] [IsScalarTower L M F']
    [IsScalarTower F M F'] [IsScalarTower L kbar F']
    [FiniteDimensional k L] [FiniteDimensional F M] [PerfectField k] [Algebra.IsSeparable k kbar]
    [Algebra.IsSeparable k L] [Algebra.IsSeparable L kbar]
    [Algebra.IsIntegral F M] [Algebra.IsIntegral F F'] [Algebra.IsIntegral M F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    (hLM : constantCompositum F L M = ⊤) (hcomp : constantCompositum F kbar F' = ⊤)
    (hcompM : constantCompositum M kbar F' = ⊤)
    [∀ P : Place k F, Finite {P' : Place L M // P'.restrict k F = P}]
    [∀ P : Place k F, Finite {P' : Place kbar F' // P'.restrict k F = P}]
    [∀ P : Place L M, Finite {R' : Place kbar F' // R'.restrict L M = P}]
    {D : Divisor k F} (hD : D.IsVeryAmple hex) {P' Q' : Place kbar F'}
    (hPdeg : (P'.restrict L M).degree = 1) (hQdeg : (Q'.restrict L M).degree = 1) :
    (Divisor.dim (Divisor.conorm kbar F' D - WeilDivisor.ofPoint P' - WeilDivisor.ofPoint Q') : ℤ) +
      2 = Divisor.dim (Divisor.conorm kbar F' D) := by
  have hM : IsFunctionField L M := hF.of_constantCompositum_eq_top hLM
  have hexM : IsIntegrallyClosedIn L M := hex.of_constantCompositum_eq_top hLM
  let E₁ : Divisor L M :=
    WeilDivisor.ofPoint (P'.restrict L M) + WeilDivisor.ofPoint (Q'.restrict L M)
  have hE₁0 : 0 ≤ E₁ := add_nonneg (WeilDivisor.ofPoint_nonneg _) (WeilDivisor.ofPoint_nonneg _)
  have hE₁deg : Divisor.degree E₁ = 2 := by
    rw [Divisor.degree_add, Divisor.degree_ofPoint, Divisor.degree_ofPoint, hPdeg, hQdeg]
    norm_num
  have hstep := hD.dim_conorm_sub_add_degree hLM hE₁0 hE₁deg.le
  rw [hE₁deg, ← Divisor.dim_conorm hex hcomp hF D,
    ← Divisor.dim_conorm hexM hcompM hM (Divisor.conorm L M D - E₁), map_sub,
    Divisor.conorm_conorm (k₁ := L) (F₁ := M) (k₂ := kbar) (F₂ := F') D] at hstep
  have hE₁con : Divisor.conorm kbar F' E₁ = WeilDivisor.ofPoint P' + WeilDivisor.ofPoint Q' := by
    rw [map_add, conorm_ofPoint_eq_ofPoint_of_restrict_eq hexM hcompM hPdeg,
      conorm_ofPoint_eq_ofPoint_of_restrict_eq hexM hcompM hQdeg]
  rwa [hE₁con, sub_add_eq_sub_sub] at hstep

private lemma degree_restrict_eq_one_of_lift {k F kbar F' : Type*} [Field k] [Field F]
    [Field kbar] [Field F'] [Algebra k F] [Algebra k kbar] [Algebra k F'] [Algebra kbar F']
    [Algebra F F'] [IsScalarTower k kbar F'] [IsScalarTower k F F']
    [Algebra.IsIntegral F F']
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F)
    {L : IntermediateField k kbar} {M : IntermediateField F F'} [Algebra L M]
    [IsScalarTower k L M] [IsScalarTower F M F'] [IsScalarTower L M F']
    [Algebra.IsSeparable k L] [Normal k L] [Algebra.IsIntegral M F']
    (hLM : constantCompositum F L M = ⊤) (R' : Place kbar F')
    (φ : (R'.restrict k F).ResidueField →ₐ[k] kbar) (hφ : φ.fieldRange ≤ L) :
    (R'.restrict L M).degree = 1 :=
  Place.degree_eq_one_of_constantCompositum_eq_top hF hex hLM (R'.restrict L M) (by
    rw [Place.restrict_restrict R']
    exact φ.codRestrict _ fun x ↦ hφ ⟨x, rfl⟩)

private lemma isVeryAmple_conorm_at_pair [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {kbar F' : Type*} [Field kbar] [Field F']
    [Algebra k kbar] [Algebra k F'] [Algebra kbar F'] [Algebra F F']
    [IsScalarTower k kbar F'] [IsScalarTower k F F'] [IsAlgClosed kbar]
    [Algebra.IsAlgebraic k kbar] [Algebra.IsIntegral F F']
    [∀ P : Place k F, Finite {P' : Place kbar F' // P'.restrict k F = P}]
    (hcomp : constantCompositum F kbar F' = ⊤) {D : Divisor k F} (hD : D.IsVeryAmple hex)
    (P' Q' : Place kbar F') :
    (Divisor.dim (Divisor.conorm kbar F' D - WeilDivisor.ofPoint P' - WeilDivisor.ofPoint Q') : ℤ) +
      2 = Divisor.dim (Divisor.conorm kbar F' D) := by
  have : Algebra.IsIntegral k kbar := Algebra.IsAlgebraic.isIntegral
  have : IsAlgClosure k kbar := ⟨inferInstance, inferInstance⟩
  have : Normal k kbar := IsAlgClosure.normal k kbar
  have : Algebra.IsSeparable k kbar := Algebra.IsAlgebraic.isSeparable_of_perfectField
  let P₀ := P'.restrict k F
  let Q₀ := Q'.restrict k F
  have : FiniteDimensional k P₀.ResidueField := P₀.finiteDimensional_residueField hF
  have : FiniteDimensional k Q₀.ResidueField := Q₀.finiteDimensional_residueField hF
  let φP : P₀.ResidueField →ₐ[k] kbar := IsAlgClosed.lift
  let φQ : Q₀.ResidueField →ₐ[k] kbar := IsAlgClosed.lift
  let L₀ : IntermediateField k kbar := φP.fieldRange ⊔ φQ.fieldRange
  have : FiniteDimensional k φP.fieldRange := φP.toLinearMap.finiteDimensional_range
  have : FiniteDimensional k φQ.fieldRange := φQ.toLinearMap.finiteDimensional_range
  have : FiniteDimensional k L₀ := IntermediateField.finiteDimensional_sup _ _
  let L : IntermediateField k kbar := IntermediateField.normalClosure k L₀ kbar
  let M : IntermediateField F F' := constantCompositum F L F'
  let : Algebra L M := constantCompositumAlgebra F L F'
  have : IsScalarTower L M F' := isScalarTower_constantCompositum F L F'
  have : IsScalarTower k L M := isScalarTower_base_constantCompositum k F L F'
  have hLM : constantCompositum F L M = ⊤ := (constantCompositum_eq_top_iff F L F' M).mpr rfl
  have : FiniteDimensional F M := finiteDimensional_of_constantCompositum_eq_top (k := k) hLM
  have : Algebra.IsSeparable k L := Algebra.IsAlgebraic.isSeparable_of_perfectField
  have hM : IsFunctionField L M := hF.of_constantCompositum_eq_top hLM
  have : Algebra.IsSeparable L kbar := Algebra.isSeparable_tower_top_of_isSeparable k L kbar
  have : Algebra.IsAlgebraic L kbar := Algebra.IsSeparable.isAlgebraic L kbar
  have : Algebra.IsIntegral F M :=
    (isAlgebraic_of_constantCompositum_eq_top (k := k) hLM).isIntegral
  have : Algebra.IsIntegral M F' := Algebra.IsIntegral.tower_top F
  have hcompM : constantCompositum M kbar F' = ⊤ := constantCompositum_top_of_tower hcomp
  have (P : Place k F) : Finite {P' : Place L M // P'.restrict k F = P} :=
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hLM P).to_subtype
  have (P : Place L M) : Finite {R' : Place kbar F' // R'.restrict L M = P} :=
    (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hM hcompM P).to_subtype
  have hP₁deg : (P'.restrict L M).degree = 1 :=
    degree_restrict_eq_one_of_lift hF hex hLM P' φP
      (le_sup_left.trans (IntermediateField.le_normalClosure L₀))
  have hQ₁deg : (Q'.restrict L M).degree = 1 :=
    degree_restrict_eq_one_of_lift hF hex hLM Q' φQ
      (le_sup_right.trans (IntermediateField.le_normalClosure L₀))
  exact isVeryAmple_conorm_step hF hex hLM hcomp hcompM hD hP₁deg hQ₁deg

/-- Backward implication of `isVeryAmple_conorm_iff_of_constantCompositum_eq_top`: if `D` is
very ample over a perfect field `k` with exact constants, then `Con D` is very ample over `kbar`.
-/
private lemma isVeryAmple_conorm_of_isVeryAmple [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {kbar F' : Type*} [Field kbar] [Field F']
    [Algebra k kbar] [Algebra k F'] [Algebra kbar F'] [Algebra F F']
    [IsScalarTower k kbar F'] [IsScalarTower k F F'] [IsAlgClosed kbar]
    [Algebra.IsAlgebraic k kbar] [Algebra.IsIntegral F F']
    [∀ P : Place k F, Finite {P' : Place kbar F' // P'.restrict k F = P}]
    (hcomp : constantCompositum F kbar F' = ⊤) {D : Divisor k F} (hD : D.IsVeryAmple hex) :
    (Divisor.conorm kbar F' D).IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed :=
  (Divisor.isVeryAmple_iff_forall_dim_sub_ofPoint_eq
    (hF.of_constantCompositum_eq_top hcomp) _).mpr fun P' Q' ↦
      isVeryAmple_conorm_at_pair hF hex hcomp hD P' Q'

/-- Over a perfect field with exact constants, very ampleness is preserved and reflected by base
change to an algebraically closed constant field. -/
theorem isVeryAmple_conorm_iff_of_constantCompositum_eq_top [PerfectField k]
    (hF : IsFunctionField k F) (hex : IsIntegrallyClosedIn k F) {kbar F' : Type*} [Field kbar]
    [Field F'] [Algebra k kbar] [Algebra k F'] [Algebra kbar F'] [Algebra F F']
    [IsScalarTower k kbar F'] [IsScalarTower k F F'] [IsAlgClosed kbar]
    [Algebra.IsAlgebraic k kbar] [Algebra.IsIntegral F F']
    [∀ P : Place k F, Finite {P' : Place kbar F' // P'.restrict k F = P}]
    (hcomp : constantCompositum F kbar F' = ⊤) (D : Divisor k F) :
    (Divisor.conorm kbar F' D).IsVeryAmple isIntegrallyClosedIn_of_isAlgClosed ↔
      D.IsVeryAmple hex :=
  ⟨isVeryAmple_of_isVeryAmple_conorm hF hex hcomp, isVeryAmple_conorm_of_isVeryAmple hF hex hcomp⟩

/-- **Noether's theorem over a perfect field**: for a function field `F / k` over a perfect field
with exact constant field `k` and any canonical divisor `W`, `W` is very ample if and only if
`canonicalField k F = ⊤`. -/
theorem noether_iff_canonicalField [PerfectField k] (hF : IsFunctionField k F)
    (hex : IsIntegrallyClosedIn k F) {W : Divisor k F}
    (hW : W.IsRiemannRochDivisor (genus k F)) :
    W.IsVeryAmple hex ↔ canonicalField k F = ⊤ := by
  by_cases hg : genus k F ≤ 1
  · rw [canonicalField_eq_bot_of_genus_le_one hF hex hg]
    refine ⟨fun hva ↦ ?_, fun hbot ↦ ?_⟩
    · have h2 := hva.two_le_dim hF
      rw [hW.dim_eq hF hex] at h2
      omega
    · exfalso
      obtain ⟨x, hx⟩ := hF.exists_transcendental
      obtain ⟨c, hc⟩ := IntermediateField.mem_bot.mp (hbot ▸ IntermediateField.mem_top (x := x))
      exact hx ⟨Polynomial.X - Polynomial.C c, Polynomial.X_sub_C_ne_zero c, by simp [hc]⟩
  · let Ω := AlgebraicClosure F
    let kbar := algebraicClosure k Ω
    have : IsAlgClosed kbar := IsAlgClosure.isAlgClosed k
    let F' := constantCompositum F kbar Ω
    let : Algebra kbar F' := constantCompositumAlgebra F kbar Ω
    have : IsScalarTower kbar F' Ω := isScalarTower_constantCompositum F kbar Ω
    have : IsScalarTower k kbar F' := isScalarTower_base_constantCompositum k F kbar Ω
    have hcomp : constantCompositum F kbar F' = ⊤ :=
      (constantCompositum_eq_top_iff F kbar Ω F').mpr rfl
    have hF' : IsFunctionField kbar F' := hF.of_constantCompositum_eq_top hcomp
    have hex' : IsIntegrallyClosedIn kbar F' := isIntegrallyClosedIn_of_isAlgClosed
    have : Algebra.IsAlgebraic k kbar := IsFunctionField.isAlgebraic_baseExtension hF hF'
    have : Algebra.IsSeparable k kbar := Algebra.IsAlgebraic.isSeparable_of_perfectField
    have : Algebra.IsIntegral F F' :=
      (isAlgebraic_of_constantCompositum_eq_top (k := k) hcomp).isIntegral
    have (P : Place k F) : Finite {P' : Place kbar F' // P'.restrict k F = P} :=
      (Place.finite_setOf_restrict_eq_of_constantCompositum_eq_top hF hcomp P).to_subtype
    have hg' : 2 ≤ genus kbar F' := by
      rw [genus_eq_genus_of_constantCompositum_eq_top hF hex hcomp]; omega
    let W' := Divisor.conorm kbar F' W
    have hcl : (Place.orderSystem hF).divisorClass W = canonicalClass hF hex :=
      (divisorClass_eq_canonicalClass_iff hF hex W).mpr
        ⟨hW.degree_eq hF hex, (hW.dim_eq hF hex).ge⟩
    have hcon := conormClassGroup_canonicalClass_of_constantCompositum_eq_top hF hex hcomp
    rw [← hcl, Divisor.conormClassGroup_divisorClass] at hcon
    have hW' : W'.IsRiemannRochDivisor (genus kbar F') :=
      isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hF' hex' hcon
    obtain ⟨h1, h2, h3⟩ := noether hF' hg' hW'
    rw [← isVeryAmple_conorm_iff_of_constantCompositum_eq_top hF hex hcomp W,
      h1, h2, h3, canonicalField_eq_top_iff_of_constantCompositum_eq_top hF hex hcomp]

end NoetherPerfect

end TauCeti

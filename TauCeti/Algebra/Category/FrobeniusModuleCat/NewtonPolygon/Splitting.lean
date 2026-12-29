/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Matrix.InvariantLattice
public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon.Basic
public import TauCeti.Algebra.Category.FrobeniusModuleCat.NewtonPolygon.CyclicBasis
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import TauCeti.Algebra.SkewMonoidAlgebra.Laurent.Quotient
import TauCeti.NumberTheory.NewtonPolygon.SkewLaurent.Splitting

/-!
# Threshold splitting and slope-zero invariant lattices

Over a difference field `(K, σ)` with a shift-invariant real additive valuation `v`,
every cyclically presented difference module admits a cyclic vector
(`HasCyclicPresentation.exists_isCyclicVector`), is finite-dimensional, and satisfies the
determinant formula for its Newton degree in any finite basis. Modules with disjoint
Newton slope supports admit no nonzero horizontal morphisms
(`subsingleton_hom_of_disjoint_slopeMultiplicity`).

When `v` is sequentially complete (as for `k⸨X⸩` with `LaurentSeries.realAddVal k`),
threshold factorization of skew Laurent operators splits every cyclically presented
module across any real slope threshold (`exists_iso_biprod_of_threshold`) and isolates
any single slope as a direct summand (`exists_iso_slope_compl`).

As a consequence, if `R` is a shift-stable principal ideal domain with fraction field `K`
on which `v` is nonnegative, any cyclically presented module admitting a full
`R`-invariant lattice has all nonzero slope multiplicities equal to zero
(`slopeMultiplicity_eq_zero_of_hasInvariantLattice`). When the image of `R` contains the
valuation ring of `v`, this gives the full slope-zero characterization of invariant
lattices (`hasInvariantLattice_iff_slopeMultiplicity_zero_eq_finrank`).

## References

* J.-P. Ramis, J. Sauloy and C. Zhang, *Local analytic classification of q-difference
  equations*, Astérisque **355** (2013), §§2.2.2–2.3.
* M. van der Put and M. Reversat, *Galois theory of q-difference equations*, Ann. Fac. Sci.
  Toulouse Math. (6) **16** (2007), §§1.3–1.4.
-/

public noncomputable section

open CategoryTheory Limits Module Multiplicative SkewMonoidAlgebra
open scoped ChangeOfRings ModuleCat.Algebra ZeroObject

universe u

namespace TauCeti.FrobeniusModuleCat

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-! ### Cyclic vectors, degree, and Hom-orthogonality -/

section Field

variable {K : Type u} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "σ" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))
local notation "Diff" => FrobeniusModuleCat (σ : K →+* K)
local notation "D" => SkewMonoidAlgebra K (Multiplicative ℤ)

private def restrictQuotEquivK {P : D} {M : Diff}
    (φ : (D ⧸ Ideal.span {P}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M) :
    (D ⧸ Ideal.span {P}) ≃ₗ[K] M.carrier :=
  ({ φ.toAddEquiv with
      map_smul' := fun a x ↦ by
        have ha : a • (1 : D) = singleOneRingHom a := by
          rw [one_def, smul_single, smul_eq_mul, mul_one]; simp [singleOneRingHom]
        rw [ModuleCat.restrictScalars.smul_def']
        exact (congrArg φ (by rw [← ha, smul_assoc, one_smul] :
          a • x = (singleOneRingHom a : D) • x)).trans (φ.map_smul _ _) } :
    (D ⧸ Ideal.span {P}) ≃ₗ[K] (ModuleCat.restrictScalars (singleOneRingHom : K →+* D)).obj
      ((skewLaurentEquivalence K).functor.obj M)).trans
    M.skewLaurentRestrictScalarsIso.toLinearEquiv.symm

/-- Every cyclically presented difference module over a field admits a cyclic vector. -/
theorem HasCyclicPresentation.exists_isCyclicVector {M : Diff}
    (hM : M.HasCyclicPresentation) :
    ∃ (n : ℕ) (e : M.carrier), IsCyclicVector K M.frobenius.toAddMonoidHom n e := by
  obtain ⟨P, hP, ⟨φ⟩⟩ := hM
  obtain ⟨u, hm, hs, h0⟩ := exists_unit_mul_monic hP
  let Q : D := (u : D) * P
  let eQ : (D ⧸ Ideal.span {Q}) ≃ₗ[D] (skewLaurentEquivalence K).functor.obj M :=
    (Submodule.quotEquivOfEq _ _ (Ideal.span_singleton_mul_left_unit u.isUnit P)).trans φ
  let eK := restrictQuotEquivK eQ
  let b := (quotientSpanBasis (hm.symm ▸ isUnit_one) h0.isUnit hs).map eK
  have heK (y : D ⧸ Ideal.span {Q}) : eK y = M.skewLaurentObjAddEquiv.symm (eQ y) := by
    simp [eK, restrictQuotEquivK, skewLaurentRestrictScalarsIso_inv_apply]; rfl
  refine ⟨P.degWidth, eK (Submodule.Quotient.mk 1), IsCyclicVector.of_basis b fun i ↦ ?_⟩
  have hsingle : (Submodule.Quotient.mk (single (ofAdd (i.val : ℤ)) (1 : K)) :
      D ⧸ Ideal.span {Q}) = single (ofAdd (i.val : ℤ)) (1 : K) • Submodule.Quotient.mk 1 := by
    rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]
  rw [Basis.map_apply, quotientSpanBasis_apply, heK, hsingle, eQ.map_smul,
    M.skewLaurentObjAddEquiv_symm_single_natCast_smul i.val (1 : K), one_smul, ← heK]
  exact (congrFun (AddMonoid.End.coe_pow _ M.frobenius.toAddMonoidHom i.val) _).symm

/-- Every cyclically presented difference module over a field is finite-dimensional. -/
theorem HasCyclicPresentation.finiteDimensional {M : Diff} (hM : M.HasCyclicPresentation) :
    FiniteDimensional K M.carrier := by
  obtain ⟨_, _, h⟩ := hM.exists_isCyclicVector; exact Module.Finite.of_basis h.basis

/-- For any cyclically presented difference module over a field, the Newton degree equals
`-v(det A)` in any finite basis. -/
theorem newtonDegree_eq_neg_untop₀_valuation_det_systemMatrix_of_hasCyclicPresentation
    (v : ShiftInvariantValuation K) {M : Diff} (hM : M.HasCyclicPresentation)
    {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K M.carrier) :
    M.newtonDegree v hM = -(v.val (M.systemMatrix b).val.det).untop₀ := by
  obtain ⟨_, _, h⟩ := hM.exists_isCyclicVector
  exact newtonDegree_eq_neg_untop₀_valuation_det_systemMatrix_of_isCyclicVector v h b

/-- Cyclically presented difference modules with disjoint Newton slope supports admit no
nonzero horizontal morphisms. -/
theorem subsingleton_hom_of_disjoint_slopeMultiplicity (v : ShiftInvariantValuation K)
    {M N : Diff} (hM : M.HasCyclicPresentation) (hN : N.HasCyclicPresentation)
    (hdisj : Disjoint (Function.support (M.slopeMultiplicity v hM))
      (Function.support (N.slopeMultiplicity v hN))) :
    Subsingleton (M ⟶ N) := by
  obtain ⟨P₁, hP₁, ⟨e₁⟩⟩ := hM; obtain ⟨P₂, hP₂, ⟨e₂⟩⟩ := hN
  have hdisj' : Disjoint (P₁.newtonSlopes v.val) (P₂.newtonSlopes v.val) :=
    Multiset.disjoint_left.mpr fun {s} hs₁ hs₂ ↦ Set.disjoint_left.mp hdisj
      (by rw [Function.mem_support, slopeMultiplicity_eq_of_cyclicPresentation v hP₁ e₁, neg_neg]
          exact (mem_newtonSlopes_iff.mp hs₁).ne')
      (by rw [Function.mem_support, slopeMultiplicity_eq_of_cyclicPresentation v hP₂ e₂, neg_neg]
          exact (mem_newtonSlopes_iff.mp hs₂).ne')
  have := subsingleton_linearMap_quotient_span_of_disjoint_newtonSlopes v.prop hP₁ hdisj'
  refine ⟨fun f g ↦ (skewLaurentEquivalence K).fullyFaithfulFunctor.map_injective ?_⟩
  let conj (h : M ⟶ N) : (D ⧸ Ideal.span {P₁}) →ₗ[D] (D ⧸ Ideal.span {P₂}) :=
    e₂.symm.toLinearMap.comp (((skewLaurentEquivalence K).functor.map h).hom.comp e₁.toLinearMap)
  apply ModuleCat.hom_ext
  refine LinearMap.ext fun x ↦ e₂.symm.injective ?_
  simpa [conj] using LinearMap.congr_fun (Subsingleton.elim (conj f) (conj g)) (e₁.symm x)

/-! ### Threshold splitting over sequentially complete valuations -/

private theorem exists_threshold_between (S : Multiset ℝ) (c : ℝ) :
    ∃ γ' : ℝ, γ' < c ∧ γ' ∉ S ∧ ∀ s ∈ S, s < c → s < γ' := by
  classical
  let T : Finset ℝ := (S.filter (· < c)).toFinset
  by_cases hT : T.Nonempty
  · have hmax := (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp (T.max'_mem hT))).2
    refine ⟨(T.max' hT + c) / 2, by linarith, fun hm ↦ ?_, fun s hs hsc ↦ ?_⟩
    · have := T.le_max' _ (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hm, by linarith⟩))
      linarith
    · have := T.le_max' s (Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hs, hsc⟩))
      linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hT
    exact ⟨c - 1, by linarith, fun hm ↦ by
      have : c - 1 ∈ T := Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hm, by linarith⟩)
      simp [hT] at this, fun s hs hsc ↦ by
      have : s ∈ T := Multiset.mem_toFinset.mpr (Multiset.mem_filter.mpr ⟨hs, hsc⟩)
      simp [hT] at this⟩

private theorem slopeMultiplicity_of_inverse_quotient (v : ShiftInvariantValuation K)
    {Q : D} (hQ : Q ≠ 0) (μ : ℝ) :
    ((skewLaurentEquivalence K).inverse.obj (ModuleCat.of D (D ⧸ Ideal.span {Q}))).slopeMultiplicity
      v ⟨Q, hQ, ⟨((skewLaurentEquivalence K).counitIso.app
        (ModuleCat.of D (D ⧸ Ideal.span {Q}))).symm.toLinearEquiv⟩⟩ μ =
      (Q.newtonSlopes v.val).count (-μ) := by
  rw [slopeMultiplicity_eq_of_cyclicPresentation v hQ
    ((skewLaurentEquivalence K).counitIso.app
      (ModuleCat.of D (D ⧸ Ideal.span {Q}))).symm.toLinearEquiv μ,
    count_newtonSlopes]

private def skewLaurentInverseBiprodIso (X₁ X₂ : ModuleCat.{u} D) :
    (skewLaurentEquivalence K).inverse.obj (X₁ ⊞ X₂) ≅
      (skewLaurentEquivalence K).inverse.obj X₁ ⊞ (skewLaurentEquivalence K).inverse.obj X₂ :=
  let G := (skewLaurentEquivalence K).inverse
  { hom := biprod.lift (G.map biprod.fst) (G.map biprod.snd)
    inv := biprod.desc (G.map biprod.inl) (G.map biprod.inr)
    hom_inv_id := by
      rw [biprod.lift_desc, ← G.map_comp, ← G.map_comp, ← G.map_add, biprod.total, G.map_id]
    inv_hom_id := by
      apply biprod.hom_ext <;> apply biprod.hom_ext' <;> simp [G] }

section Complete

variable (v : ShiftInvariantValuation K) (hcomplete : v.val.IsSeqComplete)
include hcomplete

/-- Over a sequentially complete shift-invariant valuation, every real threshold `γ` splits
a cyclically presented module into a direct sum of cyclically presented submodules with
slopes `≤ γ` and `> γ`. -/
theorem exists_iso_biprod_of_threshold (M : Diff) (hM : M.HasCyclicPresentation) (γ : ℝ) :
    ∃ (M₁ M₂ : Diff) (h₁ : M₁.HasCyclicPresentation) (h₂ : M₂.HasCyclicPresentation),
      Nonempty (M ≅ M₁ ⊞ M₂) ∧
      (∀ μ, M₁.slopeMultiplicity v h₁ μ = if μ ≤ γ then M.slopeMultiplicity v hM μ else 0) ∧
      (∀ μ, M₂.slopeMultiplicity v h₂ μ = if γ < μ then M.slopeMultiplicity v hM μ else 0) := by
  obtain ⟨P, hP, ⟨e⟩⟩ := hM
  obtain ⟨γ', hγ'lt, hγ'not, hγ'gt⟩ := exists_threshold_between (P.newtonSlopes v.val) (-γ)
  obtain ⟨R, Q', _, hR0, _, hRsl, _, hQ'0, _, hQ'sl, eSplit, _⟩ :=
    exists_linearEquiv_quotient_span_prod_of_notMem_newtonSlopes hcomplete v.prop hP hγ'not rfl
  have hRne : R ≠ 0 := ne_zero_of_coeff_ne_zero hR0
  have hQ'ne : Q' ≠ 0 := ne_zero_of_coeff_ne_zero hQ'0
  let F := skewLaurentEquivalence K
  let X₁ : ModuleCat.{u} D := ModuleCat.of D (D ⧸ Ideal.span {Q'})
  let X₂ : ModuleCat.{u} D := ModuleCat.of D (D ⧸ Ideal.span {R})
  let M₁ : Diff := F.inverse.obj X₁
  let M₂ : Diff := F.inverse.obj X₂
  have h₁ : M₁.HasCyclicPresentation := ⟨Q', hQ'ne, ⟨(F.counitIso.app X₁).symm.toLinearEquiv⟩⟩
  have h₂ : M₂.HasCyclicPresentation := ⟨R, hRne, ⟨(F.counitIso.app X₂).symm.toLinearEquiv⟩⟩
  let eD : F.functor.obj M ≅ X₁ ⊞ X₂ :=
    (e.symm.trans (eSplit.trans (LinearEquiv.prodComm D _ _))).toModuleIso ≪≫
      (ModuleCat.biprodIsoProd X₁ X₂).symm
  refine ⟨M₁, M₂, h₁, h₂,
    ⟨F.unitIso.app M ≪≫ F.inverse.mapIso eD ≪≫ skewLaurentInverseBiprodIso X₁ X₂⟩,
    fun μ ↦ ?_, fun μ ↦ ?_⟩
  · rw [slopeMultiplicity_of_inverse_quotient v hQ'ne μ, hQ'sl, Multiset.count_filter,
      slopeMultiplicity_eq_of_cyclicPresentation v hP e μ, ← count_newtonSlopes]
    split_ifs with h1 h2 h2
    · rfl
    · by_cases hm : -μ ∈ P.newtonSlopes v.val
      · exact (lt_asymm h1 (hγ'gt (-μ) hm (by linarith))).elim
      · exact Multiset.count_eq_zero.mpr hm
    · exact absurd (by linarith : γ' < -μ) h1
    · rfl
  · rw [slopeMultiplicity_of_inverse_quotient v hRne μ, hRsl, Multiset.count_filter,
      slopeMultiplicity_eq_of_cyclicPresentation v hP e μ, ← count_newtonSlopes]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (by linarith : γ < μ) h2
    · by_cases hm : -μ ∈ P.newtonSlopes v.val
      · exact (h1 (hγ'gt (-μ) hm (by linarith))).elim
      · exact (Multiset.count_eq_zero.mpr hm).symm
    · rfl

/-- Every real slope `μ` splits a cyclically presented module into a pure summand of
slope `μ` and a complementary summand whose slopes are strictly below or strictly above `μ`. -/
theorem exists_iso_slope_compl (M : Diff) (hM : M.HasCyclicPresentation) (μ : ℝ) :
    ∃ (M_eq M_lt M_gt : Diff)
      (h_eq : M_eq.HasCyclicPresentation) (h_lt : M_lt.HasCyclicPresentation)
      (h_gt : M_gt.HasCyclicPresentation),
      Nonempty (M ≅ M_eq ⊞ (M_lt ⊞ M_gt)) ∧
      (∀ ν, M_eq.slopeMultiplicity v h_eq ν = if ν = μ then M.slopeMultiplicity v hM μ else 0) ∧
      (∀ ν, M_lt.slopeMultiplicity v h_lt ν = if ν < μ then M.slopeMultiplicity v hM ν else 0) ∧
      (∀ ν, M_gt.slopeMultiplicity v h_gt ν = if μ < ν then M.slopeMultiplicity v hM ν else 0) := by
  obtain ⟨M_le, M_gt, h_le, h_gt, ⟨e₁⟩, hsl_le, hsl_gt⟩ :=
    exists_iso_biprod_of_threshold v hcomplete M hM μ
  let S : Finset ℝ := (finite_support_slopeMultiplicity v M_le h_le).toFinset
  obtain ⟨γ', hγ'lt, _, hγ'gt⟩ := exists_threshold_between S.val μ
  obtain ⟨M_lt, M_eq, h_lt, h_eq, ⟨e₂⟩, hsl_lt, hsl_eq⟩ :=
    exists_iso_biprod_of_threshold v hcomplete M_le h_le γ'
  refine ⟨M_eq, M_lt, M_gt, h_eq, h_lt, h_gt,
    ⟨e₁ ≪≫ biprod.mapIso e₂ (Iso.refl M_gt) ≪≫
      biprod.mapIso (biprod.braiding M_lt M_eq) (Iso.refl M_gt) ≪≫
      biprod.associator M_eq M_lt M_gt⟩, fun ν ↦ ?_, fun ν ↦ ?_, hsl_gt⟩
  · rw [hsl_eq, hsl_le]
    by_cases hνμ : ν = μ
    · subst ν; simp [hγ'lt]
    · simp only [hνμ, ↓reduceIte]; split_ifs with h1 h2
      · by_contra hne
        have hmem : ν ∈ S.val :=
          (finite_support_slopeMultiplicity v M_le h_le).mem_toFinset.mpr
            (by rw [Function.mem_support, hsl_le, ite_eq_left h2]; exact hne)
        exact (hγ'gt ν hmem (lt_of_le_of_ne h2 hνμ)).not_gt h1
      · rfl
      · rfl
  · rw [hsl_lt, hsl_le]
    by_cases hlt : ν < μ
    · rw [ite_eq_left hlt, ite_eq_left hlt.le]
      split_ifs with h1
      · rfl
      · by_contra hne
        have hmem : ν ∈ S.val :=
          (finite_support_slopeMultiplicity v M_le h_le).mem_toFinset.mpr
            (by rw [Function.mem_support, hsl_le, ite_eq_left hlt.le]; exact Ne.symm hne)
        exact h1 (hγ'gt ν hmem hlt).le
    · rw [ite_eq_right hlt]
      split_ifs with h1 h2
      · exact (hlt (lt_of_le_of_lt h1 hγ'lt)).elim
      · rfl
      · rfl

/-! ### Slope-zero characterization of invariant lattices -/

/-- Over a sequentially complete valued difference field, a cyclically presented module with a
full invariant lattice over a shift-stable PID of nonnegative valuation has no nonzero slopes. -/
theorem slopeMultiplicity_eq_zero_of_hasInvariantLattice
    {R : Type u} [CommRing R] [IsPrincipalIdealRing R] [Algebra R K] [IsFractionRing R K]
    {ρ : R ≃+* R} (hρ : Function.Semiconj (algebraMap R K) ρ σ)
    (hvR : ∀ r : R, 0 ≤ v.val (algebraMap R K r))
    {M : Diff} (hM : M.HasCyclicPresentation) (hL : M.HasInvariantLattice R)
    {μ : ℝ} (hμ : μ ≠ 0) :
    M.slopeMultiplicity v hM μ = 0 := by
  by_contra hne
  obtain ⟨M_eq, M_lt, M_gt, h_eq, _, _, ⟨e⟩, hs_eq, _, _⟩ :=
    exists_iso_slope_compl v hcomplete M hM μ
  let π : M ⟶ M_eq := e.hom ≫ biprod.fst
  have hsurj : Function.Surjective π.hom.f := fun y ↦
    ⟨(biprod.inl ≫ e.inv).hom.f y, by
      simp [π, ← ModuleCat.comp_apply, ← comp_hom_f, Category.assoc]⟩
  obtain ⟨b, B, hB⟩ := (hL.of_surjective π hsurj).exists_systemMatrix_eq_map hρ
  have hu : IsUnit B.val.det := (Matrix.isUnit_iff_isUnit_det B.val).mp B.isUnit
  have hdet_val : v.val (M_eq.systemMatrix b).val.det = 0 := by
    rw [hB, Matrix.GeneralLinearGroup.map, Units.coe_map, RingHom.coe_toMonoidHom,
      ← RingHom.map_det]
    have hmul : v.val (algebraMap R K B.val.det) +
        v.val (algebraMap R K (hu.unit⁻¹ : Rˣ).val) = 0 := by
      rw [← v.val.map_mul, ← map_mul, hu.mul_val_inv, map_one, v.val.map_one]
    have h1 := hvR B.val.det
    have h2 := hvR (hu.unit⁻¹ : Rˣ).val
    cases ha : v.val (algebraMap R K B.val.det) with
    | top => rw [ha, top_add] at hmul; exact absurd hmul WithTop.top_ne_coe
    | coe a =>
      cases hc : v.val (algebraMap R K (hu.unit⁻¹ : Rˣ).val) with
      | top => rw [ha, hc, add_top] at hmul; exact absurd hmul WithTop.top_ne_coe
      | coe c =>
        rw [ha, hc, ← WithTop.coe_add, ← WithTop.coe_zero, WithTop.coe_eq_coe] at hmul
        rw [ha, ← WithTop.coe_zero, WithTop.coe_le_coe] at h1
        rw [hc, ← WithTop.coe_zero, WithTop.coe_le_coe] at h2
        exact WithTop.coe_eq_coe.mpr (by linarith)
  have hdeg0 : M_eq.newtonDegree v h_eq = 0 := by
    rw [newtonDegree_eq_neg_untop₀_valuation_det_systemMatrix_of_hasCyclicPresentation v h_eq b,
      hdet_val, WithTop.untop₀_zero, neg_zero]
  have hdegμ : M_eq.newtonDegree v h_eq = μ * (M.slopeMultiplicity v hM μ : ℝ) := by
    rw [newtonDegree_def, finsum_eq_single _ μ (fun ν hν ↦ by simp [hs_eq, hν]), hs_eq]; simp
  exact mul_ne_zero hμ (Nat.cast_ne_zero.mpr hne) (hdegμ.symm.trans hdeg0)

/-- Over a sequentially complete valued difference field, a cyclically presented module with a
full invariant lattice over a shift-stable PID of nonnegative valuation has slope-zero
multiplicity equal to its rank. -/
theorem slopeMultiplicity_zero_eq_finrank_of_hasInvariantLattice
    {R : Type u} [CommRing R] [IsPrincipalIdealRing R] [Algebra R K] [IsFractionRing R K]
    {ρ : R ≃+* R} (hρ : Function.Semiconj (algebraMap R K) ρ σ)
    (hvR : ∀ r : R, 0 ≤ v.val (algebraMap R K r))
    {M : Diff} (hM : M.HasCyclicPresentation) (hL : M.HasInvariantLattice R) :
    M.slopeMultiplicity v hM 0 = finrank K M.carrier := by
  rw [← finsum_slopeMultiplicity_eq_finrank v M hM, finsum_eq_single _ 0]
  exact fun _ hμ ↦ slopeMultiplicity_eq_zero_of_hasInvariantLattice v hcomplete hρ hvR hM hL hμ

/-- Over a sequentially complete valued difference field, when a shift-stable PID `R` maps
onto the valuation ring of `v`, a cyclically presented module admits a full `R`-invariant
lattice if and only if its slope-zero multiplicity equals its rank. -/
theorem hasInvariantLattice_iff_slopeMultiplicity_zero_eq_finrank
    {R : Type u} [CommRing R] [IsPrincipalIdealRing R] [Algebra R K] [IsFractionRing R K]
    {ρ : R ≃+* R} (hρ : Function.Semiconj (algebraMap R K) ρ σ)
    (hvR : ∀ r : R, 0 ≤ v.val (algebraMap R K r))
    (hR : ∀ z : K, 0 ≤ v.val z → z ∈ (algebraMap R K).range)
    {M : Diff} (hM : M.HasCyclicPresentation) :
    M.HasInvariantLattice R ↔ M.slopeMultiplicity v hM 0 = finrank K M.carrier := by
  refine ⟨slopeMultiplicity_zero_eq_finrank_of_hasInvariantLattice v hcomplete hρ hvR hM,
    fun hm ↦ ?_⟩
  obtain ⟨n, e, h⟩ := hM.exists_isCyclicVector
  have hn : n = finrank K M.carrier := by rw [finrank_eq_card_basis h.basis, Fintype.card_fin]
  have hspan := invariant_span_of_slopeMultiplicity_zero_eq v h hR (hm.trans hn.symm)
  exact hasInvariantLattice_iff.mpr ⟨Submodule.span R (Set.range h.basis), inferInstance, hspan⟩

end Complete

end Field

/-! ### Scalar extension of cyclic presentations -/

section ExtendScalars

variable {K : Type u} [Field K] [MulSemiringAction (Multiplicative ℤ) K]

local notation "σK" => MulSemiringAction.toRingEquiv (Multiplicative ℤ) K (ofAdd (1 : ℤ))

/-- Equivariant scalar extension from a difference field to a nontrivial commutative
difference ring preserves cyclic presentations. -/
theorem HasCyclicPresentation.extendScalars
    {L : Type u} [CommRing L] [Nontrivial L] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+* L)
    (hf : f.comp (σK : K →+* K) =
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (ofAdd (1 : ℤ)) : L →+* L).comp f)
    {M : FrobeniusModuleCat (σK : K →+* K)} (hM : M.HasCyclicPresentation) :
    ((FrobeniusModuleCat.extendScalars f hf).obj M).HasCyclicPresentation := by
  obtain ⟨_, _, h⟩ := hM.exists_isCyclicVector
  exact hasCyclicPresentation_of_isCyclicVector (isCyclicVector_extendScalars f hf h)

/-- Equivariant scalar extension scaling valuations by `r > 0` preserves the slope multiplicity
of any cyclically presented module after scaling the slope by `r`. -/
theorem slopeMultiplicity_extendScalars_of_hasCyclicPresentation
    {L : Type u} [Field L] [MulSemiringAction (Multiplicative ℤ) L]
    (f : K →+* L)
    (hf : f.comp (σK : K →+* K) =
      (MulSemiringAction.toRingEquiv (Multiplicative ℤ) L (ofAdd (1 : ℤ)) : L →+* L).comp f)
    {vK : AddValuation K (WithTop ℝ)} (vL : ShiftInvariantValuation L)
    {r : ℝ} (hr : 0 < r) (hval : ∀ x : K, vL.val (f x) = (vK x).map (r * ·))
    {M : FrobeniusModuleCat (σK : K →+* K)} (hM : M.HasCyclicPresentation) (μ : ℝ) :
    ((FrobeniusModuleCat.extendScalars f hf).obj M).slopeMultiplicity vL
        (hM.extendScalars f hf) (r * μ) =
      M.slopeMultiplicity ⟨vK, f.addValuation_smul_eq_of_comp hf vL hr.ne' hval⟩ hM μ := by
  obtain ⟨_, _, h⟩ := hM.exists_isCyclicVector
  exact slopeMultiplicity_extendScalars_of_isCyclicVector f hf vL hr hval h μ

end ExtendScalars

end TauCeti.FrobeniusModuleCat

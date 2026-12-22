/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps
public import Mathlib.NumberTheory.Modular
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Horodisc
public import TauCeti.NumberTheory.ModularForms.Terry.AllCuspResiduePairing
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
/-! # Finite-index compactness for the all-cusp residue obstruction -/
open scoped Complex.UnitDisc ComplexConjugate Manifold Matrix MatrixGroups Pointwise Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
public noncomputable section
namespace TauCeti.Terry
/-- Componentwise meromorphy gives the sum-of-products Laurent expansion of the pairing. -/
theorem meromorphicAt_cuspFunction_pairedScalar_and_laurentQExpansion
    {ι : Type*} [Fintype ι] (width : ℝ) (F G : ℍ → ι → ℂ)
    (hF : ∀ i, MeromorphicAt
      (UpperHalfPlane.cuspFunction width (fun z ↦ F z i)) 0)
    (hG : ∀ i, MeromorphicAt
      (UpperHalfPlane.cuspFunction width (fun z ↦ G z i)) 0) :
    MeromorphicAt (UpperHalfPlane.cuspFunction width (pairedScalar F G)) 0 ∧
      UpperHalfPlane.laurentQExpansion width (pairedScalar F G) =
        ∑ i, UpperHalfPlane.laurentQExpansion width (fun z ↦ F z i) *
          UpperHalfPlane.laurentQExpansion width (fun z ↦ G z i) := by
  classical
  have haux : ∀ s : Finset ι,
      MeromorphicAt
          (UpperHalfPlane.cuspFunction width (fun z ↦ ∑ i ∈ s, F z i * G z i)) 0 ∧
        UpperHalfPlane.laurentQExpansion width (fun z ↦ ∑ i ∈ s, F z i * G z i) =
          ∑ i ∈ s, UpperHalfPlane.laurentQExpansion width (fun z ↦ F z i) *
            UpperHalfPlane.laurentQExpansion width (fun z ↦ G z i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
        have hiMer : MeromorphicAt
            (UpperHalfPlane.cuspFunction width (fun z ↦ F z i * G z i)) 0 :=
          UpperHalfPlane.meromorphicAt_cuspFunction_mul (hF i) (hG i)
        have hfun : (fun z : ℍ ↦ ∑ j ∈ insert i s, F z j * G z j) =
            (fun z ↦ F z i * G z i) + fun z ↦ ∑ j ∈ s, F z j * G z j := by
          funext z
          simp only [Finset.sum_insert hi, Pi.add_apply]
        rw [hfun]
        refine ⟨UpperHalfPlane.meromorphicAt_cuspFunction_add hiMer ih.1, ?_⟩
        rw [UpperHalfPlane.laurentQExpansion_add hiMer ih.1,
          show (fun z ↦ F z i * G z i) = (fun z ↦ F z i) * (fun z ↦ G z i) by rfl,
          UpperHalfPlane.laurentQExpansion_mul (hF i) (hG i), ih.2,
          Finset.sum_insert hi]
  have hpair : pairedScalar F G = fun z ↦ ∑ i ∈ (Finset.univ : Finset ι), F z i * G z i := by
    funext z
    simp [pairedScalar]
  rw [hpair]; simpa using haux Finset.univ
private theorem laurent_antidiagonal_reindex (x y : LaurentSeries ℂ) (T : Finset (ℤ × ℤ))
    (hT : Finset.antidiagonal x.isPWO_support y.isPWO_support 0 = T) :
    (∑ ij ∈ T, x.coeff ij.1 * y.coeff ij.2) = ∑ n ∈ T.image Prod.fst,
      x.coeff n * y.coeff (-n) := by
  classical
  have hinj : Set.InjOn Prod.fst (T : Set (ℤ × ℤ)) := by
    intro ij hij kl hkl hfst; apply Prod.ext
    · exact hfst
    · have hij' : ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support 0 := by rwa [hT]
      have hkl' : kl ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support 0 := by rwa [hT]
      rcases Finset.mem_antidiagonal.mp hij' with ⟨_, _, hij0⟩
      rcases Finset.mem_antidiagonal.mp hkl' with ⟨_, _, hkl0⟩; omega
  symm; rw [Finset.sum_image hinj]; apply Finset.sum_congr rfl
  intro ij hij
  have hij' : ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support 0 := by rwa [hT]
  rcases Finset.mem_antidiagonal.mp hij' with ⟨_, _, hij0⟩; congr 2; omega
private theorem laurent_antidiagonal_image_subset_Icc (p q : ℤ) (x y : LaurentSeries ℂ)
    (T : Finset (ℤ × ℤ)) (hT : Finset.antidiagonal x.isPWO_support y.isPWO_support 0 = T)
    (hx : ∀ n < p, x.coeff n = 0) (hy : ∀ n < q, y.coeff n = 0) :
    T.image Prod.fst ⊆ Finset.Icc p (-q) := by
  intro n hn; obtain ⟨ij, hij, rfl⟩ := Finset.mem_image.mp hn
  have hij' : ij ∈ Finset.antidiagonal x.isPWO_support y.isPWO_support 0 := by rwa [hT]
  rcases Finset.mem_antidiagonal.mp hij' with ⟨hxi, hyj, hij0⟩
  rw [HahnSeries.mem_support] at hxi hyj; rw [Finset.mem_Icc]; constructor
  · by_contra hlt; exact hxi (hx ij.1 (by omega))
  · have hq : q ≤ ij.2 := by
      by_contra hlt; exact hyj (hy ij.2 (by omega))
    omega
/-- Two lower cutoffs make the constant product coefficient the convolution on `p ≤ n ≤ -q`. -/
theorem laurentSeries_coeff_zero_mul_eq_sum_Icc (p q : ℤ) (x y : LaurentSeries ℂ)
    (hx : ∀ n < p, x.coeff n = 0) (hy : ∀ n < q, y.coeff n = 0) :
    (x * y).coeff 0 = ∑ n ∈ Finset.Icc p (-q), x.coeff n * y.coeff (-n) := by
  classical
  rw [HahnSeries.coeff_mul]
  generalize hT : Finset.antidiagonal x.isPWO_support y.isPWO_support 0 = T
  change (∑ ij ∈ T, x.coeff ij.1 * y.coeff ij.2) = _
  rw [laurent_antidiagonal_reindex x y T hT]
  apply Finset.sum_subset (laurent_antidiagonal_image_subset_Icc p q x y T hT hx hy)
  intro n _hnI hnT
  by_contra hne
  have hxn : x.coeff n ≠ 0 := left_ne_zero_of_mul hne
  have hyn : y.coeff (-n) ≠ 0 := right_ne_zero_of_mul hne
  have hxmem : n ∈ x.support := by rwa [HahnSeries.mem_support]
  have hymem : -n ∈ y.support := by rwa [HahnSeries.mem_support]
  apply hnT
  exact Finset.mem_image.mpr ⟨(n, -n), hT ▸
    Finset.mem_antidiagonal.mpr ⟨hxmem, hymem, by omega⟩, rfl⟩
/-- Vector Laurent coefficients give the finite contragredient constant pairing. -/
theorem laurentSeries_coeff_zero_sum_mul_eq_finiteCoefficientPairing
    {ι : Type*} [Fintype ι] (p q : ℤ) (A B : ι → LaurentSeries ℂ)
    (a b : ℤ → ι → ℂ)
    (hA : ∀ i n, (A i).coeff n = a n i) (hB : ∀ i n, (B i).coeff n = b n i)
    (ha : ∀ n < p, a n = 0) (hb : ∀ n < q, b n = 0) :
    (∑ i, A i * B i).coeff 0 = finiteCoefficientPairing p q a b := by
  classical
  rw [finiteCoefficientPairing]
  calc
    (∑ i, A i * B i).coeff 0 = ∑ i, (A i * B i).coeff 0 := by simp
    _ = ∑ i, ∑ n ∈ Finset.Icc p (-q), (A i).coeff n * (B i).coeff (-n) := by
      apply Finset.sum_congr rfl
      intro i _
      exact laurentSeries_coeff_zero_mul_eq_sum_Icc p q (A i) (B i)
        (fun n hn ↦ by rw [hA]; exact congrFun (ha n hn) i)
        (fun n hn ↦ by rw [hB]; exact congrFun (hb n hn) i)
    _ = ∑ n ∈ Finset.Icc p (-q), ∑ i, (A i).coeff n * (B i).coeff (-n) := by
      rw [Finset.sum_comm]
    _ = ∑ n ∈ Finset.Icc p (-q), a n ⬝ᵥ b (-n) := by
      simp only [hA, hB, dotProduct]
/-- The paired cusp function has the finite coefficient pairing as its constant term. -/
theorem laurentQExpansion_pairedScalar_coeff_zero_eq_finiteCoefficientPairing
    {ι : Type*} [Fintype ι] (width : ℝ) (F G : ℍ → ι → ℂ) (p q : ℤ)
    (a b : ℤ → ι → ℂ)
    (hF : ∀ i, MeromorphicAt (UpperHalfPlane.cuspFunction width (fun z ↦ F z i)) 0)
    (hG : ∀ i, MeromorphicAt (UpperHalfPlane.cuspFunction width (fun z ↦ G z i)) 0)
    (ha : ∀ n < p, a n = 0) (hb : ∀ n < q, b n = 0)
    (hcoeffF : ∀ i n, (UpperHalfPlane.laurentQExpansion width (fun z ↦ F z i)).coeff n = a n i)
    (hcoeffG : ∀ i n, (UpperHalfPlane.laurentQExpansion width (fun z ↦ G z i)).coeff n = b n i) :
    (UpperHalfPlane.laurentQExpansion width (pairedScalar F G)).coeff 0 =
      finiteCoefficientPairing p q a b := by
  rw [(meromorphicAt_cuspFunction_pairedScalar_and_laurentQExpansion width F G hF hG).2]
  exact laurentSeries_coeff_zero_sum_mul_eq_finiteCoefficientPairing p q _ _ a b
    hcoeffF hcoeffG ha hb
/-- The residue of `H(q) dq/q` is coeff₀ of `H`, including when `H` has a pole. -/
theorem residue_cuspFunction_div_eq_laurentQExpansion_coeff_zero
    (width : ℝ) (hwidth : 0 < width) (F : ℍ → ℂ)
    (hF : MeromorphicAt (UpperHalfPlane.cuspFunction width F) 0) :
    Contour.residue (fun q ↦ UpperHalfPlane.cuspFunction width F q / q) 0 =
      (UpperHalfPlane.laurentQExpansion width F).coeff 0 := by
  obtain ⟨k, hk⟩ := UpperHalfPlane.exists_neg_le_meromorphicOrderAt_cuspFunction width F
  let ψ := UpperHalfPlane.cuspFunction width
    (fun τ ↦ Function.Periodic.qParam width τ ^ k * F τ)
  have hψ : AnalyticAt ℂ ψ 0 :=
    UpperHalfPlane.analyticAt_cuspFunction_qParam_pow_mul hF hk
  have heq : (fun q ↦ UpperHalfPlane.cuspFunction width F q / q) =ᶠ[𝓝[≠] 0]
      fun q ↦ ψ q / (q - 0) ^ (k + 1) := by
    filter_upwards [UpperHalfPlane.cuspFunction_qParam_pow_mul_eventuallyEq
      hwidth k F, self_mem_nhdsWithin] with z hz hz0
    dsimp only [ψ]
    rw [hz, sub_zero, pow_succ]
    field_simp [Set.mem_compl_singleton_iff.mp hz0]
  rw [Contour.residue_congr_nhdsNE heq,
    Contour.residue_div_sub_pow_of_analyticAt hψ k]
  calc
    iteratedDeriv k ψ 0 / (k.factorial : ℂ) =
        (UpperHalfPlane.qExpansion width
          (fun τ ↦ Function.Periodic.qParam width τ ^ k * F τ)).coeff k := by
      rw [UpperHalfPlane.qExpansion_coeff]
      simp [ψ, div_eq_mul_inv, mul_comm]
    _ = (UpperHalfPlane.laurentQExpansion width F).coeff 0 := by
      rw [← UpperHalfPlane.laurentQExpansion_coeff_natCast_sub hwidth hF hk]
      congr 1
      omega
variable {G : Type*} [Group G]
/-- Canonical right-coset representatives for a finite-index subgroup. -/
def finiteIndexRightRepresentatives (H : Subgroup G) [H.FiniteIndex] : Finset G := by
  classical
  letI : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  exact Finset.univ.image fun q : G ⧸ H ↦ q.out
/-- Every element factors as a chosen right representative times a subgroup element. -/
theorem exists_mem_finiteIndexRightRepresentatives_mul
    (H : Subgroup G) [H.FiniteIndex] (g : G) :
    ∃ r ∈ finiteIndexRightRepresentatives H, ∃ h : H, g = r * h := by
  classical
  let _ : Fintype (G ⧸ H) := Subgroup.fintypeQuotientOfFiniteIndex
  let q : G ⧸ H := QuotientGroup.mk g
  refine ⟨q.out, ?_, ?_⟩
  · exact Finset.mem_image.mpr ⟨q, Finset.mem_univ _, rfl⟩
  · obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g
    refine ⟨h⁻¹, ?_⟩
    rw [hh]
    simp
/-- The representatives cover the group by right translates of the subgroup. -/
theorem iUnion_finiteIndexRightRepresentatives_mul_subgroup
    (H : Subgroup G) [H.FiniteIndex] :
    ⋃ r ∈ finiteIndexRightRepresentatives H, r • (H : Set G) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨r, hr, h, hg⟩ := exists_mem_finiteIndexRightRepresentatives_mul H g
  refine ⟨r, hr, ?_⟩
  rw [Set.mem_smul_set_iff_inv_smul_mem, smul_eq_mul, hg]
  simp
/-- Left representatives oriented so that `g = h * r` gives `g • z = h • (r • z)`. -/
def finiteIndexLeftRepresentatives (H : Subgroup G) [H.FiniteIndex] : Finset G := by
  classical
  exact Finset.image (fun r ↦ r⁻¹) (finiteIndexRightRepresentatives H)
/-- Every element factors as a subgroup element times a chosen left representative. -/
theorem exists_mem_finiteIndexLeftRepresentatives_mul
    (H : Subgroup G) [H.FiniteIndex] (g : G) :
    ∃ r ∈ finiteIndexLeftRepresentatives H, ∃ h : H, g = h * r := by
  classical
  obtain ⟨r, hr, h, hg⟩ := exists_mem_finiteIndexRightRepresentatives_mul H g⁻¹
  refine ⟨r⁻¹, Finset.mem_image.mpr ⟨r, hr, rfl⟩, h⁻¹, ?_⟩
  simpa only [_root_.mul_inv_rev, inv_inv, Subgroup.coe_inv] using congrArg Inv.inv hg
/-- Chosen left representatives give a finite cover by subgroup translates. -/
theorem iUnion_subgroup_mul_finiteIndexLeftRepresentatives
    (H : Subgroup G) [H.FiniteIndex] :
    ⋃ r ∈ finiteIndexLeftRepresentatives H, MulOpposite.op r • (H : Set G) = Set.univ := by
  ext g
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  obtain ⟨r, hr, h, hg⟩ := exists_mem_finiteIndexLeftRepresentatives_mul H g
  refine ⟨r, hr, ?_⟩
  rw [hg]
  exact mem_rightCoset r h.property
section Action
variable {X : Type*} [MulAction G X]
/-- The finite enlargement of a set by the chosen left-coset representatives. -/
def finiteIndexLeftTranslate (H : Subgroup G) [H.FiniteIndex] (K : Set X) : Set X :=
  ⋃ r ∈ finiteIndexLeftRepresentatives H, r • K
/-- A finite enlargement by coset representatives preserves compactness. -/
theorem isCompact_finiteIndexLeftTranslate [TopologicalSpace X] [ContinuousConstSMul G X]
    (H : Subgroup G) [H.FiniteIndex] {K : Set X} (hK : IsCompact K) :
    IsCompact (finiteIndexLeftTranslate H K) := by
  exact (finiteIndexLeftRepresentatives H).isCompact_biUnion fun r _ ↦ hK.smul r
/-- A finite enlargement of a `G`-orbit cover meets every orbit of finite-index `H`. -/
theorem finiteIndexLeftTranslate_meets_orbits
    (H : Subgroup G) [H.FiniteIndex] (F : Set X)
    (hF : ∀ z : X, ∃ g : G, ∃ y ∈ F, z = g • y) :
    ∀ z : X, ∃ h : H, ∃ y ∈ finiteIndexLeftTranslate H F, z = (h : G) • y := by
  intro z
  obtain ⟨g, y, hy, hzy⟩ := hF z
  obtain ⟨r, hr, h, hg⟩ := exists_mem_finiteIndexLeftRepresentatives_mul H g
  refine ⟨h, r • y, ?_, ?_⟩
  · exact Set.mem_iUnion_of_mem r (Set.mem_iUnion_of_mem hr ⟨y, hy, rfl⟩)
  · simpa only [hg, mul_smul] using hzy
end Action
section ModularGroup
open _root_.UpperHalfPlane
/-- The compact part of a finite-index modular fundamental domain below height `Y`. -/
def finiteIndexTruncatedFundamentalDomain
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (Y : ℝ) : Set ℍ :=
  finiteIndexLeftTranslate H (ModularGroup.truncatedFundamentalDomain Y)
theorem isCompact_finiteIndexTruncatedFundamentalDomain
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (Y : ℝ) :
    IsCompact (finiteIndexTruncatedFundamentalDomain H Y) :=
  isCompact_finiteIndexLeftTranslate H (ModularGroup.isCompact_truncatedFundamentalDomain Y)
/-- A fundamental-domain translate lands in its compact truncation or a cusp horodisc. -/
theorem finiteIndex_fundamentalDomain_truncation_dichotomy
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (Y : ℝ) (z : ℍ) :
    ∃ h : H, ∃ r ∈ finiteIndexLeftRepresentatives H, ∃ w : ℍ,
      w ∈ ModularGroup.fd ∧ z = (h : SL(2, ℤ)) • (r • w) ∧
        (r • w ∈ finiteIndexTruncatedFundamentalDomain H Y ∨ Y < w.im) := by
  obtain ⟨g, hg⟩ := ModularGroup.exists_smul_mem_fd z
  obtain ⟨r, hr, h, hgr⟩ := exists_mem_finiteIndexLeftRepresentatives_mul H g⁻¹
  refine ⟨h, r, hr, g • z, hg, ?_, ?_⟩
  · calc
      z = g⁻¹ • (g • z) := (inv_smul_smul g z).symm
      _ = ((h : SL(2, ℤ)) * r) • (g • z) := by rw [hgr]
      _ = (h : SL(2, ℤ)) • (r • (g • z)) := mul_smul _ _ _
  · rcases le_or_gt (g • z).im Y with hY | hY
    · exact Or.inl (Set.mem_iUnion_of_mem r
        (Set.mem_iUnion_of_mem hr ⟨g • z, ⟨hg, hY⟩, rfl⟩))
    · exact Or.inr hY
/-- A modular translate of infinity is a cusp point of the finite-index projective image. -/
theorem isCuspPoint_sl2zToPSL2R_smul_infty
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (r : SL(2, ℤ)) :
    (H.map sl2zToPSL2R).IsCuspPoint
      (sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ)) := by
  let a : SL(2, ℤ) := r * ModularGroup.T * r⁻¹
  obtain ⟨n, hn, -, han⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero (H := H) H.index_ne_zero a
  let q : H.map sl2zToPSL2R :=
    ⟨sl2zToPSL2R (a ^ n), Subgroup.mem_map_of_mem sl2zToPSL2R han⟩
  apply Subgroup.isCuspPoint_iff_exists_mem_stabilizer_isParabolic.mpr
  refine ⟨q, ?_, ?_⟩
  · apply MulAction.mem_stabilizer_iff.mpr
    change sl2zToPSL2R (a ^ n) •
      (sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ)) =
        sl2zToPSL2R r • OnePoint.infty
    dsimp only [a]
    rw [conj_pow, map_mul, map_mul, map_inv, mul_smul, mul_smul,
      inv_smul_smul]
    rw [← zpow_natCast, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow]
    simp
  · have hT : Matrix.ProjectiveSpecialLinearGroup.IsParabolic
        (sl2zToPSL2R (ModularGroup.T ^ n)) := by
      rw [← zpow_natCast, TauCeti.UpperHalfPlane.sl2zToPSL2R_T_zpow]
      exact Matrix.ProjectiveSpecialLinearGroup.isParabolic_upperRightHom_iff.mpr
        (by exact_mod_cast hn.ne')
    have hconj :=
      (Matrix.ProjectiveSpecialLinearGroup.isParabolic_conj_iff
        (sl2zToPSL2R r) (sl2zToPSL2R (ModularGroup.T ^ n))).mpr hT
    simpa only [q, a, Subgroup.coe_mk, map_pow, conj_pow, map_mul,
      map_inv] using hconj
/-- The cusp orbit represented by a finite-index coset representative. -/
def finiteIndexRepresentativeCuspOrbit
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] (r : SL(2, ℤ)) :
    (H.map sl2zToPSL2R).CuspOrbit :=
  (H.map sl2zToPSL2R).cuspOrbitMk
    ⟨sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ),
      Subgroup.mem_cuspPoints.mpr (isCuspPoint_sl2zToPSL2R_smul_infty H r)⟩
/-- Two representatives give the same cusp iff a subgroup element carries one to the other. -/
theorem finiteIndexRepresentativeCuspOrbit_eq_iff (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (r s : SL(2, ℤ)) :
    finiteIndexRepresentativeCuspOrbit H r = finiteIndexRepresentativeCuspOrbit H s ↔
      ∃ h ∈ H, (r⁻¹ * h * s) 1 0 = 0 := by
  have key (h : SL(2, ℤ)) : sl2zToPSL2R h • sl2zToPSL2R s • (OnePoint.infty : OnePoint ℝ) =
      sl2zToPSL2R r • OnePoint.infty ↔ (r⁻¹ * h * s) 1 0 = 0 := by
    rw [← TauCeti.sl2zToPSL2R_smul_infty_eq_infty_iff, map_mul, map_mul, map_inv,
      mul_smul, mul_smul, inv_smul_eq_iff]
  rw [finiteIndexRepresentativeCuspOrbit, finiteIndexRepresentativeCuspOrbit,
    Subgroup.cuspOrbitMk_eq_iff, MulAction.mem_orbit_iff]
  simp only [Subtype.exists, Subgroup.mk_smul, Subgroup.mem_map, exists_prop]
  constructor
  · rintro ⟨_, ⟨h, hh, rfl⟩, hrs⟩; exact ⟨h, hh, (key h).mp hrs⟩
  · rintro ⟨h, hh, hrs⟩; exact ⟨_, ⟨h, hh, rfl⟩, (key h).mpr hrs⟩
/-- Every cusp of the projective image is an integral-matrix translate of infinity. -/
theorem exists_sl2zToPSL2R_smul_infty_eq_of_isCuspPoint
    (H : Subgroup SL(2, ℤ)) {c : OnePoint ℝ}
    (hc : (H.map sl2zToPSL2R).IsCuspPoint c) :
    ∃ r : SL(2, ℤ), c = sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ) := by
  obtain ⟨g, hgc, hgpar⟩ :=
    Subgroup.isCuspPoint_iff_exists_mem_stabilizer_isParabolic.mp hc
  obtain ⟨h, _hh, hg⟩ := g.property
  have hgpar0 : (sl2zToPSL2R h).IsParabolic := by
    rwa [hg]
  have hgc0 : sl2zToPSL2R h • c = c := by
    change (g : PSL(2, ℝ)) • c = c at hgc
    rwa [hg]
  have hgpar' : (Matrix.SpecialLinearGroup.mapGL ℝ h).IsParabolic := by
    rw [sl2zToPSL2R_apply,
      Matrix.ProjectiveSpecialLinearGroup.isParabolic_mk_iff] at hgpar0
    simpa only [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL] using hgpar0
  have hgc' : Matrix.SpecialLinearGroup.mapGL ℝ h • c = c := by
    rw [← sl2zToPSL2R_smul_eq_mapGL_smul]
    exact hgc0
  have hcSL : IsCusp c 𝒮ℒ :=
    ⟨Matrix.SpecialLinearGroup.mapGL ℝ h, ⟨h, rfl⟩, hgpar', hgc'⟩
  obtain ⟨r, hr⟩ := isCusp_SL2Z_iff'.mp hcSL
  refine ⟨r, ?_⟩
  rwa [sl2zToPSL2R_smul_eq_mapGL_smul]
/-- A finite-index left-coset representative determines the cusp orbit of its image of infinity. -/
def finiteIndexCuspOrbitRepresentative
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (r : {r : SL(2, ℤ) // r ∈ finiteIndexLeftRepresentatives H}) :
    (H.map sl2zToPSL2R).CuspOrbit :=
  finiteIndexRepresentativeCuspOrbit H r
/-- Left-coset representatives cover the cusp orbits of the projective image. -/
theorem finiteIndexCuspOrbitRepresentative_surjective
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Function.Surjective (finiteIndexCuspOrbitRepresentative H) := by
  intro C
  obtain ⟨c, rfl⟩ := Subgroup.cuspOrbitMk_surjective C
  obtain ⟨g, hcg⟩ :=
    exists_sl2zToPSL2R_smul_infty_eq_of_isCuspPoint H
      (Subgroup.mem_cuspPoints.mp c.property)
  obtain ⟨r, hr, h, hgr⟩ := exists_mem_finiteIndexLeftRepresentatives_mul H g
  refine ⟨⟨r, hr⟩, ?_⟩
  symm
  apply (Subgroup.cuspOrbitMk_eq_iff c
    ⟨sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ),
      Subgroup.mem_cuspPoints.mpr (isCuspPoint_sl2zToPSL2R_smul_infty H r)⟩).mpr
  apply MulAction.mem_orbit_iff.mpr
  let γ : H.map sl2zToPSL2R :=
    ⟨sl2zToPSL2R h, Subgroup.mem_map_of_mem sl2zToPSL2R h.property⟩
  refine ⟨γ, ?_⟩
  change sl2zToPSL2R h •
    (sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ)) = c
  rw [← mul_smul, ← map_mul, ← hgr, ← hcg]
/-- Finite index alone supplies finiteness of the native cusp-orbit type. -/
noncomputable instance finiteCuspOrbitOfFiniteIndex
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Finite (H.map sl2zToPSL2R).CuspOrbit :=
  Finite.of_surjective (finiteIndexCuspOrbitRepresentative H)
    (finiteIndexCuspOrbitRepresentative_surjective H)
noncomputable instance fintypeCuspOrbitOfFiniteIndex
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex] :
    Fintype (H.map sl2zToPSL2R).CuspOrbit :=
  Fintype.ofFinite _
end ModularGroup
section UpperTriangularHeight
open _root_.UpperHalfPlane
/-- An upper-triangular special-linear transformation rescales height by a positive square. -/
theorem im_smul_eq_sq_mul_of_apply_one_zero_eq_zero
    {g : SL(2, ℝ)} (hg : g 1 0 = 0) (z : ℍ) :
    (g • z).im = g 0 0 ^ 2 * z.im := by
  have h := congrArg Complex.im
    (UpperHalfPlane.coe_smul_of_apply_zero_one_eq_zero hg z)
  simpa only [Complex.add_im, Complex.mul_im, Complex.mul_re, pow_two, Complex.ofReal_re,
    Complex.ofReal_im, UpperHalfPlane.coe_im, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero] using h
/-- High points under an upper-triangular map enter any prescribed target horodisc. -/
theorem exists_height_forall_lt_im_smul_of_apply_one_zero_eq_zero
    {g : SL(2, ℝ)} (hg : g 1 0 = 0) (B : ℝ) :
    ∃ Y : ℝ, ∀ z : ℍ, Y < z.im → B < (g • z).im := by
  have hdet : g 0 0 * g 1 1 = 1 := by
    have h := g.det_coe
    rw [Matrix.det_fin_two, hg, mul_zero, sub_zero] at h
    exact h
  have ha : 0 < g 0 0 ^ 2 := sq_pos_of_ne_zero (left_ne_zero_of_mul_eq_one hdet)
  refine ⟨B / (g 0 0 ^ 2), fun z hz ↦ ?_⟩
  rw [im_smul_eq_sq_mul_of_apply_one_zero_eq_zero hg]
  simpa only [mul_comm] using (div_lt_iff₀ ha).mp hz
/-- The same height-growth statement for a projective element fixing infinity. -/
theorem exists_height_forall_lt_im_smul_of_smul_infty_eq_infty
    {g : PSL(2, ℝ)}
    (hg : g • (OnePoint.infty : OnePoint ℝ) = OnePoint.infty) (B : ℝ) :
    ∃ Y : ℝ, ∀ z : ℍ, Y < z.im → B < (g • z).im := by
  induction g using QuotientGroup.induction_on with
  | H a =>
      rw [OnePoint.pslMk_smul, OnePoint.smul_infty_eq_self_iff] at hg
      simpa only [UpperHalfPlane.pslMk_smul] using
        exists_height_forall_lt_im_smul_of_apply_one_zero_eq_zero hg B
/-- Aligning a representative cusp with its datum sends sufficiently high points to its horodisc. -/
theorem exists_cuspAligner_height
    {Γ : Subgroup PSL(2, ℝ)} (D : Γ.CuspDatum) (p : PSL(2, ℝ))
    (hp : D.cusp ∈ MulAction.orbit Γ (p • (OnePoint.infty : OnePoint ℝ))) (B : ℝ) :
    ∃ γ : Γ, ∃ Y : ℝ, ∀ z : ℍ, Y < z.im →
      B < (D.scaling • ((γ : PSL(2, ℝ)) • (p • z))).im := by
  obtain ⟨γ, hγ⟩ := MulAction.mem_orbit_iff.mp hp
  have hfix : (D.scaling * (γ : PSL(2, ℝ)) * p) •
      (OnePoint.infty : OnePoint ℝ) = OnePoint.infty := by
    rw [mul_smul, mul_smul, ← Subgroup.smul_def, hγ, D.scaling_smul_cusp]
  obtain ⟨Y, hY⟩ := exists_height_forall_lt_im_smul_of_smul_infty_eq_infty hfix B
  refine ⟨γ, Y, fun z hz ↦ ?_⟩
  simpa only [mul_smul] using hY z hz
section FiniteRepresentativeHeights
/-- A selected datum lies over its finite-index representative's cusp orbit. -/
theorem selectedCusp_mem_orbit_representative
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c})
    (r : SL(2, ℤ)) :
    (D (finiteIndexRepresentativeCuspOrbit H r)).val.cusp ∈
      MulAction.orbit (H.map sl2zToPSL2R)
        (sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ)) := by
  apply (Subgroup.cuspOrbitMk_eq_iff
    ⟨(D (finiteIndexRepresentativeCuspOrbit H r)).val.cusp,
      Subgroup.mem_cuspPoints.mpr
        (D (finiteIndexRepresentativeCuspOrbit H r)).val.isCuspPoint⟩
    ⟨sl2zToPSL2R r • (OnePoint.infty : OnePoint ℝ),
      Subgroup.mem_cuspPoints.mpr
        (isCuspPoint_sl2zToPSL2R_smul_infty H r)⟩).mp
  calc
    (H.map sl2zToPSL2R).cuspOrbitMk
        ⟨(D (finiteIndexRepresentativeCuspOrbit H r)).val.cusp,
          Subgroup.mem_cuspPoints.mpr
            (D (finiteIndexRepresentativeCuspOrbit H r)).val.isCuspPoint⟩ =
        (D (finiteIndexRepresentativeCuspOrbit H r)).val.cuspOrbit := by
          apply Subtype.ext
          rw [Subgroup.cuspOrbitMk_val, Subgroup.CuspDatum.cuspOrbit_val]
    _ = finiteIndexRepresentativeCuspOrbit H r :=
      (D (finiteIndexRepresentativeCuspOrbit H r)).property
/-- A subgroup element aligning a finite-index representative with its selected cusp datum. -/
noncomputable def finiteIndexCuspAligner
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c})
    (A : (H.map sl2zToPSL2R).CuspOrbit → ℝ) (r : SL(2, ℤ)) :
    H.map sl2zToPSL2R :=
  Classical.choose (exists_cuspAligner_height
    (D (finiteIndexRepresentativeCuspOrbit H r)).val (sl2zToPSL2R r)
    (selectedCusp_mem_orbit_representative H D r)
    (A (finiteIndexRepresentativeCuspOrbit H r)))
/-- A source height above which the aligned representative lies in its selected horodisc. -/
noncomputable def finiteIndexCuspHeight
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c})
    (A : (H.map sl2zToPSL2R).CuspOrbit → ℝ) (r : SL(2, ℤ)) : ℝ :=
  Classical.choose (Classical.choose_spec (exists_cuspAligner_height
    (D (finiteIndexRepresentativeCuspOrbit H r)).val (sl2zToPSL2R r)
    (selectedCusp_mem_orbit_representative H D r)
    (A (finiteIndexRepresentativeCuspOrbit H r))))
/-- The selected aligner and height satisfy the required horodisc inequality. -/
theorem finiteIndexCuspHeight_spec
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c})
    (A : (H.map sl2zToPSL2R).CuspOrbit → ℝ) (r : SL(2, ℤ))
    (z : ℍ) (hz : finiteIndexCuspHeight H D A r < z.im) :
    A (finiteIndexRepresentativeCuspOrbit H r) <
      ((D (finiteIndexRepresentativeCuspOrbit H r)).val.scaling •
        ((finiteIndexCuspAligner H D A r : PSL(2, ℝ)) • (r • z))).im := by
  have h := Classical.choose_spec (Classical.choose_spec (exists_cuspAligner_height
    (D (finiteIndexRepresentativeCuspOrbit H r)).val (sl2zToPSL2R r)
    (selectedCusp_mem_orbit_representative H D r)
    (A (finiteIndexRepresentativeCuspOrbit H r)))) z hz
  simpa only [finiteIndexCuspAligner, finiteIndexCuspHeight,
    UpperHalfPlane.sl2zToPSL2R_smul] using h
/-- A common source height for all finitely many coset representatives. -/
noncomputable def finiteIndexCommonCuspHeight
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c})
    (A : (H.map sl2zToPSL2R).CuspOrbit → ℝ) : ℝ := by
  classical
  let heights := (finiteIndexLeftRepresentatives H).image (finiteIndexCuspHeight H D A)
  exact (insert 0 heights).max' (Finset.insert_nonempty 0 heights)
theorem finiteIndexCuspHeight_le_common
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c})
    (A : (H.map sl2zToPSL2R).CuspOrbit → ℝ) {r : SL(2, ℤ)}
    (hr : r ∈ finiteIndexLeftRepresentatives H) :
    finiteIndexCuspHeight H D A r ≤ finiteIndexCommonCuspHeight H D A := by
  classical
  apply Finset.le_max'
  exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨r, hr, rfl⟩)
/-- Quotienting removes the action of a subgroup element. -/
theorem quotientMk_smul_eq (Γ : Subgroup PSL(2, ℝ)) (γ : Γ) (z : ℍ) :
    Quotient.mk (MulAction.orbitRel Γ ℍ) ((γ : PSL(2, ℝ)) • z) =
      Quotient.mk (MulAction.orbitRel Γ ℍ) z :=
  Quotient.sound (MulAction.orbitRel_apply.mpr ⟨γ, rfl⟩)
/-- Finite index supplies the compact-truncation hypothesis required by the native cusp
compactification.  The compact set is the finite union of translates of the standard truncated
fundamental domain; every high component is moved into its selected cusp horodisc. -/
theorem finiteIndex_compact_truncations
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c}) :
    ∀ A : (H.map sl2zToPSL2R).CuspOrbit → ℝ,
      ∃ K : Set ℍ, IsCompact K ∧
        ∀ q : MulAction.orbitRel.Quotient (H.map sl2zToPSL2R) ℍ,
          q ∈ (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)) '' K ∨
            ∃ c : (H.map sl2zToPSL2R).CuspOrbit,
              q ∈ (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)) ''
                Subgroup.CuspDatum.horodisc (D c).val (A c) := by
  intro A
  let Y := finiteIndexCommonCuspHeight H D A
  refine ⟨finiteIndexTruncatedFundamentalDomain H Y,
    isCompact_finiteIndexTruncatedFundamentalDomain H Y, ?_⟩
  intro q
  obtain ⟨z, rfl⟩ := Quotient.exists_rep q
  obtain ⟨h, r, hr, w, _hw, hzw, hcompact | hhigh⟩ :=
    finiteIndex_fundamentalDomain_truncation_dichotomy H Y z
  · left
    refine ⟨r • w, hcompact, ?_⟩
    let γh : H.map sl2zToPSL2R :=
      ⟨sl2zToPSL2R h, Subgroup.mem_map_of_mem sl2zToPSL2R h.property⟩
    have hq := quotientMk_smul_eq (H.map sl2zToPSL2R) γh (r • w)
    rw [UpperHalfPlane.sl2zToPSL2R_smul] at hq
    exact hq.symm.trans (congrArg (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ))
      hzw.symm)
  · right
    let c := finiteIndexRepresentativeCuspOrbit H r
    let γ := finiteIndexCuspAligner H D A r
    refine ⟨c, γ • (r • w), ?_, ?_⟩
    · apply (TauCeti.Subgroup.CuspDatum.mem_horodisc (D c).val).mpr
      simpa only [c, γ, Subgroup.smul_def] using finiteIndexCuspHeight_spec H D A r w
        ((finiteIndexCuspHeight_le_common H D A hr).trans_lt hhigh)
    · let γh : H.map sl2zToPSL2R :=
        ⟨sl2zToPSL2R h, Subgroup.mem_map_of_mem sl2zToPSL2R h.property⟩
      have ha := quotientMk_smul_eq (H.map sl2zToPSL2R) γ (r • w)
      have hh := quotientMk_smul_eq (H.map sl2zToPSL2R) γh (r • w)
      rw [UpperHalfPlane.sl2zToPSL2R_smul] at hh
      exact ha.trans (hh.symm.trans (congrArg
        (Quotient.mk (MulAction.orbitRel (H.map sl2zToPSL2R) ℍ)) hzw.symm))
end FiniteRepresentativeHeights
end UpperTriangularHeight
section FiniteJet
variable {C ι : Type*} [Fintype C] [Fintype ι] [DecidableEq ι]
/-! The following finite-dimensional package records that the obstruction really is a bilinear
functional on the finite Laurent jet selected by the two lower cutoffs.  In particular, it does
not retain an infinite coefficient family behind a finite-support hypothesis. -/
/-- The genuine finite all-cusp jet selected by the two lower cutoffs.  At a cusp `c`, its index
type is exactly the finite interval `lowerF c ≤ n ≤ -lowerG c`. -/
abbrev AllCuspPairingJet (lowerF lowerG : C → ℤ) :=
  (c : C) → (Finset.Icc (lowerF c) (-lowerG c) : Finset ℤ) → ι → ℂ
/-- The effective-width weighted obstruction on genuine finite jets. -/
noncomputable abbrev allCuspJetObstruction (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a b : AllCuspPairingJet (ι := ι) lowerF lowerG) : ℂ :=
  ∑ c, (width c : ℂ) * ∑ n, a c n ⬝ᵥ b c n
omit [DecidableEq ι] in
/-- Restricting two full Laurent coefficient families, with the sign reversal in the dual
family, recovers the original all-cusp obstruction. -/
theorem allCuspJetObstruction_restrict_eq
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a b : C → ℤ → ι → ℂ) :
    allCuspJetObstruction width lowerF lowerG
        (fun c n ↦ a c n) (fun c n ↦ b c (-n : ℤ)) =
      allCuspObstruction width lowerF lowerG a b := by
  simp only [allCuspJetObstruction, allCuspObstruction, finiteCoefficientPairing]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  simpa only [Finset.attach_eq_univ] using
    (Finset.sum_attach (Finset.Icc (lowerF c) (-lowerG c))
      (fun n ↦ a c n ⬝ᵥ b c (-n)))
namespace AllCuspPairingJet
omit [Fintype C] in
/-- If the independently supplied dual is cuspidal, every first-family index retained by the
finite jet is strictly polar. -/
theorem index_neg_of_dual_cuspidal {lowerF lowerG : C → ℤ}
    (hG : ∀ c, 0 < lowerG c) (c : C)
    (n : (Finset.Icc (lowerF c) (-lowerG c) : Finset ℤ)) :
    (n : ℤ) < 0 := by
  have hn := (Finset.mem_Icc.mp n.property).2
  have hGc := hG c
  omega
end AllCuspPairingJet
omit [DecidableEq ι] in
/-- A finite jet whose first family vanishes on its whole selected range has zero obstruction. -/
theorem allCuspJetObstruction_restrict_eq_zero (width : C → ℝ)
    (lowerF lowerG : C → ℤ)
    (a b : AllCuspPairingJet (ι := ι) lowerF lowerG)
    (ha : ∀ c n, a c n = 0) :
    allCuspJetObstruction width lowerF lowerG a b = 0 := by
  simp [allCuspJetObstruction, ha]
omit [DecidableEq ι] in
/-- The all-cusp obstruction is homogeneous in its first coefficient family. -/
theorem allCuspObstruction_smul_left
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (r : ℂ) (a b : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG (r • a) b =
      r • allCuspObstruction width lowerF lowerG a b := by
  simp [allCuspObstruction, finiteCoefficientPairing, smul_dotProduct,
    Finset.mul_sum, mul_left_comm]
omit [DecidableEq ι] in
/-- The all-cusp obstruction is homogeneous in its independently supplied dual family. -/
theorem allCuspObstruction_smul_right
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (r : ℂ) (a b : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG a (r • b) =
      r • allCuspObstruction width lowerF lowerG a b := by
  simp [allCuspObstruction, finiteCoefficientPairing, dotProduct_smul,
    Finset.mul_sum, mul_left_comm]
omit [DecidableEq ι] in
theorem allCuspObstruction_zero_left
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (b : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG 0 b = 0 := by
  simp [allCuspObstruction, finiteCoefficientPairing]
omit [DecidableEq ι] in
theorem allCuspObstruction_zero_right
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG a 0 = 0 := by
  simp [allCuspObstruction, finiteCoefficientPairing]
/-- For fixed first-family data, the obstruction is a linear functional of the dual data. -/
noncomputable abbrev allCuspObstructionLinearMapRight (width : C → ℝ)
    (lowerF lowerG : C → ℤ) (a : C → ℤ → ι → ℂ) :
    (C → ℤ → ι → ℂ) →ₗ[ℂ] ℂ where
  toFun b := allCuspObstruction width lowerF lowerG a b
  map_add' b b' := allCuspObstruction_add_right width lowerF lowerG a b b'
  map_smul' r b := allCuspObstruction_smul_right width lowerF lowerG r a b
/-- The all-cusp obstruction as a bilinear map on the two full coefficient families. -/
noncomputable abbrev allCuspObstructionBilinear (width : C → ℝ)
    (lowerF lowerG : C → ℤ) :
    (C → ℤ → ι → ℂ) →ₗ[ℂ] (C → ℤ → ι → ℂ) →ₗ[ℂ] ℂ where
  toFun a := allCuspObstructionLinearMapRight width lowerF lowerG a
  map_add' a a' := by
    ext b
    exact allCuspObstruction_add_left width lowerF lowerG a a' b
  map_smul' r a := by
    ext b
    exact allCuspObstruction_smul_left width lowerF lowerG r a b
omit [DecidableEq ι] in
@[simp] theorem allCuspObstructionBilinear_apply (width : C → ℝ)
    (lowerF lowerG : C → ℤ) (a b : C → ℤ → ι → ℂ) :
    allCuspObstructionBilinear width lowerF lowerG a b =
      allCuspObstruction width lowerF lowerG a b := rfl
/-- The finite-jet obstruction as a bilinear map. -/
noncomputable abbrev allCuspJetObstructionBilinear (width : C → ℝ)
    (lowerF lowerG : C → ℤ) :
    AllCuspPairingJet (ι := ι) lowerF lowerG →ₗ[ℂ]
      AllCuspPairingJet (ι := ι) lowerF lowerG →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (allCuspJetObstruction width lowerF lowerG)
    (by intros; simp [allCuspJetObstruction, add_dotProduct, Finset.sum_add_distrib, mul_add])
    (by intros; simp [allCuspJetObstruction, smul_dotProduct, Finset.mul_sum,
      mul_left_comm, mul_comm])
    (by intros; simp [allCuspJetObstruction, dotProduct_add, Finset.sum_add_distrib, mul_add])
    (by intros; simp [allCuspJetObstruction, dotProduct_smul, Finset.mul_sum,
      mul_left_comm, mul_comm])
omit [DecidableEq ι] in
@[simp] theorem allCuspJetObstructionBilinear_apply (width : C → ℝ)
    (lowerF lowerG : C → ℤ)
    (a b : AllCuspPairingJet (ι := ι) lowerF lowerG) :
    allCuspJetObstructionBilinear width lowerF lowerG a b =
      allCuspJetObstruction width lowerF lowerG a b := rfl
/-- A cuspwise invertible frame change and its contragredient preserve the finite-jet
obstruction. -/
theorem allCuspJetObstruction_mulVec_invTranspose_mulVec
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (P : C → Matrix ι ι ℂ) (hP : ∀ c, IsUnit (P c).det)
    (a b : AllCuspPairingJet (ι := ι) lowerF lowerG) :
    allCuspJetObstruction width lowerF lowerG
        (fun c n ↦ Matrix.mulVec (P c) (a c n))
          (fun c n ↦ Matrix.mulVec (Matrix.transpose ((P c)⁻¹)) (b c n)) =
      allCuspJetObstruction width lowerF lowerG a b := by
  simp only [allCuspJetObstruction]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact dotProduct_mulVec_invTranspose_mulVec (P c) (hP c) (a c n) (b c n)
omit [DecidableEq ι] in
/-- Pointwise coordinate data that agree after a normalized cusp scaling give the same finite
jet obstruction. -/
theorem allCuspJetObstruction_eq_of_cuspScaling (width width' : C → ℝ)
    (lowerF lowerG : C → ℤ)
    (a b a' b' : AllCuspPairingJet (ι := ι) lowerF lowerG)
    (scale : C → ℝ) (hscale : ∀ c, scale c ≠ 0)
    (hwidth : ∀ c, width' c = scale c * width c)
    (hcoeff : ∀ c, ∑ n, a' c n ⬝ᵥ b' c n =
      (scale c : ℂ)⁻¹ * ∑ n, a c n ⬝ᵥ b c n) :
    allCuspJetObstruction width' lowerF lowerG a' b' =
      allCuspJetObstruction width lowerF lowerG a b := by
  simp only [allCuspJetObstruction]
  apply Finset.sum_congr rfl
  intro c _
  exact effectiveWidth_mul_constantCoeff_invariant
    (hscale c) (hwidth c) (hcoeff c)
omit [DecidableEq ι] in
/-- Relabelling cusp representatives by an equivalence also preserves the genuine finite-jet
functional.  The dependent finite interval at a relabelled cusp is transported definitionally
from the interval at the corresponding original cusp. -/
theorem allCuspJetObstruction_reindex
    {C' : Type*} [Fintype C'] (e : C' ≃ C)
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a b : AllCuspPairingJet (ι := ι) lowerF lowerG) :
    allCuspJetObstruction (width ∘ e) (lowerF ∘ e) (lowerG ∘ e)
        (fun c n ↦ a (e c) ⟨(n : ℤ), by simp⟩)
        (fun c n ↦ b (e c) ⟨(n : ℤ), by simp⟩) =
      allCuspJetObstruction width lowerF lowerG a b := by
  simp only [allCuspJetObstruction, Function.comp_apply]
  simpa using e.sum_comp (fun c ↦
    (width c : ℂ) * ∑ n, a c n ⬝ᵥ b c n)
omit [DecidableEq ι] in
/-- Changing cusp representatives without changing their normalized finite jet leaves the
obstruction unchanged. -/
theorem allCuspJetObstruction_eq_of_cuspRepresentatives
    (width width' : C → ℝ)
    (lowerF lowerG : C → ℤ)
    (a b a' b' : AllCuspPairingJet (ι := ι) lowerF lowerG)
    (hwidth : width' = width) (ha : a' = a) (hb : b' = b) :
    allCuspJetObstruction width' lowerF lowerG a' b' =
      allCuspJetObstruction width lowerF lowerG a b := by
  subst width'; subst a'; subst b'; rfl
/-- The full coefficient obstruction is invariant under cuspwise invertible coordinate changes. -/
theorem allCuspObstruction_mulVec_invTranspose_mulVec
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (P : C → Matrix ι ι ℂ) (hP : ∀ c, IsUnit (P c).det)
    (a b : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG
        (fun c n ↦ Matrix.mulVec (P c) (a c n))
          (fun c n ↦ Matrix.mulVec (Matrix.transpose ((P c)⁻¹)) (b c n)) =
      allCuspObstruction width lowerF lowerG a b := by
  simp only [allCuspObstruction, finiteCoefficientPairing]
  apply Finset.sum_congr rfl
  intro c _
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  exact dotProduct_mulVec_invTranspose_mulVec (P c) (hP c) (a c n) (b c (-n))
omit [DecidableEq ι] in
/-- Cusp scaling invariance, stated at the exact weighted local contribution read by the full
coefficient obstruction. -/
theorem allCuspObstruction_eq_of_cuspScaling (width width' : C → ℝ)
    (lowerF lowerG : C → ℤ) (a b a' b' : C → ℤ → ι → ℂ)
    (scale : C → ℝ) (hscale : ∀ c, scale c ≠ 0)
    (hwidth : ∀ c, width' c = scale c * width c)
    (hcoeff : ∀ c,
      finiteCoefficientPairing (lowerF c) (lowerG c) (a' c) (b' c) =
        (scale c : ℂ)⁻¹ * finiteCoefficientPairing
          (lowerF c) (lowerG c) (a c) (b c)) :
    allCuspObstruction width' lowerF lowerG a' b' =
      allCuspObstruction width lowerF lowerG a b := by
  simp only [allCuspObstruction]
  apply Finset.sum_congr rfl
  intro c _
  exact effectiveWidth_mul_constantCoeff_invariant
    (hscale c) (hwidth c) (hcoeff c)
omit [DecidableEq ι] in
/-- Relabelling the finite cusp representatives by an equivalence leaves the full coefficient
obstruction unchanged.  This is the representative-independence statement when two choices use
different finite index types or a different ordering of the same cusp orbits. -/
theorem allCuspObstruction_reindex
    {C' : Type*} [Fintype C'] (e : C' ≃ C)
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (a b : C → ℤ → ι → ℂ) :
    allCuspObstruction (width ∘ e) (lowerF ∘ e) (lowerG ∘ e)
        (fun c n ↦ a (e c) n) (fun c n ↦ b (e c) n) =
      allCuspObstruction width lowerF lowerG a b := by
  simpa only [allCuspObstruction, Function.comp_apply] using
    e.sum_comp (fun c ↦ (width c : ℂ) *
      finiteCoefficientPairing (lowerF c) (lowerG c) (a c) (b c))
omit [DecidableEq ι] in
/-- Representative independence for the full coefficient obstruction. -/
theorem allCuspObstruction_eq_of_cuspRepresentatives
    (width width' : C → ℝ)
    (lowerF lowerG : C → ℤ) (a b a' b' : C → ℤ → ι → ℂ)
    (hwidth : width' = width) (ha : a' = a) (hb : b' = b) :
    allCuspObstruction width' lowerF lowerG a' b' =
      allCuspObstruction width lowerF lowerG a b := by
  subst width'; subst a'; subst b'; rfl
end FiniteJet
open RiemannSurface
/-- The preferred quotient-chart coefficient is analytic when it agrees with the analytic
cyclic-descent germ. Analyticity fixes the value omitted by the punctured pullback. -/
theorem actualPairedScalarChartCoefficient_analyticAt_ofQuotient
    (H : Subgroup SL(2, ℤ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph
      (H.map sl2zToPSL2R).CompactifiedQuotient ℂ → ℂ → ℂ)
    (F G : ℍ → ι → ℂ) (ρ : H → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ)
    (hFtransform : ∀ (γ : H) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hGtransform : ∀ (γ : H) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (Matrix.mulVec (Matrix.transpose ((ρ γ)⁻¹)) (G τ)))
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ F τ i))
    (hG : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ G τ i))
    (q : MulAction.orbitRel.Quotient (H.map sl2zToPSL2R) ℍ)
    (hcoeff : ∀ h : ℂ → ℂ, AnalyticAt ℂ h 0 →
      (∀ᶠ u in 𝓝[≠] 0,
        h (u ^ Nat.card (stabilizer (H.map sl2zToPSL2R) q.out)) *
            (Nat.card (stabilizer (H.map sl2zToPSL2R) q.out) : ℂ) *
            u ^ (Nat.card (stabilizer (H.map sl2zToPSL2R) q.out) - 1) =
          pairedScalar F G (UpperHalfPlane.ofComplex
            (((q.out : ℂ) - conj (q.out : ℂ) * u) / (1 - u))) *
            deriv (fun w : ℂ ↦
              ((q.out : ℂ) - conj (q.out : ℂ) * w) / (1 - w)) u) →
      f (chartAt ℂ (Subgroup.CompactifiedQuotient.ofQuotient q)) =ᶠ[𝓝 0] h) :
    AnalyticAt ℂ (f (chartAt ℂ (Subgroup.CompactifiedQuotient.ofQuotient q)))
      (chartAt ℂ (Subgroup.CompactifiedQuotient.ofQuotient q)
        (Subgroup.CompactifiedQuotient.ofQuotient q)) := by
  obtain ⟨h, hhanalytic, hpull⟩ :=
    exists_analyticAt_descendedPairedScalar_effectiveImage_of_holomorphic
      F G ρ hρ k hFtransform hGtransform hF hG (z := q.out)
  have hcenter : chartAt ℂ
      (Subgroup.CompactifiedQuotient.ofQuotient q :
        (H.map sl2zToPSL2R).CompactifiedQuotient)
        (Subgroup.CompactifiedQuotient.ofQuotient q) = 0 := by
    rw [Subgroup.CompactifiedQuotient.chartAt_ofQuotient,
      Subgroup.chartAt_eq,
      Subgroup.CompactifiedQuotient.ofQuotientChart_ofQuotient]
    have hq := Subgroup.stabilizerBallQuotientChart_mk
      (Subgroup.chartRadius_pos (H.map sl2zToPSL2R) q.out)
      (Subgroup.isOpenEmbedding_orbitRelQuotientMap_stabilizerBall_chartRadius
        (H.map sl2zToPSL2R) q.out)
      (τ := q.out) (by
        rw [dist_self]
        exact Subgroup.chartRadius_pos (H.map sl2zToPSL2R) q.out)
    rw [Quotient.out_eq] at hq
    rw [hq, UpperHalfPlane.discCoordinate_self, zero_pow Nat.card_pos.ne']
  rw [hcenter]
  exact AnalyticAt.congr hhanalytic (hcoeff h hhanalytic hpull).symm
/-- The pointwise differential glued from compatible chart coefficients is holomorphic at an
actual quotient point once its preferred-chart germ is identified with the cyclic descent of the
paired scalar.  The descended analytic germ is produced here from the original vector-valued
transformation laws; it is not an additional analyticity hypothesis.
The germ-identification premise is necessary because an arbitrary compatible coefficient system
`f` is not definitionally determined by `F` and `G`. -/
theorem actualPairedScalarPointwiseOneForm_holomorphicAt_ofQuotient
    (H : Subgroup SL(2, ℤ))
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph
      (H.map sl2zToPSL2R).CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph
      (H.map sl2zToPSL2R).CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1
        (H.map sl2zToPSL2R).CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1
        (H.map sl2zToPSL2R).CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (F G : ℍ → ι → ℂ) (ρ : H → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ)
    (hFtransform : ∀ (γ : H) (τ : ℍ), F (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ F τ))
    (hGtransform : ∀ (γ : H) (τ : ℍ), G (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (Matrix.mulVec (Matrix.transpose ((ρ γ)⁻¹)) (G τ)))
    (hF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ F τ i))
    (hG : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ G τ i))
    (q : MulAction.orbitRel.Quotient (H.map sl2zToPSL2R) ℍ)
    (hcoeff : ∀ h : ℂ → ℂ, AnalyticAt ℂ h 0 →
      (∀ᶠ u in 𝓝[≠] 0,
        h (u ^ Nat.card (stabilizer (H.map sl2zToPSL2R) q.out)) *
            (Nat.card (stabilizer (H.map sl2zToPSL2R) q.out) : ℂ) *
            u ^ (Nat.card (stabilizer (H.map sl2zToPSL2R) q.out) - 1) =
          pairedScalar F G (UpperHalfPlane.ofComplex
            (((q.out : ℂ) - conj (q.out : ℂ) * u) / (1 - u))) *
            deriv (fun w : ℂ ↦
              ((q.out : ℂ) - conj (q.out : ℂ) * w) / (1 - w)) u) →
      f (chartAt ℂ (.ofQuotient q)) =ᶠ[𝓝 0] h) :
    (OneForm.ofChartCoefficients f).HolomorphicAt (.ofQuotient q) := by
  apply OneForm.holomorphicAt_ofChartCoefficients f htrans
  exact actualPairedScalarChartCoefficient_analyticAt_ofQuotient
    H f F G ρ hρ k hFtransform hGtransform hF hG q hcoeff
/-- In a normalized cusp chart, the pointwise differential constructed from compatible chart
coefficients has the actual ungauged paired scalar as its analytic Laurent factor.  The opposite
matrix exponentials are cancelled here, before the residue calculation. -/
theorem actualPairedScalarPointwiseOneForm_cuspCoeff
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (D : Γ.CuspDatum) (A : Matrix ι ι ℂ)
    (F G localF localG : ℂ → ι → ℂ)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F z = exp ((2 * π * I * z / (D.width : ℂ)) • A) *ᵥ
        localF (Function.Periodic.qParam D.width z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G z = exp (-((2 * π * I * z / (D.width : ℂ)) • A)ᵀ) *ᵥ
        localG (Function.Periodic.qParam D.width z))
    (hcusp :
      let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
      f e =ᶠ[𝓝[≠] 0] fun q ↦ (D.width : ℂ) / (2 * π * I) *
        Function.Periodic.cuspFunction D.width (pairedScalar F G) q / q) :
    let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
    (OneForm.ofChartCoefficients f).coeff e =ᶠ[𝓝[≠] 0]
      fun q ↦ (D.width : ℂ) / (2 * π * I) * pairedScalar localF localG q / q := by
  let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
    IsManifold.subset_maximalAtlas
      (Subgroup.CompactifiedQuotient.cuspChart_mem_atlas D le_rfl)
  have hsource : .ofCusp D.cuspOrbit ∈ e.source := by simp [e]
  have hzero : e (.ofCusp D.cuspOrbit) = 0 := by simp [e]
  have htarget : 0 ∈ e.target := by
    rw [← hzero]
    exact e.map_source hsource
  have hactual := cuspChartCoeff_eventuallyEq_of_opposite_gauges
    A D.width D.width_pos F G localF localG (D.width / (2 * π * I)) hF hG hcusp
  filter_upwards [hactual,
    nhdsWithin_le_nhds (e.open_target.mem_nhds htarget)] with q hq hqtarget
  rw [OneForm.coeff_ofChartCoefficients f htrans he hqtarget, hq]
/-- Finite principal parts of the actual ungauged pairing make the constructed pointwise
differential meromorphic at the selected cusp. -/
theorem actualPairedScalarPointwiseOneForm_meromorphicAt_ofCusp
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (D : Γ.CuspDatum) (A : Matrix ι ι ℂ)
    (F G localF localG : ℂ → ι → ℂ)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F z = exp ((2 * π * I * z / (D.width : ℂ)) • A) *ᵥ
        localF (Function.Periodic.qParam D.width z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G z = exp (-((2 * π * I * z / (D.width : ℂ)) • A)ᵀ) *ᵥ
        localG (Function.Periodic.qParam D.width z))
    (hmerF : ∀ i, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction D.width
      fun τ : ℍ ↦ localF (Function.Periodic.qParam D.width τ) i) 0)
    (hmerG : ∀ i, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction D.width
      fun τ : ℍ ↦ localG (Function.Periodic.qParam D.width τ) i) 0)
    (hcusp :
      let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
      f e =ᶠ[𝓝[≠] 0] fun q ↦ (D.width : ℂ) / (2 * π * I) *
        Function.Periodic.cuspFunction D.width (pairedScalar F G) q / q) :
    (OneForm.ofChartCoefficients f).MeromorphicAt (.ofCusp D.cuspOrbit) := by
  let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
    IsManifold.subset_maximalAtlas
      (Subgroup.CompactifiedQuotient.cuspChart_mem_atlas D le_rfl)
  have hsource : .ofCusp D.cuspOrbit ∈ e.source := by simp [e]
  have hzero : e (.ofCusp D.cuspOrbit) = 0 := by simp [e]
  rw [OneForm.meromorphicAt_iff_of_mem_maximalAtlas he hsource, hzero]
  have hscalar :=
    (meromorphicAt_cuspFunction_pairedScalar_and_laurentQExpansion D.width
      (fun τ i ↦ localF (Function.Periodic.qParam D.width τ) i)
      (fun τ i ↦ localG (Function.Periodic.qParam D.width τ) i) hmerF hmerG).1
  have hlocalCusp : UpperHalfPlane.cuspFunction D.width
      (fun τ : ℍ ↦ pairedScalar localF localG
        (Function.Periodic.qParam D.width τ)) =ᶠ[𝓝[≠] 0]
      pairedScalar localF localG :=
    UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      D.width_pos (ψ := pairedScalar localF localG)
  have hcoeff := actualPairedScalarPointwiseOneForm_cuspCoeff
    f htrans D A F G localF localG hF hG hcusp
  have hmer : _root_.MeromorphicAt (fun q ↦ (D.width : ℂ) / (2 * π * I) *
      UpperHalfPlane.cuspFunction D.width
        (fun τ ↦ pairedScalar localF localG (Function.Periodic.qParam D.width τ)) q / q) 0 := by
    convert ((MeromorphicAt.const ((D.width : ℂ) / (2 * π * I)) 0).mul hscalar).div
      (MeromorphicAt.id 0) using 1; (funext q; simp [div_eq_mul_inv, mul_assoc])
  have hevent : (OneForm.ofChartCoefficients f).coeff e =ᶠ[𝓝[≠] 0]
      fun q ↦ (D.width : ℂ) / (2 * π * I) *
        UpperHalfPlane.cuspFunction D.width
          (fun τ ↦ pairedScalar localF localG (Function.Periodic.qParam D.width τ)) q / q := by
    filter_upwards [hcoeff, hlocalCusp] with q hq hl
    rw [hq, hl]
  exact hmer.congr hevent.symm
/-- The residue of the constructed pointwise paired differential is the normalized effective
width times the zero-th Laurent coefficient.  No strict-width factor occurs. -/
theorem actualPairedScalarPointwiseOneForm_residue_ofCusp_eq_laurentCoeff_zero
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (D : Γ.CuspDatum) (A : Matrix ι ι ℂ)
    (F G localF localG : ℂ → ι → ℂ)
    (hF : ∀ᶠ z in Filter.comap Complex.im atTop,
      F z = exp ((2 * π * I * z / (D.width : ℂ)) • A) *ᵥ
        localF (Function.Periodic.qParam D.width z))
    (hG : ∀ᶠ z in Filter.comap Complex.im atTop,
      G z = exp (-((2 * π * I * z / (D.width : ℂ)) • A)ᵀ) *ᵥ
        localG (Function.Periodic.qParam D.width z))
    (lowerF lowerG : ℤ) (coeffF coeffG : ℤ → ι → ℂ)
    (hmerF : ∀ i, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction D.width
      fun τ : ℍ ↦ localF (Function.Periodic.qParam D.width τ) i) 0)
    (hmerG : ∀ i, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction D.width
      fun τ : ℍ ↦ localG (Function.Periodic.qParam D.width τ) i) 0)
    (ha : ∀ n < lowerF, coeffF n = 0) (hb : ∀ n < lowerG, coeffG n = 0)
    (hcoeffF : ∀ i n, (UpperHalfPlane.laurentQExpansion D.width
      fun τ : ℍ ↦ localF (Function.Periodic.qParam D.width τ) i).coeff n = coeffF n i)
    (hcoeffG : ∀ i n, (UpperHalfPlane.laurentQExpansion D.width
      fun τ : ℍ ↦ localG (Function.Periodic.qParam D.width τ) i).coeff n = coeffG n i)
    (hcusp :
      let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
      f e =ᶠ[𝓝[≠] 0] fun q ↦ (D.width : ℂ) / (2 * π * I) *
        Function.Periodic.cuspFunction D.width (pairedScalar F G) q / q) :
    (OneForm.ofChartCoefficients f).residue (.ofCusp D.cuspOrbit) =
      (D.width : ℂ) / (2 * π * I) *
        finiteCoefficientPairing lowerF lowerG coeffF coeffG := by
  let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
  have he : e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient :=
    IsManifold.subset_maximalAtlas
      (Subgroup.CompactifiedQuotient.cuspChart_mem_atlas D le_rfl)
  have hsource : .ofCusp D.cuspOrbit ∈ e.source := by simp [e]
  have hzero : e (.ofCusp D.cuspOrbit) = 0 := by simp [e]
  rw [OneForm.residue_eq_of_mem_maximalAtlas he hsource, hzero]
  have hcoeff := actualPairedScalarPointwiseOneForm_cuspCoeff
    f htrans D A F G localF localG hF hG hcusp
  have hscalar : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction D.width
      (fun τ : ℍ ↦ pairedScalar localF localG
        (Function.Periodic.qParam D.width τ))) 0 :=
    (meromorphicAt_cuspFunction_pairedScalar_and_laurentQExpansion D.width
      (fun τ i ↦ localF (Function.Periodic.qParam D.width τ) i)
      (fun τ i ↦ localG (Function.Periodic.qParam D.width τ) i) hmerF hmerG).1
  have hlocalCusp : UpperHalfPlane.cuspFunction D.width
      (fun τ : ℍ ↦ pairedScalar localF localG
        (Function.Periodic.qParam D.width τ)) =ᶠ[𝓝[≠] 0]
      pairedScalar localF localG :=
    UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
      D.width_pos (ψ := pairedScalar localF localG)
  have hevent : (OneForm.ofChartCoefficients f).coeff e =ᶠ[𝓝[≠] 0]
      fun q ↦ (D.width : ℂ) / (2 * π * I) *
        UpperHalfPlane.cuspFunction D.width
          (fun τ ↦ pairedScalar localF localG (Function.Periodic.qParam D.width τ)) q / q := by
    filter_upwards [hcoeff, hlocalCusp] with q hq hl
    rw [hq, hl]
  rw [Contour.residue_congr_nhdsNE hevent]
  rw [show (fun q ↦ (D.width : ℂ) / (2 * π * I) *
      UpperHalfPlane.cuspFunction D.width
        (fun τ ↦ pairedScalar localF localG (Function.Periodic.qParam D.width τ)) q / q) =
      fun q ↦ (D.width : ℂ) / (2 * π * I) *
        (UpperHalfPlane.cuspFunction D.width
          (fun τ ↦ pairedScalar localF localG (Function.Periodic.qParam D.width τ)) q / q) by
        funext q
        ring]
  rw [
    Contour.residue_const_mul,
    residue_cuspFunction_div_eq_laurentQExpansion_coeff_zero D.width D.width_pos _ hscalar]
  congr 1
  exact laurentQExpansion_pairedScalar_coeff_zero_eq_finiteCoefficientPairing
    D.width (fun τ i ↦ localF (Function.Periodic.qParam D.width τ) i)
      (fun τ i ↦ localG (Function.Periodic.qParam D.width τ) i)
      lowerF lowerG coeffF coeffG hmerF hmerG ha hb hcoeffF hcoeffG
/-- The native residue theorem applied to the actual opposite-gauge cusp expansions.  The cusp
coefficient of the pointwise differential is derived from the two matrix gauges at every cusp,
so the resulting relation uses the effective widths and the ungauged paired Laurent constants. -/
theorem sum_actualPairedScalarScaledDifferential_laurentCoeff_zero
    {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    [CompactSpace Γ.CompactifiedQuotient]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (D : ∀ c : Γ.CuspOrbit, {D : Γ.CuspDatum // D.cuspOrbit = c})
    (A : Γ.CuspOrbit → Matrix ι ι ℂ)
    (F G localF localG : Γ.CuspOrbit → ℂ → ι → ℂ)
    (hF : ∀ c, ∀ᶠ z in Filter.comap Complex.im atTop,
      F c z = exp ((2 * π * I * z / ((D c).val.width : ℂ)) • A c) *ᵥ
        localF c (Function.Periodic.qParam (D c).val.width z))
    (hG : ∀ c, ∀ᶠ z in Filter.comap Complex.im atTop,
      G c z = exp (-((2 * π * I * z / ((D c).val.width : ℂ)) • A c)ᵀ) *ᵥ
        localG c (Function.Periodic.qParam (D c).val.width z))
    (lowerF lowerG : Γ.CuspOrbit → ℤ)
    (coeffF coeffG : Γ.CuspOrbit → ℤ → ι → ℂ)
    (hmerF : ∀ c i, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction (D c).val.width
      fun τ : ℍ ↦ localF c (Function.Periodic.qParam (D c).val.width τ) i) 0)
    (hmerG : ∀ c i, _root_.MeromorphicAt (UpperHalfPlane.cuspFunction (D c).val.width
      fun τ : ℍ ↦ localG c (Function.Periodic.qParam (D c).val.width τ) i) 0)
    (ha : ∀ c n, n < lowerF c → coeffF c n = 0)
    (hb : ∀ c n, n < lowerG c → coeffG c n = 0)
    (hcoeffF : ∀ c i n, (UpperHalfPlane.laurentQExpansion (D c).val.width
      fun τ : ℍ ↦ localF c (Function.Periodic.qParam (D c).val.width τ) i).coeff n =
        coeffF c n i)
    (hcoeffG : ∀ c i n, (UpperHalfPlane.laurentQExpansion (D c).val.width
      fun τ : ℍ ↦ localG c (Function.Periodic.qParam (D c).val.width τ) i).coeff n =
        coeffG c n i)
    (hcusp : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      f e =ᶠ[𝓝[≠] 0] fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) *
        Function.Periodic.cuspFunction (D c).val.width (pairedScalar (F c) (G c)) q / q)
    (hholomorphic : ∀ x, x ∉
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) →
      (OneForm.ofChartCoefficients f).HolomorphicAt x) :
    allCuspObstruction (fun c ↦ (D c).val.width)
      lowerF lowerG coeffF coeffG = 0 := by
  rw [allCuspObstruction]
  apply sum_cuspDatum_width_mul_constantCoeff_eq_zero
    (OneForm.ofChartCoefficients f) D
      (fun c ↦ finiteCoefficientPairing (lowerF c) (lowerG c) (coeffF c) (coeffG c))
  · intro x
    by_cases hx : x ∈ Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ))
    · obtain ⟨c, rfl⟩ := hx
      have h := actualPairedScalarPointwiseOneForm_meromorphicAt_ofCusp
        f htrans (D c).val (A c) (F c) (G c) (localF c) (localG c)
          (hF c) (hG c) (hmerF c) (hmerG c) (hcusp c)
      rw [(D c).property] at h
      exact h
    · exact (hholomorphic x hx).meromorphicAt
  · intro x hx
    by_contra hxcusp
    exact hx ((hholomorphic x hxcusp).residue_eq_zero)
  · intro c
    have h := actualPairedScalarPointwiseOneForm_residue_ofCusp_eq_laurentCoeff_zero
      f htrans (D c).val (A c) (F c) (G c) (localF c) (localG c)
        (hF c) (hG c) (lowerF c) (lowerG c) (coeffF c) (coeffG c)
        (hmerF c) (hmerG c) (ha c) (hb c) (hcoeffF c) (hcoeffG c) (hcusp c)
    rw [(D c).property] at h
    exact h
/-- The weight-normalized pullback by a cusp scaling; only its upper-half-plane germ matters. -/
@[expose] def actualCuspPullback {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} (D : Γ.CuspDatum)
    (k : ℤ) (F : ℍ → ι → ℂ) (z : ℂ) : ι → ℂ :=
  if 0 < z.im then
    (denom (Matrix.SpecialLinearGroup.mapGL ℝ (Quotient.out D.scaling)⁻¹)
      (UpperHalfPlane.ofComplex z) ^ (-k)) •
        F (D.scaling⁻¹ • UpperHalfPlane.ofComplex z)
  else 0
/-- The complete finite-index endpoint derives interior holomorphy and all cusp residues. -/
theorem actualPairedScalar_allCuspObstruction_eq_zero_of_gauges
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : OpenPartialHomeomorph
      (H.map sl2zToPSL2R).CompactifiedQuotient ℂ → ℂ → ℂ)
    (htrans : ∀ (e e' : OpenPartialHomeomorph
      (H.map sl2zToPSL2R).CompactifiedQuotient ℂ),
      e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1
        (H.map sl2zToPSL2R).CompactifiedQuotient →
      e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1
        (H.map sl2zToPSL2R).CompactifiedQuotient →
      ∀ y, y ∈ e.source → y ∈ e'.source →
        f e' (e' y) = f e (e y) * deriv (e ∘ e'.symm) (e' y))
    (globalF globalG : ℍ → ι → ℂ) (ρ : H → Matrix ι ι ℂ)
    (hρ : ∀ γ, IsUnit (ρ γ).det) (k : ℤ)
    (hFtransform : ∀ (γ : H) (τ : ℍ), globalF (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ k) •
        (ρ γ *ᵥ globalF τ))
    (hGtransform : ∀ (γ : H) (τ : ℍ), globalG (γ • τ) =
      (denom (Matrix.SpecialLinearGroup.mapGL ℝ (γ : SL(2, ℤ))) τ ^ (2 - k)) •
        (Matrix.mulVec (Matrix.transpose ((ρ γ)⁻¹)) (globalG τ)))
    (hglobalF : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ globalF τ i))
    (hglobalG : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun τ ↦ globalG τ i))
    (hquotient : ∀ q : MulAction.orbitRel.Quotient (H.map sl2zToPSL2R) ℍ,
      ∀ h : ℂ → ℂ, AnalyticAt ℂ h 0 →
        (∀ᶠ u in 𝓝[≠] 0,
          h (u ^ Nat.card (stabilizer (H.map sl2zToPSL2R) q.out)) *
              (Nat.card (stabilizer (H.map sl2zToPSL2R) q.out) : ℂ) *
              u ^ (Nat.card (stabilizer (H.map sl2zToPSL2R) q.out) - 1) =
            pairedScalar globalF globalG (UpperHalfPlane.ofComplex
              (((q.out : ℂ) - conj (q.out : ℂ) * u) / (1 - u))) *
              deriv (fun w : ℂ ↦
                ((q.out : ℂ) - conj (q.out : ℂ) * w) / (1 - w)) u) →
        f (chartAt ℂ (.ofQuotient q)) =ᶠ[𝓝 0] h)
    (D : ∀ c : (H.map sl2zToPSL2R).CuspOrbit,
      {D : (H.map sl2zToPSL2R).CuspDatum // D.cuspOrbit = c})
    (A : (H.map sl2zToPSL2R).CuspOrbit → Matrix ι ι ℂ)
    (localF localG : (H.map sl2zToPSL2R).CuspOrbit → ℂ → ι → ℂ)
    (hF : ∀ c, ∀ᶠ z in Filter.comap Complex.im atTop,
      actualCuspPullback (D c).val k globalF z = exp
        ((2 * π * I * z / ((D c).val.width : ℂ)) • A c) *ᵥ
          localF c (Function.Periodic.qParam (D c).val.width z))
    (hG : ∀ c, ∀ᶠ z in Filter.comap Complex.im atTop,
      actualCuspPullback (D c).val (2 - k) globalG z = exp
        (-((2 * π * I * z / ((D c).val.width : ℂ)) • A c)ᵀ) *ᵥ
          localG c (Function.Periodic.qParam (D c).val.width z))
    (lowerF lowerG : (H.map sl2zToPSL2R).CuspOrbit → ℤ)
    (coeffF coeffG : (H.map sl2zToPSL2R).CuspOrbit → ℤ → ι → ℂ)
    (ha : ∀ c n, n < lowerF c → coeffF c n = 0)
    (hb : ∀ c n, n < lowerG c → coeffG c n = 0)
    (hmerF : ∀ c i, _root_.MeromorphicAt
      (UpperHalfPlane.cuspFunction (D c).val.width fun z : ℍ ↦
        localF c (Function.Periodic.qParam (D c).val.width z) i) 0)
    (hmerG : ∀ c i, _root_.MeromorphicAt
      (UpperHalfPlane.cuspFunction (D c).val.width fun z : ℍ ↦
        localG c (Function.Periodic.qParam (D c).val.width z) i) 0)
    (hcoeffF : ∀ c i n,
      (UpperHalfPlane.laurentQExpansion (D c).val.width
        fun z : ℍ ↦ localF c (Function.Periodic.qParam (D c).val.width z) i).coeff n =
          coeffF c n i)
    (hcoeffG : ∀ c i n,
      (UpperHalfPlane.laurentQExpansion (D c).val.width
        fun z : ℍ ↦ localG c (Function.Periodic.qParam (D c).val.width z) i).coeff n =
          coeffG c n i)
    (hcusp : ∀ c,
      let e := Subgroup.CompactifiedQuotient.cuspChart (D c).val le_rfl
      f e =ᶠ[𝓝[≠] 0] fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) *
        Function.Periodic.cuspFunction (D c).val.width (pairedScalar
          (actualCuspPullback (D c).val k globalF)
          (actualCuspPullback (D c).val (2 - k) globalG)) q / q) :
    allCuspObstruction (fun c ↦ (D c).val.width)
      lowerF lowerG coeffF coeffG = 0 := by
  let _ : Finite (H.map sl2zToPSL2R).CuspOrbit := finiteCuspOrbitOfFiniteIndex H
  let _ : Fintype (H.map sl2zToPSL2R).CuspOrbit := Fintype.ofFinite _
  let _ : CompactSpace (H.map sl2zToPSL2R).CompactifiedQuotient :=
    Subgroup.CompactifiedQuotient.compactSpace_of_compact_truncations
      (fun c ↦ (D c).val) (fun c ↦ (D c).property) (finiteIndex_compact_truncations H D)
  apply sum_actualPairedScalarScaledDifferential_laurentCoeff_zero
    f htrans D A (fun c ↦ actualCuspPullback (D c).val k globalF)
      (fun c ↦ actualCuspPullback (D c).val (2 - k) globalG) localF localG hF hG
      lowerF lowerG coeffF coeffG
      hmerF hmerG ha hb hcoeffF hcoeffG hcusp
  intro x hx
  cases x with
  | ofQuotient q =>
      exact actualPairedScalarPointwiseOneForm_holomorphicAt_ofQuotient
        H f htrans globalF globalG ρ hρ k hFtransform hGtransform
          hglobalF hglobalG q (hquotient q)
  | ofCusp c => exact (hx ⟨c, rfl⟩).elim
end TauCeti.Terry

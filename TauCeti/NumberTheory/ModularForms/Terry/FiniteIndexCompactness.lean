/-
Copyright (c) 2026 Guujincheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Guujincheng
-/
module
public import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
public import Mathlib.NumberTheory.ModularForms.Cusps
public import TauCeti.Analysis.Complex.Fuchsian.Arithmetic.Basic
public import TauCeti.Analysis.Complex.Fuchsian.Compactification.WeightTwoDifferential
public import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
public import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
public import TauCeti.Analysis.Complex.Fuchsian.Cusp.Horodisc
public import TauCeti.NumberTheory.ModularForms.Terry.AllCuspResiduePairing
public import TauCeti.RingTheory.LaurentSeries.Multiplication
public import TauCeti.NumberTheory.ModularForms.QExpansion.Laurent
/-! # Finite-index compactness for the all-cusp residue obstruction -/
open scoped Complex.UnitDisc ComplexConjugate Manifold Matrix MatrixGroups Pointwise Real Topology
  UpperHalfPlane
open Complex Filter Matrix MulAction NormedSpace Set Topology UpperHalfPlane
public noncomputable section
namespace TauCeti.Terry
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
      simpa only [zero_sub] using LaurentSeries.coeff_mul_eq_sum
        (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
          rw [hA]; exact congrFun (ha n (by exact_mod_cast hn)) i)
        (HahnSeries.le_orderTop_iff_forall.mpr fun n hn ↦ by
          rw [hB]; exact congrFun (hb n (by exact_mod_cast hn)) i) 0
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
    (UpperHalfPlane.laurentQExpansion width (fun y ↦ F y ⬝ᵥ G y)).coeff 0 =
      finiteCoefficientPairing p q a b := by
  rw [TauCeti.UpperHalfPlane.laurentQExpansion_dotProduct width F G hF hG]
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
/-- The all-cusp obstruction as a bilinear map on the two full coefficient families. -/
noncomputable abbrev allCuspObstructionBilinear (width : C → ℝ)
    (lowerF lowerG : C → ℤ) :
    (C → ℤ → ι → ℂ) →ₗ[ℂ] (C → ℤ → ι → ℂ) →ₗ[ℂ] ℂ :=
  LinearMap.mk₂ ℂ (allCuspObstruction width lowerF lowerG)
    (by intros; simp [allCuspObstruction, finiteCoefficientPairing, add_dotProduct,
      Finset.sum_add_distrib, mul_add])
    (by intros; simp [allCuspObstruction, finiteCoefficientPairing, smul_dotProduct,
      Finset.mul_sum, mul_left_comm])
    (by intros; simp [allCuspObstruction, finiteCoefficientPairing, dotProduct_add,
      Finset.sum_add_distrib, mul_add])
    (by intros; simp [allCuspObstruction, finiteCoefficientPairing, dotProduct_smul,
      Finset.mul_sum, mul_left_comm])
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
/-- The full coefficient obstruction is invariant under cuspwise invertible coordinate changes. -/
theorem allCuspObstruction_mulVec_invTranspose_mulVec
    (width : C → ℝ) (lowerF lowerG : C → ℤ)
    (P : C → Matrix ι ι ℂ) (hP : ∀ c, IsUnit (P c).det)
    (a b : C → ℤ → ι → ℂ) :
    allCuspObstruction width lowerF lowerG
        (fun c n ↦ Matrix.mulVec (P c) (a c n))
          (fun c n ↦ Matrix.mulVec (Matrix.transpose ((P c)⁻¹)) (b c n)) =
      allCuspObstruction width lowerF lowerG a b := by
  simp only [allCuspObstruction, finiteCoefficientPairing_mulVec_invTranspose_mulVec
    _ _ (P _) (hP _)]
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
private theorem finiteCoefficientPairing_extend_eq (p q : ℤ)
    (a b : (Finset.Icc p (-q) : Finset ℤ) → ι → ℂ) :
    finiteCoefficientPairing p q (Function.extend Subtype.val a 0)
        (fun n ↦ Function.extend Subtype.val b 0 (-n)) = ∑ n, a n ⬝ᵥ b n := by
  rw [finiteCoefficientPairing, ← Finset.sum_attach]
  simp only [Finset.attach_eq_univ, neg_neg,
    Function.Injective.extend_apply Subtype.val_injective]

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
  simpa only [← allCuspJetObstruction_restrict_eq, neg_neg,
    Function.Injective.extend_apply Subtype.val_injective] using
    allCuspObstruction_mulVec_invTranspose_mulVec width lowerF lowerG P hP
      (fun c ↦ Function.extend Subtype.val (a c) 0)
      (fun c n ↦ Function.extend Subtype.val (b c) 0 (-n))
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
  simpa only [← allCuspJetObstruction_restrict_eq, neg_neg,
    Function.Injective.extend_apply Subtype.val_injective] using
    allCuspObstruction_eq_of_cuspScaling width width' lowerF lowerG
      (fun c ↦ Function.extend Subtype.val (a c) 0)
      (fun c n ↦ Function.extend Subtype.val (b c) 0 (-n))
      (fun c ↦ Function.extend Subtype.val (a' c) 0)
      (fun c n ↦ Function.extend Subtype.val (b' c) 0 (-n))
      scale hscale hwidth (fun c ↦ by
        rw [finiteCoefficientPairing_extend_eq, finiteCoefficientPairing_extend_eq]
        exact hcoeff c)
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
  have h := allCuspObstruction_reindex e width lowerF lowerG
    (fun c ↦ Function.extend Subtype.val (a c) 0)
    (fun c n ↦ Function.extend Subtype.val (b c) 0 (-n))
  simp only [← allCuspJetObstruction_restrict_eq, Function.comp_apply, neg_neg,
    Function.Injective.extend_apply Subtype.val_injective] at h
  convert h using 1
  congr 1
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
          (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex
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
/-- Given compatible chart coefficients, the associated differential is holomorphic at an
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
          (fun y ↦ F y ⬝ᵥ G y) (UpperHalfPlane.ofComplex
            (((q.out : ℂ) - conj (q.out : ℂ) * u) / (1 - u))) *
            deriv (fun w : ℂ ↦
              ((q.out : ℂ) - conj (q.out : ℂ) * w) / (1 - w)) u) →
      f (chartAt ℂ (.ofQuotient q)) =ᶠ[𝓝 0] h) :
    (OneForm.ofChartCoefficients f).HolomorphicAt (.ofQuotient q) := by
  apply OneForm.holomorphicAt_ofChartCoefficients f htrans
  exact actualPairedScalarChartCoefficient_analyticAt_ofQuotient
    H f F G ρ hρ k hFtransform hGtransform hF hG q hcoeff
private theorem cuspFunction_coeff_eventuallyEq (width : ℝ) (hwidth : 0 < width)
    (scale : ℂ) (ψ f : ℂ → ℂ)
    (hf : f =ᶠ[𝓝[≠] 0] fun q ↦ scale * ψ q / q) :
    f =ᶠ[𝓝[≠] 0] fun q ↦ scale * UpperHalfPlane.cuspFunction width
      (fun τ ↦ ψ (Function.Periodic.qParam width τ)) q / q := by
  filter_upwards [hf, UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq_nhdsNE
    hwidth (ψ := ψ)] with q hq hψ
  rw [hq, hψ]

private theorem cuspChart_facts {Γ : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ]
    (D : Γ.CuspDatum) :
    let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
    e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient ∧
      (.ofCusp D.cuspOrbit : Γ.CompactifiedQuotient) ∈ e.source ∧
      e (.ofCusp D.cuspOrbit) = 0 :=
  ⟨IsManifold.subset_maximalAtlas
      (Subgroup.CompactifiedQuotient.cuspChart_mem_atlas D le_rfl),
    Subgroup.CompactifiedQuotient.ofCusp_mem_cuspChart_source D le_rfl,
    Subgroup.CompactifiedQuotient.cuspChart_ofCusp D le_rfl⟩

/-- For a supplied compatible chart system with the stated cusp identity, the coefficient has
the actual ungauged paired scalar as its analytic Laurent factor. The opposite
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
        Function.Periodic.cuspFunction D.width (fun y ↦ F y ⬝ᵥ G y) q / q) :
    let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
    (OneForm.ofChartCoefficients f).coeff e =ᶠ[𝓝[≠] 0]
      fun q ↦ (D.width : ℂ) / (2 * π * I) * (fun y ↦ localF y ⬝ᵥ localG y) q / q := by
  let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
  obtain ⟨he, hsource, hzero⟩ := cuspChart_facts D
  have htarget : 0 ∈ e.target := by
    rw [← hzero]
    exact e.map_source hsource
  have hactual := cuspChartCoeff_eventuallyEq_of_opposite_gauges
    A D.width D.width_pos F G localF localG (D.width / (2 * π * I)) hF hG hcusp
  filter_upwards [hactual,
    nhdsWithin_le_nhds (e.open_target.mem_nhds htarget)] with q hq hqtarget
  rw [OneForm.coeff_ofChartCoefficients f htrans he hqtarget, hq]
/-- For a supplied compatible chart system with the stated cusp identity, finite principal
parts make
the associated differential meromorphic at the selected cusp. -/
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
        Function.Periodic.cuspFunction D.width (fun y ↦ F y ⬝ᵥ G y) q / q) :
    (OneForm.ofChartCoefficients f).MeromorphicAt (.ofCusp D.cuspOrbit) := by
  let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
  obtain ⟨he, hsource, hzero⟩ := cuspChart_facts D
  rw [OneForm.meromorphicAt_iff_of_mem_maximalAtlas he hsource, hzero]
  have hscalar : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction D.width
      (fun τ : ℍ ↦ localF (Function.Periodic.qParam D.width τ) ⬝ᵥ
        localG (Function.Periodic.qParam D.width τ))) 0 := by
      exact UpperHalfPlane.meromorphicAt_cuspFunction_dotProduct
        (F := fun τ ↦ localF (Function.Periodic.qParam D.width τ))
        (G := fun τ ↦ localG (Function.Periodic.qParam D.width τ)) hmerF hmerG
  have hcoeff := actualPairedScalarPointwiseOneForm_cuspCoeff
    f htrans D A F G localF localG hF hG hcusp
  have hmer : _root_.MeromorphicAt (fun q ↦ (D.width : ℂ) / (2 * π * I) *
      UpperHalfPlane.cuspFunction D.width
        (fun τ ↦ (fun y ↦ localF y ⬝ᵥ localG y) (Function.Periodic.qParam D.width τ)) q / q) 0 := by
    convert ((MeromorphicAt.const ((D.width : ℂ) / (2 * π * I)) 0).mul hscalar).div
      (MeromorphicAt.id 0) using 1; (funext q; simp [div_eq_mul_inv, mul_assoc])
  have hevent : (OneForm.ofChartCoefficients f).coeff e =ᶠ[𝓝[≠] 0]
      fun q ↦ (D.width : ℂ) / (2 * π * I) *
        UpperHalfPlane.cuspFunction D.width
          (fun τ ↦ (fun y ↦ localF y ⬝ᵥ localG y) (Function.Periodic.qParam D.width τ)) q / q :=
    cuspFunction_coeff_eventuallyEq D.width D.width_pos
      ((D.width : ℂ) / (2 * π * I)) (fun q ↦ localF q ⬝ᵥ localG q)
      ((OneForm.ofChartCoefficients f).coeff e) hcoeff
  exact hmer.congr hevent.symm
/-- Given a compatible chart system with the stated cusp identity, the residue is the
normalized effective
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
        Function.Periodic.cuspFunction D.width (fun y ↦ F y ⬝ᵥ G y) q / q) :
    (OneForm.ofChartCoefficients f).residue (.ofCusp D.cuspOrbit) =
      (D.width : ℂ) / (2 * π * I) *
        finiteCoefficientPairing lowerF lowerG coeffF coeffG := by
  let e := Subgroup.CompactifiedQuotient.cuspChart D le_rfl
  obtain ⟨he, hsource, hzero⟩ := cuspChart_facts D
  rw [OneForm.residue_eq_of_mem_maximalAtlas he hsource, hzero]
  have hcoeff := actualPairedScalarPointwiseOneForm_cuspCoeff
    f htrans D A F G localF localG hF hG hcusp
  have hscalar : _root_.MeromorphicAt (UpperHalfPlane.cuspFunction D.width
      (fun τ : ℍ ↦ (fun y ↦ localF y ⬝ᵥ localG y)
        (Function.Periodic.qParam D.width τ))) 0 :=
    by
      exact UpperHalfPlane.meromorphicAt_cuspFunction_dotProduct
        (F := fun τ ↦ localF (Function.Periodic.qParam D.width τ))
        (G := fun τ ↦ localG (Function.Periodic.qParam D.width τ)) hmerF hmerG
  have hevent : (OneForm.ofChartCoefficients f).coeff e =ᶠ[𝓝[≠] 0]
      fun q ↦ (D.width : ℂ) / (2 * π * I) *
        UpperHalfPlane.cuspFunction D.width
          (fun τ ↦ (fun y ↦ localF y ⬝ᵥ localG y) (Function.Periodic.qParam D.width τ)) q / q :=
    cuspFunction_coeff_eventuallyEq D.width D.width_pos
      ((D.width : ℂ) / (2 * π * I)) (fun q ↦ localF q ⬝ᵥ localG q)
      ((OneForm.ofChartCoefficients f).coeff e) hcoeff
  rw [Contour.residue_congr_nhdsNE hevent]
  rw [show (fun q ↦ (D.width : ℂ) / (2 * π * I) *
      UpperHalfPlane.cuspFunction D.width
        (fun τ ↦ (fun y ↦ localF y ⬝ᵥ localG y) (Function.Periodic.qParam D.width τ)) q / q) =
      fun q ↦ (D.width : ℂ) / (2 * π * I) *
        (UpperHalfPlane.cuspFunction D.width
          (fun τ ↦ (fun y ↦ localF y ⬝ᵥ localG y) (Function.Periodic.qParam D.width τ)) q / q) by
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
/-- The native residue theorem for a compatible chart system with the stated cusp identities.
The two matrix gauges cancel before the cusp residue calculation,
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
        Function.Periodic.cuspFunction (D c).val.width (fun y ↦ F c y ⬝ᵥ G c y) q / q)
    (hholomorphic : ∀ x, x ∉
      Set.range (Subgroup.CompactifiedQuotient.ofCusp (Γ := Γ)) →
      (OneForm.ofChartCoefficients f).HolomorphicAt x) :
    let : Finite Γ.CuspOrbit := Subgroup.CompactifiedQuotient.finite_cuspOrbit
    let := Fintype.ofFinite Γ.CuspOrbit
    allCuspObstruction (fun c ↦ (D c).val.width)
      lowerF lowerG coeffF coeffG = 0 := by
  classical
  let : Finite Γ.CuspOrbit := Subgroup.CompactifiedQuotient.finite_cuspOrbit
  let := Fintype.ofFinite Γ.CuspOrbit
  let s : Finset Γ.CompactifiedQuotient := Finset.univ.image (.ofCusp (Γ := Γ))
  have hsum := OneForm.sum_residue_eq_zero_of_forall_notMem (ω := OneForm.ofChartCoefficients f)
    s (fun x hx ↦ hholomorphic x (by simpa [s] using hx))
  rw [Finset.sum_image (fun _ _ _ _ h ↦ Subgroup.CompactifiedQuotient.ofCusp.inj h)] at hsum
  have hresidue (c : Γ.CuspOrbit) : (OneForm.ofChartCoefficients f).residue (.ofCusp c) =
      ((D c).val.width : ℂ) / (2 * π * I) *
        finiteCoefficientPairing (lowerF c) (lowerG c) (coeffF c) (coeffG c) := by
    have h := actualPairedScalarPointwiseOneForm_residue_ofCusp_eq_laurentCoeff_zero
      f htrans (D c).val (A c) (F c) (G c) (localF c) (localG c)
        (hF c) (hG c) (lowerF c) (lowerG c) (coeffF c) (coeffG c)
        (hmerF c) (hmerG c) (ha c) (hb c) (hcoeffF c) (hcoeffG c) (hcusp c)
    rwa [(D c).property] at h
  simp_rw [hresidue] at hsum
  calc
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG coeffF coeffG =
        (2 * π * I) * ∑ c, ((D c).val.width : ℂ) / (2 * π * I) *
          finiteCoefficientPairing (lowerF c) (lowerG c) (coeffF c) (coeffG c) := by
      rw [allCuspObstruction, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      field_simp
    _ = 0 := by rw [hsum, mul_zero]
/-- The weight-normalized pullback by a cusp scaling; only its upper-half-plane germ matters. -/
@[expose] def actualCuspPullback {Γ : Subgroup PSL(2, ℝ)} {ι : Type*} (D : Γ.CuspDatum)
    (k : ℤ) (F : ℍ → ι → ℂ) (z : ℂ) : ι → ℂ :=
  if 0 < z.im then
    (denom (Matrix.SpecialLinearGroup.mapGL ℝ (Quotient.out D.scaling)⁻¹)
      (UpperHalfPlane.ofComplex z) ^ (-k)) •
        F (D.scaling⁻¹ • UpperHalfPlane.ofComplex z)
  else 0
open _root_.Subgroup.CompactifiedQuotient in
private theorem weightTwoCuspCoeff_dotProduct {Γ : Subgroup PSL(2, ℝ)}
    {ι : Type*} [Fintype ι] (D : Γ.CuspDatum) (k : ℤ) (F G : ℍ → ι → ℂ) :
    weightTwoCuspCoeff (fun τ ↦ F τ ⬝ᵥ G τ) D =ᶠ[𝓝[≠] 0]
      fun q ↦ (D.width : ℂ) / (2 * π * I) *
        Function.Periodic.cuspFunction D.width
          (fun z ↦ actualCuspPullback D k F z ⬝ᵥ actualCuspPullback D (2 - k) G z) q / q := by
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) zero_lt_one)] with q hq₀ hq
  have hq₀' : q ≠ 0 := Set.mem_compl_singleton_iff.mp hq₀
  have hy := Function.Periodic.im_invQParam_pos_of_norm_lt_one D.width_pos
    (by simpa [Metric.mem_ball, dist_zero_right] using hq) hq₀'
  let z := UpperHalfPlane.ofComplex (Function.Periodic.invQParam D.width q)
  let a := Quotient.out D.scaling
  let d := denom (Matrix.SpecialLinearGroup.mapGL ℝ a⁻¹) z
  have hscaling : (a : PSL(2, ℝ)) = D.scaling := Quotient.out_eq _
  have hderiv : Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ z = (d ^ 2)⁻¹ := by
    rw [← hscaling]
    exact Matrix.SpecialLinearGroup.smulDeriv_coe a⁻¹ z
  have hpow : d ^ (-(2 - k)) * d ^ (-k) = (d ^ 2)⁻¹ := by
    have hd : d ≠ 0 := denom_ne_zero _ _
    rw [← zpow_add₀ hd, show -(2 - k) + -k = -2 by omega, _root_.zpow_neg, zpow_ofNat]
  rw [Function.Periodic.cuspFunction_eq_of_ne_zero _ _ hq₀']
  simp only [actualCuspPullback, ite_eq_left hy, weightTwoCuspCoeff,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, ← mul_assoc]
  change _ * _ * Matrix.ProjectiveSpecialLinearGroup.smulDeriv D.scaling⁻¹ z / q =
    _ * d ^ (-(2 - k)) * d ^ (-k) * _ / q
  rw [hderiv, mul_assoc _ (d ^ (-(2 - k))) (d ^ (-k)), hpow]
  ring

open _root_.Subgroup.CompactifiedQuotient in
/-- Actual modular data with opposite cusp gauges determine a global meromorphic differential.
Its native chart coefficients satisfy the transition law, and the full paired Laurent expansion
in each cusp is the sum of the products of the two ungauged component expansions. -/
theorem exists_actualPairedScalarDifferential_of_gauges
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    (hmerF : ∀ c i, _root_.MeromorphicAt
      (UpperHalfPlane.cuspFunction (D c).val.width fun z : ℍ ↦
        localF c (Function.Periodic.qParam (D c).val.width z) i) 0)
    (hmerG : ∀ c i, _root_.MeromorphicAt
      (UpperHalfPlane.cuspFunction (D c).val.width fun z : ℍ ↦
        localG c (Function.Periodic.qParam (D c).val.width z) i) 0) :
    let Γ := H.map sl2zToPSL2R
    ∃ ω : OneForm Γ.CompactifiedQuotient,
      (∀ x, ω.MeromorphicAt x) ∧
      (∀ q : MulAction.orbitRel.Quotient Γ ℍ, ω.HolomorphicAt (.ofQuotient q)) ∧
      pullbackCoeff ω = (fun τ ↦ globalF τ ⬝ᵥ globalG τ) ∧
      (∀ e e' : OpenPartialHomeomorph Γ.CompactifiedQuotient ℂ,
        e ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
        e' ∈ IsManifold.maximalAtlas 𝓘(ℂ) 1 Γ.CompactifiedQuotient →
        ∀ y, y ∈ e.source → y ∈ e'.source →
          ω.coeff e' (e' y) = ω.coeff e (e y) * deriv (e ∘ e'.symm) (e' y)) ∧
      ∀ c : Γ.CuspOrbit,
        let d := (D c).val
        let F (τ : ℍ) := localF c (Function.Periodic.qParam d.width τ)
        let G (τ : ℍ) := localG c (Function.Periodic.qParam d.width τ)
        let P : ℍ → ℂ := fun τ ↦ F τ ⬝ᵥ G τ
        (ω.coeff (cuspChart d le_rfl) =ᶠ[𝓝[≠] 0] fun q ↦
          (d.width : ℂ) / (2 * π * I) * UpperHalfPlane.cuspFunction d.width P q / q) ∧
        UpperHalfPlane.laurentQExpansion d.width P =
          ∑ i, UpperHalfPlane.laurentQExpansion d.width (fun τ ↦ F τ i) *
            UpperHalfPlane.laurentQExpansion d.width (fun τ ↦ G τ i) := by
  let Γ := H.map sl2zToPSL2R
  let pair : ℍ → ℂ := fun τ ↦ globalF τ ⬝ᵥ globalG τ
  let P (c : Γ.CuspOrbit) : ℍ → ℂ := fun τ ↦
    localF c (Function.Periodic.qParam (D c).val.width τ) ⬝ᵥ
      localG c (Function.Periodic.qParam (D c).val.width τ)
  have hhol : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) pair := by
    convert (MDifferentiable.sum (t := Finset.univ) fun i _ ↦
      (hglobalF i).mul (hglobalG i)) using 1
    funext τ
    simp only [pair, dotProduct, Finset.sum_apply, Pi.mul_apply]
  have hm (c : Γ.CuspOrbit) :
      _root_.MeromorphicAt (UpperHalfPlane.cuspFunction (D c).val.width (P c)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_dotProduct (hmerF c) (hmerG c)
  have heq (c : Γ.CuspOrbit) :
      weightTwoCuspCoeff pair (D c).val =ᶠ[𝓝[≠] 0]
        fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) *
          UpperHalfPlane.cuspFunction (D c).val.width (P c) q / q := by
    let d := (D c).val
    let scale : ℂ := (d.width : ℂ) / (2 * π * I)
    have hcancel := cuspChartCoeff_eventuallyEq_of_opposite_gauges
      (A c) d.width d.width_pos (actualCuspPullback d k globalF)
      (actualCuspPullback d (2 - k) globalG) (localF c) (localG c) scale
      (hF c) (hG c) (weightTwoCuspCoeff_dotProduct d k globalF globalG)
    exact cuspFunction_coeff_eventuallyEq d.width d.width_pos scale
      (fun q ↦ localF c q ⬝ᵥ localG c q) (weightTwoCuspCoeff pair d) hcancel
  have hmer (c : Γ.CuspOrbit) : _root_.MeromorphicAt (weightTwoCuspCoeff pair (D c).val) 0 :=
    (((_root_.MeromorphicAt.const (((D c).val.width : ℂ) / (2 * π * I)) 0).mul (hm c)).div
      (_root_.MeromorphicAt.id 0)).congr (heq c).symm
  obtain ⟨ω, hω, hωhol, hpull, hcusp⟩ := exists_weightTwoDifferential (Γ := Γ) (f := pair)
    (pairedScalar_mul_smulDeriv_effectiveImage globalF globalG ρ hρ k hFtransform hGtransform)
    hhol D hmer
  refine ⟨ω, hω, hωhol, hpull, ?_, ?_⟩
  · exact fun _ _ he he' _ hy hy' ↦ ω.coeff_eq_coeff_mul_deriv he he' hy hy'
  · intro c
    refine ⟨(hcusp (D c).val).trans (heq c), ?_⟩
    let w := (D c).val.width
    let F (τ : ℍ) := localF c (Function.Periodic.qParam w τ)
    let G (τ : ℍ) := localG c (Function.Periodic.qParam w τ)
    exact TauCeti.UpperHalfPlane.laurentQExpansion_dotProduct w F G (hmerF c) (hmerG c)


open _root_.Subgroup.CompactifiedQuotient in
/-- The residue theorem applied to the constructed differential gives zero for the finite
width-weighted convolution of the opposite-gauge coefficients. -/
theorem actualPairedScalar_allCuspObstruction_eq_zero_of_gauges
    (H : Subgroup SL(2, ℤ)) [H.FiniteIndex]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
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
 :
    letI := Fintype.ofFinite (H.map sl2zToPSL2R).CuspOrbit
    allCuspObstruction (fun c ↦ (D c).val.width)
      lowerF lowerG coeffF coeffG = 0 := by
  classical
  let Γ := H.map sl2zToPSL2R
  let : Fintype Γ.CuspOrbit := Fintype.ofFinite _
  let P (c : Γ.CuspOrbit) : ℍ → ℂ := fun τ ↦
    localF c (Function.Periodic.qParam (D c).val.width τ) ⬝ᵥ
      localG c (Function.Periodic.qParam (D c).val.width τ)
  obtain ⟨ω, _, hωhol, _, _, hcusp⟩ :=
    exists_actualPairedScalarDifferential_of_gauges H globalF globalG ρ hρ k
      hFtransform hGtransform hglobalF hglobalG D A localF localG hF hG hmerF hmerG
  let S : Finset Γ.CompactifiedQuotient := Finset.univ.image ofCusp
  have hsum := OneForm.sum_residue_eq_zero_of_forall_notMem (ω := ω) S (by
    intro x hx
    cases x with
    | ofQuotient q => exact hωhol q
    | ofCusp c => exact (hx (by simp [S])).elim)
  rw [Finset.sum_image (fun _ _ _ _ h ↦ ofCusp.inj h)] at hsum
  have hm (c : Γ.CuspOrbit) :
      _root_.MeromorphicAt (UpperHalfPlane.cuspFunction (D c).val.width (P c)) 0 :=
    UpperHalfPlane.meromorphicAt_cuspFunction_dotProduct (hmerF c) (hmerG c)
  have hres (c : Γ.CuspOrbit) :
      ω.residue (ofCusp c) =
        ((D c).val.width : ℂ) / (2 * π * I) *
          finiteCoefficientPairing (lowerF c) (lowerG c) (coeffF c) (coeffG c) := by
    obtain ⟨he, hs, hz⟩ := cuspChart_facts (D c).val
    rw [← (D c).property, OneForm.residue_eq_of_mem_maximalAtlas he hs, hz,
      Contour.residue_congr_nhdsNE (hcusp c).1, (D c).property]
    rw [show (fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) *
        UpperHalfPlane.cuspFunction (D c).val.width (P c) q / q) =
        (fun q ↦ ((D c).val.width : ℂ) / (2 * π * I) *
          (UpperHalfPlane.cuspFunction (D c).val.width (P c) q / q)) by funext q; ring]
    rw [Contour.residue_const_mul,
      residue_cuspFunction_div_eq_laurentQExpansion_coeff_zero _ (D c).val.width_pos _ (hm c)]
    congr 1
    rw [show UpperHalfPlane.laurentQExpansion (D c).val.width (P c) = _ from (hcusp c).2]
    exact laurentSeries_coeff_zero_sum_mul_eq_finiteCoefficientPairing _ _ _ _ _ _
      (hcoeffF c) (hcoeffG c) (ha c) (hb c)
  simp_rw [hres] at hsum
  calc
    allCuspObstruction (fun c ↦ (D c).val.width) lowerF lowerG coeffF coeffG =
        (2 * π * I) * ∑ c, ((D c).val.width : ℂ) / (2 * π * I) *
          finiteCoefficientPairing (lowerF c) (lowerG c) (coeffF c) (coeffG c) := by
      rw [allCuspObstruction, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro c _
      field_simp
    _ = 0 := by rw [hsum, mul_zero]

end TauCeti.Terry

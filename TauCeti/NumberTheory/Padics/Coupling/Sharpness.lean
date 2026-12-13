/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Coupling.SelectedCoefficient
public import TauCeti.NumberTheory.Padics.Coupling.Substitution
public import TauCeti.RingTheory.PowerSeries.Exp.Ultra.Coefficient
import TauCeti.RingTheory.PowerSeries.Exp.Subst
import TauCeti.RingTheory.MvPowerSeries.Rename
import TauCeti.RingTheory.MvPowerSeries.Rescale
import TauCeti.Data.Finsupp.Factorial
import TauCeti.Data.Finsupp.Weight

/-!
# The sharp coefficient of a coupling family

In the distinguished copy add a unit-norm multiple of the source variable to the partner variable.
In each other copy substitute a multiple of the source variable. For multiplicities `j`, the
selected degree has `p ^ e i * j i` at source `i` and counts `j i` at its partner.
The theorem computes the norm of the coefficient at these two degrees when the original
product of rescalings is integral. In additive valuations the answer is the total multiplicity
times the valuation of the scale, minus the valuation of the partner-degree factorial.

The coefficient calculation adapts `New.IsCouplingFamily.norm_coeff_pairExponent` from
[`Couplings.lean`](https://github.com/lsernau/grh-lean/blob/72fead102f663d5c7a407964a13dc0cf9d977207/grh/src/New/Derivatives/Sharpness/Couplings.lean#L348-L407)
in `grh-lean` (Apache 2.0, copyright 2026 Anthropic, PBC).
-/

public section

open MvPowerSeries Finset Function
namespace TauCeti.IsCouplingFamily

variable {X K : Type*} [CommRing K]

private theorem copySubst_source_rescale (d : K) (F : MvPowerSeries X K) :
    copySubst ![1, (0 : K)] (rescale (fun _ : X ↦ d) F) = copySubst ![d, 0] F := by
  rw [copySubst_apply, subst_rescale _ _ (hasSubst_sum_smul_X _), copySubst_apply]
  congr 1
  funext x
  simp [Fin.sum_univ_two, Pi.smul_apply']

private theorem rescale_copySubst_copies (a r : Fin 2 → K) (F : MvPowerSeries X K) :
    rescale (fun x : X × Fin 2 ↦ r x.2) (copySubst a F) = copySubst (fun k ↦ a k * r k) F := by
  rw [rescale_eq_subst, copySubst_apply, copySubst_apply,
    subst_comp_subst_apply (hasSubst_sum_smul_X a) (HasSubst.smul_X _)]
  congr 1
  funext x
  simp only [← coe_substAlgHom (HasSubst.smul_X _), map_sum, map_smul, substAlgHom_X,
    Pi.smul_apply', smul_smul]

private theorem constantCoeff_copySubst (a : Fin 2 → K) (F : MvPowerSeries X K) :
    constantCoeff (copySubst a F) = constantCoeff F := by
  rw [← constantCoeff_killCompl (Embedding.sectL X (0 : Fin 2)), killCompl_copySubst,
    constantCoeff_rescale]

variable [Algebra ℚ K]

private theorem copySubst_exp (a : Fin 2 → K) (c : K) {Z : MvPowerSeries X K}
    (hZ : constantCoeff Z = 0) :
    copySubst a ((PowerSeries.exp K).subst (c • Z)) =
      (PowerSeries.exp K).subst (c • copySubst a Z) := by
  have hs : PowerSeries.HasSubst (c • Z) := .of_constantCoeff_zero (by simp [hZ])
  rw [copySubst_apply, subst_powerSeriesSubst (hasSubst_sum_smul_X a) hs, ← copySubst_apply,
    map_smul]

private theorem prod_copySubst_couplingSubst_factor {I : Type*} [Fintype I] [DecidableEq I]
    (F U W Winv Z : MvPowerSeries X K) (c : K) (δ : I → K) (i₀ : I)
    (hZ : constantCoeff Z = 0) (hWI : W * Winv = 1)
    (hF : F = W * (PowerSeries.exp K).subst (c • Z))
    (hU : ∏ i : I, rescale (fun _ : X ↦ δ i) F = U) :
    ∏ i : I, copySubst (couplingSubst δ i₀ i) F =
      copySubst ![1, 0] U * copySubst ![δ i₀, 1] W * copySubst ![δ i₀, 0] Winv *
        (PowerSeries.exp K).subst (c • (copySubst ![δ i₀, 1] Z - copySubst ![δ i₀, 0] Z)) := by
  classical
  let d := δ i₀
  let B := (univ.erase i₀).prod fun i ↦ copySubst ![δ i, 0] F
  have hG : ∏ i : I, copySubst (couplingSubst δ i₀ i) F = copySubst ![d, 1] F * B := by
    rw [← mul_prod_erase _ _ (mem_univ i₀)]
    rw [show couplingSubst δ i₀ i₀ = ![d, 1] by simp [couplingSubst_def, d]]
    exact congrArg (_ * ·) (prod_congr rfl fun i hi ↦ by
      rw [couplingSubst_def, ite_eq_right (ne_of_mem_erase hi)])
  have hB : copySubst ![1, 0] U = copySubst ![d, 0] F * B := by
    rw [← hU, map_prod, ← mul_prod_erase _ _ (mem_univ i₀)]
    simp only [copySubst_source_rescale, B, d]
  let Z₀ := copySubst ![d, 0] Z
  let Z₁ := copySubst ![d, 1] Z
  have hz₀ : PowerSeries.HasSubst (c • Z₀) := .of_constantCoeff_zero (by
    simp only [Z₀, constantCoeff_smul, constantCoeff_copySubst, hZ, smul_zero])
  have hz' : PowerSeries.HasSubst (c • (Z₁ - Z₀)) := .of_constantCoeff_zero (by
    simp only [Z₀, Z₁, constantCoeff_smul, map_sub, constantCoeff_copySubst, sub_self, smul_zero])
  have hE : (PowerSeries.exp K).subst (c • Z₀) *
      (PowerSeries.exp K).subst (c • (Z₁ - Z₀)) = (PowerSeries.exp K).subst (c • Z₁) := by
    rw [← PowerSeries.subst_exp_add hz₀ hz', ← smul_add, add_sub_cancel]
  have hunit := congrArg (copySubst ![d, 0]) hWI
  rw [map_mul, map_one] at hunit
  rw [hG, hB, hF]
  simp only [map_mul, copySubst_exp _ _ hZ]
  rw [← hE]
  linear_combination -B * (PowerSeries.exp K).subst (c • Z₀) *
    copySubst ![d, 1] W * (PowerSeries.exp K).subst (c • (Z₁ - Z₀)) * hunit

end TauCeti.IsCouplingFamily

open MvPowerSeries Finsupp IsLocalRing Finset Function
namespace TauCeti.IsCouplingFamily
variable {K Φ B I : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]
  [Fintype Φ] [Fintype B] [Fintype I] [DecidableEq I]
  {p : ℕ} {S : Set ℕ} {pr : ℕ → Φ → Φ} {l : ℕ → ℕ → Subring.unitClosedBall K}

private theorem isUnit_constantCoeff_of_prod_rescale_eq_map {X I K : Type*} [CommRing K] [Fintype I]
    (A : Subring K) (a : A) (U : MvPowerSeries X A) (F : MvPowerSeries X K) (δ : I → K)
    (ha : IsUnit a) (hz : constantCoeff F = A.subtype a)
    (hU : ∏ i : I, rescale (fun _ : X ↦ δ i) F = U.map A.subtype) : IsUnit (constantCoeff U) := by
  have hres (i : I) : constantCoeff (rescale (fun _ : X ↦ δ i) F) = A.subtype a := by
    rwa [constantCoeff_rescale]
  have heq : a ^ Fintype.card I = constantCoeff U := by
    apply A.subtype_injective
    simpa only [map_prod, constantCoeff_map, hres, Finset.prod_const, Finset.card_univ, map_pow]
      using congrArg constantCoeff hU
  rw [← heq]
  exact ha.pow _

private theorem norm_coeff_mul_prod_pderiv_copySubst {K X J : Type*} [NormedField K]
    [IsUltrametricDist K] [Fintype J] (u : (Subring.unitClosedBall K)ˣ)
    (U W Wi Ξ : MvPowerSeries X (Subring.unitClosedBall K)) (hWI : W * Wi = 1)
    (α : X →₀ ℕ) (y : J → X) (j : J → ℕ)
    (hunit : IsUnit (coeff α (rescale (fun _ : X ↦ (↑u⁻¹ : Subring.unitClosedBall K)) U *
      ∏ i : J, pderiv (y i) Ξ ^ j i))) :
    let A := Subring.unitClosedBall K
    let f := A.subtype
    let V := copySubst ![1, (0 : A)] U * copySubst ![(u : A), 1] W * copySubst ![(u : A), 0] Wi
    let H := copySubst ![(u : A), (1 : A)] Ξ - copySubst ![(u : A), 0] Ξ
    let ι₀ := Embedding.sectL X (0 : Fin 2)
    let ι₁ := Embedding.sectL X (1 : Fin 2)
    let β := ∑ i : J, j i • single (y i) 1
    ‖coeff (α.embDomain ι₀)
      (V.map f * (β.embDomain ι₁).prod fun x n ↦ pderiv x (H.map f) ^ n)‖ = 1 := by
  classical
  intro A f V H ι₀ ι₁ β
  have hV : killCompl ι₀ V = U := by
    simp only [V, ι₀, map_mul, killCompl_copySubst, Matrix.cons_val_zero]
    -- The source copy has constant scale one, so its rescaling fixes the integral prefactor.
    change rescale (1 : X → A) U * rescale _ W * rescale _ Wi = U
    rw [rescale_one, RingHom.id_apply, mul_assoc, ← map_mul, hWI, map_one, mul_one]
  have hD (z : X) : killCompl ι₀ (pderiv (z, (1 : Fin 2)) H) =
      rescale (fun _ ↦ (u : A)) (pderiv z Ξ) := by
    simp [H, ι₀, pderiv_copySubst, killCompl_copySubst]
  let D := ∏ i : J, pderiv (y i) Ξ ^ j i
  have hP : killCompl ι₀ ((β.embDomain ι₁).prod fun x n ↦ pderiv x H ^ n) =
      rescale (fun _ ↦ (u : A)) D := by
    rw [prod_embDomain, show β = _ from rfl, ← prod_finsetSum_index (fun _ ↦ pow_zero _)
      (fun _ _ _ ↦ pow_add _ _ _)]
    simp [D, ι₁, Finsupp.smul_single, prod_single_index, hD]
  let S₀ := rescale (fun _ : X ↦ (↑u⁻¹ : A)) U
  have hS₀ : rescale (fun _ : X ↦ (u : A)) S₀ = U := by
    simpa [S₀] using rescale_inv_rescale (fun _ : X ↦ u⁻¹) U
  have hunit' : IsUnit (coeff α (U * rescale (fun _ ↦ (u : A)) D)) := by
    rw [← hS₀, ← map_mul, coeff_rescale, Finsupp.prod_pow_eq_pow_degree]
    exact (u.isUnit.pow _).mul hunit
  rw [show ((β.embDomain ι₁).prod fun x n ↦ pderiv x (H.map f) ^ n) =
        (((β.embDomain ι₁).prod fun x n ↦ pderiv x H ^ n).map f) by
      simp [Finsupp.prod, pderiv_map]]
  rw [← map_mul, coeff_map, ← coeff_killCompl, map_mul, hV, hP]
  exact isUnit_unitClosedBall_iff_norm_eq_one.mp hunit'

private theorem norm_factorial_mul_norm_coeff_mul_subst_exp_copies {X K : Type*} [NormedField K]
    [IsUltrametricDist K] [CharZero K] (V H : MvPowerSeries (X × Fin 2) (Subring.unitClosedBall K))
    {κ : K} (hκ : 1 < ‖κ‖) (α β : X →₀ ℕ) :
    let f := (Subring.unitClosedBall K).subtype
    let ι₀ := Embedding.sectL X (0 : Fin 2)
    let ι₁ := Embedding.sectL X (1 : Fin 2)
    let σ₀ : Fin 2 → K := ![1, 0]
    rescale (fun x : X × Fin 2 ↦ σ₀ x.2) (H.map f) = 0 →
    ‖coeff (α.embDomain ι₀)
      (V.map f * (β.embDomain ι₁).prod fun x n ↦ pderiv x (H.map f) ^ n)‖ = 1 →
    ‖β.prod (fun _ n ↦ (n.factorial : K))‖ * ‖coeff (α.embDomain ι₀ + β.embDomain ι₁)
      (V.map f * (PowerSeries.exp K).subst (κ • H.map f))‖ = ‖κ‖ ^ β.degree := by
  classical
  intro f ι₀ ι₁ σ₀ hzero hlead
  have hfix : ∀ i ∈ (α.embDomain ι₀).support, σ₀ i.2 = 1 := by
    intro i hi
    rw [support_embDomain, Finset.mem_map] at hi
    obtain ⟨x, _, rfl⟩ := hi
    rfl
  have hb (Q : MvPowerSeries (X × Fin 2) (Subring.unitClosedBall K)) (t) :
      ‖coeff t (Q.map f)‖ ≤ 1 := by
    rw [coeff_map]
    exact Subring.mem_unitClosedBall.mp (coeff t Q).property
  have hnorm := norm_coeff_mul_subst_exp_of_norm_coeff_mul_prod_pderiv_eq_one_of_rescale_eq_zero
    (V.map f) (H.map f) (hb _) (hb _) hκ (α.embDomain ι₀) (β.embDomain ι₁)
    (fun x ↦ σ₀ x.2) (fun i hi ↦ (hfix i hi).trans_ne one_ne_zero) hzero hlead
  have hdeg : (β.embDomain ι₁).degree = β.degree := by
    rw [embDomain_eq_mapDomain, degree_mapDomain]
  rw [hdeg, prod_embDomain] at hnorm
  simpa only [mul_comm] using (eq_div_iff (norm_ne_zero_iff.mpr (β.prod_factorial_ne_zero
    (R := K)))).mp hnorm

/-- For a lowest-exponent family, the norm of the selected coefficient in the distinguished
two-copy substitution, multiplied by the norm of the partner-degree factorial, is the norm
of the exponential scale raised to the total multiplicity. The distinguished source scale can be
any scalar of norm one. -/
theorem norm_factorial_mul_norm_coeff_prod_copySubst_couplingSubst
    (hp : 1 < p) (hpK : ‖(p : K)‖ < 1) (hS : 0 ∉ S) (s : Finset Φ) {e : s → ℕ}
    (he : IsCouplingFamily S (fun k (i : s) ↦ pr k i) e) (b : B) (j : s → ℕ)
    (hl : ∀ i : s, j i ≠ 0 → IsUnit (l (e i) 0)) (κ : K) (hκ : 1 < ‖κ‖)
    (W U : MvPowerSeries (Φ × B) (Subring.unitClosedBall K)) (hW : IsUnit W)
    (F : MvPowerSeries (Φ × B) K)
    (hF : F = W.map (Subring.unitClosedBall K).subtype * (PowerSeries.exp K).subst
      (κ • (couplingSum p S pr l).map (Subring.unitClosedBall K).subtype))
    (δ : I → K) (i₀ : I) (hδ : ‖δ i₀‖ = 1)
    (hU : ∏ i : I, rescale (fun _ : Φ × B ↦ δ i) F = U.map (Subring.unitClosedBall K).subtype) :
    let α := ∑ i : s, j i • single (i.val, b) (p ^ e i)
    let β := ∑ i : s, j i • single (pr (e i) i, b) 1
    ‖β.prod (fun _ n ↦ (n.factorial : K))‖ *
      ‖coeff (α.embDomain (Embedding.sectL (Φ × B) (0 : Fin 2)) +
        β.embDomain (Embedding.sectL (Φ × B) 1)) (∏ i : I, copySubst (couplingSubst δ i₀ i) F)‖ =
        ‖κ‖ ^ ∑ i : s, j i := by
  classical
  intro α β
  let A := Subring.unitClosedBall K
  let f := A.subtype
  let a : A := ⟨δ i₀, Subring.mem_unitClosedBall.mpr hδ.le⟩
  let u := (isUnit_unitClosedBall_iff_norm_eq_one.mpr hδ : IsUnit a).unit
  let Ξ : MvPowerSeries (Φ × B) A := couplingSum p S pr l
  -- The inverse is taken over the valuation ring before substituting or changing coefficients.
  let Wi : MvPowerSeries (Φ × B) A := ↑(hW.unit⁻¹)
  let V := copySubst ![1, (0 : A)] U * copySubst ![a, 1] W * copySubst ![a, 0] Wi
  let H := copySubst ![a, (1 : A)] Ξ - copySubst ![a, 0] Ξ
  have hWI : W * Wi = 1 := by simpa only [Wi, IsUnit.unit_spec] using hW.unit.mul_inv
  have hΞ : constantCoeff Ξ = 0 := constantCoeff_couplingSum (zero_lt_one.trans hp).ne'
  have hΞK : constantCoeff (κ • Ξ.map f) = 0 := by simp [smul_eq_C_mul, hΞ]
  have hz : constantCoeff F = f (constantCoeff W) := by
    rw [hF, map_mul, constantCoeff_map, PowerSeries.constantCoeff_subst_of_constantCoeff_zero hΞK]
    simp [f]
  have hU0 := isUnit_constantCoeff_of_prod_rescale_eq_map A _ U F δ (hW.map constantCoeff) hz hU
  have hvec (m n : A) : (fun k ↦ f (![m, n] k)) = ![f m, f n] := by
    funext k
    fin_cases k <;> rfl
  have hfa : f a = δ i₀ := rfl
  have hG : ∏ i : I, copySubst (couplingSubst δ i₀ i) F =
      V.map f * (PowerSeries.exp K).subst (κ • H.map f) := by
    simpa only [V, H, map_mul, map_sub, map_copySubst, hvec, hfa, map_one, map_zero] using
      prod_copySubst_couplingSubst_factor F (U.map f) (W.map f) (Wi.map f) (Ξ.map f) κ δ i₀
        (by simp [hΞ]) (by rw [← map_mul, hWI, map_one]) hF hU
  -- Setting the entire partner block to zero kills the translated difference.
  let σ₀ : Fin 2 → K := ![1, 0]
  have hmask (m n : K) : (fun k ↦ ![m, n] k * σ₀ k) = ![m, 0] := by
    funext k
    fin_cases k <;> simp [σ₀]
  have hzero : rescale (fun x : (Φ × B) × Fin 2 ↦ σ₀ x.2) (H.map f) = 0 := by
    simp only [H, map_sub, map_copySubst, hvec, rescale_copySubst_copies, hmask, sub_self]
  let S₀ := rescale (fun _ : Φ × B ↦ (↑u⁻¹ : A)) U
  have hunit := (he.isUnit_coeff_mul_prod_pderiv_couplingSum_iff (l := l) hp hpK hS s b j S₀).2
    ⟨by simpa only [S₀, constantCoeff_rescale] using hU0, hl⟩
  have hlead := norm_coeff_mul_prod_pderiv_copySubst u U W Wi Ξ hWI α (fun i : s ↦ (pr (e i) i, b))
    j hunit
  have hnorm := norm_factorial_mul_norm_coeff_mul_subst_exp_copies V H hκ α β hzero hlead
  have hdeg : β.degree = ∑ i : s, j i := by
    simp only [β, map_sum, map_nsmul, degree_single, nsmul_eq_mul, mul_one, Nat.cast_id]
  rwa [← hG, hdeg] at hnorm

end TauCeti.IsCouplingFamily

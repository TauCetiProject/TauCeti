/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Symplectic.Complex.ImInner.Basic
public import TauCeti.Geometry.Symplectic.ConleyZehnder
public import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Sobolev
import TauCeti.Algebra.Order.Field.Basic
import TauCeti.Analysis.Complex.EquivRealProd
import TauCeti.Analysis.InnerProductSpace.Calculus
import TauCeti.Geometry.Symplectic.Floer.Linearization.Pullback
import TauCeti.Geometry.Symplectic.Floer.Linearization.Quadratic
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.Index
import TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.UnitTangent
import TauCeti.Geometry.Symplectic.Floer.Sobolev.BandChart.AsymptoticLoop
import TauCeti.Analysis.Sobolev.Conformal.Compact
import TauCeti.MeasureTheory.Function.Lp.Linfty.Basic

/-!
# The index of a Cauchy–Riemann operator on a sphere with moving input ends

Let `F` be a finite-dimensional complex inner product space of complex dimension `n`, with the
symplectic form `Im ⟪·, ·⟫`. A sphere with moving input ends has finitely many input ends with
centers `c i` and nonzero scales `a i`, `i ∈ ι`, and an output end at `∞`: it is the plane minus the
centers, `U = ℂ ∖ {c i}`, and `φ_e` denotes the chart of its end `e`
(`TauCeti.Floer.movingEndChart`). The members of the associativity family of the pair-of-pants
product are such spheres, with three inputs. This file proves the index formula for a first-order
operator

`D ξ = ∂s ξ + i ∂t ξ + C(z) ξ`

on `U` whose zeroth-order term, read along `φ_e` as `i conj(φ_e') C(φ_e)`, converges on every end
`e` to a nondegenerate loop `S_e(t)`, so that `D` read along `φ_e` is asymptotic to
`∂s + i (∂t - S_e(t))`: its realization `W^{1,2}_0(U, F) → L²(U, F)`, for the cylindrical weight
`TauCeti.Floer.movingEndsWeight c`, is Fredholm, of index

`ind D = ∑ e, CZ(Ψ_e) - (|ι| - 1) n`,

where `e` runs over the `|ι| + 1` ends and `Ψ_e` is the propagator on `[0, 1]` of `ζ' = S_e(t) ζ`
(`TauCeti.Floer.isFredholm_jetOperator_movingEnds_and_index_eq_sum_conleyZehnderIndex`).
Here `1 - |ι|` is the Euler characteristic of the sphere with `|ι| + 1` punctures. All ends are read
in positive end charts, so the output end enters with the same sign as the input ends.

The loops need only be continuous, and nothing is assumed of `C` beyond the essential boundedness
of the coefficient field of `D`, which is automatic for `C` continuous on `U`
(`TauCeti.Floer.memLp_inv_sqrt_movingEndsWeight_smul_of_tendstoUniformlyOn`). In particular `D`
need not be the linearization of a Hamiltonian perturbation along a map into `F`: this is the form
that the linearized Floer operator along a sphere with moving input ends in a symplectic manifold
takes in a unitary frame of the pulled-back tangent bundle. For maps into `F` itself the formula is
in `TauCeti.Geometry.Symplectic.Floer.PairOfPants.MovingEnds.ConleyZehnder`.

The proof changes the ends of the quadratic model one at a time. The model is the linearized
operator of the Hamiltonians `-(π / 2) ‖y‖²` on all ends along the constant map `0`, which has index
`0`; its asymptotic loop is `π i` on the input ends and `-π i` on the output end, of Conley–Zehnder
index `n` and `-n`. Beyond the height `1` the ends are disjoint
(`TauCeti.Floer.movingEndCoord_le_one_of_ne`), so a cutoff changes the zeroth-order term on one end
only, and each change adds the difference of the Conley–Zehnder indices of the two loops
(`TauCeti.ConformalBandChart.isFredholm_and_index_eq_add_conleyZehnderIndex_sub`).

## References

* M. Schwarz, *Cohomology operations from S¹-cobordisms in Floer homology*, PhD thesis,
  ETH Zürich (1995), on the index of Cauchy–Riemann operators on punctured spheres and the
  associativity of the pair-of-pants product through families of four-punctured spheres.
* D. McDuff and D. Salamon, *J-holomorphic curves and symplectic topology*, 2nd ed., AMS
  Colloquium Publications 52, 2012, Appendix C, on the Riemann–Roch theorem for real
  Cauchy–Riemann operators.
-/

public section

noncomputable section

open Complex Function Set Filter MeasureTheory TauCeti.ThricePuncturedSphere
  TauCeti.ThricePuncturedSphere.Puncture
open Real (pi_pos two_pi_pos)
open scoped Topology ENNReal InnerProductSpace Real ComplexConjugate

namespace TauCeti.Floer

open SymplecticForm

variable {ι : Type*} [Fintype ι] {c a : ι → ℂ}

/-! ### Zeroth-order terms on the ends -/

section Ends

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Beyond the height `0` of an end, the term `(√ρ)⁻¹ x` on conformal jets, for the cylindrical
weight `ρ`, is at most the term `i conj(φ') x` read along the chart `φ` of the end. -/
theorem norm_inv_sqrt_movingEndsWeight_smul_le {e : Option ι} (ha : ∀ i, e = some i → a i ≠ 0)
    {ζ : ℝ × ℝ} (hζ : 0 < ζ.1) (x : E) :
    ‖(√(movingEndsWeight c (movingEndChart c a e ζ)))⁻¹ • x‖ ≤
      ‖(I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) ζ (1, 0)))) • x‖ := by
  have h := (movingEndBandChart c a e ha).norm_inv_sqrt_smul_le_norm_I_mul_conj_smul
    (ρ := movingEndsWeight c) (ζ := ζ)
    (by simpa using one_le_movingEndBandChart_scale_mul_sqrt e ha hζ) x
  simpa only [movingEndBandChart_chart] using h

variable {C C' : ℝ × ℝ → E} {S : Option ι → ℝ → E}

/-- **Zeroth-order terms with the same limits on some ends come together there.** Let the
zeroth-order terms `C` and `C'` on a sphere with moving input ends, read along the charts `φ_e` as
`i conj(φ_e') C(φ_e)`, converge to the same limits on every end `e` of a set `A` of ends. Then for
all `ε > 0` and `T` the terms `(√ρ)⁻¹ C` and `(√ρ)⁻¹ C'` on conformal jets are within `ε` of each
other off a compact subset of the sphere, at the points below the height `T` of the ends outside
`A`. -/
theorem exists_isCompact_forall_norm_inv_sqrt_movingEndsWeight_smul_sub_le (ha : ∀ i, a i ≠ 0)
    {A : Set (Option ι)}
    (hC : ∀ e ∈ A, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C (movingEndChart c a e (s, t))) (S e) atTop (Icc 0 1))
    (hC' : ∀ e ∈ A, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C' (movingEndChart c a e (s, t))) (S e) atTop (Icc 0 1))
    {ε : ℝ} (hε : 0 < ε) (T : ℝ) :
    ∃ K, IsCompact K ∧ K ⊆ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} ∧
      ∀ z ∈ {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}, z ∉ K →
        (∀ e ∉ A, movingEndCoord c a e z < T) →
          ‖(√(movingEndsWeight c z))⁻¹ • (C z - C' z)‖ ≤ ε := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_all.2 fun e : Option ι ↦
    eventually_imp_distrib_left.2 fun he : e ∈ A ↦
      (Metric.tendstoUniformlyOn_iff.1 (hC e he) _ (half_pos hε)).and
        (Metric.tendstoUniformlyOn_iff.1 (hC' e he) _ (half_pos hε)))
  refine ⟨equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (max (max N T) 0),
    isCompact_preimage_puncturedSphereTruncation c a _,
    preimage_puncturedSphereTruncation_subset ha _, fun z hz hzK hzA ↦ ?_⟩
  -- Off the truncation the point is far out on some end, which belongs to `A`.
  rw [mem_preimage_puncturedSphereTruncation_iff ha (le_max_right _ _)] at hzK
  obtain ⟨e, he⟩ : ∃ e, max (max N T) 0 < movingEndCoord c a e z := by
    by_contra! h
    exact hzK ⟨hz, h⟩
  obtain ⟨⟨hNe, hTe⟩, h0e⟩ := by simpa only [max_lt_iff] using he
  have heA : e ∈ A := by
    by_contra h
    exact (hzA e h).not_gt hTe
  obtain ⟨ζ, hζ₁, hζ₂, rfl⟩ := exists_mem_Ico_movingEndChart_eq h0e
  rw [← hζ₁] at hNe h0e
  obtain ⟨h, h'⟩ := hN ζ.1 hNe.le e heA
  have h₁ := h ζ.2 (Ico_subset_Icc_self hζ₂)
  have h₂ := h' ζ.2 (Ico_subset_Icc_self hζ₂)
  refine (norm_inv_sqrt_movingEndsWeight_smul_le (fun i _ ↦ ha i) h0e _).trans ?_
  rw [smul_sub, ← dist_eq_norm]
  exact ((dist_triangle_left _ _ _).trans_lt (add_lt_add h₁ h₂)).le.trans_eq (add_halves ε)

/-- **A continuous zeroth-order term that converges on the ends is bounded.** Let `C` be a field on
a sphere with moving input ends, continuous off the centers of the input ends, for instance of
real-linear operators of a complex vector space, such that on every end `e`, with chart `φ_e`,
`i conj(φ_e'(s, t)) C(φ_e(s, t))` converges to `S_e(t)` as `s → ∞`, uniformly over `t ∈ [0, 1]`.
Then the zeroth-order term `(√ρ)⁻¹ C` on conformal jets, for the cylindrical weight `ρ`, is
essentially bounded. -/
theorem memLp_inv_sqrt_movingEndsWeight_smul_of_tendstoUniformlyOn (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hC : ContinuousOn C {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
    (hend : ∀ e, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C (movingEndChart c a e (s, t))) (S e) atTop (Icc 0 1)) :
    MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) := by
  have hw := isWeight_movingEndsWeight c
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (eventually_all.2 fun e ↦ Metric.tendstoUniformlyOn_iff.1 (hend e) 1 one_pos)
  -- The limits are continuous on `[0, 1]`, as uniform limits of continuous paths.
  have hS (e : Option ι) : ContinuousOn (S e) (Icc 0 1) := by
    refine (hend e).continuousOn (Eventually.frequently ?_)
    filter_upwards [eventually_gt_atTop 1] with s hs
    have hd : Continuous fun t : ℝ ↦ fderiv ℝ (movingEndChart c a e) (s, t) (1, 0) :=
      (((contDiff_movingEndChart c a e (n := 1)).continuous_fderiv one_ne_zero).comp
        (by fun_prop : Continuous fun t : ℝ ↦ (s, t))).clm_apply continuous_const
    have hφ : Continuous fun t : ℝ ↦ movingEndChart c a e (s, t) :=
      (contDiff_movingEndChart c a e (n := 0)).continuous.comp (by fun_prop)
    exact (by fun_prop : Continuous fun t : ℝ ↦ I * conj (equivRealProdCLM.symm
      (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))).continuousOn.smul
        (hC.comp hφ.continuousOn fun t _ ↦
          movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout hs)
  choose B hB using fun e ↦ isCompact_Icc.exists_bound_of_continuousOn (hS e)
  have hcont : ContinuousOn (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z)
      {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i} :=
    (hw.continuousOn.sqrt.inv₀ fun z hz ↦ (Real.sqrt_pos.2 (hw.pos z hz)).ne').smul hC
  -- Over a truncation the term is bounded by compactness.
  obtain ⟨B', hB'⟩ := (isCompact_preimage_puncturedSphereTruncation c a
    (max N 0)).exists_bound_of_continuousOn
      (hcont.mono (preimage_puncturedSphereTruncation_subset ha _))
  refine memLp_top_of_bound (hcont.aestronglyMeasurable hw.isOpen.measurableSet)
    (max B' (∑ e, |B e| + 1)) ?_
  filter_upwards [ae_restrict_mem hw.isOpen.measurableSet] with z hz
  by_cases hzK : z ∈ equivRealProdCLM.symm ⁻¹' puncturedSphereTruncation c a (max N 0)
  · exact le_max_of_le_left (hB' z hzK)
  -- Far out on an end it is at most the term read along the chart, which is close to its limit.
  rw [mem_preimage_puncturedSphereTruncation_iff ha (le_max_right _ _)] at hzK
  obtain ⟨e, he⟩ : ∃ e, max N 0 < movingEndCoord c a e z := by
    by_contra! h
    exact hzK ⟨hz, h⟩
  obtain ⟨hNe, h0e⟩ := max_lt_iff.1 he
  obtain ⟨ζ, hζ₁, hζ₂, rfl⟩ := exists_mem_Ico_movingEndChart_eq h0e
  rw [← hζ₁] at hNe h0e
  have h := hN ζ.1 hNe.le e ζ.2 (Ico_subset_Icc_self hζ₂)
  refine le_max_of_le_right ((norm_inv_sqrt_movingEndsWeight_smul_le (fun i _ ↦ ha i) h0e _).trans
    ((norm_le_norm_add_norm_sub (S e ζ.2) _).trans
      (add_le_add ?_ (dist_eq_norm (S e ζ.2) _ ▸ h.le))))
  exact ((hB e _ (Ico_subset_Icc_self hζ₂)).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun e ↦ |B e|) (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ e))

/-- **Replacing a zeroth-order term on one end.** For essentially bounded zeroth-order terms `C₀`
and `C` on a sphere with moving input ends and an end `e`, there is such a term `C'` that has the
limit of `C₀` on the end `e` and the limits of `C` on the other ends: cut `C` off to `C₀` between
the heights `1` and `2` of `e`, beyond which the ends are disjoint. -/
private theorem exists_memLp_and_tendstoUniformlyOn_replace_end (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {C₀ : ℝ × ℝ → E}
    {S₀ : ℝ → E}
    (hC₀ : MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C₀ z) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}))
    (hC : MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}))
    (hend₀ : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C₀ (movingEndChart c a e (s, t))) S₀ atTop (Icc 0 1))
    (hend : ∀ e' ≠ e, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e') (s, t) (1, 0)))) •
        C (movingEndChart c a e' (s, t))) (S e') atTop (Icc 0 1)) :
    ∃ C' : ℝ × ℝ → E,
      MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C' z) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) ∧
      TendstoUniformlyOn (fun s t : ℝ ↦
        (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
          C' (movingEndChart c a e (s, t))) S₀ atTop (Icc 0 1) ∧
      ∀ e' ≠ e, TendstoUniformlyOn (fun s t : ℝ ↦
        (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e') (s, t) (1, 0)))) •
          C' (movingEndChart c a e' (s, t))) (S e') atTop (Icc 0 1) := by
  refine ⟨fun z ↦ (1 - movingEndCutoff c a e 1 2 z) • C z + movingEndCutoff c a e 1 2 z • C₀ z,
    ?_, hend₀.congr ?_, fun e' hee' ↦ (hend e' hee').congr ?_⟩
  · have hm : Measurable (movingEndCutoff c a e 1 2) := by
      rw [funext (movingEndCutoff_apply c a e 1 2)]
      exact Real.smoothTransition.continuous.measurable.comp
        (((measurable_movingEndCoord c a e).sub_const 1).div_const _)
    convert hC.one_sub_smul_add_smul hC₀ hm.aestronglyMeasurable
      (ae_of_all _ (movingEndCutoff_mem_Icc c a e 1 2)) using 2 with z
    module
  · filter_upwards [eventually_ge_atTop 2] with s hs t _
    simp [movingEndCutoff_eq_one one_lt_two
      (hs.trans_eq (movingEndCoord_movingEndChart (fun i _ ↦ ha i) (s, t)).symm)]
  · filter_upwards [eventually_gt_atTop 1] with s hs t _
    simp [movingEndCutoff_eq_zero one_lt_two (movingEndCoord_movingEndChart_le_of_ne
      (fun i _ ↦ ha i) hsep hout hee' le_rfl (ζ := (s, t)) hs)]

end Ends

/-! ### The quadratic model -/

section Model

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝐢L" =>
  LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap
    (AlmostComplexStructure.ofComplexModule F))

/-- The coefficient of the quadratic Hamiltonian of the model on an end, read in its positive end
chart: `-(π / 2) ‖y‖²` on the input ends and `(π / 2) ‖y‖²` on the output end. -/
private def modelCoeff : Option ι → ℝ
  | none => π / 2
  | some _ => -(π / 2)

omit [Fintype ι] in
/-- The constant loops of the model are nondegenerate. -/
private theorem two_mul_modelCoeff_ne (e : Option ι) (k : ℤ) : 2 * modelCoeff e ≠ 2 * π * k := by
  cases e with
  | none =>
    refine ne_mul_intCast_of_mem_Ioo two_pi_pos (m := 0) ?_ k
    simp only [modelCoeff, mem_Ioo, Int.cast_zero, mul_zero, zero_add, mul_one]
    constructor <;> linarith [pi_pos]
  | some i =>
    refine ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1) ?_ k
    simp only [modelCoeff, mem_Ioo]
    push_cast
    constructor <;> linarith [pi_pos]

omit [Fintype ι] in
/-- The constant loop of the model has Conley–Zehnder index `n` on the input ends and `-n` on the
output end, for the complex dimension `n`. -/
private theorem conleyZehnderIndex_propagatorPath_modelCoeff (e : Option ι) :
    (imInnerSymplecticForm F).conleyZehnderIndex
        (propagatorPath (p := fun _ ↦ (((-2 * modelCoeff e : ℝ) : ℂ) * I) •
          ContinuousLinearMap.id ℝ F) continuous_const)
        (imInnerSymplecticForm_propagatorPath_apply continuous_const
          fun _ ↦ im_inner_mul_I_smul_id_add_eq_zero (-2 * modelCoeff e)) =
      -(2 * modelCoeff e / π * Module.finrank ℂ F) := by
  have hπ := pi_pos.ne'
  cases e with
  | none =>
    rw [conleyZehnderIndex_propagatorPath_const_mul_I (k := 0), modelCoeff]
    · push_cast
      field_simp
      ring
    · simp only [modelCoeff, mem_Ioo]
      push_cast
      constructor <;> linarith [pi_pos]
  | some i =>
    rw [conleyZehnderIndex_propagatorPath_const_mul_I (k := -1), modelCoeff]
    · push_cast
      field_simp
      ring
    · simp only [modelCoeff, mem_Ioo]
      push_cast
      constructor <;> linarith [pi_pos]

/-- Beyond the height `2` of every end, the zeroth-order term `C₀` of the quadratic model along the
constant map `0`, read along the chart `φ_e` as `i conj(φ_e') C₀(φ_e)`, is the constant `-2 α_e i`,
for the coefficient `α_e` of the model on the end. -/
private theorem smul_floerLinearizationCoeff_movingEnds (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι) {ζ : ℝ × ℝ}
    (hζ : 2 ≤ ζ.1) :
    (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) ζ (1, 0)))) •
      (imInnerSymplecticForm F).floerLinearizationCoeff (fun _ _ ↦ 𝐢L)
        (fun z x ↦ puncturedSpherePerturbation c a (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2)
          (fun _ y ↦ -π / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x 1)
        (fun z x ↦ puncturedSpherePerturbation c a (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2)
          (fun _ y ↦ -π / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x I)
        (fun _ ↦ 0) (movingEndChart c a e ζ) =
      (((-2 * modelCoeff e : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F := by
  set ω := imInnerSymplecticForm F
  set K : ℂ → ℝ × ℝ → F → ℝ := fun v z x ↦ puncturedSpherePerturbation c a
    (fun _ _ y ↦ -π / 2 * ‖y‖ ^ 2) (fun _ y ↦ -π / 2 * ‖y‖ ^ 2) (equivRealProdCLM.symm z) x v
  have hz := movingEndChart_mem_of_one_lt (fun i _ ↦ ha i) hsep hout (e := e)
    (one_lt_two.trans_le hζ)
  have hK (v : ℂ) : ContDiff ℝ 2 (K v (movingEndChart c a e ζ)) := contDiff_iff_contDiffAt.2 fun x ↦
    (contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq (n := 2) ha (fun _ ↦ -π)
      (-π) v hz x).comp x (contDiffAt_const.prodMk contDiffAt_id)
  -- Beyond the height `2` the perturbation is `α_e ‖y‖² dt` in the chart of the end.
  have hpb (v : ℝ × ℝ) : perturbationPullback (movingEndChart c a e) (K 1) (K I) v ζ =
      fun y ↦ (equivRealProdCLM.symm v).im * modelCoeff e * ‖y‖ ^ 2 := by
    funext y
    cases e with
    | none =>
      rw [movingEndChart_none, perturbationPullback_positiveEndChart_inf_puncturedSpherePerturbation
        (fun _ ↦ rfl) hout hζ, modelCoeff]
      ring
    | some i =>
      rw [movingEndChart_some, perturbationPullback_realChart_puncturedSpherePerturbation_of_two_le
        (fun _ ↦ rfl) (ha i) hsep hout hζ, modelCoeff]
      ring
  have h := ω.floerLinearizationCoeff_perturbationPullback (φ := movingEndChart c a e) (w := ζ)
    (J := fun _ _ ↦ AlmostComplexStructure.ofComplexModule F) (u := fun _ ↦ 0) (Ks := K 1)
    (Kt := K I) ((contDiff_movingEndChart c a e (n := 1)).differentiable one_ne_zero ζ)
    (isComplexLinearMap_fderiv_movingEndChart c a e ζ) (differentiableAt_const _)
    (.of_forall fun y ↦ (hK 1).differentiable two_ne_zero y)
    (.of_forall fun y ↦ (hK I).differentiable two_ne_zero y)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hK 1)).differentiable one_ne_zero _)
    ((ω.contDiff_hamiltonianVectorField (n := 1) (hK I)).differentiable one_ne_zero _)
    ((ω.floerOperator_eq_zero_iff _ _ _ _ _).2
      (isComplexLinearMap_perturbedFDeriv_movingEnds_div_two_mul_norm_sq_of_eventuallyEq_zero ha
        (fun _ ↦ -π) (-π) .rfl))
  have hd : conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) ζ (1, 0))) =
      ((fderiv ℝ (movingEndChart c a e) ζ (1, 0)).1 : ℂ) -
        (fderiv ℝ (movingEndChart c a e) ζ (1, 0)).2 * I := by
    apply Complex.ext <;> simp [equivRealProdCLM_symm_apply]
  ext v
  have hv := congrArg (fun L : F →L[ℝ] F ↦ I • L v) h
  simp only [comp_def] at hv
  rw [floerLinearizationCoeff_mul_norm_sq (hpb _) (hpb _), stdComplexLineReal_eq,
    stdComplexLineImag_eq] at hv
  simp only [← Complex.coe_smul (E := F), sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    LinearMap.coe_toContinuousLinearMap', AlmostComplexStructure.ofComplexModule_apply, smul_smul,
    ← sub_smul, ← neg_smul, equivRealProdCLM_symm_apply_im, one_mul, zero_mul, mul_zero,
    ofReal_zero, sub_zero, ContinuousLinearMap.id_apply] at hv ⊢
  rw [hd, ← hv]
  congr 1
  push_cast
  ring

/-- **The model operator.** The linearized operator of the Hamiltonians `-(π / 2) ‖y‖²` on all ends
along the constant map `0` is an operator `∂s + i ∂t + C₀` on the sphere with moving input ends with
essentially bounded coefficient field, Fredholm of index `0`, whose zeroth-order term is, beyond the
height `2` of every end, that of the constant loop of the model. -/
private theorem exists_model (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) :
    ∃ C₀ : ℝ × ℝ → F →L[ℝ] F,
      (∀ e, TendstoUniformlyOn (fun s t : ℝ ↦
        (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
          C₀ (movingEndChart c a e (s, t)))
        (fun _ ↦ (((-2 * modelCoeff e : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F)
        atTop (Icc 0 1)) ∧
      MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C₀ z) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) ∧
      ((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) fun z ↦
        firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C₀ z)).comp
          (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).IsFredholm ∧
      ((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) fun z ↦
        firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C₀ z)).comp
          (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).index = 0 := by
  have h₁ : -(2 * π) < -π := by linarith [pi_pos]
  have h₂ : -π < 0 := by linarith [pi_pos]
  have hres : ∀ k : ℤ, -π ≠ 2 * π * k := ne_mul_intCast_of_mem_Ioo two_pi_pos (m := -1)
    ⟨by simpa using h₁, by simpa using h₂⟩
  have hF := isFredholm_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq (F := F) ha
    hsep hout (b := fun _ ↦ -π) (bout := -π) (fun _ ↦ hres) hres
  have hind := index_floerConformalSobolevOperator_movingEnds_div_two_mul_norm_sq (F := F) ha
    hsep hout (b := fun _ ↦ -π) (bout := -π) (fun _ ↦ h₁) (fun _ ↦ h₂) h₁ h₂
  rw [floerConformalSobolevOperator_def, funext (floerConformalJetCoeff_def _ _ _ _ _ _)]
    at hF hind
  have hend (e : Option ι) := (TendstoUniformlyOn.const_left (ι := ℝ) (p := atTop)
    (f := fun _ : ℝ ↦ (((-2 * modelCoeff e : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F)).congr <| by
      filter_upwards [eventually_ge_atTop (2 : ℝ)] with s hs t (_ : t ∈ Icc (0 : ℝ) 1) using
        (smul_floerLinearizationCoeff_movingEnds ha hsep hout e (ζ := (s, t)) hs).symm
  have hK (v : ℂ) {z : ℝ × ℝ} (hz : ∀ i, equivRealProdCLM.symm z ≠ c i) :=
    contDiffAt_uncurry_puncturedSpherePerturbation_div_two_mul_norm_sq (F := F) (n := 2) ha
      (fun _ ↦ -π) (-π) v hz 0
  exact ⟨_, hend, memLp_inv_sqrt_movingEndsWeight_smul_of_tendstoUniformlyOn ha hsep hout
    (continuousOn_floerLinearizationCoeff _ (fun _ _ ↦ contDiffAt_const) (fun z hz ↦ hK 1 hz)
      (fun z hz ↦ hK I hz) fun _ _ ↦ contDiffAt_const) hend, hF, hind⟩

end Model

/-! ### The index formula -/

section Index

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

attribute [local instance] InnerProductSpace.complexToReal

local notation "𝐢L" =>
  LinearMap.toContinuousLinearMap (AlmostComplexStructure.toLinearMap
    (AlmostComplexStructure.ofComplexModule F))

omit [Fintype ι] in
/-- The derivative of the chart of an end along `∂s`, divided by the conformal scale of its band
chart, depends only on the angle. -/
private theorem exists_inv_scale_smul_fderiv_movingEndBandChart_chart_eq [Finite ι]
    (e : Option ι) (ha : ∀ i, e = some i → a i ≠ 0) :
    ∃ θ : ℝ → ℝ × ℝ, ∀ ζ : ℝ × ℝ, ((movingEndBandChart c a e ha).scale ζ)⁻¹ •
      fderiv ℝ (movingEndBandChart c a e ha).chart ζ (1, 0) = θ ζ.2 := by
  cases e with
  | none =>
    refine ⟨fun t ↦ endUnitTangent inf (0, t), fun ζ ↦ ?_⟩
    dsimp only
    rw [endUnitTangent_eq_of_snd_eq inf (ζ := (0, ζ.2)) (ζ' := ζ) rfl, endUnitTangent_def,
      movingEndBandChart_chart, movingEndChart_none, movingEndBandChart_scale,
      movingEndChart_none, movingEndCenter_none, positiveEndChartScale_apply, endCenter_inf,
      smul_apply]
  | some i =>
    exact ⟨fun t ↦ movingEndsInputUnitTangent (a i) (0, t), fun ζ ↦ by
      rw [inv_scale_smul_fderiv_movingEndBandChart_chart ha ζ]
      exact movingEndsInputUnitTangent_eq_of_snd_eq (a i) rfl⟩

variable {C : ℝ × ℝ → F →L[ℝ] F} {S : Option ι → ℝ → F →L[ℝ] F} {B : Option ι → F →L[ℝ] F}

/-- **Changing the loop on one end.** Let `C'` be a zeroth-order term with the limits of `C` on the
ends other than `e`, and with the constant loop of the model on the end `e`. If the operator of `C'`
is Fredholm, then so is that of `C`, and its index is larger by the difference of the
Conley–Zehnder indices of the two loops on `e`. -/
private theorem isFredholm_and_index_eq_of_change_end (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π)) (e : Option ι)
    {C' : ℝ × ℝ → F →L[ℝ] F} {S' : Option ι → ℝ → F →L[ℝ] F} {S : ℝ → F →L[ℝ] F} {B : F →L[ℝ] F}
    (hC' : MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C' z) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}))
    (hC : MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}))
    (hSc : Continuous S) (hSp : Periodic S 1)
    (hSω : ∀ t v w, (⟪S t v, w⟫_ℂ).im + (⟪v, S t w⟫_ℂ).im = 0)
    (hnd : ¬ Module.End.HasEigenvalue ((dysonSeriesLeft S 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hne' : ∀ e' ≠ e, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e') (s, t) (1, 0)))) •
        C' (movingEndChart c a e' (s, t))) (S' e') atTop (Icc 0 1))
    (hne : ∀ e' ≠ e, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e') (s, t) (1, 0)))) •
        C (movingEndChart c a e' (s, t))) (S' e') atTop (Icc 0 1))
    (hend' : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C' (movingEndChart c a e (s, t)))
      (fun _ ↦ (((-2 * modelCoeff e : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F) atTop (Icc 0 1))
    (hend : TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C (movingEndChart c a e (s, t))) S atTop (Icc 0 1))
    (Ψ : Path 1 B)
    (hΨ : ∀ t u v, imInnerSymplecticForm F (Ψ t u) (Ψ t v) = imInnerSymplecticForm F u v)
    (hΨf : ∀ t : unitInterval, Ψ t = dysonSeriesLeft S t)
    (hF : ((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
      fun z ↦ firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C' z)).comp
        (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).IsFredholm) :
    ((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
      fun z ↦ firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C z)).comp
        (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).IsFredholm ∧
    (((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
      fun z ↦ firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C z)).comp
        (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
          (movingEndsWeight c)).subtypeL).index : ℝ) =
      ((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
        fun z ↦ firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C' z)).comp
          (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).index +
      ((imInnerSymplecticForm F).conleyZehnderIndex Ψ hΨ +
        2 * modelCoeff e / π * Module.finrank ℂ F) := by
  obtain ⟨θ, hθ⟩ := exists_inv_scale_smul_fderiv_movingEndBandChart_chart_eq (c := c) e
    fun i _ ↦ ha i
  obtain ⟨τ, hτ⟩ := exists_forall_norm_transferCoeff_movingEndFarCutoff_le (V := F) ha hsep hout e
  simp only [← movingEndBandChart_chart e fun i _ ↦ ha i] at hend hend'
  have hlim (ε : ℝ) (hε : 0 < ε) (T : ℝ) :=
    exists_isCompact_forall_norm_inv_sqrt_movingEndsWeight_smul_sub_le ha (A := {e}ᶜ) hne' hne hε T
  obtain ⟨hF', hind⟩ := ConformalBandChart.isFredholm_and_index_eq_add_conleyZehnderIndex_sub
    (movingEndBandChart c a e fun i _ ↦ ha i)
    (isWeight_movingEndsWeight c) (measurable_movingEndsWeight c)
    (by rw [movingEndBandChart_chart]; exact contDiff_movingEndChart c a e)
    (fun K hKU hK ↦ exists_forall_le_fst_movingEndBandChart_chart_notMem e _ hKU hK)
    (coe_movingEndFarTransfer ha hsep hout e)
    (memLp_transferCoeff_movingEndFarCutoff ha hsep hout e)
    hτ (fun _ hζ ↦ transferCoeff_movingEndFarCutoff_of_four_le _ _ hζ)
    (fun ζ hζ ↦ by
      rw [movingEndBandChart_chart]
      exact one_le_movingEndBandChart_scale_mul_sqrt e _ (by linarith))
    hθ hC' hC
    (fun ε hε T ↦ (hlim ε hε T).imp fun K ⟨hK, hKU, h⟩ ↦ ⟨hK, hKU, by
      filter_upwards [ae_restrict_mem (isWeight_movingEndsWeight c).isOpen.measurableSet]
        with z hz hzK hzT
      refine h z hz hzK fun e' he' ↦ ?_
      rwa [show e' = e by simpa using he', ← fst_movingEndBandChart_bandCoord e fun i _ ↦ ha i]⟩)
    continuous_const hSc (fun _ ↦ rfl) hSp (fun _ ↦ im_inner_mul_I_smul_id_add_eq_zero _) hSω
    (not_hasEigenvalue_dysonSeriesLeft_const_mul_I (two_mul_modelCoeff_ne e)) hnd hend' hend
    (propagatorPath continuous_const) Ψ
    (imInnerSymplecticForm_propagatorPath_apply continuous_const
      fun _ ↦ im_inner_mul_I_smul_id_add_eq_zero _) hΨ (propagatorPath_apply _) hΨf hF
  refine ⟨hF', ?_⟩
  rw [hind, conleyZehnderIndex_propagatorPath_modelCoeff]
  ring

/-- **The operators of prescribed loops on some ends.** If the zeroth-order term `C` converges to
the loop `S_e` on the ends `e` of a finite set `s`, and to the constant loop of the model on the
other ends, then its operator is Fredholm, of index the sum over `s` of the differences of the
Conley–Zehnder indices of the two loops: change the loops of the model one end at a time. -/
private theorem isFredholm_and_index_eq_sum_of_finset [DecidableEq (Option ι)] (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hSc : ∀ e, Continuous (S e)) (hSp : ∀ e, Periodic (S e) 1)
    (hSω : ∀ e t v w, (⟪S e t v, w⟫_ℂ).im + (⟪v, S e t w⟫_ℂ).im = 0)
    (hnd : ∀ e, ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (S e) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (Ψ : ∀ e, Path 1 (B e))
    (hΨ : ∀ e t u v, imInnerSymplecticForm F (Ψ e t u) (Ψ e t v) = imInnerSymplecticForm F u v)
    (hΨf : ∀ e (t : unitInterval), Ψ e t = dysonSeriesLeft (S e) t) (s : Finset (Option ι)) :
    ∀ C : ℝ × ℝ → F →L[ℝ] F,
      MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z) ∞
        (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) →
      (∀ e, TendstoUniformlyOn (fun s t : ℝ ↦
        (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
          C (movingEndChart c a e (s, t)))
        (s.piecewise S (fun e _ ↦
          (((-2 * modelCoeff e : ℝ) : ℂ) * I) • ContinuousLinearMap.id ℝ F) e)
        atTop (Icc 0 1)) →
      ((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
        fun z ↦ firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C z)).comp
          (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).IsFredholm ∧
      (((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
        fun z ↦ firstOrderJetCoeff 𝐢L ((√(movingEndsWeight c z))⁻¹ • C z)).comp
          (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).index : ℝ) =
        ∑ e ∈ s, ((imInnerSymplecticForm F).conleyZehnderIndex (Ψ e) (hΨ e) +
          2 * modelCoeff e / π * Module.finrank ℂ F) := by
  obtain ⟨C₀, hend₀, hC₀, hF₀, hind₀⟩ := exists_model (F := F) ha hsep hout
  have hw := isWeight_movingEndsWeight c
  induction s using Finset.induction_on with
  | empty =>
    -- The terms `C₀` and `C` have the same limits on all ends.
    intro C hC hend
    simp only [Finset.piecewise_empty] at hend
    have hi := memLp_top_const
      (μ := volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}) (𝐢L : F →L[ℝ] F)
    obtain ⟨hF, hind⟩ := ConformalSobolev.isFredholm_and_index_eq_of_tendsto_zero hw
      (memLp_top_firstOrderJetCoeff hi hC₀) (memLp_top_firstOrderJetCoeff hi hC)
      (ae_of_all _ fun z b c ↦ by simp [firstOrderJetCoeff_apply])
      (fun ε hε ↦ (exists_isCompact_forall_norm_inv_sqrt_movingEndsWeight_smul_sub_le ha
        (A := univ) (fun e _ ↦ hend₀ e) (fun e _ ↦ hend e) hε 0).imp fun K ⟨hK, hKU, h⟩ ↦
          ⟨hK, hKU, by
            filter_upwards [ae_restrict_mem hw.isOpen.measurableSet] with z hz hzK
            exact (norm_firstOrderJetCoeff_sub_firstOrderJetCoeff_le _ _ _).trans
              (by simpa only [← smul_sub] using h z hz hzK fun e he ↦ absurd (mem_univ e) he)⟩) hF₀
    exact ⟨hF, by rw [hind, hind₀]; simp⟩
  | insert e s he ih =>
    -- Replace `C` by the term `C₀` of the model beyond the height `2` of the end `e`.
    intro C hC hend
    have hends (e' : Option ι) (hee' : e' ≠ e) := by
      simpa only [Finset.piecewise_insert_of_ne _ _ _ hee'] using hend e'
    obtain ⟨C', hC', hself, hother⟩ := exists_memLp_and_tendstoUniformlyOn_replace_end ha hsep hout
      e hC₀ hC (hend₀ e) hends
    obtain ⟨hF', hind'⟩ := ih C' hC' fun e' ↦ by
      rcases eq_or_ne e' e with rfl | hee'
      · rwa [Finset.piecewise_eq_of_notMem _ _ _ he]
      · exact hother e' hee'
    obtain ⟨hF, hind⟩ := isFredholm_and_index_eq_of_change_end ha hsep hout e hC' hC (hSc e)
      (hSp e) (hSω e) (hnd e) hother hends hself
      (by simpa only [Finset.piecewise_insert_self] using hend e) (Ψ e) (hΨ e) (hΨf e) hF'
    exact ⟨hF, by rw [hind, hind', Finset.sum_insert he, add_comm]⟩

/-- **The index of a Cauchy–Riemann operator on a sphere with moving input ends.** Let `F` be a
finite-dimensional complex inner product space of complex dimension `n`. Let the input ends have
nonzero scales `a i`, with pairwise disjoint discs `‖w - c i‖ < ‖a i‖ / 2` inside the disc
`‖w‖ ≤ 2 exp (2π)`, and let `D = ∂s + i ∂t + C(z)` be a first-order operator on the plane minus the
centers `U = ℂ ∖ {c i}` whose zeroth-order term `(√ρ)⁻¹ C` on conformal jets, for the cylindrical
weight `ρ`, is essentially bounded. For every end `e`, an input end or the output end, let `S_e` be
a one-periodic continuous loop of infinitesimally symplectic maps for `Im ⟪·, ·⟫` whose return map
`Ψ_e(1)` has no eigenvalue `1`, and suppose that `i conj(φ_e'(s, t)) C(φ_e(s, t))` converges to
`S_e(t)` as `s → ∞`, uniformly over `t ∈ [0, 1]`, for the chart `φ_e` of the end. Then the
realization `W^{1,2}_0(U, F) → L²(U, F)` of `D` is Fredholm, of index

`∑ e, CZ(Ψ_e) - (|ι| - 1) n`,

for the propagators `Ψ_e` on `[0, 1]` of `ζ' = S_e(t) ζ`. -/
theorem isFredholm_jetOperator_movingEnds_and_index_eq_sum_conleyZehnderIndex
    (ha : ∀ i, a i ≠ 0)
    (hsep : Pairwise fun i j ↦ ‖a i‖ / 2 + ‖a j‖ / 2 ≤ ‖c i - c j‖)
    (hout : ∀ i, ‖c i‖ + ‖a i‖ / 2 ≤ 2 * Real.exp (2 * π))
    (hC : MemLp (fun z ↦ (√(movingEndsWeight c z))⁻¹ • C z) ∞
      (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}))
    (hSc : ∀ e, Continuous (S e)) (hSp : ∀ e, Periodic (S e) 1)
    (hSω : ∀ e t v w, (⟪S e t v, w⟫_ℂ).im + (⟪v, S e t w⟫_ℂ).im = 0)
    (hnd : ∀ e, ¬ Module.End.HasEigenvalue
      ((dysonSeriesLeft (S e) 1 : F →L[ℝ] F) : F →ₗ[ℝ] F) 1)
    (hend : ∀ e, TendstoUniformlyOn (fun s t : ℝ ↦
      (I * conj (equivRealProdCLM.symm (fderiv ℝ (movingEndChart c a e) (s, t) (1, 0)))) •
        C (movingEndChart c a e (s, t))) (S e) atTop (Icc 0 1))
    (Ψ : ∀ e, Path 1 (B e))
    (hΨ : ∀ e t u v, imInnerSymplecticForm F (Ψ e t u) (Ψ e t v) = imInnerSymplecticForm F u v)
    (hΨf : ∀ e (t : unitInterval), Ψ e t = dysonSeriesLeft (S e) t) :
    ((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
      fun z ↦ firstOrderJetCoeff
        (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
        ((√(movingEndsWeight c z))⁻¹ • C z)).comp
          (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).IsFredholm ∧
    (((jetOperator 2 (volume.restrict {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i})
      fun z ↦ firstOrderJetCoeff
        (AlmostComplexStructure.ofComplexModule F).toLinearMap.toContinuousLinearMap
        ((√(movingEndsWeight c z))⁻¹ • C z)).comp
          (ConformalSobolev.H1 F {z : ℝ × ℝ | ∀ i, equivRealProdCLM.symm z ≠ c i}
            (movingEndsWeight c)).subtypeL).index : ℝ) =
      ∑ e, (imInnerSymplecticForm F).conleyZehnderIndex (Ψ e) (hΨ e) -
        ((Fintype.card ι : ℝ) - 1) * Module.finrank ℂ F := by
  classical
  obtain ⟨hF, hind⟩ := isFredholm_and_index_eq_sum_of_finset ha hsep hout hSc hSp hSω hnd Ψ hΨ hΨf
    Finset.univ C hC (by simpa only [Finset.piecewise_univ] using hend)
  refine ⟨hF, ?_⟩
  -- The loop of the model has index `n` on each of the `|ι|` input ends and `-n` on the output end.
  have hsum : ∑ e : Option ι, 2 * modelCoeff e / π * (Module.finrank ℂ F : ℝ) =
      -(((Fintype.card ι : ℝ) - 1) * Module.finrank ℂ F) := by
    have h₁ : 2 * (π / 2) / π = 1 := by field_simp
    have h₂ : 2 * -(π / 2) / π = -1 := by field_simp
    simp only [Fintype.sum_option, modelCoeff, h₁, h₂, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul]
    ring
  rw [hind, Finset.sum_add_distrib, hsum, ← sub_eq_add_neg]

end Index

end TauCeti.Floer

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.PDE.YangMills.Harmonic.Connection
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.InnerProductSpace.Harmonic.Coclosed
import TauCeti.Analysis.InnerProductSpace.Harmonic.LiouvilleLp
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Harmonic Yang–Mills connections with commutative structure group

For a structure group with abelian Lie algebra the curvature of a potential `A` is `F = dA`, and the
Yang–Mills equation is the linear equation `∑_l ∂_l F_{lk} = 0`. So the curvature of a harmonic
potential on `Ω` is a closed and coclosed two-form: it is weakly harmonic, hence by Weyl's lemma
almost everywhere equal to a smooth harmonic two-form.

On the whole space there are no nonzero harmonic two-forms in `Lᵖ`, `1 ≤ p < ∞`. In particular a
harmonic potential of finite energy is flat. Without the energy condition this fails: the potential
`½ (x₀ dx₁ - x₁ dx₀) X` is harmonic with the constant curvature `X dx₀ ∧ dx₁`
(`TauCeti.HarmonicAbelianExample.isHarmonicYangMills_magneticPotential`).

If the structure group itself is commutative, then the curvature is gauge invariant, so the
curvatures of the local potentials of a rough connection fit together to one two-form, and the same
results hold for rough connections, on bundles that are not assumed trivial.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `IsHarmonicYangMills.weaklyHarmonicOn_curvature`: the curvature is weakly harmonic.
* `IsHarmonicYangMills.ae_curvature_eq_zero_of_memLp`,
  `IsHarmonicYangMills.ae_curvature_eq_zero_of_energy_lt_top`: harmonic potentials on the whole
  space with curvature in `Lᵖ`, in particular those of finite energy, are flat.
* `ConnectionOn.exists_forall_hasCurvatureOn`: the global curvature of a rough connection with
  commutative structure group.
* `ConnectionOn.IsHarmonicYangMills.ae_curvatureNorm_eq_zero_of_memLp`: harmonic rough connections
  on the whole space with `|F| ∈ Lᵖ` are flat.

## References

* S.-J. Oh and D. Tataru, *The Yang–Mills heat flow and the caloric gauge*, Astérisque 436
  (2022), arXiv:1709.08599, Section 1.
-/

public section

open MeasureTheory Module Set TopologicalSpace ClosedSubgroup
open scoped Distributions ENNReal InnerProductSpace

namespace TauCeti.CompactMatrixStructureGroup

universe w

variable {n E : Type*} [Fintype n] [DecidableEq n] {S : CompactMatrixStructureGroup n}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
  [BorelSpace E] {μ : Measure E} {p : ℝ≥0∞}

/-! ### Potentials -/

section Potential

variable [IsLieAbelian S.NormedLieAlgebra] {Ω : Opens E} {A : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

namespace IsHarmonicYangMills

/-- **The abelian Yang–Mills equation** `∑_l ∂_l (dA)_{lk} = 0`, tested with real-valued
functions. -/
private theorem sum_integral_fderiv_smul_eq_zero (h : S.IsHarmonicYangMills Ω A μ)
    {D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hD : HasWeakFDerivOn μ Ω A D)
    (hF : S.HasCurvatureOn Ω A (fun x => D x - (D x).flip) μ) {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ E) (k : ι) (η : 𝓓(Ω, ℝ)) :
    ∑ l, ∫ x, fderiv ℝ (η : E → ℝ) x (e l) • (D x (e l) (e k) - D x (e k) (e l)) ∂μ = 0 := by
  classical
  have hDl (v w : E) : LocallyIntegrableOn (fun x => D x v w) Ω μ :=
    ((hD.clm_comp (ContinuousLinearMap.apply ℝ S.NormedLieAlgebra w)).hasWeakLineDerivOn
      v).locallyIntegrableOn_deriv
  have hint (l : ι) := integrable_fderiv_smul_of_locallyIntegrableOn
    ((hDl (e l) (e k)).sub (hDl (e k) (e l))) η (e l)
  simp only [Pi.sub_apply] at hint
  refine ext_inner_left ℝ fun X => ?_
  -- Test the equation with the one-form `η ⟪e k, ·⟫ X`.
  let L : ℝ →L[ℝ] E →L[ℝ] S.NormedLieAlgebra :=
    ContinuousLinearMap.toSpanSingleton ℝ ((innerSL ℝ (e k)).smulRight X)
  let φ : 𝓓(Ω, E →L[ℝ] S.NormedLieAlgebra) := TestFunction.postcompCLM (𝕜 := ℝ) L η
  have hφ (x v : E) (j : ι) : fderiv ℝ (φ : E → E →L[ℝ] S.NormedLieAlgebra) x v (e j) =
      if k = j then fderiv ℝ (η : E → ℝ) x v • X else 0 := by
    rw [TestFunction.fderiv_postcompCLM_apply le_top]
    simp [L, e.inner_eq_ite]
  have h0 := h.setIntegral_eq_zero hF φ
  rw [
    setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_testFunction_eq_integral] at h0
  rw [inner_zero_right, inner_sum, ← h0]
  simp only [← integral_inner (hint _)]
  rw [← integral_finsetSum _ fun l _ => (hint l).const_inner X]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.bilinearHilbertSchmidtInner_eq_sum e e,
    covariantDerivOfFDeriv_apply, trivial_lie_zero, add_zero, hφ, apply_ite, inner_zero_right,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, _root_.sub_apply,
    ContinuousLinearMap.flip_apply, real_inner_smul_right, real_inner_comm X]

/-- **The curvature of an abelian harmonic connection is weakly harmonic**: if the Lie algebra of
the structure group is abelian, then the curvature of a harmonic potential on `Ω` is a weakly
harmonic two-form on `Ω`. -/
theorem weaklyHarmonicOn_curvature (h : S.IsHarmonicYangMills Ω A μ)
    (hF : S.HasCurvatureOn Ω A F μ) : WeaklyHarmonicOn μ Ω F := by
  obtain ⟨D, hD, hFD⟩ := hasCurvatureOn_iff.1 hF
  have hFD' : F =ᵐ[μ.restrict Ω] fun x => D x - (D x).flip := hFD.mono fun x hx => by
    rw [hx]
    ext1 v; ext1 w
    rw [curvatureOfFDeriv_apply, trivial_lie_zero]
    simp
  exact (hD.weaklyHarmonicOn_sub_flip (stdOrthonormalBasis ℝ E)
    (h.sum_integral_fderiv_smul_eq_zero hD (hF.congr_ae_curvature hFD') _)).congr_ae hFD'.symm

variable [μ.IsAddHaarMeasure]

/-- **Abelian harmonic connections with curvature in `Lᵖ` are flat**: if the Lie algebra of the
structure group is abelian, then a harmonic potential on the whole space whose curvature `F` lies in
`Lᵖ`, `1 ≤ p < ∞`, has `F = 0`. -/
theorem ae_curvature_eq_zero_of_memLp (h : S.IsHarmonicYangMills ⊤ A μ)
    (hF : S.HasCurvatureOn ⊤ A F μ) (hp₁ : 1 ≤ p) (hp : p ≠ ∞) (hFp : MemLp F p μ) :
    F =ᵐ[μ] 0 := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact .of_forall fun x => Subsingleton.elim _ _
  exact (h.weaklyHarmonicOn_curvature hF).ae_eq_zero_of_memLp hp₁ hp hFp

/-- **Abelian harmonic connections of finite energy are flat**: if the Lie algebra of the structure
group is abelian, then a harmonic potential of finite energy on the whole space has curvature `0`.
In other words, there are no nonzero harmonic two-forms in `L²`. -/
theorem ae_curvature_eq_zero_of_energy_lt_top (h : S.IsHarmonicYangMills ⊤ A μ)
    (hE : S.energy ⊤ A μ < ∞) (hF : S.HasCurvatureOn ⊤ A F μ) : F =ᵐ[μ] 0 := by
  have hF2 := hF.energy_lt_top_iff.1 hE
  rw [Measure.restrict_coe_opens_top] at hF2
  exact h.ae_curvature_eq_zero_of_memLp hF one_le_two ENNReal.ofNat_ne_top hF2

end IsHarmonicYangMills

end Potential

/-! ### Rough connections -/

namespace ConnectionOn

variable [μ.IsAddHaarMeasure] [IsMulCommutative S.group] {X : Opens E}

/-- **The global curvature of an abelian rough connection.** If the structure group is commutative,
then the curvatures of the local potentials agree on the overlaps of the cover, in dimension
`d ≥ 3`, so a single two-form `F` is the curvature of every local potential. -/
theorem exists_forall_hasCurvatureOn {P : RoughBundle.{w} S.group X μ} (D : S.ConnectionOn P)
    (hd : 3 ≤ finrank ℝ E) : ∃ F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra,
      ∀ i, S.HasCurvatureOn (P.cover i) (D.potential i) F μ := by
  choose F hF using fun i => (D.isRoughPotential i).exists_hasCurvatureOn
  obtain ⟨F', hF'⟩ := exists_forall_ae_mem_eq (μ := μ) P.cover F fun i j => by
    have h := (D.isGaugeTransformOn i j).curvature_ae_eq_of_isMulCommutative
      (P.memWkpLoc_transition i j) hd ((D.isRoughPotential j).mono inf_le_right)
      ((hF j).mono inf_le_right) ((hF i).mono inf_le_left)
    exact (ae_imp_of_ae_restrict h).mono fun x hx hi hj => hx ⟨hi, hj⟩
  exact ⟨F', fun i => (hF i).congr_ae_curvature
    (((ae_restrict_iff' (P.cover i).isOpen.measurableSet).2 (hF' i)).mono fun _ hx => hx.symm)⟩

/-- **Abelian harmonic rough connections with curvature in `Lᵖ` are flat**: for a commutative
structure group, a harmonic rough connection on the whole space with `|F| ∈ Lᵖ`, `1 ≤ p < ∞`, has
`F = 0`, in dimension `d ≥ 3`. For `p = 2` the hypothesis is that the energy `∫ |F|²` is finite. -/
theorem IsHarmonicYangMills.ae_curvatureNorm_eq_zero_of_memLp
    {P : RoughBundle.{w} S.group (⊤ : Opens E) μ} {D : S.ConnectionOn P}
    (h : D.IsHarmonicYangMills) (hd : 3 ≤ finrank ℝ E) (hp₁ : 1 ≤ p) (hp : p ≠ ∞)
    (hFp : MemLp (D.curvatureNorm hd) p μ) : D.curvatureNorm hd =ᵐ[μ] 0 := by
  have : Nontrivial E := nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨F, hF⟩ := D.exists_forall_hasCurvatureOn hd
  have hnorm : ∀ᵐ x ∂μ, D.curvatureNorm hd x = √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) := by
    suffices hcover : ∀ᵐ x ∂μ, x ∈ ⨆ i, P.cover i →
        D.curvatureNorm hd x = √(2⁻¹ * (F x).bilinearHilbertSchmidtEnergy) by
      simpa [P.iSup_cover] using hcover
    exact ae_mem_iSup_iff.2 fun i => D.ae_curvatureNorm_eq hd (hF i)
  have hharm : WeaklyHarmonicOn μ ⊤ F := by
    rw [← P.iSup_cover]
    exact (weaklyHarmonicOn_iSup_iff _).2 fun i =>
      (isHarmonicYangMills_iff.1 h i).weaklyHarmonicOn_curvature (hF i)
  have hFp' : MemLp F p μ := by
    have hm := hharm.locallyIntegrableOn.aestronglyMeasurable
    rw [Measure.restrict_coe_opens_top] at hm
    refine hFp.of_le_mul (c := √2) hm (hnorm.mono fun x hx => ?_)
    rw [hx, Real.norm_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_mul zero_le_two,
      mul_inv_cancel_left₀ two_ne_zero]
    exact Real.le_sqrt_of_sq_le (F x).sq_norm_le_bilinearHilbertSchmidtEnergy
  filter_upwards [hnorm, hharm.ae_eq_zero_of_memLp hp₁ hp hFp'] with x hx hx0
  simp [hx, hx0]

end ConnectionOn

end TauCeti.CompactMatrixStructureGroup

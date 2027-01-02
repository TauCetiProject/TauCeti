/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.Harmonic.Weyl
public import TauCeti.Analysis.PDE.YangMills.Harmonic.Connection
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.OneForm
import TauCeti.Analysis.InnerProductSpace.Harmonic.Coclosed
import TauCeti.Analysis.InnerProductSpace.Harmonic.LiouvilleLp
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.MeasureTheory.Measure.Restrict

/-!
# Harmonic Yang–Mills connections with commutative structure group

For a structure group with abelian Lie algebra the curvature of a potential `A` is `F = dA`, and the
Yang–Mills equation is the linear equation `∑_l ∂_l F_{lk} = 0`. So the curvature of a harmonic
potential on `Ω` is a closed and coclosed two-form: it is weakly harmonic. If the measure is an
additive Haar measure, then by Weyl's lemma it is almost everywhere equal to a smooth harmonic
two-form.

On the whole space, with an additive Haar measure, a weakly harmonic two-form in `Lᵖ`,
`1 ≤ p < ∞`, vanishes almost everywhere. In particular a harmonic potential of finite energy is
flat: its curvature vanishes almost everywhere. Without the energy condition this fails: the
potential `½ (x₀ dx₁ - x₁ dx₀) X` is harmonic with the constant curvature `X dx₀ ∧ dx₁`
(`TauCeti.HarmonicAbelianExample.isHarmonicYangMills_magneticPotential`).

If the structure group itself is commutative, then the curvature is gauge invariant, so the
curvatures of the local potentials of a rough connection agree almost everywhere on the overlaps and
fit together to one two-form in dimension `d ≥ 3`
(`TauCeti.CompactMatrixStructureGroup.ConnectionOn.exists_forall_hasCurvatureOn`). So in
dimension `d ≥ 3` the flatness result for curvature in `Lᵖ` holds for rough connections, on bundles
that are not assumed trivial.

## Main results

In the namespace `TauCeti.CompactMatrixStructureGroup`:

* `IsHarmonicYangMills.weaklyHarmonicOn_curvature`: the curvature is weakly harmonic.
* `IsHarmonicYangMills.ae_curvature_eq_zero_of_memLp`,
  `IsHarmonicYangMills.ae_curvature_eq_zero_of_energy_lt_top`: harmonic potentials on the whole
  space with curvature in `Lᵖ`, in particular those of finite energy, have `F = 0` almost
  everywhere.
* `ConnectionOn.IsHarmonicYangMills.ae_curvatureNorm_eq_zero_of_memLp`: for a commutative structure
  group, harmonic rough connections on the whole space with `|F| ∈ Lᵖ` have `|F| = 0` almost
  everywhere, in dimension `d ≥ 3`.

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
  {μ : Measure E} {p : ℝ≥0∞}

/-! ### Potentials -/

section Potential

variable [IsLieAbelian S.NormedLieAlgebra] {Ω : Opens E} {A : E → E →L[ℝ] S.NormedLieAlgebra}
  {F : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra}

namespace IsHarmonicYangMills

section Local

variable [OpensMeasurableSpace E]

/-- **The abelian Yang–Mills equation** `∑_l ∂_l (dA)_{lk} = 0`, tested with real-valued
functions. -/
private theorem sum_integral_fderiv_smul_eq_zero (h : S.IsHarmonicYangMills Ω A μ)
    {D : E → E →L[ℝ] E →L[ℝ] S.NormedLieAlgebra} (hD : HasWeakFDerivOn μ Ω A D) {ι : Type*}
    [Fintype ι] (e : OrthonormalBasis ι ℝ E) (k : ι) (η : 𝓓(Ω, ℝ)) :
    ∑ l, ∫ x, fderiv ℝ (η : E → ℝ) x (e l) • (D x (e l) (e k) - D x (e k) (e l)) ∂μ = 0 := by
  classical
  have hint (l : ι) := integrable_fderiv_smul_of_locallyIntegrableOn
    ((hD.locallyIntegrableOn_deriv_apply_apply (e l) (e k)).sub
      (hD.locallyIntegrableOn_deriv_apply_apply (e k) (e l))) η (e l)
  simp only [Pi.sub_apply] at hint
  refine ext_inner_left ℝ fun X => ?_
  -- Test the equation with the one-form `η ⟪e k, ·⟫ X`.
  obtain ⟨φ, -, hφ⟩ := TestFunction.exists_apply_orthonormalBasis_eq_ite le_top e k
    (TestFunction.postcompCLM (𝕜 := ℝ) (ContinuousLinearMap.toSpanSingleton ℝ X) η)
  simp only [TestFunction.fderiv_postcompCLM_apply le_top,
    ContinuousLinearMap.toSpanSingleton_apply] at hφ
  have h0 := h.setIntegral_eq_zero hD.hasCurvatureOn φ
  rw [
    setIntegral_bilinearHilbertSchmidtInner_covariantDerivOfFDeriv_testFunction_eq_integral] at h0
  rw [inner_zero_right, inner_sum, ← h0]
  simp only [← integral_inner (hint _)]
  rw [← integral_finsetSum _ fun l _ => (hint l).const_inner X]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp only [ContinuousLinearMap.bilinearHilbertSchmidtInner_eq_sum e e,
    covariantDerivOfFDeriv_apply, trivial_lie_zero, add_zero, hφ, apply_ite, inner_zero_right,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, curvatureOfFDeriv_apply,
    real_inner_smul_right, real_inner_comm X]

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
    (h.sum_integral_fderiv_smul_eq_zero hD _)).congr_ae hFD'.symm

end Local

variable [BorelSpace E] [μ.IsAddHaarMeasure]

/-- **Abelian harmonic connections with curvature in `Lᵖ` are flat**: if the Lie algebra of the
structure group is abelian, then a harmonic potential on the whole space whose curvature `F` lies in
`Lᵖ`, `1 ≤ p < ∞`, has `F = 0` almost everywhere. -/
theorem ae_curvature_eq_zero_of_memLp (h : S.IsHarmonicYangMills ⊤ A μ)
    (hF : S.HasCurvatureOn ⊤ A F μ) (hp₁ : 1 ≤ p) (hp : p ≠ ∞) (hFp : MemLp F p μ) :
    F =ᵐ[μ] 0 := by
  rcases subsingleton_or_nontrivial E with _ | _
  · exact .of_forall fun x => Subsingleton.elim _ _
  exact (h.weaklyHarmonicOn_curvature hF).ae_eq_zero_of_memLp hp₁ hp hFp

/-- **Abelian harmonic connections of finite energy are flat**: if the Lie algebra of the structure
group is abelian, then the curvature of a harmonic potential of finite energy on the whole space
vanishes almost everywhere. This is the case `p = 2` of `ae_curvature_eq_zero_of_memLp`. -/
theorem ae_curvature_eq_zero_of_energy_lt_top (h : S.IsHarmonicYangMills ⊤ A μ)
    (hE : S.energy ⊤ A μ < ∞) (hF : S.HasCurvatureOn ⊤ A F μ) : F =ᵐ[μ] 0 := by
  have hF2 := hF.energy_lt_top_iff.1 hE
  rw [Measure.restrict_coe_opens_top] at hF2
  exact h.ae_curvature_eq_zero_of_memLp hF one_le_two ENNReal.ofNat_ne_top hF2

end IsHarmonicYangMills

end Potential

/-! ### Rough connections -/

namespace ConnectionOn

variable [BorelSpace E] [μ.IsAddHaarMeasure] [IsMulCommutative S.group]

/-- **Abelian harmonic rough connections with curvature in `Lᵖ` are flat**: for a commutative
structure group, the curvature norm `|F|` of a harmonic rough connection on the whole space with
`|F| ∈ Lᵖ`, `1 ≤ p < ∞`, vanishes almost everywhere, in dimension `d ≥ 3`. For `p = 2` the
hypothesis is that the energy `∫ |F|²` is finite. -/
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
    rw [hx, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    exact (F x).norm_le_sqrt_two_mul_sqrt_half_bilinearHilbertSchmidtEnergy
  filter_upwards [hnorm, hharm.ae_eq_zero_of_memLp hp₁ hp hFp'] with x hx hx0
  simp [hx, hx0]

end ConnectionOn

end TauCeti.CompactMatrixStructureGroup

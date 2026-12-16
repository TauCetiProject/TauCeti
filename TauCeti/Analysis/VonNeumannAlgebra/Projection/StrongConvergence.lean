/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM
public import TauCeti.Analysis.VonNeumannAlgebra.Projection.Basic
import Mathlib.Analysis.Normed.Operator.Completeness
import TauCeti.Analysis.InnerProductSpace.Gram.Factor
import TauCeti.Analysis.InnerProductSpace.PartialIsometry
import TauCeti.Analysis.VonNeumannAlgebra.Bicommutant
import TauCeti.Topology.Algebra.Module.Spaces.PointwiseConvergenceCLM

/-!
# Strong operator convergence of monotone and antitone nets of projections

A monotone family `p : ι → M.Projection` in a concrete von Neumann algebra `M` converges strongly
(pointwise on `H`, and hence in `H →Lₚₜ[ℂ] H`) along `atTop` to its lattice supremum `⨆ i, p i`.
Passing to orthocomplements yields strong operator convergence of any antitone family of projections
to its lattice infimum `⨅ i, p i`.

As a consequence, an increasing net of partial isometries in `M`, each extending the earlier ones,
converges strongly to a partial isometry of `M` extending all of them: its initial projections
increase strongly to their supremum.

## Main declarations

* `VonNeumannAlgebra.Projection.tendsto_iSup_of_monotone`,
  `VonNeumannAlgebra.Projection.tendsto_toPointwiseConvergenceCLM_iSup_of_monotone`: strong
  operator convergence of monotone families of projections to their supremum.
* `VonNeumannAlgebra.Projection.tendsto_iInf_of_antitone`,
  `VonNeumannAlgebra.Projection.tendsto_toPointwiseConvergenceCLM_iInf_of_antitone`: strong
  operator convergence of antitone families of projections to their infimum.
* `VonNeumannAlgebra.exists_partialIsometry_tendsto_of_extends`: a directed family of partial
  isometries in `M`, each extending the earlier ones, converges strongly to a partial isometry of
  `M` extending all of them.

## References

* R. V. Kadison, J. R. Ringrose, *Fundamentals of the Theory of Operator Algebras I*,
  Lemma 5.1.4.
* M. Takesaki, *Theory of Operator Algebras I*, Lemma II.3.6.
-/

public section

open Filter Set
open scoped Topology

namespace VonNeumannAlgebra.Projection

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- **Monotone strong convergence of projections.** A monotone family of projections in `M`
converges strongly (pointwise on `H`) along `atTop` to its lattice supremum. -/
theorem tendsto_iSup_of_monotone {ι : Type*} [Preorder ι] {p : ι → M.Projection}
    (hp : Monotone p) (ξ : H) :
    Tendsto (fun i => (p i : H →L[ℂ] H) ξ) atTop
      (𝓝 (((⨆ i, p i : M.Projection) : H →L[ℂ] H) ξ)) := by
  have hU : Monotone (fun i => (p i : H →L[ℂ] H).range) :=
    fun _ _ hij => le_iff_range_le.1 (hp hij)
  have ht := Submodule.starProjection_tendsto_closure_iSup
    (fun i => (p i : H →L[ℂ] H).range) hU ξ
  simpa only [starProjection_range, coe_iSup] using ht

/-- **Monotone strong-operator convergence of projections.** A monotone family of projections in
`M` converges in `H →Lₚₜ[ℂ] H` along `atTop` to its lattice supremum. -/
theorem tendsto_toPointwiseConvergenceCLM_iSup_of_monotone {ι : Type*} [Preorder ι]
    {p : ι → M.Projection} (hp : Monotone p) :
    Tendsto (fun i => ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (p i))
      atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        ((⨆ i, p i : M.Projection) : H →L[ℂ] H))) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 (tendsto_iSup_of_monotone hp)

/-- **Antitone strong convergence of projections.** An antitone family of projections in `M`
converges strongly (pointwise on `H`) along `atTop` to its lattice infimum. -/
theorem tendsto_iInf_of_antitone {ι : Type*} [Preorder ι] {p : ι → M.Projection}
    (hp : Antitone p) (ξ : H) :
    Tendsto (fun i => (p i : H →L[ℂ] H) ξ) atTop
      (𝓝 (((⨅ i, p i : M.Projection) : H →L[ℂ] H) ξ)) := by
  have hpc : Monotone (fun i => (p i)ᶜ) := fun _ _ hij => compl_le_compl_iff.2 (hp hij)
  have ht := tendsto_const_nhds (x := ξ).sub (tendsto_iSup_of_monotone hpc ξ)
  rw [← compl_iInf] at ht
  have hsub : ∀ q : M.Projection, ξ - ((qᶜ : M.Projection) : H →L[ℂ] H) ξ = (q : H →L[ℂ] H) ξ :=
    fun q => by simp [coe_compl]
  simpa only [hsub] using ht

/-- **Antitone strong-operator convergence of projections.** An antitone family of projections in
`M` converges in `H →Lₚₜ[ℂ] H` along `atTop` to its lattice infimum. -/
theorem tendsto_toPointwiseConvergenceCLM_iInf_of_antitone {ι : Type*} [Preorder ι]
    {p : ι → M.Projection} (hp : Antitone p) :
    Tendsto (fun i => ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H (p i))
      atTop
      (𝓝 (ContinuousLinearMap.toPointwiseConvergenceCLM ℂ (RingHom.id ℂ) H H
        ((⨅ i, p i : M.Projection) : H →L[ℂ] H))) :=
  PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 (tendsto_iInf_of_antitone hp)

end VonNeumannAlgebra.Projection

/-! ### Strong limits of increasing partial isometries -/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- In a family of partial isometries in `M`, each extending the earlier ones, the initial
projections increase strongly to a projection `P∞` of `M` that every member fixes on the right. -/
private theorem exists_tendsto_star_mul_self_of_extends {ι : Type*} [Preorder ι]
    {v : ι → H →L[ℂ] H} (hvM : ∀ i, v i ∈ M) (hv : ∀ i, IsStarProjection (star (v i) * v i))
    (hext : ∀ ⦃i j⦄, i ≤ j → v j * (star (v i) * v i) = v i) :
    ∃ Pinf : M.Projection,
      (∀ ξ, Tendsto (fun i => (star (v i) * v i) ξ) atTop (𝓝 ((Pinf : H →L[ℂ] H) ξ))) ∧
        ∀ i, v i * Pinf = v i := by
  let P : ι → M.Projection := fun i => ⟨star (v i) * v i, hv i, mul_mem (star_mem (hvM i)) (hvM i)⟩
  have hPI := fun i => isStarPartialIsometry_iff_isStarProjection_star_mul_self.2 (hv i)
  have hmono : Monotone P := fun i j hij => Projection.le_iff_mul_eq_right.2 <| by
    simpa only [P, Projection.coe_mk] using
      (hPI i).star_mul_self_mul_star_mul_self_of_mul_eq (hPI j) (hext hij)
  refine ⟨⨆ i, P i, by simpa only [P, Projection.coe_mk] using
    Projection.tendsto_iSup_of_monotone hmono, fun i => ?_⟩
  have hle := Projection.le_iff_mul_eq_left.1 (le_iSup P i)
  simp only [P] at hle
  calc v i * ((⨆ i, P i : M.Projection) : H →L[ℂ] H)
    _ = v i * (star (v i) * v i * (⨆ i, P i : M.Projection)) := by
      rw [← mul_assoc, (hPI i).mul_star_mul_self_assoc]
    _ = v i := by rw [hle, (hPI i).mul_star_mul_self_assoc]

/-- **Strong limits of increasing partial isometries.** A directed family of partial isometries
`v i ∈ M`, each extending the earlier ones (`v j * (star (v i) * v i) = v i` for `i ≤ j`),
converges strongly to a partial isometry `w ∈ M` extending all of them. -/
theorem exists_partialIsometry_tendsto_of_extends {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [Nonempty ι] {v : ι → H →L[ℂ] H} (hvM : ∀ i, v i ∈ M)
    (hv : ∀ i, IsStarProjection (star (v i) * v i))
    (hext : ∀ ⦃i j⦄, i ≤ j → v j * (star (v i) * v i) = v i) :
    ∃ w ∈ M, IsStarProjection (star w * w) ∧ (∀ i, w * (star (v i) * v i) = v i) ∧
      ∀ ξ, Tendsto (fun i => v i ξ) atTop (𝓝 (w ξ)) := by
  have hvPI : ∀ i, (v i).IsPartialIsometry := fun i =>
    ContinuousLinearMap.isPartialIsometry_iff_isStarPartialIsometry.2
      (isStarPartialIsometry_iff_isStarProjection_star_mul_self.2 (hv i))
  obtain ⟨Pinf, hlim, hvP⟩ := exists_tendsto_star_mul_self_of_extends hvM hv hext
  choose y hy using ContinuousLinearMap.exists_tendsto_apply_of_extends hvPI
    (by simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hext)
    (by simpa only [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.mul_def] using hlim)
    (by simpa only [ContinuousLinearMap.mul_def] using hvP)
  -- The pointwise limit is a bounded operator, since every `v i` is a contraction.
  have hbdd : Bornology.IsBounded (range v) := isBounded_iff_forall_norm_le.2 ⟨1, by
    rintro _ ⟨i, rfl⟩
    exact (hvPI i).opNorm_le_one⟩
  set w := ContinuousLinearMap.ofTendstoOfBoundedRange y v (tendsto_pi_nhds.2 hy) hbdd
  have hw : ∀ ξ, Tendsto (fun i => v i ξ) atTop (𝓝 (w ξ)) := fun ξ => by
    simpa only [w, ContinuousLinearMap.ofTendstoOfBoundedRange_apply] using hy ξ
  -- `M` is strong operator closed, so the strong limit `w` lies in `M`.
  have hwM : w ∈ M :=
    ContinuousLinearMap.toPointwiseConvergenceCLM_injective.mem_set_image.1 <|
      M.isClosed_image_toPointwiseConvergenceCLM.mem_of_tendsto
        (PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.2 hw)
        (Eventually.of_forall fun i => ⟨v i, hvM i, rfl⟩)
  -- `w` extends each `v i`.
  have hwP : ∀ i, w * (star (v i) * v i) = v i := fun i => by
    ext ξ
    rw [mul_apply_eq_comp]
    refine tendsto_nhds_unique (hw _) (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop i] with j hj
    have := congr($(hext hj) ξ)
    rw [mul_apply_eq_comp] at this
    exact this.symm
  -- `w` has the pointwise norms of `P∞`, so its initial projection is `P∞`.
  have hstar : star w * w = Pinf := by
    have := ContinuousLinearMap.adjoint_comp_self_eq_adjoint_comp_self_iff.2 fun ξ =>
      tendsto_nhds_unique (hw ξ).norm <| by
        simpa only [(hvPI _).norm_apply_eq_norm_adjoint_comp_self_apply,
          ← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def] using (hlim ξ).norm
    simp only [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def] at this
    rw [this, Pinf.star_coe, Pinf.mul_self]
  exact ⟨w, hwM, hstar ▸ Pinf.isStarProjection, hwP, hw⟩

end VonNeumannAlgebra

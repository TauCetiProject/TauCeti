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
* `ContinuousLinearMap.mul_eq_left_of_tendsto`, `ContinuousLinearMap.mul_eq_right_of_tendsto`:
  the relations `v i * b = v i` and `a * v i = v i` pass to a pointwise limit of the maps `v i`.
* `VonNeumannAlgebra.exists_partialIsometry_tendsto_of_extends`: a directed family of partial
  isometries in `M`, each extending the earlier ones, converges strongly to a partial isometry of
  `M` extending all of them.
* `VonNeumannAlgebra.exists_partialIsometry_tendsto_sum_of_pairwise`: partial isometries in `M`
  with mutually orthogonal initial and mutually orthogonal final projections have finite sums
  converging strongly to a partial isometry of `M`.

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

/-! ### Absorption relations under strong limits -/

namespace ContinuousLinearMap

variable {R E ι : Type*} [Semiring R] [TopologicalSpace E] [T2Space E] [AddCommMonoid E]
  [Module R E] {l : Filter ι} [l.NeBot] {v : ι → E →L[R] E} {w : E →L[R] E}

/-- If `v i * b = v i` for every `i`, then a pointwise limit `w` of the maps `v i` satisfies
`w * b = w`. -/
theorem mul_eq_left_of_tendsto {b : E →L[R] E} (hw : ∀ x, Tendsto (fun i ↦ v i x) l (𝓝 (w x)))
    (h : ∀ i, v i * b = v i) : w * b = w := by
  have := comp_eq_comp_of_tendsto hw (a := .id R E) (b := b) fun i ↦ by rw [id_comp, ← mul_def, h]
  rw [id_comp, ← mul_def] at this
  exact this.symm

/-- If `a * v i = v i` for every `i`, then a pointwise limit `w` of the maps `v i` satisfies
`a * w = w`. -/
theorem mul_eq_right_of_tendsto {a : E →L[R] E} (hw : ∀ x, Tendsto (fun i ↦ v i x) l (𝓝 (w x)))
    (h : ∀ i, a * v i = v i) : a * w = w := by
  have := comp_eq_comp_of_tendsto hw (a := a) (b := .id R E) fun i ↦ by rw [comp_id, ← mul_def, h]
  rwa [comp_id, ← mul_def] at this

end ContinuousLinearMap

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

/-- **Strong sums of orthogonal partial isometries.** Partial isometries `v i ∈ M` with initial
projections `p i` and final projections `q i`, where the `p i` have mutually orthogonal ranges and
so do the `q i`, have finite sums converging strongly to a partial isometry `w ∈ M` with
`w * p i = v i` for every `i`, vanishing off `⨆ i, p i` and taking values in `⨆ i, q i`. -/
theorem exists_partialIsometry_tendsto_sum_of_pairwise {ι : Type*} {p q : ι → M.Projection}
    (hp : Pairwise fun i j ↦ (p i : H →L[ℂ] H) * p j = 0)
    (hq : Pairwise fun i j ↦ (q i : H →L[ℂ] H) * q j = 0) {v : ι → H →L[ℂ] H}
    (hvM : ∀ i, v i ∈ M) (hvp : ∀ i, star (v i) * v i = p i) (hvq : ∀ i, v i * star (v i) = q i) :
    ∃ w ∈ M, IsStarPartialIsometry w ∧ (∀ i, w * p i = v i) ∧
      w * (⨆ i, p i : M.Projection) = w ∧ ((⨆ i, q i : M.Projection) : H →L[ℂ] H) * w = w ∧
      ∀ ξ, Tendsto (fun s : Finset ι ↦ (∑ i ∈ s, v i) ξ) atTop (𝓝 (w ξ)) := by
  have hv (i : ι) : IsStarPartialIsometry (v i) :=
    .of_star_mul_self_eq (p i).isStarProjection (hvp i)
  have hvpi (i : ι) : v i * p i = v i := by rw [← hvp i, (hv i).mul_star_mul_self_assoc]
  have hqvi (i : ι) : (q i : H →L[ℂ] H) * v i = v i := by rw [← hvq i, (hv i).mul_star_mul_self]
  -- Distinct `v i` have orthogonal initial and final projections.
  have hortho : Pairwise fun i j ↦ IsStarOrtho (v i) (v j) := fun i j hij ↦ by
    refine ⟨?_, ?_⟩
    · rw [← hvpi i, ← hvpi j, star_mul, (p j).star_coe, mul_assoc, ← mul_assoc (p i : H →L[ℂ] H),
        hp hij, zero_mul, mul_zero]
    · rw [← hqvi i, ← hqvi j, star_mul, (q j).star_coe, mul_assoc, ← mul_assoc (q j : H →L[ℂ] H),
        hq hij.symm, zero_mul, mul_zero]
  -- The finite partial sums are partial isometries with initial projection `∑ i ∈ s, p i`, each
  -- extending the earlier ones.
  have hVV (s : Finset ι) :
      star (∑ i ∈ s, v i) * ∑ i ∈ s, v i = ∑ i ∈ s, (p i : H →L[ℂ] H) := by
    simp only [(hortho.set_pairwise _).star_sum_mul_sum_of_isStarOrtho, hvp]
  have hP (s : Finset ι) : IsStarProjection (∑ i ∈ s, (p i : H →L[ℂ] H)) :=
    IsStarProjection.sum (fun i _ ↦ (p i).isStarProjection) fun i _ j _ hij ↦
      ((p i).isStarProjection.isSelfAdjoint.isStarOrtho_iff_mul_eq_zero
        (p j).isStarProjection.isSelfAdjoint).2 (hp hij)
  have hext ⦃s t : Finset ι⦄ (hst : s ≤ t) :
      (∑ i ∈ t, v i) * (star (∑ i ∈ s, v i) * ∑ i ∈ s, v i) = ∑ i ∈ s, v i := by
    simp only [hVV, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.sum_eq_single_of_mem i (hst hi) fun j _ hji ↦ ?_, hvpi]
    rw [← hvpi j, mul_assoc, hp hji, mul_zero]
  obtain ⟨w, hwM, hw, hwV, hlim⟩ := exists_partialIsometry_tendsto_of_extends (ι := Finset ι)
    (fun s ↦ sum_mem fun i _ ↦ hvM i) (fun s ↦ hVV s ▸ hP s) hext
  -- `w` vanishes off `⨆ i, p i` and takes values in `⨆ i, q i`, since each partial sum does.
  have hwP := ContinuousLinearMap.mul_eq_left_of_tendsto hlim
    (b := ((⨆ i, p i : M.Projection) : H →L[ℂ] H)) fun s ↦ by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hvpi i, mul_assoc, Projection.le_iff_mul_eq_left.1 (le_iSup p i)]
  have hQw := ContinuousLinearMap.mul_eq_right_of_tendsto hlim
    (a := ((⨆ i, q i : M.Projection) : H →L[ℂ] H)) fun s ↦ by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hqvi i, ← mul_assoc, Projection.le_iff_mul_eq_right.1 (le_iSup q i)]
  exact ⟨w, hwM, isStarPartialIsometry_iff_isStarProjection_star_mul_self.2 hw,
    fun i ↦ by simpa only [Finset.sum_singleton, hvp] using hwV {i}, hwP, hQw, hlim⟩

end VonNeumannAlgebra

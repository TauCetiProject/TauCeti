/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
import TauCeti.Analysis.Sobolev.Local.FirstOrder.RetractionApproximation
import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint

/-!
# Smooth approximation of critical gauge transformations

Let `G` be a closed subgroup of `U(n)` and let `O ∈ G^{1,p}_loc(Ω)` on an open subset `Ω` of a
real inner product space of finite dimension `d`, where `d ≤ p < ∞`; the critical case is
`p = d`. On every open `U` whose closure is compact and contained in `Ω`, `O` is the
`W^{1,p}(U)`-limit of maps that are smooth on `U` with values in `G`
(`ClosedSubgroup.MemWkpLoc.exists_seq_contDiffOn_tendsto`). At the critical exponent `O` need not
be continuous, so this is how identities proved for smooth gauge transformations pass to the
critical class.

The approximations are `π_G ∘ (φ_δ ⋆ O)`, with `π_G` the nearest-point retraction onto `G`
(`ClosedSubgroup.matrixNearestPoint`), which is smooth on a neighbourhood of `G`
(`ClosedSubgroup.exists_pos_contDiffOn_matrixNearestPoint`); this is the case of a smooth retract
of `TauCeti.MemW1pLoc.exists_seq_contDiffOn_mapsTo_tendsto`. Fine mollifications of `O` lie in
that neighbourhood on `U` because their values are averages of `O` over small balls
(`ClosedSubgroup.MemWkpLoc.exists_pos_forall_integral_smul_mem_thickening`).

## References

* S.-J. Oh and D. Tataru, *The hyperbolic Yang–Mills equation for connections in an arbitrary
  topological class*, Comm. Math. Phys. 365 (2019), arXiv:1709.08604, Lemma 3.2.
* R. Schoen and K. Uhlenbeck, *Boundary regularity and the Dirichlet problem for harmonic maps*,
  J. Differential Geom. 18 (1983), 253–268, §4.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set TopologicalSpace
open scoped ENNReal Topology Matrix.Norms.Frobenius

namespace ClosedSubgroup

-- The weak derivative `DO` is bound without a type ascription, so that its codomain carries the
-- topology of the operator norm for the Frobenius norm, as in
-- `ClosedSubgroup.MemWkpLoc.hasWeakFDerivOn_mul`.

variable {n 𝕜 E : Type*} [Fintype n] [DecidableEq n] [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {μ : Measure E} [μ.IsAddHaarMeasure] {G : ClosedSubgroup (Matrix.unitaryGroup n 𝕜)}
  {p : ℝ≥0∞} {Ω U : Opens E} {O : E → Matrix n n 𝕜}

/-- **Smooth approximation in `G^{1,p}_loc` for `p ≥ d`.** Let `O ∈ G^{1,p}_loc(Ω)` with weak
derivative `DO`, where `d ≤ p < ∞` and `d` is the dimension. On every open `U` whose closure is
compact and contained in `Ω`, `O` is the `W^{1,p}(U)`-limit of maps `O' j` that are smooth on `U`
with values in `G`: the weak derivatives `DO' j` of `O' j` on `U`, which are their classical
derivatives almost everywhere on `U` (`TauCeti.HasWeakFDerivOn.ae_eq_fderiv`), satisfy
`O' j → O` and `DO' j → DO` in `Lᵖ(U)`. -/
theorem MemWkpLoc.exists_seq_contDiffOn_tendsto (h : G.MemWkpLoc 1 p Ω O μ)
    (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) (hp : p ≠ ∞) {DO} (hDO : TauCeti.HasWeakFDerivOn μ Ω O DO)
    (hU : IsCompact (closure (U : Set E))) (hUΩ : closure (U : Set E) ⊆ Ω) :
    ∃ (O' : ℕ → E → Matrix n n 𝕜) (DO' : ℕ → E → _), (∀ j, ContDiffOn ℝ (⊤ : ℕ∞) (O' j) U) ∧
      (∀ j, TauCeti.HasWeakFDerivOn μ U (O' j) (DO' j)) ∧
      (∀ j, ∀ x ∈ U, O' j x ∈ ((↑) : Matrix.unitaryGroup n 𝕜 → Matrix n n 𝕜) '' G) ∧
      Tendsto (fun j => eLpNorm (O' j - O) p (μ.restrict U)) atTop (𝓝 0) ∧
      Tendsto (fun j => eLpNorm (fun x => DO' j x - DO x) p (μ.restrict U)) atTop (𝓝 0) := by
  obtain ⟨ε, hε, hπ, -, -⟩ := G.exists_pos_contDiffOn_matrixNearestPoint
  obtain ⟨O', hO', hO'G, hO't, hDO't⟩ :=
    (h.memW1pLoc le_rfl).exists_seq_contDiffOn_mapsTo_tendsto hdp hp hDO
      G.isCompact_image_coe_matrix h.ae_mem isOpen_thickening (self_subset_thickening hε _) hπ
      (by simp) (fun M _ => G.matrixNearestPoint_mem M)
      (by rintro _ ⟨g, hg, rfl⟩; exact G.matrixNearestPoint_coe hg) hU hUΩ
  exact ⟨O', _, hO', fun j => ((hO' j).of_le (by simp)).hasWeakFDerivOn_fderiv, hO'G, hO't,
    hDO't⟩

end ClosedSubgroup

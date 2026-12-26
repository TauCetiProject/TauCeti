/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.PDE.YangMills.SobolevGauge.Basic
import TauCeti.Algebra.Star.Unitary.Basic
import TauCeti.Analysis.PDE.YangMills.LieAlgebraValued
import TauCeti.Analysis.Sobolev.Local.FirstOrder.RetractionApproximation
import TauCeti.Geometry.Lie.Subgroup.Unitary.NearestPoint
import TauCeti.MeasureTheory.Function.Gluing
import TauCeti.Topology.Sets.Opens

/-!
# Smooth approximation of critical gauge transformations

Let `G` be a closed subgroup of `U(n)` and let `O ∈ G^{1,p}_loc(Ω)` on an open subset `Ω` of a
real inner product space of finite dimension `d`, where `d ≤ p < ∞`; the critical case is
`p = d`. On every open `U` whose closure is compact and contained in `Ω`, `O` is the
`W^{1,p}(U)`-limit of maps that are smooth on `U` with values in `G`
(`ClosedSubgroup.MemWkpLoc.exists_seq_contDiffOn_tendsto`). At the critical exponent `O` need not
be continuous, so this is how identities proved for smooth gauge transformations pass to the
critical class. In this way the right Maurer–Cartan form `O;v = (∂ᵥO) O⁻¹` is shown to take values
in the Lie algebra of `G` almost everywhere, for every `p ≥ d`
(`ClosedSubgroup.MemWkpLoc.ae_rightMaurerCartan_mem_matrixLieAlgebra`), and so does the left form
`O⁻¹ ∂ᵥO` (`ClosedSubgroup.MemWkpLoc.ae_leftMaurerCartan_mem_matrixLieAlgebra`).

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

attribute [local instance 100] LieRing.ofAssociativeRing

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

/-- **The Maurer–Cartan form is `𝔤`-valued.** For `p ≥ d`, let `O ∈ G^{1,p}_loc(Ω)` have weak
derivative `D`. For almost every `x ∈ Ω`, the matrices `O;v = (D x v) (O x)⁻¹` lie in the Lie
algebra of `G`. For `O ∈ G^{k,d/k}_loc(Ω)` with `1 ≤ k ≤ d`, apply this with `p = d` to
`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`. -/
theorem MemWkpLoc.ae_rightMaurerCartan_mem_matrixLieAlgebra (h : G.MemWkpLoc 1 p Ω O μ)
    (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, D x v * (O x)⁻¹ ∈ G.matrixLieAlgebra := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · exact .of_forall fun x v => by simp [Subsingleton.elim v 0]
  have hd0 : (finrank ℝ E : ℝ≥0∞) ≠ 0 := by simpa using (finrank_pos (R := ℝ) (M := E)).ne'
  have h' : G.MemWkpLoc 1 (finrank ℝ E) Ω O μ :=
    memWkpLoc_one_iff.2 ⟨(h.memW1pLoc le_rfl).mono_exponent hdp, h.ae_mem⟩
  -- It is enough to argue on relatively compact subdomains, where `O` is a limit of smooth maps.
  choose U hxU hUΩ hU using fun x : Ω => Opens.exists_mem_and_isCompact_closure x.property
  refine TauCeti.ae_restrict_of_subset_iUnion_isOpen (t := fun x : Ω => (U x : Set E))
    (fun x => (U x).isOpen) (fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxU ⟨x, hx⟩⟩) fun y => ?_
  obtain ⟨O', D', hO', hD', hG, hOt, hDt⟩ :=
    h'.exists_seq_contDiffOn_tendsto le_rfl (ENNReal.natCast_ne_top _) hD (hU y) (hUΩ y)
  obtain ⟨a, ha, hOa⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hd0 hOt).exists_seq_tendsto_ae
  obtain ⟨b, hb, hDb⟩ := (tendstoInMeasure_of_tendsto_eLpNorm hd0
    (hDt.comp ha.tendsto_atTop)).exists_seq_tendsto_ae
  have hDf (j : ℕ) : D' j =ᵐ[μ.restrict (U y)] fderiv ℝ (O' j) :=
    (hD' j).ae_eq ((hO' j).of_le (by simp)).hasWeakFDerivOn_fderiv
  filter_upwards [hOa, hDb, ae_all_iff.2 hDf, ae_restrict_mem (U y).isOpen.measurableSet,
    ae_restrict_of_ae_restrict_of_subset (subset_closure.trans (hUΩ y)) h.ae_mem]
    with x hx hDx hfx hxy hOx v
  obtain ⟨g, -, hg⟩ := hOx
  have hinv : (O x)⁻¹ = star (O x) := by rw [← hg, Matrix.UnitaryGroup.coe_nonsing_inv]
  have hlim : Tendsto (fun j => D' (a (b j)) x v * star (O' (a (b j)) x)) atTop
      (𝓝 (D x v * star (O x))) :=
    ((ContinuousLinearMap.apply ℝ _ v).continuous.tendsto _ |>.comp hDx).mul
      ((hx.comp hb.tendsto_atTop).star)
  rw [hinv]
  refine G.matrixLieAlgebra.toSubmodule.isClosed_of_finiteDimensional.mem_of_tendsto hlim
    (.of_forall fun j => ?_)
  obtain ⟨g', -, hgx⟩ := hG (a (b j)) x hxy
  -- The smooth result is stated for the operator norm; `fderiv` depends only on the topology.
  have hmem : fderiv ℝ (O' (a (b j))) x v * star (O' (a (b j)) x) ∈ G.matrixLieAlgebra := by
    open scoped Matrix.Norms.Operator in
    have h := TauCeti.rightMaurerCartan_mem_matrixLieAlgebra
      (eventually_of_mem ((U y).isOpen.mem_nhds hxy) (hG (a (b j)))) v
    rwa [TauCeti.rightMaurerCartan_apply, ← hgx, Unitary.ringInverse_coe, hgx] at h
  rwa [hfx]

/-- **The left Maurer–Cartan form is `𝔤`-valued.** For `p ≥ d`, let `O ∈ G^{1,p}_loc(Ω)` have weak
derivative `D`. For almost every `x ∈ Ω`, the matrices `(O x)⁻¹ (D x v)` lie in the Lie algebra of
`G`. For `O ∈ G^{k,d/k}_loc(Ω)` with `1 ≤ k ≤ d`, apply this with `p = d` to
`ClosedSubgroup.MemWkpLoc.memWkpLoc_one_finrank`. -/
theorem MemWkpLoc.ae_leftMaurerCartan_mem_matrixLieAlgebra (h : G.MemWkpLoc 1 p Ω O μ)
    (hdp : (finrank ℝ E : ℝ≥0∞) ≤ p) {D} (hD : TauCeti.HasWeakFDerivOn μ Ω O D) :
    ∀ᵐ x ∂μ.restrict Ω, ∀ v, (O x)⁻¹ * D x v ∈ G.matrixLieAlgebra := by
  filter_upwards [h.ae_rightMaurerCartan_mem_matrixLieAlgebra hdp hD, h.ae_mem]
    with x hx ⟨g, hg, hgx⟩ v
  -- `O⁻¹ ∂ᵥO = Ad(O⁻¹) ((∂ᵥO) O⁻¹)`.
  have hv := G.mul_mul_star_mem_matrixLieAlgebra (inv_mem hg) (hx v)
  rw [← hgx, Matrix.UnitaryGroup.coe_nonsing_inv] at hv ⊢
  simpa only [Matrix.UnitaryGroup.inv_val, star_star, Matrix.mul_assoc,
    Matrix.UnitaryGroup.star_mul_self, Matrix.mul_one] using hv

end ClosedSubgroup

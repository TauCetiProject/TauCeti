/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Operator.LinearPMap.Relative.Compact
public import TauCeti.Analysis.PDE.Schrodinger.BoundedPotential
public import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.Resolvent
public import TauCeti.MeasureTheory.Function.VanishesAtInfinity
import Mathlib.Analysis.InnerProductSpace.Spectrum
import TauCeti.Analysis.Fourier.L2Multiplier.HilbertSchmidt
import TauCeti.Analysis.InnerProductSpace.LinearPMap.RelativeCompact
import TauCeti.Analysis.PDE.Schrodinger.FreeHamiltonian.SpectralType

/-!
# Local compactness for the free Hamiltonian

Let `E` be a finite-dimensional real inner product space and `F` a finite-dimensional complex inner
product space. For an essentially bounded potential `V : E → ℂ` that vanishes at infinity
(`MeasureTheory.VanishesAtInfinity`), the operators `V (c - Δ)⁻¹` and `(c - Δ)⁻¹ V` on `L²(E, F)`
are compact for every `c > 0`: the symbol `(c + 4π² ‖ξ‖²)⁻¹` of the resolvent also vanishes at
infinity, so this is a case of the compactness of the product of a multiplication operator and a
Fourier multiplier. For `c = 1` the resolvent is `(H₀ + 1)⁻¹`, where `H₀ = -Δ` is
`TauCeti.freeHamiltonian` at mass `1/2` (`TauCeti.resolvent_freeHamiltonian_neg_one`).

Hence multiplication by `V` is compact relative to the free Hamiltonian, in the sense of
`LinearPMap.IsRelativelyCompact`, which does not refer to a point of the resolvent set. For a real
potential the resolvents of `-Δ + V` and `-Δ` therefore differ by a compact operator at every
nonreal point, the input of Weyl's theorem for the essential spectrum of `-Δ + V`.

The decay of `V` cannot be dropped: for `V = 1` the operator is the resolvent `(c - Δ)⁻¹`, which is
not compact when `E` and `F` are nonzero.

## Main results

* `TauCeti.isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM`,
  `TauCeti.isCompactOperator_laplacianResolventCLM_comp_multiplicationOperator`: the operators
  `V (c - Δ)⁻¹` and `(c - Δ)⁻¹ V` are compact.
* `TauCeti.isRelativelyCompact_maximalMultiplication_freeHamiltonian`: multiplication by `V` is
  compact relative to the free Hamiltonian.
* `TauCeti.isCompactOperator_resolvent_schrodingerOperator_sub`: the resolvents of `-Δ + V` and
  `-Δ` differ by a compact operator.
* `TauCeti.not_isCompactOperator_laplacianResolventCLM`: the resolvent `(c - Δ)⁻¹` is not compact.

## References

* G. Teschl, *Mathematical Methods in Quantum Mechanics*, Lemma 7.11.
-/

public section

noncomputable section

open Filter MeasureTheory Module
open scoped ENNReal FourierTransform Topology

namespace TauCeti

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
  [CompleteSpace F] {V : E → ℂ} {m c : ℝ}

/-! ### Compactness -/

section Compact

variable [FiniteDimensional ℂ F]

/-- The class of the symbol of the resolvent `(c - Δ)⁻¹` vanishes at infinity. -/
private theorem vanishesAtInfinity_toLp_laplacianResolventSymbol (hc : 0 < c) :
    VanishesAtInfinity ((memLp_laplacianResolventSymbol (E := E) hc).toLp _) volume := by
  refine (vanishesAtInfinity_of_tendsto ?_).congr_ae (MemLp.coeFn_toLp _).symm
  rw [← Complex.ofReal_zero]
  exact (Complex.continuous_ofReal.tendsto 0).comp (tendsto_laplacianResolventSymbol_cobounded c)

/-- **Local compactness**: for an essentially bounded `V` vanishing at infinity, `V (c - Δ)⁻¹` is
a compact operator on `L²`. -/
theorem isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM
    (hV : MemLp V ∞ volume) (hV₀ : VanishesAtInfinity V volume) (hc : 0 < c) :
    IsCompactOperator (Lp.multiplicationOperator (E := F) (p := 2) (hV.toLp V) ∘L
      Lp.laplacianResolventCLM F hc) := by
  rw [Lp.laplacianResolventCLM_eq_fourierMultiplierCLM]
  exact Lp.isCompactOperator_multiplicationOperator_comp_fourierMultiplierCLM
    (hV₀.congr_ae hV.coeFn_toLp.symm) (vanishesAtInfinity_toLp_laplacianResolventSymbol hc)

/-- For an essentially bounded `V` vanishing at infinity, `(c - Δ)⁻¹ V` is a compact operator on
`L²`. -/
theorem isCompactOperator_laplacianResolventCLM_comp_multiplicationOperator
    (hV : MemLp V ∞ volume) (hV₀ : VanishesAtInfinity V volume) (hc : 0 < c) :
    IsCompactOperator (Lp.laplacianResolventCLM F hc ∘L
      Lp.multiplicationOperator (E := F) (p := 2) (hV.toLp V)) := by
  rw [Lp.laplacianResolventCLM_eq_fourierMultiplierCLM]
  exact Lp.isCompactOperator_fourierMultiplierCLM_comp_multiplicationOperator
    (hV₀.congr_ae hV.coeFn_toLp.symm) (vanishesAtInfinity_toLp_laplacianResolventSymbol hc)

/-- **Potentials vanishing at infinity are compact relative to the free Hamiltonian**: if `V` is
essentially bounded and vanishes at infinity, then multiplication by `V` is compact relative to
`H₀ = -Δ / (2m)`, for every `m ≠ 0`. -/
theorem isRelativelyCompact_maximalMultiplication_freeHamiltonian (hm : m ≠ 0)
    (hV : MemLp V ∞ volume) (hV₀ : VanishesAtInfinity V volume) :
    (Lp.maximalMultiplication (E := F) 2 volume V).IsRelativelyCompact (freeHamiltonian F m) := by
  have htop := Lp.domain_maximalMultiplication_eq_top (E := F) (p := 2) hV
  refine ⟨htop ▸ le_top, fun C ↦ ?_⟩
  obtain ⟨K, hK, hKV⟩ := (isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM
    (F := F) hV hV₀ one_pos).image_closedBall_subset_compact ((1 + ‖(2 * m : ℂ)‖) * C)
  refine ⟨K, hK, fun u hu ↦ ?_⟩
  -- `V u = V (1 - Δ)⁻¹ (u + 2m H₀ u)`, and `u + 2m H₀ u` is bounded by the graph norm of `u`.
  convert hKV ⟨(1 : ℂ) • (u : Lp F 2 (volume : Measure E)) + (2 * m : ℂ) • freeHamiltonian F m u,
    mem_closedBall_zero_iff.2 ?_, rfl⟩ using 1
  · have h := laplacianResolventCLM_smul_add_smul_freeHamiltonian hm one_pos u
    rw [Complex.ofReal_one] at h
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.comp_apply, h,
      Lp.maximalMultiplication_apply_eq_iff]
    filter_upwards [Lp.multiplicationOperator_ae (hV.toLp V) (u : Lp F 2 (volume : Measure E)),
      hV.coeFn_toLp] with x h₁ h₂
    rw [h₁, h₂]
  · grw [norm_add_le, norm_smul_le, norm_smul_le, norm_one, ← hu]
    nlinarith [norm_nonneg (2 * m : ℂ), norm_nonneg (u : Lp F 2 (volume : Measure E)),
      norm_nonneg (freeHamiltonian F m u)]

/-- **The resolvents of `-Δ + V` and `-Δ` differ by a compact operator** at every nonreal point,
for an essentially bounded real potential `V` vanishing at infinity. -/
theorem isCompactOperator_resolvent_schrodingerOperator_sub {V : E → ℝ} (hV : MemLp V ∞ volume)
    (hV₀ : VanishesAtInfinity V volume) {z : ℂ} (hz : z.im ≠ 0) :
    IsCompactOperator
      ((schrodingerOperator F V).resolvent z -
        (freeHamiltonian (E := E) F (1 / 2)).resolvent z) := by
  have hV₀' : VanishesAtInfinity (fun x ↦ (V x : ℂ)) volume :=
    hV₀.mono (.of_forall fun x ↦ (Complex.norm_real _).le)
  have hsymm := (Lp.isSelfAdjoint_maximalMultiplication (E := F) hV.ofReal.aestronglyMeasurable
    (.of_forall fun x ↦ Complex.conj_ofReal _)).isFormalAdjoint
  rw [schrodingerOperator_def]
  exact (isSelfAdjoint_freeHamiltonian (1 / 2)
    ).isCompactOperator_resolvent_add_sub_of_isRelativelyCompact hsymm
      (isRelativelyCompact_maximalMultiplication_freeHamiltonian one_half_pos.ne' hV.ofReal hV₀') hz

end Compact

/-- **The resolvent `(c - Δ)⁻¹` is not compact** when `E` and `F` are nonzero. So the hypothesis
that `V` vanishes at infinity cannot be dropped from
`TauCeti.isCompactOperator_multiplicationOperator_comp_laplacianResolventCLM`: it fails for
`V = 1`. -/
theorem not_isCompactOperator_laplacianResolventCLM [Nontrivial E] [Nontrivial F] (hc : 0 < c) :
    ¬ IsCompactOperator (Lp.laplacianResolventCLM (E := E) F hc) := by
  intro hK
  have hsymm := (Lp.isSelfAdjoint_laplacianResolventCLM (E := E) (F := F) hc).isSymmetric
  -- An eigenvector of the resolvent would be one of the free Hamiltonian, which has none.
  have hbot (z : ℂ) :
      End.eigenspace (Lp.laplacianResolventCLM (E := E) F hc).toLinearMap z = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun u hu ↦ ?_
    by_contra hu₀
    obtain ⟨t, rfl⟩ := Complex.conj_eq_iff_real.1
      (hsymm.conj_eigenvalue_eq_self (End.hasEigenvalue_of_hasEigenvector ⟨hu, hu₀⟩))
    rw [End.mem_eigenspace_iff, ContinuousLinearMap.coe_coe] at hu
    have ht : (t : ℂ) ≠ 0 := fun ht ↦ hu₀ <| Lp.laplacianResolventCLM_injective hc <| by
      rw [hu, ht, zero_smul, map_zero]
    have hgraph := (freeHamiltonian F (1 / 2)).graph.smul_mem (t : ℂ)⁻¹
      (laplacianResolventCLM_mem_graph_freeHamiltonian (by norm_num) hc u)
    obtain ⟨w, hw, hAw⟩ := (LinearPMap.mem_graph_iff _).1 hgraph
    simp only [hu, Prod.smul_fst, Prod.smul_snd, inv_smul_smul₀ ht] at hw hAw
    have hpp := (isSelfAdjoint_freeHamiltonian (E := E) (F := F) (1 / 2)
      ).mem_ppSubspace_of_apply_eq_smul w (r := t⁻¹ - c) (by
        rw [hAw, hw]
        push_cast
        rw [mul_one_div_cancel two_ne_zero, inv_one, one_smul, smul_sub, smul_smul, smul_smul,
          mul_assoc, mul_left_comm, inv_mul_cancel₀ ht, mul_one, sub_smul])
    rw [ppSubspace_spectralPVM_freeHamiltonian_eq_bot (by norm_num), Submodule.mem_bot, hw] at hpp
    exact hu₀ hpp
  have h := ContinuousLinearMap.orthogonalComplement_iSup_eigenspaces_eq_bot hK hsymm
  have : Nontrivial (Lp F 2 (volume : Measure E)) :=
    (nontrivial_Lp_iff ENNReal.ofNat_ne_top).2 ⟨‹_›, _, measurableSet_ball,
      (Metric.measure_ball_pos _ (0 : E) one_pos).ne', measure_ball_lt_top.ne⟩
  simp only [hbot, iSup_bot, Submodule.bot_orthogonal_eq_top] at h
  exact top_ne_bot h

end TauCeti

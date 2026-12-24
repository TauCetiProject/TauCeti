/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Diagonal
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.EssentialSpectrum
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Essential spectra of some diagonal operators

* The matrix `diag(0, 1)` on `ℂ²` has spectrum `{0, 1}` and empty essential spectrum
  (`spectrum_diagZeroOne`, `essentialSpectrum_diagZeroOne`): both eigenvalues are isolated and
  simple.
* The zero operator on `ℓ²(ℕ, ℂ)` has essential spectrum `{0}` (`essentialSpectrum_zero`), because
  its eigenspace is infinite-dimensional.
* The diagonal operator with entries `1 / (n + 1)` on `ℓ²(ℕ, ℂ)` has essential spectrum `{0}`
  (`essentialSpectrum_diagInv`). Here `0` is not an eigenvalue
  (`zero_notMem_pointSpectrum_diagInv`), but every neighbourhood of `0` has a spectral projection of
  infinite rank (`not_finiteDimensional_range_spectralPVM_diagInv`).
* A diagonal operator on `ℓ²(ℕ, ℂ)` whose entries enumerate `ℚ`, each once, has essential spectrum
  `ℝ` (`essentialSpectrum_diagRat`). Every rational `q` is a simple eigenvalue, but it is not
  isolated in the spectrum, and `q I - A` does not have closed range
  (`not_isClosed_range_smulSub_diagRat`). Without the isolation condition the discrete spectrum
  would be `ℚ` and its complement in the spectrum the irrational numbers, which are not closed.
-/

public section

noncomputable section

open Filter Set Topology
open scoped lp

namespace TauCeti.Examples.EssentialSpectrum

/-- The standard Hilbert basis of `ℓ²(ℕ, ℂ)`. -/
abbrev stdBasis : HilbertBasis ℕ ℂ ℓ²(ℕ, ℂ) := default

/-! ### The matrix `diag(0, 1)` -/

/-- The operator `diag(0, 1)` on `ℂ²`. -/
abbrev diagZeroOne : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis.diagonalPMap ![0, 1]

/-- The spectrum of `diag(0, 1)` is `{0, 1}`. -/
theorem spectrum_diagZeroOne : diagZeroOne.spectrum = {0, 1} := by
  rw [HilbertBasis.spectrum_diagonalPMap, (finite_range _).isClosed.closure_eq,
    Matrix.range_cons_cons_empty]

/-- **Check.** The essential spectrum of `diag(0, 1)` is empty. -/
theorem essentialSpectrum_diagZeroOne : diagZeroOne.essentialSpectrum = ∅ :=
  eq_empty_of_forall_notMem fun _ hz ↦
    (HilbertBasis.mem_essentialSpectrum_diagonalPMap_iff _ _).1 hz 1 one_pos (toFinite _)

/-! ### The zero operator -/

/-- **Check.** The essential spectrum of the zero operator on `ℓ²(ℕ, ℂ)` is `{0}`. -/
theorem essentialSpectrum_zero : (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)).essentialSpectrum = {0} := by
  have h : (0 : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ)) = stdBasis.diagonalPMap fun _ ↦ 0 :=
    (LinearPMap.eq_of_eq_graph (Submodule.ext fun ⟨x, y⟩ ↦ by
      rw [stdBasis.mem_graph_diagonalPMap_iff, LinearPMap.mem_graph_iff]
      simp only [zero_mul]
      refine ⟨fun ⟨_, _, hy⟩ i ↦ ?_, fun hy ↦ ⟨⟨x, Submodule.mem_top⟩, rfl, ?_⟩⟩
      · rw [← hy, LinearPMap.zero_apply, inner_zero_right]
      · refine (stdBasis.repr.map_eq_zero_iff.1 (lp.ext (funext fun i ↦ ?_))).symm
        rw [stdBasis.repr_apply_apply, hy i, FunLike.coe_zero, Pi.zero_apply]))
  ext z
  rw [h, HilbertBasis.mem_essentialSpectrum_diagonalPMap_iff, mem_singleton_iff]
  simp only [zero_sub, norm_neg]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra h0
    exact hz ‖z‖ (norm_pos_iff.2 h0) (by simp)
  · rintro rfl ε hε
    simpa [hε] using infinite_univ (α := ℕ)

/-! ### The entries `1 / (n + 1)` -/

/-- The diagonal operator with entries `1 / (n + 1)` on `ℓ²(ℕ, ℂ)`. -/
abbrev diagInv : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  stdBasis.diagonalPMap fun n ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)

/-- The operator `diagInv` is self-adjoint. -/
theorem isSelfAdjoint_diagInv : IsSelfAdjoint diagInv :=
  stdBasis.isSelfAdjoint_diagonalPMap (funext fun _ ↦ Complex.conj_ofReal _)

/-- **Check.** The essential spectrum of the diagonal operator with entries `1 / (n + 1)` is
`{0}`. -/
theorem essentialSpectrum_diagInv : diagInv.essentialSpectrum = {0} := by
  have hlim : Tendsto (fun n : ℕ ↦ ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)) atTop (𝓝 0) := by
    have h := (Complex.continuous_ofReal.tendsto 0).comp
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rwa [Complex.ofReal_zero] at h
  ext z
  rw [HilbertBasis.mem_essentialSpectrum_diagonalPMap_iff, mem_singleton_iff]
  refine ⟨fun hz ↦ ?_, ?_⟩
  · -- Infinitely many entries are close to `z`, and all but finitely many are close to `0`.
    by_contra h0
    have hpos : 0 < ‖z‖ / 2 := by positivity
    obtain ⟨n, hn, hn'⟩ := ((Nat.frequently_atTop_iff_infinite.2 (hz _ hpos)).and_eventually
      ((Metric.tendsto_nhds.1 hlim) _ hpos)).exists
    rw [dist_zero_right] at hn'
    have := norm_sub_norm_le z ((1 / ((n : ℝ) + 1) : ℝ) : ℂ)
    rw [norm_sub_rev] at this
    linarith
  · rintro rfl ε hε
    refine Nat.frequently_atTop_iff_infinite.1 (Eventually.frequently ?_)
    simpa [dist_eq_norm] using (Metric.tendsto_nhds.1 hlim) ε hε

/-- **Check.** `0` is not an eigenvalue of the diagonal operator with entries `1 / (n + 1)`. -/
theorem zero_notMem_pointSpectrum_diagInv : (0 : ℂ) ∉ diagInv.pointSpectrum := by
  rw [HilbertBasis.pointSpectrum_diagonalPMap]
  rintro ⟨n, hn⟩
  exact (by positivity : (1 / ((n : ℝ) + 1)) ≠ 0) (Complex.ofReal_eq_zero.1 hn)

/-- **Check.** For the diagonal operator with entries `1 / (n + 1)`, the spectral projection of
every interval `(-ε, ε)` has infinite rank. -/
theorem not_finiteDimensional_range_spectralPVM_diagInv {ε : ℝ} (hε : 0 < ε) :
    ¬FiniteDimensional ℂ ((diagInv.spectralPVM isSelfAdjoint_diagInv).proj (Ioo (-ε) ε)
      measurableSet_Ioo).range := by
  have h := (isSelfAdjoint_diagInv.ofReal_mem_essentialSpectrum_iff 0).1
    (by rw [essentialSpectrum_diagInv, Complex.ofReal_zero]; rfl) ε hε
  rwa [ProjValMeasure.proj_congr _ (by simp : Ioo (-ε) ε = Ioo (0 - ε) (0 + ε)) _
    measurableSet_Ioo]

/-! ### An enumeration of the rational numbers -/

/-- The diagonal operator on `ℓ²(ℕ, ℂ)` whose entries are the values of an enumeration `e` of
`ℚ`. -/
abbrev diagRat (e : ℕ ≃ ℚ) : ℓ²(ℕ, ℂ) →ₗ.[ℂ] ℓ²(ℕ, ℂ) :=
  stdBasis.diagonalPMap fun n ↦ (((e n : ℚ) : ℝ) : ℂ)

/-- The operator `diagRat e` is self-adjoint. -/
theorem isSelfAdjoint_diagRat (e : ℕ ≃ ℚ) : IsSelfAdjoint (diagRat e) :=
  stdBasis.isSelfAdjoint_diagonalPMap (funext fun _ ↦ Complex.conj_ofReal _)

/-- **Check.** The essential spectrum of a diagonal operator whose entries enumerate `ℚ` is `ℝ`. -/
theorem essentialSpectrum_diagRat (e : ℕ ≃ ℚ) :
    (diagRat e).essentialSpectrum = range ((↑) : ℝ → ℂ) := by
  refine Subset.antisymm (LinearPMap.essentialSpectrum_subset_spectrum.trans
    (isSelfAdjoint_diagRat e).spectrum_subset_range_ofReal) ?_
  rintro _ ⟨t, rfl⟩
  rw [HilbertBasis.mem_essentialSpectrum_diagonalPMap_iff]
  intro ε hε
  -- Infinitely many rational numbers lie in `(t - ε, t + ε)`.
  have hinf : {q : ℚ | |(q : ℝ) - t| < ε}.Infinite := by
    obtain ⟨p, hp, hp'⟩ := exists_rat_btwn (show t - ε < t by linarith)
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn (show t < t + ε by linarith)
    refine (Ioo_infinite (by exact_mod_cast hp'.trans hq : p < q)).mono fun r hr ↦ ?_
    have h₁ : (p : ℝ) < r := by exact_mod_cast hr.1
    have h₂ : (r : ℝ) < q := by exact_mod_cast hr.2
    exact (abs_sub_lt_iff.2 ⟨by linarith, by linarith⟩ : |(r : ℝ) - t| < ε)
  refine (hinf.preimage (f := e) (by simp)).mono fun n hn ↦ ?_
  have hn' : |((e n : ℚ) : ℝ) - t| < ε := hn
  rwa [← Real.norm_eq_abs, ← Complex.norm_real, Complex.ofReal_sub] at hn'

/-- **Check.** The spectrum of a diagonal operator whose entries enumerate `ℚ` is `ℝ`. -/
theorem spectrum_diagRat (e : ℕ ≃ ℚ) : (diagRat e).spectrum = range ((↑) : ℝ → ℂ) :=
  Subset.antisymm (isSelfAdjoint_diagRat e).spectrum_subset_range_ofReal
    ((essentialSpectrum_diagRat e).symm.subset.trans LinearPMap.essentialSpectrum_subset_spectrum)

/-- **Check.** The eigenvalues of a diagonal operator whose entries enumerate `ℚ` are the rational
numbers. -/
theorem pointSpectrum_diagRat (e : ℕ ≃ ℚ) :
    (diagRat e).pointSpectrum = range fun q : ℚ ↦ ((q : ℝ) : ℂ) := by
  rw [HilbertBasis.pointSpectrum_diagonalPMap]
  exact e.surjective.range_comp fun q : ℚ ↦ ((q : ℝ) : ℂ)

/-- For a diagonal operator `A` whose entries enumerate `ℚ`, each once, the kernel of `q I - A` is
finite-dimensional for every rational `q`. -/
theorem finiteDimensional_ker_smulSub_diagRat (e : ℕ ≃ ℚ) (q : ℚ) :
    FiniteDimensional ℂ (LinearMap.ker ((diagRat e).smulSub ((q : ℝ) : ℂ))) := by
  rw [HilbertBasis.finiteDimensional_ker_smulSub_diagonalPMap_iff]
  refine (finite_singleton (e.symm q)).subset fun n hn ↦ ?_
  simpa [Equiv.eq_symm_apply] using hn

/-- **Check.** For a diagonal operator `A` whose entries enumerate `ℚ`, the shift `q I - A` at a
rational `q` does not have closed range, so it is not Fredholm. -/
theorem not_isClosed_range_smulSub_diagRat (e : ℕ ≃ ℚ) (q : ℚ) :
    ¬IsClosed (LinearMap.range ((diagRat e).smulSub ((q : ℝ) : ℂ)) : Set ℓ²(ℕ, ℂ)) := fun hR ↦ by
  have hker := finiteDimensional_ker_smulSub_diagRat e q
  have hA := isSelfAdjoint_diagRat e
  exact (hA.notMem_essentialSpectrum_iff _).2
    ⟨hker, hR, hA.finiteDimensional_quotient_range_smulSub hker hR⟩
    (by rw [essentialSpectrum_diagRat]; exact mem_range_self _)

end TauCeti.Examples.EssentialSpectrum

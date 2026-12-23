/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.NumberTheory.Real.Irrational
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.ProjValMeasure.SpectralSubspace
public import TauCeti.Analysis.InnerProductSpace.LinearPMap.Spectral.Diagonal

/-!
# Checks for the spectral types of diagonal operators

* The matrix `diag(0, 1)` on `ℂ ^ 2` has pure point type. The union of its eigenspaces omits the
  vector `(1, 1)`, so the pure point subspace is the span of the eigenspaces and not their union.
* The diagonal operator on `ℓ²(ℚ)` whose eigenvalues are the rational numbers has pure point type,
  but its continuous spectrum is the set of irrational numbers. So the continuous spectrum is not
  contained in the union of the absolutely continuous and singular continuous spectra, which are
  empty.
-/

public section

open MeasureTheory Set LinearPMap
open scoped lp

namespace TauCeti.Examples.SpectralSubspace

/-! ### A diagonal matrix -/

/-- The operator `diag(0, 1)` on `ℂ ^ 2`. -/
noncomputable def diagZeroOne : EuclideanSpace ℂ (Fin 2) →ₗ.[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.basisFun (Fin 2) ℂ).toHilbertBasis.diagonalPMap fun i ↦ ((![0, 1] i : ℝ) : ℂ)

/-- `diag(0, 1)` is self-adjoint. -/
theorem isSelfAdjoint_diagZeroOne : IsSelfAdjoint diagZeroOne :=
  HilbertBasis.isSelfAdjoint_diagonalPMap _ (funext fun _ ↦ Complex.conj_ofReal _)

/-- `diag(0, 1)` has pure point type. -/
theorem ppSubspace_diagZeroOne :
    (diagZeroOne.spectralPVM isSelfAdjoint_diagZeroOne).ppSubspace = ⊤ :=
  isSelfAdjoint_diagZeroOne.ppSubspace_spectralPVM_eq_top_of_hilbertBasis _ fun i ↦
    ⟨_, HilbertBasis.diagonalPMap_apply_self _ _ i⟩

/-- The vector `(1, 1)` lies in no eigenspace of `diag(0, 1)`, so the union of the eigenspaces is
not the pure point subspace. -/
theorem notMem_iUnion_ker_diagZeroOne :
    !₂[(1 : ℂ), 1] ∉ ⋃ z : ℂ, ((diagZeroOne.subScalar z).ker : Set (EuclideanSpace ℂ (Fin 2))) := by
  simp only [mem_iUnion, SetLike.mem_coe, not_exists]
  intro z hz
  obtain ⟨hx, h⟩ := mem_ker_subScalar_iff.1 hz
  have hi := (HilbertBasis.diagonalPMap_apply_eq_iff _ _ ⟨_, hx⟩).1 h
  have h₀ := hi 0
  have h₁ := hi 1
  simp [EuclideanSpace.inner_single_left] at h₀ h₁
  simp [h₀] at h₁

/-! ### The rational diagonal -/

/-- The diagonal operator on `ℓ²(ℚ)` that multiplies the coordinate `q` by `q`. -/
noncomputable def ratDiagonal : ℓ²(ℚ, ℂ) →ₗ.[ℂ] ℓ²(ℚ, ℂ) :=
  (default : HilbertBasis ℚ ℂ ℓ²(ℚ, ℂ)).diagonalPMap fun q ↦ ((q : ℝ) : ℂ)

/-- The rational diagonal is self-adjoint. -/
theorem isSelfAdjoint_ratDiagonal : IsSelfAdjoint ratDiagonal :=
  HilbertBasis.isSelfAdjoint_diagonalPMap _ (funext fun _ ↦ Complex.conj_ofReal _)

/-- The coordinate vectors are eigenvectors of the rational diagonal. -/
theorem ratDiagonal_apply_default (q : ℚ) :
    ∃ hq : (default : HilbertBasis ℚ ℂ ℓ²(ℚ, ℂ)) q ∈ ratDiagonal.domain,
      ratDiagonal ⟨_, hq⟩ = ((q : ℝ) : ℂ) • (default : HilbertBasis ℚ ℂ ℓ²(ℚ, ℂ)) q :=
  ⟨_, HilbertBasis.diagonalPMap_apply_self _ _ q⟩

/-- The rational diagonal has pure point type. -/
theorem ppSubspace_ratDiagonal :
    (ratDiagonal.spectralPVM isSelfAdjoint_ratDiagonal).ppSubspace = ⊤ :=
  isSelfAdjoint_ratDiagonal.ppSubspace_spectralPVM_eq_top_of_hilbertBasis _
    ratDiagonal_apply_default

/-- The absolutely continuous and the singular continuous spectra of the rational diagonal are
empty. -/
theorem acSpectrum_union_scSpectrum_ratDiagonal :
    (ratDiagonal.spectralPVM isSelfAdjoint_ratDiagonal).acSpectrum volume ∪
      (ratDiagonal.spectralPVM isSelfAdjoint_ratDiagonal).scSpectrum volume = ∅ := by
  rw [← ProjValMeasure.spectrumOf_mem_acSubspace, ← ProjValMeasure.spectrumOf_mem_scSubspace,
    isSelfAdjoint_ratDiagonal.acSubspace_spectralPVM_eq_bot_of_hilbertBasis _
      ratDiagonal_apply_default,
    isSelfAdjoint_ratDiagonal.scSubspace_spectralPVM_eq_bot_of_hilbertBasis _
      ratDiagonal_apply_default, union_self, ProjValMeasure.spectrumOf_eq_empty_iff]
  simp

/-- The continuous spectrum of the rational diagonal is the set of irrational numbers. -/
theorem continuousSpectrum_ratDiagonal :
    ratDiagonal.continuousSpectrum = ((↑) : ℝ → ℂ) '' {t | Irrational t} := by
  have hrange : (range fun q : ℚ ↦ ((q : ℝ) : ℂ)) = ((↑) : ℝ → ℂ) '' range ((↑) : ℚ → ℝ) :=
    range_comp ((↑) : ℝ → ℂ) ((↑) : ℚ → ℝ)
  refine (isSelfAdjoint_ratDiagonal.continuousSpectrum_eq_of_hilbertBasis
    (lam := fun q : ℚ ↦ (q : ℝ)) ratDiagonal_apply_default).trans ?_
  change closure (range fun q : ℚ ↦ ((q : ℝ) : ℂ)) \ (range fun q : ℚ ↦ ((q : ℝ) : ℂ)) = _
  rw [hrange, Complex.isometry_ofReal.isClosedEmbedding.closure_image_eq,
    Rat.denseRange_cast.closure_range, ← image_sdiff Complex.ofReal_injective,
    ← compl_eq_univ_sdiff]
  rfl

end TauCeti.Examples.SpectralSubspace

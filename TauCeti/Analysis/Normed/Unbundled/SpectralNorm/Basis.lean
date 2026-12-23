/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Field.WeaklyStable

import TauCeti.Analysis.Normed.Module.Bases.NormBounds
import TauCeti.Analysis.Normed.Module.Dual.Bounded

/-!
# Coordinate norms and weak stability

Over a weakly stable ultrametric normed field, the spectral norm on any finite extension is
equivalent to the coordinate norm `Module.Basis.norm` of any finite basis. This expresses weak
cartesianness without imposing a topology on the extension or assuming completeness of the base
field; in particular it applies to incomplete perfect fields. It does not assert that the
spectral norm is multiplicative, or that every extension of the absolute value is equivalent to it.

The upper bound specializes `Module.Basis.seminorm_le_sum_mul_norm_equivFun` to
`spectralAlgNorm`, and the lower bound specializes `Module.Basis.forall_exists_bound_dual_iff`
to `spectralNorm`. No additional norm or topology instance is installed.

## References

* [Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*][bosch-guntzer-remmert],
  §§2.3.1 and 3.5.1–3.5.2.
-/

public section

namespace TauCeti.IsWeaklyStable

/-- On every finite extension of a weakly stable ultrametric field (in any universe), the spectral
norm is equivalent to the coordinate norm of any finite basis. The two comparison constants may
differ. -/
theorem exists_basis_norm_comparison {K : Type*} [NormedField K] [IsUltrametricDist K]
    (hK : IsWeaklyStable K) {L : Type*} [Field L] [Algebra K L] {ι : Type*} [Fintype ι]
    [Nonempty ι] (b : Module.Basis ι K L) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ x,
      b.norm x ≤ C * spectralNorm K L x ∧ spectralNorm K L x ≤ D * b.norm x := by
  have : FiniteDimensional K L := b.finiteDimensional_of_finite
  have hnorm (x : L) : b.norm x = ‖b.equivFun x‖ :=
    le_antisymm (Finset.sup'_le _ _ fun i _ ↦ norm_le_pi_norm (b.equivFun x) i)
      ((pi_norm_le_iff_of_nonneg (b.norm_nonneg x)).mpr fun i ↦ b.norm_repr_le_norm i)
  obtain ⟨C, hb⟩ := (b.forall_exists_bound_dual_iff (spectralNorm K L)).mp
    hK.exists_bound_spectralNorm
  have hsum : 0 ≤ ∑ i, spectralNorm K L (b i) :=
    Finset.sum_nonneg fun i _ ↦ spectralNorm_nonneg (b i)
  refine ⟨max C 1, 1 + ∑ i, spectralNorm K L (b i), by positivity, by positivity, fun x ↦ ⟨?_, ?_⟩⟩
  · rw [hnorm]
    exact (hb x).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (spectralNorm_nonneg x))
  · have hspec : spectralNorm K L x ≤ (∑ i, spectralNorm K L (b i)) * b.norm x := by
      simpa only [spectralAlgNorm_def, hnorm] using
        b.seminorm_le_sum_mul_norm_equivFun (spectralAlgNorm K L) x
    exact hspec.trans (mul_le_mul_of_nonneg_right (by linarith) (b.norm_nonneg x))

end TauCeti.IsWeaklyStable

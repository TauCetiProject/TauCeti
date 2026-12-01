/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
public import TauCeti.RepresentationTheory.Continuous.Unitary.FormalDegree
import TauCeti.RepresentationTheory.Irreducible

/-!
# The formal degree of an irreducible representation of a compact group

For a compact group `G` with normalized Haar measure `haarProb G`, every finite-dimensional
irreducible unitary representation `π`, continuous in the operator norm, is square integrable with
formal degree its dimension: by Schur orthogonality,

`∫ |⟪π(g) v, w⟫|² dg = ‖v‖² ‖w‖² / dim π`

(`ContRepresentation.hasFormalDegree_haarProb_finrank`), so
`formalDegree π (haarProb G) = dim π` (`ContRepresentation.formalDegree_haarProb_eq_finrank`).

## References

* Goodman–de la Harpe–Jones, *Coxeter Graphs and Towers of Algebras*, §3.3, pp. 142–148
  (square-integrable representations and their formal degrees).
-/

public section

open MeasureTheory TauCeti
open scoped ENNReal InnerProductSpace

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [IsAlgClosed 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V] [SMulCommClass ℝ 𝕜 V]
  [FiniteDimensional 𝕜 V]

/-- **Formal degree on a compact group.** For normalized Haar measure, a finite-dimensional
irreducible unitary representation has formal degree `dim π`:
`∫ |⟪π(g) v, w⟫|² dg = ‖v‖² ‖w‖² / dim π`, by Schur orthogonality. -/
theorem hasFormalDegree_haarProb_finrank (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (hunitary : IsUnitary π) (hirr : Representation.IsIrreducible π.toRepresentation) :
    HasFormalDegree π (haarProb G) (Module.finrank 𝕜 V) where
  pos := by
    have : Nontrivial V := hirr.nontrivial
    exact_mod_cast Module.finrank_pos
  lintegral_enorm_inner_sq v w := by
    have hcont : Continuous fun g ↦ ‖⟪π g v, w⟫_𝕜‖ ^ 2 :=
      ((hπ.clm_apply continuous_const).inner continuous_const).norm.pow 2
    have hschur := schur_orthogonality_self π hπ hunitary hirr v w v w
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
      at hschur
    simp only [← RCLike.ofReal_pow, RCLike.conj_ofReal] at hschur
    rw [norm_matrixCoeffLp_sq] at hschur
    have hreal : ∫ g, ‖⟪π g v, w⟫_𝕜‖ ^ 2 ∂haarProb G =
        ‖v‖ ^ 2 * ‖w‖ ^ 2 / Module.finrank 𝕜 V := by
      apply RCLike.ofReal_injective (K := 𝕜)
      rw [hschur]
      push_cast
      ring
    have hint : Integrable (fun g ↦ ‖⟪π g v, w⟫_𝕜‖ ^ 2) (haarProb G) := by
      simpa only [integrableOn_univ] using
        hcont.continuousOn.integrableOn_compact' (μ := haarProb G) isCompact_univ
          MeasurableSet.univ
    simp_rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    rw [← hreal, ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun g ↦ by positivity)]

/-- For normalized Haar measure on a compact group, the formal degree of a finite-dimensional
irreducible unitary representation is its dimension. -/
theorem formalDegree_haarProb_eq_finrank (π : ContRepresentation 𝕜 G V) (hπ : Continuous π)
    (hunitary : IsUnitary π) (hirr : Representation.IsIrreducible π.toRepresentation) :
    formalDegree π (haarProb G) = Module.finrank 𝕜 V :=
  have : Nontrivial V := hirr.nontrivial
  (hasFormalDegree_haarProb_finrank π hπ hunitary hirr).formalDegree_eq

end ContRepresentation

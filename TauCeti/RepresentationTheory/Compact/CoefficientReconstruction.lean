/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.SchurOrthogonality
import TauCeti.RepresentationTheory.Irreducible

/-!
# Reconstruction from a fixed matrix-coefficient vector

For a finite-dimensional, strongly continuous, irreducible unitary representation of a compact
group over an algebraically closed field, the coefficients with a fixed unit vector in the first
slot recover the second vector by integration against the Haar probability measure. For a unitary
representation with almost everywhere strongly measurable orbit of `v`, right convolution by the
diagonal coefficient `g ↦ ⟪v, π g v⟫` sends an integrable function `f` to the coefficient with
`π(a)v` of the vector `∫ f(g) • π(g)v`. So convolution by the normalized coefficient
`g ↦ d ⟪v, π g v⟫`, with `d` the dimension, gives the coefficient of `d • ∫ f(g) • π(g)v`, which
is the reconstruction formula above. More generally, for any irreducible representation on an inner
product space, the coefficients against the orbit of a nonzero vector determine the second
vector.

## Main results

* `ContRepresentation.finrank_smul_integral_inner_smul`: the reconstruction formula
  `d • ∫ ⟪π g v, w⟫ • π g v = ⟪v, v⟫ • w` for a finite-dimensional, strongly continuous,
  irreducible unitary representation.
* `Representation.inner_orbit_right_injective`: coefficients against the orbit of a nonzero
  vector determine the second vector.
* `ContRepresentation.integral_inner_mul_eq_inner_integral`: for a unitary representation, a
  measurable orbit and an integrable function, right convolution by a diagonal coefficient is a
  coefficient of a vector-valued integral.

## Provenance

This is the compact-group calculation for the reconstruction of algebraic modular forms in
`New.Space.toAlgForm`, `Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh) (Apache 2.0, Copyright
2026 Anthropic, PBC); see also Gross, *Algebraic modular forms*. The statements and proofs
started from TauCetiProject/TauCeti#50868 by sqrt-of-2.
-/

public section

open MeasureTheory Module TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V]
  [SMulCommClass ℝ 𝕜 V] [FiniteDimensional 𝕜 V]

/-- For a finite-dimensional, strongly continuous, irreducible unitary representation of a
compact group over an algebraically closed field, with the Haar probability measure,
`d • ∫ ⟪π g v, w⟫ • π g v = ⟪v, v⟫ • w`; for a unit vector `v` this recovers `w` from its
coefficients `g ↦ ⟪π g v, w⟫`. -/
theorem finrank_smul_integral_inner_smul (π : ContRepresentation 𝕜 G V) [IsAlgClosed 𝕜]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation)
    (v w : V) :
    (finrank 𝕜 V : 𝕜) • (∫ g, ⟪π g v, w⟫_𝕜 • π g v ∂haarProb G) = ⟪v, v⟫_𝕜 • w := by
  let : CompleteSpace V := FiniteDimensional.completeSpace 𝕜 V
  have h := π.averageOperator_apply hπ π hπ (InnerProductSpace.rankOne 𝕜 v v) w
  rw [π.averageOperator_eq_finrank_inv_mul_trace_smul_id hπ hi,
    InnerProductSpace.trace_rankOne, smul_apply, ContinuousLinearMap.id_apply] at h
  have hinv := integral_inv_eq_self (μ := haarProb G)
    (fun g ↦ π g⁻¹ (InnerProductSpace.rankOne 𝕜 v v (π g w)))
  simp only [inv_inv, InnerProductSpace.rankOne_apply, map_smul] at hinv h
  simp_rw [← hu.inner_map_left] at hinv
  rw [hinv, ← h, smul_smul, ← mul_assoc,
    mul_inv_cancel₀ (Representation.IsIrreducible.natCast_finrank_ne_zero hi), one_mul]

omit [SMulCommClass ℝ 𝕜 V] [FiniteDimensional 𝕜 V] in
/-- For a unitary representation with almost everywhere strongly measurable orbit of `v` and an
integrable `f`, right convolution by the diagonal coefficient (against the Haar probability
measure) is the coefficient of the vector obtained by integrating `f(g) • π(g)v`. -/
theorem integral_inner_mul_eq_inner_integral [CompleteSpace V] (π : ContRepresentation 𝕜 G V)
    (hu : π.IsUnitary) {v : V} (hv : AEStronglyMeasurable (fun g ↦ π g v) (haarProb G))
    {f : G → 𝕜} (hf : Integrable f (haarProb G)) (a : G) :
    (∫ g, ⟪v, π g v⟫_𝕜 * f (a * g) ∂haarProb G) =
      ⟪π a v, ∫ g, f g • π g v ∂haarProb G⟫_𝕜 := by
  have hint : Integrable (fun g ↦ f g • π g v) (haarProb G) :=
    hf.smul_bdd ‖v‖ hv (Filter.Eventually.of_forall fun g ↦ (hu.norm_map g v).le)
  rw [← integral_inner hint]
  rw [← integral_mul_left_eq_self (fun g ↦ ⟪π a v, f g • π g v⟫_𝕜) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [inner_smul_right, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    hu.inner_map_map, mul_comm]

end ContRepresentation

namespace Representation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Monoid G] [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-- Coefficients against the orbit of a nonzero vector determine the second vector: for an
irreducible representation on an inner product space, `w ↦ (g ↦ ⟪ρ g v, w⟫)` is injective when
`v ≠ 0`, since the orbit of `v` spans. -/
theorem inner_orbit_right_injective (ρ : Representation 𝕜 G V) [hi : ρ.IsIrreducible] {v : V}
    (hv : v ≠ 0) : Function.Injective fun w : V ↦ fun g : G ↦ ⟪ρ g v, w⟫_𝕜 := by
  intro x y h
  have h' := (Submodule.isOrtho_span (𝕜 := 𝕜) (s := Set.range fun g ↦ ρ g v)
    (t := {x - y})).2 (by
    rintro _ ⟨g, rfl⟩ _ rfl
    rw [inner_sub_right, sub_eq_zero]
    exact congrFun h g)
  rwa [IsIrreducible.span_range_apply_eq_top (ρ := ρ) hv, Submodule.isOrtho_top_left,
    Submodule.span_singleton_eq_bot, sub_eq_zero] at h'

end Representation

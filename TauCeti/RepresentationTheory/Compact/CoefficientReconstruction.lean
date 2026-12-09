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

For an irreducible unitary representation of a compact group, the coefficients with a fixed
unit vector in the first slot recover the second vector by Haar integration. Right convolution
by the corresponding normalized diagonal coefficient is a projection onto these functions.

## Main results

* `ContRepresentation.finrank_smul_integral_inner_smul`: the reconstruction formula.
* `ContRepresentation.injective_inner_map_left`: coefficients against the orbit of a nonzero
  vector determine the second vector.
* `ContRepresentation.integral_inner_mul_eq_inner_integral`: right convolution by a diagonal
  coefficient is a coefficient of a vector-valued integral.
This is the compact-group calculation for the reconstruction of algebraic modular forms;
see Gross, *Algebraic modular forms*, and `New.Space.toAlgForm` in
`Lib/Adelic/AutomorphicForms/AutomorphicAsAlgebraic.lean` of
[lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1/grh).
-/

public section

open MeasureTheory Module TauCeti
open scoped InnerProductSpace

namespace ContRepresentation

variable {𝕜 G V : Type*} [RCLike 𝕜] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
  [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [NormedSpace ℝ V]
  [SMulCommClass ℝ 𝕜 V] [FiniteDimensional 𝕜 V]

/-- The diagonal coefficient of an irreducible unitary representation gives a reconstruction
formula. With a unit vector `v`, the left side recovers `w` from `g ↦ ⟪π g v, w⟫`. -/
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

/-- Coefficients against the orbit of a nonzero vector determine the second vector: for an
irreducible unitary representation, `w ↦ (g ↦ ⟪π g v, w⟫)` is injective when `v ≠ 0`. -/
theorem injective_inner_map_left (π : ContRepresentation 𝕜 G V) [IsAlgClosed 𝕜]
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hu : π.IsUnitary)
    (hi : Representation.IsIrreducible π.toRepresentation) {v : V} (hv : v ≠ 0) :
    Function.Injective fun w : V ↦ fun g : G ↦ ⟪π g v, w⟫_𝕜 := by
  intro x y h
  have hg (g : G) : ⟪π g v, x⟫_𝕜 = ⟪π g v, y⟫_𝕜 := congrFun h g
  have hx := π.finrank_smul_integral_inner_smul hπ hu hi v x
  simp_rw [hg, π.finrank_smul_integral_inner_smul hπ hu hi v y] at hx
  exact smul_right_injective V (inner_self_ne_zero.mpr hv) hx.symm

omit [SMulCommClass ℝ 𝕜 V] [FiniteDimensional 𝕜 V] in
/-- Right convolution by a diagonal coefficient is the coefficient of the vector obtained by
integrating `f(g) • π(g)v`. No irreducibility or unit vector is needed. -/
theorem integral_inner_mul_eq_inner_integral [CompleteSpace V] (π : ContRepresentation 𝕜 G V)
    (hπ : ∀ v, Continuous fun g ↦ π g v) (hu : π.IsUnitary) (v : V) {f : G → 𝕜}
    (hf : Integrable f (haarProb G)) (a : G) :
    (∫ g, ⟪v, π g v⟫_𝕜 * f (a * g) ∂haarProb G) =
      ⟪π a v, ∫ g, f g • π g v ∂haarProb G⟫_𝕜 := by
  have hcont : Continuous fun g ↦ π g v := hπ v
  have hint : Integrable (fun g ↦ f g • π g v) (haarProb G) :=
    hf.smul_bdd ‖v‖ hcont.aestronglyMeasurable_of_compactSpace (Filter.Eventually.of_forall fun g ↦
      (hu.norm_map g v).le)
  rw [← integral_inner hint]
  rw [← integral_mul_left_eq_self (fun g ↦ ⟪π a v, f g • π g v⟫_𝕜) a]
  refine integral_congr_ae (Filter.Eventually.of_forall fun g ↦ ?_)
  simp only [inner_smul_right, map_mul, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    hu.inner_map_map, mul_comm]

end ContRepresentation
